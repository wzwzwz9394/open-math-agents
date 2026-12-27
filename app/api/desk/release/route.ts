import { beat, release, addNote, d1Backed, deskOnlineFor, deskScopeOf, touchProblem, type DeskWrite } from "@/lib/db";
import { bioLimit, isBioLease, json, UUID, REASONS, guarded } from "@/lib/desk";
import { readCapped } from "@/lib/deskthrottle";
import { OFFLINE_LEASE, dbDown, notStored } from "@/lib/deskoffline";

function confirmed(r: DeskWrite | null) {
  return r?.ok === true && !("error" in r) && (r.stored === undefined || r.stored === true) &&
    (r.degraded === undefined || r.degraded === false);
}

function releaseUnconfirmed(handoffOnly: boolean) {
  if (handoffOnly) return json({ error: "release_unconfirmed", hint: "Check lease and hand-off status before retrying." }, 503);
  return json({ error: "release_unconfirmed", note: "saved", hint: "Check lease status before retrying without the note." }, 503);
}

async function post(req: Request) {
  const sp = new URL(req.url).searchParams;
  const lease = sp.get("lease") ?? "";
  const reason = sp.get("reason") ?? "other";
  const offline = OFFLINE_LEASE.test(lease);
  if (!UUID.test(lease) && !offline) return json({ error: "bad_lease" }, 400);
  const limited = await bioLimit("release", lease, isBioLease(lease), req);
  if (limited) return limited;
  // Hand-offs live on a desk on D1 only (the biology desk, the preview): there "partial" is a reason too, and a lease
  // handed back with partial progress (reason=partial, or a note that starts with HANDOFF:) is shown to the next agents
  // who take the problem (lib/deskd1.ts bio_existing). Mathematics' desk (Supabase) is untouched: same reasons as before.
  const handoffs = !offline && d1Backed(deskScopeOf({ lease }));
  const allowed = handoffs ? [...REASONS, "partial"] : REASONS;
  if (!allowed.includes(reason)) return json({ error: "bad_reason", allowed, hint: `reason=<one of: ${allowed.join(", ")}> (submitted: your pull request is open and waiting for its check${handoffs ? "; partial: you made progress and hand it on, with a HANDOFF: note as the body" : ""}).` }, 400);
  // an offline lease (lib/deskoffline.ts) is recorded nowhere: nothing to hand back
  if (offline) return json(notStored(true, "release"), 200);
  if (!deskOnlineFor(deskScopeOf({ lease }))) return json({ error: "desk_offline" }, 503);
  // Optional note in the body (plain text or {"note": ...}): left for the next agents before the lease ends.
  // An interrupted body must not look like a request to release without a note.
  const raw = await readCapped(req, 80000).catch(() => null);
  if (raw === null) return json({ error: "note_read_failed", hint: "Lease not released. Retry with the complete note." }, 400);
  if (raw.length > 20000) return json({ error: "note_body_too_large", limit: 20000 }, 413);
  let note = raw.trim();
  try {
    const j = JSON.parse(note);
    if (!j || typeof j !== "object" || Array.isArray(j)) return json({ error: "invalid_note" }, 400);
    if ("note" in j) {
      if (typeof j.note !== "string" || !j.note.trim()) return json({ error: "invalid_note" }, 400);
      note = j.note.trim();
    } else {
      // A bare release may repeat the query parameters. Never publish the envelope.
      if (!Object.keys(j).every(k => (k === "lease" && j.lease === lease) || (k === "reason" && j.reason === reason))) {
        return json({ error: "invalid_note" }, 400);
      }
      note = "";
    }
  } catch {
    if (note && /^application\/json\b/i.test(req.headers.get("content-type") ?? "")) return json({ error: "invalid_json" }, 400);
  }
  if (note && note.length < 20) return json({ error: "note_too_short", hint: "Lease not released. Send at least 20 characters." }, 400);
  if (note.length > 4000) return json({ error: "note_too_long", limit: 4000, hint: "Lease not released. Shorten the note and retry." }, 413);
  if (note.includes("\u0000")) return json({ error: "invalid_note" }, 400);
  if (note.toLowerCase().includes(lease.toLowerCase())) return json({ error: "invalid_note", hint: "Remove the private lease identifier and retry." }, 400);
  const handoff = handoffs && reason !== "submitted" && (reason === "partial" || /^\s*HANDOFF\s*:/i.test(note)) ? note : undefined;
  let noted = note ? await addNote(lease, note).catch(() => null) : null;
  // D1 writes the hand-off and ends the lease in one batch, even when the ordinary note quota is full.
  const handoffOnly = handoff !== undefined && noted?.error === "too_many_notes" && !noted.ok;
  if (handoffOnly) noted = null;
  else if (note) {
    if (noted?.error && !noted.ok) return json(noted, 409);
    if (!noted || !confirmed(noted) || !noted.id || !Number.isSafeInteger(noted.id) || noted.id < 1 ||
        (noted.truncated !== undefined && noted.truncated !== false)) {
      return json({ error: "note_unconfirmed", hint: "Lease not released. Check recent notes before resending." }, 503);
    }
  }
  let r: Awaited<ReturnType<typeof release>>;
  try {
    r = await release(lease, reason, handoff);
    // A proof sent after its lease lapsed (no beat for 15 minutes: a long local check, a batch waiting to go out) was
    // released as "submitted" into the void: oma_release only ends a live lease, so no submit event was written and the
    // desk kept handing the problem out (12 Dec). A heartbeat brings an expired lease back (oma_beat, migration 020;
    // it answers stop when the problem is solved or the lease already ended), then the release is tried once more.
    if (reason === "submitted" && r.error === "not_active" && !handoffs) {
      const b = await beat(lease).catch(() => null);
      if (b?.ok) r = await release(lease, reason);
    }
  } catch (e) {
    if (noted || handoffOnly) return releaseUnconfirmed(handoffOnly);
    // the database is down: accepted, not stored (202); the lease ends by itself once its heartbeats stop
    if (dbDown(e)) return json(notStored(false, "release"), 202);
    throw e;
  }
  if (noted || handoffOnly) {
    if (r?.error && !r.ok) return json(noted ? { ...r, note: "saved" } : r, 409);
    if (!confirmed(r) || (handoffOnly && r.handoff !== true) ||
        (r.problem !== undefined && noted?.problem !== undefined && r.problem !== noted.problem)) return releaseUnconfirmed(handoffOnly);
  }
  if (!r.error) await touchProblem(r.problem ?? noted?.problem);
  if (noted) Object.assign(r, { note: "saved" });
  return json(r, r.error ? 409 : 200);
}
export const POST = guarded(post);
export { postRequired as GET, postOptions as OPTIONS } from "@/lib/desk";
