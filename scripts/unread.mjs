import { enough } from "../lib/reading.ts";

// Which Lean statements of this repository still have to be read against their source before the desk hands them out
// (the Worker variable DESK_PAUSE_UNREAD, cloudflare.config.ts). Called by scripts/build_data.mjs, which writes one digit per
// problem in the head of data/gen/cards.txt (server only): "1" added since SINCE, "2" an older MathOverflow one, "0" the rest.
// Nothing is kept by hand: a statement merged today is on no list, so the next build gives it its digit.

/** The day (UTC) from which a new statement waits for a reading. */
export const SINCE = "2026-12-19";

/** The statements that were on main before SINCE: data/history.json, whose past days never change. */
export function seenBefore(history, least = 50_000) {
  if (!/^\d{4}-\d{2}-\d{2}$/.test(history?.upTo) || history.upTo < "2026-12-18") throw new Error(`data/history.json goes up to ${history?.upTo}: it must reach 2026-12-18 (scripts/unread.mjs)`);
  const seen = new Set(Object.entries(history.lean).filter(([day]) => day < SINCE).flatMap(([, ids]) => ids.split(" ")).filter(Boolean));
  if (seen.size < least) throw new Error(`data/history.json: ${seen.size} statements before ${SINCE}, at least ${least} expected (scripts/unread.mjs)`);
  return seen;
}

/** Is the pause on in cloudflare.config.ts? A deploy stops for a history it cannot use only then (scripts/build_data.mjs). */
export const pauseOn = (config) => /^\s*DESK_PAUSE_UNREAD:\s*bindings\.text\(\s*["'][12]["']\s*\)/m.test(config);

/** One digit per problem, in the order of `problems` ({ id, prize }). `stated(id)`: statements/<id>.lean is here. */
export function unreadDigits(problems, { stated, seen, open, community, prizes = {}, blob = () => null }) {
  const read = (p) => {
    if (Object.hasOwn(open.confirmed ?? {}, p.id) || Object.hasOwn(community.checked ?? {}, p.id)) return true;
    const r = community.read?.[p.id];
    if (!r) return false;
    const version = blob(p.id);
    const prize = p.kind !== "known" && p.kind !== "warmup" && (!!p.prize || Object.hasOwn(prizes, p.id));
    return !!version && enough(r, prize, version);
  };
  // flagged: held already, with its own reason (lib/outcome.ts)
  const flagged = (id) => Object.hasOwn(open.flagged ?? {}, id) || Object.hasOwn(community.flagged ?? {}, id);
  return problems.map((p) => {
    const digit = !seen.has(p.id) ? "1" : p.id.startsWith("mo-") ? "2" : "0";
    return digit === "0" || !stated(p.id) || flagged(p.id) || read(p) ? "0" : digit;
  }).join("");
}
