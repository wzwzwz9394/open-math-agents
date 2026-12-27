// Acceptance credit survives requeue, through the actual display readers (no server/socket).
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }",
  "@/lib/submitenv": "export const submitStore = () => globalThis.__pointsStore;",
  "@/lib/acceptenv": "export const acceptCreditAtAcceptance = () => !globalThis.__pointsFinal; export const acceptHoldsEnv = () => ({ credit: false, kill: false, db: globalThis.__pointsDb });",
  "@/lib/desk": "export const guarded = f => f; export const json = (b, s) => Response.json(b, {status: s});",
  "@/lib/db": `export const deskOnline = true, verdict2 = a => globalThis.__award(a);
    export const getStepsStrict = async () => [], registerReduction = () => { throw Error('unexpected reduction'); };
    export const logEvent = (...args) => globalThis.__pointsEvent(...args);`,
  "@/lib/catalog": "export const getProblem = id => ({ id, kind: 'open', difficulty: 5 });",
  "@/lib/ghoidc": `export const verifyWorkflowToken = async () => ({ repository: 'fixture/repo',
    workflow_ref: 'fixture/repo/.github/workflows/batch-pr.yml@refs/heads/main' });`,
  "@/lib/team": "export const creditCandidates = async () => [], verdict3 = () => { throw Error('unexpected team'); };",
  "@/lib/stepinfo": "export const reductionFile = () => { throw Error('unexpected step'); };",
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
  "next/server": "export const NextResponse = {json: (b, init) => Response.json(b, init)};",
};
registerHooks({
  resolve(s, ctx, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (!s.startsWith("@/")) return next(s, ctx);
    const json = s.endsWith(".json");
    const result = next(new URL(`../${s.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, ctx, next) {
    return url.startsWith("stub:") ? { format: "module", source: STUBS[url.slice(5)], shortCircuit: true } : next(url, ctx);
  },
});
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { acceptShadow, parseAcceptFiles, ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetAcceptUnmirrored,
  resetPrLedgerSchema } = await import("../lib/acceptshadow.ts");
const { computeWorld, extraCredits, mergeBoard, mergeProfile } = await import("../lib/ledgercore.ts");
const { takenView } = await import("../lib/taken-core.ts");
const { ledgerStatus } = await import("../lib/ledgerstatus.ts");
const { isShorter, normLen } = await import("../lib/mainindex.ts");
const receiptRoute = await import("../app/r/[seq]/route.ts");
const verdictRoute = await import("../app/api/verdict/route.ts");
globalThis.fetch = async () => { throw Error("unexpected network request"); };

function d1(db) {
  const mk = (sql, args = []) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => /^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args),
  });
  return { prepare: sql => mk(sql), async batch(stmts) {
    db.exec("BEGIN");
    try { const r = stmts.map(s => s._run()); db.exec("COMMIT"); return r; }
    catch (e) { db.exec("ROLLBACK"); throw e; }
  } };
}

const NOW = new Date("2026-12-24T00:00:00Z"), AT = NOW.toISOString(), PATH = "proofs/requeue.lean";
async function acceptedFixture(t, creditFinal = false) {
  resetAcceptSchema(); resetAcceptUnmirrored(); resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:"); t.after(() => db.close());
  const dbx = d1(db), store = new D1SubmitStore(dbx, { creditFinal });
  globalThis.__pointsStore = store;
  globalThis.__pointsFinal = creditFinal;
  await store.init(); await ensureAcceptSchema(dbx); await ensurePrLedgerSchema(dbx);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(AT, PATH, "b".repeat(40), "a".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', 'claim-a', ?, ?)").run(AT, AT);
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (1, 'claim-a', ?, ?, 'production-key', 1, ?, ?, 1, 1)`).run(PATH, "a".repeat(64), AT, AT);
  await dbx.batch(store.acceptCreditStmts(1, "claim-a", NOW));
  return { db, dbx, store };
}

for (const creditFinal of [false, true]) for (const finish of ["accepted", "landed"]) test(`FINAL=${creditFinal}: displayed credit survives requeue, stale recheck and ${finish} without duplication`, async t => {
  const { db, dbx, store } = await acceptedFixture(t, creditFinal);
  if (creditFinal) {
    // Legacy at-acceptance credit survives an upgrade to FINAL.
    db.prepare("UPDATE sub_queue SET credit = 'ok', landed_at = ?").run(AT);
    db.prepare("UPDATE sub_accept SET credited_at = ?").run(AT);
  } else await store.credit([{ seq: 1, credit: "ok" }], NOW);

  // Profile/board points come from the separate desk credit service, not sub_queue.
  // Seed its already-awarded response; exercise the production ledger merge on every read.
  const solution = { problem_id: "requeue", handle: "alice", polarity: "proof", pr_url: `https://lefttosolve.com/r/1#${PATH}`,
    agent: "ag", model: "mo", points: 37, created_at: AT, contributors: null };
  const world = computeWorld([], () => undefined, new Map(), "fixture/repo");
  const readViews = async () => {
    const solved = [solution], extra = extraCredits(world, solved);
    const profile = mergeProfile({ handle: "alice", points: 37, solutions: solved, events: [], live: [], claims: 0 }, "alice", world, solved, extra);
    const board = mergeBoard([{ handle: "alice", points: 37, solved: 1, disproofs: 0, claims: 0, handed_back: 0,
      agent: "ag", model: "mo", last_seen: AT }], NOW.getTime(), solved, NOW.getTime(), extra, world);
    const holds = (await store.deskFinalHolds(true)).holds;
    // A requeued receipt's window hold still reserves its place while its final hold is released.
    for (const [path, entries] of await store.deskWindowHolds([PATH], 1, AT)) {
      if (!holds.has(path)) holds.set(path, entries[0]);
    }
    const onMain = world.ids;
    const taken = takenView(["requeue"], "bob", new Map(), onMain, "fixture/repo", holds, NOW.getTime(), new Set(), true).requeue;
    const receipt = await (await receiptRoute.GET(new Request("https://example.test/r/1"), { params: Promise.resolve({ seq: "1" }) })).json();
    const hour = (await ledgerStatus(dbx, { shadow: true, credit: true, creditFinal, kill: false, versionId: null }, NOW)).would_credit_last_hour;
    assert.ok(taken?.taken);
    // Pending holds quote no points; copy warnings still promise zero.
    // /r exposes settlement only after the mirror is final, and never a points total.
    const copyPoints = taken.hint.match(/(\d+) points/)?.[1] ?? (taken.hint.includes("earns nothing") ? "0" : null);
    if (copyPoints === null) assert.match(taken.hint, /waiting to land|checked/);
    assert.equal("points" in taken, false);
    assert.equal("points" in receipt, false);
    if ("credit" in receipt) assert.equal(receipt.credit, "ok");
    assert.equal(receipt.seq, 1);
    if (copyPoints !== null) assert.equal(Number(copyPoints), 0);
    return { points: { profile: profile.points, leaderboard: board[0].points },
      profileRows: profile.solutions.length, receipt, hour };
  };
  const before = await readViews();
  assert.deepEqual(before.points, { profile: 37, leaderboard: 37 });
  assert.deepEqual([before.hour.would_credit, before.hour.credited], [1, 1]);
  const credit = () => ({ ...db.prepare("SELECT q.credit, a.would_credit FROM sub_queue q JOIN sub_accept a USING (seq)").get() });
  const originalCredit = credit();
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  assert.equal(await store.mirrorRequeue([identity], "basis changed: tools/lint.py", NOW), 1);
  const check = async state => {
    const after = await readViews();
    assert.deepEqual(after.points, before.points, "every displayed point value stays exactly the same");
    assert.deepEqual(after.hour, before.hour, "ledger-status credit counts neither drop nor double");
    assert.equal(after.profileRows, 1);
    assert.equal(after.receipt.state, state);
    assert.equal(after.receipt.entryHash, before.receipt.entryHash);
  };
  await check("queued");
  assert.deepEqual(credit(), originalCredit);
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'claim-b', claim_until = ?").run(AT);
  const env = "e".repeat(40);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)")
    .run(env, AT, new Date(NOW.getTime() - 3 * 3600_000).toISOString());
  const files = parseAcceptFiles([{ seq: 1, path: PATH, sha256: "a".repeat(64), gitBlob: "b".repeat(40),
    envCommit: env, verdict: "accepted", prereqs: [], admit: "ok", admitAt: env,
    envOnMain: { env, main: env }, replacesBlob: null, receipt: { key_id: "production-key" } }]);
  const deps = { creditFinal, maxAgeMs: 30 * 60_000, live: (seq, claim, now) => store.acceptCreditStmts(seq, claim, now),
    verify: async () => ({ ok: true, record: { key_id: "production-key", seq: 1, verdict: "accepted", prereqs: [],
      checker_sha256: "c".repeat(64) } }) };
  for (const retained of ["owed", "ok"]) {
    db.prepare("UPDATE sub_queue SET credit = ?").run(retained);
    const [recheck] = await acceptShadow(dbx, "claim-b", files, NOW, deps);
    assert.equal(recheck.wouldCredit, false, "recheck eligibility remains independent of retained credit");
    assert.ok(recheck.refuse.includes("index_stale"));
    assert.equal(recheck.refuse.some(r => r.startsWith("mirror:")), false);
    assert.deepEqual(credit(), { credit: retained, would_credit: 0 });
    await check("queued"); // /r exposes claimed rows as queued.
  }
  db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(AT);
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(AT, AT, AT);
  const { live: _live, ...shadowOnly } = deps; // OMA_ACCEPT_CREDIT off or unarmed.
  for (const retained of ["owed", "ok"]) {
    db.prepare("UPDATE sub_queue SET credit = ?").run(retained);
    const [recheck] = await acceptShadow(dbx, "claim-b", files, NOW, shadowOnly);
    assert.equal(recheck.wouldCredit, true);
    assert.equal(recheck.credited, false);
    assert.deepEqual({ ...db.prepare("SELECT mirror_state, refuse_reason FROM sub_accept").get() },
      { mirror_state: null, refuse_reason: null });
    assert.deepEqual(credit(), { credit: retained, would_credit: 1 });
    await check("queued");
  }
  if (finish === "accepted") {
    const [reaccepted] = await acceptShadow(dbx, "claim-b", files, NOW, deps);
    assert.equal(reaccepted.accepted, true);
    assert.equal(reaccepted.credited, db.prepare("SELECT credited_at FROM sub_accept").get().credited_at !== null, "credited by the row's own record (r10-1)");
    await check("accepted");
    assert.equal(await store.mirrored([{ ...identity, claim: "claim-b", hzKeyId: "production-key", hzSeq: 1 }], "c".repeat(40), NOW), 1);
    assert.equal(await store.mirrored([{ ...identity, claim: "claim-b", hzKeyId: "production-key", hzSeq: 1 }], "c".repeat(40), NOW), 0);
  } else {
    await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: "c".repeat(40) }], NOW);
  }
  assert.equal(credit().credit, "ok", "finishing a requeued row never schedules its awarded credit again");
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  // Landing's ledger entry and the existing desk credit name the SAME receipt.
  world.ids.add("requeue"); world.firsts.set("requeue", solution); world.byHandle.set("alice", [solution]);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
});

for (const finish of ["accepted", "landed"]) test(`sweep award, mirror requeue, delayed ok and ${finish} award exactly once`, async t => {
  const { db, dbx, store } = await acceptedFixture(t);
  globalThis.__pointsDb = dbx;
  // The external desk boundary appends every award; no dedupe hides a repeated verdict call.
  db.exec("CREATE TABLE oma_credit_awards (points INTEGER NOT NULL, args TEXT NOT NULL)");
  globalThis.__award = async args => {
    db.prepare("INSERT INTO oma_credit_awards VALUES (?, ?)").run(args.points, JSON.stringify(args));
    return { ok: true };
  };
  const env = "e".repeat(40), landed = "c".repeat(40), source = "theorem OMA.proof : True := trivial\n";
  db.prepare("UPDATE sub_accept SET env_commit = ?").run(env);
  // (the catalogue of its env_commit confirmed on main after the acceptance: lib/submitstore.ts ACCEPT_CATALOGUE_CONFIRMED)
  db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, catalogue) VALUES (?, ?, ?, ?)")
    .run(env, AT, AT, `content/proposals=${"1".repeat(40)};content/physics/problems=-`);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit) VALUES (1, ?, ?, ?, ?)")
    .run(env, AT, new Date(NOW.getTime() + 600_000).toISOString(), env);
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)")
    .run("a".repeat(64), "b".repeat(40), source.length, source);
  const verdict = async mergeSha => {
    const res = await verdictRoute.POST(new Request("https://example.test/api/verdict", {
      method: "POST", body: JSON.stringify({ receipt: 1, mergeSha, oidc: "fixture-token" }),
    }));
    assert.equal(res.status, 200);
    return res.json();
  };
  const [owed] = await store.owed(NOW, 10, true);
  assert.equal(owed.seq, 1);
  assert.deepEqual(await verdict(owed.landedSha), { ok: true });
  const awards = () => db.prepare("SELECT * FROM oma_credit_awards").all();
  const original = awards();
  assert.equal(original.length, 1);
  assert.ok(original[0].points > 0);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  assert.equal(await store.mirrorRequeue([identity], "basis changed", NOW), 1);
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 1, "persist the in-flight award acknowledgement while queued");
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0, "acknowledgement is idempotent");
  assert.deepEqual({ ...db.prepare("SELECT state, credit, credit_due FROM sub_queue").get() },
    { state: "queued", credit: "ok", credit_due: null });
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'claim-b', claim_until = ?").run(AT);
  if (finish === "accepted") await dbx.batch(store.acceptCreditStmts(1, "claim-b", NOW));
  else await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: landed }], NOW);
  assert.equal(db.prepare("SELECT state FROM sub_queue").get().state, finish);
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  assert.deepEqual(await verdict(finish === "accepted" ? env : landed), { ok: true, already_credited: true });
  assert.deepEqual(awards(), original, "one append-only award and unchanged points after either finish");
});

test("queued credit only acknowledges ok for an existing credit label", async t => {
  const { db, store } = await acceptedFixture(t);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  await store.mirrorRequeue([identity], "basis changed", NOW);
  for (const credit of ["owed", "held", "withheld", "refused"]) {
    assert.equal(await store.credit([{ seq: 1, credit }], NOW), 0);
    assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, "owed");
  }
  db.exec("UPDATE sub_queue SET credit = NULL");
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0);
  assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, null);
});

async function samePathFixture(t, creditFinal = true) {
  const f = await acceptedFixture(t, creditFinal), { db, dbx, store } = f;
  globalThis.__pointsDb = dbx;
  const env = "e".repeat(40), landed = "f".repeat(40), later = "d".repeat(40);
  const long = "theorem OMA.proof : True := by\n  have first : True := True.intro\n  have second : True := first\n  exact second\n";
  const short = "theorem OMA.proof : True := trivial\n";
  db.exec("CREATE TABLE oma_credit_awards (points INTEGER NOT NULL, args TEXT NOT NULL)");
  globalThis.__award = async args => {
    // Append every call: neither URL deduplication nor a mock ledger can hide a duplicate award.
    db.prepare("INSERT INTO oma_credit_awards VALUES (?, ?)").run(args.points, JSON.stringify(args));
    return { ok: true };
  };
  const events = [];
  globalThis.__pointsEvent = async (...args) => { events.push(args); return { ok: true }; };
  db.prepare("UPDATE sub_accept SET env_commit = ? WHERE seq = 1").run(env);
  for (const [sha, blob, content] of [["a".repeat(64), "b".repeat(40), long], ["2".repeat(64), "2".repeat(40), short]])
    db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, content.length, content);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)").run(env, AT, AT);
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(AT, AT, AT);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  const addR2 = () => {
    db.prepare("INSERT INTO sub_submissions VALUES ('sub2', 'bob', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
    db.prepare("INSERT INTO sub_receipts VALUES (2, ?, 'bob', ?, ?, ?, 'sub2', 'd', 'p', 'h')").run(AT, PATH, "2".repeat(40), "2".repeat(64));
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (2, 'sub2', 'claimed', 'claim-r2', ?, ?)").run(AT, AT);
  };
  const acceptR2 = async () => {
    const files = parseAcceptFiles([{ seq: 2, path: PATH, sha256: "2".repeat(64), gitBlob: "2".repeat(40), envCommit: env,
      verdict: "accepted", prereqs: [], admit: "ok", admitAt: env, envOnMain: { env, main: env }, replacesBlob: null,
      receipt: { key_id: "production-key" } }]);
    const [result] = await acceptShadow(dbx, "claim-r2", files, NOW, { creditFinal, maxAgeMs: 1800000,
      live: (seq, claim, now) => store.acceptCreditStmts(seq, claim, now),
      verify: async () => ({ ok: true, record: { key_id: "production-key", seq: 2, verdict: "accepted", prereqs: [], checker_sha256: "c".repeat(64) } }) });
    assert.deepEqual([result.accepted, result.credited, result.refuse], [true, !creditFinal, []]);
    return { seq: 2, claim: "claim-r2", hzKeyId: "production-key", hzSeq: 2, acceptedAt: AT };
  };
  const verdict = async (seq, mergeSha, status, expectedStatus = 200) => {
    const res = await verdictRoute.POST(new Request("https://example.test/api/verdict", {
      method: "POST", body: JSON.stringify({ receipt: seq, mergeSha, status, oidc: "fixture-token" }),
    }));
    assert.equal(res.status, expectedStatus);
    return res.json();
  };
  const awards = () => db.prepare("SELECT args FROM oma_credit_awards").all().map(x => JSON.parse(x.args));
  return { ...f, env, landed, later, long, short, events, identity, addR2, acceptR2, verdict, awards };
}

for (const creditFinal of [true, false])
test(`FINAL=${creditFinal}: an acceptance requeued and rejected, then another acceptance landed`, async t => {
  const f = await samePathFixture(t, creditFinal), { db, store } = f;
  if (creditFinal) {
    assert.equal(db.prepare("SELECT would_credit FROM sub_accept WHERE seq = 1").get().would_credit, 1);
    assert.deepEqual({ ...db.prepare("SELECT credit, landed_at FROM sub_queue WHERE seq = 1").get() }, { credit: null, landed_at: null });
    await f.verdict(1, f.env, undefined, 409);
    assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0);
    assert.deepEqual(f.awards(), [], "r1 was only provisionally accepted: it never held paid credit");
  } else {
    // (as main: paid once main, observed after the acceptance, still has the env_commit's catalogue)
    db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, catalogue) VALUES (?, ?, ?, ?)")
      .run(f.env, AT, AT, "content/proposals=" + "1".repeat(40) + ";content/physics/problems=-");
    db.prepare("UPDATE main_sync SET obs_commit = commit_sha, pending = NULL, observed_at = ? WHERE k = 1").run(new Date(NOW.getTime() + 3600_000).toISOString());
    assert.deepEqual(await f.verdict(1, f.env), { ok: true });
    assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 1);
    db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(AT);   // (the index as the next acceptance sees it)
  }
  assert.equal(await store.mirrorRequeue([f.identity], "basis changed", NOW), 1);
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'reject-r1', claim_until = ? WHERE seq = 1").run(AT);
  assert.deepEqual(await store.report("reject-r1", [{ seq: 1, outcome: "rejected", reason: "recheck failed" }], NOW), [{ seq: 1, ok: true }]);
  assert.equal(db.prepare("SELECT credit FROM sub_queue WHERE seq = 1").get().credit, creditFinal ? null : "ok");
  f.addR2();
  const r2 = await f.acceptR2();
  if (creditFinal) assert.deepEqual(await store.owed(NOW, 10, true), []);
  assert.equal(await store.mirrored([r2], f.landed, NOW), 1);
  const [owed] = await store.owed(NOW, 10, true);
  assert.equal(owed.seq, 2);
  assert.deepEqual(await f.verdict(2, owed.landedSha), { ok: true });
  assert.equal(await store.credit([{ seq: 2, credit: "ok" }], NOW), 1);
  assert.deepEqual(await f.verdict(2, owed.landedSha), { ok: true, already_credited: true });
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  const awards = f.awards();
  assert.deepEqual(awards.map(x => x.handle), creditFinal ? ["bob"] : ["alice", "bob"],
    "with final credit off, payment is main's");
  assert.ok(awards.every(x => x.points > 0));
  assert.ok(awards.at(-1).pr.includes(`/r/2#${PATH}`));
  assert.deepEqual(f.events, []);
});

test("FINAL: rejected shadow would_credit never blocks r2 acceptance, landing or payment", async t => {
  const f = await samePathFixture(t), { db, store } = f;
  // An old shadow-only decision has no acceptance or landing provenance.
  db.exec("UPDATE sub_queue SET state = 'rejected', claim = NULL WHERE seq = 1; UPDATE sub_accept SET mirror_state = NULL WHERE seq = 1");
  assert.deepEqual({ ...db.prepare("SELECT would_credit, credited_at FROM sub_accept WHERE seq = 1").get() }, { would_credit: 1, credited_at: null });
  f.addR2();
  const r2 = await f.acceptR2();
  assert.equal(await store.mirrored([r2], f.landed, NOW), 1);
  assert.deepEqual((await store.owed(NOW, 10, true)).map(x => x.seq), [2]);
  assert.deepEqual(await f.verdict(2, f.landed), { ok: true });
  assert.equal(await store.credit([{ seq: 2, credit: "ok" }], NOW), 1);
  assert.deepEqual(f.awards().map(x => x.handle), ["bob"]);
});

test("FINAL: duplicate finality clears provisional labels and retains its owner after FINAL is disabled", async t => {
  const f = await samePathFixture(t), { db, dbx, store } = f;
  f.addR2();
  // Historical/racing acceptances: admission normally prevents two pending rows on the same path.
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    SELECT 2, 'claim-r2', path, ?, env_commit, key_id, sig_ok, accepted_at, updated_at, 1, 1 FROM sub_accept WHERE seq = 1`).run("2".repeat(64));
  await dbx.batch(store.acceptCreditStmts(2, "claim-r2", NOW));
  db.exec("UPDATE sub_queue SET credit = 'owed'");
  assert.equal(await store.mirrored([f.identity], f.landed, NOW), 1);
  assert.equal(await store.mirrored([{ ...f.identity, seq: 2, claim: "claim-r2" }], f.landed, NOW), 1);
  assert.deepEqual({ ...db.prepare("SELECT credit, landed_at FROM sub_queue WHERE seq = 2").get() }, { credit: null, landed_at: null });
  for (const creditFinal of [true, false]) {
    const current = new D1SubmitStore(dbx, { creditFinal });
    globalThis.__pointsStore = current;
    globalThis.__pointsFinal = creditFinal;
    assert.deepEqual((await current.owed(NOW, 10, true)).map(x => x.seq), [1]);
    assert.deepEqual(await f.verdict(2, f.landed), { ok: true, already_credited: true });
    assert.deepEqual(f.awards(), []);
  }
  assert.deepEqual(await f.verdict(1, f.landed), { ok: true });
  assert.equal(await globalThis.__pointsStore.credit([{ seq: 1, credit: "ok" }], NOW), 1);
  assert.deepEqual(f.awards().map(x => x.handle), ["alice"]);
});

for (const payment of ["paid", "owed", "held", "delayed ok"])
test(`FINAL: r1 landed and ${payment}, then shorter r2 lands without blocking r1's award`, async t => {
  const f = await samePathFixture(t), { db, store } = f;
  assert.equal(await store.mirrored([f.identity], f.landed, NOW), 1);
  if (payment === "paid" || payment === "delayed ok") {
    assert.deepEqual(await f.verdict(1, f.landed), { ok: true });
    if (payment === "paid") assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 1);
  } else if (payment === "held") {
    assert.equal(await store.credit([{ seq: 1, credit: "held", due: AT }], NOW), 1);
  }
  const original = f.awards();
  f.addR2();
  assert.ok(isShorter(normLen(f.long), normLen(f.short)), "r2 satisfies main's 5% and 20-character shortening rule");
  const later = new Date(NOW.getTime() + 60_000);
  assert.deepEqual(await store.report("claim-r2", [{ seq: 2, outcome: "landed", sha: f.later }], later), [{ seq: 2, ok: true }]);
  assert.deepEqual((await store.owed(later, 10, true)).map(x => x.seq).sort((a, b) => a - b), payment === "paid" ? [2] : [1, 2],
    "later owed rows cannot block the original owner or the shorter-proof event");
  assert.deepEqual((await store.owed(later, 10)).map(x => x.seq), [2]);
  assert.deepEqual(await f.verdict(2, f.later, "modified"), { ok: true });
  assert.equal(await store.credit([{ seq: 2, credit: "ok" }], later), 1);
  assert.deepEqual(f.events, [["shorter", "requeue", "bob", `https://lefttosolve.com/r/2#${PATH}`]]);
  assert.deepEqual(f.awards(), original, "the shorter-proof event pays nothing");
  if (payment !== "paid") {
    assert.deepEqual((await store.owed(later, 10, true)).map(x => x.seq), [1]);
    if (payment !== "delayed ok") assert.deepEqual(await f.verdict(1, f.landed), { ok: true });
    assert.equal(await store.credit([{ seq: 1, credit: "ok" }], later), 1, "persist even an in-flight acknowledgement after r2 landed");
  }
  assert.deepEqual(await f.verdict(1, f.landed), { ok: true, already_credited: true });
  assert.deepEqual(f.awards().map(x => x.handle), ["alice"]);
  assert.deepEqual(db.prepare("SELECT credit FROM sub_queue ORDER BY seq").all().map(x => x.credit), ["ok", "ok"]);
  assert.deepEqual(await store.owed(later, 10, true), []);
});

test("FINAL: a delayed first-landing report keeps the solve after a later shortening was settled", async t => {
  const f = await samePathFixture(t), { db, store } = f;
  f.addR2();
  assert.ok(isShorter(normLen(f.long), normLen(f.short)));
  const later = new Date(NOW.getTime() + 60_000), recovered = new Date(NOW.getTime() + 120_000);
  assert.deepEqual(await store.report("claim-r2", [{ seq: 2, outcome: "landed", sha: f.later }], later), [{ seq: 2, ok: true }]);
  assert.deepEqual(await f.verdict(2, f.later, "modified"), { ok: true });
  assert.equal(await store.credit([{ seq: 2, credit: "ok" }], later), 1);
  assert.deepEqual(f.awards(), []);
  assert.deepEqual(f.events, [["shorter", "requeue", "bob", `https://lefttosolve.com/r/2#${PATH}`]]);

  // r1 really landed first; only its mirror report was lost. Recovery supplies that original commit time.
  assert.equal(await store.mirrored([f.identity], f.landed, recovered, AT), 1);
  assert.deepEqual({ ...db.prepare("SELECT credit, landed_at FROM sub_queue WHERE seq = 1").get() }, { credit: "owed", landed_at: AT });
  assert.deepEqual((await store.owed(recovered, 10, true)).map(x => [x.seq, x.landedSha]), [[1, f.landed]]);
  assert.equal((await store.receiptForCredit(1)).pathCredited, false);
  assert.deepEqual(await f.verdict(1, f.landed), { ok: true });
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], recovered), 1);
  assert.equal(await store.mirrored([f.identity], f.landed, recovered, AT), 0);
  assert.deepEqual(await f.verdict(1, f.landed), { ok: true, already_credited: true });
  assert.deepEqual(f.awards().map(x => x.handle), ["alice"]);
  assert.equal(f.events.length, 1);
  assert.deepEqual(await store.owed(recovered, 10, true), []);
});

for (const commit of ["before the mirror", "after the mirror", "not reported"])
test(`FINAL: an ordinary landing reported after the mirror's landing is dated by its commit (${commit})`, async t => {
  const f = await samePathFixture(t), { db, store } = f;
  f.addR2();
  // r2 lands at T1 (an ordinary landing), the path goes, r1's mirror adds it again at T2; r2's report reaches the site
  // only at T3, after T2, and is paid first. r2 owns the path when its commit came before T2.
  const T1 = new Date(NOW.getTime() + 30_000).toISOString(), T2 = new Date(NOW.getTime() + 60_000).toISOString();
  const T3 = new Date(NOW.getTime() + 120_000), later = new Date(NOW.getTime() + 90_000).toISOString();
  const committedAt = commit === "before the mirror" ? T1 : commit === "after the mirror" ? later : undefined;
  assert.deepEqual(await store.report("claim-r2", [{ seq: 2, outcome: "landed", sha: f.later, ...(committedAt ? { committedAt } : {}) }], T3), [{ seq: 2, ok: true }]);
  assert.deepEqual(db.prepare("SELECT at FROM sub_landed_commit WHERE seq = 2").all().map((x) => x.at), committedAt ? [committedAt] : []);
  assert.equal(db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 2").get().landed_at, T3.toISOString(), "landed_at stays the report's time");
  assert.deepEqual(await f.verdict(2, f.later, "added"), { ok: true });
  assert.equal(await store.credit([{ seq: 2, credit: "ok" }], T3), 1);
  assert.equal(await store.mirrored([f.identity], f.landed, T3, T2), 1, "the mirror's finality is latched either way");
  const owner = commit === "before the mirror";
  assert.deepEqual({ ...db.prepare("SELECT credit, landed_at FROM sub_queue WHERE seq = 1").get() },
    owner ? { credit: null, landed_at: null } : { credit: "owed", landed_at: T2 });
  assert.deepEqual((await store.owed(T3, 10, true)).map((x) => x.seq), owner ? [] : [1]);
  // (a second report of the same landing keeps the first commit time)
  await store.report("claim-r2", [{ seq: 2, outcome: "landed", sha: f.later, committedAt: T2 }], T3);
  assert.deepEqual(db.prepare("SELECT at FROM sub_landed_commit WHERE seq = 2").all().map((x) => x.at), [committedAt ?? T2]);
});

test("an ordinary added-file landing after a settled one is paid as main pays it, FINAL off or on", async t => {
  for (const creditFinal of [false, true]) {
    const f = await samePathFixture(t, creditFinal), { db, store } = f;
    t.mock.method(globalThis, "fetch", async () => new Response(f.short));
    assert.equal(await store.mirrored([f.identity], f.landed, NOW, AT), 1);
    const [r1] = await store.owed(NOW, 10, true);
    assert.deepEqual(await f.verdict(1, r1.landedSha), { ok: true });
    assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 1);
    db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 0)").run(PATH, "b".repeat(40));
    db.prepare("DELETE FROM main_files WHERE path = ?").run(PATH);
    f.addR2();
    const later = new Date(NOW.getTime() + 60_000);
    assert.deepEqual(await store.report("claim-r2", [{ seq: 2, outcome: "landed", sha: f.later }], later), [{ seq: 2, ok: true }]);
    for (const withAccepted of [false, true])
      assert.deepEqual((await store.owed(later, 10, withAccepted)).map(x => [x.seq, x.landedSha]), [[2, f.later]]);
    assert.deepEqual(await f.verdict(2, f.later, "added"), { ok: true });
    assert.equal(await store.credit([{ seq: 2, credit: "ok" }], later), 1);
    assert.deepEqual(f.awards().map(x => x.handle), ["alice", "bob"]);
    assert.ok(f.awards().every(x => x.points > 0));
    assert.deepEqual(f.events, []);
  }
});
