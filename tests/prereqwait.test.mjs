// Prerequisite waits (lib/submitstore.ts holdPrereqWait; claim opts.prereqWait, the job's SITE_PREREQ_WAIT_HOLD): a file
// deferred because its reduction is not on main is not claimed again while the site's index still does not show that
// reduction; released once it does; never holds a submission's other claimable files; nothing while the index is stale.
// Run: node --experimental-strip-types --no-warnings --test tests/prereqwait.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { D1SubmitStore, PREREQ_WAIT_SECONDS } from "../lib/submitstore.ts";

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const skip = !sqlite && "node:sqlite unavailable";
function d1(db) {
  const meta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: 1 } });
  const mk = (sql, args) => ({
    sql, bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => meta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*(SELECT|WITH\b(?![\s\S]*\bUPDATE\b))/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: { size_after: 1 } } : meta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const T = new Date("2026-12-25T20:00:00.000Z"), iso = (ms = 0) => new Date(T.getTime() + ms).toISOString();
const WAIT = (p) => `its prerequisite ${p} is not on main yet: tried again once it is`;
async function fresh() {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
  await s.init();
  return { db, s };
}
let seq = 0;
function file(db, sub, path, { state = "queued", reason = null, retry = null } = {}) {
  const n = ++seq;
  db.prepare(`INSERT OR IGNORE INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
    VALUES (?, 'h', ?, 'a', 'm', '', '', 'ed25519', 1, 1, 'live', '')`).run(sub, iso(-86400000));
  db.prepare(`INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
    VALUES (?, ?, 'h', ?, ?, ?, ?, '', '', '')`).run(n, iso(-86400000), path, "b".repeat(40), String(n).padStart(64, "0"), sub);
  db.prepare(`INSERT INTO sub_queue (seq, submission, state, reason, retry_at, updated_at) VALUES (?, ?, ?, ?, ?, ?)`)
    .run(n, sub, state, reason, retry, iso(-3600000));
  return n;
}
function index(db, files, syncedMsAgo = 60000) {
  db.prepare(`INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, gen) VALUES (1, ?1, ?2, ?2, 1)
    ON CONFLICT (k) DO UPDATE SET commit_sha = ?1, synced_at = ?2, observed_at = ?2, pending = NULL, gen = gen + 1`).run("c".repeat(40), iso(-syncedMsAgo));
  for (const p of files) db.prepare(`INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at, load_gen)
    VALUES (?, ?, NULL, ?, (SELECT load_gen FROM main_sync WHERE k = 1))`).run(p, "b".repeat(40), iso(-7200000));
}
const retry = (db, n) => db.prepare("SELECT retry_at FROM sub_queue WHERE seq = ?").get(n).retry_at;
const R = "reductions/x.R1.lean";

test("a due prerequisite wait whose reduction is not on main is moved on; released once the index shows it", { skip }, async () => {
  const { db, s } = await fresh();
  const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
  index(db, []);
  assert.deepEqual(await s.holdPrereqWait(T), { held: 1, due: 1 });
  assert.equal(retry(db, a), iso(PREREQ_WAIT_SECONDS * 1000));
  // not due again yet: untouched
  assert.deepEqual(await s.holdPrereqWait(new Date(T.getTime() + 60000)), { held: 0, due: 0 });
  // the reduction reaches the index: due again, not moved (claimable)
  index(db, [R]);
  const later = new Date(T.getTime() + (PREREQ_WAIT_SECONDS + 60) * 1000);
  assert.deepEqual(await s.holdPrereqWait(later), { held: 0, due: 1 });
  assert.equal(retry(db, a), iso(PREREQ_WAIT_SECONDS * 1000));
});

test("nothing is held while the index is missing, unpublished or stale", { skip }, async () => {
  const { db, s } = await fresh();
  const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
  assert.equal((await s.holdPrereqWait(T)).skipped, "index");
  index(db, [], 3 * 3600 * 1000);
  assert.equal((await s.holdPrereqWait(T)).skipped, "index");
  db.prepare("UPDATE main_sync SET commit_sha = '', synced_at = ? WHERE k = 1").run(iso(-60000));
  assert.equal((await s.holdPrereqWait(T)).skipped, "index");
  assert.equal(retry(db, a), iso(-60000));
});

test("a submission with another claimable file is never held; one whose other files wait too is held whole", { skip }, async () => {
  const { db, s } = await fresh();
  const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
  file(db, "s1", "proofs/y.lean");   // queued, claimable, no wait
  const b1 = file(db, "s2", "proofs/x.R1.H2.lean", { reason: WAIT(R), retry: iso(-60000) });
  const b2 = file(db, "s2", "proofs/z.R2.H1.lean", { reason: WAIT("reductions/z.R2.lean"), retry: iso(-120000) });
  const c1 = file(db, "s3", "proofs/x.R1.H3.lean", { reason: WAIT(R), retry: iso(-60000) });
  file(db, "s3", "proofs/w.lean", { state: "claimed" });   // held by a live claim (claim_until null < now is false): not claimable
  db.prepare("UPDATE sub_queue SET claim = 'c1', claim_until = ? WHERE seq = ?").run(iso(600000), seq);
  index(db, []);
  const out = await s.holdPrereqWait(T);
  assert.equal(retry(db, a), iso(-60000), "s1 has a claimable sibling: not held");
  assert.equal(retry(db, b1), iso(PREREQ_WAIT_SECONDS * 1000));
  assert.equal(retry(db, b2), iso(PREREQ_WAIT_SECONDS * 1000));
  assert.equal(retry(db, c1), iso(PREREQ_WAIT_SECONDS * 1000), "a sibling under a live claim is not claimable: held");
  assert.deepEqual(out, { held: 3, due: 4 });
});

test("other reasons, other states and statement waits are left alone", { skip }, async () => {
  const { db, s } = await fresh();
  const a = file(db, "s1", "proofs/a.lean", { reason: "an earlier open batch from another author (#12) has this file", retry: iso(-60000) });
  const b = file(db, "s2", "proofs/b.R1.H1.lean", { state: "claimed", reason: WAIT("reductions/b.R1.lean"), retry: iso(-60000) });
  const c = file(db, "s3", "proofs/c.lean", { reason: "its statements/c.lean waits", retry: iso(-60000) });
  index(db, []);
  assert.deepEqual(await s.holdPrereqWait(T), { held: 0, due: 0 });
  for (const n of [a, b, c]) assert.equal(retry(db, n), iso(-60000));
});

test("claim: with prereqWait a held wait is not handed out; without it, as before", { skip }, async () => {
  for (const on of [false, true]) {
    const { db, s } = await fresh();
    seq = 0;
    const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
    const b = file(db, "s2", "proofs/y.lean");
    for (const n of [a, b]) db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(String(n).padStart(64, "0"), "b".repeat(40));
    index(db, []);
    const got = await s.claim(10, 1 << 20, "c20261225200000a" + on, 600, T, iso(), on ? { prereqWait: true } : {});
    const seqs = got.map((f) => Number(f.seq)).sort();
    assert.deepEqual(seqs, on ? [b] : [a, b], `prereqWait ${on}`);
  }
});

test("a wait first claimed over a week ago is left to the job's week rule, and frees its submission", { skip }, async () => {
  const { db, s } = await fresh();
  const claimId = (msAgo) => "c" + iso(-msAgo).replace(/[-:T]/g, "").slice(0, 14) + "x";
  const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, ?)").run(claimId(8 * 86400000), a);
  const b1 = file(db, "s2", "proofs/x.R1.H2.lean", { reason: WAIT(R), retry: iso(-60000) });
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, ?)").run(claimId(86400000), b1);
  const b2 = file(db, "s2", "proofs/x.R1.H3.lean", { reason: WAIT(R), retry: iso(-60000) });
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, ?)").run(claimId(8 * 86400000), b2);
  const c = file(db, "s3", "proofs/x.R1.H4.lean", { reason: WAIT(R), retry: iso(-60000) });
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, ?)").run(claimId(86400000), c);
  index(db, []);
  const out = await s.holdPrereqWait(T);
  assert.equal(retry(db, a), iso(-60000), "week old: not held");
  assert.equal(retry(db, b1), iso(-60000), "its week-old sibling is claimable: not held");
  assert.equal(retry(db, b2), iso(-60000));
  assert.equal(retry(db, c), iso(PREREQ_WAIT_SECONDS * 1000), "a day old: held");
  assert.deepEqual(out, { held: 1, due: 2 });
});

test("a sibling wait under a lapsed claim is claimable: the submission is not held", { skip }, async () => {
  const { db, s } = await fresh();
  const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
  file(db, "s1", "proofs/x.R1.H2.lean", { state: "claimed", reason: WAIT(R) });
  db.prepare("UPDATE sub_queue SET claim = 'c1', claim_until = ? WHERE seq = ?").run(iso(-600000), seq);
  index(db, []);
  assert.deepEqual(await s.holdPrereqWait(T), { held: 0, due: 1 });
  assert.equal(retry(db, a), iso(-60000));
});

test("the due waits are read by due time from their own index", { skip }, async () => {
  const { db } = await fresh();
  const plan = db.prepare(`EXPLAIN QUERY PLAN SELECT q.seq FROM sub_queue q INDEXED BY sub_queue_prereq_wait
    WHERE q.state = 'queued' AND q.reason >= 'its prerequisite reductions/' AND q.reason < 'its prerequisite reductions0' AND q.retry_at <= ?
    ORDER BY q.retry_at, q.seq LIMIT 10`).all(iso()).map((r) => r.detail).join(" | ");
  assert.match(plan, /SEARCH q USING INDEX sub_queue_prereq_wait \(retry_at<\?\)/);
  assert.doesNotMatch(plan, /TEMP B-TREE/);
});

test("with fileWait, a proof sibling that waits behind an earlier receipt of its path frees nothing (review r1)", { skip }, async () => {
  const { db, s } = await fresh();
  const a = file(db, "s1", "proofs/x.R1.H1.lean", { reason: WAIT(R), retry: iso(-60000) });
  file(db, "s0", "proofs/y.lean");                 // (an earlier outstanding receipt of the sibling's path, another submission)
  file(db, "s1", "proofs/y.lean");                 // (the sibling: waits on its own under fileWait)
  index(db, []);
  // without fileWait the sibling is claimable, so the wait is not held (its submission's other files never wait for it)
  assert.deepEqual(await s.holdPrereqWait(T), { held: 0, due: 1 });
  assert.equal(retry(db, a), iso(-60000));
  // with fileWait it is claimed by nobody now: the wait is held
  assert.deepEqual(await s.holdPrereqWait(T, true), { held: 1, due: 1 });
  assert.equal(retry(db, a), iso(PREREQ_WAIT_SECONDS * 1000));
});
