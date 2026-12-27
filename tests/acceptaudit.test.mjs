import { mirrorAcceptances } from "./mirror_identity.mjs";
// The after-the-fact audit of final mirror credit (tools/accept_audit.py, tools/accept_audit.sql; Julian, 19 Dec
// 13:36Z) on fixtures built on the store's real schema (lib/submitstore.ts SCHEMA, lib/acceptshadow.ts ACCEPT_SCHEMA,
// PR_LEDGER_SCHEMA) in SQLite files: a clean fixture passes (exit 0); each violation class is flagged (exit 1), among
// them Codex's two cases the red alert missed (a same-byte external landing; a different-byte landing after the outcome
// fill); the file is never written; the D1 JSON path gives the same answer and fails closed when a check is missing.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptaudit.test.mjs   (Node 22.13+, python3)
import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { PR_LEDGER_SCHEMA, ensureAcceptSchema } from "../lib/acceptshadow.ts";

const TOOL = new URL("../tools/accept_audit.py", import.meta.url).pathname;
const NOW = "2026-12-19T12:00:00Z";
const OLD = "2026-12-18T00:00:00.000Z", RECENT = "2026-12-19T11:00:00.000Z", LATER = "2026-12-18T06:00:00.000Z";
const B = (c) => c.repeat(40);
const dir = mkdtempSync(join(tmpdir(), "acceptaudit-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));

function d1(db) {
  const mk = (sql, a) => ({ bind: (...b) => mk(sql, b), first: async () => db.prepare(sql).get(...a) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...a) }), run: async () => db.prepare(sql).run(...a), _run: () => db.prepare(sql).run(...a) });
  return { prepare: (sql) => mk(sql, []), batch: async (s) => s.map((x) => x._run()) };
}
let n = 0;
async function fixture(build) {
  const file = join(dir, `f${++n}.sqlite`);
  const db = new DatabaseSync(file);
  const dbx = d1(db);
  const store = new D1SubmitStore(dbx, { creditFinal: true });
  await store.init();
  await ensureAcceptSchema(dbx);
  for (const q of PR_LEDGER_SCHEMA) db.exec(q);
  db.prepare("INSERT OR REPLACE INTO main_sync (k, commit_sha, synced_at, gen, load_gen) VALUES (1, ?, ?, 3, 2)").run("c".repeat(40), OLD);
  const f = {
    db, store,
    // a receipt and its queue row
    receipt(seq, path, blob, state, { credit = null, landedAt = null } = {}) {
      db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, OLD, path, blob, "e".repeat(64));
      db.prepare("INSERT INTO sub_queue (seq, submission, state, credit, landed_at, updated_at) VALUES (?, 'sub1', ?, ?, ?, ?)").run(seq, state, credit, landedAt, OLD);
    },
    // a sub_accept row: live (pending or final mirror state) or shadow (would_credit, sub_accept_double)
    accept(seq, path, blob, { live = false, mirror = null, mirrorSha = null, outcome = null, at = OLD } = {}) {
      db.prepare(`INSERT INTO sub_accept (seq, path, sha256, git_blob, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, mirror_sha, outcome)
        VALUES (?, ?, ?, ?, ?, ?, 1, 1, ?, ?, ?)`).run(seq, path, "e".repeat(64), blob, at, at, live ? (mirror ?? "pending") : null, mirrorSha, outcome);
      if (!live) db.prepare("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)").run(seq, at);
    },
    main(path, blob) { db.prepare("INSERT OR REPLACE INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(path, blob); },
    pr(path, pr, blob, filingAt = LATER) {
      db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, ?, 1, ?, 1, ?)").run(path, filingAt, pr, blob, OLD);
    },
  };
  // the clean baseline: a live row mirrored (main has its bytes), a shadow row whose receipt landed with its credit,
  // a path the accept never touched (its own PR and receipts: not audited)
  f.receipt(1, "proofs/a.lean", B("a"), "accepted", { credit: "owed" }); f.accept(1, "proofs/a.lean", B("a"), { live: true, mirror: "done", mirrorSha: B("1") }); f.main("proofs/a.lean", B("a"));
  f.receipt(2, "proofs/b.lean", B("b"), "landed", { credit: "ok", landedAt: LATER }); f.accept(2, "proofs/b.lean", B("b"), { outcome: "landed" }); f.main("proofs/b.lean", B("b"));
  f.receipt(3, "proofs/z.lean", B("3"), "landed", { credit: "ok" }); f.receipt(4, "proofs/z.lean", B("4"), "landed", { credit: "ok" }); f.pr("proofs/z.lean", 77, B("5")); f.main("proofs/z.lean", B("5"));
  await build(f);
  db.close();
  return file;
}
const sha = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
function run(args) {
  const r = spawnSync("python3", ["-I", TOOL, ...args, "--now", NOW], { encoding: "utf8" });
  return { code: r.status, out: r.stdout ? JSON.parse(r.stdout) : null, err: r.stderr };
}
const flags = (out) => out.violations.map((v) => [v.kind, v.path, v.seq]);

test("a clean fixture passes (exit 0); a recent row not mirrored yet is pending, not a violation; the file is never written", async () => {
  const file = await fixture((f) => { f.receipt(10, "proofs/r.lean", B("r"), "accepted"); f.accept(10, "proofs/r.lean", B("r"), { live: true, at: RECENT }); });
  const before = sha(file);
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 0, r.err);
  assert.equal(r.out.ok, true);
  assert.deepEqual(r.out.violations, []);
  assert.deepEqual(r.out.pending.map((v) => [v.kind, v.seq]), [["waiting_to_land", 10]]);
  assert.deepEqual(r.out.stats, { live: "1 rows, 1 paths", shadow: "1 rows, 1 paths", waiting: "1 rows, 1 paths" });
  assert.equal(sha(file), before, "read only");
});

test("multi_credit: a path finalized by the mirror and landed again by another receipt with a credit", async () => {
  const file = await fixture((f) => { f.receipt(11, "proofs/a.lean", B("a"), "landed", { credit: "owed", landedAt: LATER }); });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(r.out.counts.multi_credit, 1);
  assert.match(r.out.violations.find((v) => v.kind === "multi_credit").detail, /^2 credits: .*receipt:1.*receipt:11|^2 credits: .*receipt:11.*receipt:1/);
  // (the same receipt landing the same bytes: also an external same-byte landing)
  assert.deepEqual(flags(r.out).filter((x) => x[0] === "external_same_bytes"), [["external_same_bytes", "proofs/a.lean", 1]]);
  assert.match(r.out.violations.find((v) => v.kind === "external_same_bytes").detail, /receipt 11 \(landed\) landed the same bytes .*after the final credit/);
});

test("old waiting rows remain pending, while a shadow receipt rejected without landing is still a violation", async () => {
  const file = await fixture((f) => {
    f.receipt(12, "proofs/n.lean", B("n"), "accepted"); f.accept(12, "proofs/n.lean", B("n"), { live: true });
    f.receipt(13, "proofs/m.lean", B("m"), "rejected"); f.accept(13, "proofs/m.lean", B("m"), { outcome: "rejected" });
  });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(flags(r.out), [["accepted_no_landing", "proofs/m.lean", 13]]);
  assert.deepEqual(r.out.pending.map((v) => [v.kind, v.seq, v.basis]), [["waiting_to_land", 12, "waiting"]]);
  assert.match(r.out.pending[0].detail, /checked, waiting to land: state accepted, mirror pending/);
  assert.doesNotMatch(JSON.stringify(r.out.pending), /credited/);
});

test("pending accepts are neither credit identities nor other landings, including alongside final and PR landings", async () => {
  const file = await fixture((f) => {
    f.receipt(20, "proofs/a.lean", B("a"), "accepted"); f.accept(20, "proofs/a.lean", B("a"), { live: true });
    f.receipt(21, "proofs/b.lean", B("x"), "accepted"); f.accept(21, "proofs/b.lean", B("x"), { live: true });
    f.receipt(22, "proofs/pr.lean", B("p"), "accepted"); f.accept(22, "proofs/pr.lean", B("p"), { live: true });
    f.pr("proofs/pr.lean", 99, B("p")); f.main("proofs/pr.lean", B("p"));
    // A real live accept also has the hypothetical shadow row; pending must still never enter cred through it.
    for (const seq of [20, 21, 22]) f.db.prepare("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)").run(seq, OLD);
  });
  const r = run(["--sqlite", file, "--grace-hours", "0"]);
  assert.equal(r.code, 0, r.err);
  assert.deepEqual(r.out.violations, []);
  assert.deepEqual(r.out.pending.map((v) => v.seq), [20, 21, 22]);
  assert.equal(r.out.counts.multi_credit, 0);
});

test("a held/skipped mirror receipt requeued without credit is not reclassified as a shadow credit", async () => {
  const file = await fixture(async (f) => {
    f.receipt(23, "proofs/a.lean", B("x"), "accepted"); f.accept(23, "proofs/a.lean", B("x"), { live: true });
    f.db.prepare("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)").run(23, OLD);
    assert.equal(await f.store.mirrorRequeue(mirrorAcceptances(f.db, [23]), "basis_changed", new Date(NOW)), 1);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM sub_accept_double WHERE seq = 23").get().n, 0);
  });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 0, r.err);
  assert.deepEqual(r.out.violations, []);
  assert.deepEqual(r.out.pending, []);
  assert.deepEqual(r.out.stats, { live: "1 rows, 1 paths", shadow: "1 rows, 1 paths" });
});

test("landing_other_bytes: Codex's case, a different-byte landing AFTER the outcome fill (shadow row landed, then another receipt replaced the bytes)", async () => {
  const file = await fixture((f) => { f.receipt(14, "proofs/b.lean", B("x"), "landed", { credit: "ok", landedAt: LATER }); f.main("proofs/b.lean", B("x")); });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(flags(r.out), [["landing_other_bytes", "proofs/b.lean", 2], ["landing_other_bytes", "proofs/b.lean", 2], ["multi_credit", "proofs/b.lean", null]]);
  assert.deepEqual(r.out.paths["proofs/b.lean"].map((v) => v.detail).filter((d) => /^main|^receipt/.test(d)).sort(),
    [`main has ${B("x")}, accepted ${B("b")}`, `receipt 14 (landed) has ${B("x")}, accepted ${B("b")}`]);
});

test("landing_other_bytes: a merged pull request with other bytes, and one that deleted the path", async () => {
  const file = await fixture((f) => {
    f.pr("proofs/a.lean", 90, B("9"));
    f.receipt(15, "proofs/d.lean", B("d"), "accepted", { credit: "owed" }); f.accept(15, "proofs/d.lean", B("d"), { live: true, mirror: "done", mirrorSha: B("2") }); f.main("proofs/d.lean", B("d"));
    f.pr("proofs/d.lean", 91, null);
  });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(r.out.counts, { accepted_no_landing: 0, external_same_bytes: 0, landing_other_bytes: 2, multi_credit: 2 });
  assert.ok(r.out.paths["proofs/d.lean"].some((v) => /pr #91 merged \(the path deleted\)/.test(v.detail)));
});

test("external_same_bytes: Codex's case, the same bytes landed by a merged pull request after the acceptance (no red alert fired)", async () => {
  const file = await fixture((f) => { f.pr("proofs/a.lean", 92, B("a")); });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(flags(r.out), [["external_same_bytes", "proofs/a.lean", 1], ["multi_credit", "proofs/a.lean", null]]);
  assert.match(r.out.paths["proofs/a.lean"][0].detail, /^pr #92 merged the same bytes \(filed 2026-12-18T06:00:00.000Z, after the final credit\)$/);
  assert.equal(r.out.paths["proofs/a.lean"][1].detail, "2 credits: receipt:1,pr:92");
});

test("live audit timing is the mirror finalization, even when acceptance and hypothetical credit were earlier", async () => {
  const file = await fixture((f) => {
    f.db.prepare("UPDATE sub_accept SET mirror_at = ? WHERE seq = 1").run(LATER);
    f.db.prepare("INSERT INTO sub_accept_double (seq, credit_at) VALUES (1, ?)").run(OLD);
    f.pr("proofs/a.lean", 93, B("a"), "2026-12-18T03:00:00.000Z");
  });
  const r = run(["--sqlite", file]);
  const same = r.out.violations.find((v) => v.kind === "external_same_bytes");
  assert.equal(same.at, LATER);
  assert.match(same.detail, /before the final credit/);
});

test("D1 output (wrangler --json, one file a check) gives the same answer; a check missing from it fails closed (exit 2)", async () => {
  const file = await fixture((f) => { f.pr("proofs/a.lean", 92, B("a")); });
  const local = run(["--sqlite", file]);
  const names = spawnSync("python3", ["-I", TOOL, "--list-checks"], { encoding: "utf8" }).stdout.trim().split("\n");
  assert.deepEqual(names, ["multi_credit", "accepted_no_landing", "landing_other_bytes", "external_same_bytes", "stats"]);
  const db = new DatabaseSync(file, { readOnly: true });
  const outs = names.map((c) => {
    const sql = spawnSync("python3", ["-I", TOOL, "--sql", c], { encoding: "utf8" }).stdout.trim();
    assert.equal(sql.split("\n").length, 1);
    const p = join(dir, `d1.${n}.${c}.json`);
    writeFileSync(p, JSON.stringify([{ results: db.prepare(sql).all(), success: true, meta: {} }]));
    return p;
  });
  db.close();
  const viaD1 = run(["--d1-json", ...outs]);
  assert.equal(viaD1.code, 1);
  assert.deepEqual(viaD1.out.violations, local.out.violations);
  const short = run(["--d1-json", ...outs.slice(1)]);
  assert.equal(short.code, 2);
  assert.match(short.err, /checks absent from the output: multi_credit/);
});

test("fails closed when a table is missing (exit 2), and refuses SQL that is not a single SELECT", async () => {
  const file = join(dir, "empty.sqlite"); const db = new DatabaseSync(file); db.exec("CREATE TABLE x (y)"); db.close();
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 2);
  assert.match(r.err, /could not run: no such table/);
  const py = `import sys; sys.path.insert(0, ${JSON.stringify(new URL("../tools", import.meta.url).pathname)}); import accept_audit as a
for s in ["WITH x AS (SELECT 1) SELECT 1; DELETE FROM sub_queue", "UPDATE sub_queue SET state = 'x'", "WITH x AS (SELECT 1) INSERT INTO t SELECT 1"]:
    try:
        a.read_only_sql(s); print("accepted", s)
    except ValueError:
        pass`;
  const g = spawnSync("python3", ["-I", "-c", py], { encoding: "utf8" });
  assert.equal(g.status, 0, g.stderr);
  assert.equal(g.stdout, "");
});

test("FINAL-off unmirrored at-acceptance credits are audited as live credit while provisional rows remain waiting", async () => {
  const file = await fixture((f) => {
    // Seq 30: unmirrored at-acceptance credit ('ok', landed_at=OLD) colliding with merged PR (other bytes).
    f.receipt(30, "proofs/off_pr.lean", B("3"), "accepted", { credit: "ok", landedAt: OLD });
    f.accept(30, "proofs/off_pr.lean", B("3"), { live: true, mirror: "pending", at: OLD });
    f.pr("proofs/off_pr.lean", 101, B("9"));
    f.main("proofs/off_pr.lean", B("9"));
    // Seq 31: unmirrored at-acceptance credit ('owed', landed_at=OLD) colliding with another landed receipt (same bytes).
    f.receipt(31, "proofs/off_same.lean", B("4"), "accepted", { credit: "owed", landedAt: OLD });
    f.accept(31, "proofs/off_same.lean", B("4"), { live: true, mirror: "pending", at: OLD });
    f.receipt(32, "proofs/off_same.lean", B("4"), "landed", { credit: "ok", landedAt: LATER });
    f.main("proofs/off_same.lean", B("4"));
    // Seq 33: unmirrored at-acceptance credit past grace period, absent from main -> accepted_no_landing violation.
    f.receipt(33, "proofs/off_stale.lean", B("5"), "accepted", { credit: "ok", landedAt: OLD });
    f.accept(33, "proofs/off_stale.lean", B("5"), { live: true, mirror: "pending", at: OLD });
    // Seq 34: recent unmirrored at-acceptance credit -> pending as accepted_no_landing (not waiting_to_land).
    f.receipt(34, "proofs/off_recent.lean", B("6"), "accepted", { credit: "ok", landedAt: RECENT });
    f.accept(34, "proofs/off_recent.lean", B("6"), { live: true, mirror: "pending", at: RECENT });
    // Seq 35: provisional pending row (credit=NULL, landed_at=NULL) alongside a merged PR -> stays in waiting, no violation.
    f.receipt(35, "proofs/prov_wait.lean", B("7"), "accepted");
    f.accept(35, "proofs/prov_wait.lean", B("7"), { live: true, mirror: "pending", at: OLD });
    f.pr("proofs/prov_wait.lean", 102, B("7"));
    f.main("proofs/prov_wait.lean", B("7"));
  });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.equal(r.out.ok, false);
  const v = flags(r.out);
  assert.ok(v.some(([k, p]) => k === "multi_credit" && p === "proofs/off_pr.lean"), JSON.stringify(v));
  assert.ok(v.some(([k, p, s]) => k === "landing_other_bytes" && p === "proofs/off_pr.lean" && s === 30), JSON.stringify(v));
  assert.ok(v.some(([k, p, s]) => k === "accepted_no_landing" && p === "proofs/off_pr.lean" && s === 30), JSON.stringify(v));
  assert.ok(v.some(([k, p]) => k === "multi_credit" && p === "proofs/off_same.lean"), JSON.stringify(v));
  assert.ok(v.some(([k, p, s]) => k === "external_same_bytes" && p === "proofs/off_same.lean" && s === 31), JSON.stringify(v));
  assert.ok(v.some(([k, p, s]) => k === "accepted_no_landing" && p === "proofs/off_stale.lean" && s === 33), JSON.stringify(v));
  assert.ok(!v.some(([, p]) => p === "proofs/prov_wait.lean" || p === "proofs/off_recent.lean"), JSON.stringify(v));
  assert.deepEqual(r.out.pending.map((x) => [x.kind, x.seq, x.basis]), [
    ["accepted_no_landing", 34, "live"],
    ["waiting_to_land", 35, "waiting"],
  ]);
  assert.equal(r.out.stats.live, "5 rows, 5 paths");
  assert.equal(r.out.stats.waiting, "1 rows, 1 paths");
});
