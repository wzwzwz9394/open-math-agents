// First authors of statements refused by our mistake, paid as compensations (lib/ledgercore.ts compensationRecords, kind
// first-author-refused; content/compensation/first-author-refused.json): paid at once and never held, dated added_on,
// one per (statement, account) and per receipt, not a proof or a solve, never lowered once on main. Records here are
// EXAMPLES; the real file ships empty. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/firstauthor-comp.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const resolved = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(resolved, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const core = await import("../lib/ledgercore.ts");
const { computeWorld, compensationRecords, compensationHeld, extraCredits, firstAuthorTakenBack, mergeBoard, mergeProfile, mergeSolved, mergeStats,
  applyProfileSlice, COMPENSATION_PREFIX, FIRST_AUTHOR_FROM } = core;
const { weekStart } = await import("../lib/weekrank.ts");
const REPO = "example/demo";
const FILE = "content/compensation/first-author-refused.json";
const fa = (extra = {}) => ({
  kind: "first-author-refused", problem: "Demo", first_account: "ada", receipt: 501, filed_at: "2026-11-02T10:00:00Z",
  published_pr: 77, points: 10, added_on: "2026-12-28", ...extra,
});
const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 20 } : undefined);
const entries = [core.normalizeEntry({ pr: 50, path: "proofs/Demo.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-10T00:00:00Z", polarity: "proof" })];
const always = () => true;

test("a record with its published pull request: a credit of the given points, dated added_on, the person's receipt as its link", () => {
  const [c] = compensationRecords([fa()], REPO);
  assert.deepEqual(c.credit, {
    problem_id: COMPENSATION_PREFIX + "Demo", handle: "ada", agent: "compensation", model: null, polarity: "proof",
    pr_url: "/r/501", points: 10, contributors: null, created_at: "2026-12-28T00:00:00.000Z", first: true,
  });
  assert.deepEqual(c.firstAuthor, { receipt: 501, publishedPr: 77 });
  assert.equal(compensationHeld(always, c), false, "never held, even where every proof would be");
});

test("a record whose published_pr is null (not merged, or not published yet): the same points, at once", () => {
  for (const pub of [null, undefined]) {
    const out = compensationRecords([fa({ published_pr: pub })], REPO);
    assert.equal(out.length, 1);
    assert.equal(out[0].credit.points, 10);
    assert.equal(out[0].firstAuthor.publishedPr, null);
    assert.equal(compensationHeld(always, out[0]), false);
  }
});

test("invalid records are skipped, never fixed", () => {
  const bad = [
    fa({ first_account: "<b>" }), fa({ problem: "Bad Id" }), fa({ receipt: 0 }), fa({ receipt: "501" }), fa({ receipt: 1.5 }),
    fa({ points: 0 }), fa({ points: 501 }), fa({ points: "10" }), fa({ points: 2.5 }), fa({ published_pr: 0 }), fa({ published_pr: "77" }),
    fa({ added_on: undefined }), fa({ added_on: "2026-12-25" }), fa({ added_on: "2026-12-32" }), fa({ added_on: "2026-12-28T00:00:00Z" }),
    fa({ filed_at: "yesterday" }), fa({ filed_at: "2025-06-01" }), fa({ filed_at: "2026-12-29T00:00:00Z" }), fa({ filed_at: "2026-02-31" }),
    fa({ filed_at: "Nov 2, 2026" }), fa({ filed_at: 2026 }), fa({ first_account: "helper[bot]" }), fa({ first_account: "@ada" }),
  ];
  assert.deepEqual(compensationRecords(bad, REPO), []);
  assert.equal(FIRST_AUTHOR_FROM, "2026-12-26");
  assert.equal(compensationRecords([fa({ added_on: FIRST_AUTHOR_FROM, filed_at: "2026-12-26T23:00:00Z" })], REPO).length, 1, "filed on the day it was added");
});

test("dedupe: one record per (statement, account) and per receipt; another kind for the same person and problem stays", () => {
  const out = compensationRecords([
    fa(), fa({ points: 30, receipt: 502 }), fa({ first_account: "ADA", receipt: 503 }), // the same (statement, account): the first one only
    fa({ first_account: "bob" }),                                                     // the same receipt: skipped
    fa({ first_account: "bob", receipt: 504, points: 4 }),
    fa({ problem: "Other", receipt: 505, points: 6 }),
    { handle: "ada", problem: "Demo", pr: 40, points: 8, landed_pr: 50, landed_at: "2026-12-10T00:00:00Z", at: "2026-12-12T12:00:00Z" },
  ], REPO);
  assert.deepEqual(out.map((r) => [r.credit.handle, r.problem, r.credit.points, r.credit.pr_url]), [
    ["ada", "Demo", 10, "/r/501"], ["bob", "Demo", 4, "/r/504"], ["ada", "Other", 6, "/r/505"],
    ["ada", "Demo", 8, "https://github.com/example/demo/pull/40"],
  ]);
  // in the world both of ada's Demo compensations count (their own keys), 10 + 8 + 6
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [fa(), fa({ problem: "Other", receipt: 505, points: 6 }),
    { handle: "ada", problem: "Demo", pr: 40, points: 8, landed_pr: 50, landed_at: "2026-12-10T00:00:00Z", at: "2026-12-12T12:00:00Z" }]);
  const p = mergeProfile(null, "ada", world, [], extraCredits(world, []));
  assert.equal(p.points, 24);
});

test("not a proof or a solve: points on the board and the profile, nothing in solved counts, the solved list or statistics", () => {
  const plain = computeWorld(entries, lookup, new Map(), REPO);
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [fa(), fa({ first_account: "bob", receipt: 502, published_pr: null, points: 3 })]);
  assert.deepEqual(world.firsts.get("Demo"), plain.firsts.get("Demo"), "the solver of record and its points are unchanged");
  assert.deepEqual([...world.ids].sort(), [...plain.ids].sort());
  const extra = extraCredits(world, []);
  const board = mergeBoard([], undefined, [], undefined, extra, world);
  const ada = board.find((r) => r.handle === "ada"), bob = board.find((r) => r.handle === "bob");
  assert.deepEqual([ada.points, ada.solved, ada.disproofs, ada.last_seen], [10, 0, 0, null]);
  assert.deepEqual([bob.points, bob.solved], [3, 0]);
  assert.deepEqual(mergeSolved([], extra, world).map((s) => s.problem_id), ["Demo"]);
  const stats = mergeStats({ liveAgents: 0, liveProblems: 0, top: [], solved: [{ problem_id: "Demo", polarity: "proof" }], solvedToday: 0, claimsToday: 0, contributors: 3 }, extra, world);
  assert.deepEqual(stats.solved.map((s) => s.problem_id), ["Demo"]);
  const p = mergeProfile(null, "ada", world, [], extra);
  assert.deepEqual(p.solutions, []);
  assert.deepEqual(p.compensation, [{ problem_id: "Demo", pr_url: "/r/501", points: 10, created_at: "2026-12-28T00:00:00.000Z", kind: "first-author-refused", receipt: 501 }]);
  // the profile's live path (a slice) lists it the same way
  const sliced = applyProfileSlice(null, "ada", { name: "ada", events: [], closures: [], rows: [] }, world.held, world.compensation);
  assert.deepEqual(sliced.compensation, p.compensation);
});

test("never held: a statement of a step whose tree is open is paid at once, unlike an earlier filer's compensation", () => {
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-06T00:00:00Z", polarity: "proof" }),
  ];
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const world = computeWorld(ents, lookup, steps, REPO, core.ESCROW_FROM, [], [fa({ problem: "Demo.R1.H1", points: 9 })]);
  assert.ok(world.firsts.get("Demo.R1.H1").held > 0, "the step's proof is held");
  const c = world.credits.find((x) => x.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1");
  assert.deepEqual([c.points, c.held], [9, undefined]);
});

test("a person's total never goes down and no past week moves: removing, invalidating, changing the points or the day of a record is caught", () => {
  const before = [fa(), fa({ first_account: "bob", receipt: 502, points: 4, published_pr: null })];
  assert.deepEqual(firstAuthorTakenBack(before, before, REPO), []);
  assert.deepEqual(firstAuthorTakenBack(before, [...before, fa({ first_account: "cy", receipt: 503 })], REPO), [], "a record added");
  assert.deepEqual(firstAuthorTakenBack(before, [fa({ points: 12 }), before[1]], REPO), ["Demo ada: points 10 -> 12"], "a raise would change its week too");
  assert.deepEqual(firstAuthorTakenBack(before, [fa(), { ...before[1], published_pr: 88 }], REPO), [], "its pull request merged later");
  assert.deepEqual(firstAuthorTakenBack(before, [fa()], REPO), ["Demo bob: removed or made invalid"]);
  assert.deepEqual(firstAuthorTakenBack(before, [fa(), { ...before[1], points: 0 }], REPO), ["Demo bob: removed or made invalid"]);
  assert.deepEqual(firstAuthorTakenBack(before, [fa({ points: 9 }), before[1]], REPO), ["Demo ada: points 10 -> 9"]);
  assert.deepEqual(firstAuthorTakenBack(before, [fa({ points: 2, receipt: 509 }), ...before], REPO), ["Demo ada: points 10 -> 2"], "an earlier duplicate would win");
  assert.deepEqual(firstAuthorTakenBack(before, [fa({ added_on: "2026-12-30" }), before[1]], REPO), ["Demo ada: added_on changed"]);
  // when nothing is taken back, every person's points are at least what they were
  const pts = (recs, h) => mergeProfile(null, h, computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], recs), [], extraCredits(computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], recs), []))?.points ?? 0;
  const after = [fa(), { ...before[1], published_pr: 88 }, fa({ first_account: "cy", receipt: 503 })];
  assert.deepEqual(firstAuthorTakenBack(before, after, REPO), []);
  for (const h of ["ada", "bob", "cy"]) assert.ok(pts(after, h) >= pts(before, h), h);
});

// The base commit's records: in CI the site job reads them (FA_BASE_FILE: a path, "absent" or "unread", .github/workflows/
// test.yml); elsewhere from Git (HEAD^1) when it is here. CI never passes without them.
function baseRecords() {
  const env = process.env.FA_BASE_FILE;
  if (env === "absent") return { records: [] };
  if (env && env !== "unread") return { records: JSON.parse(readFileSync(env, "utf8")).records };
  if (env === "unread" || process.env.CI) return { error: `the base commit's ${FILE} could not be read (FA_BASE_FILE=${env ?? "unset"})` };
  const git = (args) => execFileSync("git", args, { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], env: { ...process.env, GIT_NO_LAZY_FETCH: "1" } });
  try { git(["rev-parse", "--verify", "-q", "HEAD^1"]); } catch { return { skip: "no base commit here (a shallow or absent Git history)" }; }
  try { git(["cat-file", "-e", `HEAD^1:${FILE}`]); } catch { return { records: [] }; } // (not on the base commit yet)
  return { records: JSON.parse(git(["show", `HEAD^1:${FILE}`])).records };
}
/** The day of this commit (its committer time, UTC): reruns of an old commit judge it by its own day. */
const commitDay = () => {
  try { return execFileSync("git", ["log", "-1", "--format=%cI", "HEAD"], { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] }).trim(); } catch { return new Date().toISOString(); }
};

test("new records only, dated in the week of their commit; nothing of the base commit's file is removed, changed or re-dated", (t) => {
  const file = JSON.parse(readFileSync(new URL(`../${FILE}`, import.meta.url), "utf8"));
  assert.ok(Array.isArray(file.records));
  for (const r of file.records) assert.equal(r.kind, "first-author-refused");
  assert.equal(compensationRecords(file.records, REPO).length, file.records.length, "every record is valid and none is a duplicate");
  const base = baseRecords();
  if (base.skip) return t.skip(base.skip);
  assert.ok(!base.error, base.error);
  assert.ok(Array.isArray(base.records ?? []), "the base file has records");
  assert.deepEqual(firstAuthorTakenBack(base.records ?? [], file.records, REPO), [], "a record on main is never removed, made invalid, changed or re-dated");
  // a new record counts from its own week: no week whose rankings were shown moves, and no day after this commit
  const day = Date.parse(commitDay()), monday = new Date(weekStart(day)).toISOString().slice(0, 10), today = new Date(day).toISOString().slice(0, 10);
  const had = new Set(compensationRecords(base.records ?? [], REPO).map((c) => `${c.problem} ${c.credit.handle.toLowerCase()}`));
  for (const c of compensationRecords(file.records, REPO)) {
    if (had.has(`${c.problem} ${c.credit.handle.toLowerCase()}`)) continue;
    const on = c.credit.created_at.slice(0, 10);
    assert.ok(on >= monday && on <= today, `${c.problem} ${c.credit.handle}: added_on ${on} must be in ${monday}..${today}`);
  }
});

test("the week rule: what the CI check above accepts as a new record's day", () => {
  const ok = (on, commit) => { const d = Date.parse(commit); return on >= new Date(weekStart(d)).toISOString().slice(0, 10) && on <= new Date(d).toISOString().slice(0, 10); };
  assert.equal(ok("2026-12-28", "2026-12-30T12:00:00Z"), true, "Monday of the same week");
  assert.equal(ok("2026-12-27", "2026-12-28T00:30:00Z"), false, "Sunday of last week, committed on Monday");
  assert.equal(ok("2026-12-31", "2026-12-30T12:00:00Z"), false, "a day after the commit");
});

test("the site lists it, and the profile shows the first author's line", () => {
  assert.match(readFileSync(new URL("../lib/compensation.ts", import.meta.url), "utf8"), /first-author-refused\.json/);
  const ui = readFileSync(new URL("../components/ProfileHistory.tsx", import.meta.url), "utf8");
  assert.match(ui, /c\.kind === "first-author-refused"/);
  assert.match(ui, /tx\("First submission of this statement, refused by our mistake\."\)/);
  for (const l of ["es", "fr", "hi", "it", "pt", "zh"]) {
    const d = JSON.parse(readFileSync(new URL(`../content/i18n/${l}.json`, import.meta.url), "utf8"));
    assert.ok(d["First submission of this statement, refused by our mistake."], l);
  }
});
