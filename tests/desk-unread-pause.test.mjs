// The pause on Lean statements nobody has read against their source yet (DESK_PAUSE_UNREAD, lib/handoutstop.ts,
// scripts/unread.mjs): what is paused at each step, what ends it, and that nothing else changes. The desk's route, lib/handoutstop.ts
// and the rule are the real ones; the database, the catalogue and the lists of the sections are small stubs.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-unread-pause.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { afterEach } from "node:test";

const D = (globalThis.__pause = { solved: [], pending: [], elsewhere: {}, live: false, claims: [], onMain: [] });
// old: a statement of before 19 December, and one with no statement file here. The digits are what the build gives them.
const PROBLEMS = { "Old.one": "known", "Old.two": "open", "New.one": "open", "mo-5": "open", "mo-6": "open", "phys-new": "open", "cs-new": "open", "chem-new": "open" };
const DIGITS = { "New.one": "1", "mo-5": "2", "phys-new": "1", "cs-new": "1", "chem-new": "1" };
const STEPS = ["Old.two.R1.H1", "New.one.R1.H1", "New.one.R1.H2", "mo-5.R1.H1"];
const STUBS = {
  "server-only": "",
  "@/lib/physics": `const L = [{ id: "phys-new", verify: "lean" }, { id: "phys-run", verify: "certified" }].map((x) => ({ ...x, title: x.id, status: "open", fields: ["x"], statement: "", references: [] }));
    export const physicsProblems = () => L, physicsProblem = (id) => L.find((x) => x.id === id) ?? null, physicsStatement = async () => "";`,
  "@/lib/cs": `const L = [{ id: "cs-new", check: "lean" }, { id: "cs-file", check: "file" }].map((x) => ({ ...x, title: x.id, field: "x", level: "hard", difficulty: 60, statement: "", known: "", counts: "", sources: [] }));
    export const csProblems = () => L, csProblem = (id) => L.find((x) => x.id === id) ?? null, csStatus = () => "open", csExtras = () => ({}), csRecord = () => null, csResults = () => [];`,
  "@/lib/chemistry": `const L = [{ id: "chem-new", check: "lean", title: "c", field: "x" }];
    export const chemProblems = () => L, chemProblem = (id) => L.find((x) => x.id === id) ?? null, chemStatus = () => "open";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => true;`,
  "@/lib/mainindex": `export const freshMainSnapshot = async (store, paths) => ({ files: new Set(paths.filter((p) => globalThis.__pause.onMain.includes(p))) });`,
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f();`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = true, CS_ENABLED = true, CHEMISTRY_ENABLED = true;`,
  "@/lib/catalog": `
    export const PROBLEMS = Object.entries(${JSON.stringify(PROBLEMS)}).map(([id, kind]) => ({ id, decl: id, title: id, source: "test", kind, difficulty: 30, fields: [], fame: 1 }));
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (id) => ({ id, parent: id.split(".R1")[0], reduction: id.split(".H")[0], k: 1, statement: "True", module: "", points: 5, created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(), getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => globalThis.__pause.elsewhere, getLiveMap = async () => new Map();
    export const getStats = async () => ({ solved: globalThis.__pause.solved.map((problem_id) => ({ problem_id })) });
    export const getSteps = async (id) => ${JSON.stringify(STEPS)}.map(step).filter((s) => !id || s.id === id);
    export const getStepRows = async () => getSteps(), getNoRepeat = async () => null;`,
  "@/lib/team": `export const getFeed = async () => ({ team: [], notes: [] }), claimTeam = async (id) => { globalThis.__pause.claims.push(id); return { lease: "00000000-0000-0000-0000-000000000001", boardOn: false }; }, deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "event", get start() { return globalThis.__pause.live ? "2000-01-01T00:00:00Z" : "2999-01-01T00:00:00Z"; }, end: "2999-01-02T00:00:00Z", problems: ["New.one"] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = (id) => id.startsWith("New.one"), isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/content/impact.json": `export default { groups: [{ items: [{ id: "New.one" }] }] };`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(globalThis.__pause.pending), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id });`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  "@/lib/submissions": `export const getPrList = async () => ({ at: new Date().toISOString(), prs: [], queue: {} });`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (Object.hasOwn(STUBS, specifier)) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load: (url, context, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], format: "module", shortCircuit: true } : next(url, context)),
});
const read = (f) => JSON.parse(readFileSync(new URL(`../${f}`, import.meta.url), "utf8"));
const { enough } = await import("../lib/reading.ts");
const { pauseOn, seenBefore, unreadDigits, SINCE } = await import("../scripts/unread.mjs");
const { handoutStop, setUnread, stopNote, stopOfStatement, STOPPED } = await import("../lib/handoutstop.ts");
const { forgetOnMain } = await import("../lib/deskonmain.ts");
const { GET } = await import("../app/api/desk/next/route.ts");

const IDS = Object.keys(PROBLEMS);
const pause = (step, digits = IDS.map((id) => DIGITS[id] ?? "0").join(""), reports = false) => {
  if (step === undefined) delete process.env.DESK_PAUSE_UNREAD; else process.env.DESK_PAUSE_UNREAD = step;
  setUnread(digits, (i) => IDS[i], reports);
};
afterEach(() => { pause(undefined, ""); D.solved = []; D.pending = []; D.elsewhere = {}; D.live = false; D.claims = []; D.onMain = []; forgetOnMain(); });
const ask = async (q) => { const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`)); return { status: r.status, body: await r.json() }; };
// Retire each draw before asking again. The test visits every eligible ID regardless of the random order.
const draws = async (q) => {
  const prior = D.solved, ids = [];
  try {
    for (;;) {
      const { body } = await ask(q);
      if (body.error === "nothing_matches") return ids.sort();
      const id = body.problem?.id;
      assert.ok(id && !D.solved.includes(id), `${q}: unexpected handout ${id ?? body.error}`);
      ids.push(id);
      D.solved = [...prior, ...ids];
    }
  } finally { D.solved = prior; }
};

test("step 1 stops the new statements, step 2 the older MathOverflow ones too; without the switch nothing changes", async () => {
  const all = IDS.filter((id) => PROBLEMS[id] === "open").sort(), was = {};
  for (const q of ["kind=open", "kind=step", "kind=physics", "kind=cs", "kind=chemistry", "kind=impact"]) was[q] = await draws(q);   // no digits, no switch
  assert.deepEqual(was["kind=open"], all);
  for (const off of [undefined, "0", "", "3", "true"]) {
    pause(off);
    for (const id of [...IDS, ...STEPS]) assert.equal(handoutStop(id), null, `${off} ${id}`);
    if (off === undefined || off === "0") for (const q in was) assert.deepEqual(await draws(q), was[q], `${off} ${q}`);
  }
  pause("1");
  assert.deepEqual(await draws("kind=open"), ["Old.two", "mo-5", "mo-6"]);
  assert.deepEqual(await draws("kind=step"), ["Old.two.R1.H1", "mo-5.R1.H1"]);
  assert.deepEqual(await draws("kind=known"), ["Old.one"]);
  pause("2");
  assert.deepEqual(await draws("kind=open"), ["Old.two", "mo-6"]);
  assert.deepEqual(await draws("kind=step"), ["Old.two.R1.H1"]);
});

test("physics, computer science and chemistry: a new Lean statement waits, a problem answered by a file or a computation does not", async () => {
  pause("1");
  assert.deepEqual(await draws("kind=physics"), ["phys-run"]);
  assert.deepEqual(await draws("kind=cs"), ["cs-file"]);
  assert.equal((await ask("kind=chemistry")).body.error, "nothing_matches");
  for (const id of ["phys-new", "cs-new", "chem-new"]) assert.equal((await ask(`problem=${id}`)).body.error, "not_handed_out", id);
  for (const id of ["phys-run", "cs-file"]) assert.equal((await ask(`problem=${id}`)).status, 200, id);
});

test("asked for by name: why, where to read it, and that work under way goes on; force=1 takes it again, a step of its split too", async () => {
  pause("1");
  for (const id of ["New.one", "New.one.R1.H1", "New.one.R1.H2"]) {
    D.claims = [];
    const r = await ask(`problem=${id}`);
    assert.deepEqual([r.status, r.body.error, r.body.url, r.body.lease], [409, "not_handed_out", "https://example.invalid/p/New.one", undefined]);
    assert.deepEqual(D.claims, []);
    assert.match(r.body.hint, /^This Lean statement still has to be read against its source before it is handed out\. Pull requests already open are still checked\. /);
    assert.match(r.body.hint, /tools\/oma\.sh check and submit after your lease expires/);
    assert.match(r.body.hint, /force=1.*skips checks for a proof on main, a waiting proof and a solution reported elsewhere/);
    const forced = await ask(`problem=${id}&force=1`);
    assert.deepEqual([forced.status, forced.body.problem.id, !!forced.body.lease], [200, id, true]);
    assert.deepEqual(D.claims, [id]);
  }
  assert.equal((await ask("problem=mo-5")).status, 200);
  D.solved = ["New.one"];
  assert.equal((await ask("problem=New.one")).body.error, "already_solved");
});

test("the desk pause and the invitation to record a reading are independent", async () => {
  pause("1");
  const paused = await ask("kind=impact");
  assert.equal(paused.body.error, "nothing_matches");
  assert.match(paused.body.hint, /^1 matching Lean statement needs an independent reading before handout\. Try another/);
  assert.doesNotMatch(paused.body.hint, /review report|https:/);
  pause("0", undefined, true);
  assert.equal((await ask("kind=impact")).body.problem.id, "New.one");
});

test("nothing left because of the pause: the desk says that statements are being read, and how to read one", async () => {
  const says = /^(\d+) matching Lean statements? needs? an independent reading .*https:\/\/example\.invalid\/p\/(\S+) with its source\. Open a review report/;
  const empty = async (q, n, ids) => {
    const r = await ask(q), m = r.body.hint.match(says);
    // (tools/oma.sh reads this error as "nothing now": its fleet waits longer before it asks again)
    assert.deepEqual([r.status, r.body.error, Number(m?.[1])], [404, "nothing_matches", n], `${q}: ${r.body.hint}`);
    assert.ok(ids.includes(m[2]), m[2]);
  };
  pause("1", "11111111", true);
  D.solved = ["phys-run"];
  await empty("kind=open", 7, IDS); await empty("kind=known", 1, ["Old.one"]); await empty("kind=impact", 1, ["New.one"]);
  await empty("kind=step", 3, ["Old.two", "New.one", "mo-5"]); await empty("kind=physics", 1, ["phys-new"]); await empty("kind=chemistry", 1, ["chem-new"]); await empty("kind=cs&check=lean", 1, ["cs-new"]);
  // Sibling steps share a reading. A solved or pending parent is never suggested.
  D.solved = ["New.one"]; D.pending = [["mo-5", { pr: 1 }]];
  await empty("kind=step", 1, ["Old.two"]);
  assert.deepEqual(D.claims, []);
  // solved ones are not counted, and a filter that matches nothing is answered as before
  D.solved = IDS.slice(1); D.pending = [];
  await empty("kind=known", 1, ["Old.one"]);
  for (const [q, hint] of [["kind=open", "Loosen kind/level/source/field."], ["kind=impact", "Every problem of the impact list is solved or taken; try --kind open."], ["source=none", "Loosen kind/level/source/field."]]) {
    const r = await ask(q);
    assert.deepEqual([r.status, r.body], [404, { error: "nothing_matches", hint }], q);
  }
  // without the switch, never
  pause(undefined, "11111111");
  assert.equal((await ask("kind=open")).body.hint, "Loosen kind/level/source/field.");
});

test("a problem of the event under way is handed out by name, as every other problem off the desk", async () => {
  pause("2"); D.live = true;
  assert.equal((await ask("problem=New.one")).status, 200);
  assert.equal((await ask("problem=mo-5")).status, 409);
});

test("a proof already waiting, or a solution reported elsewhere, is said before the pause", async () => {
  pause("2");
  for (const id of ["New.one", "New.one.R1.H1", "mo-5"]) {
    D.pending = [[id, { pr: 1 }]];
    assert.equal((await ask(`problem=${id}`)).body.error, "proof_pending", id);
    D.pending = []; D.elsewhere = { [id]: { url: "https://example.invalid/paper", at: "2026-12-26T00:00:00Z" } };
    const r = await ask(`problem=${id}`);
    assert.deepEqual([r.body.error, r.body.url], ["reported_solved_elsewhere", "https://example.invalid/paper"], id);
    D.elsewhere = {};
    assert.equal((await ask(`problem=${id}`)).body.error, "not_handed_out", id);
  }
});

test("a proof on main beats the pause even when missing from the solved list", async () => {
  pause("1");
  for (const id of ["New.one", "New.one.R1.H1"]) {
    D.onMain = [`proofs/${id}.lean`];
    const { body } = await ask(`problem=${id}`);
    assert.deepEqual([body.error, body.onMain], ["already_solved", true]);
  }
  assert.doesNotMatch((await ask("kind=impact")).body.hint, /independent reading/);
  assert.deepEqual(D.claims, []);
});

test("a line of the list wins over the pause; the page is never told that an answer exists", () => {
  pause("2");
  assert.ok(stopOfStatement(handoutStop("New.one")) && stopOfStatement(handoutStop("mo-5.R1.H1")));
  assert.deepEqual(stopNote(handoutStop("New.one")).sources, []);
  STOPPED.set("New.one", { kind: "published", sources: ["https://example.invalid/x"] });
  try { assert.equal(handoutStop("New.one").kind, "published"); } finally { STOPPED.delete("New.one"); }
  assert.match(readFileSync(new URL("../lib/pack.ts", import.meta.url), "utf8"), /if \(prob\.note\.sources\.length\) L\.push\(`Sources: /);
});

const blob = "a".repeat(40);
const by = (who, sure = true) => ({ who, sure, id: { ann: 1, bob: 2, cat: 3 }[who?.toLowerCase()], blob, date: "2026-12-27", issue: 1 });
const reading = (...by) => ({ authors: ["ann"], author_ids: [1], by });
test("one reading by another account is enough; the author's own never counts", () => {
  assert.ok(enough({ authors: ["ann"], by: [by("bob")] }));
  assert.ok(!enough({ authors: ["ann"], by: [by("ann")] }));
  assert.ok(!enough({ authors: ["ann"], by: [by("@Ann ")] }), "the same account, written otherwise");
  assert.ok(!enough({ authors: ["cat", "ann"], by: [by("ann")] }), "one of two authors");
  assert.ok(enough({ authors: ["ann"], by: [by("ann"), by("bob")] }));
  for (const none of [undefined, null, {}, { authors: ["ann"] }, { authors: ["ann"], by: [] }]) assert.ok(!enough(none));
  for (const authors of [undefined, [], [""]]) assert.ok(!enough({ authors, by: [by("bob"), by("cat")] }), "authors not known: not counted");
  assert.ok(!enough({ authors: ["ann"], by: [by(""), by(undefined)] }));
});
test("two readings by two accounts when the reader is not sure, and for an open prize problem", () => {
  assert.ok(!enough({ authors: ["ann"], by: [by("bob", false)] }));
  assert.ok(!enough({ authors: ["ann"], by: [{ who: "bob" }] }), "sure or not is not said: not sure");
  assert.ok(!enough({ authors: ["ann"], by: [by("bob", false), by("Bob", false)] }), "the same account twice");
  assert.ok(!enough({ authors: ["ann"], by: [by("bob", false), by("ann")] }), "the second one is the author");
  assert.ok(enough({ authors: ["ann"], by: [by("bob", false), by("cat")] }));
  assert.ok(!enough({ authors: ["ann"], by: [by("bob", false), by("cat", false)] }), "nobody is sure");
  assert.ok(!enough({ authors: ["ann"], by: [by("bob")] }, true));
  assert.ok(!enough({ authors: ["ann"], by: [by("bob"), by("ann")] }, true));
  assert.ok(!enough({ authors: ["ann"], by: [by("bob"), by("BOB")] }, true));
  assert.ok(enough({ authors: ["ann"], by: [by("bob"), by("cat")] }, true));
});

test("a statement changed after its reading waits again", () => {
  const read = { p: reading(by("bob")) }, P = [{ id: "p", prize: null }];
  const at = (blob) => unreadDigits(P, { stated: () => true, seen: new Set(), open: {}, community: { read }, blob: () => blob });
  assert.deepEqual([at(blob), at("b".repeat(40)), at(null)], ["0", "1", "1"]);
});

test("the build: a statement on no list waits at once; read, flagged or without a file, it does not", () => {
  const seen = new Set(["old-1", "mo-1", "mo-2", "mo-3", "mo-4"]);
  const one = (who, sure) => reading(by(who, sure));
  const lists = {
    seen, blob: () => blob, stated: (id) => id !== "no-file" && id !== "mo-nofile",
    open: { confirmed: { "mo-2": {}, "new-confirmed": {} }, flagged: { "new-flagged": {} } },
    community: { checked: { "mo-3": {} }, flagged: { "mo-4": {} }, read: { "new-read": one("bob"), "new-own": one("ann"), "new-unsure": one("bob", false), "fictional-prize-1": one("bob"), "fictional-prize-2": reading(by("bob"), by("cat")), "fictional-prize-3": one("bob") } },
    prizes: { "fictional-prize-3": { usd: 1 } },
  };
  const P = [["old-1", "0"], ["today-1", "1"], ["mo-1", "2"], ["mo-2", "0"], ["mo-3", "0"], ["mo-4", "0"], ["mo-99", "1"], ["new-confirmed", "0"], ["new-flagged", "0"], ["no-file", "0"], ["mo-nofile", "0"],
    ["new-read", "0"], ["new-own", "1"], ["new-unsure", "1"], ["fictional-prize-1", "1", "$500"], ["fictional-prize-2", "0", "$500"], ["fictional-prize-3", "1"]];
  assert.equal(unreadDigits(P.map(([id, , prize = null]) => ({ id, prize, kind: "open" })), lists), P.map((x) => x[1]).join(""));
});

test("the day a statement was added comes from the committed history", () => {
  const h = read("data/history.json"), seen = seenBefore(h);
  assert.equal(SINCE, "2026-12-19");
  assert.ok(seen.size > 50_000 && Object.keys(h.lean).some((d) => d >= SINCE));
  for (const [d, ids] of Object.entries(h.lean)) if (d >= SINCE) assert.ok(!ids.split(" ").some((id) => seen.has(id)), d);
  for (const bad of [null, {}, { upTo: "2026-12-17", lean: h.lean }, { upTo: "2026-12-24", lean: {} }]) assert.throws(() => seenBefore(bad));
  assert.match(readFileSync(new URL("../lib/catalog.ts", import.meta.url), "utf8"), /setUnread\(cards\.unread, \(i\) => ALL\[i\]\.id, cards\.readingReports\);/);
});

test("the pause recognizes both active levels and ships off", () => {
  const config = readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8"), line = /DESK_PAUSE_UNREAD: bindings\.text\("[012]"\)/;
  assert.match(config, line);
  assert.equal(pauseOn(config), false);
  assert.ok(pauseOn("   DESK_PAUSE_UNREAD: bindings.text( '1' ),"));
  assert.deepEqual(["0", "1", "2"].map((v) => pauseOn(config.replace(line, `DESK_PAUSE_UNREAD: bindings.text("${v}")`))), [false, true, true]);
});

test("a doubt persists until manually removed, even after enough readings", () => {
  const id = "fictional-prize-4";
  const digits = unreadDigits([{ id, prize: "$1", kind: "open" }], {
    seen: new Set(), stated: () => true, blob: () => blob, open: {},
    community: { read: { [id]: reading(by("bob"), by("cat")) } },
  });
  assert.equal(digits, "0");
  process.env.DESK_PAUSE_UNREAD = "2";
  setUnread(digits, () => id);
  STOPPED.set(id, { kind: "doubt", sources: ["https://example.invalid/source"] });
  try {
    assert.equal(handoutStop(id)?.kind, "doubt");
    assert.equal(handoutStop(`${id}.R1.H1.R2.H3`)?.kind, "doubt");
  } finally { STOPPED.delete(id); }
  assert.equal(handoutStop(id), null);
});

test("each removal of a doubt names enough independent readings for its own add entry", () => {
  const check = ({ log, entries }) => {
    const required = new Map();
    for (const l of log) {
      if (l.do === "add" && l.kind === "doubt") {
        assert.ok([1, 2].includes(l.readings_needed), l.id);
        required.set(l.id, l.readings_needed);
      }
      if (l.do === "remove" && required.has(l.id)) {
        assert.ok(enough(l.readings, required.get(l.id) === 2), `${l.id}: missing readings`);
        required.delete(l.id);
      }
    }
    for (const id of required.keys()) assert.equal(entries[id]?.kind, "doubt", `${id}: missing remove log`);
  };
  const id = "fictional-prize-4", add = { id, do: "add", kind: "doubt", readings_needed: 2 };
  const remove = { id, do: "remove", readings: reading(by("bob")) };
  assert.throws(() => check({ log: [add, remove], entries: {} }), /missing readings/);
  check({ log: [add, { ...remove, readings: reading(by("bob"), by("cat")) }], entries: {} });
  check({ log: [{ ...add, id: "fictional-ordinary", readings_needed: 1 }, { ...remove, id: "fictional-ordinary" }], entries: {} });
  check(read("data/settled_elsewhere/not_handed_out/list.json"));
});

test("the readings recorded so far name their authors and readers", () => {
  const readings = read("content/statement_readings.json");
  assert.deepEqual(Object.keys(readings), ["read"]);
  assert.ok(!Object.hasOwn(read("content/community_review.json"), "read"));
  for (const [id, r] of Object.entries(readings.read)) {
    assert.ok(Array.isArray(r.authors) && r.authors.length && Array.isArray(r.by), id);   // (no line left: its only reader took it back)
    for (const x of r.by) assert.ok(x.who && typeof x.sure === "boolean" && /^\d{4}-\d\d-\d\d$/.test(x.date) && x.issue, id);
  }
});
