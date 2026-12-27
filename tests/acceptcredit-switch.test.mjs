// Three credit modes through the real env readers, queue/verdict/receipt/status routes and SQLite credit ledger.
// No sockets or catalogue files: only external auth, signature verification and source/profile adapters are stubbed.
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { mirrorAcceptances } from "./mirror_identity.mjs";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, {get: (_, k) => globalThis.__creditEnv?.[k]});",
  "@/lib/auditstatic": "export const reductionHypotheses = () => [];",
  "@/lib/desk": "export const json = (b, status = 200) => Response.json(b, {status}); export const guarded = f => f;",
  "@/lib/catalog": "export const getProblem = id => id === 'a' ? {id:'a', kind:'open', difficulty:5} : null;",
  "@/data/utility.json": "export default {};",
  "@/lib/points": `export * from '${new URL("../lib/points.ts", import.meta.url).href}';
    export const pointsAtMerge = () => 7;`,
  "@/lib/db": `export const deskOnline = true;
    export const verdict2 = args => globalThis.__creditFixture.creditSink(args);
    export const logEvent = async () => ({ok:true});
    export const registerReduction = async () => {throw Error('unexpected reduction');};
    export const getStepsStrict = async () => [];
    export const deskCall = async () => null, deskAside = async () => null, getLeaderboard2 = async () => [],
      getLeaderboardRead = async () => ({ok:true, value:[]}), getProfileRead = async () => ({ok:true, value:null}),
      getSolvedWhole = async () => [], getLeaderboardKeptRead = async () => ({ok:true, value:[]}), getSolvedWholeKept = async () => [], solvedAsOf = () => null;`,
  "@/lib/team": "export const creditCandidates = async () => []; export const verdict3 = async () => {throw Error('unexpected team credit');};",
  "@/lib/stepinfo": "export const reductionFile = async () => null;",
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/site": 'export const REPO = "o/r", REPO_URL = "https://github.com/o/r", SITE = "https://site.test";',
  "next/server": "export const NextResponse = {json: (b, init) => Response.json(b, init)};",
  "@/lib/submissions": "export const getPrList = async () => null; export const submissionsOf = async () => ({items:[], ledgerAvailable:true});",
  "@/lib/otherprs": "export const othersOf = async () => ({rows:[]});",
  "@/lib/pending-snapshot": "export const readSnapshot = async () => null;",
  "@/lib/pendingprs": "export const PENDING_KEY = 'pending:v1', pendingKv = () => null;",
  "@/lib/tokenenv": "export const publicTokens = () => ({});",
  "@/lib/edgecache": "export const cachedJSON = async (_k, _t, f) => f(), edgeCache = () => globalThis.caches?.default ?? null, inBackground = () => {}, joinFlight = () => null, jsonCacheRequest = k => new Request('https://site.test/' + k);",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__creditFixture.store;
    export const submitLive = async () => true; export const submitLiveStrict = submitLive;
    export const submitRestoreGuard = async () => ({closed:false, checkpoint:null});
    export const submitRestoreGuardStrict = submitRestoreGuard;
    export const submitSeqMark = {floor:async () => 0, strictFloor:async () => 0, seen:async () => {}};
    export const mainIndexMaxAgeMs = () => 1800000;`,
  "@/lib/hzreceipt": `export const parseReceiptKeys = async () => new Map();
    export const verifyReceipt = async () => ({ok:true, record:{key_id:'production', seq:1,
      verdict:'accepted', prereqs:[], checker_sha256:'c'.repeat(64)}});`,
  "@/lib/ghoidc": `export const PR_INGEST_FILE = 'pr-ingest.yml'; export const verifyWorkflowToken = async token => token === 'batch' ? {
    repository:'o/r', workflow_ref:'o/r/.github/workflows/batch-pr.yml@refs/heads/main'
  } : null;`,
  "@/lib/mergedsource": `export const claimedSource = async () => null;
    export const mergedSource = async () => ({ok:true, src:globalThis.__creditFixture.content});`,
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return {url:`stub:${s}`, format:"module", shortCircuit:true};
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c);
  },
  load(u, c, next) {
    return u.startsWith("stub:") ? {format:"module", source:STUBS[u.slice(5)], shortCircuit:true} : next(u, c);
  },
});
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetPrLedgerSchema, resetAcceptUnmirrored } =
  await import("../lib/acceptshadow.ts");
const { acceptCreditAtAcceptance, acceptCreditFinal, acceptCreditLive, acceptShadowEnv } = await import("../lib/acceptenv.ts");
const { ledgerStatusEnv } = await import("../lib/ledgerstatusenv.ts");
const { d1CreditBatch, DESK_D1_SCHEMA } = await import("../lib/deskd1.ts");
const { applyProfileSlice } = await import("../lib/ledgercore.ts");
const { takenView } = await import("../lib/taken-core.ts");
const { acceptedMessage, CREDITED_ACCEPT_SQL, CREDITED_MIRROR_SQL } = await import("../lib/mailcore.ts");
const { HOURS_ACCEPT_SQL, HOURS_MIRROR_SQL, HOURS_SQL, MINE_ACCEPT_SQL, MINE_MIRROR_SQL, siteMine } = await import("../lib/work.ts");
const verdictRoute = await import("../app/api/verdict/route.ts");
const queueRoute = await import("../app/api/queue/route.ts");
const receiptRoute = await import("../app/r/[seq]/route.ts");
const statusRoute = await import("../app/api/ledger-status/route.ts");

const ENV = "a".repeat(40), MIRROR = "b".repeat(40), LATER = "c".repeat(40);
const RECEIVED = "2026-12-18T00:00:00.000Z", ACCEPTED = "2026-12-19T00:00:00.000Z";
const LANDED = "2026-12-19T00:10:00.000Z", CLAIM = "credit-switch-claim";
const PATH = "proofs/a.lean", LINK = `https://site.test/r/1#${PATH}`;
const MODES = [
  {name:"OFF by default", flags:{}, live:false, final:false},
  {name:"FINAL alone does nothing", flags:{OMA_ACCEPT_CREDIT_FINAL:"1"}, live:false, final:false},
  {name:"non-1 CREDIT with FINAL does nothing", flags:{OMA_ACCEPT_CREDIT:"true", OMA_ACCEPT_CREDIT_FINAL:"1"}, live:false, final:false},
  {name:"CREDIT=1 with FINAL unset", flags:{OMA_ACCEPT_CREDIT:"1"}, live:true, final:false},
  {name:"CREDIT=1 with FINAL=0", flags:{OMA_ACCEPT_CREDIT:"1", OMA_ACCEPT_CREDIT_FINAL:"0"}, live:true, final:false},
  {name:"CREDIT=1 with FINAL=true", flags:{OMA_ACCEPT_CREDIT:"1", OMA_ACCEPT_CREDIT_FINAL:"true"}, live:true, final:false},
  {name:"CREDIT=1 and FINAL=1", flags:{OMA_ACCEPT_CREDIT:"1", OMA_ACCEPT_CREDIT_FINAL:"1"}, live:true, final:true},
];

function d1(db) {
  const mk = (sql, args = []) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({results:db.prepare(sql).all(...args)}),
    run: async () => db.prepare(sql).run(...args),
    _run: () => /^\s*(SELECT|WITH)/i.test(sql) ? {results:db.prepare(sql).all(...args)} : db.prepare(sql).run(...args),
  });
  return {prepare:sql => mk(sql), async batch(stmts) {
    db.exec("BEGIN");
    try {const out = stmts.map(s => s._run()); db.exec("COMMIT"); return out;}
    catch (e) {db.exec("ROLLBACK"); throw e;}
  }};
}
async function queue(action, body = {}) {
  const res = await queueRoute.POST(new Request("https://site.test/api/queue", {
    method:"POST", body:JSON.stringify({action, oidc:"batch", ...body}),
  }));
  return {status:res.status, body:await res.json()};
}
async function verdict(mergeSha) {
  return observedLater(() => verdictRaw(mergeSha));
}
async function verdictRaw(mergeSha) {
  const res = await verdictRoute.POST(new Request("https://site.test/api/verdict", {
    method:"POST", body:JSON.stringify({receipt:1, oidc:"batch", mergeSha}),
  }));
  return {status:res.status, body:await res.json()};
}
// (FINAL off, as main: an accepted row is paid only once its catalogue is confirmed, main observed after the acceptance
// with the env_commit's catalogue: lib/submitstore.ts ACCEPT_CATALOGUE_CONFIRMED. The fixture records ENV's catalogue
// and observes main an hour later only around each payment read, so acceptances still see a fresh index)
async function observedLater(fn) {
  const db = globalThis.__creditFixture?.db;
  if (!db) return fn();
  const was = db.prepare("SELECT observed_at, obs_commit FROM main_sync WHERE k = 1").get();
  db.prepare("UPDATE main_sync SET observed_at = ?, obs_commit = commit_sha WHERE k = 1").run(new Date(Date.now() + 3600_000).toISOString());
  try { return await fn(); } finally { db.prepare("UPDATE main_sync SET observed_at = ?, obs_commit = ? WHERE k = 1").run(was.observed_at, was.obs_commit); }
}
const owed = async () => observedLater(async () => {
  const r = await queue("owed");
  assert.equal(r.status, 200);
  return r.body.files.map(x => [x.seq, x.landedSha]);
});
let storeModule = 0;
async function setup(t, mode, realStore = false) {
  resetAcceptSchema(); resetPrLedgerSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  t.after(() => db.close());
  globalThis.__creditEnv = {SUBMISSIONS:dbx, OMA_ACCEPT_SHADOW:"1", ...mode.flags};
  assert.equal(acceptCreditLive(), mode.live);
  assert.equal(acceptCreditFinal(), mode.final);
  assert.equal(acceptShadowEnv().credit, mode.live);
  assert.equal(acceptShadowEnv().creditFinal, mode.final);
  assert.equal(ledgerStatusEnv().creditFinal, mode.final);
  // Production submitenv keeps one store per isolate; a fresh module URL models a deployment for each mode.
  const store = realStore
    ? (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore()
    : new D1SubmitStore(dbx, {creditFinal:!acceptCreditAtAcceptance()});
  await store.init(); await ensureAcceptSchema(dbx); await ensurePrLedgerSchema(dbx);
  const content = "theorem OMA.proof : True := trivial\n", sha = "d".repeat(64), blob = "e".repeat(40);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'test-agent', 'test-model', '', '', 'k', 1, 1, 'live', '[]')").run(RECEIVED);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(RECEIVED, PATH, blob, sha);
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, Buffer.byteLength(content), content);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', ?, ?, ?)").run(CLAIM, LANDED, ACCEPTED);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)").run(ENV, ACCEPTED, ACCEPTED);
  db.prepare("INSERT OR REPLACE INTO main_sync_hist (commit_sha, first_at, last_at, catalogue) VALUES (?, ?, ?, ?)")
    .run(ENV, ACCEPTED, ACCEPTED, "content/proposals=" + "1".repeat(40) + ";content/physics/problems=-");
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(RECEIVED, ACCEPTED, ACCEPTED);
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('accept_credit_on', ?)").run(RECEIVED);
  db.exec(DESK_D1_SCHEMA);
  const f = globalThis.__creditFixture = {db, dbx, store, content};
  f.creditSink = async args => (await d1CreditBatch(dbx, [{fn:"verdict2", args}]))[0].body;
  await f.creditSink({problem:"previous", handle:"alice", pr:"https://site.test/r/99#proofs/previous.lean",
    verdict:"accepted", polarity:"proof", points:12});
  f.profile = () => {
    const solutions = db.prepare("SELECT * FROM oma_desk_solutions WHERE handle = 'alice' AND verdict = 'accepted'").all();
    return applyProfileSlice({handle:"alice", solutions, points:solutions.reduce((n, s) => n + s.points, 0), events:[], live:[], claims:0},
      "alice", {name:"alice", rows:[], events:[], closures:[]}, () => false);
  };
  f.accept = (claim = CLAIM) => queue("accept", {claim, files:[{seq:1, path:PATH, sha256:sha, gitBlob:blob,
    envCommit:ENV, verdict:"accepted", prereqs:[], admit:"ok", admitAt:ENV, envOnMain:{env:ENV, main:ENV},
    replacesBlob:null, receipt:{key_id:"production"}}]});
  return f;
}
async function views(f) {
  const holds = (await f.store.deskFinalHolds(true)).holds;
  const taken = takenView(["a"], "bob", new Map(), new Set(), "o/r", holds, Date.now(), new Set(), !acceptCreditAtAcceptance()).a;
  const receipt = await (await receiptRoute.GET(new Request("https://site.test/r/1"), {params:Promise.resolve({seq:"1"})})).json();
  const res = await statusRoute.GET();
  assert.equal(res.status, 200);
  return {taken, receipt, status:await res.json(), points:f.profile().points, counts:await f.store.counts()};
}
async function pay(sha, ack = true) {
  assert.equal((await verdict(sha)).status, 200);
  if (ack) assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 1);
}

for (const mode of MODES) test(`switch matrix acceptance and visible credit: ${mode.name}`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, mode), accepted = await f.accept();
  assert.equal(accepted.status, 200);
  assert.equal(accepted.body.shadow, !mode.live);
  assert.equal(accepted.body.results[0].credited, mode.live && !mode.final);
  assert.equal(accepted.body.results[0].accepted === true, mode.live);
  assert.deepEqual({...f.db.prepare("SELECT state, credit, landed_at FROM sub_queue").get()}, {
    state:mode.live ? "accepted" : "claimed", credit:mode.live && !mode.final ? "owed" : null,
    landed_at:mode.live && !mode.final ? ACCEPTED : null,
  });
  let v = await views(f);
  assert.equal(v.points, 12, "acceptance itself has not yet paid the points ledger");
  assert.equal(v.status.switches.accept_credit, mode.live);
  assert.equal(v.status.switches.accept_credit_final, mode.final);
  assert.equal(v.status.would_credit_last_hour.credited, mode.live && !mode.final ? 1 : 0);
  assert.equal(v.counts.credit_owed ?? 0, mode.live && !mode.final ? 1 : 0);
  assert.equal(v.receipt.state, mode.live ? "accepted" : "queued");
  assert.equal(v.receipt.status, mode.final ? "checked, waiting to land" : undefined);
  for (const key of ["credited", "credit", "final", "landingFinal"]) assert.equal(v.receipt[key], undefined);
  assert.equal(v.taken.accepted === true, mode.live);
  if (mode.live && !mode.final) assert.match(v.taken.hint, /accepted and credited/);
  else assert.doesNotMatch(v.taken.hint, /credited|[1-9][0-9]* points/);
  assert.deepEqual(await owed(), mode.live && !mode.final ? [[1, ENV]] : []);
  if (mode.live && !mode.final) {
    await pay(ENV);
    v = await views(f);
    assert.equal(v.points, 19);
    assert.equal(v.counts.credit_ok, 1);
    assert.equal((await verdict(ENV)).body.already_credited, true);
    assert.deepEqual(await owed(), []);
  } else {
    for (const sha of [ENV, MIRROR]) assert.equal((await verdict(sha)).status, 409);
    assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 0);
    assert.equal(f.profile().points, 12);
  }
  if (!mode.live) {
    assert.deepEqual((await queue("mirror_pending")).body, {ok:true, more:false, files:[], parked:0}, "every switch off: main's (at-acceptance) mode");
    globalThis.__creditEnv.OMA_ACCEPT_SHADOW = "0";
    assert.equal(acceptShadowEnv(), null, "FINAL alone cannot even turn on shadow acceptance");
  }
});

for (const mode of [MODES[1], MODES[3], MODES[6]]) for (const path of ["mirror", "real landing after requeue"])
  test(`switch matrix settlement/replay via ${path}: ${mode.name}`, async t => {
    t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
    const f = await setup(t, mode);
    assert.equal((await f.accept()).status, 200);
    const identities = mirrorAcceptances(f.db, [1]);
    if (mode.live && !mode.final) await pay(ENV);
    const before = f.profile();
    t.mock.timers.setTime(Date.parse(LANDED));
    const mirror = (sha = MIRROR) => queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:sha, mergedAt:LANDED});
    const requeue = () => queue("mirror_requeue", {seqs:[1], acceptances:identities, reason:"basis_changed"});
    if (path === "mirror" && mode.live) {
      assert.equal((await mirror()).body.updated, 1);
      assert.equal((await mirror(LATER)).body.updated, 0);
      assert.equal((await requeue()).body.updated, 0, "a final mirror cannot be requeued");
      assert.equal((await views(f)).status.would_credit_last_hour.credited, 1);
    } else {
      if (mode.live) {
        assert.equal((await requeue()).body.updated, 1);
        assert.equal((await requeue()).body.updated, 0);
        assert.deepEqual(f.profile(), before, "requeue cannot add or revoke points");
        const q = f.db.prepare("SELECT state, credit, landed_at FROM sub_queue").get();
        assert.deepEqual({...q}, {state:"queued", credit:mode.final ? null : "ok", landed_at:mode.final ? null : ACCEPTED});
        const a = f.db.prepare("SELECT mirror_state, would_credit, would_credit_sans_ledger FROM sub_accept").get();
        assert.deepEqual({...a}, {mirror_state:null, would_credit:mode.final ? 0 : 1, would_credit_sans_ledger:mode.final ? 0 : 1});
        const v = await views(f);
        assert.equal(v.receipt.state, "queued");
        assert.equal(v.receipt.credited, undefined);
        assert.equal(v.status.would_credit_last_hour.credited, mode.final ? 0 : 1);
        assert.deepEqual(await owed(), [], "queued credit never enters the sweep");
        assert.deepEqual((await f.store.claim(1, 10000, CLAIM, 3600, new Date(), LANDED)).map(x => x.seq), [1]);
      } else {
        assert.equal((await requeue()).body.updated, 0);
        assert.equal((await mirror()).body.updated, 0);
      }
      assert.deepEqual((await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR}]})).body.results, [{seq:1, ok:true}]);
      if (mode.live) assert.equal((await mirror()).body.updated, 0, "stale mirror cannot overwrite a real landing");
    }
    assert.deepEqual(f.profile(), before, "landing changes eligibility, not the points ledger");
    assert.deepEqual(await owed(), mode.live && !mode.final ? [] : [[1, MIRROR]]);
    if (mode.live && !mode.final) {
      assert.equal((await verdict(MIRROR)).body.already_credited, true);
    } else {
      await pay(MIRROR, false); // Lose the acknowledgement: the sweep must safely retry the same receipt identity.
      assert.equal(f.profile().points, 19);
      assert.deepEqual(await owed(), [[1, MIRROR]]);
      await pay(MIRROR);
    }
    assert.equal(f.profile().points, 19);
    assert.equal((await verdict(MIRROR)).body.already_credited, true);
    assert.equal((await queue("credit", {results:[{seq:1, credit:"owed"}]})).body.updated, 0);
    assert.deepEqual(await owed(), []);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_events WHERE detail = ?").get(LINK).n, 1);
    if (mode.final && path === "mirror") {
      const v = await views(f);
      assert.equal(v.receipt.credited, true);
      assert.equal(v.receipt.final, true);
      assert.equal(v.receipt.landingFinal, true);
      assert.equal(v.receipt.landed, MIRROR);
    }
  });

test("enabling FINAL preserves an already settled acceptance through requeue and real landing", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3]);
  await f.accept(); await pay(ENV);
  const before = f.profile(), identities = mirrorAcceptances(f.db, [1]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "1";
  f.store = new D1SubmitStore(f.dbx, {creditFinal:acceptCreditFinal()});
  assert.equal(acceptCreditFinal(), true);
  assert.equal((await queue("mirror_requeue", {seqs:[1], acceptances:identities, reason:"basis_changed"})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit FROM sub_queue").get().credit, "ok");
  assert.deepEqual(f.profile(), before);
  assert.equal((await views(f)).status.would_credit_last_hour.credited, 1);
  t.mock.timers.setTime(Date.parse(LANDED));
  await f.store.claim(1, 10000, CLAIM, 3600, new Date(), LANDED);
  await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR}]});
  assert.deepEqual(await owed(), []);
  assert.equal((await verdict(MIRROR)).body.already_credited, true);
  assert.deepEqual(f.profile(), before);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
});

test("production submitenv threads the effective FINAL switch into the store", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  for (const mode of [MODES[1], MODES[3], MODES[6]]) {
    const f = await setup(t, mode, true);
    assert.equal((await f.accept()).status, 200);
    assert.deepEqual({...f.db.prepare("SELECT state, credit, landed_at FROM sub_queue").get()}, {
      state:mode.live ? "accepted" : "claimed", credit:mode.live && !mode.final ? "owed" : null,
      landed_at:mode.live && !mode.final ? ACCEPTED : null,
    });
    assert.deepEqual(await owed(), mode.live && !mode.final ? [[1, ENV]] : []);
  }
});

test("switching CREDIT off keeps provisional credit hidden and unpayable, regardless of FINAL", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  // Older pending rows may have a provisional label, but no score time or settled credit.
  f.db.prepare("UPDATE sub_queue SET credit = 'owed' WHERE seq = 1").run();
  let previous;
  for (const final of [undefined, "0", "1"]) {
    globalThis.__creditEnv.OMA_ACCEPT_CREDIT = "0";
    globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = final;
    f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
    assert.equal(acceptCreditFinal(), false);
    const response = await f.accept();
    assert.equal(response.body.shadow, true);
    assert.equal(response.body.results[0].credited, false);
    assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 0);
    assert.equal((await verdict(ENV)).status, 409);
    assert.equal((await verdict(MIRROR)).status, 409);
    assert.deepEqual(await owed(), []);
    const v = await views(f);
    assert.equal(v.points, 12);
    assert.equal(v.receipt.status, "checked, waiting to land");
    for (const key of ["credited", "credit", "final", "landingFinal"]) assert.equal(v.receipt[key], undefined);
    assert.doesNotMatch(v.taken.hint, /credited|[1-9][0-9]* points/);
    assert.equal(v.status.switches.accept_credit_final, false);
    assert.equal(v.status.would_credit_last_hour.credited, 0);
    assert.equal(v.counts.credit_owed ?? 0, 0);
    const stable = {receipt:v.receipt, taken:v.taken, hour:v.status.would_credit_last_hour, points:v.points, counts:v.counts};
    if (previous) assert.deepEqual(stable, previous, "FINAL alone changes none of the OFF-mode views");
    previous = stable;
  }
});

test("disabling FINAL with CREDIT still on cannot display provisional acceptance as credited", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  assert.equal((await f.accept()).body.results[0].credited, false);
  const identities = mirrorAcceptances(f.db, [1]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "0";
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  assert.equal(acceptCreditLive(), true);
  assert.equal(acceptCreditAtAcceptance(), true);
  for (let retry = 0; retry < 2; retry++) {
    const response = await f.accept();
    assert.equal(response.status, 200);
    assert.equal(response.body.shadow, false);
    assert.equal(response.body.results[0].accepted, true);
    assert.equal(response.body.results[0].credited, false);
    assert.deepEqual({...f.db.prepare("SELECT q.credit, q.landed_at, a.credited_at FROM sub_queue q JOIN sub_accept a USING (seq)").get()},
      {credit:null, landed_at:null, credited_at:null});
    const v = await views(f);
    assert.match(v.taken.hint, /checked, waiting to land/);
    assert.doesNotMatch(v.taken.hint, /credited/);
    assert.equal(v.points, 12);
    assert.deepEqual(await owed(), []);
    for (const sha of [ENV, MIRROR]) assert.equal((await verdict(sha)).status, 409);
  }
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  assert.equal((await f.accept()).body.results[0].credited, true);
  assert.deepEqual(await owed(), [[1, MIRROR]]);
  await pay(MIRROR);
  assert.equal(f.profile().points, 19);
});

test("base mode mirror before the sweep preserves acceptance score time and env-commit credit", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3]);
  await f.accept();
  const identities = mirrorAcceptances(f.db, [1]);
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  assert.deepEqual({...f.db.prepare("SELECT credit, landed_at, landed_sha FROM sub_queue").get()},
    {credit:"owed", landed_at:ACCEPTED, landed_sha:null});
  assert.deepEqual(await owed(), [[1, ENV]]);
  assert.equal((await verdict(MIRROR)).status, 409);
  await pay(ENV, false);
  await pay(ENV);
  assert.equal(f.profile().points, 19);
  assert.deepEqual(await owed(), []);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
});

test("base mode reacceptance keeps owed or settled credit and its original score time", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3]);
  await f.accept();
  for (const credit of ["owed", "ok"]) {
    const claim = `${CLAIM}-${credit}`;
    const identities = mirrorAcceptances(f.db, [1]);
    assert.equal((await queue("mirror_requeue", {seqs:[1], acceptances:identities, reason:"basis_changed"})).body.updated, 1);
    assert.deepEqual({...f.db.prepare("SELECT credit, landed_at FROM sub_queue").get()}, {credit, landed_at:ACCEPTED});
    assert.deepEqual(await owed(), []);
    assert.deepEqual((await f.store.claim(1, 10000, claim, 3600, new Date(), ACCEPTED)).map(x => x.seq), [1]);
    assert.equal((await f.accept(claim)).body.results[0].credited, true);
    assert.deepEqual({...f.db.prepare("SELECT credit, landed_at FROM sub_queue").get()}, {credit, landed_at:ACCEPTED});
    assert.deepEqual(await owed(), credit === "owed" ? [[1, ENV]] : []);
    if (credit === "owed") await pay(ENV);
    else assert.equal((await verdict(ENV)).body.already_credited, true);
    assert.equal(f.profile().points, 19);
  }
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_events WHERE detail = ?").get(LINK).n, 1);
});

for (const mode of [MODES[4], MODES[6]]) for (const final of [undefined, "0", "1"])
for (const action of ["mirrored", "mirror_requeue"])
test(`drain after ${mode.name}: CREDIT=SHADOW=0, FINAL=${final}, ${action}`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, mode, true);
  await f.accept();
  const identities = mirrorAcceptances(f.db, [1]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT = "0";
  globalThis.__creditEnv.OMA_ACCEPT_SHADOW = "0";
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = final;
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  assert.equal(acceptShadowEnv(), null);
  assert.equal((await queue("mirror_pending")).body.files.length, 1);
  assert.deepEqual(await owed(), mode.final ? [] : [[1, ENV]]);
  if (mode.final) assert.equal((await verdict(ENV)).status, 409);
  t.mock.timers.setTime(Date.parse(LANDED));
  const report = {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED, reason:"credit disabled"};
  for (const kill of ["env", "db"]) {
    if (kill === "env") globalThis.__creditEnv.OMA_ACCEPT_KILL = "1";
    else f.db.exec("INSERT INTO sub_meta VALUES ('accept_kill', 'stop')");
    assert.equal((await queue(action, report)).body.error, "accept_killed");
    if (kill === "env") globalThis.__creditEnv.OMA_ACCEPT_KILL = "0";
    else f.db.exec("DELETE FROM sub_meta WHERE k = 'accept_kill'");
  }
  assert.equal((await queue(action, report)).body.updated, 1);
  assert.equal((await queue(action, report)).body.updated, 0);
  assert.deepEqual((await queue("mirror_pending")).body, {ok:true, more:false, files:[], parked:0}, "every switch off: main's (at-acceptance) mode");
  if (action === "mirror_requeue") {
    const row = f.db.prepare("SELECT credit, landed_at FROM sub_queue").get();
    assert.deepEqual({...row}, {credit:mode.final ? null : "owed", landed_at:mode.final ? null : ACCEPTED});
    assert.equal(f.db.prepare("SELECT credited_at FROM sub_accept").get().credited_at, mode.final ? null : ACCEPTED);
    assert.deepEqual(await owed(), []);
    assert.equal((await f.store.claim(1, 10000, CLAIM, 3600, new Date(), LANDED)).length, 1);
    assert.deepEqual((await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR}]})).body.results, [{seq:1, ok:true}]);
  }
  const [[seq, sha]] = await owed();
  assert.equal(seq, 1);
  await pay(sha);
  assert.equal(f.profile().points, 19);
  assert.deepEqual(await owed(), []);
  assert.equal((await verdict(sha)).body.already_credited, true);
  assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue").get().landed_at, mode.final ? LANDED : ACCEPTED);
});

for (const order of [[1, 2], [2, 1], "together"])
test(`provisional same-path receipts pay only the first landing: ${order}`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6]);
  await f.accept();
  // Model two historical/racing acceptances which admission normally keeps apart.
  f.db.exec(`INSERT INTO sub_receipts SELECT 2, received_at, handle, path, git_blob, sha256, submission,
    sig_digest, prev_hash, entry_hash FROM sub_receipts WHERE seq = 1`);
  f.db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (2, 'sub1', 'claimed', ?, ?, ?)")
    .run(CLAIM, LANDED, ACCEPTED);
  f.db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    SELECT 2, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, 1, 1 FROM sub_accept WHERE seq = 1`).run();
  await f.dbx.batch(f.store.acceptCreditStmts(2, CLAIM, new Date()));
  for (const seq of [1, 2]) assert.equal((await f.store.receiptForCredit(seq)).pathCredited, false, "provisional is not credited");
  const report = async seqs => queue("mirrored", {seqs, acceptances:mirrorAcceptances(f.db, seqs), mirror_sha:MIRROR, mergedAt:LANDED});
  t.mock.timers.setTime(Date.parse(LANDED));
  if (order === "together") assert.equal((await report([2, 1])).body.updated, 2);
  else {
    assert.equal((await report([order[0]])).body.updated, 1);
    assert.deepEqual(await owed(), [[order[0], MIRROR]], "the other provisional receipt cannot block payment");
    assert.equal((await report([order[1]])).body.updated, 1);
  }
  const winner = order === "together" ? 1 : order[0];
  assert.equal((await report([3 - winner])).body.updated, 0, "a known duplicate remains closed");
  assert.deepEqual(await owed(), [[winner, MIRROR]]);
  assert.equal((await views(f)).status.would_credit_last_hour.credited, 1);
  const awards = [], creditSink = f.creditSink;
  f.creditSink = args => {awards.push(args); return creditSink(args);};
  for (const seq of [winner, 3 - winner]) {
    const res = await verdictRoute.POST(new Request("https://site.test/api/verdict", {
      method:"POST", body:JSON.stringify({receipt:seq, oidc:"batch", mergeSha:MIRROR}),
    }));
    assert.equal(res.status, 200);
    assert.equal((await queue("credit", {results:[{seq, credit:"ok"}]})).body.updated, seq === winner ? 1 : 0);
  }
  assert.equal(awards.length, 1, "distinct receipt URLs cannot both reach the points service");
  assert.deepEqual(await owed(), []);
  assert.equal(f.profile().points, 19);
});

test("disabling FINAL (1 -> 0) keeps a pending provisional row unpaid once another receipt landed the path", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  assert.equal((await f.accept()).body.results[0].credited, false);
  const id1 = mirrorAcceptances(f.db, [1]);
  // Ordinary receipt r2 lands the same bytes at the same path and earns credit before r1 mirrors.
  f.db.exec(`INSERT INTO sub_receipts SELECT 2, received_at, 'bob', path, git_blob, sha256, submission,
    sig_digest, prev_hash, entry_hash FROM sub_receipts WHERE seq = 1`);
  f.db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, landed_sha, landed_at, credit, updated_at) VALUES (2, 'sub1', 'landed', NULL, NULL, ?, ?, 'owed', ?)")
    .run(MIRROR, LANDED, LANDED);
  t.mock.timers.setTime(Date.parse(LANDED));
  const awards = [], creditSink = f.creditSink;
  f.creditSink = args => {awards.push(args); return creditSink(args);};
  const r2v = await verdictRoute.POST(new Request("https://site.test/api/verdict", {
    method:"POST", body:JSON.stringify({receipt:2, oidc:"batch", mergeSha:MIRROR}),
  }));
  assert.equal(r2v.status, 200);
  assert.equal((await queue("credit", {results:[{seq:2, credit:"ok"}]})).body.updated, 1);
  assert.equal(awards.length, 1);
  // Operator switches OMA_ACCEPT_CREDIT_FINAL from 1 -> 0 (keeping OMA_ACCEPT_CREDIT=1).
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "0";
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  assert.equal(acceptCreditAtAcceptance(), true);
  // mirror_pending still marks r1 credited: false (persisted provenance).
  const pending = await queue("mirror_pending");
  assert.equal(pending.body.creditFinal ?? false, false, "off: absent (main's response)");
  assert.deepEqual(pending.body.files.map(x => [x.seq, x.credited]), [[1, false]]);
  // Even if an older caller reports mirrored { already: true } on provisional r1 with FINAL off, unowned still blocks payment.
  // Also seed a stale unpaid provisional label to verify duplicate cleanup runs unconditionally.
  f.db.prepare("UPDATE sub_queue SET credit = 'owed' WHERE seq = 1").run();
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:id1, mirror_sha:MIRROR, mergedAt:LANDED, already:true})).body.updated, 1);
  assert.deepEqual({...f.db.prepare("SELECT credit, landed_at, landed_sha FROM sub_queue WHERE seq = 1").get()},
    {credit:null, landed_at:null, landed_sha:null});
  assert.equal(f.db.prepare("SELECT credited_at FROM sub_accept WHERE seq = 1").get().credited_at, null);
  assert.deepEqual(await owed(), []);
  assert.deepEqual((await verdict(MIRROR)).body, {ok:true, already_credited:true});
  assert.equal(awards.length, 1, "provisional r1 stays unpaid when FINAL is switched off");
});

test("FINAL-off requeue of a leftover provisional row clears sub_accept_double and would_credit", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  const id1 = mirrorAcceptances(f.db, [1]);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM sub_accept_double WHERE seq = 1").get().n, 1);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "0";
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  assert.equal((await queue("mirror_requeue", {seqs:[1], acceptances:id1, reason:"already_proved:main"})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM sub_accept_double WHERE seq = 1").get().n, 0);
  assert.deepEqual({...f.db.prepare("SELECT would_credit, would_credit_sans_ledger FROM sub_accept WHERE seq = 1").get()},
    {would_credit:0, would_credit_sans_ledger:0});
});

test("FINAL-off mail and work queries include unmirrored at-acceptance credits and exclude provisional rows", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3], true);
  await f.accept();
  await pay(ENV); // seq 1: credited at acceptance (credit='ok', landed_at=ACCEPTED, mirror_state='pending')
  // Add a surviving provisional row seq 2 (credit=NULL, landed_at=NULL, mirror_state='pending')
  f.db.prepare("INSERT INTO sub_receipts VALUES (2, ?, 'alice', 'proofs/prov.lean', ?, ?, 'sub1', 'd', 'p', 'h')")
    .run(RECEIVED, "f".repeat(40), "9".repeat(64));
  f.db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (2, 'sub1', 'accepted', ?)").run(ACCEPTED);
  f.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state)
    VALUES (2, 'proofs/prov.lean', ?, ?, ?, 1, 1, 'pending')`).run("9".repeat(64), ACCEPTED, ACCEPTED);
  // Mail query: CREDITED_ACCEPT_SQL includes seq 1 (on_main=0) and excludes provisional seq 2.
  const mailArgs = ["alice", "2026-10-01T00:00:00.000Z", RECEIVED, RECEIVED, 0];
  assert.deepEqual(f.db.prepare(CREDITED_ACCEPT_SQL).all(...mailArgs).map(r => [r.seq, r.on_main]), [[1, 0]]);
  // (the mirror query reads the ledger's rule: seq 1, credited at acceptance, stays told and not on main; seq 2 waits)
  assert.deepEqual(f.db.prepare(CREDITED_MIRROR_SQL).all(...mailArgs).map(r => [r.seq, r.on_main]), [[1, 0]]);
  const baseMsg = acceptedMessage({base:"https://site.test", handle:"alice", total:1, items:[{id:"a", onMain:false}], token:"t"});
  assert.match(baseMsg.text, /is credited to @alice\. It will be copied to the public repository later\./, "FINAL off: main's wording");
  assert.match(baseMsg.text, /They can be zero/);
  const finalMsg = acceptedMessage({base:"https://site.test", handle:"alice", total:1, items:[{id:"a", onMain:false}], token:"t", creditFinal:true});
  assert.match(finalMsg.text, /checked, waiting to land/);
  assert.doesNotMatch(finalMsg.text, /credited|copied/i);
  // Work & hours queries: MINE_ACCEPT_SQL / HOURS_ACCEPT_SQL show seq 1 as landed and keep provisional seq 2 in waiting.
  const mineAcc = siteMine(f.db.prepare(MINE_ACCEPT_SQL).all("alice"));
  assert.deepEqual([mineAcc.counts.landed, mineAcc.counts.waiting], [1, 1]);
  assert.deepEqual(mineAcc.landed.map(x => x.seq), [1]);
  assert.deepEqual(mineAcc.waiting.map(x => [x.seq, x.mirrorPending]), [[2, true]]);
  assert.deepEqual(f.db.prepare(HOURS_ACCEPT_SQL).all(RECEIVED).map(r => [r.k, r.n]), [["l", 1]]);
  const mineMir = siteMine(f.db.prepare(MINE_MIRROR_SQL).all("alice"));
  assert.deepEqual([mineMir.counts.landed, mineMir.counts.waiting], [1, 1]);
  assert.deepEqual(f.db.prepare(HOURS_MIRROR_SQL).all(RECEIVED).map(r => [r.k, r.n]), [["l", 1]]);
});

test("turning FINAL on after a CREDIT-only period lowers no merged count, hour, waiting line or mail (switch order)", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true); // CREDIT=1, FINAL=0
  await f.accept();
  await pay(ENV); // seq 1: credited at acceptance, mirror pending
  assert.notEqual(f.db.prepare("SELECT credited_at FROM sub_accept WHERE seq = 1").get().credited_at, null);
  // seq 2: a row left provisional (credited_at NULL, no landing time): it waits in every mode
  f.db.prepare("INSERT INTO sub_receipts VALUES (2, ?, 'alice', 'proofs/prov.lean', ?, ?, 'sub1', 'd', 'p', 'h')")
    .run(RECEIVED, "f".repeat(40), "9".repeat(64));
  f.db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (2, 'sub1', 'accepted', ?)").run(ACCEPTED);
  f.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state)
    VALUES (2, 'proofs/prov.lean', ?, ?, ?, 1, 1, 'pending')`).run("9".repeat(64), ACCEPTED, ACCEPTED);
  const mailArgs = ["alice", "2026-10-01T00:00:00.000Z", RECEIVED, RECEIVED, 0];
  // (the waiting line: components/WorkView.tsx ownSite, waiting less those checked and waiting for the mirror)
  const view = (mine, hours, mail) => {
    const m = siteMine(f.db.prepare(mine).all("alice"));
    return {landed:m.landed.map(x => [x.seq, x.credit]), merged:m.counts.landed, waiting:m.counts.waiting,
      line:[m.counts.waiting - m.waiting.filter(x => x.mirrorPending).length, m.counts.owed, m.counts.held],
      pending:m.waiting.map(x => [x.seq, x.mirrorPending === true]),
      hours:f.db.prepare(hours).all(RECEIVED).map(r => [r.k, r.n]),
      mail:f.db.prepare(mail).all(...mailArgs).map(r => [r.seq, r.on_main])};
  };
  assert.equal(acceptCreditAtAcceptance(), true);
  const before = view(MINE_ACCEPT_SQL, HOURS_ACCEPT_SQL, CREDITED_ACCEPT_SQL);
  assert.deepEqual(before, {landed:[[1, "ok"]], merged:1, waiting:1, line:[0, 0, 0], pending:[[2, true]], hours:[["l", 1]], mail:[[1, 0]]});
  // The next deploy turns FINAL on: the reads switch to the mirror queries, and nothing shown drops.
  globalThis.__creditEnv = {...globalThis.__creditEnv, OMA_ACCEPT_CREDIT_FINAL:"1"};
  assert.equal(acceptCreditFinal(), true);
  assert.deepEqual(view(MINE_MIRROR_SQL, HOURS_MIRROR_SQL, CREDITED_MIRROR_SQL), before);
  // Once mirrored: still merged, now on main; the provisional row still waits.
  f.db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = ? WHERE seq = 1").run("c".repeat(40));
  assert.deepEqual(view(MINE_MIRROR_SQL, HOURS_MIRROR_SQL, CREDITED_MIRROR_SQL), {...before, mail:[[1, 1]]});
  // FINAL off reads as before this change (main's queries, untouched).
  assert.equal(HOURS_ACCEPT_SQL, HOURS_SQL);
});

test("owed() reports acceptBasis env vs mirror for accepted rows and omits it for landed rows", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  // Base mode (FINAL=0): env_commit before and after mirror (since credited_at was latched at acceptance); main's fields,
  // no acceptBasis (tools/site_batch.sh reads absent as env).
  const fEnv = await setup(t, MODES[4], true);
  await fEnv.accept();
  const check = async (want) => observedLater(async () => {
    const r = await queue("owed");
    assert.equal(r.status, 200);
    assert.deepEqual(r.body.files.map(x => [x.seq, x.state, x.landedSha, "acceptBasis" in x ? x.acceptBasis : null]), want);
  });
  await check([[1, "accepted", ENV, null]]);
  const idEnv = mirrorAcceptances(fEnv.db, [1]);
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:idEnv, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  await check([[1, "accepted", ENV, null]]);
  // FINAL mode (FINAL=1): mirror_sha with acceptBasis "mirror", preserved even after FINAL is turned off.
  t.mock.timers.setTime(Date.parse(ACCEPTED));
  const fMir = await setup(t, MODES[6], true);
  await fMir.accept();
  const idMir = mirrorAcceptances(fMir.db, [1]);
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:idMir, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  await check([[1, "accepted", MIRROR, "mirror"]]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "0";
  fMir.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  await check([[1, "accepted", MIRROR, "mirror"]]);
  // Ordinary landed row: acceptBasis is omitted (both withAccepted=true and false).
  fMir.db.prepare("INSERT INTO sub_receipts SELECT 2, received_at, handle, 'proofs/b.lean', git_blob, sha256, submission, sig_digest, prev_hash, entry_hash FROM sub_receipts WHERE seq = 1").run();
  fMir.db.prepare("INSERT INTO sub_queue (seq, submission, state, landed_sha, landed_at, credit, updated_at) VALUES (2, 'sub1', 'landed', ?, ?, 'owed', ?)").run(LATER, LANDED, LANDED);
  await check([[1, "accepted", MIRROR, "mirror"], [2, "landed", LATER, null]]);
  assert.deepEqual((await fMir.store.owed(new Date(LANDED), 10, false)).map(x => [x.seq, x.state, x.landedSha, "acceptBasis" in x]), [[2, "landed", LATER, false]]);
});

test("forgetMine clears the account's own list under both credit modes' keys (one of them is live whichever switch is on)", async () => {
  const { forgetMine, MINE_KEYS } = await import("../lib/work.ts");
  const { sha256Hex } = await import("../lib/authcore.ts");
  const { jsonCacheRequest } = await import("@/lib/edgecache");
  const deleted = [];
  const prev = globalThis.caches;
  globalThis.caches = { default: { delete: async (r) => { deleted.push(new Request(r).url); return true; } } };
  try { await forgetMine("octocat", "acct-1"); } finally { globalThis.caches = prev; }
  assert.deepEqual(MINE_KEYS, ["mine-accept-v2", "mine-final-v2"]);
  const want = await Promise.all(MINE_KEYS.map(async (k) => jsonCacheRequest(`work-own:v1:${await sha256Hex(JSON.stringify([k, "acct-1", "octocat"]))}`).url));
  assert.deepEqual(deleted.sort(), want.sort());
});

for (const mode of MODES.filter((m) => !m.final))
test(`final credit off pays exactly as main: a refused credit may still become ok, landed or accepted (${mode.name})`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, mode, true);
  // main's credit(): "credit IS NULL OR credit != 'ok'": the ledger's later 'ok' replaces a 'refused'; an 'ok' is final
  const credit = async (c) => (await queue("credit", {results:[{seq:1, credit:c}]})).body.updated;
  f.db.prepare("UPDATE sub_queue SET state = 'landed', landed_sha = ?, landed_at = ?, credit = 'refused' WHERE seq = 1").run(ENV, ACCEPTED);
  assert.equal(await credit("ok"), 1, "landed: refused, then ok");
  assert.equal(await credit("refused"), 0, "ok stays");
  // an acceptance credited at acceptance (credited_at set, as main writes it): the same
  f.db.prepare("UPDATE sub_queue SET state = 'accepted', landed_sha = NULL, credit = 'refused' WHERE seq = 1").run();
  f.db.prepare(`INSERT OR REPLACE INTO sub_accept (seq, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, would_credit,
    would_credit_sans_ledger, mirror_state, credited_at) VALUES (1, ?, ?, ?, ?, 'production', 1, ?, ?, 1, 1, 'pending', ?)`).run(CLAIM, PATH, "d".repeat(64), ENV, ACCEPTED, ACCEPTED, ACCEPTED);
  assert.equal(await credit("ok"), 1, "accepted at acceptance: refused, then ok");
  // a row an earlier final-credit deployment left provisional (credited_at NULL) is never paid with final credit off
  f.db.prepare("UPDATE sub_queue SET credit = 'refused' WHERE seq = 1").run();
  f.db.prepare("UPDATE sub_accept SET credited_at = NULL WHERE seq = 1").run();
  assert.equal(await credit("ok"), 0, "provisional: never paid here");
  assert.equal(f.db.prepare("SELECT credit FROM sub_queue WHERE seq = 1").get().credit, "refused");
});

// ---- r10: readers decide from stored facts, whichever switch a deploy has; switches may change mid-flight ----
const redeploy = async (f, flags) => {
  globalThis.__creditEnv = {...globalThis.__creditEnv, ...flags};
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
};

test("r10-1: credited at acceptance (CREDIT on), then FINAL on: a retry still answers credited", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  assert.equal((await f.accept()).body.results[0].credited, true);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  assert.equal(acceptCreditFinal(), true);
  assert.equal((await f.accept()).body.results[0].credited, true, "a credit is never taken back by a switch");
});

test("r10-2: credit_owed / credit_ok of a row credited at acceptance stay in /api/queue counts after FINAL is turned on", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  assert.equal((await f.store.counts()).credit_owed, 1);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  assert.equal((await f.store.counts()).credit_owed, 1, "owed by the same rule as the verdict: credited_at");
  assert.deepEqual(await owed(), [[1, ENV]]);
  await pay(ENV);
  f.store.countsMem = null;
  assert.equal((await f.store.counts()).credit_ok, 1);
});

test("r10-3: FINAL on then off: firstReceipts never takes a provisional row as landed", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  f.db.prepare("INSERT INTO sub_taken (sha256, path, seq, handle) VALUES (?, ?, 1, 'alice')").run("d".repeat(64), PATH);
  const ask = async () => (await f.store.firstReceipts([{sha256:"d".repeat(64), path:PATH}], {handle:"bob", live:true})).get(`${"d".repeat(64)} ${PATH}`) ??
    [...(await f.store.firstReceipts([{sha256:"d".repeat(64), path:PATH}], {handle:"bob", live:true})).values()][0];
  assert.equal((await ask()).landed, false);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"0"});
  assert.equal((await ask()).landed, false, "provisional: not landed, whatever the switch");
  // once mirrored it is landed in either mode
  t.mock.timers.setTime(Date.parse(LANDED));
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:mirrorAcceptances(f.db, [1]), mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  assert.equal((await ask()).landed, true);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"0"});
  assert.equal((await ask()).landed, true);
});

test("r10-4: a paid FINAL receipt keeps credited on /r/<seq>, and /api/desk/taken never says it waits again", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:mirrorAcceptances(f.db, [1]), mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  await pay(MIRROR);
  for (const flags of [{}, {OMA_ACCEPT_CREDIT_FINAL:"0"}, {OMA_ACCEPT_CREDIT_FINAL:"1"}]) {
    await redeploy(f, flags);
    const v = await views(f);
    assert.equal(v.receipt.credited, true, JSON.stringify(flags));
    if (v.taken) assert.doesNotMatch(v.taken.hint, /waiting to land/, JSON.stringify(flags));
  }
});

test("r10-5: the sweep's catalogue_unconfirmed retry (two hours) does not outlive the mirror's landing", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  // the sweep met 409 catalogue_unconfirmed and reported owed: tried again in two hours
  assert.equal((await queue("credit", {results:[{seq:1, credit:"owed"}]})).body.updated, 1);
  assert.notEqual(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, null);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:mirrorAcceptances(f.db, [1]), mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, null, "landed: payable now");
  assert.deepEqual((await owed()).map(([s]) => s), [1]);
});

test("r10-6: every switch off: no landing commit kept, main's checked hold for a mirror-requeued receipt", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[0], true);
  // a receipt the checking server accepted, then requeued by a mirror (refuse_reason mirror:...): main holds it as checked
  f.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, sig_ok, key_id, refuse_reason)
    VALUES (1, ?, ?, ?, ?, 0, 0, 1, 'production', 'mirror:basis_changed')`).run(PATH, "d".repeat(64), ACCEPTED, ACCEPTED);
  f.db.prepare("UPDATE sub_queue SET state = 'queued', claim = NULL WHERE seq = 1").run();
  const holds = (await f.store.deskFinalHolds(false)).holds;
  assert.equal(holds.get(PATH)?.checked, true, "main's checked hold");
  // a landing report with its commit time: main keeps no sub_landed_commit row
  f.db.prepare("UPDATE sub_queue SET state = 'claimed', claim = ?, claim_until = ? WHERE seq = 1").run(CLAIM, LANDED);
  assert.deepEqual((await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR, committedAt:ACCEPTED}]})).body.results, [{seq:1, ok:true}]);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM sub_landed_commit").get().n, 0);
});

test("r10-4b: a receipt credited and paid at acceptance does not go back to waiting on /api/desk/taken when FINAL is turned on", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  await pay(ENV);
  assert.match((await views(f)).taken.hint, /accepted and credited/);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  const v = await views(f);
  assert.match(v.taken.hint, /accepted and credited/);
  assert.doesNotMatch(v.taken.hint, /waiting to land/);
});

test("r10-7: mixed versions: an older mirror's replay updates 0 rows, and the verdict says already_credited", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  const identities = mirrorAcceptances(f.db, [1]);
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  await pay(MIRROR);
  const before = {...f.db.prepare("SELECT q.state, q.credit, q.landed_sha, q.landed_at, a.mirror_state, a.mirror_sha, a.credited_at FROM sub_queue q JOIN sub_accept a USING (seq)").get()};
  for (const flags of [{OMA_ACCEPT_CREDIT_FINAL:"1"}, {OMA_ACCEPT_CREDIT_FINAL:"0"}]) {
    await redeploy(f, flags);
    // main's mirror (receipt numbers only) and this one's, replayed
    assert.equal((await queue("mirrored", {seqs:[1], mirror_sha:MIRROR})).body.updated, 0);
    assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 0);
    assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:LATER, mergedAt:LANDED})).body.updated, 0);
    assert.equal((await verdict(MIRROR)).body.already_credited, true, JSON.stringify(flags));
    assert.deepEqual({...f.db.prepare("SELECT q.state, q.credit, q.landed_sha, q.landed_at, a.mirror_state, a.mirror_sha, a.credited_at FROM sub_queue q JOIN sub_accept a USING (seq)").get()}, before);
  }
  assert.equal(f.profile().points, 19);
});

for (const initial of [null, "owed"])
test(`a pending mirror credit settles once across retries (credit=${initial})`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  const ids = mirrorAcceptances(f.db, [1]);
  t.mock.timers.setTime(Date.parse(LANDED));
  // A finalized landing is waiting for its accounting decision.
  f.db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = ?, mirror_at = ? WHERE seq = 1").run(MIRROR, LANDED);
  f.db.prepare("UPDATE sub_queue SET credit = ? WHERE seq = 1").run(initial);
  const report = () => queue("mirrored", {seqs:[1], acceptances:ids, mirror_sha:MIRROR, mergedAt:LANDED});
  assert.equal((await views(f)).receipt.status, "landed, credit pending");
  assert.equal((await f.store.receiptForCredit(1)).pathCredited, false);
  assert.deepEqual(await owed(), []);
  assert.equal(f.profile().points, 12);

  t.mock.timers.setTime(Date.parse(LANDED) + 60_000);
  assert.equal((await report()).body.updated, 1);
  assert.equal((await report()).body.updated, 0);
  assert.deepEqual(await owed(), [[1, MIRROR]]);
  assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 1").get().landed_at, LANDED);
  await pay(MIRROR, false); // acknowledgement delayed
  assert.equal(f.profile().points, 19);
  assert.deepEqual(await owed(), [[1, MIRROR]]);
  assert.equal((await views(f)).receipt.status, "landed, credit pending");
  await pay(MIRROR);
  assert.equal((await views(f)).receipt.status, "credited");
  assert.equal((await report()).body.updated, 0);
  assert.equal((await verdict(MIRROR)).body.already_credited, true);
  assert.deepEqual(await owed(), []);
  assert.equal(f.profile().points, 19);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_events WHERE detail = ?").get(LINK).n, 1);
});

test("r10-8: a duplicate the mirror latched without credit is never answered credited, in either mode", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  // the row the mirror latched with no credit of its own (another receipt owned the path's payment)
  f.db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = ?, credited_at = NULL WHERE seq = 1").run(MIRROR);
  for (const flags of [{OMA_ACCEPT_CREDIT_FINAL:"1"}, {OMA_ACCEPT_CREDIT_FINAL:"0"}]) {
    await redeploy(f, flags);
    assert.equal((await f.accept()).body.results[0].credited, false, JSON.stringify(flags));
  }
});

test("r10-9: FINAL on, an older mirror's report by receipt numbers also ends an owed credit's retry timer", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  assert.equal((await queue("credit", {results:[{seq:1, credit:"owed"}]})).body.updated, 1);
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], mirror_sha:MIRROR})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, null);
  assert.deepEqual((await owed()).map(([s]) => s), [1]);
});

test("r10-10: every switch off: owed() gives no acceptBasis for a row credited at acceptance (main's fields)", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  await redeploy(f, {OMA_ACCEPT_CREDIT:"0", OMA_ACCEPT_CREDIT_FINAL:"0"});
  const files = await observedLater(async () => (await f.store.owed(new Date(), 10, true)));
  assert.equal(files.length, 1);
  assert.equal("acceptBasis" in files[0], false);
});

test("r10-11: FINAL off, a landing of a path a provisional row waits on keeps its commit time in the landing's transaction", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept(); // seq 1: provisional at PATH
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"0"});
  f.db.prepare("INSERT INTO sub_receipts VALUES (2, ?, 'bob', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(RECEIVED, PATH, "f".repeat(40), "8".repeat(64));
  f.db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (2, 'sub1', 'claimed', ?, ?, ?)").run(CLAIM, LANDED, ACCEPTED);
  const batch = f.dbx.batch.bind(f.dbx); let landedWith = null;
  f.dbx.batch = async (stmts) => { const out = await batch(stmts); if (landedWith === null && f.db.prepare("SELECT COUNT(*) AS n FROM sub_landed_commit").get().n) landedWith = stmts.length; return out; };
  assert.deepEqual((await f.store.report(CLAIM, [{seq:2, outcome:"landed", sha:LATER, committedAt:ACCEPTED}], new Date(LANDED)))?.length ?? 1, 1);
  f.dbx.batch = batch;
  assert.equal(f.db.prepare("SELECT at FROM sub_landed_commit WHERE seq = 2").get()?.at, ACCEPTED);
  assert.ok(landedWith > 1, "written in the landing's own batch");
});

test("r10-12: FINAL on, a late owed answer about an attempt before the mirror's landing sets no new retry timer", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], mirror_sha:MIRROR})).body.updated, 1);
  assert.equal((await queue("credit", {results:[{seq:1, credit:"owed", started:ACCEPTED}]})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, null);
  assert.deepEqual((await owed()).map(([s]) => s), [1]);
  // held keeps its own due time (a real answer about a later attempt)
  assert.equal((await queue("credit", {results:[{seq:1, credit:"held", due:"2027-01-01T00:00:00.000Z"}]})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, "2027-01-01T00:00:00.000Z");
});

test("r10-15: FINAL on, an owed answer about an attempt begun 3 h after the landing (or without started) keeps its two-hour wait", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], mirror_sha:MIRROR})).body.updated, 1);
  const later = Date.parse(LANDED) + 3 * 3600_000;
  t.mock.timers.setTime(later);
  assert.equal((await queue("credit", {results:[{seq:1, credit:"owed", started:new Date(later - 60_000).toISOString()}]})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, new Date(later + 2 * 3600_000).toISOString());
  assert.equal((await queue("credit", {results:[{seq:1, credit:"withheld"}]})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit_due FROM sub_queue WHERE seq = 1").get().credit_due, new Date(later + 2 * 3600_000).toISOString());
});

test("r10-16: FINAL on, 200 landed rows that keep failing never starve a newer credit: it is in the next pass", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  await f.accept();
  await redeploy(f, {OMA_ACCEPT_CREDIT_FINAL:"1"});
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], mirror_sha:MIRROR})).body.updated, 1);
  assert.equal((await queue("credit", {results:[{seq:1, credit:"owed", started:ACCEPTED}]})).body.updated, 1);
  // (200 more copies of the landed row, seq 2..201: 2..200 keep failing with 1, 201 is the newer one)
  for (const table of ["sub_receipts", "sub_queue", "sub_accept"]) {
    const cols = f.db.prepare(`PRAGMA table_info(${table})`).all().map((c) => c.name);
    const ins = f.db.prepare(`INSERT INTO ${table} (${cols.join(", ")}) SELECT ${cols.map((c) => (c === "seq" ? "?1" : c === "hz_seq" ? "COALESCE(hz_seq, 0) + ?1" : c)).join(", ")} FROM ${table} WHERE seq = 1`);
    for (let seq = 2; seq <= 201; seq++) ins.run(seq);
  }
  const owed = async (now) => (await f.store.owed(new Date(now), 200, true)).map((x) => x.seq);
  let now = Date.parse(LANDED) + 3600_000;
  t.mock.timers.setTime(now);
  const first = await owed(now);
  assert.equal(first.length, 200);
  assert.ok(!first.includes(201), "the first pass is full");
  await f.store.credit(first.map((seq) => ({seq, credit:"owed", started:new Date(now - 1000).toISOString()})), new Date(now));
  now += 300_000; t.mock.timers.setTime(now);
  assert.ok((await owed(now)).includes(201), "the newer credit is in the next pass");
});

test("r10-13: both switches off, an acceptance retry of a row credited at acceptance answers main's fields (no accepted)", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[4], true);
  assert.equal((await f.accept()).body.results[0].accepted, true, "on: said");
  await redeploy(f, {OMA_ACCEPT_CREDIT:"0", OMA_ACCEPT_CREDIT_FINAL:"0"});
  const r = (await f.accept()).body.results[0];
  assert.equal("accepted" in r, false);
});

test("r10-14: both switches off, an accept table without credited_at: an ordinary landing with its commit time lands", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[0], true);
  f.db.exec("DROP TABLE IF EXISTS sub_accept; CREATE TABLE sub_accept (seq INTEGER PRIMARY KEY, claim TEXT, would_credit INTEGER)");
  await redeploy(f, {});
  const r = await f.store.report(CLAIM, [{seq:1, outcome:"landed", sha:LATER, committedAt:ACCEPTED}], new Date(LANDED));
  assert.ok(r);
  assert.equal(f.db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "landed");
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM sub_landed_commit").get().n, 0, "main keeps none");
  assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 1);
});
