// Receipt-link display (/r/<seq>): landing is final before its credit settlement is final.
// The store projection is exercised by acceptshadow.test.mjs; here the actual route renders each projection.
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = {
  "@/lib/acceptenv": "export const acceptCreditAtAcceptance = () => false;",
  "next/server": `export const NextResponse = { json: (b, init = {}) => new Response(JSON.stringify(b), { status: init.status ?? 200, headers: init.headers }) };`,
  "@/lib/desk": `export const guarded = f => f; export const json = (b, status = 200) => new Response(JSON.stringify(b), { status });`,
  "@/lib/submitenv": `export const submitStore = () => globalThis.__receiptStore;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});
const { GET } = await import("../app/r/[seq]/route.ts");
const receipt = {
  seq: 9, submission: "submission-a", path: "proofs/a.lean", handle: "alice", receivedAt: "2026-12-21T12:00:00.000Z",
  gitBlob: "a".repeat(40), sha256: "a".repeat(64), sigDigest: "b".repeat(64), prevHash: "c".repeat(64), entryHash: "d".repeat(64),
};
const read = async (row) => {
  globalThis.__receiptStore = {
    receiptsAfter: async () => [receipt],
    submission: async () => ({ receipts: [{ seq: 9, ...row }] }),
  };
  const res = await GET(new Request("https://example.test/r/9"), { params: Promise.resolve({ seq: "9" }) });
  assert.equal(res.status, 200);
  return res.json();
};

test("/r/<seq>: accepted stays checked, waiting to land without any credited wording", async () => {
  for (const mirrorState of [undefined, null, "pending"]) {
    for (const credit of [undefined, null, "owed", "held", "withheld", "ok", "refused"]) {
      const body = await read({ state: "accepted", mirrorState, credit });
      assert.equal(body.final, undefined);
      assert.equal(body.landingFinal, undefined);
      assert.equal(body.status, "checked, waiting to land");
      assert.equal(body.landed, undefined);
      assert.doesNotMatch(JSON.stringify(body), /credited|final/);
    }
  }
});

test("/r/<seq>: a mirrored receipt with successful settlement is final and credited on every read", async () => {
  const row = { state: "accepted", mirrorState: "done", credit: "ok", landed: "e".repeat(40) };
  const body = await read(row);
  assert.equal(body.landingFinal, true);
  assert.equal(body.final, true);
  assert.equal(body.credited, true);
  assert.equal(body.credit, "ok");
  assert.equal(body.status, "credited");
  assert.equal(body.landed, row.landed);
  assert.deepEqual(await read(row), body, "repeated display reads use the latched landing and settlement");
});

test("/r/<seq>: landed receipts expose pending, held, withheld and refused credit without claiming credit", async () => {
  for (const [credit, status] of [[undefined, "landed, credit pending"], [null, "landed, credit pending"],
    ["owed", "landed, credit pending"], ["held", "landed, credit held"], ["withheld", "landed, credit withheld"],
    ["refused", "landed, credit refused"]]) {
    const row = { state: "accepted", mirrorState: "done", credit, landed: "e".repeat(40) };
    const body = await read(row);
    assert.equal(body.landingFinal, true);
    assert.equal(body.final, credit === "refused", "only settlement is final");
    assert.equal(body.credited, false);
    assert.equal(body.credit, credit ?? null);
    assert.equal(body.status, status);
    assert.equal(body.landed, row.landed);
    assert.deepEqual(await read(row), body);
  }
});

test("/r/<seq>: mirror-held rows and legacy switch-off states retain the ordinary queue response", async () => {
  for (const row of [{ state: "queued", reason: "basis_changed" }, { state: "landed", landed: "f".repeat(40) }, { state: "rejected", reason: "lint" }]) {
    const body = await read(row);
    assert.equal(body.state, row.state);
    assert.equal(body.reason, row.reason);
    assert.equal(body.landed, row.landed);
    for (const key of ["final", "landingFinal", "credited", "credit", "status", "mirrorState"]) assert.equal(body[key], undefined, key);
  }
});

test("/r/<seq>: an already-proved mirror skip shows its reason without credit", async () => {
  const reason = "mirror: already_proved:twin other is on main";
  const body = await read({ state: "queued", reason });
  assert.equal(body.reason, reason);
  assert.equal(body.state, "queued");
  assert.doesNotMatch(JSON.stringify(body), /credited|final/);
});
