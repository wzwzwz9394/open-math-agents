// The science sections route Lean proofs to the mathematics desk. Keep their API and brief in step with that desk.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

process.env.CHEMISTRY_ON = "1";
const { state } = await import("./cs_desk_stub.mjs");
const { setUnread } = await import("../lib/handoutstop.ts");
const physics = JSON.parse(readFileSync(new URL("./physics_fixtures.json", import.meta.url))).cases.find((c) => c.name === "valid review proposal").obj;
const ids = { cs: "example-lean-ready", chemistry: "example-chem-ready", physics: physics.id };
state.glob["/content/physics/problems/*.json"] = { [`${physics.id}.json`]: { ...physics, verify: "lean" } };
state.glob["/data/cs_lean.json"]["/data/cs_lean.json"].twins["example-lean-unlisted"] = { same: ids.cs };

// Extend the CS desk fixture with one physics example and the route handlers' response class.
registerHooks({
  resolve(s, context, next) {
    if (s === "next/server") return next("data:text/javascript,export const NextResponse=Response", context);
    if (s === "@/lib/flags") return next("data:text/javascript,export const PHYSICS_ENABLED=true,CS_ENABLED=true,CHEMISTRY_ENABLED=true", context);
    if (s === "@/lib/physics") return next(new URL("../lib/physics.ts", import.meta.url).href, context);
    if (s === "@/lib/site") return next("data:text/javascript,export const SITE='https://example.invalid',REPO_URL='',decodeParam=decodeURIComponent", context);
    return next(s, context);
  },
  load(url, context, next) {
    const r = next(url, context);
    return url.endsWith("/lib/physics.ts") ? { ...r, source: String(r.source).replaceAll("import.meta.glob(", "globalThis.__csGlob(") } : r;
  },
});
const { callTool } = await import("../lib/mcp-tools.ts");
const pause = (on) => {
  process.env.DESK_PAUSE_UNREAD = on ? "1" : "0";
  setUnread("111", (i) => Object.values(ids)[i]);
};

for (const [section, id] of Object.entries(ids)) test(`${section}: only the handout waits for a reading`, async () => {
  const api = await import(`../app/api/${section}/route.ts`);
  const brief = await import(`../app/${section}/p/[id]/agent.txt/route.ts`);
  const row = async () => (await (await api.GET()).json()).problems.find((p) => p.id === id);
  const text = async () => (await brief.GET(null, { params: Promise.resolve({ id }) })).text();
  const agent = async () => (await callTool("lts_list_science", { section, id })).data;
  pause(false);
  assert.match(await text(), /next --problem/);
  assert.equal((await row()).reading, undefined);
  pause(true);
  for (const card of [await row(), await agent()]) {
    assert.equal(card.status, "open");
    assert.ok(card.reading.endsWith(`/p/${id}`));
    if (section !== "physics") assert.equal(card.take, null);
  }
  assert.match(await text(), /read against its source/);
  assert.doesNotMatch(await text(), /HOW TO WORK|next --problem|What is due now/);
  if (section === "cs") {
    const twin = (await callTool("lts_list_science", { section, id: "example-lean-unlisted" })).data;
    assert.ok(twin.reading.endsWith(`/p/${id}`));
    assert.doesNotMatch(twin.agent_brief, /next --problem/);
  }
  state.solved = [id];
  assert.equal((await row()).status, "checking");
  assert.doesNotMatch(await text(), /read against its source|next --problem/);
  state.solved = [];
});

test("a missing CS twin is neither offered nor waiting for a reading", async () => {
  const { csExtras, csProblem } = await import("../lib/cs.ts");
  const twins = state.glob["/data/cs_lean.json"]["/data/cs_lean.json"].twins;
  const id = "example-lean-unlisted";
  pause(true);
  try {
    twins[id].same = "missing-twin";
    setUnread("1", () => "missing-twin");
    const extra = csExtras(csProblem(id));
    assert.equal(extra.twin, undefined);
    assert.equal(extra.reading, undefined);
  } finally {
    twins[id].same = ids.cs;
    pause(false);
  }
});
