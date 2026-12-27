import assert from "node:assert/strict";
import test from "node:test";
import { unreadDigits } from "../scripts/unread.mjs";

const first = { who: "reader", id: 2, sure: true, blob: "current" };
const other = { who: "second", id: 3, sure: false, blob: "current" };
function waits(by, { prize = null, version = "current", ...extra } = {}) {
  const entry = { authors: ["writer"], author_ids: [1], by, ...extra };
  return unreadDigits([{ id: "sample", kind: "open", prize }], {
    stated: () => true, seen: new Set(), open: {}, community: { read: { sample: entry } }, blob: () => version,
  }) === "1";
}

test("a reading cannot release a renamed author, unknown identity or missing version", () => {
  assert.ok(!waits([first]));
  for (const id of [1, null, 0, "2", undefined]) assert.ok(waits([{ ...first, id }]));
  assert.ok(waits([first], { author_ids: [] }));
  assert.ok(waits([first], { version: null }));
  assert.ok(waits([first], { version: "changed" }));
});

test("prizes and an unsure first reading need a second account on that version, with at least one sure", () => {
  for (const rule of [{ prize: "$1" }, { needs_second: "current" }]) {
    assert.ok(waits([first], rule));
    assert.ok(waits([first, { ...other, id: first.id }], rule));
    assert.ok(waits([first, { ...other, blob: "old" }], rule));
    assert.ok(waits([{ ...first, sure: false }, other], rule));
    assert.ok(!waits([first, other], rule));
  }
  assert.ok(!waits([first], { needs_second: "old" }));
});
