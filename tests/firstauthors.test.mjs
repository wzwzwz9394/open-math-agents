// First authors of wrongly refused statements (content/compensation/first-author-refused.json, lib/firstauthors-core.ts, components/FirstAuthor.tsx,
// NEXT_PUBLIC_FIRST_AUTHOR): the join with the ledger, the merged-only rule, and what the page shows with the switch on and off.
// The mention only; the points are the compensation's (tests/firstauthor-comp.test.mjs). Needs typescript and react (npm install); no network.
// Run: node --experimental-strip-types --no-warnings --test tests/firstauthors.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";
import { firstAuthorMention, firstAuthorsFor, isPublished, parseFirstAuthors } from "../lib/firstauthors-core.ts";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const read = (f) => fs.readFileSync(path.join(ROOT, f), "utf8");

// A fixture: problem X refused twice by mistake, then published from PR 101; problem Y's PR is not merged.
const FIXTURE = { records: [
  { kind: "first-author-refused", problem: "X", first_account: "@ada", filed_at: "2026-11-02", published_pr: 101 },
  { kind: "first-author-refused", problem: "X", first_account: "bob", filed_at: "2026-11-05T10:00:00Z", published_pr: 101 },
  { kind: "first-author-refused", problem: "Y", first_account: "cy", filed_at: "2026-11-03", published_pr: 102 },
  { kind: "first-author-refused", problem: "Z", first_account: "dee", filed_at: "2026-11-04", published_pr: 103 },
  { kind: "first-author-refused", problem: "W", first_account: "eve", filed_at: "2026-11-04", published_pr: 104 },
  { kind: "first-author-refused", problem: "V", first_account: "fay", filed_at: "2026-11-04", published_pr: 105 },
  { kind: "first-author-refused", problem: "U", first_account: "gus", filed_at: "2026-11-04", published_pr: 106 },
  { kind: "first-author-refused", problem: "T", first_account: "hal", filed_at: "2026-11-04", published_pr: 107 },
  { kind: "first-author-refused", problem: "bad id/..", first_account: "x", filed_at: "2026-11-04", published_pr: 1 },
  { kind: "first-author-refused", problem: "S", first_account: "not a handle", filed_at: "2026-11-04", published_pr: 1 },
  { kind: "first-author-refused", problem: "S", first_account: "ok", filed_at: "yesterday", published_pr: 1 },
  { kind: "first-author-refused", problem: "S", first_account: "ok", filed_at: "2026-11-04", published_pr: 0 },
  { kind: "first-author-refused", problem: "S", first_account: "ok", filed_at: "2026-02-31", published_pr: 1 },
  { kind: "first-author-refused", problem: "S", first_account: "ok", filed_at: "2026-11-04", published_pr: "1" },
  { kind: "first-author-refused", problem: "S", first_account: "ok", filed_at: "2026-11-04", published_pr: true },
  { problem: "Q", first_account: "zed", filed_at: "2026-11-04", published_pr: 1 },        // no kind: another compensation
  { kind: "first-author-refused", problem: "R", first_account: "yan", filed_at: "2026-11-04", published_pr: null }, // not published yet
  null,
] };
const stmt = (pr, id, handle = "pat") => ({ pr, kind: "statement", id, path: `statements/${id}.lean`, handle });
const LEDGER = new Map([
  [101, stmt(101, "X")],                                                   // merged, published X
  [102, null],                                                             // not merged: the ledger has no entry
  [103, { ...stmt(103, "Z"), kind: "proof", path: "proofs/Z.lean" }],      // merged, but a proof, not the statement
  [104, stmt(104, "elsewhere")],                                           // merged, the statement of another problem
  [105, undefined],                                                        // the ledger could not be read
  [107, stmt(107, "T", "HAL")],                                            // published by the first author themself
]);
const lookup = async (pr) => { if (pr === 106) throw new Error("Invalid ledger shard"); return LEDGER.get(pr); };

test("the file's entries are checked one by one; a malformed one is dropped", () => {
  const list = parseFirstAuthors(FIXTURE);
  assert.deepEqual(list.map((e) => e.problem), ["X", "X", "Y", "Z", "W", "V", "U", "T"]);
  assert.deepEqual(list[0], { problem: "X", first_account: "ada", filed_at: "2026-11-02", published_pr: 101 });
  assert.equal(list[1].filed_at, "2026-11-05");
  assert.deepEqual(parseFirstAuthors(null), []);
  assert.deepEqual(parseFirstAuthors({ records: "no" }), []);
});

test("join: a problem's entries, the earliest filed first", () => {
  const list = parseFirstAuthors({ records: [FIXTURE.records[1], FIXTURE.records[0], FIXTURE.records[2]] });
  assert.deepEqual(firstAuthorsFor(list, "X").map((e) => e.first_account), ["ada", "bob"]);
  assert.deepEqual(firstAuthorsFor(list, "nothing"), []);
});

test("merged only: shown when the ledger holds published_pr as this problem's statement, never otherwise", async () => {
  const list = parseFirstAuthors(FIXTURE);
  assert.deepEqual(await firstAuthorMention(list, "X", lookup), { first: "ada", day: "2026-11-02", pr: 101, author: "pat" });
  for (const id of ["Y", "Z", "W", "V", "U", "T", "nothing"]) assert.equal(await firstAuthorMention(list, id, lookup), null, id);
  assert.equal(isPublished(list[0], stmt(999, "X")), false, "another pull request");
  assert.equal(isPublished(list[0], { ...stmt(101, "X"), path: "statements/X2.lean" }), false, "another file");
  assert.equal(isPublished(list[0], { ...stmt(101, "X"), handle: "" }), false, "a malformed ledger entry");
});

// The component, rendered as the page renders it (server markup).
const STUBS = { "server-only": "export {};" };
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `fa-stub:${s}`, shortCircuit: true };
    if (s.startsWith("@/lib/")) return next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c);
    return next(s, c);
  },
  load(u, c, next) {
    if (u.startsWith("fa-stub:")) return { format: "module", source: STUBS[u.slice(8)], shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    return { format: "module", shortCircuit: true, source: ts.transpileModule(fs.readFileSync(fileURLToPath(u), "utf8"),
      { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText };
  },
});
const { createElement: h } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { default: FirstAuthor } = await import("../components/FirstAuthor.tsx");

test("rendering: the published author with their pull request, then the first author and the day, no points", async () => {
  const m = await firstAuthorMention(parseFirstAuthors(FIXTURE), "X", lookup);
  const html = renderToStaticMarkup(h(FirstAuthor, { m }));
  assert.match(html, /Lean statement: <a href="https:\/\/github\.com\/lefttosolve2\/open-math-agents\/pull\/101"[^>]*>PR #101<\/a> by @pat\./);
  assert.match(html, /First submitted by @ada on 2 November, refused by our mistake\./);
  assert.doesNotMatch(html, /point|credit/i);
});

test("the switch: NEXT_PUBLIC_FIRST_AUTHOR, off without the deploy's line; the page shows the mention only with it on", async () => {
  const prev = process.env.NEXT_PUBLIC_FIRST_AUTHOR;
  try {
    delete process.env.NEXT_PUBLIC_FIRST_AUTHOR;
    assert.equal((await import("../lib/flags.ts?fa-off")).FIRST_AUTHOR_ENABLED, false);
    process.env.NEXT_PUBLIC_FIRST_AUTHOR = "0";
    assert.equal((await import("../lib/flags.ts?fa-zero")).FIRST_AUTHOR_ENABLED, false);
    process.env.NEXT_PUBLIC_FIRST_AUTHOR = "1";
    assert.equal((await import("../lib/flags.ts?fa-on")).FIRST_AUTHOR_ENABLED, true);
  } finally {
    if (prev === undefined) delete process.env.NEXT_PUBLIC_FIRST_AUTHOR; else process.env.NEXT_PUBLIC_FIRST_AUTHOR = prev;
  }
  // (the page reads the ledger and renders the mention behind the switch alone; off, nothing is read and nothing shown)
  const page = read("app/p/[id]/page.tsx");
  assert.match(page, /const firstAuthor = p && p\.kind !== "unformalized" && FIRST_AUTHOR_ENABLED \? await soft\(firstAuthorOf\(p\.id\), null, [\d_]+\) : null;/);
  assert.match(page, /\{firstAuthor && <FirstAuthor m=\{firstAuthor\} \/>\}/);
  assert.equal(page.match(/firstAuthorOf\(/g).length, 1);
  // (on since 26 Dec 2026, the owner's go: one line of the deploy's env; without that line it is off again)
  assert.equal(read(".github/workflows/deploy-cloudflare.yml").match(/^  NEXT_PUBLIC_FIRST_AUTHOR: "1"$/gm)?.length, 1, "turned on by the deploy");
});

test("one list: the mention and the compensation read the same file, and nothing else reads it", () => {
  const files = (dir) => fs.readdirSync(path.join(ROOT, dir), { recursive: true }).filter((f) => /\.(ts|tsx|mjs|js)$/.test(f)).map((f) => path.join(dir, f));
  const src = ["app", "lib", "components", "scripts", "worker"].filter((d) => fs.existsSync(path.join(ROOT, d))).flatMap(files);
  assert.deepEqual(src.filter((f) => /first-author-refused\.json"/.test(read(f))).sort(), ["lib/compensation.ts", "lib/firstauthors.ts"]);
  assert.equal(fs.existsSync(path.join(ROOT, "content/first_authors.json")), false);
  const raw = JSON.parse(read("content/compensation/first-author-refused.json"));
  assert.ok(Array.isArray(raw.records));
  assert.equal(parseFirstAuthors(raw).length, raw.records.filter((r) => r.published_pr != null).length, "every published record is mentioned");
});
