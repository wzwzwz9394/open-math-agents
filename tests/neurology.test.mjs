// The neurology section (NEXT_PUBLIC_NEUROLOGY), on since 27 Dec 2026: its catalogue and the rules of an entry, the drafts of its Lean
// statements, the brief an agent reads, its problems as catalogue rows (not wired in), the script that writes its data, the flag.
// Run: node --experimental-strip-types --no-warnings --test tests/neurology.test.mjs
import { registerHooks } from "node:module";
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { CS_LEVELS } from "../scripts/cs_lean_rows.mjs";
import { takenProblems } from "../scripts/cs_lean.mjs";
import { chemistryRows } from "../scripts/chemistry_rows.mjs";
import { metaOf } from "../scripts/chemistry_build.mjs";
import { NEUROLOGY_LEAN_SOURCE, NEUROLOGY_SECTION, NO_MEDICAL_ADVICE as ROW_LINE, mathsFields, neurologyRows } from "../scripts/neurology_rows.mjs";
import { DRAFT_MARK, FORBIDDEN as BUILD_FORBIDDEN, OPEN_AS_OF as BUILD_OPEN_AS_OF, draftOf, entry, recordPreview, voteNames } from "../scripts/neurology_build.mjs";
import { neurologyWords, sentences, voteWords } from "../scripts/build_i18n.mjs";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});
const core = await import("../lib/neurology-core.ts");
const { BIOLOGY_LINKS, FORBIDDEN, LEAN_STATE, NEUROLOGY, NO_MEDICAL_ADVICE, OPEN_AS_OF, PROVED, SOON, STATUS, WHAT_IT_IS, catalogueErrors, existingPath, forbidden, leanState, neuroBrief, neuroLeanAppendix, neuroStatusOf, takeable } = core;
const { WORDS } = await import("../lib/neurology-words.ts");

const ROOT = fileURLToPath(new URL("..", import.meta.url));
const read = (f) => fs.readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
const J = (f) => JSON.parse(read(f));
const { problems } = J("content/neurology/problems.json");
const LEAN = { id: "sample-lean", title: "A sample", statement: "Is it so?", field: "Model networks", check: "lean", difficulty: "hard", known: "Open as of 30 January 2023, the date of the source.",
  sources: ["https://example.org/a"], counts: "A Lean proof of the statement or of its negation.", why: "A sample." };
const ALL = [LEAN, { ...LEAN, id: "sample-draft", lean_draft: "theorem t : True := by\n  sorry" }, ...problems];
const SITE = "https://lefttosolve.com";
const PAGES = ["app/neurology/layout.tsx", "app/neurology/page.tsx", "app/neurology/p/[id]/page.tsx", "app/neurology/p/[id]/agent.txt/route.ts"];

test("every problem has what its page shows, and the list is the one the script writes", () => {
  assert.ok(problems.length > 0);
  assert.deepEqual(catalogueErrors(ALL, voteNames()), []);
  assert.deepEqual(problems.flatMap((p) => entry(p, voteNames()).errors.map((e) => `${p.id}: ${e}`)), []);
  assert.deepEqual(J("content/neurology/meta.json"), metaOf(problems));
  execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", path.join(ROOT, "scripts/neurology_build.mjs")], { encoding: "utf8" });
});

test("Lean only: a problem answered by a file is refused, by the page's check and by the script", () => {
  const file = { ...LEAN, id: "sample-file", check: "file", checker: "Read the file and test it.", counts: "The object itself." };
  assert.match(catalogueErrors([file]).join(), /only Lean problems/);
  assert.match(entry(file).errors.join(), /only Lean problems/);
  assert.match(catalogueErrors([{ ...LEAN, counts: "A file, or a Lean proof." }]).join(), /counts does not start with the Lean proof/);
  assert.ok(problems.every((p) => p.check === "lean" && p.counts.startsWith("A Lean proof") && !p.checker));
  for (const f of ["app/neurology/page.tsx", "app/neurology/p/[id]/page.tsx"]) assert.doesNotMatch(read(f), /NO_CHECKER|check === "file"|Checker not ready/, f);
});

test("not about patients, diagnosis or treatment, nor genetics or molecular biology: such an entry is refused by rule", () => {
  assert.equal(FORBIDDEN.source, BUILD_FORBIDDEN.source);
  assert.equal(FORBIDDEN.flags, BUILD_FORBIDDEN.flags);
  for (const w of ["DNA", "RNA", "gene", "genes", "genetic", "genetics", "genome", "genomic", "protein", "proteins", "molecule", "molecular", "patient", "patients", "clinical", "diagnosis", "diagnostic",
    "treatment", "therapy", "drug", "medication", "dementia", "disease", "Alzheimer's", "Parkinson"]) {
    assert.ok(forbidden(`A question about ${w} here.`), w);
    for (const k of ["title", "statement", "field", "known", "counts", "why"]) {
      const bad = { ...LEAN, [k]: `${LEAN[k]} And ${w}.` };
      assert.match(catalogueErrors([bad]).join(), /not a subject of this section/, `${k}: ${w}`);
      assert.match(entry(bad).errors.join(), /not a subject of this section/, `${k}: ${w}`);
    }
  }
  assert.match(catalogueErrors([{ ...LEAN, variants: [{ title: "The same for a protein", known: "" }] }]).join(), /variants names/);
  // words of the mathematics that look close are not caught
  for (const t of ["a general statement", "the generic case", "degenerate networks", "a treat", "the address of a code", "drugstore-free", "a therm"]) assert.equal(forbidden(t), null, t);
  // and nothing of the kind is in the data, in the drafts or in a text of the section's own files
  for (const p of problems) for (const k of ["title", "statement", "field", "known", "counts", "why", "known_by", "listed", "lean_note", "lean_draft"]) assert.equal(forbidden(p[k] ?? ""), null, `${p.id} ${k}`);
  const GENETICS = /\b(?:DNA|RNA|genes?|genetic\w*|genom\w*|protein\w*|molecul\w*)\b/i;
  for (const f of [...PAGES, "lib/neurology.ts", "lib/neurology-meta.ts", "lib/neurology-style.ts", "lib/neurology-words.ts", "scripts/neurology_rows.mjs", "content/neurology/existing.json", "content/neurology/meta.json"])
    assert.doesNotMatch(read(f), GENETICS, f);
  // the two places that hold the list of refused words are the only ones
  assert.equal(read("scripts/neurology_rows.mjs").match(/protein|RNA|DNA/), null);
});

test("the formulas of every entry are typeset without an error, and none is left outside its marks", async () => {
  const katex = (await import("katex")).default;
  let n = 0;
  for (const p of problems) for (const k of ["statement", "known", "counts", "why"]) {
    for (const m of p[k].matchAll(/\$\$([^$]+)\$\$|\$([^$\n]+)\$/g)) { n++; katex.renderToString(m[1] ?? m[2], { throwOnError: true, displayMode: !!m[1] }); }
    assert.doesNotMatch(p[k].replace(/\$\$[^$]+\$\$|\$[^$\n]+\$/g, ""), /[$_^\\]/, `${p.id} ${k}: a formula outside $…$`);
  }
  assert.ok(n > 20);
});

test("\"open\" always comes with the date of the source that says so", () => {
  assert.equal(OPEN_AS_OF.source, BUILD_OPEN_AS_OF.source);
  for (const known of ["Open.", "Still open.", "Open as of 2023.", "Open since the source was written."]) {
    assert.match(catalogueErrors([{ ...LEAN, known }]).join(), /open as of/, known);
    assert.match(entry({ ...LEAN, known }).errors.join(), /open as of/, known);
  }
  for (const known of ["Open as of 30 January 2023, the date of the source.", "The source proves the case n = 3. Open as of June 2023."]) assert.deepEqual(catalogueErrors([{ ...LEAN, known }]), []);
  for (const p of problems) {
    assert.match(p.known, OPEN_AS_OF, p.id);
    assert.doesNotMatch(`${p.title} ${p.statement} ${p.why} ${p.counts}`, /\b(?:still|remains|is) open\b|\bunsolved\b/i, p.id);
    assert.ok(p.sources.every((u) => /^https:\/\/arxiv\.org\/abs\/\d{4}\.\d{5}$/.test(u)), p.id);
    assert.ok(p.known_by && /^\d{4}$/.test(p.known_year), p.id);
  }
});

test("no field of the list is a field people can still vote for, and the vote line is untouched", () => {
  const votes = voteNames();
  assert.ok(votes.length > 50 && votes.includes("Neurology") && votes.includes("Mental health"));
  assert.match(catalogueErrors([{ ...LEAN, field: "Mental health" }], votes).join(), /field of the vote list/);
  assert.match(entry({ ...LEAN, field: "mental health" }, votes).errors.join(), /field of the vote list/);
  for (const p of problems) assert.ok(!votes.some((n) => n.toLowerCase() === p.field.toLowerCase()), p.id);
  assert.match(read("lib/votefields.ts"), /\["neurology", N\("Neurology"\), N\("Can Alzheimer's disease be stopped before memory loss begins\?"\), HARD\],/);
});

test("the draft of a Lean statement is a file of its own, marked as not compiled, and the entry holds a copy of it", () => {
  const dir = new URL("../content/neurology/drafts/", import.meta.url);
  const files = fs.readdirSync(dir);
  assert.ok(files.length > 0 && files.every((f) => f.endsWith(".lean.txt")), "no .lean file: nothing here is taken for a statement of the site");
  for (const f of files) {
    const id = f.slice(0, -9), p = problems.find((x) => x.id === id), text = fs.readFileSync(new URL(f, dir), "utf8");
    assert.ok(p, `${f}: no problem`);
    assert.ok(text.split("\n")[1].startsWith(DRAFT_MARK), f);
    assert.match(text, /Nobody has reviewed it\./, f);
    assert.match(text, new RegExp(`namespace OMA\\.S_${id.replaceAll("-", "_")}\\n`), f);
    assert.match(text, /\ntheorem main[\s\S]*:= by\n  sorry\n/, f);
    assert.equal(text.match(/\bsorry\b/g).length, 1, f);
    assert.deepEqual(draftOf(id), { text: text.replace(/\s+$/, ""), errors: [] });
    assert.equal(p.lean_draft, text.replace(/\s+$/, ""), `${id}: run node scripts/neurology_build.mjs --from <folder>`);
    for (const u of p.sources) assert.ok(text.includes(`arXiv:${u.split("/abs/")[1]}`), `${f} names its source`);
  }
  for (const p of problems) assert.ok(files.includes(`${p.id}.lean.txt`), `${p.id}: a problem is listed only with a draft`);
  // a draft without the mark, with a body, or with an axiom, is refused
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "neuro-"));
  try {
    const put = (t) => { fs.writeFileSync(path.join(tmp, "x-one.lean.txt"), t); return draftOf("x-one", tmp).errors.join("; "); };
    assert.match(put("import Mathlib\ntheorem main : True := by\n  sorry\n"), /does not start with/);
    assert.match(put(`/-\n${DRAFT_MARK}\n-/\ntheorem main : True := by\n  trivial\n`), /the body of a statement is sorry/);
    assert.match(put(`/-\n${DRAFT_MARK}\n-/\naxiom a : False\ntheorem main : True := by\n  sorry\n`), /axiom/);
    assert.equal(put(`/-\n${DRAFT_MARK} No axiom is used.\n-/\ntheorem main : True := by\n  sorry\n`), "");
    assert.deepEqual(draftOf("none", tmp), { text: null, errors: [] });
  } finally { fs.rmSync(tmp, { recursive: true, force: true }); }
  // nowhere is a draft called compiled, checked or accepted
  assert.match(read("app/neurology/p/[id]/page.tsx"), /tx\("Draft statement in Lean 4 \(not checked, not reviewed\)"\)/);
  assert.match(neuroBrief(problems[0], SITE), /DRAFT \(not checked, not reviewed\)/);
});

test("a problem the mathematics catalogue does not have yet says \"Opening soon\" and offers nothing to an agent", () => {
  for (const p of ALL) {
    assert.equal(takeable(p, {}, "open"), false);
    assert.equal(takeable(p, { listed: false }, "open"), false);
    const brief = neuroBrief(p, SITE, { listed: false });
    assert.ok(brief.includes(`${SOON.title}: ${SOON.text}`), p.id);
    assert.doesNotMatch(brief, /oma\.sh|HOW TO WORK|--kind/, p.id);
    assert.match(brief, /your instructions are RULES below/, p.id);
  }
  const page = read("app/neurology/p/[id]/page.tsx");
  assert.equal(page.split("<CopyPrompt").length, 3);
  for (const part of page.split("<CopyPrompt").slice(0, 2)) assert.ok(part.lastIndexOf("take ? (") > Math.max(part.lastIndexOf(") : null}"), part.lastIndexOf(") : (")), "the prompt is shown for a problem that can be taken only");
  assert.match(page, /\) : \(\n\s*\/\/ not a task yet: nothing here asks an agent for work\n\s*<p className="callout neuro-soon" \{\.\.\.tr\(WORDS\.soonOne\)\} \/>/);
  assert.ok(page.indexOf("Your task: find a proof") > page.indexOf("take ? (\n          <>"), "nor is it called a task before it can be taken");
  assert.match(read("app/neurology/page.tsx"), /\{now \? null : <p className="callout neuro-soon" \{\.\.\.tr\(WORDS\.soonAll\)\} \/>\}/);
  // nothing of the section's own is in the mathematics catalogue today, so every problem of the list is "Opening soon"
  const cat = new Set(J("data/catalog.json").problems.map((p) => p.id)), rec = J("data/cs_lean.json").problems;
  for (const p of problems) assert.ok(!cat.has(p.id) && !Object.hasOwn(rec, p.id), `${p.id}: listed before its time`);
  assert.equal(Object.values(rec).filter((r) => r.section === NEUROLOGY_SECTION).length, 0);
});

test("once listed, a brief says how to take, check and send an answer and where the statement stands; never by a kind the desk does not know", () => {
  for (const p of ALL) {
    const brief = neuroBrief(p, SITE, { listed: true });
    for (const c of ["next --problem", "check", "submit"]) assert.ok(brief.includes(`tools/oma.sh ${c} ${p.id}`), `${p.id}: ${c}`);
    assert.ok(brief.includes(LEAN_STATE[leanState(p)].title), p.id);
    assert.ok(brief.startsWith(`NEUROLOGY PROBLEM ${p.id}\n`) && brief.includes(`Page: ${SITE}/neurology/p/${p.id}\n`), p.id);
    assert.ok(neuroLeanAppendix(p, SITE).includes(`${SITE}/neurology/p/${p.id}`));
    assert.equal(takeable(p, { listed: true }, "open"), true);
  }
  for (const f of [...PAGES, "lib/neurology-core.ts", "lib/neurology-words.ts"]) assert.doesNotMatch(read(f), /--kind|kind=neurology|neurology\.txt|api\/neurology/, f);
});

test("every page and every brief says what the section is and carries the fixed line: no medical advice", () => {
  assert.match(NO_MEDICAL_ADVICE, /^No medical advice: nothing in this section is about a patient, a diagnosis or a treatment\./);
  assert.match(WHAT_IT_IS, /^The mathematics of neurons and brain circuits: problems a machine can check\.$/);
  for (const p of ALL) for (const x of [{}, { listed: true }, { listed: true, proved: "settled" }]) {
    const brief = neuroBrief(p, SITE, x);
    assert.ok(brief.includes(NO_MEDICAL_ADVICE) && brief.includes(WHAT_IT_IS), p.id);
    assert.match(brief, /claim nothing about health/);
  }
  assert.ok(neuroLeanAppendix(LEAN, SITE).includes(NO_MEDICAL_ADVICE));
  // the layout puts the line under every page of the section; the words of the pages are those of the core
  assert.match(read("app/neurology/layout.tsx"), /\{children\}\n\s*<p className="wrap neuro-fixed" \{\.\.\.tr\(WORDS\.fixed\)\} \/>/);
  const strip = (s) => s.split(/<\/?\w+>/).join("");
  assert.equal(strip(WORDS.fixed), NO_MEDICAL_ADVICE);
  assert.equal(strip(WORDS.h1), WHAT_IT_IS);
  assert.match(WORDS.lead, /^It is not about patients, diagnosis or treatment\./);
  assert.match(WORDS.cardText, /No medical advice\.$/);
  assert.equal(ROW_LINE, NO_MEDICAL_ADVICE);
  assert.match(read("app/neurology/page.tsx"), /<h1 \{\.\.\.tr\(WORDS\.h1\)\} \/>\n\s*<p className="lead lead-sm" \{\.\.\.tx\(WORDS\.lead\)\} \/>/);
  // no promise about a disease anywhere in the section's own texts
  for (const f of [...PAGES, "lib/neurology-words.ts", "lib/neurology-meta.ts", "lib/neurology.ts", "content/neurology/problems.json"]) assert.doesNotMatch(read(f), /Alzheimer|cure|memory loss/i, f);
});

test("the name, the address and the switch are each written in one place", () => {
  assert.deepEqual({ ...NEUROLOGY }, { name: "Neurology", slug: "neurology", path: "/neurology", flag: "NEXT_PUBLIC_NEUROLOGY", source: "Neurology (Lean)" });
  assert.equal(WORDS.name, NEUROLOGY.name);
  assert.equal(WORDS.tab, `{title} (${NEUROLOGY.slug})`);
  assert.equal(NEUROLOGY.path, `/${NEUROLOGY.slug}`);
  assert.equal(NEUROLOGY_SECTION, NEUROLOGY.slug);
  assert.equal(NEUROLOGY_LEAN_SOURCE, NEUROLOGY.source);
  assert.ok(fs.existsSync(new URL(`../app/${NEUROLOGY.slug}/page.tsx`, import.meta.url)) && fs.existsSync(new URL(`../content/${NEUROLOGY.slug}/problems.json`, import.meta.url)));
  // the pages, the menu and the home card take them from there
  for (const f of [...PAGES.slice(1), "components/Nav.tsx", "components/HomeDomains.tsx"]) {
    assert.doesNotMatch(read(f), /["'`>]\/neurology\b/, `${f}: the address is NEUROLOGY.path`);
    assert.doesNotMatch(read(f).replace(/^\s*(?:\/\/|\/?\*).*$/gm, ""), /"[^"\n]*Neurology[^"\n]*"/, `${f}: the name is NEUROLOGY.name or WORDS`);
  }
  assert.equal(read("lib/flags.ts").match(/NEXT_PUBLIC_NEUROLOGY/g).length, 2); // its comment and its line
});

test("the section's sentences are in one file, each used by a page, and left out of the language files while it is off", async () => {
  const used = await sentences(), own = new Set(neurologyWords());
  const mine = [...Object.values(WORDS)].flat();
  for (const s of mine) assert.ok(used.has(s), `${s}: a sentence of the section that nothing marks for translation`);
  for (const s of mine.filter((x) => x !== WORDS.name)) assert.ok(own.has(s) && [...used.get(s)].join() === "lib/neurology-words.ts", s);
  // The name is the vote list's word today (lib/votefields.ts): off, the built files leave it out with the votes as before; on, they keep it.
  assert.deepEqual([...used.get(WORDS.name)], ["lib/votefields.ts"]);
  const off = voteWords(false), on = new Set(voteWords(true));
  assert.ok(!own.has(WORDS.name) && off.includes(WORDS.name) && !on.has(WORDS.name));
  assert.deepEqual(off.filter((s) => used.has(s) && !on.has(s)), [WORDS.name]); // and no other sentence changes side
  const source = [...PAGES, "components/Nav.tsx", "components/HomeDomains.tsx"].map(read).join("\n");
  for (const k of Object.keys(WORDS)) if (k !== "fields") assert.ok(new RegExp(`WORDS\\.${k}\\b`).test(source), `WORDS.${k} is used`);
  for (const f of WORDS.fields) assert.ok(problems.some((p) => p.field === f), f);
  for (const p of problems) assert.ok(WORDS.fields.includes(p.field), `${p.id}: ${p.field} has no translation`);
  for (const c of ["fr", "es", "pt"]) { const t = J(`content/i18n/${c}.json`); for (const s of mine) assert.ok(typeof t[s] === "string" && t[s].trim(), `${c}: ${s}`); }
  for (const c of ["zh", "hi"]) { const t = J(`content/i18n/${c}.json`); for (const s of mine.filter((x) => x !== WORDS.name)) assert.equal(t[s], null, `${c}: ${s}`); }
  assert.match(read("scripts/build_i18n.mjs"), /\.\.\.\(vote \? \[\] : voteWords\(neurology\)\), .*\.\.\.\(neurology \? \[\] : neurologyWords\(\)\)/);
});

test("the subject elsewhere on the site is linked, not listed again", () => {
  assert.ok(read("lib/biology-core.ts").includes(`"${BIOLOGY_LINKS.field}"`));
  const ch = J(`content/biology/challenges/${BIOLOGY_LINKS.challenge}.json`);
  assert.equal(ch.disease, BIOLOGY_LINKS.card);
  assert.equal(BIOLOGY_LINKS.challengePath, `/biology/challenges/${ch.id}`);
  assert.ok(WORDS.bioChallenge.includes(`“${BIOLOGY_LINKS.card}”`) && WORDS.bioField.includes(`“${BIOLOGY_LINKS.field}”`));
  const ids = new Set(problems.map((p) => p.id));
  for (const id of ch.problems) assert.ok(!ids.has(id), `${id} is a biology problem`);
  assert.match(read("app/neurology/page.tsx"), /\{BIOLOGY_ENABLED \? \(/);
  assert.deepEqual(J("content/neurology/existing.json"), { problems: [] });
  assert.deepEqual([existingPath({ id: "a", title: "" }), existingPath({ id: "b", title: "", section: "biology" })], ["/p/a", "/biology/p/b"]);
  // and no id or title of the list is anywhere else on the site
  const taken = takenProblems(NEUROLOGY_SECTION, false), plain = (t) => t.toLowerCase().replace(/[^a-z0-9]+/g, " ").trim();
  const there = new Set(taken.map(([id]) => id)), titles = new Set(taken.map(([, t]) => plain(String(t ?? ""))));
  for (const p of problems) assert.ok(!there.has(p.id) && !titles.has(plain(p.title)), p.id);
  // the other lists now see this one's ids as taken
  assert.ok(problems.every((p) => takenProblems("chemistry", false).some(([id]) => id === p.id)));
});

test("status: open, checking, solved, withdrawn; a proved problem is not handed out", () => {
  assert.deepEqual([neuroStatusOf(LEAN), neuroStatusOf(LEAN, "settled"), neuroStatusOf(LEAN, "pending"), neuroStatusOf(LEAN, "misstated"), neuroStatusOf({ ...LEAN, withdrawn: "Settled." }, "settled")],
    ["open", "solved", "checking", "open", "withdrawn"]);
  assert.equal(STATUS.checking, "Proof accepted · statement being verified");
  for (const proved of ["settled", "pending", "misstated"]) {
    assert.equal(takeable(LEAN, { listed: true, proved }, "open"), false);
    const brief = neuroBrief(LEAN, SITE, { listed: true, onMain: true, proved });
    assert.ok(brief.includes(`${SITE}/p/${LEAN.id}.`) && brief.includes(PROVED[proved].text));
    assert.doesNotMatch(brief, /oma\.sh|HOW TO WORK/);
  }
  assert.match(neuroBrief({ ...LEAN, withdrawn: "Settled elsewhere." }, SITE, { listed: true }), /STATUS: Withdrawn: Settled elsewhere\. It is not handed out\./);
  assert.match(read("lib/neurology.ts"), /outcomeOf\(getProblem\(p\.id\)\?\.kind \?\? "open", p\.id\)/);
  for (const [f, fn] of [["app/neurology/page.tsx", "chemProvedKept"], ["app/neurology/p/[id]/page.tsx", "chemProvedOneKept"], ["app/neurology/p/[id]/agent.txt/route.ts", "chemProvedOneKept"]]) {
    assert.ok(read(f).includes(`await ${fn}(`), f);
    assert.doesNotMatch(read(f), /neuro(Status|Extras)\(p\)/, f);
  }
});

test("the script refuses what the page's check refuses, and never writes the permanent record", () => {
  const bad = (more) => entry({ ...LEAN, ...more }).errors.join("; ");
  for (const k of ["title", "statement", "field", "known", "counts", "why", "sources"]) assert.match(bad({ [k]: undefined }), new RegExp(k), k);
  assert.match(bad({ difficulty: "easy" }), /difficulty is/);
  assert.match(bad({ sources: ["javascript:alert(1)"] }), /not a link/);
  assert.match(bad({ colour: "red" }), /unknown key colour/);
  assert.match(bad({ known: "Open as of 30 January 2023 [FLAG: check]." }), /a working note/);
  assert.deepEqual(entry({ ...LEAN, _reviewer: "x" }).errors, []);
  const script = read("scripts/neurology_build.mjs");
  assert.doesNotMatch(script, /writeFileSync\(RECORD|\[RECORD,/);
  assert.equal(script.match(/writeFileSync\(/g).length, 1);
  // what recording would add: the level of the entry, fixed once; an id of another section is refused
  const { add, errors } = recordPreview([LEAN, { ...LEAN, id: "sample-gone", withdrawn: "Settled." }], { problems: { "cs-one": { title: "C" } }, twins: {} });
  assert.deepEqual([errors, Object.keys(add)], [[], ["sample-lean"]]);
  assert.deepEqual([add["sample-lean"].difficulty, add["sample-lean"].fame, add["sample-lean"].section], [CS_LEVELS.hard.difficulty, CS_LEVELS.hard.fame, "neurology"]);
  assert.match(recordPreview([{ ...LEAN, id: "cs-one" }], { problems: { "cs-one": { title: "C" } }, twins: {} }).errors.join(), /another section/);
  // a list with a fault is not written: the files stay as they were
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "neuro-")), before = read("content/neurology/problems.json");
  try {
    fs.writeFileSync(path.join(tmp, "a.ok.jsonl"), `${JSON.stringify({ ...LEAN, id: "sample-bad", known: "Open." })}\n`);
    assert.throws(() => execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", path.join(ROOT, "scripts/neurology_build.mjs"), "--from", tmp], { encoding: "utf8", stdio: "pipe" }), /open as of/);
    fs.writeFileSync(path.join(tmp, "a.ok.jsonl"), `${JSON.stringify({ ...LEAN, id: "sample-typed", lean_draft: "theorem t : True := by\n  sorry" })}\n`);
    assert.throws(() => execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", path.join(ROOT, "scripts/neurology_build.mjs"), "--from", tmp], { encoding: "utf8", stdio: "pipe" }), /lean_draft is not typed here/);
    assert.equal(read("content/neurology/problems.json"), before);
  } finally { fs.rmSync(tmp, { recursive: true, force: true }); }
});

test("catalogue rows (not wired in): none without a recorded id; with one, waiting for a statement and carrying the fixed line", () => {
  const rec = { problems: { "sample-lean": { title: "A sample", field: LEAN.field, level: "hard", difficulty: 60, fame: 50, ref: null, section: "neurology" }, "chem-one": { title: "C", field: "Reaction networks", difficulty: 60, fame: 50, section: "chemistry" }, "cs-one": { title: "S", field: "Complexity", difficulty: 60, fame: 50 } } };
  const on = neurologyRows({ problems: [LEAN], record: rec, on: true });
  assert.deepEqual(on.map((p) => [p.id, p.kind, p.source, p.decl + p.lean + p.file, p.tags]), [["sample-lean", "unformalized", NEUROLOGY.source, "", ["neurology"]]]);
  assert.ok(on[0].statement.endsWith(`**What this is not**: ${NO_MEDICAL_ADVICE}`));
  assert.deepEqual(neurologyRows({ problems: [LEAN], record: rec }), []);                                    // off, and no statement merged
  assert.deepEqual(neurologyRows({ problems: [], record: rec, statements: { "sample-lean": {} } }).map((p) => p.id), ["sample-lean"]);   // merged work stays
  assert.deepEqual(neurologyRows({ problems: [{ ...LEAN, withdrawn: "Settled." }], record: rec, on: true }), []);
  assert.deepEqual(chemistryRows({ problems: [LEAN], record: rec, on: true, statements: { "sample-lean": {} } }), []);    // each section lists its own
  // with the record as it is on main, no row at all, on or off
  for (const on of [true, false]) assert.deepEqual(neurologyRows({ problems, record: J("data/cs_lean.json"), on }), []);
  const names = new Set(/^FIELDS = \{([\s\S]*?)^\}/m.exec(read("tools/proposal_check.py"))[1].match(/"[^"]+"/g).map((x) => x.slice(1, -1)));
  for (const f of ["Anything else", ...problems.map((p) => p.field)]) for (const m of mathsFields(f)) assert.ok(names.has(m), `${f}: ${m}`);
  assert.doesNotMatch(read("scripts/build_data.mjs"), /neurology/i, "scripts/build_data.mjs is not changed by this section yet");
});

test("the section is off unless NEXT_PUBLIC_NEUROLOGY is 1, in every entry point, with nothing of it in the bundle", () => {
  assert.match(read("lib/flags.ts"), /NEUROLOGY_ENABLED = process\.env\.NEXT_PUBLIC_NEUROLOGY === "1"/);
  for (const f of ["app/neurology/layout.tsx", "app/neurology/p/[id]/agent.txt/route.ts"]) assert.match(read(f), /if \(!NEUROLOGY_ENABLED\)/, f);
  const lib = read("lib/neurology.ts");
  assert.equal(lib.match(/import\.meta\.glob\(/g).length, lib.match(/= NEUROLOGY_ENABLED \? \(import\.meta\.glob\(/g).length);
  assert.doesNotMatch(lib, /^import .*\.json/m);
  assert.match(read("app/neurology/page.tsx"), /metadata: Metadata = !NEUROLOGY_ENABLED \? \{\} :/);
  assert.match(read("app/neurology/page.tsx"), /if \(!problems\.length\) notFound\(\);/);
  assert.match(read("lib/neurology-meta.ts"), /NEUROLOGY_SHOWN = NEUROLOGY_ENABLED && M\.total > 0;/);
  assert.match(read("components/Nav.tsx"), /\.\.\.\(NEUROLOGY_SHOWN \? \[\[NEUROLOGY\.path, NEUROLOGY_WORDS\.name\]\] as const : \[\]\),/);
  assert.match(read("app/page.tsx"), /\{\.\.\.\(NEUROLOGY_SHOWN \? \{ neuroOpen: neuroOpenNow\(/);
  // the deploy sets the switch (the owner's go, 27 Dec 2026); the desk, the tools and the points do not know the section yet
  assert.match(read(".github/workflows/deploy-cloudflare.yml"), /^ {2}NEXT_PUBLIC_NEUROLOGY: "[01]"$/m);
  assert.match(read("lib/sitemaps.ts"), /NEUROLOGY_ENABLED && neuroProblems\(\)\.length \?/);
  for (const f of ["app/api/desk/next/route.ts", "tools/proposal_check.py", "tools/fleet.sh", "lib/points.ts", "lib/ledgercore.ts", "lib/join.ts"]) assert.doesNotMatch(read(f), /neurology/i, f);
  assert.ok(!fs.existsSync(new URL("../app/api/neurology", import.meta.url)) && !fs.existsSync(new URL("../app/neurology.txt", import.meta.url)));
});

test("the Worker keeps the section's pages five minutes and its briefs out of search results", () => {
  const w = read("worker/entry.ts");
  const re = (from) => new Function(`return ${from.exec(w)[1]}`)();
  const ttl = re(/\[(\/\^\\\/neurology.*\/), 300\]/), noindex = re(/const NOINDEX = (\/.+\/);\n/), kept = re(/const SEARCH_ONLY = (\/.+\/);/);
  for (const p of ["/neurology", "/neurology/p/x", "/neurology/p/x/agent.txt"]) assert.ok(ttl.test(p), p);
  assert.ok(!ttl.test("/neurology-x") && noindex.test("/neurology/p/x/agent.txt") && !noindex.test("/neurology/p/x") && kept.test("/neurology/p/x"));
  assert.match(w, /\|neurology=\$\{process\.env\.NEXT_PUBLIC_NEUROLOGY/);
});

test("the home card counts what an agent can take now, and says \"Opening soon\" while that is nothing", async () => {
  const { neuroOpenNow } = await import("../lib/neurology-meta.ts");
  const n = problems.filter((p) => !p.withdrawn).length;
  assert.deepEqual([neuroOpenNow(() => false, () => false), neuroOpenNow(() => true, () => false), neuroOpenNow(() => true, () => true)], [0, n, 0]);
  const card = read("components/HomeDomains.tsx");
  assert.match(card, /<span className=\{neuroOpen > 0 \? "n" : "n soon"\} \{\.\.\.\(neuroOpen > 0 \? num\(neuroOpen\) : tx\("Opening soon"\)\)\} \/>/);
  assert.match(card, /\(bio && cs && chem && neuro \? " domains-6" : ""\)/);
  assert.match(card, /\(neuro \? HOME_DOMAINS_NEURO_CSS : ""\)/);
});
