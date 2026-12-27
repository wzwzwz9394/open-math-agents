#!/usr/bin/env node
// Writes the neurology section's data from the reviewed texts, and checks it. The model is scripts/chemistry_build.mjs, whose
// rules for an entry are used as they are; this section adds its own (lib/neurology-core.ts catalogueErrors has the same).
//   node scripts/neurology_build.mjs                    check only: exit 1 and say what is wrong
//   node scripts/neurology_build.mjs --from <folder>    take in every <folder>/*.ok.jsonl (one problem per line, keys that start
//                                                    with _ dropped), then check and write
//   ... --fresh                                      start from nothing instead of adding to the list that is there
// It writes content/neurology/problems.json and meta.json (the counts of the menu and the home card), and keeps existing.json as
// it is. The draft of a Lean statement is not typed into an entry: it is the file content/neurology/drafts/<id>.lean.txt,
// marked "DRAFT, NOT COMPILED", copied into the entry's lean_draft.
// It does NOT write data/cs_lean.json, the permanent record that tools/lint.py reads: recording the ids of this section there is a
// separate step, taken with the infrastructure team (--record-preview prints what that step would add, and writes nothing).
// Nothing is written when anything is wrong.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { CS_LEVELS } from "./cs_lean_rows.mjs";
import { takenProblems } from "./cs_lean.mjs";
import { clashes, entry as chemistryEntry, metaOf, showProblems } from "./chemistry_build.mjs";
import { NEUROLOGY_SECTION } from "./neurology_rows.mjs";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const DIR = path.join(ROOT, "content", NEUROLOGY_SECTION), DRAFTS = path.join(DIR, "drafts"), RECORD = path.join(ROOT, "data", "cs_lean.json");
const J = (f, otherwise) => (fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, "utf8")) : otherwise);

/** Words no entry may hold, and the date every "open" needs: the same as lib/neurology-core.ts (tests/neurology.test.mjs compares them). */
export const FORBIDDEN = /\b(?:DNA|RNA|genes?|genetic\w*|genom\w*|protein\w*|molecul\w*|patients?|clinical\w*|diagnos\w*|treatments?|therap\w*|drugs?|medication\w*|dementia|diseases?|Alzheimer\w*|Parkinson\w*)\b/i;
export const OPEN_AS_OF = /\b[Oo]pen as of (?:\d{1,2} )?(?:January|February|March|April|May|June|July|August|September|October|November|December) \d{4}\b/;
/** The first line every draft file has to carry. */
export const DRAFT_MARK = "DRAFT, NOT COMPILED.";

/** The names of the fields still on the vote list (lib/votefields.ts): no entry may take one as its field. */
export function voteNames() {
  const f = path.join(ROOT, "lib", "votefields.ts");
  return fs.existsSync(f) ? [...fs.readFileSync(f, "utf8").matchAll(/^\s*\["[a-z0-9-]+", N\("((?:[^"\\]|\\.)*)"\)/gm)].map((m) => JSON.parse(`"${m[1]}"`)) : [];
}

/** One entry without its private keys, and what is wrong with it: the rules of a chemistry entry, then this section's. */
export function entry(raw, votes = []) {
  const { p, errors } = chemistryEntry(raw);
  if (p.check !== "lean") errors.push("only Lean problems are listed in this section");
  if (p.checker || p.checker_lean) errors.push("a description of a file check, and no file is taken here");
  if (typeof p.counts === "string" && !p.counts.startsWith("A Lean proof")) errors.push("counts does not start with the Lean proof");
  if (typeof p.known === "string" && !OPEN_AS_OF.test(p.known)) errors.push("known does not say \"open as of\" the date of its source");
  if (votes.some((n) => n.toLowerCase() === String(p.field).trim().toLowerCase())) errors.push(`its field, ${p.field}, is a field of the vote list`);
  for (const k of ["title", "statement", "field", "known", "counts", "why", "known_by", "listed", "lean_note", "withdrawn"]) {
    const w = typeof p[k] === "string" ? FORBIDDEN.exec(p[k])?.[0] : null;
    if (w) errors.push(`${k} names "${w}": not a subject of this section`);
  }
  for (const v of Array.isArray(p.variants) ? p.variants : []) { const w = FORBIDDEN.exec(`${v?.title ?? ""} ${v?.known ?? ""}`)?.[0]; if (w) errors.push(`variants names "${w}": not a subject of this section`); }
  return { p, errors };
}

/** The draft of a problem's Lean statement (content/neurology/drafts/<id>.lean.txt), null when there is none, and what is wrong with it. */
export function draftOf(id, dir = DRAFTS) {
  const f = path.join(dir, `${id}.lean.txt`);
  if (!fs.existsSync(f)) return { text: null, errors: [] };
  const text = fs.readFileSync(f, "utf8").replace(/\s+$/, ""), errors = [];
  if (!text.split("\n").slice(0, 2).join("\n").includes(DRAFT_MARK)) errors.push(`drafts/${id}.lean.txt does not start with "${DRAFT_MARK}"`);
  if (!/:= by\n\s*sorry\b/.test(text)) errors.push(`drafts/${id}.lean.txt: the body of a statement is sorry`);
  if (/\b(?:axiom|native_decide|unsafe)\b/.test(text.replace(/\/-[\s\S]*?-\/|--.*$/gm, ""))) errors.push(`drafts/${id}.lean.txt: axiom, native_decide or unsafe`);
  return { text, errors };
}

/** What recording the list in data/cs_lean.json would add (an id is never taken out of that record and its difficulty and fame
 * never change): printed for the people who decide on that step, never written by this script. */
export function recordPreview(list, old = { problems: {}, twins: {} }) {
  const errors = [], add = {};
  for (const p of list.filter((x) => !x.withdrawn)) {
    const had = old.problems?.[p.id], level = CS_LEVELS[p.difficulty];
    if (Object.hasOwn(old.twins ?? {}, p.id) || (had && had.section !== NEUROLOGY_SECTION)) { errors.push(`${p.id}: recorded as a problem of another section`); continue; }
    if (!had) add[p.id] = { title: p.title, field: p.field, level: p.difficulty, difficulty: level.difficulty, fame: level.fame, ref: p.sources[0], section: NEUROLOGY_SECTION };
  }
  return { add, errors };
}

function read(folder, votes) {
  const errors = [], problems = [], from = new Map();
  const files = fs.readdirSync(folder).sort().filter((x) => x.endsWith(".ok.jsonl"));
  for (const f of files) {
    fs.readFileSync(path.join(folder, f), "utf8").split("\n").forEach((l, i) => {
      if (!l.trim()) return;
      const at = `${f}:${i + 1}`;
      let raw;
      try { raw = JSON.parse(l); } catch { errors.push(`${at}: not JSON`); return; }
      if (raw && typeof raw === "object" && "lean_draft" in raw) { errors.push(`${at}: lean_draft is not typed here, it is the file drafts/<id>.lean.txt`); return; }
      const { p, errors: e } = entry(raw, votes);
      errors.push(...e.map((m) => `${at} ${p.id ?? "?"}: ${m}`));
      if (typeof p.id !== "string") return;
      if (from.has(p.id)) errors.push(`${at} ${p.id}: also in ${from.get(p.id)}`);
      else { from.set(p.id, at); problems.push(p); }
    });
  }
  console.log(`${files.length} problem files`);
  return { errors, problems };
}

function main(args) {
  const at = args.indexOf("--from"), folder = at >= 0 ? args[at + 1] : null;
  if (at >= 0 && !(folder && fs.existsSync(folder))) { console.error("--from needs a folder"); return 2; }
  const files = { problems: path.join(DIR, "problems.json"), meta: path.join(DIR, "meta.json") };
  const was = J(files.problems, { problems: [] }), fresh = args.includes("--fresh"), votes = voteNames();
  const errors = [], byId = new Map((fresh ? [] : was.problems).map((p) => [p.id, p]));
  if (folder) { const got = read(folder, votes); errors.push(...got.errors); for (const p of got.problems) byId.set(p.id, p); }
  // the draft of a statement is its file, whatever the entry held before
  for (const p of byId.values()) { const d = draftOf(p.id); errors.push(...d.errors.map((m) => `${p.id}: ${m}`)); if (d.text) p.lean_draft = d.text; else delete p.lean_draft; }
  const list = [...byId.values()].sort((a, b) => (a.id < b.id ? -1 : 1));
  for (const p of list) errors.push(...entry(p, votes).errors.map((m) => `${p.id}: ${m}`));
  // (large: read once. The community proposals count only when a list is taken in, as for chemistry)
  errors.push(...clashes(list, takenProblems(NEUROLOGY_SECTION, !!folder)));
  if (fs.existsSync(DRAFTS)) for (const f of fs.readdirSync(DRAFTS)) if (!f.endsWith(".lean.txt") || !byId.has(f.slice(0, -9))) errors.push(`drafts/${f}: no problem of the list has this draft`);
  const preview = recordPreview(list, J(RECORD, { problems: {}, twins: {} }));
  const all = [...new Set([...errors, ...preview.errors])];
  for (const e of all) console.error(e);
  console.log(`${list.length} problems (all Lean), ${list.filter((p) => p.lean_draft).length} with a draft statement, ${all.length} errors`);
  if (args.includes("--record-preview")) console.log(`data/cs_lean.json would gain (nothing is written):\n${JSON.stringify(preview.add, null, 1)}`);
  if (all.length) return 1;
  const same = JSON.stringify(list) === JSON.stringify(was.problems);
  const updated = same && was.updated ? was.updated : new Date().toISOString().slice(0, 10);
  const texts = [[files.problems, showProblems(updated, list)], [files.meta, `${JSON.stringify(metaOf(list))}\n`]];
  if (folder) { fs.mkdirSync(DIR, { recursive: true }); for (const [f, t] of texts) fs.writeFileSync(f, t); return 0; }
  const behind = texts.filter(([f, t]) => !fs.existsSync(f) || fs.readFileSync(f, "utf8") !== t).map(([f]) => path.relative(ROOT, f));
  if (behind.length) { console.error(`not up to date: ${behind.join(", ")}`); return 1; }
  return 0;
}
if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) process.exit(main(process.argv.slice(2)));
