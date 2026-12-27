// Neurology problems (content/neurology/problems.json, all answered by a Lean proof) as catalogue problems. They are to take the path
// of the chemistry ones (scripts/chemistry_rows.mjs): a Lean statement, then proofs/<id>.lean, checked, merged and credited like
// any proof, their ids in the same permanent record, data/cs_lean.json, marked "section": "neurology".
// NOT WIRED IN YET: scripts/build_data.mjs does not call this, and no id of the section is in data/cs_lean.json. Both wait for
// the owner's word and the infrastructure team (a merge that changes that record sends accepted receipts back to the queue).
// Until then this file is used by its tests only, and the pages of the section say "Opening soon".
import { CS_ID, csLeanStatement } from "./cs_lean_rows.mjs";

/** The mark of the section in the record, and the name of its problems in the mathematics catalogue (lib/neurology-core.ts NEUROLOGY). */
export const NEUROLOGY_SECTION = "neurology";
export const NEUROLOGY_LEAN_SOURCE = "Neurology (Lean)";
/** Added to the text of every row: the mathematics page and brief of the problem show it too (lib/neurology-core.ts NO_MEDICAL_ADVICE). */
export const NO_MEDICAL_ADVICE = "No medical advice: nothing in this section is about a patient, a diagnosis or a treatment. Every problem is a mathematical question about a model.";

/** The catalogue's own field names (no new name in the filters) for a section field, by the words in it. */
const MATHS = [
  [/network|dynamic|oscillat|attractor|firing|spik|synchron/i, "Dynamical Systems"],
  [/\bcodes?\b|combinat|graph|motif/i, "Combinatorics"],
  [/convex|geometr|dimension|embedding/i, "Convex & Discrete Geometry"],
  [/capacity|memory|random|stochastic|probab|statistic/i, "Probability"],
];
export const mathsFields = (field) => {
  const found = MATHS.filter(([re]) => re.test(String(field ?? ""))).map(([, name]) => name);
  return found.length ? found.slice(0, 2) : ["Dynamical Systems"];
};

/** The catalogue rows. `on`: the section is on (NEXT_PUBLIC_NEUROLOGY=1). Off, only problems with a merged statement are listed,
 * so turning the section off never takes back a page or a credit. Without an entry of the record marked "neurology": no row. */
export function neurologyRows({ problems = [], record, statements = {}, on = false }) {
  const known = record?.problems ?? {};
  const now = new Map(problems.filter((p) => p && p.check === "lean" && typeof p.id === "string").map((p) => [p.id, p]));
  return Object.keys(known).sort().flatMap((id) => {
    const r = known[id], p = now.get(id), stated = Object.hasOwn(statements, id);
    if (r.section !== NEUROLOGY_SECTION || !CS_ID.test(id) || (!stated && !(on && p && !p.withdrawn))) return [];
    const title = p?.title ?? r.title;
    return [{
      id, title, source: NEUROLOGY_LEAN_SOURCE, kind: "unformalized", category: "unformalized",
      fields: mathsFields(p?.field ?? r.field), tags: [NEUROLOGY_SECTION],
      statement: `${p ? csLeanStatement(p, stated) : `${title}. This problem is no longer on the neurology list; the Lean statement merged here still stands.`}\n\n**What this is not**: ${NO_MEDICAL_ADVICE}`,
      ref: p?.sources?.[0] ?? r.ref ?? null, authors: [], fame: r.fame, difficulty: r.difficulty, area: NEUROLOGY_SECTION, decl: "", lean: "", module: "", file: "",
      line: 0, prize: null, erdos: null, erdosState: null, forumPosts: 0,
      license: "Neurology problem, text written for this site (CC BY-SA 4.0); see the sources",
    }];
  });
}
