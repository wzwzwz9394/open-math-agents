import "server-only";
import { biologyProblem } from "@/lib/biology";
import { getProblem } from "@/lib/catalog";
import { csProblem, csStatus } from "@/lib/cs";
import { NEUROLOGY_ENABLED } from "@/lib/flags";
import { neuroStatusOf, type NeuroExisting, type NeuroExtras, type NeuroProblem, type NeuroStatus } from "@/lib/neurology-core";
import { outcomeOf } from "@/lib/outcome";
import { physicsProblem } from "@/lib/physics";

// As lib/chemistry.ts: bundled at build time (a Worker has no file system), and with the section off empty, not merely hidden: a
// page is rendered, and its data sent to a request with the header "RSC: 1", even when the layout answers 404. The home
// page reads the numbers it shows from content/neurology/meta.json, so that it does not load the catalogue.
const FILES = NEUROLOGY_ENABLED ? (import.meta.glob("/content/neurology/problems.json", { import: "default", eager: true }) as Record<string, { problems: NeuroProblem[] }>) : {};
const CATALOGUE = Object.values(FILES)[0]?.problems ?? [];
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));
const EXISTING_FILES = NEUROLOGY_ENABLED ? (import.meta.glob("/content/neurology/existing.json", { import: "default", eager: true }) as Record<string, { problems: NeuroExisting[] }>) : {};
const EXISTING = Object.values(EXISTING_FILES)[0]?.problems ?? [];

export const neuroProblems = (): NeuroProblem[] => CATALOGUE;
export const neuroProblem = (id: string): NeuroProblem | null => BY_ID.get(id) ?? null;
/** Still open in its own catalogue: not settled, flagged, withdrawn or taken off it since the list was written. */
const openThere = (p: NeuroExisting): boolean => {
  if (p.section === "physics") return physicsProblem(p.id)?.status === "open";
  if (p.section === "biology") return biologyProblem(p.id)?.status === "open";
  if (p.section === "cs") { const c = csProblem(p.id); return !!c && csStatus(c) === "open"; }
  return ["open", "unformalized"].includes(getProblem(p.id)?.kind ?? "") && !getProblem(p.id)?.claim;
};
const LINKED = EXISTING.filter(openThere);
/** The ids that have an accepted Lean proof (lib/chemistry-proved.ts reads them); none where that is not known. */
export type Proved = ReadonlySet<string>;
const NONE: Proved = new Set();
/** Questions of the list that another catalogue of the site already has, still open there; existingPath leads to each. */
export const neuroExisting = (proved: Proved = NONE): NeuroExisting[] => LINKED.filter((p) => !proved.has(p.id));
const provedAs = (p: NeuroProblem, proved: Proved): NeuroExtras["proved"] => {
  if (!proved.has(p.id)) return undefined;
  const o = outcomeOf(getProblem(p.id)?.kind ?? "open", p.id); // (as lib/cs.ts: out of the catalogue and without a review, the cautious answer)
  return o === "misstated" || o === "pending" ? o : "settled";
};
export const neuroStatus = (p: NeuroProblem, proved: Proved = NONE): NeuroStatus => neuroStatusOf(p, provedAs(p, proved));
/** A problem of the section is to be a mathematics catalogue problem, as a chemistry one (scripts/neurology_rows.mjs): the desk
 * hands it out as one, first its statement ("unformalized"), then its proof. Until the catalogue has it, `listed` is false and
 * the pages say "Opening soon". */
export const neuroExtras = (p: NeuroProblem, proved: Proved = NONE): NeuroExtras => {
  const m = getProblem(p.id), done = provedAs(p, proved);
  return { listed: !!m, onMain: !!m && m.kind !== "unformalized", ...(done ? { proved: done } : {}) };
};
