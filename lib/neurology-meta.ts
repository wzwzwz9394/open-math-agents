import meta from "@/content/neurology/meta.json";
import { NEUROLOGY_ENABLED } from "@/lib/flags";

/** The neurology section's numbers for the menu and the home page (content/neurology/meta.json), which do not load its list.
 * total: every problem listed; open: those not withdrawn; lean: the open ones settled by a Lean proof (all of them: the section is Lean only). */
const M = meta as { total: number; open: number; lean: string[] };
/** Shown in the menu and on the home page: switched on, and with a list (without one /neurology is a 404). */
export const NEUROLOGY_SHOWN = NEUROLOGY_ENABLED && M.total > 0;
/** The problems an agent can take now: in the mathematics catalogue (`isListed`), which is where the desk hands Lean problems out, and
 * without an accepted proof. 0 while none is there: the home card then says "Opening soon" instead of a number. */
export const neuroOpenNow = (isListed: (id: string) => boolean, isSolved: (id: string) => boolean): number => M.lean.filter((id) => isListed(id) && !isSolved(id)).length;
