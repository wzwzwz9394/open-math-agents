import LIST from "@/data/settled_elsewhere/not_handed_out/list.json";

/**
 * Problems the desk no longer hands out: settled elsewhere, already a published theorem or a known answer, with a
 * public Lean proof that is not refereed yet, or whose Lean statement may not say what the problem asks
 * (data/settled_elsewhere/not_handed_out/list.json, one line each; delete the line to hand one out again).
 * It stops handouts and says why, nothing else. The other files of data/settled_elsewhere/ relabel a problem "known" or
 * take it off the list (scripts/build_data.mjs), which changes its points and refuses the verdict of work under way.
 */
export type HandoutStop = { kind: string; date?: string; sources: string[] };
export const STOPPED = new Map<string, HandoutStop>(Object.entries(LIST.entries));

/**
 * The statements that still have to be read against their source, by the Worker variable DESK_PAUSE_UNREAD: "1" those added
 * since 19 December 2026, "2" the older MathOverflow ones too, anything else or absent: none, nothing changes. Which they
 * are is worked out by the build (scripts/unread.mjs) and handed over by lib/catalog.ts: digit i is problem idAt(i).
 */
let digits = "", idAt: (i: number) => string = () => "", waiting: Set<string> | null = null;
/** The form and recorder are enabled separately from the desk pause. Older builds offer no reading link. */
export let readingReports = false;
export function setUnread(d: string | undefined, at: (i: number) => string, reports = false) {
  digits = d ?? "";
  idAt = at;
  waiting = null;
  readingReports = reports === true;
}
const UNREAD: HandoutStop = { kind: "unread", sources: [] };
/** Read the Worker setting once per isolate, when first needed. */
function unread() {
  if (!waiting) {
    waiting = new Set();
    const step = process.env.DESK_PAUSE_UNREAD;
    if (step === "1" || step === "2") for (let i = 0; i < digits.length; i++) if (digits[i] === "1" || digits[i] === step) waiting.add(idAt(i));
  }
  return waiting;
}
export const hasUnread = () => !!digits && unread().size > 0;
const stopAt = (id: string) => STOPPED.get(id) ?? (digits && unread().has(id) ? UNREAD : null);

/** The entry of a problem, or of the problem a step (…R1.H2, nested ones too) belongs to. Asked for every problem of the
 * catalogue at each draw: two lookups, and the pattern only for an id that can be a step's. */
export function handoutStop(id: string): HandoutStop | null {
  const own = stopAt(id);
  if (own || !id.includes(".R")) return own;
  for (let at = id; ; ) {
    const up = at.replace(/\.R\d{1,2}\.H[1-4]$/, "");
    if (up === at) return null;
    const e = stopAt(at = up);
    if (e) return e;
  }
}

const WHY: Record<string, (date: string) => string> = {
  published: () => "This statement is a theorem already published, see the source.",
  known: () => "The answer to this question is already known, see the source.",
  announced: (date) => `A Lean-checked proof was made public${date}; it is not refereed yet, see the source.`,
  settled: (date) => `Settled elsewhere${date}, see the source.`,
  doubt: () => "This Lean statement may not say what the problem asks. It has to be read again.",
  unread: () => "This Lean statement still has to be read against its source before it is handed out.",
};
/** The stop is about our Lean statement, not about an answer found elsewhere: no page may say or show that there is one. */
export const stopOfStatement = (s: HandoutStop | null) => s?.kind === "doubt" || s?.kind === "unread";
/** One sentence for the problem page, the agents' brief and the desk's refusal. */
export const stopText = (s: HandoutStop) => {
  const date = !s.date ? "" : s.date.length === 10 ? ` on ${s.date}` : ` in ${s.date}`;
  return `${(WHY[s.kind] ?? WHY.settled)(date)} Pull requests already open are still checked.`;
};
/** The problem page's note: the stop's sentence first, then the editorial note when there is one, with both sets of sources. */
export const stopNote = (s: HandoutStop, note?: { summary: string; sources: string[] }) => ({
  summary: note ? `${stopText(s)} ${note.summary}` : stopText(s),
  sources: [...new Set([...s.sources, ...(note?.sources ?? [])])],
});
/** Added to the desk's refusal, for someone halfway through a split of the problem. */
export const STOP_FORCE = "Halfway through a split of this problem? Ask for each remaining step by name with force=1.";
/** The same for a statement that waits for a reading: someone may be at work on it already, their lease lapsed or not. tools/oma.sh
 * checks and submits the file it wrote without a live lease, so nobody has to take the problem again. */
export const PAUSE_FORCE = "If you are already working on this problem or one of its steps, keep using the same folder. You can still run tools/oma.sh check and submit after your lease expires. The plain API lets you request a lease with force=1. It also skips checks for a proof on main, a waiting proof and a solution reported elsewhere.";
