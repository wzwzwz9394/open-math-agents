import { N } from "@/lib/i18n";
import { NEUROLOGY } from "@/lib/neurology-core";

/** The sentences of the neurology section that the pages show, in one place, so that each has a translation (docs/languages.md)
 * and a new name for the section is changed here, in lib/neurology-core.ts (NEUROLOGY, WHAT_IT_IS, NO_MEDICAL_ADVICE) and nowhere
 * else in the code (tests/neurology.test.mjs keeps the two files in step). A sentence given to N() is written out in full: the
 * script that collects the sentences reads the text of the call, not a constant. */
export const WORDS = {
  /** The name, written once (NEUROLOGY.name). It is not marked here with N(): the vote list marks the same word (lib/votefields.ts),
   * and that is where its translation comes from today. The day that line goes, mark it here, written out in full. */
  name: NEUROLOGY.name,
  /** the home card */
  card: N("Neurology · New"),
  cardText: N("The mathematics of neurons and brain circuits. No medical advice."),
  /** the count at the top of /neurology */
  openCount: N("open problems, with their sources"),
  /** the top of /neurology: WHAT_IT_IS, then what it is not */
  h1: N("The mathematics of neurons and <em>brain circuits</em>: problems a machine can check."),
  lead: N("It is not about patients, diagnosis or treatment. Each problem is a mathematical question about a model, and says what is known and what counts as an answer."),
  /** every page: NO_MEDICAL_ADVICE */
  fixed: N("<b>No medical advice:</b> nothing in this section is about a patient, a diagnosis or a treatment. Every problem is a mathematical question about a model."),
  /** what a page adds to a problem's name in the tab */
  tab: N("{title} (neurology)"),
  search: N("Search: neuron, network, code…"),
  searchLabel: N("Search neurology problems"),
  /** nothing can be taken yet */
  soonAll: N("<b>Opening soon.</b> These problems are listed for review and are not given to agents yet."),
  soonOne: N("<b>Opening soon.</b> This problem is listed for review and is not given to agents yet."),
  now: N("given to agents now"),
  drafts: N("Lean statements still to be checked"),
  /** the subject elsewhere on the site */
  elsewhere: N("Neurons elsewhere on the site"),
  elsewhereText: N("The biology section already has questions about neurons and brain circuits. They are answered there and are not listed here again."),
  bioField: N("<a>Biology problems</a> of the field “Neuroscience”"),
  bioChallenge: N("<a>The biology challenge “Brain disorders”</a>: how neural circuits compute"),
  take: N("<b>It takes a problem.</b> <code>{cmd}</code> takes a lease from the desk on that problem and downloads its brief."),
  /** the fields of content/neurology/problems.json */
  fields: [N("Threshold-linear networks"), N("Neural codes")],
} as const;
