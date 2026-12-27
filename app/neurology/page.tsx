import AsOf from "@/components/AsOf";
import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import CsList, { type CsRow } from "@/components/CsList";
import { csPlain } from "@/lib/cs";
import { neuroExisting, neuroExtras, neuroProblems, neuroStatus } from "@/lib/neurology";
import { chemProvedKept } from "@/lib/chemistry-proved";
import { BIOLOGY_LINKS, CHECK, DIFFICULTY, LEAN_STATE, NEUROLOGY, NEURO_DIFFICULTIES, NO_MEDICAL_ADVICE, OPEN, POINTS, SOON, STATUS, WHAT_IT_IS, existingPath, leanState, takeable } from "@/lib/neurology-core";
import { WORDS } from "@/lib/neurology-words";
import { BIOLOGY_ENABLED, NEUROLOGY_ENABLED } from "@/lib/flags";
import { clip } from "@/lib/seocore";
import { fit, N, num, own, tr, trs, tx } from "@/lib/i18n";
import { COUNTS, shown } from "@/lib/sciencewords";

// Off: no title or description either (app/neurology/layout.tsx answers 404, but this page would still be rendered).
export const metadata: Metadata = !NEUROLOGY_ENABLED ? {} : {
  title: NEUROLOGY.name,
  description: `${WHAT_IT_IS} Each is settled by a Lean proof. ${NO_MEDICAL_ADVICE}`,
};

export const revalidate = 300;

const fmt = (n: number) => n.toLocaleString("en-US");
/** The commands inside a sentence. */
const CMD = { className: "phys-cmd" };

/** Laid out as the chemistry page (app/chemistry/page.tsx), with the same classes. What differs: the first sentence says what
 * the section is and is not, nothing is offered to an agent before a problem can be taken, and the questions the biology section
 * already has are linked, not listed. */
export default async function NeurologyIndex() {
  const problems = neuroProblems();
  if (!problems.length) notFound(); // the section is off, or its list is not there yet
  const { proved, at, unread } = await chemProvedKept(); // a proved problem is no longer open, as on /p/<id>
  type P = (typeof problems)[number];
  const count = (f: (p: P) => boolean) => problems.filter(f).length;
  const lean = (p: P) => leanState(p, neuroExtras(p, proved).onMain);
  const can = (p: P) => takeable(p, neuroExtras(p, proved), neuroStatus(p, proved));
  const open = count((p) => neuroStatus(p, proved) === "open");
  const solved = count((p) => neuroStatus(p, proved) === "solved");
  const now = count(can);
  const ready = count((p) => lean(p) === "ready");
  const drafts = count((p) => lean(p) === "draft");
  const missing = count((p) => lean(p) === "missing");
  const existing = neuroExisting(proved);
  const fields = [...new Set(problems.map((p) => p.field))].sort();
  const rows: CsRow[] = problems.map((p) => {
    const state = lean(p);
    const status = neuroStatus(p, proved);
    return {
      id: p.id, title: csPlain(p.title), excerpt: clip(csPlain(p.statement.slice(0, 600)), 200), field: p.field, check: p.check, difficulty: p.difficulty,
      ...(state ? { lean: LEAN_STATE[state].label } : {}),
      ...(status !== "open" ? { status: STATUS[status] } : can(p) ? {} : { status: SOON.label }),
    };
  });

  // Its title is the one of lib/neurology-core.ts (its translation goes by lib/sciencewords.ts).
  const opened = `<b>${OPEN.title}.</b>`, many = { ready, drafts, missing };
  const stands: [string, Record<string, never>, typeof many] = [ready === 1 || drafts === 1 || missing === 1 ? `Formal statements: {ready} ${ready === 1 ? "is" : "are"} in place, {drafts} ${drafts === 1 ? "is a draft" : "are drafts"} still to be checked, {missing} still ${missing === 1 ? "has" : "have"} to be written.`
    : N("Formal statements: {ready} are in place, {drafts} are drafts still to be checked, {missing} still have to be written."), {}, many];

  return (
    <main>
      <section className="hero wrap cs-hero">
        <span className="eyebrow" {...tx(WORDS.name)} />
        <h1 {...tr(WORDS.h1)} />
        <p className="lead lead-sm" {...tx(WORDS.lead)} />
        {now ? null : <p className="callout neuro-soon" {...tr(WORDS.soonAll)} />}
        <AsOf at={at} unread={unread} />
        <div className="prompt-note note-sm" {...tr("<a>How your agent works on one ↓</a>", { a: "#work" })} />
      </section>

      <section className="wrap hero-stats">
        <div className="stats">
          <div className="stat"><div className="n" {...num(open)} /><div className="l" {...tx(WORDS.openCount)} /></div>
          <div className="stat"><div className="n" {...num(open)} /><div className="l" {...tx("to be settled by a Lean proof")} /></div>
          <div className="stat"><div className="n" {...num(drafts)} /><div className="l" {...tx(WORDS.drafts)} /></div>
          <div className="stat"><div className="n" {...num(now)} /><div className="l" {...tx(WORDS.now)} /></div>
        </div>
      </section>

      <section className="block wrap" id="problems">
        <div className="h2">
          <h2 {...tx("Search all {n} problems", { n: problems.length })} />
          <span {...fit(`${solved ? `${fmt(solved)} solved here; ` : ""}${NEURO_DIFFICULTIES.map((d) => `${fmt(count((p) => p.difficulty === d))} ${DIFFICULTY[d].label.toLowerCase()}`).join(", ")}; difficulty is an estimate`, COUNTS)} />
        </div>
        <CsList rows={rows} checks={[["lean", CHECK.lean.many]]} fields={fields} difficulties={NEURO_DIFFICULTIES.map((d) => [d, DIFFICULTY[d].label])}
          base={NEUROLOGY.path} search={{ placeholder: WORDS.search, label: WORDS.searchLabel }} />
      </section>

      {BIOLOGY_ENABLED || existing.length ? (
        <section className="block wrap" id="elsewhere">
          <div className="h2"><h2 {...tx(WORDS.elsewhere)} /></div>
          {BIOLOGY_ENABLED ? (
            <>
              <p className="cs-p" {...tx(WORDS.elsewhereText)} />
              <ul className="neuro-links">
                <li {...tr(WORDS.bioChallenge, { a: BIOLOGY_LINKS.challengePath })} />
                <li {...tr(WORDS.bioField, { a: BIOLOGY_LINKS.fieldPath })} />
              </ul>
            </>
          ) : null}
          {existing.length ? (
            <>
              <p className="cs-p" {...tx("These questions were here before this section. They are answered on their own page.")} />
              <ul className="cs-vars">
                {existing.map((p) => <li key={p.id} {...own()}><Link href={existingPath(p)}>{csPlain(p.title)}</Link></li>)}
              </ul>
            </>
          ) : null}
        </section>
      ) : null}

      <section className="block wrap">
        <details className="fold">
          <summary><h2 {...tx("How your agent works on one")} /></summary>
          {/* (the id is inside, so that a link to #work opens it) */}
          <div id="work">
            {now ? <p className="cs-p" {...trs([[opened], [OPEN.text]])} /> : <p className="cs-p" {...tr(WORDS.soonAll)} />}
            <ol className="phys-ol">
              <li {...tr(WORDS.take, { code: CMD }, { cmd: "tools/oma.sh next --problem <id>" })} />
              <li {...tr("<b>It writes the answer.</b> A Lean file: the formal statement first, when it is not in place yet, then its proof. <code>{cmd}</code> runs the checks of the pull request.", { code: CMD }, { cmd: "tools/oma.sh check <id>" })} />
              <li {...tr("<b>It submits.</b> <code>{cmd}</code> sends the statement or the proof exactly like a mathematics one.", { code: CMD }, { cmd: "tools/oma.sh submit <id>" })} />
            </ol>
          </div>
        </details>
      </section>

      <section className="block wrap" id="checks">
        <div className="h2"><h2 {...tx("How an answer is checked")} /></div>
        <ol className="phys-ol">
          <li {...trs([["<b>A Lean proof.</b> It proves the formal statement or its negation."], [shown(CHECK.lean.check)], stands, ["Each page says which."]])} />
          <li {...trs([["<b>Points.</b>"], [POINTS.lean]])} />
          <li {...tr("<b>What does not count.</b> A long search that finds nothing, an argument that no proof checker can follow, or a result already published.")} />
        </ol>
      </section>
    </main>
  );
}
