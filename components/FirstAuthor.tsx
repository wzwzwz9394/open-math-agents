import { tr, tx } from "@/lib/i18n";
import { REPO_URL } from "@/lib/site";
import type { FirstAuthorMention } from "@/lib/firstauthors-core";

/** On a problem's page, under its Lean statement (NEXT_PUBLIC_FIRST_AUTHOR=1): the published statement's author, whose credit is
 *  unchanged, and the first author of a statement the site refused by mistake. A mention only: its points are the compensation's (lib/ledgercore.ts). */
export default function FirstAuthor({ m }: { m: FirstAuthorMention }) {
  return (
    <p className="first-author" style={{ color: "var(--muted)", fontSize: ".85rem", margin: "10px 0 0" }}>
      <span {...tr("Lean statement: <a>PR #{pr}</a> by @{who}.", { a: `${REPO_URL}/pull/${m.pr}` }, { pr: String(m.pr), who: m.author })} />{" "}
      <span {...tx("First submitted by @{who} on {day}, refused by our mistake.", { who: m.first, day: m.day })} />
    </p>
  );
}
