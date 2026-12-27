/**
 * First authors of wrongly refused statements (the first-author-refused records of
 * content/compensation/first-author-refused.json), pure part: no I/O, so tests run it as is. The problem page's mention:
 * it never changes a credit, a count, a ledger entry or a status (the points are the compensation's, lib/ledgercore.ts).
 * A record whose published_pr is null is not mentioned (yet). lib/firstauthors.ts reads the
 * file and the ledger; components/FirstAuthor.tsx shows it on the problem page (NEXT_PUBLIC_FIRST_AUTHOR=1).
 */
export type FirstAuthor = { problem: string; first_account: string; filed_at: string; published_pr: number };
/** The ledger's entry for a pull request (lib/ledger.ts creditForPr): null when it holds none (not merged), undefined when unread. */
export type PublishedEntry = { pr: number; kind: string; id: string; path: string; handle: string } | null | undefined;
export type FirstAuthorMention = { first: string; day: string; pr: number; author: string };

const HANDLE_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const ID_RE = /^[A-Za-z0-9_.'\-]{1,300}$/; // (as lib/ledgercore.ts PROBLEM_ID_RE)
const DAY_RE = /^\d{4}-\d{2}-\d{2}$/;
/** A calendar day that exists (2026-02-31 does not, though Date.parse rolls it over). */
const realDay = (day: string) => Number.isFinite(Date.parse(day)) && new Date(day).toISOString().slice(0, 10) === day;

/** The file's first-author-refused records, checked one by one: a malformed one, or one without published_pr, is never shown. */
export function parseFirstAuthors(x: unknown): FirstAuthor[] {
  const all = x && typeof x === "object" && Array.isArray((x as { records?: unknown }).records) ? (x as { records: unknown[] }).records : [];
  const list = all.filter((e) => !!e && typeof e === "object" && (e as { kind?: unknown }).kind === "first-author-refused");
  const out: FirstAuthor[] = [];
  for (const e of list) {
    if (!e || typeof e !== "object") continue;
    const r = e as Record<string, unknown>;
    const problem = typeof r.problem === "string" ? r.problem : "", first = typeof r.first_account === "string" ? r.first_account.replace(/^@/, "") : "";
    const day = typeof r.filed_at === "string" ? r.filed_at.slice(0, 10) : "", pr = typeof r.published_pr === "number" ? r.published_pr : NaN;
    if (!ID_RE.test(problem) || !HANDLE_RE.test(first) || !DAY_RE.test(day) || !realDay(day)) continue;
    if (!Number.isInteger(pr) || pr <= 0 || pr > 99_999_999) continue;
    out.push({ problem, first_account: first, filed_at: day, published_pr: pr });
  }
  return out;
}

/** A problem's entries, the earliest filed first. */
export function firstAuthorsFor(list: FirstAuthor[], id: string): FirstAuthor[] {
  return list.filter((e) => e.problem === id).sort((a, b) => a.filed_at.localeCompare(b.filed_at) || a.published_pr - b.published_pr);
}

/** Merged only: the ledger holds published_pr (it is merged) as the statement of this very problem (statements/<id>.lean). An entry
 *  whose pull request is not merged, published another file, or could not be read shows nothing. */
export function isPublished(e: FirstAuthor, entry: PublishedEntry): entry is NonNullable<PublishedEntry> {
  return !!entry && typeof entry.handle === "string" && HANDLE_RE.test(entry.handle) && entry.pr === e.published_pr && entry.kind === "statement" && entry.id === e.problem && entry.path === `statements/${e.problem}.lean`;
}

/** The mention for a problem's page, or null: its earliest entry whose pull request is merged and published this statement. The
 *  first author is never the published author (nothing to say then). */
export async function firstAuthorMention(list: FirstAuthor[], id: string, published: (pr: number) => Promise<PublishedEntry>): Promise<FirstAuthorMention | null> {
  for (const e of firstAuthorsFor(list, id)) {
    const entry = await published(e.published_pr).catch(() => undefined);
    if (!isPublished(e, entry) || entry.handle.toLowerCase() === e.first_account.toLowerCase()) continue;
    return { first: e.first_account, day: e.filed_at, pr: e.published_pr, author: entry.handle };
  }
  return null;
}
