/** A manual removal log names logins. Automated readings must also match immutable GitHub
 * account numbers and the current statement blob. An unsure reader cannot self-release. */
export function enough(record: unknown, prize = false, blob: string | null = null): boolean {
  const r = record as {
    authors?: unknown[];
    author_ids?: unknown[];
    by?: { who?: unknown; id?: unknown; sure?: unknown; blob?: unknown }[];
    needs_second?: unknown;
  } | null;
  const name = (x: unknown) => typeof x === "string" ? x.trim().replace(/^@/, "").toLowerCase() : "";
  const account = (x: unknown) => typeof x === "number" && Number.isSafeInteger(x) && x > 0;
  if (!Array.isArray(r?.authors) || !r.authors.length || !r.authors.every(name) || !Array.isArray(r.by)) return false;
  const authors = new Set(r.authors.map(name));
  const ids = r.author_ids;
  if (blob && (!Array.isArray(ids) || !ids.length || !ids.every(account))) return false;
  const readers = r.by.filter((x) => name(x?.who) && !authors.has(name(x.who)) && typeof x.sure === "boolean" &&
    (!blob || (x.blob === blob && account(x.id) && !ids?.includes(x.id))));
  if (!readers.some((x) => x.sure)) return false;
  if (!prize && !(blob && r.needs_second === blob)) return true;
  return new Set(readers.map((x) => name(x.who))).size >= 2 && (!blob || new Set(readers.map((x) => x.id)).size >= 2);
}
