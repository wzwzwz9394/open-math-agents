import { REPO } from "@/lib/site";
import { compensationRecords, type CompensationCredit, type CompensationRecord } from "@/lib/ledgercore";
import filedEarly20261212 from "@/content/compensation/filed-early-2026-12-12.json";
import earlierFiler20261223 from "@/content/compensation/earlier-filer-2026-12-23.json";
import physicsEarlier20261221 from "@/content/compensation/physics-earlier-filer-2026-12-21.json";
import filingOrder20261227 from "@/content/compensation/filing-order-2026-12-27.json";
import firstAuthorRefused from "@/content/compensation/first-author-refused.json";

/**
 * The compensation records (lib/ledgercore.ts compensationRecords): maintainer-written files on main, bundled at build
 * time, read by the ledger (lib/ledger.ts getWorld), by every profile read (lib/db.ts getProfile, through
 * applyProfileSlice) and by GET /api/compensation. A new file is added here; a file is never edited to lower or remove a
 * credit without the owner's decision. Small on purpose: no catalogue, no ledger, so the profile slice path stays light.
 */
export const COMPENSATION_FILES: CompensationRecord[] = [
  ...((filedEarly20261212 as unknown as { records?: CompensationRecord[] }).records ?? []),
  ...((earlierFiler20261223 as unknown as { records?: CompensationRecord[] }).records ?? []),
  ...((physicsEarlier20261221 as unknown as { records?: CompensationRecord[] }).records ?? []),
  ...((filingOrder20261227 as unknown as { records?: CompensationRecord[] }).records ?? []),
  // (one file, added to over time: a record is added with today's added_on, never edited down or removed; see
  // lib/ledgercore.ts firstAuthorTakenBack. lib/firstauthors.ts reads it too, for the problem page's mention.)
  ...((firstAuthorRefused as unknown as { records?: CompensationRecord[] }).records ?? []),
];

let VALID: CompensationCredit[] | null = null;
/** The valid records as credits (computed once per isolate). */
export const compensationList = (): CompensationCredit[] => (VALID ??= compensationRecords(COMPENSATION_FILES, REPO));
/** Whether `handle` has any compensation (case-insensitive). */
export const hasCompensation = (handle: string) => {
  const k = handle.toLowerCase();
  // (a first author's compensation is never held: it needs no table of steps on hold)
  return compensationList().some((r) => !r.firstAuthor && r.credit.handle.toLowerCase() === k);
};
