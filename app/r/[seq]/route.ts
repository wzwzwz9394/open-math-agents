import { NextResponse } from "next/server";
import { guarded, json } from "@/lib/desk";
import { receiptLine } from "@/lib/submitcore";
import { submitStore } from "@/lib/submitenv";
import { isWithdrawn } from "@/lib/withdrawcore";
import { acceptCreditAtAcceptance } from "@/lib/acceptenv";

/**
 * A receipt's public link (/r/<seq>, the ledger's link for a file landed from the site, with "#<path>"): the receipt's
 * line in the chain, its submission and, once live, where the file stands (queued, landed with the commit on main,
 * rejected with the reason; withdrawn: true when its author took it back, with the date in the reason). The mirror makes
 * the landing final; credit is reported only after successful settlement.
 */
async function get(_req: Request, ctx: { params: Promise<{ seq: string }> }) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  const seq = Number((await ctx.params).seq);
  if (!Number.isSafeInteger(seq) || seq <= 0) return json({ error: "bad_request" }, 400);
  const [r] = await store.receiptsAfter(seq - 1, 1);
  if (!r || r.seq !== seq) return json({ error: "no_such_receipt" }, 404);
  const sub = (await store.submission(r.submission)) as { receipts?: { seq: number; state?: string; landed?: string; reason?: string; mirrorState?: string | null; credit?: string | null }[] } | null;
  const mine = sub?.receipts?.find((x) => x.seq === seq);
  return NextResponse.json({
    seq, line: receiptLine(r), entryHash: r.entryHash, handle: r.handle, path: r.path, receivedAt: r.receivedAt,
    submission: `/api/submissions/${r.submission}`,
    ...(mine?.state ? { state: mine.state, ...(mine.landed ? { landed: mine.landed } : {}), ...(mine.reason ? { reason: mine.reason } : {}), ...(isWithdrawn(mine.reason) ? { withdrawn: true } : {}) } : {}),
    // (final credit on, or a row an earlier final-credit deployment left provisional: the store gives its mirror state then)
    ...(mine?.state === "accepted" && (!acceptCreditAtAcceptance() || mine.mirrorState !== undefined) ? {
      mirrorState: mine.mirrorState ?? null,
      ...(mine.mirrorState === "done"
        ? {
          landingFinal: true, final: mine.credit === "ok" || mine.credit === "refused", credited: mine.credit === "ok", credit: mine.credit ?? null,
          status: mine.credit === "ok" ? "credited" : mine.credit === "refused" ? "landed, credit refused"
            : mine.credit === "held" ? "landed, credit held" : mine.credit === "withheld" ? "landed, credit withheld" : "landed, credit pending",
        }
        : { status: "checked, waiting to land" }),
    } : {}),
  }, { headers: { "Access-Control-Allow-Origin": "*", "Cache-Control": "public, max-age=30" } });
}
export const GET = (req: Request, ctx: { params: Promise<{ seq: string }> }) => guarded((r) => get(r, ctx))(req);
