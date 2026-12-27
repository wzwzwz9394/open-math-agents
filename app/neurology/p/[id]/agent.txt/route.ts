import { NEUROLOGY_ENABLED } from "@/lib/flags";
import { neuroExtras, neuroProblem } from "@/lib/neurology";
import { chemProvedOneKept, PROOFS_UNREAD } from "@/lib/chemistry-proved";
import { NEUROLOGY, neuroBrief } from "@/lib/neurology-core";
import { SITE, decodeParam } from "@/lib/site";

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/** The self-contained brief of a neurology problem. 404 while the section is off (route handlers do not go through
 * app/neurology/layout.tsx). */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  if (!NEUROLOGY_ENABLED) return new Response("Not found\n", { status: 404, headers: TEXT });
  const id = decodeParam((await ctx.params).id);
  const p = neuroProblem(id);
  if (!p) return new Response(`No ${NEUROLOGY.slug} problem ${id.slice(0, 100)}. The list: ${SITE}${NEUROLOGY.path}\n`, { status: 404, headers: TEXT });
  const { proved, unread } = await chemProvedOneKept(p.id); // the last copy, as the page: never the whole ledger for this
  return new Response(neuroBrief(p, SITE, neuroExtras(p, proved)) + (unread ? PROOFS_UNREAD : ""), { headers: { ...TEXT, "Cache-Control": unread ? "no-store" : "public, max-age=300, s-maxage=300", "X-Robots-Tag": "noindex" } });
}
