import Link from "@/components/Link";
import { tx } from "@/lib/i18n";

/** The mathematics page shows the Lean statement and, when available, its review form. */
export default function ReadingPause({ id }: { id: string }) {
  return <p className="callout"><Link href={`/p/${encodeURIComponent(id)}`} {...tx("This Lean statement needs an independent reading before the desk can offer it.")} /></p>;
}
