import { handoutStop, stopOfStatement, stopText } from "@/lib/handoutstop";
import { SITE } from "@/lib/site";

/** The science sections offer Lean proofs through the mathematics desk. A reading pauses that offer, not the problem's open status. */
export function readingPause(id: string): string | undefined {
  const stop = handoutStop(id);
  return stop && stopOfStatement(stop) ? `${stopText(stop)} See ${SITE}/p/${encodeURIComponent(id)}` : undefined;
}
