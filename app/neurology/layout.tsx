import { notFound } from "next/navigation";
import { NEUROLOGY_ENABLED } from "@/lib/flags";
import { PHYSICS_SECTION_CSS } from "@/lib/physics-style";
import { CS_SECTION_CSS } from "@/lib/cs-style";
import { NEURO_SECTION_CSS } from "@/lib/neurology-style";
import { WORDS } from "@/lib/neurology-words";
import { tr } from "@/lib/i18n";

/** The neurology section exists only when NEXT_PUBLIC_NEUROLOGY=1 at build time; otherwise every /neurology page is a 404.
 * Every page of the section ends with the same line: no medical advice (lib/neurology-core.ts NO_MEDICAL_ADVICE). */
export default function NeurologyLayout({ children }: { children: React.ReactNode }) {
  if (!NEUROLOGY_ENABLED) notFound();
  return (
    <>
      <style dangerouslySetInnerHTML={{ __html: PHYSICS_SECTION_CSS + CS_SECTION_CSS + NEURO_SECTION_CSS }} />
      {children}
      <p className="wrap neuro-fixed" {...tr(WORDS.fixed)} />
    </>
  );
}
