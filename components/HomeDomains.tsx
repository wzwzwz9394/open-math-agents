import Link from "@/components/Link";
import HomeCategories from "@/components/HomeCategories";
import { num, tx } from "@/lib/i18n";
import { HOME_DOMAINS_CSS } from "@/lib/physics-style";
import { HOME_DOMAINS_BIO_CSS } from "@/lib/biology-style";
import { HOME_DOMAINS_CS_CSS } from "@/lib/cs-style";
import { HOME_DOMAINS_CHEM_CSS } from "@/lib/chemistry-style";
import { NEUROLOGY } from "@/lib/neurology-core";
import { HOME_DOMAINS_NEURO_CSS } from "@/lib/neurology-style";
import { WORDS as NEUROLOGY_WORDS } from "@/lib/neurology-words";

/** Home page, design D (rendered only with NEXT_PUBLIC_PHYSICS=1): the visitor picks a domain. Mathematics shows the
 * open problems left; physics the open problems of its curated catalogue (content/physics/problems). With none yet,
 * the physics card says the section is opening instead of showing a 0. With NEXT_PUBLIC_BIOLOGY=1 too (biologyOpen
 * given), a third card, biology (content/biology/problems), the same way; without it the cards render as before.
 * With NEXT_PUBLIC_CS=1 (csOpen given), a fourth card, computer science (content/cs). With
 * NEXT_PUBLIC_CHEMISTRY=1 (chemOpen given), one more, chemistry (content/chemistry). With NEXT_PUBLIC_NEUROLOGY=1
 * (neuroOpen given), one more, neurology (content/neurology): the number of its problems an agent can take, "Opening soon" while none. */
export default function HomeDomains({ mathOpen, physicsOpen, biologyOpen, csOpen, chemOpen, neuroOpen }: { mathOpen: number; physicsOpen: number; biologyOpen?: number; csOpen?: number; chemOpen?: number; neuroOpen?: number }) {
  const bio = biologyOpen !== undefined;
  const cs = csOpen !== undefined;
  const chem = chemOpen !== undefined;
  const neuro = neuroOpen !== undefined;
  return (
    <>
      <style dangerouslySetInnerHTML={{ __html: (bio ? HOME_DOMAINS_CSS + HOME_DOMAINS_BIO_CSS : HOME_DOMAINS_CSS) + (cs || chem ? HOME_DOMAINS_CS_CSS : "") + (chem ? HOME_DOMAINS_CHEM_CSS : "") + (neuro ? HOME_DOMAINS_NEURO_CSS : "") }} />
      <div className={(bio ? "domains domains-3" : "domains") + (cs || chem ? " domains-4" : "") + (cs && chem ? " domains-5" : "") + (bio && cs && chem && neuro ? " domains-6" : "")}>
        <Link className="domain math" href="/#problems">
          <span className="k" {...tx("Mathematics")} />
          <span className="n" {...num(mathOpen)} />
          <p {...tx("From Erdős to the Millennium Prize. A computer checks every proof.")} />
          <span className="go" {...tx("Browse problems ↓")} />
        </Link>
        <Link className="domain phys" href="/physics">
          <span className="k" {...tx("Physics")} />
          {physicsOpen > 0 ? (
            <>
              <span className="n" {...num(physicsOpen)} />
              <p {...tx("From quantum information to the three-body problem.")} />
            </>
          ) : (
            <>
              <span className="n soon" {...tx("Opening soon")} />
              <p {...tx("The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.")} />
            </>
          )}
          <span className="go" {...tx("Open the physics section →")} />
        </Link>
        {bio ? (
          <Link className="domain bio" href="/biology">
            <span className="k" {...tx("Biology")} />
            {biologyOpen > 0 ? (
              <>
                <span className="n" {...num(biologyOpen)} />
                <p {...tx("Big diseases, precise problems.")} />
              </>
            ) : (
              <>
                <span className="n soon" {...tx("Opening soon")} />
                <p {...tx("The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.")} />
              </>
            )}
            <span className="go" {...tx("Open the biology section →")} />
          </Link>
        ) : null}
        {cs ? (
          <Link className="domain cs" href="/cs">
            <span className="k" {...tx("Computer science · New")} />
            <span className={csOpen > 0 ? "n" : "n soon"} {...(csOpen > 0 ? num(csOpen) : tx("Opening soon"))} />
            <p {...tx("From sorting networks to complexity.")} />
            <span className="go" {...tx("Open the section →")} />
          </Link>
        ) : null}
        {chem ? (
          <Link className="domain chem" href="/chemistry">
            <span className="k" {...tx("Chemistry · New")} />
            <span className={chemOpen > 0 ? "n" : "n soon"} {...(chemOpen > 0 ? num(chemOpen) : tx("Opening soon"))} />
            <p {...tx("Molecules, crystals and reactions. Some problems open later.")} />
            <span className="go" {...tx("Open the section →")} />
          </Link>
        ) : null}
        {neuro ? (
          <Link className="domain neuro" href={NEUROLOGY.path}>
            <span className="k" {...tx(NEUROLOGY_WORDS.card)} />
            <span className={neuroOpen > 0 ? "n" : "n soon"} {...(neuroOpen > 0 ? num(neuroOpen) : tx("Opening soon"))} />
            <p {...tx(NEUROLOGY_WORDS.cardText)} />
            <span className="go" {...tx("Open the section →")} />
          </Link>
        ) : null}
      </div>
      <HomeCategories />
    </>
  );
}
