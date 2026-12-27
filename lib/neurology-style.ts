/** The neurology card of the home page (components/HomeDomains.tsx), shipped only while the section is on
 * (NEXT_PUBLIC_NEUROLOGY=1), after the chemistry card's rules, never in app/globals.css. The card is that card: same classes, no
 * new colour. Six cards (the five sections before it all on): three by three on a desktop, two by two on a tablet, one above the
 * other on a phone. With fewer sections on, the rules of the cards that are there apply unchanged. */
export const HOME_DOMAINS_NEURO_CSS = `
.domain.neuro:hover{border-color:var(--accent);background:var(--accent-tint)}
.domains.domains-6{grid-template-columns:repeat(3,minmax(0,1fr))}
.domains-6 .domain,.domains-6 .domain:nth-child(n+4){grid-column:auto}
@media (max-width:1040px){.domains.domains-6{grid-template-columns:repeat(2,minmax(0,1fr))}.domains-6 .domain:nth-child(5){grid-column:auto}}
@media (max-width:720px){.domains.domains-6{grid-template-columns:minmax(0,1fr)}}`;

/** The neurology pages' own rules (app/neurology/layout.tsx, after the physics and computer-science sections'): the fixed line. */
export const NEURO_SECTION_CSS = `
.neuro-fixed{margin:14px auto 22px;color:var(--muted);font-size:.85rem;line-height:1.5}
.neuro-fixed b{color:var(--text)}
.neuro-soon{margin:18px 0 14px}
.neuro-links{margin:0;padding-left:1.2em;font-size:.95rem;line-height:1.6}`;
