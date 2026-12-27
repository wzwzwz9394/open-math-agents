-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2610_37351

/-!
# Reduction of Conjecture 4.14 (Toric Varieties from Multiple Zeta Values)

Reduction of `OMA.S_arxiv_2610_37351.main` (A. Burmester, S. Charlton, A. Kidambi, F. Lotter,
R. Preiß, arXiv:2610.37351, Conjecture 4.14: `edsKernel = conjSpace`).

Splits the submodule equality `edsKernel = conjSpace` inside `StWord →₀ ℚ` cleanly into the two
inclusions:
* `H1`: `conjSpace ≤ edsKernel` (the unconditional inclusion `<1>_* + rho^{-1}(<1>_sh) ≤ <1, I_EDS>`
  across all weights, including Lemma 4.9 that `rho : S^* → S^sh` is a linear isomorphism).
* `H2`: `edsKernel ≤ conjSpace` (the open reverse inclusion of Conjecture 4.14).
-/

namespace OMA.R_arxiv_2610_37351_R1

/-- Unconditional inclusion `<1>_* + rho^{-1}(<1>_sh) ≤ <1, I_EDS>` across all weights. -/
def H1 : Prop :=
  OMA.S_arxiv_2610_37351.conjSpace ≤ OMA.S_arxiv_2610_37351.edsKernel

/-- Open reverse inclusion `<1, I_EDS> ≤ <1>_* + rho^{-1}(<1>_sh)` of Conjecture 4.14. -/
def H2 : Prop :=
  OMA.S_arxiv_2610_37351.edsKernel ≤ OMA.S_arxiv_2610_37351.conjSpace

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_37351.main :=
  fun h1 h2 => le_antisymm h2 h1

end OMA.R_arxiv_2610_37351_R1
