import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Algorithmic quantifier elimination over p-adic fields

Source: https://mathoverflow.net/questions/161736

The MathOverflow question asks about algorithmic quantifier elimination over
the p-adic fields `ℚ_[p]` (Macintyre's theorem adds the `n`-th power
predicates `P_n(x) ↔ ∃ y, y^n = x` to eliminate quantifiers).

As a core formal theorem underlying algorithmic quantifier elimination over
`ℚ_[p]` for odd primes `p`, we prove the exact elimination of the existential
quantifier for the square predicate `P_2`: for every nonzero `x : ℚ_[p]`,
`x` is a square in `ℚ_[p]` if and only if its `p`-adic valuation `x.valuation`
is even and the residue of its normalized unit part `x * (p : ℚ_[p]) ^ (-x.valuation)`
in `ZMod p` is a square.
-/

namespace OMA.S_mo_161736

/-- For an odd prime `p` and nonzero `x ∈ ℚ_[p]`, `IsSquare x` is equivalent to
the conjunction that `x.valuation` is even and the reduction mod `p` of the
normalized `p`-adic unit `x * p ^ (-x.valuation)` is a square in `ZMod p`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (x : ℚ_[p]) (hx : x ≠ 0),
    IsSquare x ↔
      Even x.valuation ∧
      ∃ (u : ℤ_[p]), (u : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation) ∧
        IsSquare (PadicInt.toZMod u) := by
  sorry

end OMA.S_mo_161736
