import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing, gap one, primes not comparable, dimension more than five:
split by a common regular parameter

The step `H3` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1`
is the core of the theorem of Roberts and of Gillet and Soule in the ramified case, for a
complete regular local ring `S` of dimension more than five. It splits into two cases:

1. `H1`: both primes contain a common regular parameter `x`, that is an element `x` of both
   primes with `x ∉ (maximalIdeal S) ^ 2`. Then both modules are modules over the regular local
   ring `T = S ⧸ (x)`, and the change of rings long exact sequence for Tor gives
   `χ^S = χ^T - χ^T = 0`. This case is stated for every regular local ring, with no hypothesis
   on dimensions, completeness or characteristic. It is word for word the step `H2` of
   `SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1`,
   so its proof ports by a change of namespace.
2. `H2`: the two primes have no common regular parameter. This is the open core.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open IsLocalRing
open scoped TensorProduct

/-- Both primes contain a common regular parameter `x`. Then `χ = 0` over every regular local
ring. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ∀ x : S, x ∉ maximalIdeal S ^ 2 → x ∈ P → x ∈ Q →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The core case with primes that are not comparable, `dim S` more than five, and no common
regular parameter. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) + 1 = ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      1 < ringKrullDim (S ⧸ P) → 1 < ringKrullDim (S ⧸ Q) →
      ¬ IsRegularLocalRing (S ⧸ P) → ¬ IsRegularLocalRing (S ⧸ Q) →
      ¬ (∃ zs : List S, Ideal.ofList zs = P ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
          ringKrullDim (S ⧸ P) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
      ¬ (∃ zs : List S, Ideal.ofList zs = Q ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
          ringKrullDim (S ⧸ Q) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
      ¬ (P ≤ Q ∨ Q ≤ P) →
      5 < ringKrullDim S →
      ¬ (∃ x : S, x ∉ maximalIdeal S ^ 2 ∧ x ∈ P ∧ x ∈ Q) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd
  by_cases hx : ∃ x : S, x ∉ maximalIdeal S ^ 2 ∧ x ∈ P ∧ x ∈ Q
  · obtain ⟨x, hxm, hxP, hxQ⟩ := hx
    exact h1 S P Q hfin x hxm hxP hxQ
  · exact h2 S hchar P Q hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
