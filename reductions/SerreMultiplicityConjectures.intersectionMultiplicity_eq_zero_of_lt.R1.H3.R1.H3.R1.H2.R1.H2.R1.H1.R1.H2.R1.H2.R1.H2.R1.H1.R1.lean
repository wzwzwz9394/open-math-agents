import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing in dimension five, one prime contains a regular parameter:
split by whether the regular parameter lies in both primes

The step `H1` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1`
assumes that `P` or `Q` is not inside `(maximalIdeal S) ^ 2`. Then that prime contains an
element `x` of the maximal ideal with `x ∉ (maximalIdeal S) ^ 2`, that is, a regular parameter.

1. `H1`: `x` lies in exactly one of the two primes. Then `x` is a nonzerodivisor on the
   quotient by the other prime (a domain), so the change of rings for Tor along
   `S → S ⧸ (x)` moves the problem to a regular local ring of dimension four, with one module
   of dimension two and one module of dimension one.
2. `H2`: `x` lies in both primes. Then both modules are modules over the regular local ring
   `S ⧸ (x)`, and the change of rings long exact sequence
   `… → Tor^T_{n-1} → Tor^S_n → Tor^T_n → Tor^T_{n-2} → …` (with `T = S ⧸ (x)`) gives
   `χ^S = χ^T - χ^T = 0`. This step is stated for every regular local ring, with no hypothesis
   on dimensions, completeness or characteristic.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open IsLocalRing
open scoped TensorProduct

/-- The regular parameter `x` lies in exactly one of the two primes. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim S = 5 → ringKrullDim (S ⧸ P) = 2 → ringKrullDim (S ⧸ Q) = 2 →
      ¬ IsRegularLocalRing (S ⧸ P) → ¬ IsRegularLocalRing (S ⧸ Q) →
      ¬ (∃ zs : List S, Ideal.ofList zs = P ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
          ringKrullDim (S ⧸ P) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
      ¬ (∃ zs : List S, Ideal.ofList zs = Q ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
          ringKrullDim (S ⧸ Q) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
      ¬ (P ≤ Q ∨ Q ≤ P) →
      ∀ x : S, x ∉ maximalIdeal S ^ 2 →
      ((x ∈ P ∧ x ∉ Q) ∨ (x ∈ Q ∧ x ∉ P)) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Both primes contain a common regular parameter `x`. Then `χ = 0` over every regular local
ring. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ∀ x : S, x ∉ maximalIdeal S ^ 2 → x ∈ P → x ∈ Q →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hd ha hb hrP hrQ hcP hcQ hc hm
  rcases hm with hm | hm
  · obtain ⟨x, hxP, hxm⟩ := SetLike.not_le_iff_exists.mp hm
    by_cases hxQ : x ∈ Q
    · exact h2 S P Q hfin x hxm hxP hxQ
    · exact h1 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc x hxm (Or.inl ⟨hxP, hxQ⟩)
  · obtain ⟨x, hxQ, hxm⟩ := SetLike.not_le_iff_exists.mp hm
    by_cases hxP : x ∈ P
    · exact h2 S P Q hfin x hxm hxP hxQ
    · exact h1 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc x hxm (Or.inr ⟨hxQ, hxP⟩)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
