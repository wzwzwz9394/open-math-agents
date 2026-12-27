import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing in dimension five, both primes inside the square of the maximal ideal:
split by finite regular covers of the prime quotients

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1`
has no regular parameter in either prime. This file splits it by one more property:

1. `H1`: one of the two quotients, say `S ⧸ Q`, has a finite regular cover, that is a regular
   local ring `B` that is a finite and injective `S ⧸ Q`-algebra. This is the analogue of the
   normalization step of the curve case. There is an elementary route:
   - `B` is a finite regular local `S`-algebra of dimension two. Localize a polynomial ring over
     `S` to present `B` as a quotient of a regular local ring by a regular sequence. Flat change
     of rings and the Koszul complex give `χ (S ⧸ P, B) = 0`.
   - `B` is torsion free of rank `r ≥ 1` over the domain `S ⧸ Q`. So `[B] = r [S ⧸ Q]` plus
     classes of modules of dimension at most one, and those classes give zero by the curve case.
     Thus `r χ (S ⧸ P, S ⧸ Q) = 0`.
   Quotient singularities, for example rings of invariants of finite groups, are in this case.
2. `H2`: neither quotient has a finite regular cover. This is the open core of the theorem of
   Roberts and of Gillet and Soule in this dimension.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

/-- The case where one of the two prime quotients has a finite regular cover. -/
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
      P ≤ maximalIdeal S ^ 2 → Q ≤ maximalIdeal S ^ 2 →
      ((∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ P) B),
          Module.Finite (S ⧸ P) B ∧ Function.Injective (algebraMap (S ⧸ P) B)) ∨
        (∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ Q) B),
          Module.Finite (S ⧸ Q) B ∧ Function.Injective (algebraMap (S ⧸ Q) B))) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The case where neither prime quotient has a finite regular cover. -/
def H2 : Prop :=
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
      P ≤ maximalIdeal S ^ 2 → Q ≤ maximalIdeal S ^ 2 →
      ¬ (∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ P) B),
          Module.Finite (S ⧸ P) B ∧ Function.Injective (algebraMap (S ⧸ P) B)) →
      ¬ (∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ Q) B),
          Module.Finite (S ⧸ Q) B ∧ Function.Injective (algebraMap (S ⧸ Q) B)) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hd ha hb hrP hrQ hcP hcQ hc hPm hQm
  by_cases hBP : ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (_ : Algebra (S ⧸ P) B),
      Module.Finite (S ⧸ P) B ∧ Function.Injective (algebraMap (S ⧸ P) B)
  · exact h1 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc hPm hQm (Or.inl hBP)
  · by_cases hBQ : ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B)
        (_ : Algebra (S ⧸ Q) B),
        Module.Finite (S ⧸ Q) B ∧ Function.Injective (algebraMap (S ⧸ Q) B)
    · exact h1 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc hPm hQm (Or.inr hBQ)
    · exact h2 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc hPm hQm hBP hBQ

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
