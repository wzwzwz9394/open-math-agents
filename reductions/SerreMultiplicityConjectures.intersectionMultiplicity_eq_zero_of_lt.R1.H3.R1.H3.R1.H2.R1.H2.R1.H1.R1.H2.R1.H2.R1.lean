import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing, gap one, no regular quotient, no complete intersection:
split by comparability of the primes and by the dimension of `S`

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1`
is the core of the theorem of Roberts and of Gillet and Soule in the ramified case. It splits
into three cases:

1. `H1`: the two primes are comparable. This case is empty. If `P ≤ Q`, then `S ⧸ Q` is a
   quotient of `(S ⧸ P) ⊗ (S ⧸ Q)`, so it has finite length and dimension zero, but its
   dimension is more than one.
2. `H2`: the primes are not comparable and `dim S` is at most five. With the other hypotheses
   this is the smallest case: `dim S = 5` and both quotients have dimension two.
3. `H3`: the primes are not comparable and `dim S` is more than five.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

/-- The core case with comparable primes. -/
def H1 : Prop :=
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
      (P ≤ Q ∨ Q ≤ P) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The core case with primes that are not comparable and `dim S` at most five. -/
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
      ringKrullDim S ≤ 5 →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The core case with primes that are not comparable and `dim S` more than five. -/
def H3 : Prop :=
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
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 → H3 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 S _ _ _ hchar P Q _ _ hfin hdim hP hQ hp hq hrP hrQ hcP hcQ
  by_cases hc : P ≤ Q ∨ Q ≤ P
  · exact h1 S hchar P Q hfin hdim hP hQ hp hq hrP hrQ hcP hcQ hc
  · rcases le_or_gt (ringKrullDim S) 5 with h5 | h5
    · exact h2 S hchar P Q hfin hdim hP hQ hp hq hrP hrQ hcP hcQ hc h5
    · exact h3 S hchar P Q hfin hdim hP hQ hp hq hrP hrQ hcP hcQ hc h5

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
