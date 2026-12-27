import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing in dimension five: fix the dimensions, then split by regular parameters

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1`
has `dim S ≤ 5`, `dim (S ⧸ P) + dim (S ⧸ Q) + 1 = dim S` and both quotient dimensions more
than one. These hypotheses force `dim S = 5` and `dim (S ⧸ P) = dim (S ⧸ Q) = 2`. This file
proves that, and then splits the case into two parts:

1. `H1`: one of the two primes is not inside `(maximalIdeal S) ^ 2`, so it contains a regular
   parameter `x`. Then `S ⧸ (x)` is a regular local ring of dimension four, and the change of
   rings for Tor moves the problem to dimension four.
2. `H2`: both primes are inside `(maximalIdeal S) ^ 2`.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

/-- Dimension five, both quotients of dimension two, one prime contains a regular parameter. -/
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
      (¬ P ≤ maximalIdeal S ^ 2 ∨ ¬ Q ≤ maximalIdeal S ^ 2) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Dimension five, both quotients of dimension two, both primes inside the square of the
maximal ideal. -/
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
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The dimension hypotheses force `a = 2`, `b = 2` and `d = 5`. -/
theorem pin (a b d : WithBot ℕ∞) (h : a + b + 1 = d) (hd : d ≤ 5) (ha : 1 < a) (hb : 1 < b) :
    a = 2 ∧ b = 2 ∧ d = 5 := by
  subst h
  induction a using WithBot.recBotCoe with
  | bot => exact absurd ha (not_lt.mpr bot_le)
  | coe a =>
  induction b using WithBot.recBotCoe with
  | bot => exact absurd hb (not_lt.mpr bot_le)
  | coe b =>
  have hd0 : (((a + b + 1 : ℕ∞)) : WithBot ℕ∞) ≤ ((5 : ℕ∞) : WithBot ℕ∞) := by
    rw [WithBot.coe_add, WithBot.coe_add]; exact hd
  have hd1 : a + b + 1 ≤ (5 : ℕ∞) := WithBot.coe_le_coe.mp hd0
  have ha1 : (1 : ℕ∞) < a := by exact_mod_cast ha
  have hb1 : (1 : ℕ∞) < b := by exact_mod_cast hb
  induction a using ENat.recTopCoe with
  | top => simp at hd1
  | coe a =>
  induction b using ENat.recTopCoe with
  | top => simp at hd1
  | coe b =>
  have ha' : 1 < a := by exact_mod_cast ha1
  have hb' : 1 < b := by exact_mod_cast hb1
  have hd' : a + b + 1 ≤ 5 := by exact_mod_cast hd1
  have h1 : a = 2 := by omega
  have h2 : b = 2 := by omega
  subst h1; subst h2
  exact ⟨rfl, rfl, rfl⟩

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hdim hP hQ hp hq hrP hrQ hcP hcQ hc h5
  obtain ⟨ha, hb, hd⟩ := pin _ _ _ hdim h5 hp hq
  by_cases hm : P ≤ maximalIdeal S ^ 2 ∧ Q ≤ maximalIdeal S ^ 2
  · exact h2 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc hm.1 hm.2
  · exact h1 S hchar P Q hfin hd ha hb hrP hrQ hcP hcQ hc (not_and_or.mp hm)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
