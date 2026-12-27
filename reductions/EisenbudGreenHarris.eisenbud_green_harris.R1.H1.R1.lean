import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H1_R1

open MvPolynomial Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (K : Type) [Field K],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ),
      Monotone d → (∀ i, 2 ≤ d i) →
      (∀ i : Fin c, 2 ≤ (i : ℕ) → ∑ j ∈ Finset.Iio i, (d j - 1) ≤ d i) →
      ∀ (I : Ideal (MvPolynomial (Fin n) K)),
        I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
        ∀ (f : Fin c → MvPolynomial (Fin n) K),
          (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
          RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
          ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
            ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (K : Type) [Field K],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ),
      Monotone d → (∀ i, 2 ≤ d i) →
      (∀ i : Fin c, 2 ≤ (i : ℕ) → ∑ j ∈ Finset.Iio i, (d j - 1) ≤ d i) →
      ∀ (I : Ideal (MvPolynomial (Fin n) K)),
        I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
        ∀ (f : Fin c → MvPolynomial (Fin n) K),
          (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
          RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
          ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
            ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H1_R1
