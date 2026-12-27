import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Arxiv.«2607.27197»
open scoped RealInnerProductSpace BigOperators

/-- A nondegenerate equilibrium lifts to a positive regular solution. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → E) (x : E),
    x ∈ nondegenerateEquilibria q a → ∃ (t : ℝ) (u : Fin n → ℝ), (
        t = ⟪x, x⟫ ∧
        (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
        (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
        ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
          s = 2 * ⟪x, v⟫ →
          (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
            u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
          (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
          v = 0 ∧ s = 0 ∧ w = 0)

/-- Count the positive regular solutions projected to the open unit ball.
The inverse-distance and lift equations uniquely determine t and u from x. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∃ C d : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E),
      Function.Injective a → ¬ (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e) → (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) → (∑ j, |q j|) = 1 → (∑ j, q j) ≠ 0 →
      (0 : E) ∈ U →
      (∀ x ∈ U, ∃ (t : ℝ) (u : Fin n → ℝ), (
          t = ⟪x, x⟫ ∧
          (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
          (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
          ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
            s = 2 * ⟪x, v⟫ →
            (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
              u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
            (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
            v = 0 ∧ s = 0 ∧ w = 0) ∧ t < 1) →
      U.card ≤ C * n ^ d

/-- When the sites lie on a line, regularity forces each
solution onto that line. Inside the unit ball every pole has fixed sign. -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ), 4 ≤ n → ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E),
    Function.Injective a → (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e) → (∀ j, 1 < ⟪a j, a j⟫) → (∀ j, q j ≠ 0) →
    (0 : E) ∈ U →
    (∀ x ∈ U, ∃ (t : ℝ) (u : Fin n → ℝ), (
        t = ⟪x, x⟫ ∧
        (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
        (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
        ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
          s = 2 * ⟪x, v⟫ →
          (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
            u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
          (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
          v = 0 ∧ s = 0 ∧ w = 0) ∧ t < 1) →
    U.card ≤ 2 * n

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  rintro hlift ⟨C, d, hcount⟩ haxis
  refine ⟨max C 2, max d 1, ?_⟩
  intro n hn q a U ha hsites hq habs hsum hzero hU
  let E := EuclideanSpace ℝ (Fin 3)
  have hsites' : ∀ j, 1 < ⟪a j, a j⟫ := by
    intro j
    rw [real_inner_self_eq_norm_sq]
    nlinarith [hsites j]
  have hU' : ∀ x ∈ U, ∃ (t : ℝ) (u : Fin n → ℝ), (
        t = ⟪x, x⟫ ∧
        (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
        (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
        ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
          s = 2 * ⟪x, v⟫ →
          (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
            u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
          (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
          v = 0 ∧ s = 0 ∧ w = 0) ∧ t < 1 := by
    intro x hx
    obtain ⟨t, u, h⟩ := hlift n q a x (hU x hx).1
    refine ⟨t, u, h, ?_⟩
    rw [h.1, real_inner_self_eq_norm_sq]
    nlinarith [(hU x hx).2, norm_nonneg x]
  have hn' : 0 < n := by omega
  by_cases h : (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e)
  · apply (haxis n hn q a U ha h hsites' hq hzero hU').trans
    exact Nat.mul_le_mul (le_max_right C 2)
      (by simpa only [pow_one] using Nat.pow_le_pow_right hn' (le_max_right d 1))
  · exact (hcount n hn q a U ha h hsites' hq habs hsum hzero hU').trans
      (Nat.mul_le_mul (le_max_left C 2) (Nat.pow_le_pow_right hn' (le_max_left d 1)))

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
