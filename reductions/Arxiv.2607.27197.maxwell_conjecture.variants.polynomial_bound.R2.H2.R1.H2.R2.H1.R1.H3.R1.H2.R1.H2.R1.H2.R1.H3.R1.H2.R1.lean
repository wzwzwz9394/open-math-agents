import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the unit-ball positive regular solution count into three components:
1. H1: Elimination of the lifted variables (t, u, s, w) into the explicit
   3x3 symmetric traceless Hessian matrix M with nonzero determinant.
2. H2: Kelvin null-cone order-n linear recurrence and non-vanishing order at
   most n for the complexified spherical-harmonic moments of any injective
   outer-ball charge array.
3. H3: Single-Morse-index (det M > 0) polynomial bound for the explicit
   traceless Hessian system equipped with the Kelvin null-cone recurrence.
   The opposite Morse index (det M < 0) reduces to H3 by charge negation.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open scoped RealInnerProductSpace BigOperators

/-- Elimination of the lifted variables into the explicit 3x3 symmetric
traceless Hessian matrix with nonzero determinant. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → E) (x : E),
    (∀ j, 1 < ⟪a j, a j⟫) →
    (∃ (t : ℝ) (u : Fin n → ℝ), (
        t = ⟪x, x⟫ ∧
        (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
        (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
        ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
          s = 2 * ⟪x, v⟫ →
          (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
            u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
          (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
          v = 0 ∧ s = 0 ∧ w = 0) ∧ t < 1) →
    let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
      (if r = c then ∑ j, q j * u j ^ 3 else 0) -
      3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
    ⟪x, x⟫ < 1 ∧
    (∀ j, 0 < u j ∧ u j * ‖x - a j‖ = 1) ∧
    (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
    M.transpose = M ∧ M.trace = 0 ∧ M.det ≠ 0

/-- Kelvin null-cone order-n linear recurrence and non-vanishing order at most n
for any injective configuration of nonzero charges outside the closed unit ball. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E),
      Function.Injective a → (∀ j, 1 < ⟪a j, a j⟫) → (∀ j, q j ≠ 0) →
      let b : Fin n → E := fun j => ⟪a j, a j⟫⁻¹ • a j
      let w : Fin n → ℝ := fun j => q j / ‖a j‖
      (∀ (e1 e2 : E), ‖e1‖ = 1 → ‖e2‖ = 1 → ⟪e1, e2⟫ = 0 →
        let z : Fin n → ℂ := fun j => (⟪e1, b j⟫ : ℂ) + (⟪e2, b j⟫ : ℂ) * Complex.I
        let P : Polynomial ℂ := ∏ j : Fin n, (Polynomial.X - Polynomial.C (z j))
        let c : ℕ → ℂ := fun d => ∑ j : Fin n, (w j : ℂ) * z j ^ d
        (∀ j, ‖z j‖ < 1) ∧ P.natDegree = n ∧
        ∀ d, n ≤ d → ∑ k ∈ Finset.range (n + 1), P.coeff k * c (d - n + k) = 0) ∧
      (∃ (e1 e2 : E) (m : ℕ), ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ⟪e1, e2⟫ = 0 ∧ 1 ≤ m ∧ m ≤ n ∧
        let z : Fin n → ℂ := fun j => (⟪e1, b j⟫ : ℂ) + (⟪e2, b j⟫ : ℂ) * Complex.I
        (∑ j : Fin n, (w j : ℂ) * z j ^ m) ≠ 0)

/-- One-sided Morse-index (det M > 0) polynomial bound for the explicit traceless
Hessian system equipped with the Kelvin null-cone recurrence. -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∃ C d : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E),
      Function.Injective a →
      ¬ (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e) →
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) → (∑ j, |q j|) = 1 → (∑ j, q j) ≠ 0 →
      (let u0 : Fin n → ℝ := fun j => ‖(0 : E) - a j‖⁻¹
       let M0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
         (if r = c then ∑ j, q j * u0 j ^ 3 else 0) -
         3 * ∑ j, q j * u0 j ^ 5 * ((0 : E) r - a j r) * ((0 : E) c - a j c))
       (∑ j, (q j * u0 j ^ 3) • ((0 : E) - a j)) = 0 ∧ M0.det ≠ 0) →
      (let b : Fin n → E := fun j => ⟪a j, a j⟫⁻¹ • a j
       let w : Fin n → ℝ := fun j => q j / ‖a j‖
       (∀ (e1 e2 : E), ‖e1‖ = 1 → ‖e2‖ = 1 → ⟪e1, e2⟫ = 0 →
         let z : Fin n → ℂ := fun j => (⟪e1, b j⟫ : ℂ) + (⟪e2, b j⟫ : ℂ) * Complex.I
         let P : Polynomial ℂ := ∏ j : Fin n, (Polynomial.X - Polynomial.C (z j))
         let c : ℕ → ℂ := fun d => ∑ j : Fin n, (w j : ℂ) * z j ^ d
         (∀ j, ‖z j‖ < 1) ∧ P.natDegree = n ∧
         ∀ d, n ≤ d → ∑ k ∈ Finset.range (n + 1), P.coeff k * c (d - n + k) = 0) ∧
       (∃ (e1 e2 : E) (m : ℕ), ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ⟪e1, e2⟫ = 0 ∧ 1 ≤ m ∧ m ≤ n ∧
         let z : Fin n → ℂ := fun j => (⟪e1, b j⟫ : ℂ) + (⟪e2, b j⟫ : ℂ) * Complex.I
         (∑ j : Fin n, (w j : ℂ) * z j ^ m) ≠ 0)) →
      (∀ x ∈ U,
        let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
        let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
          (if r = c then ∑ j, q j * u j ^ 3 else 0) -
          3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
        ⟪x, x⟫ < 1 ∧
        (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
        M.transpose = M ∧ M.trace = 0 ∧ 0 < M.det) →
      U.card ≤ C * n ^ d

section Proof

private noncomputable def hessMat {n : ℕ} (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
  Matrix.of (fun r c =>
    (if r = c then ∑ j, q j * u j ^ 3 else 0) -
    3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))

private lemma hessMat_neg {n : ℕ} (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    hessMat (fun j => -q j) a x = -(hessMat q a x) := by
  ext r c
  simp only [hessMat, Matrix.of_apply, Matrix.neg_apply]
  split_ifs
  · simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  · simp only [neg_mul, Finset.sum_neg_distrib]
    ring

private lemma det_hessMat_neg {n : ℕ} (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (hessMat (fun j => -q j) a x).det = -(hessMat q a x).det := by
  rw [hessMat_neg, Matrix.det_neg]
  norm_num

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro hElim hRec ⟨C, d, hPos⟩
  refine ⟨2 * C, d, ?_⟩
  intro n hn q a U ha hnoncol ha_gt hq_ne hq_abs hq_sum h0U hU
  have hU_elim : ∀ x ∈ U,
      ⟪x, x⟫ < 1 ∧
      (∑ j, (q j * ‖x - a j‖⁻¹ ^ 3) • (x - a j)) = 0 ∧
      (hessMat q a x).transpose = hessMat q a x ∧
      (hessMat q a x).trace = 0 ∧
      (hessMat q a x).det ≠ 0 := by
    intro x hx
    obtain ⟨hx1, _, hfield, hsymm, htr, hdet⟩ := hElim n q a x ha_gt (hU x hx)
    exact ⟨hx1, hfield, hsymm, htr, hdet⟩
  let Upos : Finset (EuclideanSpace ℝ (Fin 3)) := U.filter (fun x => 0 < (hessMat q a x).det)
  let Uneg : Finset (EuclideanSpace ℝ (Fin 3)) := U.filter (fun x => (hessMat q a x).det < 0)
  have hsub : U ⊆ Upos ∪ Uneg := by
    intro x hx
    have hne : (hessMat q a x).det ≠ 0 := (hU_elim x hx).2.2.2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩)
  have h0_elim := hU_elim 0 h0U
  have hRec_pos := hRec n hn q a ha ha_gt hq_ne
  have hcard_pos : Upos.card ≤ C * n ^ d := by
    refine hPos n hn q a Upos ha hnoncol ha_gt hq_ne hq_abs hq_sum
      ⟨h0_elim.2.1, h0_elim.2.2.2.2⟩ hRec_pos ?_
    intro x hx
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hgt : 0 < (hessMat q a x).det := (Finset.mem_filter.mp hx).2
    have he := hU_elim x hxU
    exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, hgt⟩
  let q' : Fin n → ℝ := fun j => -q j
  have hq'_ne : ∀ j, q' j ≠ 0 := fun j => neg_ne_zero.mpr (hq_ne j)
  have hq'_abs : (∑ j, |q' j|) = 1 := by
    simpa [q', abs_neg] using hq_abs
  have hq'_sum : (∑ j, q' j) ≠ 0 := by
    simpa [q', Finset.sum_neg_distrib] using neg_ne_zero.mpr hq_sum
  have hRec_neg := hRec n hn q' a ha ha_gt hq'_ne
  have h0_neg_field : (∑ j, (q' j * ‖(0 : EuclideanSpace ℝ (Fin 3)) - a j‖⁻¹ ^ 3) •
      ((0 : EuclideanSpace ℝ (Fin 3)) - a j)) = 0 := by
    have h := h0_elim.2.1
    simp only [q', neg_mul, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
    exact h
  have h0_neg_det : (hessMat q' a 0).det ≠ 0 := by
    rw [det_hessMat_neg]
    exact neg_ne_zero.mpr h0_elim.2.2.2.2
  have hcard_neg : Uneg.card ≤ C * n ^ d := by
    refine hPos n hn q' a Uneg ha hnoncol ha_gt hq'_ne hq'_abs hq'_sum
      ⟨h0_neg_field, h0_neg_det⟩ hRec_neg ?_
    intro x hx
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hlt : (hessMat q a x).det < 0 := (Finset.mem_filter.mp hx).2
    have he := hU_elim x hxU
    refine ⟨he.1, ?_, ?_, ?_, ?_⟩
    · simp only [q', neg_mul, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
      exact he.2.1
    · change (hessMat q' a x).transpose = hessMat q' a x
      rw [hessMat_neg, Matrix.transpose_neg, he.2.2.1]
    · change (hessMat q' a x).trace = 0
      rw [hessMat_neg, Matrix.trace_neg, he.2.2.2.1, neg_zero]
    · change 0 < (hessMat q' a x).det
      rw [det_hessMat_neg]
      linarith
  calc U.card ≤ (Upos ∪ Uneg).card := Finset.card_le_card hsub
    _ ≤ Upos.card + Uneg.card := Finset.card_union_le Upos Uneg
    _ ≤ C * n ^ d + C * n ^ d := Nat.add_le_add hcard_pos hcard_neg
    _ = 2 * C * n ^ d := by ring

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
