import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of H1: elimination of the lifted variables (t, u, s, w) into the explicit
3x3 symmetric traceless Hessian matrix M with nonzero determinant.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum_coords (y v : EuclideanSpace ℝ (Fin 3)) :
    ⟪y, v⟫ = ∑ c : Fin 3, y c * v c := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_comm]

private lemma norm_sq_eq_sum_sq (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = ∑ r : Fin 3, (y r) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_coords]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open scoped RealInnerProductSpace BigOperators

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n q a x ha_gt hsol
  obtain ⟨t, u₀, ⟨ht_eq, hu₀, hfield₀, hlin⟩, ht_lt⟩ := hsol
  let E := EuclideanSpace ℝ (Fin 3)
  let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
    (if r = c then ∑ j, q j * u j ^ 3 else 0) -
    3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
  have hx1 : ⟪x, x⟫ < 1 := ht_eq ▸ ht_lt
  have hnorm_sq : ∀ j, t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫ = ‖x - a j‖ ^ 2 := by
    intro j
    rw [ht_eq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm x (a j)]
    ring
  have hu_props : ∀ j, 0 < u j ∧ u j * ‖x - a j‖ = 1 ∧ u₀ j = u j := by
    intro j
    have hsq1 : u₀ j ^ 2 * ‖x - a j‖ ^ 2 = 1 := by
      rw [← hnorm_sq j]
      exact (hu₀ j).2
    have hnorm_ne : ‖x - a j‖ ≠ 0 := by
      intro h0
      rw [h0] at hsq1
      norm_num at hsq1
    have hnorm_pos : 0 < ‖x - a j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm_ne)
    have hprod_pos : 0 < u₀ j * ‖x - a j‖ := mul_pos (hu₀ j).1 hnorm_pos
    have hprod_sq : (u₀ j * ‖x - a j‖) ^ 2 = 1 := by
      calc (u₀ j * ‖x - a j‖) ^ 2 = u₀ j ^ 2 * ‖x - a j‖ ^ 2 := by ring
        _ = 1 := hsq1
    have hprod_one : u₀ j * ‖x - a j‖ = 1 := by nlinarith
    have hu_eq : u₀ j = u j := by
      dsimp only [u]
      exact eq_inv_of_mul_eq_one_left hprod_one
    refine ⟨?_, ?_, hu_eq⟩
    · rw [← hu_eq]; exact (hu₀ j).1
    · rw [← hu_eq]; exact hprod_one
  have hu_eq_fun : u₀ = u := funext fun j => (hu_props j).2.2
  have hfield : (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 := by
    rwa [← hu_eq_fun]
  have hsymm : M.transpose = M := by
    ext r c
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hrc : r = c
    · subst hrc
      rfl
    · simp only [hrc, Ne.symm hrc, ↓reduceIte]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have htrace : M.trace = 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, M, Matrix.of_apply, ↓reduceIte]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfirst : (∑ _r : Fin 3, ∑ j : Fin n, q j * u j ^ 3) = 3 * ∑ j : Fin n, q j * u j ^ 3 := by
      simp
    have hsecond : (∑ r : Fin 3, ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (x r - a j r)) =
        ∑ j : Fin n, q j * u j ^ 3 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfac : (∑ r : Fin 3, q j * u j ^ 5 * (x r - a j r) * (x r - a j r)) =
          q j * u j ^ 5 * ∑ r : Fin 3, (x r - a j r) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hfac]
      have hcoord : (∑ r : Fin 3, (x r - a j r) ^ 2) = ‖x - a j‖ ^ 2 := by
        simpa [PiLp.sub_apply] using
          (OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.norm_sq_eq_sum_sq (x - a j)).symm
      rw [hcoord]
      have h1 : u j * ‖x - a j‖ = 1 := (hu_props j).2.1
      calc q j * u j ^ 5 * ‖x - a j‖ ^ 2 = q j * u j ^ 3 * (u j * ‖x - a j‖) ^ 2 := by ring
        _ = q j * u j ^ 3 * 1 ^ 2 := by rw [h1]
        _ = q j * u j ^ 3 := by ring
    rw [hfirst, hsecond]
    ring
  have hdet : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨v', hv'_ne, hMv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : E := WithLp.toLp 2 v'
    let s : ℝ := 2 * ⟪x, v⟫
    let w : Fin n → ℝ := fun j => -(u j ^ 3 * ⟪x - a j, v⟫)
    have hlin_u : ∀ j, 2 * u₀ j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
        u₀ j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0 := by
      intro j
      rw [hu_eq_fun, hnorm_sq j]
      have hs_sub : s - 2 * ⟪a j, v⟫ = 2 * ⟪x - a j, v⟫ := by
        dsimp only [s]
        rw [inner_sub_left]
        ring
      rw [hs_sub]
      dsimp only [w]
      have h1 : u j * ‖x - a j‖ = 1 := (hu_props j).2.1
      calc 2 * u j * -(u j ^ 3 * ⟪x - a j, v⟫) * ‖x - a j‖ ^ 2 +
            u j ^ 2 * (2 * ⟪x - a j, v⟫)
          = 2 * u j ^ 2 * ⟪x - a j, v⟫ * (1 - (u j * ‖x - a j‖) ^ 2) := by ring
        _ = 2 * u j ^ 2 * ⟪x - a j, v⟫ * (1 - 1 ^ 2) := by rw [h1]
        _ = 0 := by ring
    have hlin_f : (∑ j, ((q j * u₀ j ^ 3) • v + (3 * q j * u₀ j ^ 2 * w j) • (x - a j))) = 0 := by
      ext r
      rw [hu_eq_fun]
      have hr : (M.mulVec v') r = 0 := congrFun hMv' r
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hr
      have hhr : (∑ j : Fin n, q j * u j ^ 3) * v' r -
          3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (∑ c : Fin 3, (x c - a j c) * v' c) = 0 := by
        have hsplit : (∑ c : Fin 3,
            ((if r = c then ∑ j : Fin n, q j * u j ^ 3 else 0) -
              3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (x c - a j c)) * v' c) =
            (∑ c : Fin 3, (if r = c then ∑ j : Fin n, q j * u j ^ 3 else 0) * v' c) -
            (∑ c : Fin 3, (3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (x c - a j c)) * v' c) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
        rw [hsplit] at hr
        have hterm1 : (∑ c : Fin 3, (if r = c then ∑ j : Fin n, q j * u j ^ 3 else 0) * v' c) =
            (∑ j : Fin n, q j * u j ^ 3) * v' r := by
          simp
        have hterm2 : (∑ c : Fin 3, (3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (x c - a j c)) * v' c) =
            3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (∑ c : Fin 3, (x c - a j c) * v' c) := by
          calc (∑ c : Fin 3, (3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (x c - a j c)) * v' c)
              = 3 * ∑ c : Fin 3, ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * ((x c - a j c) * v' c) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [mul_assoc, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
            _ = 3 * ∑ j : Fin n, ∑ c : Fin 3, q j * u j ^ 5 * (x r - a j r) * ((x c - a j c) * v' c) := by
                rw [Finset.sum_comm]
            _ = 3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (∑ c : Fin 3, (x c - a j c) * v' c) := by
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
        rw [hterm1, hterm2] at hr
        exact hr
      have hinner : ∀ j : Fin n, ⟪x - a j, v⟫ = ∑ c : Fin 3, (x c - a j c) * v' c := by
        intro j
        rw [OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.inner_eq_sum_coords]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [v, PiLp.sub_apply]
      have hsum_apply : (∑ j : Fin n, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) r =
          (∑ j : Fin n, q j * u j ^ 3) * v' r -
          3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (∑ c : Fin 3, (x c - a j c) * v' c) := by
        have hstep1 : (∑ j : Fin n, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) r =
            ∑ j : Fin n, ((q j * u j ^ 3) * v' r + (3 * q j * u j ^ 2 * w j) * (x r - a j r)) := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => rfl
        rw [hstep1, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hstep2 : (∑ j : Fin n, (3 * q j * u j ^ 2 * w j) * (x r - a j r)) =
            -(3 * ∑ j : Fin n, q j * u j ^ 5 * (x r - a j r) * (∑ c : Fin 3, (x c - a j c) * v' c)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w]
          rw [hinner j]
          ring
        rw [hstep2]
        ring
      simpa [hsum_apply] using hhr
    have hv0 : v = 0 := (hlin v s w rfl hlin_u hlin_f).1
    apply hv'_ne
    funext r
    have h0 := congrArg (fun z : E => z r) hv0
    simpa [v] using h0
  exact ⟨hx1, fun j => ⟨(hu_props j).1, (hu_props j).2.1⟩, hfield, hsymm, htrace, hdet⟩
