import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The square polynomial system has one lift variable and one positive
inverse-distance variable per site. The last condition tests the kernel of
the linearized system in the variables x, t, and u. -/
def LiftedRoot {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (x : E) (t : ℝ) (u : Fin n → ℝ) : Prop :=
  t = ⟪x, x⟫ ∧
  (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
  (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
  ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
    s = 2 * ⟪x, v⟫ →
    (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
      u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
    (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
    v = 0 ∧ s = 0 ∧ w = 0


private noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

private noncomputable def dCoulomb (v : E) : E →L[ℝ] E :=
  (‖v‖ ^ 3)⁻¹ •
    (ContinuousLinearMap.id ℝ E -
      (3 / ‖v‖ ^ 2) • ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ v) v)

private noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, (q j / ‖x - a j‖ ^ 3) • (x - a j)

private noncomputable def dForce {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E →L[ℝ] E :=
  ∑ j, q j • dCoulomb (x - a j)

private lemma force_eq_sum_coulomb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q a x = ∑ j, q j • coulomb (x - a j) := by
  simp [force, coulomb, div_eq_mul_inv, smul_smul]

private lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

private lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

private lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

private lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

private lemma hasFDerivAt_norm' {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hs : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ] using (hasFDerivAt_id v).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext w
    simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg v)]
    field_simp
    ring

private lemma hasFDerivAt_coulomb {v : E} (hv : v ≠ 0) :
    HasFDerivAt coulomb (dCoulomb v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 := (hasFDerivAt_norm' hv).pow 3
  have h2 := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt v h1
  have h3 := h2.smul (hasFDerivAt_id v)
  convert! h3 using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [dCoulomb, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sub_eq_add_neg, smul_add, smul_neg]
  simp only [smul_smul, ← neg_smul]
  congr 1
  congr 1
  simp only [show (3 - 1 : ℕ) = 2 from rfl, smul_eq_mul]
  field_simp [hn]

private lemma hasFDerivAt_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasFDerivAt (force q a) (dForce q a x) x := by
  rw [show force q a = fun y => ∑ j, q j • coulomb (y - a j) from funext (force_eq_sum_coulomb q a)]
  apply HasFDerivAt.fun_sum
  intro j _
  have hsub : HasFDerivAt (fun y : E => y - a j) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const (a j)
  have hcomp := ((hasFDerivAt_coulomb (sub_ne_zero.mpr (hx j))).comp x hsub).const_smul (q j)
  convert! hcomp using 1

private lemma fderiv_force_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (force q a) x = dForce q a x :=
  (hasFDerivAt_force q a hx).fderiv

private lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force_eq_sum_coulomb, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

private lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

private lemma eq_norm_sq (a x : E) :
    ⟪x, x⟫ - 2 * ⟪a, x⟫ + ⟪a, a⟫ = ‖x - a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm x a]
  ring

private lemma dForce_injective_of_nondegenerate {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (hx : ∀ j, x ≠ a j) (hm : HasNondegenerateHessianAt (potential q a) x)
    {v : E} (hv : dForce q a x v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := hm v hne
  apply hw
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))]
      with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x (hasFDerivAt_force q a hx).neg
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hh.fderiv_eq]
  change ((fderiv ℝ ((innerSL ℝ (E := E)) ∘ (-force q a)) x) v) w = 0
  rw [hd.fderiv]
  simp [hv]

private lemma lin_site (u r s : ℝ) (hr : r ≠ 0)
    (hu : u = r⁻¹) (w : ℝ)
    (h : 2 * u * w * r ^ 2 + u ^ 2 * (2 * s) = 0) : w = -(u ^ 3 * s) := by
  subst u
  field_simp [hr] at h ⊢
  linear_combination h / 2

private lemma dForce_apply {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (v : E) :
    dForce q a x v =
      ∑ j, ((q j * (‖x - a j‖⁻¹) ^ 3) • v +
        (3 * q j * (‖x - a j‖⁻¹) ^ 2 *
          (-((‖x - a j‖⁻¹) ^ 3 * ⟪x - a j, v⟫))) • (x - a j)) := by
  simp only [dForce, sum_apply, smul_apply, dCoulomb,
    sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_sub, smul_smul, inv_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv]
  module

theorem lift : H1 := by
  change ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → E) (x : E),
    x ∈ nondegenerateEquilibria q a → ∃ (t : ℝ) (u : Fin n → ℝ), LiftedRoot q a x t u
  intro n q a x h
  obtain ⟨hx, hf⟩ := (mem_eq q a x).mp h.1
  let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
  have hr : ∀ j, 0 < ‖x - a j‖ := fun j => norm_pos_iff.mpr (sub_ne_zero.mpr (hx j))
  refine ⟨⟪x, x⟫, u, rfl, ?_, ?_, ?_⟩
  · intro j
    refine ⟨inv_pos.mpr (hr j), ?_⟩
    rw [eq_norm_sq]
    dsimp [u]
    field_simp [(hr j).ne']
  · simpa only [u, inv_pow, ← div_eq_mul_inv, force] using hf
  · intro v s w hs hw hz
    have hw' : ∀ j, w j = -(u j ^ 3 * ⟪x - a j, v⟫) := by
      intro j
      have hj := hw j
      rw [eq_norm_sq, hs, ← mul_sub, ← inner_sub_left] at hj
      exact lin_site (u j) ‖x - a j‖ ⟪x - a j, v⟫ (hr j).ne' rfl (w j) hj
    have hzero : dForce q a x v = 0 := by
      rw [dForce_apply q a v]
      simpa only [hw', u] using hz
    have hv := dForce_injective_of_nondegenerate q a hx h.2 hzero
    subst v
    refine ⟨rfl, ?_, ?_⟩
    · simpa using hs
    · funext j
      simp [hw' j]

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1.lift
