import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of R1.H2: similarity and L1 charge normalization into the open unit ball
with all charge sites strictly outside the closed unit ball, preserving
nondegenerate equilibria and cardinality.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2

open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, (q j / ‖x - a j‖ ^ 3) • (x - a j)

lemma force_eq_sum_coulomb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q a x = ∑ j, q j • coulomb (x - a j) := by
  simp [force, coulomb, div_eq_mul_inv, smul_smul]

lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A, hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

lemma dist_derivative (a x : E) (h : x ≠ a) :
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

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  have heq : force q a = fun y => ∑ j, q j • coulomb (y - a j) :=
    funext (force_eq_sum_coulomb q a)
  rw [heq]
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force_eq_sum_coulomb, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

theorem main_proof :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hn4 p b c r T hb hp hsum hr hrb hcT hT
  have hn : 0 < n := by omega
  let L₁ : ℝ := ∑ j, |p j|
  have hL₁pos : 0 < L₁ := by
    have h0 : 0 < |p ⟨0, hn⟩| := abs_pos.mpr (hp ⟨0, hn⟩)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun j _ => abs_nonneg (p j))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  let φ : E → E := fun x => r⁻¹ • (x - c)
  have hφinj : Function.Injective φ := fun x y h => by
    have h1 := smul_right_injective E (inv_ne_zero hr.ne') h
    exact sub_left_injective h1
  let a : Fin n → E := fun j => φ (b j)
  let q : Fin n → ℝ := fun j => L₁⁻¹ * p j
  have ha_inj : Function.Injective a := hφinj.comp hb
  have ha_gt : ∀ j, 1 < ‖a j‖ := by
    intro j
    have hj : r < ‖b j - c‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hrb j
    simp only [a, φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
      _ < r⁻¹ * ‖b j - c‖ := mul_lt_mul_of_pos_left hj (inv_pos.mpr hr)
  have hq_nz : ∀ j, q j ≠ 0 := fun j => mul_ne_zero (inv_ne_zero hL₁pos.ne') (hp j)
  have hq_l1 : (∑ j, |q j|) = 1 := by
    simp only [q, abs_mul, abs_of_pos (inv_pos.mpr hL₁pos), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hL₁pos.ne'
  have hq_sum : (∑ j, q j) ≠ 0 := by
    simp only [q, ← Finset.mul_sum]
    exact mul_ne_zero (inv_ne_zero hL₁pos.ne') hsum
  have hforce_φ : ∀ y : E, force q a (φ y) = (L₁⁻¹ * r ^ 2) • force p b y := fun y => by
    simp only [force, q, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : φ y - a j = r⁻¹ • (y - b j) := by
      simp only [φ, a, ← smul_sub]
      congr 1
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), smul_smul, smul_smul]
    congr 1
    by_cases hny : ‖y - b j‖ = 0
    · simp [hny]
    · field_simp [hr.ne', hL₁pos.ne', hny]
  have hfderiv_φ : ∀ {x : E}, (∀ j, x ≠ b j) →
      fderiv ℝ (force q a) (φ x) = (L₁⁻¹ * r ^ 3) • fderiv ℝ (force p b) x := fun {x} hx => by
    have hbx : ∀ j, φ x ≠ a j := fun j h => hx j (hφinj h)
    have hφd : HasFDerivAt φ (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹
    have hcomp := (((force_smooth q a hbx).differentiableAt one_ne_zero).hasFDerivAt).comp x hφd
    have hrhs : HasFDerivAt (fun y => (L₁⁻¹ * r ^ 2) • force p b y)
        ((L₁⁻¹ * r ^ 2) • fderiv ℝ (force p b) x) x :=
      ((force_smooth p b hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul (L₁⁻¹ * r ^ 2)
    have heq : (force q a ∘ φ) = fun y => (L₁⁻¹ * r ^ 2) • force p b y := funext hforce_φ
    rw [heq] at hcomp
    have huniq := hcomp.unique hrhs
    ext u : 1
    have hu := congrArg (fun L : E →L[ℝ] E => L (r • u)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hu
    rw [ContinuousLinearMap.smul_apply, hu, map_smul, smul_smul]
    congr 1
    ring
  let U : Finset E := T.image φ
  have h0U : (0 : E) ∈ U := by
    refine Finset.mem_image.mpr ⟨c, hcT, ?_⟩
    simp [φ]
  have hU_mem : ∀ y ∈ U, y ∈ nondegenerateEquilibria q a ∧ ‖y‖ < 1 := by
    intro y hy
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hx_eq, hx_nd⟩, hx_dist⟩ := hT x hxT
    obtain ⟨hx_away, hfx⟩ := (mem_eq p b x).mp hx_eq
    have hφx_away : ∀ j, φ x ≠ a j := fun j h => hx_away j (hφinj h)
    have hφx_eq : φ x ∈ equilibria q a := by
      refine (mem_eq q a (φ x)).mpr ⟨hφx_away, ?_⟩
      rw [hforce_φ, hfx, smul_zero]
    have hφx_nd : HasNondegenerateHessianAt (potential q a) (φ x) := by
      have hx_inj : Function.Injective (fderiv ℝ (force p b) x) :=
        (hessian_iff_inj p b hx_away).mp hx_nd
      rw [hessian_iff_inj q a hφx_away, hfderiv_φ hx_away]
      have hc_ne : L₁⁻¹ * r ^ 3 ≠ 0 :=
        mul_ne_zero (inv_ne_zero hL₁pos.ne') (pow_ne_zero 3 hr.ne')
      intro u w huw
      apply hx_inj
      exact smul_right_injective E hc_ne huw
    have hnorm_lt : ‖φ x‖ < 1 := by
      have hx_norm : ‖x - c‖ < r := by simpa [dist_eq_norm] using hx_dist
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc r⁻¹ * ‖x - c‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hx_norm (inv_pos.mpr hr)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    exact ⟨⟨hφx_eq, hφx_nd⟩, hnorm_lt⟩
  have hU_card : U.card = T.card := Finset.card_image_of_injective T hφinj
  exact ⟨q, a, U, ha_inj, ha_gt, hq_nz, hq_l1, hq_sum, h0U, hU_mem, hU_card⟩

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2.main_proof
