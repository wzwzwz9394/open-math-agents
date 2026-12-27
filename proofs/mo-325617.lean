import OMAStatements.S_mo_325617
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_325617
open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma nh {a b u t : ℝ} (ht : t ∈ Set.Ioo a b) : (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) ∈ nhds (u, t) :=
  (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩

lemma lineT (u t : ℝ) : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t u).prodMk (hasDerivAt_id t)

lemma lineU (u t : ℝ) : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) u :=
  (hasDerivAt_id u).prodMk (hasDerivAt_const u t)

lemma slice {F : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b)) {u t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s => F u s) (fderiv ℝ (Function.uncurry F) (u, t) (0, 1)) t ∧
    HasDerivAt (fun x => F x t) (fderiv ℝ (Function.uncurry F) (u, t) (1, 0)) u :=
  have h := ((hF.contDiffAt (nh (u := u) ht)).differentiableAt (by norm_num)).hasFDerivAt
  ⟨h.comp_hasDerivAt t (lineT u t),
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, t)) u h (lineU u t)⟩

lemma sliceE {F : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b)) :
    ∃ D : ℝ → ℝ → E, ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => F u s) (D u t) t :=
  ⟨_, fun _ _ h => (slice hF h).1⟩

lemma mixed {F Fu Ft : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b))
    (h1 : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => F x t) (Fu u t) u)
    (h2 : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => F u s) (Ft u t) t)
    (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ∃ X, HasDerivAt (fun s => Fu u s) X t ∧ HasDerivAt (fun x => Ft x t) X u := by
  have hc := hF.contDiffAt (nh (u := u) ht)
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd.hasFDerivAt.comp_hasDerivAt t (lineT u t)).clm_apply
    (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have h' := (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, t)) u hd.hasFDerivAt
    (lineU u t)).clm_apply
    (hasDerivAt_const u ((0 : ℝ), (1 : ℝ)))
  simp only [map_zero, add_zero] at h h'
  rw [(hc.isSymmSndFDerivAt (by simp; norm_num)).eq] at h'
  refine ⟨_, h.congr_of_eventuallyEq ?_, h'.congr_of_eventuallyEq ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (h1 u s hs).unique (slice hF hs).2
  · filter_upwards with x
    exact (h2 x t ht).unique (slice hF ht).1
end

lemma frame_eqs {T N B : E3} (h : Orthonormal ℝ ![T, N, B]) :
    ⟪T, T⟫ = 1 ∧ ⟪N, N⟫ = 1 ∧ ⟪B, B⟫ = 1 ∧ ⟪T, N⟫ = 0 ∧ ⟪T, B⟫ = 0 ∧ ⟪N, B⟫ = 0 ∧
    ⟪N, T⟫ = 0 ∧ ⟪B, T⟫ = 0 ∧ ⟪B, N⟫ = 0 := by
  simp [orthonormal_iff_ite, Fin.forall_fin_succ] at h
  simp [h]

/-- derivative of a constant inner product along t -/
lemma const_inner {P Q : ℝ → E3} {P' Q' : E3} {a b t c : ℝ} (ht : t ∈ Set.Ioo a b)
    (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t) (h : ∀ s ∈ Set.Ioo a b, ⟪P s, Q s⟫ = c) :
    ⟪P t, Q'⟫ + ⟪P', Q t⟫ = 0 := by
  refine (hP.inner ℝ hQ).unique ((hasDerivAt_const t c).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h s hs

/-- a unit vector is orthogonal to its derivative -/
lemma cn {P : ℝ → E3} {P' : E3} {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hP : HasDerivAt P P' t)
    (h : ∀ s ∈ Set.Ioo a b, ⟪P s, P s⟫ = 1) : ⟪P', P t⟫ = 0 := by
  have := const_inner ht hP hP h
  rw [real_inner_comm] at this
  linarith

lemma key {a b : ℝ} {γ T N B : ℝ → ℝ → E3} {g κ τ : ℝ → ℝ → ℝ}
    (H : IsFlow a b γ T N B g κ τ) (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    (HasDerivAt (fun s => √(τ u s)) (κ u t) t ∧
    HasDerivAt (fun s => g u s) (-(κ u t * (√(τ u t))⁻¹ * g u t)) t) ∧
    ∃ Nt, HasDerivAt (fun s => N u s) Nt t ∧ ⟪Nt, B u t⟫ = 0 := by
  obtain ⟨Tt, dT⟩ := sliceE H.smooth_T
  obtain ⟨Bt, dB⟩ := sliceE H.smooth_B
  obtain ⟨Nt, dN⟩ := sliceE H.smooth_N
  have fr := fun u t ht => frame_eqs (H.frame u t ht)
  -- first step
  have A : ∀ x, ∃ w gt, HasDerivAt (fun y => √(τ y t)) w x ∧ HasDerivAt (fun s => g x s) gt t ∧
      gt = -(κ x t * (√(τ x t))⁻¹ * g x t) ∧ g x t * ⟪Tt x t, N x t⟫ = - w / τ x t ∧
      ⟪Tt x t, B x t⟫ = √(τ x t) := by
    intro x
    have hτ := H.τ_pos x t ht
    have hw := (slice (u := x) H.smooth_τ ht).2.sqrt hτ.ne'
    have hgt := (slice (u := x) H.smooth_g ht).1
    obtain ⟨X, h1, h2⟩ := mixed H.smooth_γ H.deriv_γ H.flow x ht
    have e := (h1.unique (hgt.smul (dT x t ht))).symm.trans
      (h2.unique ((hw.inv (Real.sqrt_pos.2 hτ).ne').smul (H.deriv_N x t ht)))
    have t0 := cn ht (dT x t ht) fun s hs => (fr x s hs).1
    have eT := congrArg (⟪·, T x t⟫) e
    have eN := congrArg (⟪·, N x t⟫) e
    have eB := congrArg (⟪·, B x t⟫) e
    simp only [inner_add_left, real_inner_smul_left, fr x t ht, t0,
      Pi.inv_apply, Real.sq_sqrt hτ.le] at eT eN eB
    refine ⟨_, _, hw, hgt, by linarith, by linarith, ?_⟩
    rw [← Real.div_sqrt, div_eq_inv_mul]
    exact mul_left_cancel₀ (H.g_pos x t ht).ne' (by linarith)
  -- second step : N_t is orthogonal to B
  have C : ∀ x, ⟪Nt x t, B x t⟫ = 0 := by
    intro x
    obtain ⟨w, gt, hw, hgt, -, a1, -⟩ := A x
    have hτ := H.τ_pos x t ht
    obtain ⟨X, h1, h2⟩ := mixed H.smooth_T H.deriv_T dT x ht
    have e1 := h1.unique ((hgt.mul (slice (u := x) H.smooth_κ ht).1).smul (dN x t ht))
    have e2 := (h2.inner ℝ (H.deriv_B x t ht)).unique
      (hw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (A y).choose_spec.choose_spec.2.2.2.2))
    have eB := congrArg (⟪·, B x t⟫) e1
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, fr x t ht,
      Pi.mul_apply] at eB e2
    have : g x t * τ x t * ⟪Tt x t, N x t⟫ = -w := by rw [mul_right_comm, a1]; field_simp
    exact mul_left_cancel₀ (mul_pos (H.g_pos x t ht) (H.κ_pos x t ht)).ne' (by linarith)
  have D : ∀ x, ⟪Bt x t, N x t⟫ = 0 := by
    intro x
    have h := const_inner ht (dN x t ht) (dB x t ht) (fun s hs => (fr x s hs).2.2.2.2.2.1)
    rw [C x, real_inner_comm] at h
    linarith
  obtain ⟨w, gt, hw, hgt, a0, a1, a2⟩ := A u
  have hτ := H.τ_pos u t ht
  have hg := H.g_pos u t ht
  refine ⟨⟨?_, a0 ▸ hgt⟩, Nt u t, dN u t ht, C u⟩
  obtain ⟨X, h1, h2⟩ := mixed H.smooth_B H.deriv_B dB u ht
  have hτt := (slice (u := u) H.smooth_τ ht).1
  have e1 := h1.unique ((hgt.mul hτt).neg.smul (dN u t ht))
  have e2 := (h2.inner ℝ (H.deriv_N u t ht)).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall D))
  have b0 := cn ht (dB u t ht) fun s hs => (fr u s hs).2.2.1
  have n0 := cn ht (dN u t ht) fun s hs => (fr u s hs).2.1
  have b2 := const_inner ht (dT u t ht) (dB u t ht) (fun s hs => (fr u s hs).2.2.2.2.1)
  rw [a2, real_inner_comm] at b2
  have b3 := eq_neg_of_add_eq_zero_left b2
  have eN := congrArg (⟪·, N u t⟫) e1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    fr u t ht, n0, b0, b3] at eN e2
  have hs := Real.mul_self_sqrt hτ.le
  convert hτt.sqrt hτ.ne' using 1
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hg.ne'
  have h3 : gt * τ u t = -(κ u t * √(τ u t) * g u t) := by
    rw [a0]
    nth_rewrite 2 [← hs]
    field_simp
  linarith

lemma vec {f1 f2 f3 : ℝ → ℝ} {d1 d2 d3 x : ℝ} {v : E3} (h1 : HasDerivAt f1 d1 x)
    (h2 : HasDerivAt f2 d2 x) (h3 : HasDerivAt f3 d3 x) (e : v = !₂[d1, d2, d3] := by
      ext i; fin_cases i <;> simp [fun x => (Real.cosh_pos x).le] <;> field_simp <;>
        grind [Real.cosh_sq]) :
    HasDerivAt (fun y => (!₂[f1 y, f2 y, f3 y] : E3)) v x := by
  have h : HasDerivAt (fun y => ![f1 y, f2 y, f3 y]) ![d1, d2, d3] x :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption
  rw [e]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt x h

lemma vecC {f1 f2 f3 : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (h1 : ContDiff ℝ 3 f1)
    (h2 : ContDiff ℝ 3 f2) (h3 : ContDiff ℝ 3 f3) :
    ContDiffOn ℝ 3 (fun p => (!₂[f1 p, f2 p, f3 p] : E3)) S :=
  ContDiff.contDiffOn <| contDiff_euclidean.2 fun i => by fin_cases i <;> assumption

end OMA_Helpers

open OMA.S_mo_325617 OMA_Helpers in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_325617.main := by
  refine ⟨fun a b γ T N B g κ τ H => ⟨fun u t ht => ?_, fun u t ht => (key H u ht).1,
    fun u s hs t ht hst => ?_⟩, ?_⟩
  · have fr := frame_eqs (H.frame u t ht)
    obtain ⟨⟨hk, -⟩, Nt, hN, hNB⟩ := key H u ht
    have hτ := H.τ_pos u t ht
    have gp := H.g_pos u t ht
    have eu := fun x => (H.deriv_γ x t ht).deriv
    have et := fun s hs => (H.flow u s hs).deriv
    have euu : ⟪Xuu γ u t, B u t⟫ = 0 := by
      rw [Xuu, (((slice (u := u) H.smooth_g ht).2.smul (H.deriv_T u t ht)).congr_of_eventuallyEq
        (f₁ := fun x => Xu γ x t) (Filter.Eventually.of_forall eu)).deriv]
      simp [inner_add_left, real_inner_smul_left, fr]
    have ett : ⟪Xtt γ u t, B u t⟫ = 0 := by
      rw [Xtt, (((hk.inv (Real.sqrt_pos.2 hτ).ne').smul hN).congr_of_eventuallyEq
        (f₁ := fun s => Xt γ u s) (by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using et s hs)).deriv]
      simp [inner_add_left, real_inner_smul_left, hNB, fr]
    refine ⟨?_, (H.frame u t ht).1 2, ?_, ?_, ?_⟩ <;>
      simp [gram, meanCurv, Xu, Xt, euu, ett, eu, et t ht, real_inner_smul_left,
        real_inner_smul_right, fr, -inner_self_eq_norm_sq_to_K] <;> positivity
  · have sub := Set.Icc_subset_Ioo hs.1 ht.2
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => (key H u (sub ((Set.uIcc_of_le hst).subset hr))).1.1)
      (ContinuousOn.intervalIntegrable_of_Icc hst fun r hr =>
        (slice H.smooth_κ (sub hr)).1.continuousAt.continuousWithinAt)
    have hp : 0 ≤ ∫ r in s..t, κ u r :=
      intervalIntegral.integral_nonneg hst fun r hr => (H.κ_pos u r (sub hr)).le
    refine ⟨?_, (Real.sqrt_le_sqrt_iff (H.τ_pos u t ht).le).1 (by linarith), ?_⟩
    · rw [hI, add_sub_cancel, Real.sq_sqrt (H.τ_pos u t ht).le]
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
        (fun r hr => (key H u (sub hr)).1.2.continuousAt.continuousWithinAt)
        (fun r hr => (key H u (sub (interior_subset hr))).1.2.hasDerivWithinAt)
        (fun r hr => ?_) (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst) hst
      have := H.κ_pos u r (sub (interior_subset hr))
      have := H.g_pos u r (sub (interior_subset hr))
      exact neg_nonpos.2 (by positivity)
  · refine ⟨fun u t => !₂[-(Real.sinh (-t) * Real.sin u * (Real.cosh t)⁻¹),
        Real.sinh (-t) * Real.cos u * (Real.cosh t)⁻¹, (Real.cosh t)⁻¹],
      fun u t => !₂[-Real.cos u, -Real.sin u, 0],
      fun u t => !₂[Real.sin u * (Real.cosh t)⁻¹, -(Real.cos u * (Real.cosh t)⁻¹),
        Real.sinh (-t) * (Real.cosh t)⁻¹],
      fun u t => Real.cosh t, fun u t => Real.sinh (-t) * (Real.cosh t)⁻¹ ^ 2,
      fun u t => (Real.cosh t)⁻¹ ^ 2, ?_⟩
    constructor
    any_goals ((try apply vecC) <;> fun_prop (disch := intros; positivity))
    any_goals (intros; positivity)
    all_goals intro u t ht
    · have := Real.sin_sq_add_cos_sq u
      have := Real.cosh_sq t
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;>
          field_simp <;> grind
    · exact mul_pos (Real.sinh_pos_iff.2 (neg_pos.2 ht.2)) (by positivity)
    · exact vec ((Real.hasDerivAt_cos u).const_mul _) ((Real.hasDerivAt_sin u).const_mul _)
        (hasDerivAt_id u)
    · exact vec (((Real.hasDerivAt_sin u).const_mul _).mul_const _).neg
        (((Real.hasDerivAt_cos u).const_mul _).mul_const _) (hasDerivAt_const u _)
    · exact vec (Real.hasDerivAt_cos u).neg (Real.hasDerivAt_sin u).neg (hasDerivAt_const u _)
    · exact vec ((Real.hasDerivAt_sin u).mul_const _) ((Real.hasDerivAt_cos u).mul_const _).neg
        (hasDerivAt_const u _)
    · exact vec ((hasDerivAt_neg t).sinh.mul_const _) ((hasDerivAt_neg t).sinh.mul_const _)
        (hasDerivAt_const t _)
