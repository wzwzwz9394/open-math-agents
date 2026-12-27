import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H1

open OMA.S_mo_283568

abbrev Poly := MvPolynomial (Fin 3) ℝ

private noncomputable def evalAmbient (P : Poly) (y : E3) : ℝ :=
  MvPolynomial.eval (fun i => y i) P

noncomputable def restrictSphere (P : Poly) (x : S2) : ℝ := evalAmbient P x

private lemma eval_smooth {s : Set E3} {v : Fin 3 → E3 → ℝ}
    (hv : ∀ k, ContDiffOn ℝ 2 (v k) s) (P : Poly) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => v k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hv n)

private lemma radial_smooth (P : Poly) :
    ContDiffOn ℝ 2 (radialExtend (restrictSphere P)) {0}ᶜ := by
  refine (eval_smooth (s := {0}ᶜ) (fun k => ContDiffOn.mul (ContDiffOn.inv
    (fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt) fun y hy => norm_ne_zero_iff.mpr hy)
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn) P).congr fun y hy => ?_
  simp_all [radialExtend, restrictSphere, evalAmbient]

private theorem eigen_decompose_filtration {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (F : ℕ → Submodule ℝ V) (μ : ℕ → ℝ) (hμ : Function.Injective μ)
    (hF : F 0 = ⊥) (hL : ∀ n v, v ∈ F (n + 1) → L v - μ n • v ∈ F n) :
    ∀ n v, v ∈ F n → ∃ e : ℕ → V,
      (∀ i < n, L (e i) = μ i • e i) ∧ v = ∑ i ∈ Finset.range n, e i := by
  intro n
  induction n with
  | zero => simp [hF]
  | succ n ih =>
    intro v hv
    obtain ⟨w, hw, heq⟩ := ih _ (hL n v hv)
    let a (i : ℕ) : V := (μ i - μ n)⁻¹ • w i
    have ha (i : ℕ) (hi : i < n) : L (a i) = μ i • a i := by
      simp only [a, map_smul, hw i hi, smul_smul, mul_comm]
    have ha' (i : ℕ) (hi : i ∈ Finset.range n) : L (a i) - μ n • a i = w i := by
      rw [ha i (Finset.mem_range.1 hi), ← sub_smul]
      exact smul_inv_smul₀ (sub_ne_zero.2 (hμ.ne (Finset.mem_range.1 hi).ne)) _
    let aN := v - ∑ i ∈ Finset.range n, a i
    have haN : L aN = μ n • aN := by
      rw [← sub_eq_zero, ← sub_self (L v - μ n • v)]
      nth_rw 2 [heq]
      rw [← Finset.sum_congr rfl ha']
      simp only [aN, map_sub, map_sum, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
      abel
    refine ⟨Function.update a n aN, fun i hi => ?_,
      by simp [Finset.sum_range_succ, Finset.sum_update_of_notMem, aN]⟩
    by_cases h : i = n
    · simpa [h] using haN
    · simpa [h] using ha i (by omega)

private lemma evalAmbient_smooth (P : Poly) : ContDiff ℝ 2 (evalAmbient P) :=
  contDiffOn_univ.1 (eval_smooth (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn) P)

private lemma partial_mul {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    partialDeriv3 (fun z => f z * g z) i y =
      partialDeriv3 f i y * g y + f y * partialDeriv3 g i y := by
  simp only [partialDeriv3, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partial_add {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    partialDeriv3 (fun z => f z + g z) i y = partialDeriv3 f i y + partialDeriv3 g i y := by
  simp [partialDeriv3, fderiv_fun_add hf hg]

private lemma partial_congr {f g : E3 → ℝ} {y : E3} (h : f =ᶠ[nhds y] g) (i : Fin 3) :
    partialDeriv3 f i y = partialDeriv3 g i y := by
  simp [partialDeriv3, h.fderiv_eq]

private lemma partial_coord (c : ℝ) (y : E3) (i j : Fin 3) :
    partialDeriv3 (fun z : E3 => c * z j) i y = c * basisVec3 i j := by
  change fderiv ℝ (c • EuclideanSpace.proj (𝕜 := ℝ) j) y (basisVec3 i) = _
  rw [ContinuousLinearMap.fderiv]
  rfl

private lemma eval_pderiv (P : Poly) (i : Fin 3) :
    partialDeriv3 (evalAmbient P) i = evalAmbient (MvPolynomial.pderiv i P) := by
  have hd (Q : Poly) := (evalAmbient_smooth Q).differentiable (by norm_num)
  have ha (p q : Poly) : evalAmbient (p + q) = evalAmbient p + evalAmbient q :=
    funext fun _ => map_add _ p q
  induction P using MvPolynomial.induction_on with
  | C a => ext; unfold evalAmbient; simp [partialDeriv3]
  | add p q hp hq => ext y; simp [ha, ← hp, ← hq, partialDeriv3, fderiv_add (hd p y) (hd q y)]
  | mul_X p j ih =>
    ext y
    rw [show evalAmbient (p * MvPolynomial.X j) = fun z => evalAmbient p z * (1 * z j) from
        funext fun z => by simp [evalAmbient],
      partial_mul (g := fun z : E3 => 1 * z j) (hd p y)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.const_mul _), ih, partial_coord]
    by_cases hij : j = i <;> simp [hij, basisVec3, evalAmbient] <;> ring

private noncomputable def polyLap : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 3, (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

private lemma polyLap_apply (P : Poly) :
    polyLap P = ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) := by
  simp [polyLap]

private lemma eval_polyLap (P : Poly) (y : E3) :
    evalAmbient (polyLap P) y = ∑ i : Fin 3, partialDeriv3 (partialDeriv3 (evalAmbient P) i) i y := by
  simp [polyLap_apply, eval_pderiv, evalAmbient]

private noncomputable def eulerPoly : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 3, (LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp (MvPolynomial.pderiv i).toLinearMap

private lemma eulerPoly_apply (P : Poly) :
    eulerPoly P = ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i P := by
  simp [eulerPoly]

private lemma euler_coeff (P : Poly) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (eulerPoly P) = (m.degree : ℝ) * MvPolynomial.coeff m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | monomial j r =>
    rw [eulerPoly_apply]
    simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← Finset.sum_smul]
    rw [← Finsupp.degree_eq_sum, MvPolynomial.coeff_smul]
    by_cases h : j = m <;> simp [h, MvPolynomial.coeff_monomial, nsmul_eq_mul]

private lemma eval_euler (P : Poly) (x : E3) :
    evalAmbient (eulerPoly P) x = ∑ i : Fin 3, x i * partialDeriv3 (evalAmbient P) i x := by
  simp [eulerPoly_apply, eval_pderiv, evalAmbient]

private noncomputable def angularPoly : Poly →ₗ[ℝ] Poly :=
  polyLap - eulerPoly.comp eulerPoly - eulerPoly

private def polyFiltration (n : ℕ) : Submodule ℝ Poly where
  carrier := {P | ∀ m : Fin 3 →₀ ℕ, n ≤ m.degree → MvPolynomial.coeff m P = 0}
  add_mem' hP hQ m hm := by simp [hP m hm, hQ m hm]
  zero_mem' := by simp
  smul_mem' c _ hP m hm := by simp [hP m hm]

private lemma polyLap_coeff (P : Poly) (m : Fin 3 →₀ ℕ) (n : ℕ)
    (hP : P ∈ polyFiltration (n + 1)) (hm : n ≤ m.degree) : MvPolynomial.coeff m (polyLap P) = 0 := by
  rw [polyLap_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    hP (m + Finsupp.single i 1 + Finsupp.single i 1)
      (by simp only [map_add, Finsupp.degree_single]; omega), zero_mul, zero_mul]

private lemma polyFiltration_step (n : ℕ) (P : Poly) (hP : P ∈ polyFiltration (n + 1)) :
    angularPoly P - (-((n : ℝ) * (n + 1))) • P ∈ polyFiltration n := by
  intro m hm
  simp only [angularPoly, LinearMap.sub_apply, LinearMap.comp_apply, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_smul, smul_eq_mul, polyLap_coeff P m n hP hm, euler_coeff]
  obtain h | h := hm.eq_or_lt
  · rw [← h]; ring
  · rw [hP m h]; ring

private lemma c2_diff {g : E3 → ℝ} (hg : ContDiffOn ℝ 2 g {0}ᶜ) {x : E3} (hx : x ≠ 0) (i : Fin 3) :
    DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (partialDeriv3 g i) x := by
  have h := hg.contDiffAt (compl_singleton_mem_nhds hx)
  exact ⟨h.differentiableAt (by norm_num), ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const _)⟩

private noncomputable def radSqPow (p : ℝ) (y : E3) : ℝ := (‖y‖^2) ^ p

private lemma radSqPow_one (q : ℝ) (x : S2) : radSqPow q x = 1 := by simp [radSqPow]

private lemma partial_radSqPow (p : ℝ) {y : E3} (hy : y ≠ 0) (i : Fin 3) :
    partialDeriv3 (radSqPow p) i y = radSqPow (p - 1) y * (2 * p * y i) := by
  unfold partialDeriv3 radSqPow
  rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)))).fderiv]
  simp [basisVec3, EuclideanSpace.inner_single_right]
  ring

private lemma radSqPow_smooth (p : ℝ) : ContDiffOn ℝ 2 (radSqPow p) {0}ᶜ := fun _ hy =>
  (((contDiffAt_norm ℝ hy).pow 2).rpow_const_of_ne
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).contDiffWithinAt

private lemma second_partial_radSqPow (p : ℝ) (x : S2) (i : Fin 3) :
    partialDeriv3 (partialDeriv3 (radSqPow p) i) i x =
      2 * p * (2 * (p - 1) * (x : E3) i ^ 2 + 1) := by
  have hx := ne_zero_of_mem_unit_sphere x
  rw [partial_congr ((eventually_ne_nhds hx).mono fun y hy => partial_radSqPow p hy i) i,
    partial_mul (g := fun y : E3 => 2 * p * y i) (c2_diff (radSqPow_smooth _) hx i).1
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.const_mul _),
    partial_coord, partial_radSqPow _ hx, radSqPow_one, radSqPow_one]
  simp [basisVec3]
  ring

private lemma second_partial_mul {F f g : E3 → ℝ} (hF : ∀ y ≠ 0, F y = f y * g y)
    (hf : ContDiffOn ℝ 2 f {0}ᶜ) (hg : ContDiffOn ℝ 2 g {0}ᶜ) {x : E3} (hx : x ≠ 0)
    (i : Fin 3) :
    partialDeriv3 (partialDeriv3 F i) i x =
      partialDeriv3 (partialDeriv3 f i) i x * g x +
        2 * partialDeriv3 f i x * partialDeriv3 g i x +
        f x * partialDeriv3 (partialDeriv3 g i) i x := by
  obtain ⟨hf1, hf2⟩ := c2_diff hf hx i
  obtain ⟨hg1, hg2⟩ := c2_diff hg hx i
  rw [partial_congr ((eventually_ne_nhds hx).mono fun y hy => (partial_congr
      ((eventually_ne_nhds hy).mono hF) i).trans
        (partial_mul (c2_diff hf hy i).1 (c2_diff hg hy i).1 i)) i,
    partial_add (hf2.fun_mul hg1) (hf1.fun_mul hg2), partial_mul hf2 hg1, partial_mul hf1 hg2]
  ring

private lemma ambient_eval_smul (c : ℝ) {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n) (y : E3) :
    evalAmbient P (c • y) = c^n * evalAmbient P y := by
  classical
  unfold evalAmbient
  rw [← P.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [MvPolynomial.eval_monomial, PiLp.smul_apply, smul_eq_mul, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support hm]
  ring

private lemma radial_eval_homogeneous {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n)
    (y : E3) (hy : y ≠ 0) :
    radialExtend (restrictSphere P) y = radSqPow (-(n : ℝ) / 2) y * evalAmbient P y := by
  rw [radialExtend, dif_neg hy, restrictSphere, ambient_eval_smul _ hP, radSqPow,
    ← Real.rpow_natCast, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast ‖y‖ 2,
    ← Real.rpow_mul (norm_nonneg y)]
  congr 2
  ring

private lemma lap_mul_radSqPow (p : ℝ) (P : Poly) {φ : S2 → ℝ}
    (hF : ∀ y ≠ 0, radialExtend φ y = radSqPow p y * evalAmbient P y) (x : S2) :
    sphereLaplacian φ x = 2 * p * (2 * p + 1) * evalAmbient P x +
      4 * p * evalAmbient (eulerPoly P) x + evalAmbient (polyLap P) x := by
  have hs : ∑ i, (x : E3) i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq]; simp
  simp only [sphereLaplacian, second_partial_mul hF (radSqPow_smooth p)
    (evalAmbient_smooth P).contDiffOn (ne_zero_of_mem_unit_sphere x), second_partial_radSqPow,
    partial_radSqPow p (ne_zero_of_mem_unit_sphere x), radSqPow_one, eval_euler, eval_polyLap,
    Fin.sum_univ_three] at hs ⊢
  linear_combination 4 * p * (p - 1) * evalAmbient P x * hs

private lemma lap_restrict_homogeneous {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n) (x : S2) :
    sphereLaplacian (restrictSphere P) x = restrictSphere (angularPoly P) x := by
  rw [lap_mul_radSqPow _ P (radial_eval_homogeneous hP) x]
  simp only [angularPoly, LinearMap.sub_apply, LinearMap.comp_apply,
    (eulerPoly_apply P).trans hP.sum_X_mul_pderiv, map_nsmul]
  simp [evalAmbient, restrictSphere]
  ring

private lemma lap_add (p q : Poly) (x : S2) :
    sphereLaplacian (restrictSphere (p + q)) x =
      sphereLaplacian (restrictSphere p) x + sphereLaplacian (restrictSphere q) x := by
  have h : radialExtend (restrictSphere (p + q)) =
      fun y => radialExtend (restrictSphere p) y + radialExtend (restrictSphere q) y := by
    ext y
    by_cases hy : y = 0 <;> simp [radialExtend, restrictSphere, evalAmbient, hy]
  simp only [sphereLaplacian, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx := ne_zero_of_mem_unit_sphere x
  have hp := radial_smooth p
  have hq := radial_smooth q
  rw [partial_congr ((eventually_ne_nhds hx).mono fun y hy =>
      partial_add (c2_diff hp hy i).1 (c2_diff hq hy i).1 i) i,
    partial_add (c2_diff hp hx i).2 (c2_diff hq hx i).2]

private lemma lap_restrict_poly (P : Poly) (x : S2) :
    sphereLaplacian (restrictSphere P) x = restrictSphere (angularPoly P) x := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a => exact lap_restrict_homogeneous (MvPolynomial.isHomogeneous_monomial _ rfl) x
  | add p q hp hq => rw [lap_add, hp, hq]; simp [restrictSphere, evalAmbient]

private lemma polynomial_lap_modes : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H1 := fun P => by
  obtain ⟨e, he, hP⟩ := eigen_decompose_filtration angularPoly polyFiltration _
    (strictAnti_nat_of_succ_lt fun n => by
      push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]).injective
    ((Submodule.eq_bot_iff _).2 fun Q h => by ext m; simpa using h m (Nat.zero_le _))
    polyFiltration_step (P.totalDegree + 1) P fun m hm =>
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt hm
  exact ⟨_, fun l => restrictSphere (e l), fun l hl => ⟨⟨e l, rfl⟩, fun x => by
    rw [lap_restrict_poly, he l hl]; simp [restrictSphere, evalAmbient, MvPolynomial.smul_eval]⟩,
    fun x => by nth_rw 1 [hP]; simp [restrictSphere, evalAmbient]⟩

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H1.polynomial_lap_modes
