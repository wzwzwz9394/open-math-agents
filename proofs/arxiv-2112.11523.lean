import OMAStatements.S_arxiv_2112_11523

/-!
下界部分改编自 Siyuan Li 的 A universal power lower bound for Hölder extension moduli
所附的 Lean 形式化，具体采用立方体和四点检验。
https://github.com/SatoriYoukai/holder-extension-power-bound/tree/1eb9e9f0afab10b5084794166bf426ef269df320/lean/Holder
这里只需要有限指标的检验，取 Hölder 指数为一。实数下确界还要求存在延拓常数，
后文用有限重叠的球及其权函数直接构造延拓。
-/

namespace ExtensionBounds
noncomputable section

section
/-! Interfaces for the finite configurations used in the proof. -/

open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Extremal (T : X →L[ℝ] E) : Prop :=
  (∀ x, ‖T x‖ ≤ ‖x‖) ∧
  ∀ D : E →L[ℝ] E, 1 < LinearMap.det D.toLinearMap →
    ∃ x : X, ‖x‖ = 1 ∧ 1 < ‖D (T x)‖

def stretch (m : ℕ) : ℝ := 1 + 1 / (64 * (m : ℝ))
def deform (V : Submodule ℝ E) (a : ℝ) : E →L[ℝ] E :=
  (1/2 : ℝ) • V.starProjection + a • (ContinuousLinearMap.id ℝ E - V.starProjection)

def Avoids (T : X →L[ℝ] E) (m : ℕ) : Prop :=
  ∀ V : Submodule ℝ E, Module.finrank ℝ V ≤ m →
    ∃ (x : X) (p q : E), ‖x‖ = 1 ∧ T x = p + q ∧
      ‖p‖ ^ 2 ≤ 1 / (16 * (m : ℝ)) ∧ 1/2 ≤ ‖q‖ ∧ q ∈ Vᗮ

def Frame (T : X →L[ℝ] E) (m : ℕ) : Prop :=
  ∃ (x : Fin m → X) (p q : Fin m → E),
    (∀ i, ‖x i‖ = 1) ∧ (∀ i, T (x i) = p i + q i) ∧
    (∀ i, ‖p i‖ ^ 2 ≤ 1 / (16 * (m : ℝ))) ∧ (∀ i, 1/2 ≤ ‖q i‖) ∧
    Pairwise (fun i j => ⟪q i, q j⟫_ℝ = 0)

def LowerFamily (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) : Prop :=
  ∃ v : Fin m → X, (∀ i, ‖v i‖ = 1) ∧ ∀ t : Fin m → ℝ,
    Real.sqrt (∑ i, t i ^ 2) / 4 ≤ ‖∑ i, t i • v i‖

abbrev Vertex (m : ℕ) := Fin m → Bool
def bit (b : Bool) : ℝ := if b then 1 else 0
def flipBit {m : ℕ} (x : Vertex m) (i : Fin m) : Vertex m := Function.update x i (!(x i))
def ham {m : ℕ} (x y : Vertex m) : ℝ := ∑ i, |bit (x i) - bit (y i)|

def BaseCube {m : ℕ} (b : Vertex m → X) : Prop :=
  (∀ x i, ‖b x - b (flipBit x i)‖ ≤ 1) ∧
  ∀ x y, Real.sqrt (ham x y) / 4 ≤ ‖b x - b y‖

def radius (m : ℕ) : ℝ := (m : ℝ) ^ (1/4 : ℝ)

def FiniteTest (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (θ K : ℝ) : Prop :=
  ∀ (ι Z : Type) [Fintype ι] [Nonempty ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (a : ι → X) (f : ι → Z) (C : ℝ), 0 ≤ C →
    (∀ i j, ‖f i - f j‖ ≤ C * ‖a i - a j‖ ^ θ) →
    ∃ F : X → Z, (∀ i, F (a i) = f i) ∧ ∀ x y, ‖F x - F y‖ ≤ K * C * ‖x - y‖ ^ θ

end

section
/-- Maximize the signed determinant in coordinates fixed by an isomorphism.
A positive multiple of that isomorphism has positive determinant even in dimension zero. -/
theorem exists_extremal (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (he : Module.finrank ℝ X = Module.finrank ℝ E) :
    ∃ T : X →L[ℝ] E, Extremal T := by
  let e : X ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq he
  let S : X →L[ℝ] E := e.toContinuousLinearMap
  let B : E →L[ℝ] X := e.symm.toContinuousLinearMap
  let f : (X →L[ℝ] E) → ℝ := fun A => (A.comp B).det
  have hcomp : Continuous (fun A : X →L[ℝ] E => A.comp B) :=
    (continuous_id : Continuous (fun A : X →L[ℝ] E => A)).clm_comp_const B
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp hcomp
  let c : ℝ := (1 + ‖S‖)⁻¹
  have hden : 0 < 1 + ‖S‖ := by positivity
  have hc : 0 < c := inv_pos.mpr hden
  have hmem : c • S ∈ Metric.closedBall (0 : X →L[ℝ] E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    exact (inv_mul_le_one₀ hden).mpr (le_add_of_nonneg_left zero_le_one)
  have htest : 0 < f (c • S) := by
    have hcoord : ((c • S).comp B).toLinearMap = c • (LinearMap.id : E →ₗ[ℝ] E) := by
      ext y
      change c • e (e.symm y) = c • y
      rw [e.apply_symm_apply]
    change 0 < LinearMap.det ((c • S).comp B).toLinearMap
    rw [hcoord, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hc _
  obtain ⟨T, hT, hmax⟩ := (isCompact_closedBall (0 : X →L[ℝ] E) 1).exists_isMaxOn
    ⟨c • S, hmem⟩ hf.continuousOn
  have hpos : 0 < f T := htest.trans_le (hmax hmem)
  refine ⟨T, ?_, ?_⟩
  · intro x
    rw [Metric.mem_closedBall, dist_zero_right] at hT
    simpa only [one_mul] using T.le_of_opNorm_le hT x
  · intro D hD
    by_contra! h
    have hDT : D.comp T ∈ Metric.closedBall (0 : X →L[ℝ] E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one h
    have hle : f (D.comp T) ≤ f T := hmax hDT
    apply hle.not_gt
    calc
      f T = 1 * f T := (one_mul _).symm
      _ < LinearMap.det D.toLinearMap * f T := mul_lt_mul_of_pos_right hD hpos
      _ = f (D.comp T) := (LinearMap.det_comp D.toLinearMap (T.comp B).toLinearMap).symm

end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the splitting into `V` and its orthogonal complement the deformation is scalar
on each factor. This computation also covers a zero-dimensional factor and `a = 0`. -/
theorem det_deform (V : Submodule ℝ E) (a : ℝ) :
    LinearMap.det (deform V a).toLinearMap =
      (1/2 : ℝ) ^ Module.finrank ℝ V * a ^ (Module.finrank ℝ E - Module.finrank ℝ V) := by
  let e := V.prodEquivOfIsCompl _ V.isCompl_orthogonal
  have h : e.symm.toLinearMap ∘ₗ (deform V a).toLinearMap ∘ₗ e.symm.symm.toLinearMap =
      LinearMap.prodMap ((1/2 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V))
        (a • (LinearMap.id : Vᗮ →ₗ[ℝ] Vᗮ)) := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change e.symm (deform V a ((x : E) + (y : E))) = ((1/2 : ℝ) • x, a • y)
    apply e.symm_apply_eq.mpr
    have hy : V.starProjection (y : E) = 0 := V.starProjection_apply_eq_zero_iff.mpr y.property
    change (1/2 : ℝ) • V.starProjection ((x : E) + (y : E)) +
        a • ((x : E) + (y : E) - V.starProjection ((x : E) + (y : E))) =
      (1/2 : ℝ) • (x : E) + a • (y : E)
    rw [map_add, Submodule.starProjection_mem_subspace_eq_self, hy, add_zero, add_sub_cancel_left]
  rw [← LinearMap.det_conj _ e.symm, h, LinearMap.det_prodMap, ← V.finrank_add_finrank_orthogonal,
    Nat.add_sub_cancel_left]
  simp only [LinearMap.det_smul, LinearMap.det_id, mul_one]

end

section
theorem det_gain {n m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m) (hn : 256 * m ^ 2 ≤ n) :
    1 < (1/2 : ℝ) ^ d * stretch m ^ (n - d) := by
  have hmp : 0 < m := hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hmp
  have ha : 1 ≤ stretch m := by
    unfold stretch
    exact le_add_of_nonneg_right (by positivity)
  have he : (128 * m) * m ≤ n - d := by
    apply Nat.le_sub_of_add_le
    apply le_trans _ hn
    nlinarith
  have hbase : (3 : ℝ) ≤ stretch m ^ (128 * m) := by
    have hx : -2 ≤ 1 / (64 * (m : ℝ)) := by linarith [show 0 < 1 / (64 * (m : ℝ)) by positivity]
    refine le_trans ?_ (one_add_mul_le_pow hx (128 * m))
    push_cast
    apply le_of_eq
    field_simp
    ring
  have hpow : (3 : ℝ) ^ m ≤ stretch m ^ (n - d) := by
    calc
      _ ≤ (stretch m ^ (128 * m)) ^ m := pow_le_pow_left₀ (by norm_num) hbase _
      _ = stretch m ^ (128 * m * m) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ ha he
  calc
    1 < ((1/2 : ℝ) * 3) ^ m := one_lt_pow₀ (by norm_num) hmp.ne'
    _ = (1/2 : ℝ) ^ m * 3 ^ m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) hpow
      (by positivity) (by positivity)

end

section
/-! A large determinant deformation forces a unit vector away from a given subspace. -/

open scoped RealInnerProductSpace

private lemma avoid_bounds {m : ℕ} (hm : 1 ≤ m) {p q : ℝ} (hq : 0 ≤ q)
    (hs : p ^ 2 + q ^ 2 ≤ 1)
    (hd : 1 < (1/2 : ℝ) ^ 2 * p ^ 2 + stretch m ^ 2 * q ^ 2) :
    p ^ 2 ≤ 1 / (16 * (m : ℝ)) ∧ 1/2 ≤ q := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm'
  let d : ℝ := 1 / (64 * (m : ℝ))
  have h0 : 0 ≤ d := by unfold d; positivity
  have h1 : d ≤ 1 / 64 := by
    unfold d
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hm'])
  have h2 : d ^ 2 ≤ d := by
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left
      (show d ≤ 1 by linarith only [h1]) h0
  have hq1 : q ^ 2 ≤ 1 := by linarith only [hs, sq_nonneg p]
  have he : (2 * d + d ^ 2) * q ^ 2 ≤ 3 * d := by
    calc
      _ ≤ (2 * d + d ^ 2) * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ ≤ _ := by linarith only [h2]
  change 1 < (1/2 : ℝ) ^ 2 * p ^ 2 + (1 + d) ^ 2 * q ^ 2 at hd
  constructor
  · have heq : 1 / (16 * (m : ℝ)) = 4 * d := by
      unfold d
      field_simp
      norm_num
    rw [heq]
    linarith only [hd, he, hs]
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hq).mp
    linarith only [hd, he, hs, h1]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma avoid_pyth {V : Submodule ℝ E} {p q : E} (hp : p ∈ V) (hq : q ∈ Vᗮ) :
    ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_right_of_mem_orthogonal hp hq)

theorem avoids_of_extremal {m : ℕ} (hm : 1 ≤ m) {T : X →L[ℝ] E} (hT : Extremal T)
    (hD : ∀ V : Submodule ℝ E, Module.finrank ℝ V ≤ m →
      1 < LinearMap.det (deform V (stretch m)).toLinearMap) : Avoids T m := by
  intro V hV
  obtain ⟨x, hx, hDx⟩ := hT.2 (deform V (stretch m)) (hD V hV)
  let p := V.starProjection (T x)
  let q := T x - p
  have hp : p ∈ V := V.starProjection_apply_mem (T x)
  have hq : q ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal (K := V) (T x)
  have hsplit : T x = p + q := by unfold q; abel
  have hs : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ 1 := by
    rw [← avoid_pyth hp hq, ← hsplit]
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg (T x)) zero_le_one).mpr ((hT.1 x).trans hx.le)
  have hd := (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mpr hDx
  change (1 : ℝ) ^ 2 < ‖(1/2 : ℝ) • p + stretch m • q‖ ^ 2 at hd
  rw [one_pow, avoid_pyth (V.smul_mem (1/2 : ℝ) hp) (Vᗮ.smul_mem (stretch m) hq),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at hd
  obtain ⟨hp', hq'⟩ := avoid_bounds hm (norm_nonneg q) hs hd
  exact ⟨x, p, q, hx, hsplit, hp', hq', hq⟩

end

section
/-! Greedy selection of a frame by avoiding the span of earlier remainders. -/

open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tolerance is fixed by the final length `m`, even at intermediate stages. -/
private theorem partial_frame_of_avoids {m : ℕ} {T : X →L[ℝ] E} (hT : Avoids T m)
    (n : ℕ) (hn : n ≤ m) :
    ∃ (x : Fin n → X) (p q : Fin n → E),
      (∀ i, ‖x i‖ = 1) ∧ (∀ i, T (x i) = p i + q i) ∧
      (∀ i, ‖p i‖ ^ 2 ≤ 1 / (16 * (m : ℝ))) ∧ (∀ i, 1/2 ≤ ‖q i‖) ∧
      Pairwise (fun i j => ⟪q i, q j⟫_ℝ = 0) := by
  induction n with
  | zero =>
    refine ⟨0, 0, 0, ?_⟩
    simp
  | succ n ih =>
    have hn' : n ≤ m := (Nat.le_succ n).trans hn
    obtain ⟨x, p, q, hx, hdec, hp, hq, horth⟩ := ih hn'
    let V := Submodule.span ℝ (Set.range q)
    have hdim : Module.finrank ℝ V ≤ n := by
      simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ℝ) q)
    obtain ⟨a, b, c, ha, habc, hb, hc, hperp⟩ := hT V (hdim.trans hn')
    have hmem (i : Fin n) : q i ∈ V := Submodule.subset_span (Set.mem_range_self i)
    refine ⟨Fin.cons a x, Fin.cons b p, Fin.cons c q, ?_⟩
    simp only [Fin.forall_fin_succ, pairwise_fin_succ_iff, Fin.cons_zero, Fin.cons_succ]
    exact ⟨⟨ha, hx⟩, ⟨habc, hdec⟩, ⟨hb, hp⟩, ⟨hc, hq⟩,
      fun i => Submodule.inner_right_of_mem_orthogonal (hmem i) hperp,
      fun i => Submodule.inner_left_of_mem_orthogonal (hmem i) hperp, horth⟩

theorem frame_of_avoids {m : ℕ} {T : X →L[ℝ] E} (hT : Avoids T m) : Frame T m :=
  partial_frame_of_avoids hT m le_rfl

end

section
/-! Lower Euclidean estimate from an almost orthogonal family of images. -/

open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma frame_error {m : ℕ} (hm : 1 ≤ m) (p : Fin m → E)
    (hp : ∀ i, ‖p i‖ ^ 2 ≤ 1 / (16 * (m : ℝ))) (t : Fin m → ℝ) :
    ‖∑ i, t i • p i‖ ≤ Real.sqrt (∑ i, t i ^ 2) / 4 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hsmall : Real.sqrt (∑ i, ‖p i‖ ^ 2) ≤ 1 / 4 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr
    calc
      _ ≤ ∑ _i : Fin m, 1 / (16 * (m : ℝ)) := Finset.sum_le_sum fun i _ => hp i
      _ = (1 / 4 : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  calc
    _ ≤ ∑ i, ‖t i • p i‖ := norm_sum_le _ _
    _ = ∑ i, |t i| * ‖p i‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, t i ^ 2) * Real.sqrt (∑ i, ‖p i‖ ^ 2) := by
      simpa only [sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |t i|) (fun i => ‖p i‖)
    _ ≤ Real.sqrt (∑ i, t i ^ 2) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma frame_orthogonal {m : ℕ} (q : Fin m → E)
    (hq : ∀ i, 1/2 ≤ ‖q i‖) (ho : Pairwise (fun i j => ⟪q i, q j⟫_ℝ = 0))
    (t : Fin m → ℝ) :
    Real.sqrt (∑ i, t i ^ 2) / 2 ≤ ‖∑ i, t i • q i‖ := by
  have hpyth : ‖∑ i, t i • q i‖ ^ 2 = ∑ i, t i ^ 2 * ‖q i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, ho hji.symm, mul_zero, mul_zero]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [mul_pow, hpyth, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 1 ≤ ‖q i‖ ^ 2 * 2 ^ 2 := by nlinarith [hq i]
  simpa only [← mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hi (sq_nonneg (t i))

theorem lower_of_frame {m : ℕ} (hm : 1 ≤ m) {T : X →L[ℝ] E}
    (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (hT : Frame T m) : LowerFamily X m := by
  obtain ⟨x, p, q, hx, hTx, hp, hq, ho⟩ := hT
  refine ⟨x, hx, fun t => ?_⟩
  have h := hc (∑ i, t i • x i)
  simp only [map_sum, map_smul, hTx, smul_add, Finset.sum_add_distrib] at h
  have htri := norm_le_add_norm_add' (∑ i, t i • p i) (∑ i, t i • q i)
  linarith only [h, htri, frame_error hm p hp t, frame_orthogonal q hq ho t]

end

section
/-! The Boolean cube associated to a family of unit vectors with a lower ℓ₂ estimate. -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem cube_of_lower {m : ℕ} (h : LowerFamily X m) : ∃ b : Vertex m → X, BaseCube b := by
  obtain ⟨v, hv, hlower⟩ := h
  let b : Vertex m → X := fun x => ∑ i, bit (x i) • v i
  have cubeDiff (x y : Vertex m) : b x - b y = ∑ i, (bit (x i) - bit (y i)) • v i := by
    simp only [b, sub_smul, Finset.sum_sub_distrib]
  refine ⟨b, ?_, ?_⟩
  · intro x i
    have edgeSum : (∑ j, (bit (x j) - bit (flipBit x i j)) • v j) =
        (bit (x i) - bit (flipBit x i i)) • v i := by
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
      intro j _ hji
      simp [flipBit, Function.update_of_ne hji]
    rw [cubeDiff, edgeSum, norm_smul, Real.norm_eq_abs, hv i, mul_one]
    cases hx : x i <;> norm_num [flipBit, bit, hx]
  · intro x y
    have hamEq : ham x y = ∑ i, (bit (x i) - bit (y i)) ^ 2 := by
      unfold ham
      refine Finset.sum_congr rfl ?_
      intro i _
      cases hx : x i <;> cases hy : y i <;> norm_num [bit, hx, hy]
    rw [hamEq, cubeDiff]
    exact hlower _

end

section
/-! Separating the leaves by perturbing one point at a time. -/

open MeasureTheory Metric
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The ball of candidate perturbations has more volume than all the forbidden
balls combined. We may include even the vertices not yet processed. -/
private theorem avoid_leaves [FiniteDimensional ℝ X] {m : ℕ}
    (hn : m < Module.finrank ℝ X) (a : Vertex m → X) (z : X) {r : ℝ} (hr : 0 < r) :
    ∃ w : X, ‖w - z‖ ≤ r ∧ ∀ i, r / 2 ≤ ‖w - a i‖ := by
  borelize X
  let μ : Measure X := Measure.addHaar
  have hnc : ¬ ball z r ⊆ ⋃ i, ball (a i) (r / 2) := by
    intro hcov
    have hvol : ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ X) * μ (ball 0 (r / 2)) ≤
        (Fintype.card (Vertex m) : ℝ≥0∞) * μ (ball 0 (r / 2)) := by
      calc
        _ = μ (ball z r) := by
          rw [← μ.addHaar_ball_mul_of_pos z (by norm_num : (0 : ℝ) < 2) (r / 2),
            show 2 * (r / 2) = r by ring]
        _ ≤ μ (⋃ i, ball (a i) (r / 2)) := measure_mono hcov
        _ ≤ ∑ i, μ (ball (a i) (r / 2)) :=
          measure_iUnion_fintype_le μ (fun i => ball (a i) (r / 2))
        _ = _ := by
          simp only [μ.addHaar_ball_center _ (r / 2), Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
    have hsmall := (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos μ (0 : X) (half_pos hr)).ne' measure_ball_ne_top).mp hvol
    apply (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hn).not_ge
    simpa [Vertex, Fintype.card_fun] using ENNReal.ofReal_le_natCast.mp hsmall
  obtain ⟨w, hw, hout⟩ := Set.not_subset.mp hnc
  refine ⟨w, ?_, ?_⟩
  · simpa only [dist_eq_norm] using (mem_ball.mp hw).le
  · intro i
    apply le_of_not_gt
    intro hi
    apply hout
    exact Set.mem_iUnion.mpr ⟨i, mem_ball.mpr (by rwa [dist_eq_norm])⟩

/-- Perturb any configuration on the Boolean cube to separate its vertices. -/
theorem pack_leaves [FiniteDimensional ℝ X] {m : ℕ} (hn : m < Module.finrank ℝ X)
    (b : Vertex m → X) {r : ℝ} (hr : 0 < r) :
    ∃ a : Vertex m → X, (∀ x, ‖a x - b x‖ ≤ r) ∧
      ∀ x y, x ≠ y → r / 2 ≤ ‖a x - a y‖ := by
  classical
  have step (s : Finset (Vertex m)) :
      ∃ a : Vertex m → X, (∀ x, ‖a x - b x‖ ≤ r) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r / 2 ≤ ‖a x - a y‖ := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨b, fun x => by simpa using hr.le, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, ha, sep⟩ := ih
      obtain ⟨w, hw, far⟩ := avoid_leaves hn a (b i) hr
      refine ⟨Function.update a i w, ?_, ?_⟩
      · intro x
        by_cases hxi : x = i
        · subst x
          rw [Function.update_self]
          exact hw
        · rw [Function.update_of_ne hxi]
          exact ha x
      · intro x hx y hy hxy
        by_cases hxi : x = i
        · subst x
          rw [Function.update_self, Function.update_of_ne hxy.symm]
          exact far y
        rw [Function.update_of_ne hxi]
        by_cases hyi : y = i
        · subst y
          rw [Function.update_self, norm_sub_rev]
          exact far x
        rw [Function.update_of_ne hyi]
        exact sep x ((Finset.mem_insert.mp hx).resolve_left hxi) y
          ((Finset.mem_insert.mp hy).resolve_left hyi) hxy
  obtain ⟨a, ha, sep⟩ := step Finset.univ
  exact ⟨a, ha, fun x y => sep x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

end

section
/-! Estimates on the separated perturbation of a Boolean cube. -/

variable {X : Type} [NormedAddCommGroup X]

private lemma leaf_bit_le (s t : Bool) : |bit s - bit t| ≤ 1 := by
  cases s <;> cases t <;> norm_num [bit]

private lemma leaf_scale {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ1 : θ ≤ 1)
    (x y : Vertex m) :
    ((radius m ^ θ) ^ 2 / (m : ℝ)) * ham x y ≤ Real.sqrt (ham x y) ^ θ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hh : 0 ≤ ham x y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmax : ham x y ≤ (m : ℝ) := by
    calc
      ham x y ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => leaf_bit_le (x i) (y i)
      _ = (m : ℝ) := by simp
  have hratio := div_nonneg hh hm'.le
  have hrad : (radius m ^ θ) ^ 2 = (m : ℝ) ^ (θ / 2) := by
    unfold radius
    rw [← Real.rpow_mul hm'.le, ← Real.rpow_mul_natCast hm'.le _ 2]
    push_cast
    ring_nf
  calc
    ((radius m ^ θ) ^ 2 / (m : ℝ)) * ham x y =
        (m : ℝ) ^ (θ / 2) * (ham x y / (m : ℝ)) := by rw [hrad]; ring
    _ ≤ (m : ℝ) ^ (θ / 2) * (ham x y / (m : ℝ)) ^ (θ / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one hratio ((div_le_one hm').2 hmax) (by linarith))
        (Real.rpow_nonneg hm'.le _)
    _ = ham x y ^ (θ / 2) := by
      rw [← Real.mul_rpow hm'.le hratio, mul_div_cancel₀ _ hm'.ne']
    _ = Real.sqrt (ham x y) ^ θ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh, show (1 / 2 : ℝ) * θ = θ / 2 by ring]

private lemma leaf_rpow {θ s d : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (h : s ≤ 20 * d) : s ^ θ ≤ 20 * d ^ θ := by
  calc
    s ^ θ ≤ (20 * d) ^ θ := Real.rpow_le_rpow hs h hθ.le
    _ = (20 : ℝ) ^ θ * d ^ θ := Real.mul_rpow (by norm_num) hd
    _ ≤ 20 * d ^ θ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hθ1) (Real.rpow_nonneg hd _)

theorem leaf_bound {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {b a : Vertex m → X} (hb : BaseCube b) (ha : ∀ x, ‖a x - b x‖ ≤ radius m)
    (hs : ∀ x y, x ≠ y → radius m / 2 ≤ ‖a x - a y‖) :
    (∀ x y, ((radius m ^ θ) ^ 2 / (m : ℝ)) * ham x y ≤ 20 * ‖a x - a y‖ ^ θ) ∧
    ∀ x y i, radius m ^ θ * |bit (x i) - bit (y i)| ≤ 20 * ‖a x - a y‖ ^ θ := by
  constructor
  · intro x y
    refine (leaf_scale hm hθ1 x y).trans
      (leaf_rpow hθ hθ1 (Real.sqrt_nonneg _) (norm_nonneg _) ?_)
    by_cases hxy : x = y
    · subst y
      simp [ham]
    have h₁ := dist_triangle (b x) (a x) (b y)
    have h₂ := dist_triangle (a x) (a y) (b y)
    simp only [dist_eq_norm] at h₁ h₂
    rw [norm_sub_rev (b x) (a x)] at h₁
    linarith only [hb.2 x y, h₁, h₂, ha x, ha y, hs x y hxy]
  · intro x y i
    by_cases hxy : x = y
    · subst y
      simp [Real.zero_rpow hθ.ne']
    have hr : 0 ≤ radius m := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      radius m ^ θ * |bit (x i) - bit (y i)| ≤ radius m ^ θ :=
        mul_le_of_le_one_right (Real.rpow_nonneg hr _) (leaf_bit_le _ _)
      _ ≤ 20 * ‖a x - a y‖ ^ θ :=
        leaf_rpow hθ hθ1 hr (norm_nonneg _) (by linarith only [hs x y hxy, hr])

end

section
/-! A mixed norm realized on a finite-dimensional subspace of ℓ¹ × ℓ∞. -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def mixedMap (m : ℕ) (A B : ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (PiLp 1 (fun _ : Fin m => ℝ) × (Fin m → ℝ)) :=
  (A • (WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap).prod
    (B • (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))

private theorem mixedMap_le {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (z : Fin m → ℝ) (r : ℝ) :
    ‖mixedMap m A B z‖ ≤ r ↔
      A * (∑ i, |z i|) ≤ r ∧ ∀ i, B * |z i| ≤ r := by
  change max ‖A • (WithLp.toLp 1 z : PiLp 1 (fun _ : Fin m => ℝ))‖ ‖B • z‖ ≤ r ↔ _
  rw [max_le_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hA, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]
  have coord (i : Fin m) : ‖(B • z) i‖ = B * |z i| := by
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hB]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun i => (coord i).symm.le.trans ((norm_le_pi_norm (B • z) i).trans h')⟩
  · rintro ⟨h, h'⟩
    have hr : 0 ≤ r := le_trans (by positivity) h
    exact ⟨h, (pi_norm_le_iff_of_nonneg hr).mpr (fun i => (coord i).le.trans (h' i))⟩

/-- Using the range as target forces both bounds to hold for the same extension. -/
theorem mixed_extension {m : ℕ} {θ K : ℝ} (ht : FiniteTest X θ K) (a : Vertex m → X)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (h1 : ∀ x y, A * ham x y ≤ C * ‖a x - a y‖ ^ θ)
    (h2 : ∀ x y i, B * |bit (x i) - bit (y i)| ≤ C * ‖a x - a y‖ ^ θ) :
    ∃ F : X → Fin m → ℝ, (∀ x i, F (a x) i = bit (x i)) ∧
      (∀ x y, A * (∑ i, |F x i - F y i|) ≤ K * C * ‖x - y‖ ^ θ) ∧
      ∀ x y i, B * |F x i - F y i| ≤ K * C * ‖x - y‖ ^ θ := by
  let J := mixedMap m A B
  have hinj : Function.Injective J := by
    intro v w hvw
    apply smul_right_injective (Fin m → ℝ) hB.ne'
    exact congrArg Prod.snd hvw
  let e := LinearEquiv.ofInjective J hinj
  let : CompleteSpace (LinearMap.range J) := FiniteDimensional.complete ℝ _
  have estimate (v w : Fin m → ℝ) (r : ℝ) :
      ‖e v - e w‖ ≤ r ↔ A * (∑ i, |v i - w i|) ≤ r ∧ ∀ i, B * |v i - w i| ≤ r := by
    rw [← map_sub]
    exact mixedMap_le hA hB (v - w) r
  let b (x : Vertex m) : Fin m → ℝ := fun i => bit (x i)
  obtain ⟨G, hG, hdist⟩ := ht (Vertex m) (LinearMap.range J) a (fun x => e (b x)) C hC
    (fun x y => (estimate (b x) (b y) _).mpr ⟨h1 x y, h2 x y⟩)
  let F (x : X) := e.symm (G x)
  have bounds (x y : X) := (estimate (F x) (F y) (K * C * ‖x - y‖ ^ θ)).mp (by
    simpa only [F, e.apply_symm_apply] using hdist x y)
  refine ⟨F, ?_, fun x y => (bounds x y).1, fun x y => (bounds x y).2⟩
  intro x i
  change e.symm (G (a x)) i = b x i
  rw [hG, e.symm_apply_apply]

end

section
/-- A common bound on the normalized vertex errors and coordinate edge increments is at least one third. -/
theorem average_bound {m : ℕ} (hm : 1 ≤ m) (g : Vertex m → Fin m → ℝ) {L : ℝ}
    (hnode : ∀ x, (∑ i, |g x i - bit (x i)|) ≤ L * (m : ℝ))
    (hedge : ∀ x i, |g x i - g (flipBit x i) i| ≤ L) : 1 ≤ 3 * L := by
  classical
  let err (x : Vertex m) (i : Fin m) : ℝ := |g x i - bit (x i)|
  let N : ℝ := Fintype.card (Vertex m)
  let S : ℝ := ∑ i : Fin m, ∑ x : Vertex m, err x i
  have hflip (i : Fin m) : Function.Involutive (fun x : Vertex m => flipBit x i) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp [flipBit]
    · simp [flipBit, h]
  have hsum_flip (i : Fin m) :
      (∑ x : Vertex m, err (flipBit x i) i) = ∑ x : Vertex m, err x i :=
    (hflip i).bijective.sum_comp (fun x => err x i)
  have hpoint (x : Vertex m) (i : Fin m) :
      1 ≤ err x i + err (flipBit x i) i + L := by
    let a := bit (x i)
    let b := bit (flipBit x i i)
    let c := g x i
    let d := g (flipBit x i) i
    have hab : |a - b| = 1 := by
      dsimp only [a, b]
      rw [show flipBit x i i = !(x i) by simp [flipBit]]
      cases h : x i <;> norm_num [bit, h]
    have hcd : |c - d| ≤ L := hedge x i
    change 1 ≤ |c - a| + |d - b| + L
    calc
      1 = |a - b| := hab.symm
      _ = |((a - c) + (d - b)) + (c - d)| := congrArg abs (by ring)
      _ ≤ |(a - c) + (d - b)| + |c - d| := abs_add_le _ _
      _ ≤ (|a - c| + |d - b|) + L := add_le_add (abs_add_le _ _) hcd
      _ = _ := by rw [abs_sub_comm a c]
  have hcoord (i : Fin m) :
      N ≤ (∑ x : Vertex m, err x i) + (∑ x : Vertex m, err x i) + N * L := by
    calc
      N = ∑ _ : Vertex m, (1 : ℝ) := by
        simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ ≤ ∑ x : Vertex m, (err x i + err (flipBit x i) i + L) :=
        Finset.sum_le_sum fun x _ => hpoint x i
      _ = _ := by
        simp only [Finset.sum_add_distrib, hsum_flip i, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, N]
  have htotal : (m : ℝ) * N ≤ S + S + (m : ℝ) * (N * L) := by
    simpa only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hcoord i)
  have hS : S ≤ N * (L * (m : ℝ)) := by
    calc
      S = ∑ x : Vertex m, ∑ i : Fin m, err x i := by
        dsimp only [S]
        exact Finset.sum_comm
      _ ≤ ∑ _ : Vertex m, L * (m : ℝ) := Finset.sum_le_sum fun x _ => hnode x
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hN_pos : 0 < N := by
    change (0 : ℝ) < (Fintype.card (Vertex m) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := Vertex m))
  apply le_of_mul_le_mul_left _ (mul_pos hm_pos hN_pos)
  calc
    (m : ℝ) * N * 1 = (m : ℝ) * N := mul_one _
    _ ≤ S + S + (m : ℝ) * (N * L) := htotal
    _ ≤ N * (L * (m : ℝ)) + N * (L * (m : ℝ)) + (m : ℝ) * (N * L) :=
      add_le_add (add_le_add hS hS) le_rfl
    _ = (m : ℝ) * N * (3 * L) := by ring

end

section
/-- Choose the largest admissible cube dimension, using the trivial bound
when this dimension is zero. The rounding error costs at most a factor of three. -/
theorem power_bound {n : ℕ} {θ K : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 1 ≤ K)
    (hlarge : ∀ m : ℕ, 1 ≤ m → 256 * m ^ 2 ≤ n → radius m ^ θ ≤ 60 * K) :
    (n : ℝ) ^ (θ / 8) ≤ 192 * K := by
  let m := ⌊Real.sqrt (n : ℝ) / 16⌋₊
  let p := max 1 m
  have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_left 1 m)
  have hmp : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_right 1 m)
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have htest : radius p ^ θ ≤ 60 * K := by
    by_cases hm : 1 ≤ m
    · have hf : (m : ℝ) ≤ Real.sqrt (n : ℝ) / 16 := Nat.floor_le (by positivity)
      have hd : 16 * (m : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hd 2
      have hdim : 256 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hsq, hs]
      rw [show p = m from max_eq_right hm]
      exact hlarge m hm (by exact_mod_cast hdim)
    · rw [show p = 1 from max_eq_left (lt_of_not_ge hm).le]
      simp only [radius, Nat.cast_one, Real.one_rpow]
      linarith
  have hdim : (n : ℝ) ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 2 := by
    have hf : Real.sqrt (n : ℝ) / 16 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd : Real.sqrt (n : ℝ) ≤ 81 * (p : ℝ) := by linarith only [hf, hp, hmp]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
    linarith only [hsq, hs]
  have hthree : ((3 : ℝ) ^ 8) ^ (θ / 8) = (3 : ℝ) ^ θ := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3) 8]
    congr 1
    ring
  have hrad : ((p : ℝ) ^ 2) ^ (θ / 8) = radius p ^ θ := by
    have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    rw [← Real.rpow_natCast_mul hp0 2, radius, ← Real.rpow_mul hp0]
    congr 1
    ring
  calc
    (n : ℝ) ^ (θ / 8) ≤ ((3 : ℝ) ^ 8 * (p : ℝ) ^ 2) ^ (θ / 8) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hdim (by positivity)
    _ = (3 : ℝ) ^ θ * radius p ^ θ := by
      rw [Real.mul_rpow (by positivity) (by positivity), hthree, hrad]
    _ ≤ 3 * (60 * K) :=
      mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) hθ1) htest
        (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) (by norm_num)
    _ ≤ 192 * K := by linarith

end

section
/-! A four-point obstruction on the unit sphere. -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem four_double {x : X} (hx : ‖x‖ = 1) : ‖x + x‖ = 2 := by
  rw [← two_smul ℝ x, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- Equal diagonals on the unit sphere, exchanged with their bisectors if necessary. -/
private theorem four_pair (hd : 2 ≤ Module.finrank ℝ X) :
    ∃ x y : X, ∃ d : ℝ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = d ∧ ‖x - y‖ = d ∧ 2 ≤ d ^ 2 := by
  have hr : 1 < Module.rank ℝ X := Module.one_lt_rank_of_one_lt_finrank hd
  have hs := isConnected_sphere hr (0 : X) (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨x, hx⟩ := hs.nonempty
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx' : -x ∈ Metric.sphere (0 : X) 1 := mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hnx])
  obtain ⟨y, hy, he⟩ := hs.isPreconnected.intermediate_value₂ hx' hx
    (f := fun z => ‖x + z‖) (g := fun z => ‖x - z‖)
    (by fun_prop) (by fun_prop) (by simp) (by simp)
  have hny : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  let d := ‖x + y‖
  have ha : ‖x + y‖ = d := rfl
  have hb : ‖x - y‖ = d := he.symm
  by_cases heq : 2 ≤ d ^ 2
  · exact ⟨x, y, d, hnx, hny, ha, hb, heq⟩
  have hsum : x + y + (x - y) = x + x := by abel
  have hdiff : x + y - (x - y) = y + y := by abel
  have htri := norm_add_le (x + y) (x - y)
  rw [hsum, four_double hnx, ha, hb] at htri
  have hdpos : 0 < d := by linarith
  have hinv : ‖d⁻¹‖ = d⁻¹ := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨d⁻¹ • (x + y), d⁻¹ • (x - y), d⁻¹ * 2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, hinv, ha, inv_mul_cancel₀ hdpos.ne']
  · rw [norm_smul, hinv, hb, inv_mul_cancel₀ hdpos.ne']
  · rw [← smul_add, hsum, norm_smul, hinv, four_double hnx]
  · rw [← smul_sub, hdiff, norm_smul, hinv, four_double hny]
  · rw [inv_mul_eq_div, div_pow, le_div_iff₀ (by positivity)]
    linarith

private theorem four_power {θ a c : ℝ} (hθ : 2/3 ≤ θ) (ha : 1 ≤ a)
    (hc : c ^ 3 ≤ a ^ 2) : c ≤ a ^ θ := by
  have ha0 : 0 ≤ a := by linarith
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Real.rpow_nonneg ha0 _)
  rw [← Real.rpow_mul_natCast ha0]
  refine hc.trans ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le ha (by push_cast; linarith)

omit [NormedSpace ℝ X] in
private theorem four_row {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1) (x y z : X) :
    |‖x - y‖ ^ θ - ‖x - z‖ ^ θ| ≤ ‖y - z‖ ^ θ := by
  have tri (u v : X) : ‖x - u‖ ^ θ ≤ ‖x - v‖ ^ θ + ‖v - u‖ ^ θ := by
    have H : ‖x - u‖ ≤ ‖x - v‖ + ‖v - u‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - v) (v - u)
    exact (Real.rpow_le_rpow (norm_nonneg _) H hθ).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hθ h1)
  have h := tri y z
  rw [norm_sub_rev z y] at h
  exact abs_le.mpr ⟨by linarith [tri z y], by linarith⟩

private theorem four_test {θ K m : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1)
    (ht : FiniteTest X θ K) (a : Fin 4 → X) (ha : ∀ i, ‖a i‖ = 1)
    (hm : ∀ j, (∑ i, ‖a i - a j‖ ^ θ) = 4 * m) : m ≤ K := by
  let Z : Submodule ℝ (Fin 4 → ℝ) :=
    { carrier := {z | ∑ i, z i = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change ∑ i, x i = 0 at hx
        change ∑ i, y i = 0 at hy
        change ∑ i, (x + y) i = 0
        simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
      smul_mem' := by
        intro c x hx
        change ∑ i, x i = 0 at hx
        change ∑ i, (c • x) i = 0
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero] }
  let : CompleteSpace Z := FiniteDimensional.complete ℝ _
  let f (j : Fin 4) : Z := ⟨fun i => ‖a i - a j‖ ^ θ - m, by
    change ∑ i, (‖a i - a j‖ ^ θ - m) = 0
    simp [Finset.sum_sub_distrib, hm]⟩
  have hmod (j k : Fin 4) : ‖f j - f k‖ ≤ 1 * ‖a j - a k‖ ^ θ := by
    rw [one_mul]
    change ‖(f j).val - (f k).val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).mpr
    intro i
    change ‖(‖a i - a j‖ ^ θ - m) - (‖a i - a k‖ ^ θ - m)‖ ≤ _
    rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]
    exact four_row hθ.le h1 _ _ _
  obtain ⟨F, hF, hdist⟩ := ht (Fin 4) Z a f 1 zero_le_one hmod
  have ub (i : Fin 4) : (F 0).val i ≤ K - m := by
    have h := hdist 0 (a i)
    rw [hF, zero_sub, norm_neg, ha, Real.one_rpow, mul_one, mul_one] at h
    have hi := (norm_le_pi_norm ((F 0).val - (f i).val) i).trans h
    change ‖(F 0).val i - (‖a i - a i‖ ^ θ - m)‖ ≤ K at hi
    rw [Real.norm_eq_abs, sub_self, norm_zero, Real.zero_rpow hθ.ne'] at hi
    linarith [(le_abs_self _).trans hi]
  have hsum : ∑ i, (F 0).val i = 0 := (F 0).property
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ub i)
  rw [hsum] at h
  norm_num at h
  linarith

theorem plane_four (θ : ℝ) (hθ : 2/3 ≤ θ) (h1 : θ ≤ 1) :
    ∃ b : ℝ, 1 < b ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X], 2 ≤ Module.finrank ℝ X → ∀ K, FiniteTest X θ K → b ≤ K := by
  refine ⟨65/64, by norm_num, ?_⟩
  intro X _ _ _ hd K ht
  obtain ⟨x, y, d, hx, hy, ha, hb, hd2⟩ := four_pair hd
  have hθ0 : 0 < θ := by linarith
  have hd1 : 1 ≤ d := by nlinarith [norm_nonneg (x + y)]
  have hp : 5/4 ≤ d ^ θ := four_power hθ hd1 (by linarith)
  have hq : 25/16 ≤ (2 : ℝ) ^ θ := four_power hθ (by norm_num) (by norm_num)
  let a : Fin 4 → X := ![x, -x, y, -y]
  let m := ((2 : ℝ) ^ θ + 2 * d ^ θ) / 4
  have hun (i : Fin 4) : ‖a i‖ = 1 := by fin_cases i <;> simp [a, hx, hy]
  have hxy : ‖-x - y‖ = d := by rw [show -x - y = -(x + y) by abel, norm_neg, ha]
  have hyx : ‖-y - x‖ = d := by rw [norm_sub_rev, sub_neg_eq_add, ha]
  have hxx : ‖-x - x‖ = 2 := by rw [norm_sub_rev, sub_neg_eq_add, four_double hx]
  have hyy : ‖-y - y‖ = 2 := by rw [norm_sub_rev, sub_neg_eq_add, four_double hy]
  have hba : ‖y - x‖ = d := by rw [norm_sub_rev, hb]
  have hab : ‖y + x‖ = d := by rw [add_comm, ha]
  have hm (j : Fin 4) : (∑ i, ‖a i - a j‖ ^ θ) = 4 * m := by
    fin_cases j <;>
      simp [a, m, Fin.sum_univ_four, sub_neg_eq_add, neg_add_eq_sub, Real.zero_rpow hθ0.ne',
        hxy, hyx, hxx, hyy, ha, hb, hba, hab, four_double hx, four_double hy] <;> ring
  exact le_trans (by dsimp [m]; linarith) (four_test hθ0 h1 ht a hun hm)

end

section
/-- Absorb the constant loss in the power bound using a uniform gap above one
in every dimension at least two. -/
theorem splice_bound {θ b : ℝ} (hθ : 0 < θ) (hb : 1 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (K : ℝ), 1 ≤ n → 1 ≤ K → (2 ≤ n → b ≤ K) →
      (n : ℝ) ^ (θ / 8) ≤ 192 * K → (n : ℝ) ^ c ≤ K := by
  have hlb := Real.log_pos hb
  have hlC : 0 < Real.log 192 := Real.log_pos (by norm_num)
  have hden := add_pos hlC hlb
  refine ⟨(θ / 8) * Real.log b / (Real.log 192 + Real.log b), by positivity, ?_⟩
  intro n K hn hK hgap hpow
  by_cases h1 : n = 1
  · simpa only [h1, Nat.cast_one, Real.one_rpow] using hK
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hsmall := Real.log_le_log (zero_lt_one.trans hb) (hgap (by omega))
  have hlarge := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hpow
  rw [Real.log_rpow hn0, Real.log_mul (by norm_num) hK0.ne'] at hlarge
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 _) hK0, Real.log_rpow hn0,
    div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith only [mul_le_mul_of_nonneg_right hlarge hlb.le,
    mul_le_mul_of_nonneg_right hsmall hlC.le]

end

section
/-! From Hilbertian lower estimates to an obstruction for finite Hölder data. -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem lower_family {m : ℕ} (hm : 1 ≤ m) (hn : 256 * m ^ 2 ≤ Module.finrank ℝ X) :
    LowerFamily X m := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
  have he : Module.finrank ℝ X = Module.finrank ℝ E := by simp [E]
  obtain ⟨T, hT⟩ := exists_extremal X E he
  have hD : ∀ V : Submodule ℝ E, Module.finrank ℝ V ≤ m →
      1 < LinearMap.det (deform V (stretch m)).toLinearMap := by
    intro V hV
    rw [det_deform]
    exact det_gain hm hV (hn.trans_eq he)
  exact lower_of_frame hm hT.1 (frame_of_avoids (avoids_of_extremal hm hT hD))

theorem finite_obstruction {θ K : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hK : 1 ≤ K) (ht : FiniteTest X θ K)
    (m : ℕ) (hm : 1 ≤ m) (hn : 256 * m ^ 2 ≤ Module.finrank ℝ X) :
    radius m ^ θ ≤ 60 * K := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hr : 0 < radius m := by unfold radius; positivity
  have hs : 0 < radius m ^ θ := Real.rpow_pos_of_pos hr _
  have hA : 0 < (radius m ^ θ) ^ 2 / (m : ℝ) := by positivity
  have hK' : 0 ≤ K * 20 := by linarith
  obtain ⟨b, hb⟩ := cube_of_lower (lower_family hm hn)
  obtain ⟨a, ha, hsep⟩ := pack_leaves (by nlinarith) b hr
  obtain ⟨h₁, h₂⟩ := leaf_bound hm hθ hθ1 hb ha hsep
  obtain ⟨F, hf, hsum, hcoord⟩ := mixed_extension ht a hA hs (show (0:ℝ) ≤ 20 by norm_num) h₁ h₂
  let L := K * 20 / (radius m ^ θ)
  have hnode (x : Vertex m) : (∑ i, |F (b x) i - bit (x i)|) ≤ L * (m : ℝ) := by
    apply le_of_mul_le_mul_left _ hA
    calc
      _ = (radius m ^ θ) ^ 2 / (m : ℝ) * ∑ i, |F (b x) i - F (a x) i| := by simp only [hf]
      _ ≤ K * 20 * ‖b x - a x‖ ^ θ := hsum (b x) (a x)
      _ ≤ K * 20 * radius m ^ θ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (ha x) hθ.le) hK'
      _ = _ := by
        dsimp only [L]
        field_simp
  have hedge (x : Vertex m) (i : Fin m) :
      |F (b x) i - F (b (flipBit x i)) i| ≤ L := by
    rw [show L = K * 20 / (radius m ^ θ) by rfl, le_div_iff₀ hs, mul_comm]
    refine (hcoord (b x) (b (flipBit x i)) i).trans ?_
    exact mul_le_of_le_one_right hK' (Real.rpow_le_one (norm_nonneg _) (hb.1 x i) hθ.le)
  have h := average_bound hm (fun x => F (b x)) hnode hedge
  dsimp only [L] at h
  rw [← mul_div_assoc, le_div_iff₀ hs] at h
  linarith

end

end
end ExtensionBounds

namespace ExtensionBounds
open scoped NNReal

private theorem indexed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : ℝ} (hk : 1 ≤ K)
    (h : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
      ∀ (C : Set X) (f : C → Z), LipschitzWith 1 f →
        ∃ F : X → Z, LipschitzWith K.toNNReal F ∧ ∀ x (hx : x ∈ C), F x = f ⟨x, hx⟩) :
    FiniteTest X 1 K := by
  intro ι Z _ hι _ _ _ a f R hR hf
  simp only [Real.rpow_one] at hf ⊢
  rcases hR.eq_or_lt with h0 | hR
  · subst R
    obtain ⟨i⟩ := hι
    refine ⟨fun _ => f i, fun j => ?_, by simp⟩
    simpa [sub_eq_zero] using hf i j
  let p (x : Set.range a) := x.property.choose
  have hp (x : Set.range a) : a (p x) = x.val := x.property.choose_spec
  let g (x : Set.range a) := R⁻¹ • f (p x)
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (R⁻¹ • f (p x)) (R⁻¹ • f (p y)) ≤ (↑(1 : ℝ≥0) : ℝ) * dist x.val y.val
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, dist_eq_norm]
    simpa only [hp] using hf (p x) (p y)
  obtain ⟨G, hG, he⟩ := h Z _ g hg
  refine ⟨fun x => R • G x, ?_, ?_⟩
  · intro i
    let x : Set.range a := ⟨a i, i, rfl⟩
    have hx : f (p x) = f i := by
      have ha : a (p x) = a i := hp x
      simpa [ha, sub_eq_zero] using hf (p x) i
    change R • G (a i) = f i
    rw [he (a i) x.property]
    change R • R⁻¹ • f (p x) = f i
    rw [smul_inv_smul₀ hR.ne', hx]
  · intro x y
    have hxy := hG.dist_le_mul x y
    rw [Real.coe_toNNReal _ (by linarith : 0 ≤ K), dist_eq_norm, dist_eq_norm] at hxy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
    exact (mul_le_mul_of_nonneg_left hxy hR.le).trans_eq (by ring)

end ExtensionBounds

namespace ExtensionBounds

noncomputable section
open Metric Set

variable {X : Type} [NormedAddCommGroup X]

/- 以到原集合的距离为尺度，取极大的分离集。 -/
private theorem centers (r : X → ℝ) :
    ∃ s : Set X, (s.Pairwise fun i j => r i + r j ≤ 20 * dist i j) ∧
      ∀ x, 0 < r x → ∃ i : s, 20 * dist x i.val < r x + r i.val := by
  let R (i j : X) := r i + r j ≤ 20 * dist i j
  obtain ⟨s, hs, hmax⟩ := zorn_subset {s : Set X | s.Pairwise R} (by
    intro c hc hchain
    exact ⟨⋃₀ c, hchain.pairwise_sUnion.mpr (fun t ht => hc ht),
      fun t ht => subset_sUnion_of_mem ht⟩)
  refine ⟨s, hs, fun x hx => ?_⟩
  by_contra! hn
  have ins : (insert x s).Pairwise R := by
    refine Set.pairwise_insert.mpr ⟨hs, ?_⟩
    intro i hi _
    have hh : r x + r i ≤ 20 * dist x i := hn ⟨i, hi⟩
    exact ⟨hh, by unfold R; rw [add_comm, dist_comm]; exact hh⟩
  have hx' : x ∈ s := hmax ins (subset_insert x s) (mem_insert x s)
  have hh : r x + r x ≤ 20 * dist x x := hn ⟨x, hx'⟩
  rw [dist_self] at hh
  linarith

private def wt (r : X → ℝ) (x i : X) := max (r i - 7 * dist x i) 0

private theorem wt_lip (r : X → ℝ) (x y i : X) :
    |wt r x i - wt r y i| ≤ 7 * dist x y := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_sub_comm]
  norm_num
  linarith [abs_dist_sub_le x y i]

private theorem active {C : Set X} {x i : X}
    (hi : wt (fun z => infDist z C) x i ≠ 0) :
    7 * dist x i < infDist i C := by
  by_contra! h
  exact hi (max_eq_right (sub_nonpos.mpr h))

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/- 有限维性保证归一化后的球心可以用一个固定的有限网区分。 -/
private theorem overlap (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] :
    ∃ N : ℕ, ∀ (C s : Set X),
      (s.Pairwise fun i j => infDist i C + infDist j C ≤ 20 * dist i j) →
      ∀ x : X, ∃ t : Finset s, t.card ≤ N ∧
        ∀ i : s, i ∈ t ↔ wt (fun z => infDist z C) x i.val ≠ 0 := by
  classical
  obtain ⟨B, _, hB, cover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : X) 1) (show (0:ℝ) < 1/40 by norm_num)
  refine ⟨B.ncard, fun C s hs x => ?_⟩
  let A := {i : s | wt (fun z => infDist z C) x i.val ≠ 0}
  let d := infDist x C
  have bounds (i : s) (hi : i ∈ A) :
      0 < d ∧ dist x i.val ≤ d ∧ d ≤ 2 * infDist i.val C := by
    have h := active (C := C) (x := x) (i := i.val) hi
    have h₁ : infDist i.val C ≤ d + dist x i.val := by
      rw [dist_comm]; exact infDist_le_infDist_add_dist
    have h₂ : d ≤ infDist i.val C + dist x i.val := infDist_le_infDist_add_dist
    constructor
    · linarith [dist_nonneg (x := x) (y := i.val)]
    constructor <;> linarith [dist_nonneg (x := x) (y := i.val)]
  let v (i : s) := d⁻¹ • (i.val - x)
  have pick (i : s) (hi : i ∈ A) : ∃ b ∈ B, dist (v i) b < 1/40 := by
    obtain ⟨hd, h, _⟩ := bounds i hi
    have hv : v i ∈ closedBall (0:X) 1 := by
      dsimp only [v]
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm,
        inv_mul_le_iff₀ hd, mul_one]
      exact h
    simpa only [Set.mem_iUnion, exists_prop, mem_ball] using cover hv
  choose! b hb hdist using pick
  have inj : Set.InjOn b A := by
    intro i hi j hj he
    by_contra hne
    have hsep := hs i.property j.property (fun h => hne (Subtype.ext h))
    have h₁ := hdist i hi
    rw [he] at h₁
    have hh : dist (v i) (v j) < 1/20 := by
      linarith [dist_triangle_right (v i) (v j) (b j), hdist j hj]
    obtain ⟨hd, _, hdi⟩ := bounds i hi
    dsimp only [v] at hh
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, inv_mul_lt_iff₀ hd] at hh
    linarith [(bounds j hj).2.2]
  have hA : A.Finite := hB.of_injOn hb inj
  refine ⟨hA.toFinset, ?_, fun i => hA.mem_toFinset⟩
  rw [← Set.ncard_eq_toFinset_card A hA]
  exact Set.ncard_le_ncard_of_injOn b hb inj hB


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/- 同时在两组权函数的支集之并上求和，利用重心等式消去常量。 -/
private theorem bary_diff {I : Type} (t : Finset I) (w u : I → ℝ)
    (g : I → Z) (a b : Z) {r d : ℝ} {N : ℕ}
    (ha : (∑ i ∈ t, w i) • a = ∑ i ∈ t, w i • g i)
    (hb : (∑ i ∈ t, u i) • b = ∑ i ∈ t, u i • g i)
    (hr : 0 < r) (hd : 0 ≤ d) (hw : r / 5 ≤ ∑ i ∈ t, w i)
    (ht : t.card ≤ N + N)
    (hl : ∀ i ∈ t, |w i - u i| ≤ 7 * d)
    (hg : ∀ i ∈ t, dist b (g i) ≤ 24 * r) :
    dist a b ≤ (1680 * (N : ℝ) + 20) * d := by
  have hsum : (∑ i ∈ t, w i) • (a - b) = ∑ i ∈ t, (w i - u i) • (g i - b) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha, hb]
    abel
  have hpos : 0 < ∑ i ∈ t, w i := (by positivity : 0 < r / 5).trans_le hw
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ‖(∑ i ∈ t, w i) • (a - b)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, dist_eq_norm]
    _ ≤ ∑ i ∈ t, ‖(w i - u i) • (g i - b)‖ := by rw [hsum]; exact norm_sum_le _ _
    _ ≤ ∑ _i ∈ t, 7 * d * (24 * r) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
      exact mul_le_mul (hl i hi) (hg i hi) dist_nonneg (by positivity)
    _ = (t.card : ℝ) * (7 * d * (24 * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + N) * (7 * d * (24 * r)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    _ = r / 5 * (1680 * (N : ℝ) * d) := by ring
    _ ≤ _ := mul_le_mul hw (by nlinarith) (by positivity) hpos.le

private theorem bary_close {I : Type} (t : Finset I) (w : I → ℝ)
    (g : I → Z) (a b : Z) {d : ℝ}
    (ha : (∑ i ∈ t, w i) • a = ∑ i ∈ t, w i • g i)
    (hw : 0 < ∑ i ∈ t, w i) (hn : ∀ i, 0 ≤ w i)
    (hg : ∀ i ∈ t, dist (g i) b ≤ d) : dist a b ≤ d := by
  apply le_of_mul_le_mul_left _ hw
  calc
    _ = ‖(∑ i ∈ t, w i) • (a - b)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hw.le, dist_eq_norm]
    _ = ‖∑ i ∈ t, w i • (g i - b)‖ := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha]
    _ ≤ ∑ i ∈ t, ‖w i • (g i - b)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_of_nonneg (hn i), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hg i hi) (hn i)


private theorem make_extension [CompleteSpace Z] (C : Set X) (hC : C.Nonempty)
    (f : C → Z) (hf : LipschitzWith 1 f) {N : ℕ}
    (hN : ∀ (s : Set X),
      (s.Pairwise fun i j => infDist i C + infDist j C ≤ 20 * dist i j) →
      ∀ x : X, ∃ t : Finset s, t.card ≤ N ∧
        ∀ i : s, i ∈ t ↔ wt (fun z => infDist z C) x i.val ≠ 0) :
    ∃ F : X → Z, LipschitzWith (1680 * (N : ℝ) + 20).toNNReal F ∧
      ∀ (x : X) (hx : x ∈ C), F x = f ⟨x, hx⟩ := by
  classical
  let r (x : X) := infDist x C
  have hr (x y : X) : r x ≤ r y + dist x y := infDist_le_infDist_add_dist
  have hpick (x : X) : ∃ c : C, 0 < r x → dist x c.val ≤ 2 * r x := by
    by_cases h : 0 < r x
    · obtain ⟨c, hc, hd⟩ := (infDist_lt_iff (x := x) (r := 2 * r x) hC).mp
        (show r x < 2 * r x by linarith)
      exact ⟨⟨c, hc⟩, fun _ => hd.le⟩
    exact ⟨⟨hC.choose, hC.choose_spec⟩, fun hx => (h hx).elim⟩
  choose p hp using hpick
  obtain ⟨s, hs, cov⟩ := centers r
  choose t ht ht' using hN s hs
  let w (x : X) (i : s) := wt r x i.val
  let g (i : s) := f (p i.val)
  have wn (x : X) (i : s) : 0 ≤ w x i := le_max_right _ _
  have near (x : X) (i : s) (hi : i ∈ t x) : dist x (p i.val).val ≤ 3 * r x := by
    have a : 7 * dist x i.val < r i.val := active ((ht' x i).mp hi)
    have b := hr i.val x
    rw [dist_comm] at b
    have d : 0 ≤ dist x i.val := dist_nonneg
    linarith only [a, b, d, hp i.val (by linarith), dist_triangle x i.val (p i.val).val]
  have mass (x : X) (hx : 0 < r x) (u : Finset s) (hu : t x ⊆ u) :
      r x / 5 ≤ ∑ i ∈ u, w x i := by
    obtain ⟨i, hi⟩ := cov x hx
    have hw : r x / 5 ≤ w x i := by
      refine le_trans ?_ (le_max_left _ _)
      linarith only [hi, hr x i.val, hx]
    have hi' : i ∈ t x := (ht' x i).mpr ((by linarith : 0 < w x i).ne')
    exact hw.trans (Finset.single_le_sum (f := w x) (fun j _ => wn x j) (hu hi'))
  let D := C ∪ (closure C)ᶜ
  have hD : Dense D := by
    intro x
    by_cases h : x ∈ closure C
    · exact closure_mono (show C ⊆ D from subset_union_left) h
    exact subset_closure (show x ∈ D from Or.inr h)
  have pos (x : X) (hx : x ∈ D) (hc : x ∉ C) : 0 < r x :=
    (infDist_pos_iff_notMem_closure hC).mp
      ((show x ∈ C ∨ x ∉ closure C from hx).resolve_left hc)
  let F (x : X) := if h : x ∈ C then f ⟨x, h⟩ else
    (∑ i ∈ t x, w x i)⁻¹ • ∑ i ∈ t x, w x i • g i
  have feq (x : X) (h : x ∈ C) : F x = f ⟨x, h⟩ := dif_pos h
  have reprF (x : X) (hx : x ∈ D) (u : Finset s) (hu : t x ⊆ u) :
      (∑ i ∈ u, w x i) • F x = ∑ i ∈ u, w x i • g i := by
    have hz (i : s) (_ : i ∈ u) (hi : i ∉ t x) : w x i = 0 :=
      Classical.byContradiction fun h => hi ((ht' x i).mpr h)
    rw [← Finset.sum_subset hu hz, ← Finset.sum_subset hu
      (show ∀ i ∈ u, i ∉ t x → w x i • g i = 0 from
        fun i hi hn => by rw [hz i hi hn, zero_smul])]
    by_cases hc : x ∈ C
    · have emp : t x = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        have a : 7 * dist x i.val < r i.val := active ((ht' x i).mp hi)
        have b := hr i.val x
        rw [dist_comm, show r x = 0 from infDist_zero_of_mem hc] at b
        linarith [dist_nonneg (x := x) (y := i.val)]
      simp [emp]
    have hrx := pos x hx hc
    have hm : 0 < ∑ i ∈ t x, w x i := (by positivity : 0 < r x / 5).trans_le
      (mass x hrx (t x) le_rfl)
    unfold F
    rw [dif_neg hc, smul_inv_smul₀ hm.ne']
  have hf' (a b : C) : dist (f a) (f b) ≤ dist a.val b.val := by
    change dist (f a) (f b) ≤ dist a b
    simpa using hf.dist_le_mul a b
  have close (x : X) (hx : x ∈ D) (c : C) : dist (F x) (f c) ≤ 4 * dist x c.val := by
    by_cases hc : x ∈ C
    · rw [feq x hc]
      exact (hf' ⟨x, hc⟩ c).trans (by change dist x c.val ≤ _; linarith [dist_nonneg (x := x) (y := c.val)])
    have hrx := pos x hx hc
    have hm : 0 < ∑ i ∈ t x, w x i := (by positivity : 0 < r x / 5).trans_le
      (mass x hrx (t x) le_rfl)
    refine bary_close (t x) (w x) g (F x) (f c) (reprF x hx _ le_rfl) hm (wn x) ?_
    intro i hi
    refine (hf' (p i.val) c).trans ?_
    have hc' : r x ≤ dist x c.val := infDist_le_dist_of_mem c.property
    linarith only [dist_triangle_left (p i.val).val c.val x, near x i hi, hc']

  have lip (x y : X) (hx : x ∈ D) (hy : y ∈ D) :
      dist (F x) (F y) ≤ (1680 * (N : ℝ) + 20) * dist x y := by
    have base : 20 * dist x y ≤ (1680 * (N : ℝ) + 20) * dist x y :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) dist_nonneg
    by_cases hc : x ∈ C
    · rw [dist_comm, feq x hc]
      have h := close y hy ⟨x,hc⟩
      change dist (F y) (f ⟨x,hc⟩) ≤ 4 * dist y x at h
      rw [dist_comm y x] at h
      exact h.trans (le_trans (by linarith [dist_nonneg (x := x) (y := y)]) base)
    have hrx := pos x hx hc
    by_cases hxy : r x ≤ dist x y
    · refine le_trans (dist_triangle_right _ _ (f (p x))) (le_trans ?_ base)
      linarith only [close x hx (p x), close y hy (p x), hp x hrx, hxy,
        dist_triangle_left y (p x).val x]
    let u := t x ∪ t y
    have ux : t x ⊆ u := Finset.subset_union_left
    have uy : t y ⊆ u := Finset.subset_union_right
    refine bary_diff u (w x) (w y) g (F x) (F y) (reprF x hx u ux) (reprF y hy u uy)
      hrx dist_nonneg (mass x hrx u ux)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (ht x) (ht y)))
      (fun i _ => wt_lip r x y i.val) ?_
    intro i hi
    refine (close y hy (p i.val)).trans ?_
    rcases Finset.mem_union.mp hi with h | h
    · linarith only [near x i h, dist_triangle_left y (p i.val).val x, hxy, hrx]
    · have a := hr y x
      rw [dist_comm] at a
      linarith only [a, near y i h, hxy]
  have hLip : LipschitzWith (1680 * (N : ℝ) + 20).toNNReal (fun x : D => F x.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (by positivity)]
    exact lip x.val y.val x.property y.property
  refine ⟨_, hD.lipschitzWith_extend hLip, fun x hx => ?_⟩
  exact (hD.extend_eq hLip.continuous ⟨x, Or.inl hx⟩).trans (feq x hx)

end
end ExtensionBounds

open ExtensionBounds

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11523.main := by
  obtain ⟨b, hb, gap⟩ := plane_four 1 (by norm_num) le_rfl
  obtain ⟨c, hc, bound⟩ := splice_bound zero_lt_one hb
  refine ⟨c, hc, ?_⟩
  intro n X _ _ _ hn
  subst n
  unfold OMA.S_arxiv_2112_11523.extModulus
  apply le_csInf
  · obtain ⟨N, hN⟩ := overlap X
    refine ⟨1680 * (N : ℝ) + 20, by linarith [Nat.cast_nonneg (α := ℝ) N], ?_⟩
    intro Z _ _ _ C f hf
    rcases Set.eq_empty_or_nonempty C with h | h
    · subst C
      exact ⟨fun _ => 0, LipschitzWith.of_dist_le_mul (by intros; rw [dist_self]; positivity),
        fun _ hx => (Set.notMem_empty _ hx).elim⟩
    exact make_extension C h f hf (hN C)
  · intro K hK
    have ht := indexed (X := X) hK.1 hK.2
    by_cases hn : Module.finrank ℝ X = 0
    · rw [hn, Nat.cast_zero, Real.zero_rpow hc.ne']
      exact zero_le_one.trans hK.1
    exact bound _ K (by omega) hK.1 (fun hd => gap X hd K ht)
      (power_bound zero_lt_one le_rfl hK.1 (finite_obstruction zero_lt_one le_rfl hK.1 ht))

