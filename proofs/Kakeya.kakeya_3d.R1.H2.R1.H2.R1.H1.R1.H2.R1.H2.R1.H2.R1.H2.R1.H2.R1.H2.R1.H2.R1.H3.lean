import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Full cardinality is enough for the tube estimate in the Katz-Tao convex class.

A family with few tubes is replaced by the union of about `1 / (card * δ ^ 2)` translated copies.
The union of the copies has at most `n` times the volume, so the estimate for the copies gives the
estimate for the family. The translates are chosen one by one with an exponential potential over a finite net of
convex sets (`derand`, `choose_X`), so the copies keep the Katz-Tao convex condition up to a logarithm.
`aub` compares a symmetric convex set with a parallelepiped given by three functionals, and `net_cover`
rounds the functionals to the net.
-/

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

open MeasureTheory Metric

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem aub (K : Set E) (hK : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K) (R δ : ℝ) (hδ : 0 < δ)
    (hb : ball (0 : E) δ ⊆ K) (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    ∃ l : Fin 3 → E, (∀ i, ‖l i‖ ≤ 4 / δ) ∧ (∀ i, ∀ x ∈ K, |inner ℝ (l i) x| ≤ 2) ∧
      ∀ x, (∀ i, |inner ℝ (l i) x| ≤ 1 / 3) → x ∈ K := by
  have : Fact (Module.finrank ℝ E = 3) := ⟨by simp⟩
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let o : Orientation ℝ E (Fin 3) := e.toBasis.orientation
  set D := o.volumeForm with hD
  have h0 : (0 : E) ∈ K := hb (by simpa using hδ)
  have hR0 : 0 ≤ R := by simpa using hR 0 h0
  let S : Set ℝ := {r | ∃ w : Fin 3 → E, (∀ i, w i ∈ K) ∧ r = |D w|}
  have hbdd : BddAbove S := by
    refine ⟨R ^ 3, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    refine (o.abs_volumeForm_apply_le w).trans ?_
    calc ∏ i, ‖w i‖ ≤ ∏ _i : Fin 3, R := Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hR _ (hw i))
      _ = R ^ 3 := by simp
  have hpos : (δ / 2) ^ 3 ∈ S := by
    refine ⟨fun i => (δ / 2) • e i, fun i => hb ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, e.norm_eq_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [D.map_smul_univ, smul_eq_mul, abs_mul, o.abs_volumeForm_apply_of_orthonormal e]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]
      rw [abs_of_pos (by positivity)]
  have hsup : 0 < sSup S := lt_of_lt_of_le (by positivity) (le_csSup hbdd hpos)
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hpos⟩ (half_lt_self hsup)
  have hmax : ∀ w' : Fin 3 → E, (∀ i, w' i ∈ K) → |D w'| ≤ 2 * |D w| := fun w' hw' => by
    have := le_csSup hbdd (show |D w'| ∈ S from ⟨w', hw', rfl⟩)
    linarith
  have hd : D w ≠ 0 := fun h => by rw [h] at hlt; simp at hlt; linarith
  let φ : Fin 3 → E →ₗ[ℝ] ℝ := fun i => (D w)⁻¹ • D.toMultilinearMap.toLinearMap w i
  have hφ : ∀ i x, φ i x = (D w)⁻¹ * D (Function.update w i x) := fun i x => rfl
  let l : Fin 3 → E := fun i => (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (φ i))
  have hl : ∀ i x, inner ℝ (l i) x = φ i x := fun i x => by
    simp only [l, InnerProductSpace.toDual_symm_apply]; rfl
  have h2 : ∀ i, ∀ x ∈ K, |inner ℝ (l i) x| ≤ 2 := by
    intro i x hx
    rw [hl, hφ, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hd), mul_comm]
    refine hmax _ fun j => ?_
    by_cases h : j = i
    · subst h; simpa using hx
    · rw [Function.update_of_ne h]; exact hw j
  refine ⟨l, fun i => ?_, h2, fun x hx => ?_⟩
  · by_cases h : l i = 0
    · rw [h, norm_zero]; positivity
    have hn := norm_pos_iff.mpr h
    have hm : (δ / 2 / ‖l i‖) • l i ∈ K := hb (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
      linarith)
    have := h2 i _ hm
    rw [inner_smul_right, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at this
    rw [le_div_iff₀ hδ]
    have h3 : δ / 2 / ‖l i‖ * ‖l i‖ ^ 2 = δ / 2 * ‖l i‖ := by field_simp
    rw [h3] at this
    linarith
  · have hli : LinearIndependent ℝ w := by
      by_contra h
      exact hd (D.map_linearDependent w h)
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbw : ∀ i, b i = w i := fun i => by simp [b]
    have hx1 : x = ∑ i, b.repr x i • w i := by
      conv_lhs => rw [← b.sum_repr x]
      simp [hbw]
    have hφw : ∀ i j, φ i (w j) = if i = j then 1 else 0 := by
      intro i j
      rw [hφ]
      split_ifs with h
      · subst h; rw [Function.update_eq_self]; exact inv_mul_cancel₀ hd
      · rw [D.map_update_self w h, mul_zero]
    have hc : ∀ i, φ i x = b.repr x i := by
      intro i
      conv_lhs => rw [hx1]
      simp [map_sum, hφw]
    rw [hx1]
    have h3 : ∀ i, (3 * b.repr x i) • w i ∈ K := by
      intro i
      have := hx i
      rw [hl, hc, abs_le] at this
      have h4 := hK (hw i) (hs _ (hw i)) (a := (1 + 3 * b.repr x i) / 2) (b := (1 - 3 * b.repr x i) / 2)
        (by linarith) (by linarith) (by ring)
      convert h4 using 1
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1; ring
    have h5 := hK.sum_mem (t := Finset.univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (z := fun i => (3 * b.repr x i) • w i)
      (fun _ _ => by norm_num) (by simp) (fun i _ => h3 i)
    convert h5 using 2 with i
    rw [smul_smul]; congr 1; ring

theorem exp_le (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1) : Real.exp f ≤ 1 + 2 * f := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (show 0 ≤ 1 - f by linarith) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at this
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  nlinarith

theorem derand {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Finset κ)
    (f : κ → Ω → ℝ) (m : ℝ) (hm : 0 ≤ m) (hf : ∀ k ∈ N, Measurable (f k)) (h0 : ∀ k ∈ N, ∀ x, 0 ≤ f k x)
    (h1 : ∀ k ∈ N, ∀ x, f k x ≤ 1) (hi : ∀ k ∈ N, ∫ x, f k x ∂μ ≤ m) (Q : Finset Ω → Prop) (Z : Finset Ω → Set Ω)
    (hZ : ∀ X, μ (Z X) = 0) (hQ0 : Q ∅) (hQ : ∀ X x, Q X → x ∉ Z X → x ∉ X ∧ Q (insert x X)) (n : ℕ) :
    ∃ X : Finset Ω, X.card = n ∧ Q X ∧
      ∑ k ∈ N, Real.exp (∑ x ∈ X, f k x) ≤ N.card * (1 + 2 * m) ^ n := by
  induction n with
  | zero => exact ⟨∅, rfl, hQ0, by simp⟩
  | succ n ih =>
    obtain ⟨X, hX, hq, hs⟩ := ih
    have hint : ∀ k ∈ N, Integrable (f k) μ := fun k hk =>
      Integrable.of_bound (hf k hk).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (h0 k hk x)]; exact h1 k hk x)
    have hint2 : ∀ k ∈ N, Integrable (fun x => Real.exp (∑ x ∈ X, f k x) * (1 + 2 * f k x)) μ := fun k hk =>
      (((integrable_const _).add ((hint k hk).const_mul 2))).const_mul _
    obtain ⟨x, hx, hle⟩ := exists_notMem_null_le_integral
      (f := fun x => ∑ k ∈ N, Real.exp (∑ x ∈ X, f k x) * (1 + 2 * f k x)) (integrable_finsetSum _ hint2) (hZ X)
    obtain ⟨hx1, hx2⟩ := hQ X x hq hx
    refine ⟨insert x X, by rw [Finset.card_insert_of_notMem hx1, hX], hx2, ?_⟩
    rw [integral_finsetSum _ hint2] at hle
    calc ∑ k ∈ N, Real.exp (∑ y ∈ insert x X, f k y)
        ≤ ∑ k ∈ N, Real.exp (∑ x ∈ X, f k x) * (1 + 2 * f k x) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.sum_insert hx1, add_comm, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (exp_le _ (h0 k hk x) (h1 k hk x)) (Real.exp_pos _).le
      _ ≤ _ := hle
      _ ≤ ∑ k ∈ N, Real.exp (∑ x ∈ X, f k x) * (1 + 2 * m) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [integral_add (integrable_const _) ((hint k hk).const_mul 2), integral_const_mul]
          have := hi k hk
          simp
          linarith
      _ ≤ _ := by
          rw [← Finset.sum_mul, pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hs (by linarith)

def U (ρ : ℝ) (t : E × E) : Set E := thickening ρ (affineSegment ℝ t.1 (t.1 + t.2))

theorem U_shift {ρ : ℝ} {t : E × E} {y : E} (x : E) (h : y ∈ U ρ t) : y + x ∈ U ρ (t.1 + x, t.2) := by
  rw [U, mem_thickening_iff] at *
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ := h
  refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
  convert hz using 1
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, dist_eq_norm]
  congr 1
  simp only [add_sub_cancel_left]
  abel

theorem U_shift_iff {ρ : ℝ} {t : E × E} {y : E} (x : E) : y + x ∈ U ρ (t.1 + x, t.2) ↔ y ∈ U ρ t := by
  refine ⟨fun h => ?_, U_shift x⟩
  have := U_shift (-x) h
  simpa using this

theorem base_mem {ρ : ℝ} (t : E × E) {z : E} (hz : ‖z‖ < ρ) : t.1 + z ∈ U ρ t := by
  rw [U, mem_thickening_iff]
  exact ⟨t.1, left_mem_affineSegment ℝ _ _, by simpa [dist_eq_norm] using hz⟩

theorem U_norm {ρ : ℝ} {t : E × E} {y : E} (h : y ∈ U ρ t) (h1 : ‖t.2‖ = 1) : ‖y - t.1‖ ≤ 1 + ρ := by
  rw [U, mem_thickening_iff] at h
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ := h
  rw [dist_eq_norm] at hz
  have : y - t.1 = (y - AffineMap.lineMap t.1 (t.1 + t.2) s) + s • t.2 := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
    abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, h1, Real.norm_of_nonneg hs.1]
  linarith [hs.2]

/-- the net of affine functionals -/
noncomputable def L (z : Fin 3 → Fin 3 → ℤ) (i : Fin 3) : E := WithLp.toLp 2 (fun j => (z i j : ℝ) / 40)

def Q (k : (Fin 3 → Fin 3 → ℤ) × (Fin 3 → ℤ)) : Set E := {x | ∀ i, |inner ℝ (L k.1 i) x - k.2 i| ≤ 6}

def Dk (k : (Fin 3 → Fin 3 → ℤ) × (Fin 3 → ℤ)) : Set E := {x | ‖x‖ ≤ 10 ∧ ∀ i, |inner ℝ (L k.1 i) x| ≤ 12}

theorem Q_closed (k) : IsClosed (Q k) := by
  simp only [Q, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem Dk_closed (k) : IsClosed (Dk k) := by
  have : Dk k = {x | ‖x‖ ≤ 10} ∩ ⋂ i, {x | |inner ℝ (L k.1 i) x| ≤ 12} := by ext; simp [Dk]
  rw [this]
  exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)

theorem Dk_convex (k) : Convex ℝ (Dk k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [hx.1, hy.1]
  · rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := abs_le.mp (hx.2 i); have h2 := abs_le.mp (hy.2 i)
    rw [abs_le]
    constructor <;> nlinarith

theorem Dk_symm (k) : ∀ x ∈ Dk k, -x ∈ Dk k := fun x hx =>
  ⟨by rw [norm_neg]; exact hx.1, fun i => by rw [inner_neg_right, abs_neg]; exact hx.2 i⟩

theorem Dk_fin (k) : volume (Dk k) ≠ ⊤ :=
  ((measure_mono fun x hx => by simpa using hx.1).trans_lt (measure_closedBall_lt_top (x := (0 : E)) (r := 10))).ne

theorem Dk_pos (k) : 0 < volume (Dk k) := by
  have ho : IsOpen {x : E | ‖x‖ < 10 ∧ ∀ i, |inner ℝ (L k.1 i) x| < 12} := by
    have : {x : E | ‖x‖ < 10 ∧ ∀ i, |inner ℝ (L k.1 i) x| < 12} = {x | ‖x‖ < 10} ∩ ⋂ i, {x | |inner ℝ (L k.1 i) x| < 12} := by
      ext; simp
    rw [this]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
  refine lt_of_lt_of_le (ho.measure_pos volume ⟨0, by simp⟩) (measure_mono fun x hx => ⟨hx.1.le, fun i => (hx.2 i).le⟩)

theorem Q_sub {k} {x y : E} (hx : x ∈ Q k) (hy : y ∈ Q k) (h : ‖x - y‖ ≤ 10) : x - y ∈ Dk k := by
  refine ⟨h, fun i => ?_⟩
  have h1 := abs_le.mp (hx i); have h2 := abs_le.mp (hy i)
  rw [inner_sub_right, abs_le]
  constructor <;> linarith

theorem round_close (l : Fin 3 → E) (i : Fin 3) (y : E) (hy : ‖y‖ ≤ 20) :
    |inner ℝ (L (fun i j => round (40 * l i j)) i) y - inner ℝ (l i) y| ≤ 3 / 4 := by
  rw [← inner_sub_left, PiLp.inner_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ (Finset.univ : Finset (Fin 3)), |inner ℝ ((L (fun i j => round (40 * l i j)) i - l i) j) (y j)| ≤ 1 / 4 := by
    intro j _
    have h1 : |(L (fun i j => round (40 * l i j)) i - l i) j| ≤ 1 / 80 := by
      have := abs_sub_round (40 * l i j)
      have h2 : (L (fun i j => round (40 * l i j)) i - l i) j = -(40 * l i j - round (40 * l i j)) / 40 := by
        simp [L]; ring
      rw [h2, abs_div, abs_neg]
      norm_num
      linarith
    have h3 : |y j| ≤ 20 := (by simpa using PiLp.norm_apply_le y j : |y j| ≤ ‖y‖).trans hy
    rw [real_inner_eq_re_inner]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real, abs_mul]
    nlinarith [abs_nonneg (y j), abs_nonneg ((L (fun i j => round (40 * l i j)) i - l i) j)]
  refine (Finset.sum_le_sum this).trans ?_
  norm_num

/-- log factor -/
theorem small_log {a : ℝ} (ha : 0 < a) : ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d →
    59319 * (12 * Real.log (1000 / δ) + 4) ≤ δ ^ (-a) := by
  have h1 : Filter.Tendsto (fun x : ℝ => (59319 * (12 * Real.log (1000 * x) + 4)) / x ^ a) Filter.atTop (nhds 0) := by
    have h2 := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
    have h3 := (tendsto_rpow_neg_atTop ha)
    have h4 := ((h2.const_mul (59319 * 12)).add (h3.const_mul (59319 * (12 * Real.log 1000 + 4))))
    simp only [mul_zero, add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [Real.log_mul (by norm_num) hx.ne', Real.rpow_neg hx.le]
    field_simp
    ring
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((h1.eventually (gt_mem_nhds one_pos)).and (Filter.eventually_gt_atTop 0))
  refine ⟨1 / max M 1, by positivity, fun δ hδ hlt => ?_⟩
  have hx : M ≤ 1 / δ := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    rw [le_div_iff₀ hδ]
    nlinarith [le_max_left M 1]
  obtain ⟨h5, h6⟩ := hM _ hx
  rw [div_lt_one (Real.rpow_pos_of_pos h6 _)] at h5
  rw [Real.rpow_neg hδ.le, ← Real.inv_rpow hδ.le, ← one_div, show 1000 / δ = 1000 * (1 / δ) by ring]
  exact h5.le

open Classical in
/-- number of tubes of `T` that lie in `Q k` after the translation by `x` -/
noncomputable def cnt (T : Finset (E × E)) (δ : ℝ) (k : (Fin 3 → Fin 3 → ℤ) × (Fin 3 → ℤ)) (x : E) : ℝ :=
  ((T.filter fun t => ∀ y ∈ U δ t, y + x ∈ Q k).card : ℝ)

theorem ncard_filter {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] :
    {t | t ∈ T ∧ p t}.ncard = (T.filter p).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; simp

theorem cnt_le {T : Finset (E × E)} {δ H : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hH : 1 ≤ H)
    (h1 : ∀ t ∈ T, ‖t.2‖ = 1 ∧ ‖t.1‖ ≤ 2)
    (hKT : ∀ (p : E) (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ) * δ ^ 2) ≤ ENNReal.ofReal H * volume K)
    (k) (x : E) : cnt T δ k x * δ ^ 2 ≤ H * (volume (Dk k)).toReal := by
  classical
  by_cases h : ∃ t0 ∈ T, ∀ y ∈ U δ t0, y + x ∈ Q k
  swap
  · have : cnt T δ k x = 0 := by
      simp only [cnt, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun t ht h2 => h ⟨t, ht, h2⟩
    rw [this]; simp only [zero_mul]; positivity
  obtain ⟨t0, ht0, h0⟩ := h
  have hb0 := h0 t0.1 (by simpa using base_mem t0 (z := 0) (by simpa using hδ))
  have := hKT t0.1 (Dk k) (Dk_convex k) (Dk_symm k)
  rw [← ENNReal.ofReal_toReal (Dk_fin k), ← ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine le_trans ?_ this
  rw [ncard_filter, cnt]
  gcongr with t ht y hy
  intro h2
  have h3 := Q_sub h2 hb0 (by
    have e1 : y + x - (t0.1 + x) = (y - t.1) + (t.1 - t0.1) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have := U_norm hy (h1 t ht).1
    have := (norm_sub_le t.1 t0.1)
    linarith [(h1 t ht).2, (h1 t0 ht0).2])
  convert h3 using 1
  abel

theorem meas_set (δ : ℝ) (k) (t : E × E) : MeasurableSet {x : E | ∀ y ∈ U δ t, y + x ∈ Q k} := by
  have : {x : E | ∀ y ∈ U δ t, y + x ∈ Q k} = ⋂ y ∈ U δ t, (fun x => y + x) ⁻¹' Q k := by ext; simp
  rw [this]
  exact (isClosed_biInter fun y _ => (Q_closed k).preimage (by fun_prop)).measurableSet

theorem cnt_eq (T : Finset (E × E)) (δ : ℝ) (k) (x : E) :
    cnt T δ k x = ∑ t ∈ T, {x : E | ∀ y ∈ U δ t, y + x ∈ Q k}.indicator (fun _ => (1 : ℝ)) x := by
  classical
  rw [cnt, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Set.indicator_apply]

theorem vol_ball_one : 1 ≤ volume (ball (0 : E) 1) := by
  rw [EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_gt_three])

noncomputable abbrev mu : Measure E := ProbabilityTheory.cond volume (ball (0 : E) 1)

instance : IsProbabilityMeasure mu :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem mu_set {δ : ℝ} (hδ : 0 < δ) (k) (t : E × E) :
    mu.real {x : E | ∀ y ∈ U δ t, y + x ∈ Q k} ≤ (volume (Dk k)).toReal := by
  refine ENNReal.toReal_mono (Dk_fin k) ?_
  rw [mu, ProbabilityTheory.cond_apply measurableSet_ball]
  refine le_trans (mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr vol_ball_one)) ?_
  rcases Set.eq_empty_or_nonempty (ball (0 : E) 1 ∩ {x : E | ∀ y ∈ U δ t, y + x ∈ Q k}) with h | ⟨x0, hx0, h0⟩
  · rw [h]; simp
  have hb : t.1 ∈ U δ t := by simpa using base_mem t (z := 0) (by simpa using hδ)
  calc _ ≤ volume ((fun x => x + (-x0)) ⁻¹' Dk k) := measure_mono fun x hx => by
        have := Q_sub (hx.2 _ hb) (h0 _ hb) (by
          rw [add_sub_add_left_eq_sub]
          refine (norm_sub_le _ _).trans ?_
          have h1 := hx.1
          rw [mem_ball_zero_iff] at h1 hx0
          linarith)
        rw [add_sub_add_left_eq_sub, sub_eq_add_neg] at this
        exact this
    _ = _ := measure_preimage_add_right _ _ _

theorem cnt_int {T : Finset (E × E)} {δ : ℝ} (hδ : 0 < δ) (k) :
    ∫ x, cnt T δ k x ∂mu ≤ T.card * (volume (Dk k)).toReal := by
  simp only [cnt_eq]
  rw [integral_finsetSum _ fun t _ => (integrable_const _).indicator (meas_set δ k t)]
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_
  rw [integral_indicator_const _ (meas_set δ k t), smul_eq_mul, mul_one]
  exact mu_set hδ k t

theorem cnt_meas (T : Finset (E × E)) (δ : ℝ) (k) : Measurable (cnt T δ k) := by
  have : cnt T δ k = fun x => ∑ t ∈ T, {x : E | ∀ y ∈ U δ t, y + x ∈ Q k}.indicator (fun _ => (1 : ℝ)) x :=
    funext (cnt_eq T δ k)
  rw [this]
  exact Finset.measurable_sum _ fun t _ => measurable_const.indicator (meas_set δ k t)

/-- the finite net of indices -/
noncomputable def Net (m : ℕ) : Finset ((Fin 3 → Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m) ×ˢ
    (Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m)

theorem Net_card (m : ℕ) : (Net m).card = (2 * m + 1) ^ 12 := by
  have : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by simp; omega
  rw [Net, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The random translates, made deterministic: all net counts are at most logarithmic. -/
theorem choose_X {T : Finset (E × E)} (hT : T.Nonempty) {δ H : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hH : 1 ≤ H)
    (h1 : ∀ t ∈ T, ‖t.2‖ = 1 ∧ ‖t.1‖ ≤ 2)
    (hKT : ∀ (p : E) (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ) * δ ^ 2) ≤ ENNReal.ofReal H * volume K)
    (n m : ℕ) (hn : (T.card : ℝ) * δ ^ 2 * n ≤ 2) :
    ∃ X : Finset E, X.card = n ∧ (∀ x ∈ X, ‖x‖ < 1) ∧
      (∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ T, ∀ t' ∈ T, t.1 + x = t'.1 + x' → x = x') ∧
      ∀ k ∈ Net m, (∑ x ∈ X, cnt T δ k x) * δ ^ 2 ≤
        (12 * Real.log (2 * m + 1) + 4) * (H * (volume (Dk k)).toReal) := by
  classical
  have hV : ∀ k, 0 < (volume (Dk k)).toReal := fun k => ENNReal.toReal_pos (Dk_pos k).ne' (Dk_fin k)
  have hHV : ∀ k, 0 < H * (volume (Dk k)).toReal := fun k => mul_pos (by linarith) (hV k)
  obtain ⟨X, hX, ⟨hX1, hX2⟩, hs⟩ := derand mu (Net m)
    (fun k x => cnt T δ k x * δ ^ 2 / (H * (volume (Dk k)).toReal)) ((T.card : ℝ) * δ ^ 2) (by positivity)
    (fun k _ => ((cnt_meas T δ k).mul_const _).div_const _)
    (fun k _ x => by have := hHV k; unfold cnt; positivity)
    (fun k _ x => (div_le_one (hHV k)).mpr (cnt_le hδ hδ1 hH h1 hKT k x))
    (fun k _ => by
      rw [integral_div, integral_mul_const, div_le_iff₀ (hHV k)]
      have h2 := cnt_int (T := T) hδ k
      calc _ ≤ T.card * (volume (Dk k)).toReal * δ ^ 2 := by gcongr
        _ = T.card * δ ^ 2 * (1 * (volume (Dk k)).toReal) := by ring
        _ ≤ _ := by gcongr)
    (fun X => (∀ x ∈ X, ‖x‖ < 1) ∧ (∀ x ∈ X, ∀ x' ∈ X, ∀ t ∈ T, ∀ t' ∈ T, t.1 + x = t'.1 + x' → x = x'))
    (fun X => (ball 0 1)ᶜ ∪ (((X ×ˢ (T ×ˢ T)).image fun q => q.2.1.1 + q.1 - q.2.2.1 : Finset E) : Set E))
    (fun X => by
      refine measure_union_null ?_ ?_
      · rw [mu, ProbabilityTheory.cond_apply measurableSet_ball]; simp
      · rw [mu, ProbabilityTheory.cond_apply measurableSet_ball]
        rw [measure_mono_null Set.inter_subset_right (Finset.measure_zero _ _), mul_zero])
    ⟨by simp, by simp⟩
    (fun X x hq hx => by
      simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not, mem_ball_zero_iff, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_product, not_exists, not_and, Prod.forall] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have key : ∀ x' ∈ X, ∀ t ∈ T, ∀ t' ∈ T, t.1 + x' = t'.1 + x → False := by
        intro x' hx' t ht t' ht' h
        refine hx2 x' t.1 t.2 t'.1 t'.2 ⟨hx', ht, ht'⟩ ?_
        simp only [h]; abel
      refine ⟨fun h => ?_, ?_, ?_⟩
      · obtain ⟨t, ht⟩ := hT
        exact key x h t ht t ht rfl
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx1
        · exact hq.1 y hy
      · intro y hy y' hy' t ht t' ht' h
        rcases Finset.mem_insert.mp hy with e | h1 <;> rcases Finset.mem_insert.mp hy' with e' | h1'
        · rw [e, e']
        · subst e; exact (key _ h1' _ ht' _ ht h.symm).elim
        · subst e'; exact (key _ h1 _ ht _ ht' h).elim
        · exact hq.2 _ h1 _ h1' _ ht _ ht' h) n
  refine ⟨X, hX, hX1, hX2, fun k hk => ?_⟩
  have h3 := (Finset.single_le_sum (f := fun k => Real.exp (∑ x ∈ X, cnt T δ k x * δ ^ 2 / (H * (volume (Dk k)).toReal)))
    (fun _ _ => (Real.exp_pos _).le) hk).trans hs
  have h4 : ((Net m).card : ℝ) * (1 + 2 * ((T.card : ℝ) * δ ^ 2)) ^ n ≤ Real.exp (12 * Real.log (2 * m + 1) + 4) := by
    rw [Real.exp_add, Net_card]
    refine mul_le_mul (le_of_eq ?_) ?_ (by positivity) (Real.exp_pos _).le
    · push_cast
      rw [mul_comm (12 : ℝ) _, Real.exp_mul, Real.exp_log (by positivity)]
      norm_cast
    · calc (1 + 2 * ((T.card : ℝ) * δ ^ 2)) ^ n ≤ (Real.exp (2 * ((T.card : ℝ) * δ ^ 2))) ^ n := by
            gcongr
            linarith [Real.add_one_le_exp (2 * ((T.card : ℝ) * δ ^ 2))]
        _ = Real.exp (n * (2 * ((T.card : ℝ) * δ ^ 2))) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have h5 := Real.exp_le_exp.mp (h3.trans h4)
  rw [← Finset.sum_div, div_le_iff₀ (hHV k), ← Finset.sum_mul] at h5
  exact h5

open Pointwise in
/-- Each symmetric convex set that contains a tube is controlled by one element of the net. -/
theorem net_cover {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (p : E) (K : Set E) (hK : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (t0 : E × E) (ht0 : ‖t0.1‖ ≤ 3) (h0 : ∀ x ∈ U δ t0, x - p ∈ K) (m : ℕ) (hm : 200 / δ ≤ m) :
    ∃ k ∈ Net m, (∀ y : E, ‖y‖ ≤ 5 → y - p ∈ K → y ∈ Q k) ∧
      volume (Dk k) ≤ ENNReal.ofReal 59319 * volume K := by
  have ha0 : t0.1 - p ∈ K := h0 _ (by simpa using base_mem t0 (z := 0) (by simpa using hδ))
  have avg : ∀ a ∈ K, ∀ b ∈ K, (1 / 2 : ℝ) • (a - b) ∈ K := fun a ha b hb => by
    have := hK ha (hs b hb) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    rw [← smul_add, sub_eq_add_neg]
  have hbK : ball (0 : E) δ ⊆ K := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 := h0 _ (base_mem t0 hz)
    have h2 := h0 _ (base_mem t0 (z := -z) (by rwa [norm_neg]))
    convert avg _ h1 _ h2 using 1
    rw [show t0.1 + z - p - (t0.1 + -z - p) = (2 : ℝ) • z by rw [two_smul]; abel, smul_smul]
    norm_num
  have hcb : Convex ℝ {x : E | ‖x‖ ≤ 10} := by
    have h1 : {x : E | ‖x‖ ≤ 10} = closedBall (0 : E) 10 :=
      Set.ext fun x => (mem_closedBall_zero_iff (a := x) (r := (10 : ℝ))).symm
    rw [h1]; exact convex_closedBall _ _
  obtain ⟨l, hl1, hl2, hl3⟩ := aub (K ∩ {x | ‖x‖ ≤ 10}) (hK.inter hcb)
    (fun x hx => ⟨hs x hx.1, by simpa using hx.2⟩) 10 δ hδ
    (fun z hz => ⟨hbK hz, by rw [mem_ball_zero_iff] at hz; simp only [Set.mem_ofPred_eq]; linarith⟩) (fun x hx => hx.2)
  have hR := round_close l
  have hm' : 160 / δ + 1 ≤ m := by
    refine le_trans ?_ hm
    rw [div_add_one hδ.ne']; gcongr; linarith
  have hint : ∀ r : ℝ, |r| ≤ 160 / δ → round r ∈ Finset.Icc (-(m : ℤ)) m := by
    intro r hr
    have h1 := abs_sub_round r
    rw [abs_le] at h1 hr
    rw [Finset.mem_Icc]
    constructor
    · have : (-(m : ℤ) : ℝ) ≤ round r := by push_cast; linarith [h1.2, hr.1]
      exact_mod_cast this
    · have : (round r : ℝ) ≤ (m : ℤ) := by push_cast; linarith [h1.1, hr.2]
      exact_mod_cast this
  refine ⟨(fun i j => round (40 * l i j), fun i => round (inner ℝ (l i) t0.1)), ?_, ?_, ?_⟩
  · simp only [Net, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun i j => hint _ ?_, fun i => hint _ ?_⟩
    · have h3 : |l i j| ≤ ‖l i‖ := by simpa using PiLp.norm_apply_le (l i) j
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
      calc 40 * |l i j| ≤ 40 * (4 / δ) := by linarith [hl1 i]
        _ = 160 / δ := by ring
    · refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖l i‖ * ‖t0.1‖ ≤ 4 / δ * 3 := mul_le_mul (hl1 i) ht0 (norm_nonneg _) (by positivity)
        _ = 12 / δ := by ring
        _ ≤ 160 / δ := by gcongr; norm_num
  · intro y hy hyK i
    have h1 := hl2 i ((1 / 2 : ℝ) • (y - t0.1)) ⟨by
      have := avg _ hyK _ ha0
      convert this using 2; abel, by
      simp only [Set.mem_ofPred_eq]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_sub_le y t0.1]⟩
    rw [inner_smul_right, inner_sub_right] at h1
    have h2 := hR i y (by linarith)
    have h3 := abs_sub_round (inner ℝ (l i) t0.1)
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> dsimp only <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have hsub : Dk (fun i j => round (40 * l i j), fun i => round (inner ℝ (l i) t0.1)) ⊆ (39 : ℝ) • K := by
      intro x hx
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
      refine (hl3 _ fun i => ?_).1
      have h1 := hx.2 i
      have h2 := hR i x (by linarith [hx.1])
      dsimp only at h1
      rw [inner_smul_right]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Measure.addHaar_smul]
    simp
    norm_num

/-- Translated copies: a family of almost full cardinality with the same volume ratio. -/
theorem copies {T : Finset (E × E)} (hT : T.Nonempty) {δ H : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hH : 1 ≤ H)
    (h1 : ∀ t ∈ T, ‖t.2‖ = 1 ∧ ‖t.1‖ ≤ 2) (Y : E × E → Set E)
    (hY : ∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ U δ t)
    (hKT : ∀ (p : E) (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ) * δ ^ 2) ≤ ENNReal.ofReal H * volume K)
    (n : ℕ) (hn : (T.card : ℝ) * δ ^ 2 * n ≤ 2) :
    ∃ (T' : Finset (E × E)) (Y' : E × E → Set E), T'.card = T.card * n ∧
      (∀ t' ∈ T', ‖t'.1‖ ≤ 3 ∧ ∃ t ∈ T, t'.2 = t.2) ∧
      (∀ t' ∈ T', MeasurableSet (Y' t') ∧ Y' t' ⊆ U δ t') ∧
      (∀ (p : E) (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T' ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ) * δ ^ 2) ≤
          ENNReal.ofReal ((59319 * (12 * Real.log (1000 / δ) + 4)) * H) * volume K) ∧
      ∑ t' ∈ T', volume (Y' t') = n * ∑ t ∈ T, volume (Y t) ∧
      volume (⋃ t' ∈ T', Y' t') ≤ n * volume (⋃ t ∈ T, Y t) := by
  classical
  obtain ⟨X, hX, hX1, hX2, hX3⟩ := choose_X hT hδ hδ1 hH h1 hKT n ⌈200 / δ⌉₊ hn
  let g : (E × E) × E → E × E := fun q => (q.1.1 + q.2, q.1.2)
  have hg : Set.InjOn g (T ×ˢ X : Finset _) := by
    rintro ⟨t, x⟩ h ⟨t', x'⟩ h' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h h'
    simp only [g, Prod.mk.injEq] at he
    have h2 := hX2 x h.2 x' h'.2 t h.1 t' h'.1 he.1
    subst h2
    have h3 : t.1 = t'.1 := by simpa using he.1
    rw [Prod.ext h3 he.2]
  let Y' : E × E → Set E := fun s => (fun y => y + -(Function.invFunOn g (T ×ˢ X : Finset _) s).2) ⁻¹'
    Y (Function.invFunOn g (T ×ˢ X : Finset _) s).1
  have hY' : ∀ t ∈ T, ∀ x ∈ X, Y' (g (t, x)) = (fun y => y + -x) ⁻¹' Y t := by
    intro t ht x hx
    have : Function.invFunOn g (T ×ˢ X : Finset _) (g (t, x)) = (t, x) :=
      hg.leftInvOn_invFunOn (by simp [ht, hx])
    simp only [Y', this]
  have hvol : ∀ t ∈ T, ∀ x ∈ X, volume (Y' (g (t, x))) = volume (Y t) := fun t ht x hx => by
    rw [hY' t ht x hx]; exact measure_preimage_add_right _ _ _
  refine ⟨(T ×ˢ X).image g, Y', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hg, Finset.card_product, hX]
  · intro t' ht'
    obtain ⟨⟨t, x⟩, hq, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨ht, hx⟩ := Finset.mem_product.mp hq
    refine ⟨?_, t, ht, rfl⟩
    refine (norm_add_le _ _).trans ?_
    have := (h1 t ht).2
    have := hX1 x hx
    dsimp only
    linarith
  · intro t' ht'
    obtain ⟨⟨t, x⟩, hq, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨ht, hx⟩ := Finset.mem_product.mp hq
    rw [hY' t ht x hx]
    refine ⟨(hY t ht).1.preimage (by fun_prop), fun y hy => ?_⟩
    have := U_shift x ((hY t ht).2 hy)
    simpa using this
  · intro p K hK hs
    by_cases hne : ∃ t0 ∈ (T ×ˢ X).image g, ∀ x ∈ U δ t0, x - p ∈ K
    swap
    · have : {t | t ∈ (T ×ˢ X).image g ∧ ∀ x ∈ U δ t, x - p ∈ K} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hne ⟨t, h⟩
      rw [this]; simp
    have hn3 : ∀ t' ∈ (T ×ˢ X).image g, ‖t'.1‖ ≤ 3 ∧ ‖t'.2‖ = 1 := by
      intro t' ht'
      obtain ⟨⟨t, x⟩, hq, rfl⟩ := Finset.mem_image.mp ht'
      obtain ⟨ht, hx⟩ := Finset.mem_product.mp hq
      refine ⟨(norm_add_le _ _).trans ?_, (h1 t ht).1⟩
      have := (h1 t ht).2
      have := hX1 x hx
      dsimp only
      linarith
    obtain ⟨t0, ht0, h0⟩ := hne
    obtain ⟨k, hk, hkQ, hkV⟩ := net_cover hδ hδ1 p K hK hs t0 (hn3 t0 ht0).1 h0 ⌈200 / δ⌉₊ (Nat.le_ceil _)
    have hc : (({t | t ∈ (T ×ˢ X).image g ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℕ) : ℝ) ≤ ∑ x ∈ X, cnt T δ k x := by
      rw [ncard_filter]
      have hsub : ((T ×ˢ X).image g).filter (fun t => ∀ x ∈ U δ t, x - p ∈ K) ⊆
          X.biUnion fun x => (T.filter fun t => ∀ y ∈ U δ t, y + x ∈ Q k).image fun t => g (t, x) := by
        intro t' ht'
        obtain ⟨ht', h2⟩ := Finset.mem_filter.mp ht'
        have h3 := hn3 t' ht'
        obtain ⟨⟨t, x⟩, hq, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨ht, hx⟩ := Finset.mem_product.mp hq
        refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, fun y hy => ?_⟩, rfl⟩⟩
        have h4 := U_shift x hy
        refine hkQ _ ?_ (h2 _ h4)
        have h5 := U_norm h4 h3.2
        have h6 := norm_le_norm_add_norm_sub' (y + x) (g (t, x)).1
        have h7 := h3.1
        dsimp only [g] at h5 h6 h7
        linarith
      refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
      push_cast
      refine Finset.sum_le_sum fun x _ => ?_
      rw [cnt]
      exact_mod_cast Finset.card_image_le
    have hlog : Real.log (2 * (⌈200 / δ⌉₊ : ℝ) + 1) ≤ Real.log (1000 / δ) := by
      refine Real.log_le_log (by positivity) ?_
      have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200 / δ)).le
      have h3 : 2 * (200 / δ + 1) + 1 ≤ 1000 / δ := by
        rw [le_div_iff₀ hδ]
        have : (2 * (200 / δ + 1) + 1) * δ = 400 + 3 * δ := by field_simp; ring
        rw [this]; linarith
      linarith
    have hL : 0 ≤ Real.log (2 * (⌈200 / δ⌉₊ : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (⌈200 / δ⌉₊ : ℝ) := Nat.cast_nonneg _
      linarith)
    have h8 := hX3 k hk
    have h9 : (({t | t ∈ (T ×ˢ X).image g ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℕ) : ℝ) * δ ^ 2 ≤
        ((12 * Real.log (1000 / δ) + 4) * H) * (volume (Dk k)).toReal := by
      calc _ ≤ (∑ x ∈ X, cnt T δ k x) * δ ^ 2 := by gcongr
        _ ≤ _ := h8
        _ ≤ (12 * Real.log (1000 / δ) + 4) * (H * (volume (Dk k)).toReal) := by gcongr
        _ = _ := by ring
    have hc0 : 0 ≤ (12 * Real.log (1000 / δ) + 4) * H := mul_nonneg (by linarith) (by linarith)
    refine (ENNReal.ofReal_le_ofReal h9).trans ?_
    rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal (Dk_fin k)]
    refine (mul_le_mul_right hkV _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc0]
    congr 2; ring
  · rw [Finset.sum_image hg, Finset.sum_product_right]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun t ht => hvol t ht x hx]
    rw [Finset.sum_const, hX, nsmul_eq_mul]
  · have : (⋃ t' ∈ (T ×ˢ X).image g, Y' t') ⊆ ⋃ x ∈ X, (fun y => y + -x) ⁻¹' (⋃ t ∈ T, Y t) := by
      refine Set.iUnion₂_subset fun t' ht' => ?_
      obtain ⟨⟨t, x⟩, hq, rfl⟩ := Finset.mem_image.mp ht'
      obtain ⟨ht, hx⟩ := Finset.mem_product.mp hq
      rw [hY' t ht x hx]
      intro y hy
      exact Set.mem_biUnion hx (Set.mem_biUnion (x := t) ht hy)
    refine (measure_mono this).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    rw [Finset.sum_congr rfl fun x _ => measure_preimage_add_right volume (-x) (⋃ t ∈ T, Y t)]
    rw [Finset.sum_const, hX, nsmul_eq_mul]

theorem sol : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro ε hε h ε' hε'
  obtain ⟨η, hη, d, hd, G⟩ := h
  obtain ⟨d2, hd2, hlog⟩ := small_log (a := η / 2) (by linarith)
  refine ⟨η / 2, by linarith, min (min d d2) 1, by positivity, ?_⟩
  intro δ hδ hlt T Y hF
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hlt
  obtain ⟨⟨u, hu, g1⟩, g2, g3, g4⟩ := hF
  have hpow : δ ^ ε' ≤ δ ^ ε := Real.rpow_le_rpow_of_exponent_ge hδ hl3.le hε'.le
  have hpow2 : δ ^ η ≤ δ ^ (η / 2) := Real.rpow_le_rpow_of_exponent_ge hδ hl3.le (by linarith)
  have hpow3 : δ ^ (-(η / 2)) ≤ δ ^ (-η) := Real.rpow_le_rpow_of_exponent_ge hδ hl3.le (by linarith)
  have hpow4 : δ ^ η ≤ 1 := Real.rpow_le_one hδ.le hl3.le hη.le
  have hH : 1 ≤ δ ^ (-(η / 2)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hl3.le (by linarith)
  suffices h : ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t) from
    le_trans (ENNReal.ofReal_le_ofReal (by gcongr)) h
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rcases le_or_gt 1 ((T.card : ℝ) * δ ^ 2) with hfull | hsmall
  · refine G δ hδ hl1 T Y ⟨⟨u, hu, fun t ht => ⟨(g1 t ht).1, (g1 t ht).2.1,
      closedBall_subset_closedBall (by norm_num) (g1 t ht).2.2⟩⟩, g2, fun p K hK hs => ?_, ?_⟩ (hpow4.trans hfull)
    · exact (g3 p K hK hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow3) _)
    · exact le_trans (ENNReal.ofReal_le_ofReal (by gcongr)) g4
  · have hN : 0 < (T.card : ℝ) * δ ^ 2 := by
      have : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
      positivity
    set n := ⌈1 / ((T.card : ℝ) * δ ^ 2)⌉₊ with hn
    have hn1 : 1 ≤ (T.card : ℝ) * δ ^ 2 * n := by
      have := Nat.le_ceil (1 / ((T.card : ℝ) * δ ^ 2))
      rw [div_le_iff₀ hN] at this
      linarith
    have hn2 : (T.card : ℝ) * δ ^ 2 * n ≤ 2 := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ((T.card : ℝ) * δ ^ 2))).le
      calc _ ≤ (T.card : ℝ) * δ ^ 2 * (1 / ((T.card : ℝ) * δ ^ 2) + 1) := by gcongr
        _ = 1 + (T.card : ℝ) * δ ^ 2 := by field_simp
        _ ≤ 2 := by linarith
    have hn0 : n ≠ 0 := fun h => by rw [h] at hn1; norm_num at hn1
    obtain ⟨T', Y', c1, c2, c3, c4, c5, c6⟩ := copies hT hδ hl3 hH
      (fun t ht => ⟨(g1 t ht).1, by simpa using (g1 t ht).2.2⟩) Y g2 g3 n hn2
    have hcard : (T'.card : ℝ) = T.card * n := by rw [c1]; push_cast; ring
    have hG := G δ hδ hl1 T' Y' ⟨⟨u, hu, fun t' ht' => ?_⟩, c3, fun p K hK hs => ?_, ?_⟩ ?_
    · have h1 : ENNReal.ofReal (δ ^ ε * (T'.card : ℝ) * δ ^ 2) ≤ n * volume (⋃ t ∈ T, Y t) := le_trans hG c6
      rw [hcard, show δ ^ ε * ((T.card : ℝ) * n) * δ ^ 2 = n * (δ ^ ε * (T.card : ℝ) * δ ^ 2) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast] at h1
      exact (ENNReal.mul_le_mul_iff_right (by simpa using hn0) (ENNReal.natCast_ne_top n)).mp h1
    · obtain ⟨h2, t, ht, h3⟩ := c2 t' ht'
      rw [h3]
      exact ⟨(g1 t ht).1, (g1 t ht).2.1, by simpa using h2⟩
    · refine (c4 p K hK hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      calc _ ≤ δ ^ (-(η / 2)) * δ ^ (-(η / 2)) := by
            gcongr
            exact hlog δ hδ hl2
        _ = δ ^ (-η) := by rw [← Real.rpow_add hδ]; congr 1; ring
    · rw [c5, hcard, show δ ^ η * ((T.card : ℝ) * n) * δ ^ 2 = n * (δ ^ η * (T.card : ℝ) * δ ^ 2) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      refine mul_le_mul_right (le_trans (ENNReal.ofReal_le_ofReal (by gcongr)) g4) _
    · rw [hcard]
      calc _ ≤ 1 := hpow4
        _ ≤ _ := hn1
        _ = _ := by ring

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3.sol
