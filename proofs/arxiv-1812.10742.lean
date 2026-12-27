import OMAStatements.S_arxiv_1812_10742

namespace OMA.Aux1812

open Filter MeasureTheory Set OMA.S_arxiv_1812_10742
open scoped Topology

noncomputable def mills (n y : ℝ) : ℝ :=
  n / ((n + 1) * y) * (1 + y ^ 2 / n) ^ (-(n + 1) / 2 + 1)

lemma u_pos {n : ℝ} (hn : 1 ≤ n) (y : ℝ) : 0 < 1 + y ^ 2 / n := by
  have : 0 ≤ y ^ 2 / n := div_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma dk_nonneg {n : ℝ} (hn : 1 ≤ n) (y : ℝ) : 0 ≤ densityKernel n y := by
  unfold densityKernel
  exact Real.rpow_nonneg (u_pos hn y).le _

lemma dk_pos {n : ℝ} (hn : 1 ≤ n) (y : ℝ) : 0 < densityKernel n y := by
  unfold densityKernel
  exact Real.rpow_pos_of_pos (u_pos hn y) _

lemma dk_cont {n : ℝ} (hn : 1 ≤ n) : Continuous (densityKernel n) := by
  unfold densityKernel
  apply Continuous.rpow_const
  · fun_prop
  · intro y; left; exact (u_pos hn y).ne'

lemma dk_le {n : ℝ} (hn : 1 ≤ n) (y : ℝ) : densityKernel n y ≤ 2 * (1 + y ^ 2)⁻¹ := by
  unfold densityKernel
  have hu := u_pos hn y
  have hp : (1 : ℝ) ≤ (n + 1) / 2 := by linarith
  have hb := one_add_mul_self_le_rpow_one_add (s := y ^ 2 / n)
    (by have : 0 ≤ y ^ 2 / n := div_nonneg (sq_nonneg _) (by linarith); linarith) hp
  have h2 : (1 + y ^ 2) / 2 ≤ 1 + (n + 1) / 2 * (y ^ 2 / n) := by
    have : (n + 1) / 2 * (y ^ 2 / n) = y ^ 2 / 2 + y ^ 2 / (2 * n) := by
      field_simp
    rw [this]
    have : 0 ≤ y ^ 2 / (2 * n) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  rw [neg_div, Real.rpow_neg hu.le]
  have hpos : 0 < (1 + y ^ 2) / 2 := by positivity
  calc ((1 + y ^ 2 / n) ^ ((n + 1) / 2))⁻¹ ≤ ((1 + y ^ 2) / 2)⁻¹ := by
        apply inv_anti₀ hpos; linarith
    _ = 2 * (1 + y ^ 2)⁻¹ := by field_simp

lemma dk_integrableOn {n : ℝ} (hn : 1 ≤ n) (s : Set ℝ) :
    IntegrableOn (densityKernel n) s := by
  apply Integrable.integrableOn
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 2)
    (dk_cont hn).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (dk_nonneg hn y)]
  exact dk_le hn y

lemma mills_deriv {n y : ℝ} (hn : 1 ≤ n) (hy : 0 < y) :
    HasDerivAt (mills n)
      (-(densityKernel n y * (n * (1 + y ^ 2) / ((n + 1) * y ^ 2)))) y := by
  have hu := u_pos hn y
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / n) (2 * y / n) y := by
    refine (((hasDerivAt_pow 2 y).div_const n).const_add 1).congr_deriv ?_
    norm_num
  have h2 := h1.rpow_const (p := -(n + 1) / 2 + 1) (Or.inl hu.ne')
  have h3 : HasDerivAt (fun y : ℝ => n / ((n + 1) * y)) (-(n / ((n + 1) * y ^ 2))) y := by
    have hne : (n + 1) * id y ≠ 0 := by simp only [id]; positivity
    refine ((hasDerivAt_const y n).div ((hasDerivAt_id y).const_mul (n + 1)) hne).congr_deriv ?_
    simp only [id]; field_simp; ring
  show HasDerivAt (fun y => n / ((n + 1) * y) * (1 + y ^ 2 / n) ^ (-(n + 1) / 2 + 1)) _ y
  refine (h3.mul h2).congr_deriv ?_
  unfold densityKernel
  rw [add_sub_cancel_right, Real.rpow_add_one hu.ne']
  field_simp
  ring

lemma mills_pos_le {n y : ℝ} (hn : 1 ≤ n) (hy : 0 < y) : 0 < mills n y ∧ mills n y ≤ 1 / y := by
  have hu := u_pos hn y
  have hn0 : (0:ℝ) < n := by linarith
  unfold mills
  have h1 : (1 + y ^ 2 / n) ^ (-(n + 1) / 2 + 1) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have : 0 ≤ y ^ 2 / n := div_nonneg (sq_nonneg _) hn0.le
      linarith
    · linarith
  have h2 : 0 < (1 + y ^ 2 / n) ^ (-(n + 1) / 2 + 1) := Real.rpow_pos_of_pos hu _
  have h3 : n / ((n + 1) * y) ≤ 1 / y := by
    rw [div_le_div_iff₀ (by positivity) hy]; nlinarith
  have h4 : 0 < n / ((n + 1) * y) := by positivity
  constructor
  · positivity
  · calc n / ((n + 1) * y) * (1 + y ^ 2 / n) ^ (-(n + 1) / 2 + 1) ≤ n / ((n + 1) * y) * 1 :=
        mul_le_mul_of_nonneg_left h1 h4.le
      _ ≤ 1 / y := by linarith

lemma mills_tendsto {n : ℝ} (hn : 1 ≤ n) : Tendsto (mills n) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact (mills_pos_le hn hy).1.le
  · filter_upwards [eventually_gt_atTop 0] with y hy
    simpa using (mills_pos_le hn hy).2

lemma mills_lower {n y Y : ℝ} (hn : 1 ≤ n) (hy : 0 < y) (hyY : y ≤ Y) :
    Real.exp (-Y ^ 2 / 2) / (2 * Y) ≤ mills n y := by
  have hu := u_pos hn y
  have hn0 : (0:ℝ) < n := by linarith
  unfold mills
  rw [Real.rpow_def_of_pos hu]
  have hl1 : Real.log (1 + y ^ 2 / n) ≤ y ^ 2 / n := by
    have := Real.log_le_sub_one_of_pos hu; linarith
  have hl0 : 0 ≤ Real.log (1 + y ^ 2 / n) := Real.log_nonneg (by
    have : 0 ≤ y ^ 2 / n := div_nonneg (sq_nonneg _) hn0.le
    linarith)
  have hp : -(n + 1) / 2 + 1 ≤ 0 := by linarith
  have hE : -Y ^ 2 / 2 ≤ Real.log (1 + y ^ 2 / n) * (-(n + 1) / 2 + 1) := by
    have e1 : y ^ 2 / n * (-(n + 1) / 2 + 1) ≤ Real.log (1 + y ^ 2 / n) * (-(n + 1) / 2 + 1) :=
      mul_le_mul_of_nonpos_right hl1 hp
    have e2 : y ^ 2 / n * (-(n + 1) / 2 + 1) = y ^ 2 / (2 * n) - y ^ 2 / 2 := by
      field_simp; ring
    have e3 : 0 ≤ y ^ 2 / (2 * n) := by positivity
    have e4 : y ^ 2 ≤ Y ^ 2 := by nlinarith
    linarith
  have hexp := Real.exp_le_exp.mpr hE
  have hY : 0 < Y := by linarith
  have h3 : 1 / (2 * Y) ≤ n / ((n + 1) * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc Real.exp (-Y ^ 2 / 2) / (2 * Y) = 1 / (2 * Y) * Real.exp (-Y ^ 2 / 2) := by ring
    _ ≤ n / ((n + 1) * y) * Real.exp (Real.log (1 + y ^ 2 / n) * (-(n + 1) / 2 + 1)) := by
      apply mul_le_mul h3 hexp (Real.exp_pos _).le (by positivity)

lemma mills_contOn {n : ℝ} (hn : 1 ≤ n) : ContinuousOn (mills n) (Ioi 0) :=
  fun _ hy => (mills_deriv hn hy).continuousAt.continuousWithinAt

lemma tail_sandwich {n y : ℝ} (hn : 1 ≤ n) (hy : 0 < y) :
    n / (n + 1) * kernelTail n y ≤ mills n y ∧ mills n y ≤ (1 + 1 / y ^ 2) * kernelTail n y := by
  have hn0 : (0:ℝ) < n := by linarith
  set κ : ℝ → ℝ := fun z => n * (1 + z ^ 2) / ((n + 1) * z ^ 2) with hκ
  have hderiv : ∀ z ∈ Ici y, HasDerivAt (mills n) (-(densityKernel n z * κ z)) z :=
    fun z hz => mills_deriv hn (lt_of_lt_of_le hy hz)
  have hκpos : ∀ z ∈ Ioi y, 0 ≤ κ z := by
    intro z hz
    have : 0 < z := lt_trans hy hz
    simp only [hκ]; positivity
  have hnp : ∀ z ∈ Ioi y, -(densityKernel n z * κ z) ≤ 0 := by
    intro z hz
    have := mul_nonneg (dk_nonneg hn z) (hκpos z hz)
    linarith
  have hI := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hnp (mills_tendsto hn)
  have hint := integrableOn_Ioi_deriv_of_nonpos' hderiv hnp (mills_tendsto hn)
  have hint' : IntegrableOn (fun z => densityKernel n z * κ z) (Ioi y) := by
    simpa using hint.neg
  have hI' : ∫ z in Ioi y, densityKernel n z * κ z = mills n y := by
    rw [integral_neg] at hI; linarith
  unfold kernelTail
  rw [← integral_const_mul, ← integral_const_mul, ← hI']
  constructor
  · refine setIntegral_mono_on ((dk_integrableOn hn _).const_mul _) hint' measurableSet_Ioi ?_
    intro z hz
    have hz0 : 0 < z := lt_trans hy hz
    have : n / (n + 1) ≤ κ z := by
      simp only [hκ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg z]
    nlinarith [dk_nonneg hn z]
  · refine setIntegral_mono_on hint' ((dk_integrableOn hn _).const_mul _) measurableSet_Ioi ?_
    intro z hz
    have hz0 : 0 < z := lt_trans hy hz
    have hzy : y ^ 2 ≤ z ^ 2 := by nlinarith [mem_Ioi.mp hz]
    have h1 : κ z ≤ (1 + z ^ 2) / z ^ 2 := by
      simp only [hκ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg z]
    have h2 : (1 + z ^ 2) / z ^ 2 ≤ 1 + 1 / y ^ 2 := by
      rw [add_div, div_self (by positivity), add_comm]
      have := one_div_le_one_div_of_le (by positivity) hzy
      linarith
    nlinarith [dk_nonneg hn z]

lemma T0_bounds {n : ℝ} (hn : 1 ≤ n) : 0 < kernelTail n 0 ∧ kernelTail n 0 ≤ Real.pi := by
  constructor
  · have h1 : kernelTail n 1 ≤ kernelTail n 0 := by
      unfold kernelTail
      exact setIntegral_mono_set (dk_integrableOn hn _) (ae_of_all _ (dk_nonneg hn))
        (Ioi_subset_Ioi zero_le_one).eventuallyLE
    have h2 := (tail_sandwich hn one_pos).2
    have h3 := mills_lower (Y := 1) hn one_pos le_rfl
    have h4 : 0 < Real.exp (-1 ^ 2 / 2) / (2 * 1) := by positivity
    norm_num at h2
    linarith
  · unfold kernelTail
    calc ∫ y in Ioi 0, densityKernel n y ≤ ∫ y in Ioi (0:ℝ), 2 * (1 + y ^ 2)⁻¹ :=
          setIntegral_mono_on (dk_integrableOn hn _)
            (integrable_inv_one_add_sq.const_mul 2).integrableOn measurableSet_Ioi
            (fun y _ => dk_le hn y)
      _ = Real.pi := by
          rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero]; ring

lemma ratio_limit (n a : ℕ → ℝ) (hn1 : ∀ k, 1 ≤ n k) (hn : Tendsto n atTop atTop)
    (ha0 : ∀ k, 0 < a k) (ha : Tendsto a atTop atTop) (x : ℝ) :
    Tendsto (fun k => a k + (n k + a k ^ 2) / ((n k + 1) * a k) * x) atTop atTop ∧
    Tendsto (fun k => mills (n k) (a k + (n k + a k ^ 2) / ((n k + 1) * a k) * x) /
      mills (n k) (a k)) atTop (𝓝 (Real.exp (-x))) := by
  set i : ℕ → ℝ := fun k => (n k + 1)⁻¹ with hi
  set ia : ℕ → ℝ := fun k => (a k)⁻¹ with hia
  have hi0 : Tendsto i atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 hn)
  have hia0 : Tendsto ia atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  set e : ℕ → ℝ := fun k => (1 - i k) * ia k ^ 2 + i k with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := (1:ℝ))).sub hi0).mul (hia0.pow 2)).add hi0
    simpa using this
  have hb : ∀ k, (n k + a k ^ 2) / ((n k + 1) * a k) = a k * e k := by
    intro k
    have := ha0 k; have := hn1 k
    simp only [he, hi, hia]
    field_simp; ring
  set s : ℕ → ℝ := fun k => a k + (n k + a k ^ 2) / ((n k + 1) * a k) * x with hs
  have hs' : ∀ k, s k = a k * (1 + e k * x) := by
    intro k; simp only [hs, hb]; ring
  have h1ex : Tendsto (fun k => 1 + e k * x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (he0.mul_const x)
  have hstop : Tendsto s atTop atTop := by
    have := ha.atTop_mul_pos one_pos h1ex
    refine this.congr (fun k => (hs' k).symm)
  refine ⟨hstop, ?_⟩
  set w : ℕ → ℝ := fun k => (s k ^ 2 - a k ^ 2) / (n k + a k ^ 2) with hw
  have hw' : ∀ k, w k = (2 * x + x ^ 2 * e k) * i k := by
    intro k
    have := ha0 k; have := hn1 k
    simp only [hw, hs', he, hi, hia]
    field_simp; ring
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := 2 * x)).add (he0.const_mul (x ^ 2))).mul hi0
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun k => (hw' k).symm)
  have hupper : Tendsto (fun k => (n k - 1) / 2 * w k) atTop (𝓝 x) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (hi0.const_mul 2)).mul
      (((tendsto_const_nhds (x := 2 * x)).add (he0.const_mul (x ^ 2))).div_const 2)
    simp only [mul_zero, sub_zero, add_zero, one_mul] at h
    have h' : Tendsto (fun k => (1 - 2 * i k) * ((2 * x + x ^ 2 * e k) / 2)) atTop (𝓝 x) := by
      convert h using 2; ring
    refine h'.congr (fun k => ?_)
    rw [hw']
    have := hn1 k
    simp only [hi]
    field_simp; ring
  have hw1 : ∀ k, 0 < 1 + w k := by
    intro k
    have := ha0 k; have := hn1 k
    simp only [hw]
    have : 0 < n k + a k ^ 2 := by positivity
    rw [show 1 + (s k ^ 2 - a k ^ 2) / (n k + a k ^ 2) = (n k + s k ^ 2) / (n k + a k ^ 2) by
      field_simp; ring]
    have : 0 < n k := by linarith
    positivity
  have hlower : Tendsto (fun k => (n k - 1) / 2 * w k / (1 + w k)) atTop (𝓝 x) := by
    have := hupper.div ((tendsto_const_nhds (x := (1:ℝ))).add hw0) (by norm_num)
    rw [add_zero, div_one] at this
    exact this
  have hQ : Tendsto (fun k => (n k - 1) / 2 * Real.log (1 + w k)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun k => ?_) (fun k => ?_)
    · have h := Real.one_sub_inv_le_log_of_pos (hw1 k)
      have hc : 0 ≤ (n k - 1) / 2 := by have := hn1 k; linarith
      have : (n k - 1) / 2 * w k / (1 + w k) = (n k - 1) / 2 * (1 - (1 + w k)⁻¹) := by
        have := (hw1 k).ne'
        field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h hc
    · have h := Real.log_le_sub_one_of_pos (hw1 k)
      have hc : 0 ≤ (n k - 1) / 2 := by have := hn1 k; linarith
      have := mul_le_mul_of_nonneg_left h hc
      simp only [add_sub_cancel_left] at this
      exact this
  have hlim : Tendsto (fun k => (1 + e k * x)⁻¹ * Real.exp (-((n k - 1) / 2 * Real.log (1 + w k))))
      atTop (𝓝 (Real.exp (-x))) := by
    have := (h1ex.inv₀ one_ne_zero).mul ((Real.continuous_exp.tendsto _).comp hQ.neg)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [hstop.eventually_gt_atTop 0] with k hsk
  have hak := ha0 k
  have hnk := hn1 k
  have hn0 : 0 < n k := by linarith
  have hus := u_pos hnk (s k)
  have hua := u_pos hnk (a k)
  have hlog : Real.log (1 + w k) = Real.log (1 + s k ^ 2 / n k) - Real.log (1 + a k ^ 2 / n k) := by
    rw [← Real.log_div hus.ne' hua.ne']
    congr 1
    simp only [hw]
    field_simp
    ring
  have hfac : (1 + e k * x)⁻¹ = a k / s k := by
    rw [hs' k]; field_simp
  show _ = mills (n k) (s k) / mills (n k) (a k)
  unfold mills
  rw [Real.rpow_def_of_pos hus, Real.rpow_def_of_pos hua, hfac, hlog]
  have hE : Real.exp (Real.log (1 + s k ^ 2 / n k) * (-(n k + 1) / 2 + 1)) =
      Real.exp (Real.log (1 + a k ^ 2 / n k) * (-(n k + 1) / 2 + 1)) *
      Real.exp (-((n k - 1) / 2 * (Real.log (1 + s k ^ 2 / n k) - Real.log (1 + a k ^ 2 / n k)))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE]
  have := Real.exp_pos (Real.log (1 + a k ^ 2 / n k) * (-(n k + 1) / 2 + 1))
  field_simp

end OMA.Aux1812

open Filter MeasureTheory Set OMA.S_arxiv_1812_10742 OMA.Aux1812 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10742.main := by
  intro ν hν0 hν
  set n : ℕ → ℝ := fun k => (ν k : ℝ) with hndef
  have hn1 : ∀ k, 1 ≤ n k := fun k => by
    simp only [hndef]; exact_mod_cast hν0 k
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hν
  set c : ℕ → ℝ := fun k => 2 * kernelTail (n k) 0 / k with hcdef
  have hc0 : Tendsto c atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)) (fun k => ?_) (fun k => ?_)
    · have := (T0_bounds (hn1 k)).1
      simp only [hcdef]; positivity
    · have := (T0_bounds (hn1 k)).2
      simp only [hcdef]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hcpos : ∀ k, 1 ≤ k → 0 < c k := by
    intro k hk
    have := (T0_bounds (hn1 k)).1
    have : (0:ℝ) < k := by exact_mod_cast hk
    simp only [hcdef]; positivity
  set a : ℕ → ℝ := fun k =>
    @dite _ (∃ y, 0 < y ∧ mills (n k) y = c k) (Classical.propDecidable _)
      (fun h => h.choose) (fun _ => 1) with hadef
  have ha0 : ∀ k, 0 < a k := by
    intro k
    simp only [hadef]
    split_ifs with h
    · exact h.choose_spec.1
    · exact one_pos
  have hL : ∀ Y : ℝ, 0 < Y → 0 < Real.exp (-Y ^ 2 / 2) / (2 * Y) := fun Y hY => by positivity
  have hex : ∀ᶠ k in atTop, ∃ y, 0 < y ∧ mills (n k) y = c k := by
    filter_upwards [hc0.eventually (eventually_lt_nhds (hL 1 one_pos)), eventually_ge_atTop 1]
      with k hck hk
    have hc := hcpos k hk
    set Y2 := max 1 (1 / c k)
    have hY2 : 1 ≤ Y2 := le_max_left _ _
    have hcont : ContinuousOn (mills (n k)) (Icc 1 Y2) :=
      (mills_contOn (hn1 k)).mono (fun y hy => lt_of_lt_of_le one_pos hy.1)
    have hivt := intermediate_value_Icc' hY2 hcont
    have h1 : mills (n k) Y2 ≤ c k := by
      have := (mills_pos_le (hn1 k) (lt_of_lt_of_le one_pos hY2)).2
      have h2 : 1 / Y2 ≤ c k := by
        rw [div_le_iff₀ (lt_of_lt_of_le one_pos hY2)]
        have : 1 / c k ≤ Y2 := le_max_right _ _
        rw [div_le_iff₀ hc] at this
        linarith
      linarith
    have h2 : c k ≤ mills (n k) 1 := by
      have := mills_lower (hn1 k) one_pos (le_refl (1:ℝ))
      linarith
    obtain ⟨y, hy, hyc⟩ := hivt ⟨h1, h2⟩
    exact ⟨y, lt_of_lt_of_le one_pos hy.1, hyc⟩
  have haeq : ∀ᶠ k in atTop, mills (n k) (a k) = c k := by
    filter_upwards [hex] with k hk
    simp only [hadef]
    rw [dif_pos hk]
    exact hk.choose_spec.2
  have hatop : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro Y
    set Y' := max Y 1
    have hY' : 0 < Y' := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [haeq, hc0.eventually (eventually_lt_nhds (hL Y' hY'))] with k hk hck
    by_contra hcon
    replace hcon := not_le.mp hcon
    have := mills_lower (hn1 k) (ha0 k) (le_trans hcon.le (le_max_left Y 1))
    linarith
  refine ⟨a, fun k => (n k + a k ^ 2) / ((n k + 1) * a k), fun k => ?_, fun x => ?_⟩
  · have := ha0 k; have := hn1 k; positivity
  obtain ⟨hstop, hR⟩ := ratio_limit n a hn1 hn ha0 hatop x
  set s : ℕ → ℝ := fun k => a k + (n k + a k ^ 2) / ((n k + 1) * a k) * x with hsdef
  set R : ℕ → ℝ := fun k => mills (n k) (s k) / mills (n k) (a k) with hRdef
  set K : ℕ → ℝ := fun k => (k : ℝ) * (kernelTail (n k) (s k) / (2 * kernelTail (n k) 0)) with hKdef
  have hsinv : Tendsto (fun k => (s k)⁻¹ ^ 2) atTop (nhds 0) := by
    have := (tendsto_inv_atTop_zero.comp hstop).pow 2
    simpa using this
  have hninv : Tendsto (fun k => (n k)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp hn
  have hlo : Tendsto (fun k => R k / (1 + (s k)⁻¹ ^ 2)) atTop (nhds (Real.exp (-x))) := by
    have := hR.div ((tendsto_const_nhds (x := (1:ℝ))).add hsinv) (by norm_num)
    rw [add_zero, div_one] at this
    exact this
  have hhi : Tendsto (fun k => R k * (1 + (n k)⁻¹)) atTop (nhds (Real.exp (-x))) := by
    have := hR.mul ((tendsto_const_nhds (x := (1:ℝ))).add hninv)
    rw [add_zero, mul_one] at this
    exact this
  have hK : Tendsto K atTop (nhds (Real.exp (-x))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    all_goals
      filter_upwards [haeq, eventually_ge_atTop 1, hstop.eventually_gt_atTop 0] with k hk hk1 hsk
      have hT0 := (T0_bounds (hn1 k)).1
      have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
      have hma : 0 < mills (n k) (a k) := (mills_pos_le (hn1 k) (ha0 k)).1
      have hKe : K k = kernelTail (n k) (s k) / mills (n k) (a k) := by
        simp only [hKdef, hk, hcdef]
        field_simp
      have hsand := tail_sandwich (hn1 k) hsk
      have hn0 : 0 < n k := by linarith [hn1 k]
      rw [hKe]
      simp only [hRdef]
    · have e1 : (1 + (s k)⁻¹ ^ 2) = 1 + 1 / s k ^ 2 := by rw [inv_pow, one_div]
      have h0 : 0 < 1 + 1 / s k ^ 2 := by positivity
      rw [e1, div_div, div_le_div_iff₀ (by positivity) hma]
      have := mul_le_mul_of_nonneg_right hsand.2 hma.le
      nlinarith
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ hma hma]
      have h1 := hsand.1
      have hT : kernelTail (n k) (s k) ≤ mills (n k) (s k) * (1 + (n k)⁻¹) := by
        have : kernelTail (n k) (s k) = (n k / (n k + 1) * kernelTail (n k) (s k)) * (1 + (n k)⁻¹) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith
  have hg : Tendsto (fun k : ℕ => (k : ℝ) * -(kernelTail (n k) (s k) / (2 * kernelTail (n k) 0)))
      atTop (nhds (-Real.exp (-x))) := by
    refine hK.neg.congr (fun k => ?_)
    simp only [hKdef]; ring
  have := Real.tendsto_one_add_pow_exp_of_tendsto hg
  refine this.congr (fun k => ?_)
  unfold studentCDF
  simp only [hsdef]
  ring
