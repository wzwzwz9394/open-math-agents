-- Credit: @longvvy
import OMAReductions.R_finance_two_bidder_uniform_auction_R1

open MeasureTheory Set
open OMA.S_finance_two_bidder_uniform_auction (Profile cube IsMechanism revenue)
open OMA.R_finance_two_bidder_uniform_auction_R1 (cube_measurable)

noncomputable section
namespace SeparateAuction

private abbrev Bids := Fin 2 → ℝ
private abbrev I := Icc (0 : ℝ) 1
private abbrev μ : Measure ℝ := volume.restrict I
private abbrev σ : Measure Bids := Measure.pi fun _ : Fin 2 => μ

private instance : IsProbabilityMeasure μ := ⟨by simp [μ, I, Real.volume_Icc]⟩

/-! A scalar DSIC section. The two incentive constraints sandwich each
utility increment. Bisecting the interval halves the total error bound. -/

private theorem envelope (q t : ℝ → ℝ)
    (ic : ∀ u ∈ I, ∀ s ∈ I, u * q s - t s ≤ u * q u - t u)
    (u : ℝ) (hu : u ∈ I) :
    u * q u - t u + t 0 = ∫ s in (0 : ℝ)..u, q s := by
  let U := fun s => s * q s - t s
  have mono : MonotoneOn q I := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    · exact le_of_mul_le_mul_left (by
        linarith [ic a ha b hb, ic b hb a ha] : (b - a) * q a ≤ (b - a) * q b)
        (sub_pos.mpr h)
  have intq (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h : a ≤ b) :
      IntervalIntegrable q volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact mono.mono (Icc_subset_Icc ha.1 hb.2)
  have bound (n : ℕ) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h : a ≤ b) :
      |U b - U a - ∫ s in a..b, q s| ≤ (1 / 2 : ℝ) ^ n * ((b - a) * (q b - q a)) := by
    induction n generalizing a b with
    | zero =>
      have lower := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (c := q a)) (intq a b ha hb h)
        (fun s hs => mono ha (Icc_subset_Icc ha.1 hb.2 hs) hs.1)
      have upper := intervalIntegral.integral_mono_on h
        (intq a b ha hb h) (intervalIntegrable_const (c := q b))
        (fun s hs => mono (Icc_subset_Icc ha.1 hb.2 hs) hb hs.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at lower upper
      rw [abs_le, pow_zero, one_mul]
      dsimp [U]
      constructor <;> linarith [ic a ha b hb, ic b hb a ha]
    | succ n ih =>
      let c := (a + b) / 2
      have ac : a ≤ c := by dsimp [c]; linarith
      have cb : c ≤ b := by dsimp [c]; linarith
      have hc : c ∈ I := ⟨ha.1.trans ac, cb.trans hb.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intq a c ha hc ac) (intq c b hc hb cb),
        show U b - U a - ((∫ s in a..c, q s) + ∫ s in c..b, q s) =
          (U c - U a - ∫ s in a..c, q s) + (U b - U c - ∫ s in c..b, q s) by ring]
      refine (abs_add_le _ _).trans ((add_le_add (ih a c ha hc ac) (ih c b hc hb cb)).trans ?_)
      dsimp [c]
      exact le_of_eq (by ring)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const ((u - 0) * (q u - q 0))
  have he := ge_of_tendsto lim (Filter.Eventually.of_forall fun n =>
    bound n 0 u ⟨le_rfl, zero_le_one⟩ hu hu.1)
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at he
  simpa [U] using he

private theorem ae_unit : ∀ᵐ u ∂μ, u ∈ I := ae_restrict_mem measurableSet_Icc

private theorem scalar_payment (q t : ℝ → ℝ) (mq : Measurable q)
    (hq : ∀ u ∈ I, q u ∈ I)
    (ic : ∀ u ∈ I, ∀ s ∈ I, u * q s - t s ≤ u * q u - t u) :
    (∫ u, t u - t 0 ∂μ) = ∫ u, (2 * u - 1) * q u ∂μ := by
  have iq : Integrable q μ := by
    refine Integrable.of_bound mq.aestronglyMeasurable 1 ?_
    filter_upwards [ae_unit] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hq u hu).1] using (hq u hu).2
  let K : ℝ × ℝ → ℝ := {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => q z.2)
  have ik : Integrable K (μ.prod μ) :=
    (iq.comp_snd μ).indicator (measurableSet_le measurable_snd measurable_fst)
  have left (u : ℝ) (hu : u ∈ I) :
      (∫ s, K (u, s) ∂μ) = ∫ s in (0 : ℝ)..u, q s := by
    change (∫ s, (Iic u).indicator q s ∂μ) = _
    have h : Iic u ∩ I = Icc 0 u := by
      ext s
      exact ⟨fun hs => ⟨hs.2.1, hs.1⟩, fun hs => ⟨hs.2, hs.1, hs.2.trans hu.2⟩⟩
    rw [integral_indicator measurableSet_Iic, μ, Measure.restrict_restrict measurableSet_Iic,
      h, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu.1]
  have right (s : ℝ) (hs : s ∈ I) :
      (∫ u, K (u, s) ∂μ) = (1 - s) * q s := by
    change (∫ u, (Ici s).indicator (fun _ => q s) u ∂μ) = _
    have h : Ici s ∩ I = Icc s 1 := by
      ext u
      exact ⟨fun hu => ⟨hu.1, hu.2.2⟩, fun hu => ⟨hu.1, hs.1.trans hu.1, hu.2⟩⟩
    rw [integral_indicator measurableSet_Ici, μ, Measure.restrict_restrict measurableSet_Ici,
      h, setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hs.2), smul_eq_mul]
  have iu : Integrable (fun u => u * q u) μ := by
    refine Integrable.of_bound (measurable_id.mul mq).aestronglyMeasurable 1 ?_
    filter_upwards [ae_unit] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 (hq u hu).1)]
    exact mul_le_one₀ hu.2 (hq u hu).1 (hq u hu).2
  calc
    _ = ∫ u, u * q u - (∫ s, K (u, s) ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_unit] with u hu
      rw [left u hu, ← envelope q t ic u hu]
      ring
    _ = ∫ s, s * q s - (∫ u, K (u, s) ∂μ) ∂μ := by
      rw [integral_sub iu ik.integral_prod_left, integral_sub iu ik.integral_prod_right,
        ← integral_prod K ik, ← integral_prod_symm K ik]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_unit] with s hs
      rw [right s hs]
      ring

/-! One item with two independent bids. -/

private def Box (b : Bids) : Prop := ∀ i, b i ∈ I

private theorem zero_mem : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩

private theorem ae_box : ∀ᵐ b ∂σ, Box b :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin 2 => μ) i).quasiMeasurePreserving.ae ae_unit

private theorem box_update {b : Bids} (hb : Box b) (i : Fin 2) {u : ℝ} (hu : u ∈ I) :
    Box (Function.update b i u) := by
  intro k
  by_cases h : k = i
  · simpa only [h, Function.update_self] using hu
  · rw [Function.update_of_ne h]
    exact hb k

private def pair (u w : ℝ) : Bids := MeasurableEquiv.finTwoArrow.symm (u, w)

private theorem int_pair {f : Bids → ℝ} (hf : Integrable f σ) :
    (∫ b, f b ∂σ) = ∫ u, ∫ w, f (pair u w) ∂μ ∂μ := by
  have h := (measurePreserving_finTwoArrow μ).symm _
  rw [← h.integral_comp' f]
  exact integral_prod _ (h.integrable_comp_of_integrable hf)

private theorem int_pair_rev {f : Bids → ℝ} (hf : Integrable f σ) :
    (∫ b, f b ∂σ) = ∫ w, ∫ u, f (pair u w) ∂μ ∂μ := by
  have h := (measurePreserving_finTwoArrow μ).symm _
  rw [← h.integral_comp' f]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hf)

private structure Sale (a p : Bids → Bids) : Prop where
  ma : Measurable a
  mp : Measurable p
  range : ∀ b, Box b → Box (a b)
  feasible : ∀ b, Box b → a b 0 + a b 1 ≤ 1
  ic : ∀ b, Box b → ∀ i, ∀ s ∈ I,
    b i * a (Function.update b i s) i - p (Function.update b i s) i ≤
    b i * a b i - p b i

private def charge (p : Bids → Bids) (i : Fin 2) (b : Bids) : ℝ :=
  p b i - p (Function.update b i 0) i

private def virt (a : Bids → Bids) (i : Fin 2) (b : Bids) : ℝ :=
  (2 * b i - 1) * a b i

variable {a p : Bids → Bids}

private theorem Sale.int_charge (h : Sale a p) (i : Fin 2) : Integrable (charge p i) σ := by
  have m : Measurable (fun b : Bids => Function.update b i 0) := by
    apply measurable_pi_lambda
    intro k
    by_cases hk : k = i
    · simp only [hk, Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne hk]
      exact measurable_pi_apply k
  have mp := (measurable_pi_apply i).comp h.mp
  refine Integrable.of_bound (mp.sub (mp.comp m)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_box] with b hb
  have lo := h.ic _ (box_update hb i zero_mem) i (b i) (hb i)
  rw [Function.update_self, Function.update_idem, Function.update_eq_self] at lo
  have hi := h.ic b hb i 0 zero_mem
  rw [Real.norm_eq_abs, charge, abs_le]
  have hl := mul_nonneg (hb i).1 (h.range _ (box_update hb i zero_mem) i).1
  have hr := mul_le_one₀ (hb i).2 (h.range b hb i).1 (h.range b hb i).2
  constructor <;> linarith

private theorem Sale.int_virt (h : Sale a p) (i : Fin 2) : Integrable (virt a i) σ := by
  have m : Measurable (virt a i) :=
    ((measurable_const.mul (measurable_pi_apply i)).sub measurable_const).mul
      ((measurable_pi_apply i).comp h.ma)
  refine Integrable.of_bound m.aestronglyMeasurable 1 ?_
  filter_upwards [ae_box] with b hb
  rw [Real.norm_eq_abs, virt, abs_mul, abs_of_nonneg (h.range b hb i).1]
  refine mul_le_one₀ ?_ (h.range b hb i).1 (h.range b hb i).2
  rw [abs_le]
  constructor <;> linarith [(hb i).1, (hb i).2]

private theorem Sale.payment (h : Sale a p) (i : Fin 2) :
    (∫ b, charge p i b ∂σ) = ∫ b, virt a i b ∂σ := by
  have sec (b : Bids) (hb : Box b) :
      (∫ u, charge p i (Function.update b i u) ∂μ) =
        ∫ u, virt a i (Function.update b i u) ∂μ := by
    simp only [charge, virt, Function.update_self, Function.update_idem]
    refine scalar_payment (fun u => a (Function.update b i u) i)
      (fun u => p (Function.update b i u) i)
      ((measurable_pi_apply i).comp (h.ma.comp (measurable_update b)))
      (fun u hu => h.range _ (box_update hb i hu) i) ?_
    intro u hu s hs
    simpa only [Function.update_self, Function.update_idem] using
      h.ic _ (box_update hb i hu) i s hs
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [int_pair_rev (h.int_charge 0), int_pair_rev (h.int_virt 0)]
    apply integral_congr_ae
    filter_upwards [ae_unit] with w hw
    have he (u : ℝ) : Function.update (pair 0 w) 0 u = pair u w := by
      funext k
      fin_cases k <;> rfl
    have hb : Box (pair 0 w) := by
      intro k
      fin_cases k
      · exact zero_mem
      · exact hw
    simpa only [he] using sec _ hb
  · rw [int_pair (h.int_charge 1), int_pair (h.int_virt 1)]
    apply integral_congr_ae
    filter_upwards [ae_unit] with u hu
    have he (w : ℝ) : Function.update (pair u 0) 1 w = pair u w := by
      funext k
      fin_cases k <;> rfl
    have hb : Box (pair u 0) := by
      intro k
      fin_cases k
      · exact hu
      · exact zero_mem
    simpa only [he] using sec _ hb

/-! Integrating the optimal virtual surplus. With the first bid fixed
the inner integral is the square of the higher of that bid and the reserve. -/

private def best (b : Bids) : ℝ := 2 * max (max (b 0) (1 / 2)) (b 1) - 1

private theorem int_best : Integrable best σ := by
  have m : Measurable best := by unfold best; fun_prop
  refine Integrable.of_bound m.aestronglyMeasurable 1 ?_
  filter_upwards [ae_box] with b hb
  have l : (1 : ℝ) / 2 ≤ max (max (b 0) (1 / 2)) (b 1) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have r : max (max (b 0) (1 / 2)) (b 1) ≤ 1 :=
    max_le (max_le (hb 0).2 (by norm_num)) (hb 1).2
  rw [Real.norm_eq_abs, best, abs_le]
  constructor <;> linarith

private theorem unit_integral (f : ℝ → ℝ) :
    (∫ u, f u ∂μ) = ∫ u in (0 : ℝ)..1, f u := by
  rw [μ, I, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private theorem inner_best (c : ℝ) (hc : c ∈ I) :
    (∫ w, 2 * max c w - 1 ∂μ) = c ^ 2 := by
  have h : Continuous (fun w : ℝ => 2 * max c w - 1) := by fun_prop
  rw [unit_integral, ← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 c) (h.intervalIntegrable c 1)]
  have l : (∫ w in (0 : ℝ)..c, 2 * max c w - 1) = ∫ _ in (0 : ℝ)..c, 2 * c - 1 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc.1
    intro w hw
    simp only [max_eq_left hw.2.le]
  have r : (∫ w in c..1, 2 * max c w - 1) = ∫ w in c..1, 2 * w - 1 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc.2
    intro w hw
    simp only [max_eq_right hw.1.le]
  rw [l, r, intervalIntegral.integral_const, intervalIntegral.integral_sub
    ((show Continuous (fun w : ℝ => 2 * w) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

private theorem best_value : (∫ b, best b ∂σ) = 5 / 12 := by
  rw [int_pair int_best]
  calc
    _ = ∫ u, (max u (1 / 2)) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_unit] with u hu
      exact inner_best (max u (1 / 2))
        ⟨hu.1.trans (le_max_left _ _), max_le hu.2 (by norm_num)⟩
    _ = _ := by
      have h : Continuous (fun u : ℝ => (max u (1 / 2)) ^ 2) := by fun_prop
      rw [unit_integral, ← intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable 0 (1 / 2)) (h.intervalIntegrable (1 / 2) 1)]
      have l : (∫ u in (0 : ℝ)..(1 / 2), (max u (1 / 2)) ^ 2) =
          ∫ _ in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) ^ 2 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        simp only [max_eq_right hu.2.le]
      have r : (∫ u in (1 / 2 : ℝ)..1, (max u (1 / 2)) ^ 2) =
          ∫ u in (1 / 2 : ℝ)..1, u ^ 2 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        simp only [max_eq_left hu.1.le]
      rw [l, r, intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      norm_num

private def total (p : Bids → Bids) (b : Bids) : ℝ := charge p 0 b + charge p 1 b

private theorem Sale.int_total (h : Sale a p) : Integrable (total p) σ :=
  (h.int_charge 0).add (h.int_charge 1)

private theorem Sale.total_eq (h : Sale a p) :
    (∫ b, total p b ∂σ) = ∫ b, virt a 0 b + virt a 1 b ∂σ := by
  unfold total
  rw [integral_add (h.int_charge 0) (h.int_charge 1), h.payment, h.payment,
    integral_add (h.int_virt 0) (h.int_virt 1)]

private theorem Sale.total_le (h : Sale a p) : (∫ b, total p b ∂σ) ≤ 5 / 12 := by
  rw [h.total_eq, ← best_value]
  refine integral_mono_ae ((h.int_virt 0).add (h.int_virt 1)) int_best ?_
  filter_upwards [ae_box] with b hb
  have l : max (b 0) (1 / 2) ≤ max (max (b 0) (1 / 2)) (b 1) := le_max_left _ _
  have h0 : 2 * b 0 - 1 ≤ best b := by
    unfold best
    linarith [le_max_left (b 0) (1 / 2)]
  have h1 : 2 * b 1 - 1 ≤ best b := by
    unfold best
    linarith [le_max_right (max (b 0) (1 / 2)) (b 1)]
  have hn : 0 ≤ best b := by
    unfold best
    linarith [le_max_right (b 0) (1 / 2)]
  calc
    _ ≤ best b * a b 0 + best b * a b 1 :=
      add_le_add (mul_le_mul_of_nonneg_right h0 (h.range b hb 0).1)
        (mul_le_mul_of_nonneg_right h1 (h.range b hb 1).1)
    _ ≤ best b := by
      rw [← mul_add]
      exact mul_le_of_le_one_right hn (h.feasible b hb)

/-! Projecting the four-dimensional cube to one item's pair of bids. -/

private def col (j : Fin 2) (v : Profile) : Bids := fun i => v i j

private theorem col_mp (j : Fin 2) :
    MeasurePreserving (col j) (volume.restrict cube) σ := by
  have hc : cube = univ.pi (fun _ : Fin 2 => univ.pi (fun _ : Fin 2 => I)) := by
    ext v
    simp only [cube, mem_ofPred_eq, mem_pi, mem_univ, true_implies, I]
  have hs : (volume : Measure Bids).restrict (univ.pi (fun _ : Fin 2 => I)) = σ :=
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) _
  have hv : (volume : Measure Profile).restrict cube =
      Measure.pi (fun _ : Fin 2 => σ) := by
    rw [hc]
    change (Measure.pi (fun _ : Fin 2 => (volume : Measure Bids))).restrict _ = _
    rw [Measure.restrict_pi_pi]
    simp only [hs]
  rw [hv]
  exact measurePreserving_pi (fun _ : Fin 2 => σ) (fun _ : Fin 2 => μ)
    (f := fun _ => Function.eval j) (fun _ => measurePreserving_eval (fun _ : Fin 2 => μ) j)

private theorem col_int (j : Fin 2) {f : Bids → ℝ} (hf : Integrable f σ) :
    (∫ v in cube, f (col j v)) = ∫ b, f b ∂σ := by
  have h := col_mp j
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

private def receipts (P : Fin 2 → Bids → Bids) (v : Profile) : ℝ :=
  total (P 0) (col 0 v) + total (P 1) (col 1 v)

private theorem receipts_int {A P : Fin 2 → Bids → Bids} (h : ∀ j, Sale (A j) (P j)) :
    IntegrableOn (receipts P) cube ∧
    (∫ v in cube, receipts P v) = (∫ b, total (P 0) b ∂σ) + ∫ b, total (P 1) b ∂σ := by
  have hi (j : Fin 2) : IntegrableOn (fun v => total (P j) (col j v)) cube :=
    (col_mp j).integrable_comp_of_integrable (h j).int_total
  refine ⟨(hi 0).add (hi 1), ?_⟩
  unfold receipts
  rw [integral_add (hi 0) (hi 1), col_int 0 (h 0).int_total, col_int 1 (h 1).int_total]

private theorem col_update (v : Profile) (i : Fin 2) (w : Bids) (j : Fin 2) :
    col j (Function.update v i w) = Function.update (col j v) i (w j) := by
  funext k
  unfold col
  by_cases h : k = i
  · simp only [h, Function.update_self]
  · simp only [Function.update_of_ne h]

private theorem cube_update {v : Profile} (hv : v ∈ cube) (i : Fin 2)
    {w : Bids} (hw : Box w) : Function.update v i w ∈ cube := by
  intro k j
  by_cases h : k = i
  · rw [h, Function.update_self]
    exact hw j
  · rw [Function.update_of_ne h]
    exact hv k j

private theorem cancel_other (j : Fin 2) (f g : Fin 2 → ℝ)
    (h : ∑ k, f k ≤ ∑ k, g k) (e : ∀ k, k ≠ j → f k = g k) : f j ≤ g j := by
  have he : ∑ k, (f k - g k) = f j - g j := by
    apply Finset.sum_eq_single j
    · intro k _ hk
      rw [e k hk, sub_self]
    · simp
  rw [Finset.sum_sub_distrib] at he
  exact sub_nonpos.mp (he ▸ sub_nonpos.mpr h : f j - g j ≤ 0)

variable {x : Profile → Fin 2 → Fin 2 → ℝ} {pay : Profile → Fin 2 → ℝ}
  {A P : Fin 2 → Bids → Bids}

private def Splits (x : Profile → Fin 2 → Fin 2 → ℝ) (pay : Profile → Fin 2 → ℝ)
    (A P : Fin 2 → Bids → Bids) : Prop :=
  ∀ v ∈ cube, (∀ i j, x v i j = A j (col j v) i) ∧
    (∀ i, pay v i = ∑ j, P j (col j v) i)

private theorem extract_sale (hm : IsMechanism x pay)
    (hmaps : ∀ j, Measurable (A j) ∧ Measurable (P j)) (hs : Splits x pay A P)
    (j : Fin 2) : Sale (A j) (P j) := by
  let V : Bids → Profile := fun b i _ => b i
  have good (b : Bids) (hb : Box b) : V b ∈ cube := fun i _ => hb i
  have cv (b : Bids) (k : Fin 2) : col k (V b) = b := rfl
  have ax (b : Bids) (hb : Box b) (i : Fin 2) : x (V b) i j = A j b i :=
    (hs _ (good b hb)).1 i j
  refine ⟨(hmaps j).1, (hmaps j).2, ?_, ?_, ?_⟩
  · intro b hb i
    rw [← ax b hb i]
    exact (hm.2.2.2 _ (good b hb)).1 i j
  · intro b hb
    rw [← ax b hb 0, ← ax b hb 1]
    exact (hm.2.2.2 _ (good b hb)).2.1 j
  · intro b hb i s hsi
    let w : Bids := Function.update (V b i) j s
    have hw : Box w := box_update (fun _ => hb i : Box (V b i)) j hsi
    let z := Function.update (V b) i w
    have hz : z ∈ cube := cube_update (good b hb) i hw
    let F := fun (y : Profile) (k : Fin 2) => b i * A k (col k y) i - P k (col k y) i
    have util (y : Profile) (hy : y ∈ cube) :
        (∑ k, V b i k * x y i k) - pay y i = ∑ k, F y k := by
      rw [(hs y hy).2 i, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [(hs y hy).1 i k]
    have h := (hm.2.2.2 _ (good b hb)).2.2.1 i w hw
    rw [util z hz, util _ (good b hb)] at h
    have other (k : Fin 2) (hk : k ≠ j) : F z k = F (V b) k := by
      have e : col k z = col k (V b) := by
        rw [col_update, cv]
        change Function.update b i (Function.update (V b i) j s k) = b
        rw [Function.update_of_ne hk]
        exact Function.update_eq_self i b
      simp only [F, e]
    have h' := cancel_other j _ _ h other
    have e : col j z = Function.update b i s := by
      simp only [z, col_update, w, Function.update_self, cv]
    simpa only [F, e, cv] using h'

-- Joint IR at the all-zero type controls the sum of the two baseline
-- payments, even if one of the item payment maps has a positive offset.
private theorem pay_le_receipts (hm : IsMechanism x pay) (hs : Splits x pay A P)
    (v : Profile) (hv : v ∈ cube) : pay v 0 + pay v 1 ≤ receipts P v := by
  have h (i : Fin 2) :
      pay v i ≤ charge (P 0) i (col 0 v) + charge (P 1) i (col 1 v) := by
    have hz := cube_update hv i (w := 0) (fun _ => zero_mem)
    have ir := (hm.2.2.2 _ hz).2.2.2 i
    rw [(hs _ hz).2 i] at ir
    simp only [Function.update_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Fin.sum_univ_two, col_update] at ir
    rw [(hs v hv).2 i, Fin.sum_univ_two]
    unfold charge
    linarith
  unfold receipts total
  linarith [h 0, h 1]

private theorem upper (hm : IsMechanism x pay)
    (hmaps : ∀ j, Measurable (A j) ∧ Measurable (P j)) (hs : Splits x pay A P) :
    revenue pay ≤ 5 / 6 := by
  have sales := extract_sale hm hmaps hs
  obtain ⟨hi, he⟩ := receipts_int sales
  have vol : volume cube = 1 := by
    have h : σ univ = 1 := measure_univ
    rw [← (col_mp 0).map_eq, Measure.map_apply (col_mp 0).measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ] at h
    exact h
  have ip : IntegrableOn (fun v => pay v 0 + pay v 1) cube := by
    obtain ⟨M, hM⟩ := hm.2.2.1
    refine IntegrableOn.of_bound (by simp [vol])
      (((measurable_pi_apply 0).comp hm.2.1).add
        ((measurable_pi_apply 1).comp hm.2.1)).aestronglyMeasurable (M + M) ?_
    filter_upwards [ae_restrict_mem cube_measurable] with v hv
    exact (norm_add_le _ _).trans (add_le_add (hM v hv 0) (hM v hv 1))
  calc
    revenue pay ≤ ∫ v in cube, receipts P v :=
      setIntegral_mono_on ip hi cube_measurable (pay_le_receipts hm hs)
    _ ≤ 5 / 6 := by
      rw [he]
      linarith [(sales 0).total_le, (sales 1).total_le]

/-! Second price with reserve 1/2. Bidder zero wins a tie at or above
the reserve. At the threshold either outcome gives utility zero. -/

private def alloc (b : Bids) (i : Fin 2) : ℝ :=
  if i = 0 then
    if 1 / 2 ≤ b 0 ∧ b 1 ≤ b 0 then 1 else 0
  else
    if 1 / 2 ≤ b 1 ∧ b 0 < b 1 then 1 else 0

private def price (b : Bids) (i : Fin 2) : ℝ :=
  if i = 0 then max (b 1) (1 / 2) else max (b 0) (1 / 2)

private def fee (b : Bids) (i : Fin 2) : ℝ := price b i * alloc b i

private theorem alloc_meas : Measurable alloc := by
  apply measurable_pi_lambda
  intro i
  unfold alloc
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact Measurable.ite
      ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)))
      measurable_const measurable_const
  · simp only [if_neg hi]
    exact Measurable.ite
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)))
      measurable_const measurable_const

private theorem fee_meas : Measurable fee := by
  apply measurable_pi_lambda
  intro i
  have mp : Measurable (fun b => price b i) := by
    unfold price
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop
  exact mp.mul ((measurable_pi_apply i).comp alloc_meas)

private theorem threshold (b : Bids) (i : Fin 2) :
    (alloc b i = 0 ∧ b i ≤ price b i) ∨ (alloc b i = 1 ∧ price b i ≤ b i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · by_cases h : 1 / 2 ≤ b 0 ∧ b 1 ≤ b 0
    · exact Or.inr ⟨by simp [alloc, -one_div, h], max_le h.2 h.1⟩
    · refine Or.inl ⟨by simp [alloc, -one_div, h], ?_⟩
      change b 0 ≤ max (b 1) (1 / 2)
      by_contra! hx
      exact h ⟨((max_lt_iff.mp hx).2).le, ((max_lt_iff.mp hx).1).le⟩
  · by_cases h : 1 / 2 ≤ b 1 ∧ b 0 < b 1
    · exact Or.inr ⟨by simp [alloc, -one_div, h], max_le h.2.le h.1⟩
    · refine Or.inl ⟨by simp [alloc, -one_div, h], ?_⟩
      change b 1 ≤ max (b 0) (1 / 2)
      by_contra! hx
      exact h ⟨((max_lt_iff.mp hx).2).le, (max_lt_iff.mp hx).1⟩

private theorem binary (b : Bids) (i : Fin 2) : alloc b i = 0 ∨ alloc b i = 1 :=
  (threshold b i).imp And.left And.left

private theorem utility (b : Bids) (i : Fin 2) :
    b i * alloc b i - fee b i = max 0 (b i - price b i) := by
  unfold fee
  rcases threshold b i with ⟨h, hle⟩ | ⟨h, hle⟩
  · rw [h, max_eq_left (sub_nonpos.mpr hle), mul_zero, mul_zero, sub_zero]
  · rw [h, max_eq_right (sub_nonneg.mpr hle), mul_one, mul_one]

private theorem fee_zero (b : Bids) (i : Fin 2) : fee (Function.update b i 0) i = 0 := by
  have hp : 0 < price (Function.update b i 0) i := by
    unfold price
    split <;> exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hu := utility (Function.update b i 0) i
  rw [Function.update_self, max_eq_left (sub_nonpos.mpr hp.le), zero_mul] at hu
  exact sub_eq_zero.mp hu |>.symm

private theorem efficient (b : Bids) :
    alloc b 0 + alloc b 1 ≤ 1 ∧ virt alloc 0 b + virt alloc 1 b = best b := by
  unfold virt best
  rcases le_or_gt (b 1) (b 0) with h | h
  · rw [max_eq_left (h.trans (le_max_left (b 0) (1 / 2)))]
    have e1 : alloc b 1 = 0 := by simp [alloc, not_lt.mpr h]
    by_cases hr : 1 / 2 ≤ b 0
    · have e0 : alloc b 0 = 1 := by simp [alloc, -one_div, hr, h]
      rw [e0, e1, max_eq_left hr]
      simp
    · have e0 : alloc b 0 = 0 := by simp [alloc, -one_div, hr]
      rw [e0, e1, max_eq_right (le_of_not_ge hr)]
      norm_num
  · have e0 : alloc b 0 = 0 := by simp [alloc, not_le.mpr h]
    by_cases hr : 1 / 2 ≤ b 1
    · have e1 : alloc b 1 = 1 := by simp [alloc, -one_div, hr, h]
      rw [e0, e1, max_eq_right (max_le h.le hr)]
      simp
    · have e1 : alloc b 1 = 0 := by simp [alloc, -one_div, hr]
      rw [e0, e1, max_eq_right (h.le.trans (le_of_not_ge hr)),
        max_eq_left (le_of_not_ge hr)]
      norm_num

private theorem reserve_sale : Sale alloc fee := by
  refine ⟨alloc_meas, fee_meas, ?_, fun b _ => (efficient b).1, ?_⟩
  · intro b _ i
    rcases binary b i with h | h <;> rw [h]
    · exact zero_mem
    · exact ⟨zero_le_one, le_rfl⟩
  · intro b _ i s _
    have same : price (Function.update b i s) i = price b i := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    rw [utility, fee, same, ← sub_mul]
    rcases binary (Function.update b i s) i with h | h
    · rw [h, mul_zero]
      exact le_max_left _ _
    · rw [h, mul_one]
      exact le_max_right _ _

private theorem reserve_value : (∫ b, total fee b ∂σ) = 5 / 12 := by
  rw [reserve_sale.total_eq, ← best_value]
  exact integral_congr_ae (Filter.Eventually.of_forall fun b => (efficient b).2)

private def awards (v : Profile) (i j : Fin 2) : ℝ := alloc (col j v) i

private def bills (v : Profile) (i : Fin 2) : ℝ := ∑ j, fee (col j v) i

private theorem fee_bound (b : Bids) (hb : Box b) (i : Fin 2) : |fee b i| ≤ 1 := by
  have hp : price b i ∈ I := by
    unfold price
    split
    · exact ⟨(hb 1).1.trans (le_max_left _ _), max_le (hb 1).2 (by norm_num)⟩
    · exact ⟨(hb 0).1.trans (le_max_left _ _), max_le (hb 0).2 (by norm_num)⟩
  unfold fee
  rcases binary b i with h | h
  · rw [h, mul_zero, abs_zero]
    exact zero_le_one
  · rw [h, mul_one, abs_of_nonneg hp.1]
    exact hp.2

private theorem mechanism : IsMechanism awards bills := by
  have mc (j : Fin 2) : Measurable (col j) := (col_mp j).measurable
  refine ⟨?_, ?_, ⟨2, ?_⟩, ?_⟩
  · apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply i).comp (alloc_meas.comp (mc j))
  · apply measurable_pi_lambda
    intro i
    unfold bills
    simp only [Fin.sum_univ_two]
    exact ((measurable_pi_apply i).comp (fee_meas.comp (mc 0))).add
      ((measurable_pi_apply i).comp (fee_meas.comp (mc 1)))
  · intro v hv i
    have h (j : Fin 2) := fee_bound (col j v) (fun k => hv k j) i
    rw [bills, Fin.sum_univ_two]
    exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans (by norm_num))
  · intro v hv
    have hb (j : Fin 2) : Box (col j v) := fun k => hv k j
    refine ⟨fun i j => reserve_sale.range _ (hb j) i, fun j => reserve_sale.feasible _ (hb j),
      ?_, ?_⟩
    · intro i w hw
      unfold bills awards
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [col_update]
      exact reserve_sale.ic _ (hb j) i _ (hw j)
    · intro i
      unfold bills awards
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro j _
      exact (le_max_left _ _).trans_eq (utility (col j v) i).symm

private theorem attained : revenue bills = 5 / 6 := by
  have h := (receipts_int (A := fun _ => alloc) (P := fun _ => fee)
    (fun _ => reserve_sale)).2
  calc
    revenue bills = ∫ v in cube, receipts (fun _ => fee) v := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [bills, Fin.sum_univ_two, receipts, total, charge, fee_zero, sub_zero]
      ring
    _ = 5 / 6 := by rw [h, reserve_value]; norm_num

end SeparateAuction

open SeparateAuction

theorem OMA.solution : OMA.R_finance_two_bidder_uniform_auction_R1.H1 := by
  constructor
  · rintro x pay hm ⟨a, p, hmaps, hs⟩
    exact upper hm hmaps hs
  · exact ⟨awards, bills, mechanism, fun v _ i j => binary (col j v) i,
      ⟨fun _ => alloc, fun _ => fee, fun _ => ⟨alloc_meas, fee_meas⟩,
        fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩, attained⟩

end
