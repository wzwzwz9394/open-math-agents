import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R2
/-! Boundary lengths of the petals of the model lemniscate. -/
open Polynomial ENNReal Erdos1044 MeasureTheory Set Real
open scoped ComplexConjugate
noncomputable section

namespace Petal
def base (t : ℝ) := 1 + Complex.exp (t * Complex.I)
def speed (n : ℕ) (t : ℝ) := ‖base t‖ ^ ((n : ℝ)⁻¹ - 1) / (n : ℝ)

lemma sq (t : ℝ) : ‖base t‖ ^ 2 = 2 + 2 * cos t := by
  rw [← Complex.normSq_eq_norm_sq, base, Complex.normSq_add,
    Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  simp [Complex.exp_ofReal_mul_I_re]
  ring

lemma evenSpeed (n : ℕ) (t : ℝ) : speed n (-t) = speed n t := by
  have h : ‖base (-t)‖ = ‖base t‖ := by
    have e := sq (-t)
    rw [cos_neg, ← sq] at e
    nlinarith [norm_nonneg (base t), norm_nonneg (base (-t))]
  simp [speed, h]

lemma sp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ speed n t := by unfold speed; positivity

open intervalIntegral

lemma estimate (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (speed n) volume (-π) π ∧
    (∫ t in (-π)..π, speed n t) ≤ 2 * π := by
  have hp := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let a := (n : ℝ)⁻¹ - 1
  have ha : -1 < a := by unfold a; linarith [show 0 < (n : ℝ)⁻¹ by positivity]
  have ha' : a ≤ 0 := sub_nonpos.mpr (inv_le_one_of_one_le₀ hn')
  let g := fun t : ℝ => (π - t) ^ a / π ^ a / n
  have hg : IntervalIntegrable g volume 0 π := by
    have h := (intervalIntegrable_rpow' (a := 0) (b := π) ha).comp_sub_left π
    simp only [sub_zero, sub_self] at h
    exact (h.symm.div_const _).div_const _
  have hle : ∀ t ∈ Ioo 0 π, speed n t ≤ g t := by
    intro t ht
    have ht' := ht.2
    have ht0 := ht.1
    have hc := one_sub_mul_le_cos (x := t / 2) (by linarith) (by linarith)
    have hb : (π - t) / π ≤ 2 * cos (t / 2) := by
      have e : (π - t) / π = 1 - 2 / π * (t / 2) := by field_simp
      linarith [show 0 < (π - t) / π by positivity]
    have hs := sq t
    rw [show cos t = 2 * cos (t / 2) ^ 2 - 1 by
      simpa only [show 2 * (t / 2) = t by ring] using cos_two_mul (t / 2)] at hs
    have hnorm : (π - t) / π ≤ ‖base t‖ := by
      apply hb.trans
      nlinarith [norm_nonneg (base t)]
    unfold speed g
    rw [← Real.div_rpow (by linarith : 0 ≤ π - t) hp.le]
    exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) hnorm ha') (by positivity)
  have hi : IntervalIntegrable (speed n) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le] at hg ⊢
    refine hg.mono' ?_ ?_
    · unfold speed base
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simpa [Real.norm_of_nonneg (sp_nonneg n t)] using hle t ht
  have hj : IntervalIntegrable (speed n) volume (-π) 0 := by
    simpa [evenSpeed] using (hi.comp_sub_left 0).symm
  refine ⟨hj.trans hi, ?_⟩
  have he := integral_comp_neg (a := 0) (b := π) (speed n)
  simp only [evenSpeed, neg_zero] at he
  rw [← integral_add_adjacent_intervals hj hi, ← he]
  have eg : (∫ t in (0 : ℝ)..π, g t) = π := by
    unfold g
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div, integral_comp_sub_left (fun x : ℝ => x ^ a),
      sub_self, sub_zero, integral_rpow (Or.inl ha), Real.zero_rpow (by linarith),
      sub_zero, Real.rpow_add hp, Real.rpow_one, show a + 1 = (n : ℝ)⁻¹ by unfold a; ring]
    have : 0 < π ^ a := by positivity
    field_simp
  linarith [integral_mono_on_of_le_Ioo hp.le hi hg hle]

lemma arc (n : ℕ) (hi : IntervalIntegrable (speed n) volume (-π) π)
    (f d : ℝ → ℂ) (hd : ContinuousOn d (Ioo (-π) π))
    (hf : ∀ t ∈ Ioo (-π) π, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Ioo (-π) π, ‖d t‖ = speed n t) :
    Erdos1041.length (f '' Ioo (-π) π) ≤ ENNReal.ofReal (∫ t in (-π)..π, speed n t) := by
  let S := Ioo (-π) π
  let A := fun x => ∫ t in (-π)..x, speed n t
  have hp := pi_pos
  have ia (x : ℝ) (hx : x ∈ S) : IntervalIntegrable (speed n) volume (-π) x := by
    apply hi.mono_set
    rw [uIcc_of_le hx.1.le, uIcc_of_le (by linarith : -π ≤ π)]
    exact Icc_subset_Icc_right hx.2.le
  have step (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (h : x ≤ y) :
      dist (f y) (f x) ≤ dist (A y) (A x) := by
    have sub : uIcc x y ⊆ S := by
      rw [uIcc_of_le h]
      exact fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
    have e := integral_eq_sub_of_hasDerivAt (fun t ht => hf t (sub ht))
      ((hd.mono sub).intervalIntegrable)
    have j := integral_add_adjacent_intervals (ia x hx) ((ia x hx).symm.trans (ia y hy))
    rw [dist_eq_norm, ← e, Real.dist_eq]
    refine (intervalIntegral.norm_integral_le_integral_norm h).trans ?_
    rw [intervalIntegral.integral_congr (g := speed n) (fun t ht => hs t (sub ht))]
    apply le_trans _ (le_abs_self _)
    unfold A
    linarith
  have ctr (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      dist (f x) (f y) ≤ dist (A x) (A y) := by
    rcases le_total y x with h|h
    · exact step y hy x hx h
    rw [dist_comm, dist_comm (A x)]
    exact step x hx y hy h
  let B := A '' S
  let r := Function.invFunOn A S
  have hr (x : ℝ) (hx : x ∈ B) : r x ∈ S ∧ A (r x) = x :=
    Function.invFunOn_pos hx
  have lip : LipschitzOnWith 1 (f ∘ r) B := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [(hr x hx).2, (hr y hy).2] using ctr _ (hr x hx).1 _ (hr y hy).1
  have sub : f '' S ⊆ (f ∘ r) '' B := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hr (A x) ⟨x,hx,rfl⟩
    refine ⟨A x, ⟨x,hx,rfl⟩, dist_le_zero.mp ?_⟩
    exact (ctr _ h.1 x hx).trans (by simp [h.2])
  have sb : B ⊆ Icc 0 (A π) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨intervalIntegral.integral_nonneg hx.1.le (fun t _ => sp_nonneg n t),
      integral_mono_interval le_rfl hx.1.le hx.2.le
        (Filter.Eventually.of_forall (sp_nonneg n)) hi⟩
  unfold Erdos1041.length
  refine (measure_mono sub).trans ((lip.hausdorffMeasure_image_le zero_le_one).trans ?_)
  rw [hausdorffMeasure_real, ENNReal.rpow_one, ENNReal.coe_one, one_mul]
  exact (measure_mono sb).trans (by rw [Real.volume_Icc, sub_zero])

def curve (n : ℕ) (c : ℂ) (t : ℝ) := c * base t ^ (n : ℂ)⁻¹

lemma curve_bound (n : ℕ) (hn : 0 < n) (c : ℂ) (hc : ‖c‖ = 1) :
    Erdos1041.length (curve n c '' Ioo (-π) π) ≤ ENNReal.ofReal (∫ t in (-π)..π, speed n t) := by
  have slit (t : ℝ) (ht : t ∈ Ioo (-π) π) : base t ∈ Complex.slitPlane := by
    left
    simp only [base, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have h := cos_pos_of_mem_Ioo (x := t / 2) (by constructor <;> linarith [ht.1,ht.2])
    have e := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at e
    nlinarith
  let d := fun t : ℝ => c * ((n : ℂ)⁻¹ * base t ^ ((n : ℂ)⁻¹ - 1) *
    (Complex.exp (t * Complex.I) * (1 * Complex.I)))
  apply arc n (estimate n hn).1 _ d
  · have hb : Continuous (base) := by unfold base; fun_prop
    exact continuousOn_const.mul ((continuousOn_const.mul
      (hb.continuousOn.cpow continuousOn_const slit)).mul (by fun_prop))
  · intro t ht
    exact (((((hasDerivAt_id' (t : ℂ)).mul_const Complex.I).cexp).const_add 1).cpow_const
      (c := (n : ℂ)⁻¹) (slit t ht)).comp_ofReal.const_mul c
  · intro t _
    have e : (n : ℂ)⁻¹ - 1 = (((n : ℝ)⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [d, e, norm_mul, hc, Complex.norm_cpow_real, norm_inv, Complex.norm_natCast,
      Complex.norm_exp_ofReal_mul_I, norm_one, Complex.norm_I, speed]
    ring

lemma cover (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z ^ n - 1‖ < 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ frontier (connectedComponentIn {w : ℂ | ‖w ^ n - 1‖ < 1} z)
      ⊆ {0} ∪ curve n c '' Ioo (-π) π := by
  let U := {w : ℂ | ‖w ^ n - 1‖ < 1}
  let D := connectedComponentIn U z
  have hD : D ⊆ U := connectedComponentIn_subset U z
  have hzD : z ∈ D := mem_connectedComponentIn hz
  have hzero (w : ℂ) (hw : w ∈ U) : w ≠ 0 := by
    intro e
    change ‖w ^ n - 1‖ < 1 at hw
    simp [e, zero_pow hn.ne'] at hw
  have hcl : closure D ⊆ {w : ℂ | ‖w ^ n - 1‖ ≤ 1} :=
    closure_minimal (fun w hw => (show ‖w ^ n - 1‖ < 1 from hD hw).le)
      (isClosed_le (by fun_prop) continuous_const)
  let T := {w : ℂ | w ∈ closure D ∧ w ≠ 0}
  have ht : D ⊆ T := fun w hw => ⟨subset_closure hw, hzero w (hD hw)⟩
  have pc : IsPreconnected T :=
    isPreconnected_connectedComponentIn.subset_closure ht (fun _ h => h.1)
  have slit (w : ℂ) (hw : w ∈ T) : w ^ n ∈ Complex.slitPlane := by
    have h : ‖w ^ n - 1‖ ≤ 1 := hcl hw.1
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    simp only [Complex.sub_re, Complex.one_re] at hr
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : (w ^ n).im = 0
    · left
      have ne := pow_ne_zero n hw.2
      by_contra! hh
      exact ne (Complex.ext (by simp; linarith) (by simp [hi]))
    exact Or.inr hi
  let R := fun w : ℂ => (w ^ n) ^ (n : ℂ)⁻¹
  let q := fun w : ℂ => w / R w
  have powR (w : ℂ) : R w ^ n = w ^ n := Complex.cpow_nat_inv_pow _ hn.ne'
  have rn (w : ℂ) (hw : w ∈ T) : R w ≠ 0 := by
    intro e
    exact pow_ne_zero n hw.2 ((powR w).symm.trans (by rw [e, zero_pow hn.ne']))
  have cq : ContinuousOn q T :=
    continuousOn_id.div ((continuousOn_id.pow n).cpow continuousOn_const slit) rn
  have pq (w : ℂ) (hw : w ∈ T) : q w ^ n = 1 := by
    unfold q
    rw [div_pow, powR, div_self (pow_ne_zero n hw.2)]
  have fin : (q '' T).Finite := by
    apply (Multiset.finite_toSet ((X ^ n - C 1 : ℂ[X]).roots)).subset
    rintro _ ⟨w,hw,rfl⟩
    apply (Polynomial.mem_roots (X_pow_sub_C_ne_zero hn (1 : ℂ))).mpr
    simp [Polynomial.IsRoot, pq w hw]
  have uniq := (pc.image q cq).isDiscrete_iff_subsingleton.mp fin.isDiscrete
  refine ⟨q z, ?_, ?_⟩
  · apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp
    rw [← norm_pow, pq z (ht hzD), norm_one, one_pow]
  intro w hw
  by_cases h : w = 0
  · exact Or.inl h
  right
  have wt : w ∈ T := ⟨hw.1,h⟩
  have eq : ‖w ^ n - 1‖ = 1 := by
    refine le_antisymm (hcl hw.1) (le_of_not_gt ?_)
    intro hu
    have co : IsPreconnected (insert w D) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hw.1 subset_closure)
    have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    apply hw.2
    rw [op.connectedComponentIn.interior_eq]
    exact co.subset_connectedComponentIn (mem_insert_of_mem _ hzD)
      (insert_subset hu hD) (mem_insert _ _)
  let t := (w ^ n - 1).arg
  have eb : base t = w ^ n := by
    have e := Complex.norm_mul_exp_arg_mul_I (w ^ n - 1)
    rw [eq, Complex.ofReal_one, one_mul] at e
    unfold base t
    rw [e]
    ring
  have lt : t < π := by
    refine (Complex.arg_le_pi _).lt_of_ne ?_
    intro e
    change t = π at e
    exact pow_ne_zero n h (by rw [← eb, e, base, Complex.exp_pi_mul_I]; ring)
  refine ⟨t, ⟨Complex.neg_pi_lt_arg _, lt⟩, ?_⟩
  have qe : q z = q w := uniq ⟨z,ht hzD,rfl⟩ ⟨w,wt,rfl⟩
  rw [curve, eb, qe]
  exact div_mul_cancel₀ w (rn w wt)

end Petal

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R2.H1 := by
  intro n hn
  refine ⟨?_, ENNReal.ofReal_le_ofReal (Petal.estimate n hn).2⟩
  unfold maxBoundaryLength
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  refine iSup_le fun z => iSup_le fun hz => ?_
  obtain ⟨c,hc,h⟩ := Petal.cover n hn z hz
  unfold Erdos1041.length
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  have := Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one : (0 : ℝ) < 1)
  rw [measure_singleton, zero_add]
  exact Petal.curve_bound n hn c hc
