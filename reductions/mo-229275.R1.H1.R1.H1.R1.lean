import OMAReductions.R_mo_229275_R1_H1_R1
import Mathlib

-- Reduction mo-229275.R1.H1.R1.H1.R1 of step mo-229275.R1.H1.R1.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379395
-- The secant argument and reindexing adapt our earlier window lemmas.

/-!
# From ordinary count distributions to the m-step spacing law

Only bounded tests of the prime counts are used. For each m, sum the
first m tail probabilities to compute the mean of min(N,m), where N
counts primes in an interval sampled at an integer. The limiting function
is given by the Poisson prediction of Gallagher (1976, conditional).

Use the negative of this capped count. A discrete difference in length,
after translating by one, detects exactly prime anchors with fewer than
m following primes. The translation costs at most m per endpoint.
Monotonicity then lets fixed secants determine the limit at each width.
Differentiating the finite Poisson sum gives the desired gamma law.
-/

namespace OMA.R_mo_229275_R1_H1_R1_H1_R1

open Filter Finset
open scoped Topology

/-- The prime number theorem. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)

/-- Distribution of counts on short intervals over all integer starts. -/
def H2 : Prop :=
  ∀ i : ℕ, ∀ c : ℝ, 0 < c → Tendsto (fun x : ℕ =>
    let h := ⌊c * Real.log x⌋₊
    (((range (x+1)).filter fun t =>
      i < ((Ico t (t+h)).filter Nat.Prime).card).card : ℝ) / x)
    atTop (𝓝 (1 - Real.exp (-c) * ∑ j ∈ range (i+1), c^j / j.factorial))

lemma cap (m n : ℕ) :
    (∑ i ∈ range m, if i < n then (1:ℝ) else 0) = (min m n : ℕ) := by
  rw [sum_boole]
  have e : ((range m).filter fun i => i < n) = range (min m n) := by
    ext i; simp
  rw [e,card_range]

lemma step_cap (m n : ℕ) :
    -((min m (n+1) : ℕ) : ℝ) - -((min m n : ℕ) : ℝ) =
      if n < m then (-1:ℝ) else 0 := by
  split
  · rw [min_eq_right (by omega),min_eq_right (by omega),Nat.cast_add,Nat.cast_one]
    ring
  · rw [min_eq_left (by omega),min_eq_left (by omega),sub_self]

lemma window (t h : ℕ) :
    (Ico t (t+(h+1))).filter Nat.Prime =
      if t.Prime then insert t ((Ioc t (t+h)).filter Nat.Prime)
      else (Ioc t (t+h)).filter Nat.Prime := by
  ext p
  split <;> simp only [mem_filter,mem_Ico,mem_insert,mem_Ioc] <;> grind

lemma difference (t h m : ℕ) :
    let A := fun t h : ℕ => -((min m ((Ico t (t+h)).filter Nat.Prime).card : ℕ) : ℝ)
    A t (h+1) - A (t+1) h =
      if t.Prime then (if ((Ioc t (t+h)).filter Nat.Prime).card < m then (-1:ℝ) else 0)
      else 0 := by
  intro A
  have e : Ico (t+1) (t+1+h) = Ioc t (t+h) := by
    ext p; simp only [mem_Ico,mem_Ioc]; omega
  unfold A
  rw [e,window]
  split
  · rw [card_insert_of_notMem (by simp)]
    exact step_cap _ _
  · simp

lemma telescope (x h m : ℕ) :
    let A := fun t h : ℕ => -((min m ((Ico t (t+h)).filter Nat.Prime).card : ℕ) : ℝ)
    let B := fun j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+j)).filter Nat.Prime).card < m then (-1:ℝ) else 0
    (∑ j ∈ range h, B j) = (∑ t ∈ range (x+1), A t h) +
      ∑ j ∈ range h, (A 0 j - A (x+1) j) := by
  intro A B
  induction h with
  | zero => simp [A]
  | succ h ih =>
    rw [sum_range_succ,ih,sum_range_succ _ h]
    have he : B h = ∑ t ∈ range (x+1), (A t (h+1) - A (t+1) h) := by
      unfold B
      rw [sum_filter]
      exact sum_congr rfl fun t _ => (difference t h m).symm
    rw [sum_sub_distrib] at he
    rw [he]
    have hh := sum_range_sub' (fun t => A t h) (x+1)
    rw [sum_sub_distrib] at hh
    linarith

lemma endpoint (x h m : ℕ) :
    let A := fun t h : ℕ => -((min m ((Ico t (t+h)).filter Nat.Prime).card : ℕ) : ℝ)
    |∑ j ∈ range h, (A 0 j - A (x+1) j)| ≤ (h:ℝ)*m := by
  intro A
  have hm (t j : ℕ) : -(m:ℝ) ≤ A t j ∧ A t j ≤ 0 := by
    unfold A
    exact ⟨neg_le_neg (Nat.cast_le.mpr (min_le_left _ _)),by simp⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range h, (m:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [abs_le]
      constructor <;> linarith [hm 0 j,hm (x+1) j]
    _ = _ := by simp

lemma log_power (k : ℕ) (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℕ => (c * Real.log x)^k / (x:ℝ)^s) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^k)
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero,mul_pow,
    mul_div_assoc] using h

lemma capped_limit (h₂ : H2) (m : ℕ) (c : ℝ) (hc : 0 < c) :
    let H := fun x : ℕ => ⌊c * Real.log x⌋₊
    let A := fun t h : ℕ => -((min m ((Ico t (t+h)).filter Nat.Prime).card : ℕ) : ℝ)
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1), A t (H x)) / x)
      atTop (𝓝 (∑ i ∈ range m, (Real.exp (-c) * (∑ j ∈ range (i+1),
        c^j / j.factorial) - 1))) := by
  intro H A
  let f := fun i x : ℕ => -((((range (x+1)).filter fun t =>
    i < ((Ico t (t+H x)).filter Nat.Prime).card).card : ℝ) / x)
  have he := tendsto_finsetSum (f := f) (a := fun i =>
      Real.exp (-c) * (∑ j ∈ range (i+1), c^j / j.factorial) - 1) (range m)
    (fun i _ => by
      have h := (h₂ i c hc).neg
      rw [neg_sub] at h
      exact h)
  refine he.congr fun x => ?_
  simp only [f,A,← cap,← sum_boole,sum_neg_distrib,← sum_div]
  rw [sum_comm,neg_div]

lemma mass (h₂ : H2) (m : ℕ) (c : ℝ) (hc : 0 < c) :
    let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+j)).filter Nat.Prime).card < m then (-1:ℝ) else 0
    Tendsto (fun x : ℕ => (∑ j ∈ range ⌊c * Real.log x⌋₊, B x j) / x)
      atTop (𝓝 (∑ i ∈ range m, (Real.exp (-c) * (∑ j ∈ range (i+1),
        c^j / j.factorial) - 1))) := by
  intro B
  let A := fun t h : ℕ => -((min m ((Ico t (t+h)).filter Nat.Prime).card : ℕ) : ℝ)
  let H := fun x : ℕ => ⌊c * Real.log x⌋₊
  have he : Tendsto (fun x : ℕ => (∑ j ∈ range (H x), (A 0 j - A (x+1) j)) / x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := log_power 1 (c*m) 1 (by norm_num)
    simp only [Real.rpow_one,pow_one] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Function.comp_apply, abs_div, Nat.abs_cast,mul_right_comm c]
    have h0 := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    exact div_le_div_of_nonneg_right ((endpoint x (H x) m).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))) (by positivity)
  have hl := (capped_limit h₂ m c hc).add he
  rw [add_zero] at hl
  refine hl.congr fun x => ?_
  rw [← add_div, telescope x (H x) m]

lemma width (h₁ : H1) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (⌊c * Real.log x⌋₊ : ℝ) * Nat.primeCounting x / x)
      atTop (𝓝 c) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hc.le).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul h₁
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hh := Real.log_pos hx'
  simp only [Function.comp_apply]
  field_simp

lemma series_deriv (c : ℝ) (i : ℕ) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ range (i+1), x^j / j.factorial)
      (∑ j ∈ range i, c^j / j.factorial) c := by
  induction i with
  | zero => simpa using hasDerivAt_const c (1:ℝ)
  | succ i ih =>
    have h : HasDerivAt (fun x : ℝ => x^(i+1) / (i+1).factorial) (c^i / i.factorial) c := by
      have e := (hasDerivAt_pow (i+1) c).div_const ((i+1).factorial : ℝ)
      rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)] at e
      rw [Nat.factorial_succ,Nat.cast_mul]
      exact e
    simp only [sum_range_succ _ (i+1),sum_range_succ _ i] at ih ⊢
    exact ih.fun_add h

lemma gamma_deriv (c : ℝ) (m : ℕ) :
    HasDerivAt (fun x : ℝ => ∑ i ∈ range m, (Real.exp (-x) *
      (∑ j ∈ range (i+1), x^j / j.factorial) - 1))
      (-(Real.exp (-c) * ∑ j ∈ range m, c^j / j.factorial)) c := by
  induction m with
  | zero => simpa using hasDerivAt_const c (0:ℝ)
  | succ m ih =>
    have h := (((hasDerivAt_id' c).neg.exp).fun_mul (series_deriv c m)).sub_const 1
    simp only [Pi.neg_apply] at h
    have e := ih.fun_add h
    rw [show -(Real.exp (-c) * ∑ j ∈ range m, c^j / j.factorial) +
        (Real.exp (-c) * -1 * (∑ j ∈ range (m+1), c^j / j.factorial) +
          Real.exp (-c) * (∑ j ∈ range m, c^j / j.factorial)) =
          -(Real.exp (-c) * ∑ j ∈ range (m+1), c^j / j.factorial) by ring] at e
    simp only [sum_range_succ _ m] at e ⊢
    exact e

lemma chord (B : ℕ → ℝ) (hm : Monotone B) (a b : ℕ) (hab : a ≤ b)
    (p x : ℝ) (hp : 0 < p) (hx : 0 < x) :
    let D := (∑ j ∈ range b, B j) / x - (∑ j ∈ range a, B j) / x
    let W := (b:ℝ) * p / x - (a:ℝ) * p / x
    B a / p * W ≤ D ∧ D ≤ B b / p * W := by
  intro D W
  have he (z : ℝ) : z / p * W = (∑ _j ∈ Ico a b, z) / x := by
    unfold W
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hab]
    field_simp
  unfold D
  rw [he,he,← sub_div,← sum_Ico_eq_sub _ hab]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun j hj => hm (mem_Ico.mp hj).1) hx.le
  · exact div_le_div_of_nonneg_right (sum_le_sum fun j hj => hm (mem_Ico.mp hj).2.le) hx.le

lemma differentiate (h₁ : H1) (B : ℕ → ℕ → ℝ) (hm : ∀ x, Monotone (B x))
    (F : ℝ → ℝ) (c d : ℝ) (hc : 0 < c) (hd : HasDerivAt F d c)
    (hF : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℕ =>
      (∑ j ∈ range ⌊a * Real.log x⌋₊, B x j) / x) atTop (𝓝 (F a))) :
    Tendsto (fun x : ℕ => B x ⌊c * Real.log x⌋₊ / Nat.primeCounting x) atTop (𝓝 d) := by
  let H := fun a : ℝ => fun x : ℕ => ⌊a * Real.log x⌋₊
  let W := fun a : ℝ => fun x : ℕ => (H a x : ℝ) * Nat.primeCounting x / x
  let M := fun a : ℝ => fun x : ℕ => (∑ j ∈ range (H a x), B x j) / x
  let R := fun a b : ℝ => fun x : ℕ => (M b x - M a x) / (W b x - W a x)
  have hr (a b : ℝ) (ha : 0 < a) (hab : a < b) : Tendsto (R a b) atTop (𝓝 (slope F a b)) ∧
      ∀ᶠ x : ℕ in atTop, B x (H a x) / Nat.primeCounting x ≤ R a b x ∧
      R a b x ≤ B x (H b x) / Nat.primeCounting x := by
    have hb := ha.trans hab
    have hw := (width h₁ b hb).sub (width h₁ a ha)
    constructor
    · rw [slope_def_field]
      exact ((hF b hb).sub (hF a ha)).div hw (sub_pos.mpr hab).ne'
    · filter_upwards [eventually_ge_atTop 2,hw.eventually (lt_mem_nhds (sub_pos.mpr hab))]
        with x hx hpos
      have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
      have hp : 0 < Nat.primeCounting x :=
        lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hx)
      have hh : H a x ≤ H b x :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le (Real.log_pos hx').le)
      unfold R
      rw [le_div_iff₀ hpos,div_le_iff₀ hpos]
      exact chord _ (hm x) _ _ hh _ _ (by positivity) (by positivity)
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  rw [tendsto_order]
  constructor
  · intro z hz
    have hu : ∀ᶠ a in 𝓝[<] c, 0 < a ∧ a < c ∧ z < slope F c a :=
      ((lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin
          ((hs.mono_left (nhdsLT_le_nhdsNE c)).eventually (lt_mem_nhds hz)))
    obtain ⟨a,ha,hab,hz'⟩ := hu.exists
    rw [slope_comm] at hz'
    obtain ⟨hl,he⟩ := hr a c ha hab
    filter_upwards [he,hl.eventually (lt_mem_nhds hz')] with x hx h using h.trans_le hx.2
  · intro z hz
    have hu : ∀ᶠ b in 𝓝[>] c, c < b ∧ slope F c b < z :=
      Eventually.and self_mem_nhdsWithin
        ((hs.mono_left (nhdsGT_le_nhdsNE c)).eventually (gt_mem_nhds hz))
    obtain ⟨b,hb,hz'⟩ := hu.exists
    obtain ⟨hl,he⟩ := hr c b hc hb
    filter_upwards [he,hl.eventually (gt_mem_nhds hz')] with x hx h using hx.1.trans_lt h

lemma monotone_window (m t : ℕ) : Monotone (fun j : ℕ =>
    if ((Ioc t (t+j)).filter Nat.Prime).card < m then (-1:ℝ) else 0) := by
  intro i j hij
  have h := card_le_card
    (filter_subset_filter Nat.Prime (Ioc_subset_Ioc_right (a := t) (Nat.add_le_add_left hij t)))
  dsimp only
  split <;> split <;> norm_num
  omega

lemma fixed (h₁ : H1) (h₂ : H2) (m : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card < m then (-1:ℝ) else 0) /
        Nat.primeCounting x) atTop (𝓝 (-(Real.exp (-c) * ∑ j ∈ range m, c^j / j.factorial))) := by
  let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
    if ((Ioc t (t+j)).filter Nat.Prime).card < m then (-1:ℝ) else 0
  refine differentiate h₁ B ?_ _ c _ hc (gamma_deriv c m) (mass h₂ m)
  exact fun _ _ _ h => sum_le_sum fun t _ => monotone_window m t h

lemma initial (h₁ : H1) (w : ℝ) (hw : 0 < w) (c : ℝ) (hc' : c < w) :
    Tendsto (fun x : ℕ => (x:ℝ)^(c/w) / Nat.primeCounting x)
      atTop (𝓝 0) := by
  have h := (log_power 1 1 (1-c/w) (sub_pos.mpr ((div_lt_one hw).mpr hc'))).div
    h₁ (by norm_num)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hp : 0 < Nat.primeCounting x :=
    lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hx)
  simp only [Pi.div_apply]
  rw [Real.rpow_sub (by positivity),Real.rpow_one,pow_one,one_mul]
  field_simp

lemma compare_scales (x m : ℕ) (hx : 1 ≤ x) (w : ℝ) (hw : 0 < w) (c : ℝ) :
    let S := (range (x+1)).filter Nat.Prime
    let f := fun (t : ℕ) (u : ℝ) =>
      if ((Ioc t (t+⌊u⌋₊)).filter Nat.Prime).card < m then (-1:ℝ) else 0
    (∑ t ∈ S, f t (c * Real.log x)) ≤
      (∑ t ∈ S, f t (w * Real.log t)) + (x:ℝ)^(c/w) ∧
    (∑ t ∈ S, f t (w * Real.log t)) ≤ ∑ t ∈ S, f t (w * Real.log x) := by
  intro S f
  have hmono (t : ℕ) : Monotone (f t) := by
    intro u v huv
    exact monotone_window m t (Nat.floor_mono huv)
  have hx' : 0 < (x:ℝ) := by positivity
  constructor
  · let y := (x:ℝ)^(c/w)
    have hy : 0 < y := by unfold y; positivity
    calc
      _ ≤ ∑ t ∈ S, (f t (w * Real.log t) + if (t:ℝ) ≤ y then 1 else 0) := by
        apply sum_le_sum
        intro t _
        split
        · unfold f
          split <;> split <;> norm_num
        · rename_i ht
          rw [add_zero]
          apply hmono
          have h := Real.log_le_log hy (le_of_not_ge ht)
          unfold y at h
          rw [Real.log_rpow hx'] at h
          rw [div_mul_eq_mul_div] at h
          exact (div_le_iff₀ hw).mp h |>.trans (le_of_eq (mul_comm _ _))
      _ ≤ _ := by
        rw [sum_add_distrib]
        apply add_le_add_right
        rw [sum_boole]
        have sub : (S.filter fun t : ℕ => (t:ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
          intro t ht
          exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).2.pos,
            Nat.le_floor (mem_filter.mp ht).2⟩
        have hh := card_le_card sub
        simp only [Nat.card_Icc,Nat.add_sub_cancel] at hh
        exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hy.le)
  · refine sum_le_sum fun t ht => hmono t (mul_le_mul_of_nonneg_left ?_ hw.le)
    have h := mem_filter.mp ht
    exact Real.log_le_log (by exact_mod_cast h.2.pos)
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp h.1))

lemma moving (h₁ : H1) (h₂ : H2) (m : ℕ) (w : ℝ) (hw : 0 < w) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+⌊w * Real.log t⌋₊)).filter Nat.Prime).card < m then (-1:ℝ) else 0) /
        Nat.primeCounting x) atTop (𝓝 ((-(Real.exp (-w) * ∑ j ∈ range m, w^j / j.factorial)))) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have hlim : Tendsto (fun c : ℝ => (-(Real.exp (-c) * ∑ j ∈ range m, c^j / j.factorial))) (𝓝[<] w)
        (𝓝 ((-(Real.exp (-w) * ∑ j ∈ range m, w^j / j.factorial)))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact Continuous.tendsto (by fun_prop) w
    have hu : ∀ᶠ c : ℝ in 𝓝[<] w, 0 < c ∧ c < w ∧ z < (-(Real.exp (-c) * ∑ j ∈ range m, c^j / j.factorial)) :=
      ((lt_mem_nhds hw).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hz)))
    obtain ⟨c,hc,hc',hz'⟩ := hu.exists
    have hh := (fixed h₁ h₂ m c hc).sub (initial h₁ w hw c hc')
    rw [sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,hh.eventually (lt_mem_nhds hz')] with x hx h
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (compare_scales x m hx w hw c).1 (by positivity)
  · intro z hz
    have hh := fixed h₁ h₂ m w hw
    filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hz)] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (compare_scales x m hx w hw w).2 (by positivity)) h

/-- Prime-anchor averages indexed by position, omitting the very first prime. -/
lemma reindex (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto (fun x : ℕ =>
      (∑ t ∈ range (x+1) with Nat.Prime t, f t) / Nat.primeCounting x) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, f (Nat.nth Nat.Prime k)) / n) atTop (𝓝 L) := by
  let p := Nat.nth Nat.Prime
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime (n : ℕ) : Nat.Prime (p n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hcount (n : ℕ) : Nat.primeCounting (p n) = n+1 := by
    change Nat.count Nat.Prime (p n + 1) = _
    rw [Nat.count_succ,if_pos (hprime n),Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hsum (n : ℕ) : (∑ t ∈ range (p n+1) with Nat.Prime t, f t) =
      (∑ k ∈ Icc 1 n, f (p k)) + f (p 0) := by
    have him : (range (p n+1)).filter Nat.Prime = (range (n+1)).image p := by
      ext t
      simp only [mem_filter,mem_image,mem_range,Nat.lt_succ_iff]
      constructor
      · rintro ⟨ht,htp⟩
        refine ⟨Nat.count Nat.Prime t,hmono.le_iff_le.mp ?_,Nat.nth_count htp⟩
        rwa [show p (Nat.count Nat.Prime t) = t from Nat.nth_count htp]
      · rintro ⟨k,hk,rfl⟩
        exact ⟨hmono.monotone hk,hprime k⟩
    rw [him,sum_image hmono.injective.injOn,← Ico_succ_right_eq_Icc,
      Order.succ_eq_add_one,sum_Ico_eq_sub _ (show 1 ≤ n+1 by omega),sum_range_one,sub_add_cancel]
  have hz (b : ℝ) : Tendsto (fun n : ℕ => b / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((hf.comp hmono.tendsto_atTop).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (hz 1))).sub (hz (f (p 0)))
  rw [add_zero,mul_one,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,hsum,hcount,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma remove_anchor (p : ℕ) (w : ℝ) :
    ((Icc (p - ⌊0 * Real.log p⌋₊) (p + ⌊w * Real.log p⌋₊)).filter
        fun q => Nat.Prime q ∧ q ≠ p) =
      (Ioc p (p + ⌊w * Real.log p⌋₊)).filter Nat.Prime := by
  ext q
  simp only [zero_mul,Nat.floor_zero,Nat.sub_zero,mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hp,hne⟩
    exact ⟨⟨lt_of_le_of_ne h₁ (Ne.symm hne),h₂⟩,hp⟩
  · rintro ⟨⟨h₁,h₂⟩,hp⟩
    exact ⟨⟨h₁.le,h₂⟩,hp,h₁.ne'⟩

lemma indexed_spacing (k m : ℕ) (w : ℝ) :
    let p := Nat.nth Nat.Prime
    p (k+m) ≤ p k + ⌊w * Real.log (p k)⌋₊ ↔
      m ≤ ((Ioc (p k) (p k + ⌊w * Real.log (p k)⌋₊)).filter Nat.Prime).card := by
  intro p
  rw [← remove_anchor]
  simp only [zero_mul,Nat.floor_zero,Nat.sub_zero]
  exact OMA.R_mo_229275_R1_H1_R1.spacing_iff k _ m

theorem main : H1 → H2 → OMA.R_mo_229275_R1_H1_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_mo_229275_R1_H1_R1.H1
  intro p w hw m
  rcases hw.eq_or_lt with h | h
  · subst w
    have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    cases m with
    | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [Nat.card_Icc,hn.ne']
    | succ m =>
      have hlt (k : ℕ) : ¬p (k+m.succ) ≤ p k := (hm (by omega : k < k+m.succ)).not_ge
      simp [hlt,sum_range_succ',zero_pow]
  let f := fun t : ℕ => if ((Ioc t (t+⌊w * Real.log t⌋₊)).filter Nat.Prime).card < m
    then (-1:ℝ) else 0
  have hl := reindex f _ (moving h₁ h₂ m w h)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).add hl
  rw [← sub_eq_add_neg] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (∑ k ∈ Icc 1 n, ((1:ℝ) + f (p k))) =
      (((Icc 1 n).filter fun k => p (k+m) ≤ p k + ⌊w * Real.log (p k)⌋₊).card : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun k _ => ?_
    have hk := indexed_spacing k m w
    dsimp only at hk
    unfold f p
    simp only [hk]
    split <;> split <;> first | rfl | norm_num <;> omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at he
  rw [← he,add_div,div_self (by positivity)]

end OMA.R_mo_229275_R1_H1_R1_H1_R1
