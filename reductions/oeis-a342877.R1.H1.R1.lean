import OMAReductions.R_oeis_a342877_R1
import Mathlib

-- Reduction oeis-a342877.R1.H1.R1 of step oeis-a342877.R1.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379456
-- Adapted from our translated-window and secant argument.

/-!
# Prime gaps on the logarithmic index scale from void probabilities

Use only the empty-interval case of the prediction studied by Gallagher
(On the distribution of primes in short intervals, 1976), restricted to
widths near one. Sample starts at all integers. Translating a window
isolates an empty interval immediately after a prime. Fixed secants of
the mean recover these events, with no rate of convergence required.

For the change of scale, use the rank of each prime directly. There
are at most y primes with index plus two at most y. This controls the
exceptional set without any pointwise asymptotics for the nth prime.
-/

namespace OMA.R_oeis_a342877_R1_H1_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)

/-- Local void probabilities for intervals at all integer starts. -/
def H2 : Prop :=
  ∀ c : ℝ, |c-1| < 1/2 → Tendsto (fun x : ℕ =>
    let h := ⌊c * Real.log x⌋₊
    (((range (x+1)).filter fun t =>
      ((Ico t (t+h)).filter Nat.Prime).card = 0).card : ℝ) / x)
    atTop (𝓝 (Real.exp (-c)))

lemma positive {c : ℝ} (hc : |c-1| < 1/2) : 0 < c := by
  linarith [(abs_lt.mp hc).1]

lemma near {c : ℝ} (hc : |c-1| < 1/2) : ∀ᶠ a in 𝓝 c, |a-1| < 1/2 :=
  (show Continuous (fun a : ℝ => |a-1|) by fun_prop).continuousAt.eventually (gt_mem_nhds hc)

lemma window (t h : ℕ) :
    (Ico t (t+(h+1))).filter Nat.Prime =
      if t.Prime then insert t ((Ioc t (t+h)).filter Nat.Prime)
      else (Ioc t (t+h)).filter Nat.Prime := by
  ext p
  split <;> simp only [mem_filter,mem_Ico,mem_insert,mem_Ioc] <;> grind

lemma difference (t h : ℕ) :
    let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
    A t (h+1) - A (t+1) h =
      if t.Prime then (if ((Ioc t (t+h)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0)
      else 0 := by
  intro A
  have e : Ico (t+1) (t+1+h) = Ioc t (t+h) := by
    ext p; simp only [mem_Ico,mem_Ioc]; omega
  unfold A
  rw [e,window]
  split
  · rw [card_insert_of_notMem (by simp),if_neg (Nat.succ_ne_zero _)]
    split <;> norm_num
  · simp

lemma telescope (x h : ℕ) :
    let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
    let B := fun j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
    (∑ j ∈ range h, B j) = (∑ t ∈ range (x+1), A t h) +
      ∑ j ∈ range h, (A 0 j - A (x+1) j) := by
  intro A B
  induction h with
  | zero => simp only [range_zero,sum_empty,add_zero,A,Ico_self,filter_empty,card_empty,if_true,sub_self,sum_const_zero]
  | succ h ih =>
    rw [sum_range_succ,ih,sum_range_succ _ h]
    have he : B h = ∑ t ∈ range (x+1), (A t (h+1) - A (t+1) h) := by
      unfold B
      rw [sum_filter]
      exact sum_congr rfl fun t _ => (difference t h).symm
    rw [sum_sub_distrib] at he
    rw [he]
    have hh := sum_range_sub' (fun t => A t h) (x+1)
    rw [sum_sub_distrib] at hh
    linarith

lemma endpoint (x h : ℕ) :
    let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
    |∑ j ∈ range h, (A 0 j - A (x+1) j)| ≤ (h:ℝ) := by
  intro A
  have hm (t j : ℕ) : -(1:ℝ) ≤ A t j ∧ A t j ≤ 0 := by
    unfold A
    split <;> norm_num
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range h, (1:ℝ) := by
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

lemma mass (h₂ : H2) (c : ℝ) (hc : |c-1| < 1/2) :
    let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
    Tendsto (fun x : ℕ => (∑ j ∈ range ⌊c * Real.log x⌋₊, B x j) / x)
      atTop (𝓝 (Real.exp (-c) - 1)) := by
  intro B
  let A := fun t h : ℕ => (if ((Ico t (t+h)).filter Nat.Prime).card = 0 then (1:ℝ) else 0) - 1
  let H := fun x : ℕ => ⌊c * Real.log x⌋₊
  have he : Tendsto (fun x : ℕ => (∑ j ∈ range (H x), (A 0 j - A (x+1) j)) / x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := log_power 1 c 1 (by norm_num)
    simp only [Real.rpow_one,pow_one] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Function.comp_apply, abs_div, Nat.abs_cast]
    have h0 := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    exact div_le_div_of_nonneg_right ((endpoint x (H x)).trans
      (Nat.floor_le (mul_nonneg (positive hc).le h0))) (by positivity)
  have hu : Tendsto (fun x : ℕ => ((x:ℝ)+1) / x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [add_div,div_self (by positivity)]
  have hl := ((h₂ c hc).sub hu).add he
  rw [add_zero] at hl
  refine hl.congr fun x => ?_
  rw [telescope x (H x)]
  simp only [A,H,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one,card_range,
    Nat.cast_add,Nat.cast_one,sub_div,add_div]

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
    (F : ℝ → ℝ) (c d : ℝ) (hc : |c-1| < 1/2) (hd : HasDerivAt F d c)
    (hF : ∀ a : ℝ, |a-1| < 1/2 → Tendsto (fun x : ℕ =>
      (∑ j ∈ range ⌊a * Real.log x⌋₊, B x j) / x) atTop (𝓝 (F a))) :
    Tendsto (fun x : ℕ => B x ⌊c * Real.log x⌋₊ / Nat.primeCounting x) atTop (𝓝 d) := by
  let H := fun a : ℝ => fun x : ℕ => ⌊a * Real.log x⌋₊
  let W := fun a : ℝ => fun x : ℕ => (H a x : ℝ) * Nat.primeCounting x / x
  let M := fun a : ℝ => fun x : ℕ => (∑ j ∈ range (H a x), B x j) / x
  let R := fun a b : ℝ => fun x : ℕ => (M b x - M a x) / (W b x - W a x)
  have hr (a b : ℝ) (ha : |a-1| < 1/2) (hb : |b-1| < 1/2) (hab : a < b) : Tendsto (R a b) atTop (𝓝 (slope F a b)) ∧
      ∀ᶠ x : ℕ in atTop, B x (H a x) / Nat.primeCounting x ≤ R a b x ∧
      R a b x ≤ B x (H b x) / Nat.primeCounting x := by
    have hw := (width h₁ b (positive hb)).sub (width h₁ a (positive ha))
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
    have hu : ∀ᶠ a in 𝓝[<] c, |a-1| < 1/2 ∧ a < c ∧ z < slope F c a :=
      ((near hc).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin
          ((hs.mono_left (nhdsLT_le_nhdsNE c)).eventually (lt_mem_nhds hz)))
    obtain ⟨a,ha,hab,hz'⟩ := hu.exists
    rw [slope_comm] at hz'
    obtain ⟨hl,he⟩ := hr a c ha hc hab
    filter_upwards [he,hl.eventually (lt_mem_nhds hz')] with x hx h using h.trans_le hx.2
  · intro z hz
    have hu : ∀ᶠ b in 𝓝[>] c, |b-1| < 1/2 ∧ c < b ∧ slope F c b < z :=
      ((near hc).filter_mono nhdsWithin_le_nhds).and (Eventually.and self_mem_nhdsWithin
        ((hs.mono_left (nhdsGT_le_nhdsNE c)).eventually (gt_mem_nhds hz)))
    obtain ⟨b,hb,hcb,hz'⟩ := hu.exists
    obtain ⟨hl,he⟩ := hr c b hc hb hcb
    filter_upwards [he,hl.eventually (gt_mem_nhds hz')] with x hx h using hx.1.trans_lt h

lemma monotone_window (t : ℕ) : Monotone (fun j : ℕ =>
    if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0) := by
  intro i j hij
  have h := card_le_card
    (filter_subset_filter Nat.Prime (Ioc_subset_Ioc_right (a := t) (Nat.add_le_add_left hij t)))
  dsimp only
  split <;> split <;> norm_num
  omega

lemma fixed (h₁ : H1) (h₂ : H2) (c : ℝ) (hc : |c-1| < 1/2) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0) /
        Nat.primeCounting x) atTop (𝓝 (-Real.exp (-c))) := by
  let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
    if ((Ioc t (t+j)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
  have hd : HasDerivAt (fun a : ℝ => Real.exp (-a) - 1) (-Real.exp (-c)) c := by
    simpa using ((hasDerivAt_id' c).neg.exp.sub_const 1)
  refine differentiate h₁ B ?_ _ c _ hc hd (mass h₂)
  exact fun _ _ _ h => sum_le_sum fun t _ => monotone_window t h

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

lemma rank_le (t : ℕ) (ht : Nat.Prime t) : Nat.count Nat.Prime t + 2 ≤ t := by
  have h (k : ℕ) : k+2 ≤ Nat.nth Nat.Prime k := by
    induction k with
    | zero => exact (Nat.prime_nth_prime 0).two_le
    | succ k ih =>
      have he := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih he)
  simpa only [Nat.nth_count ht] using h (Nat.count Nat.Prime t)

lemma compare_scales (x : ℕ) (hx : 1 ≤ x) (w : ℝ) (hw : 0 < w) (c : ℝ) :
    let S := (range (x+1)).filter Nat.Prime
    let f := fun (t : ℕ) (u : ℝ) =>
      if ((Ioc t (t+⌊u⌋₊)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0
    (∑ t ∈ S, f t (c * Real.log x)) ≤
      (∑ t ∈ S, f t (w * Real.log (Nat.count Nat.Prime t + 2 : ℕ))) + (x:ℝ)^(c/w) ∧
    (∑ t ∈ S, f t (w * Real.log (Nat.count Nat.Prime t + 2 : ℕ))) ≤ ∑ t ∈ S, f t (w * Real.log x) := by
  intro S f
  have hmono (t : ℕ) : Monotone (f t) := by
    intro u v huv
    exact monotone_window t (Nat.floor_mono huv)
  have hx' : 0 < (x:ℝ) := by positivity
  constructor
  · let y := (x:ℝ)^(c/w)
    have hy : 0 < y := by unfold y; positivity
    calc
      _ ≤ ∑ t ∈ S, (f t (w * Real.log (Nat.count Nat.Prime t + 2 : ℕ)) + if ((Nat.count Nat.Prime t + 2:ℕ):ℝ) ≤ y then 1 else 0) := by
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
        let R := fun t => Nat.count Nat.Prime t + 2
        let T := S.filter fun t : ℕ => (R t:ℝ) ≤ y
        have sub : T.image R ⊆ Icc 1 ⌊y⌋₊ := by
          intro v hv
          obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
          exact mem_Icc.mpr ⟨by unfold R; omega,Nat.le_floor (mem_filter.mp ht).2⟩
        have inj : Set.InjOn R ↑T := by
          intro t ht u hu he
          have ht' := (mem_filter.mp (mem_filter.mp ht).1).2
          have hu' := (mem_filter.mp (mem_filter.mp hu).1).2
          have eq := Nat.add_right_cancel he
          exact (Nat.nth_count ht').symm.trans ((congrArg (Nat.nth Nat.Prime) eq).trans
            (Nat.nth_count hu'))
        have hh := card_le_card sub
        rw [card_image_iff.mpr inj] at hh
        simp only [Nat.card_Icc,Nat.add_sub_cancel] at hh
        exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hy.le)
  · refine sum_le_sum fun t ht => hmono t (mul_le_mul_of_nonneg_left ?_ hw.le)
    have h := mem_filter.mp ht
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast (rank_le t h.2).trans (Nat.le_of_lt_succ (mem_range.mp h.1)))

lemma moving (h₁ : H1) (h₂ : H2) (w : ℝ) (hw : |w-1| < 1/2) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if ((Ioc t (t+⌊w * Real.log (Nat.count Nat.Prime t + 2 : ℕ)⌋₊)).filter Nat.Prime).card = 0 then (-1:ℝ) else 0) /
        Nat.primeCounting x) atTop (𝓝 (-Real.exp (-w))) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have hlim : Tendsto (fun c : ℝ => -Real.exp (-c)) (𝓝[<] w)
        (𝓝 (-Real.exp (-w))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact Continuous.tendsto (by fun_prop) w
    have hu : ∀ᶠ c : ℝ in 𝓝[<] w, |c-1| < 1/2 ∧ c < w ∧ z < -Real.exp (-c) :=
      ((near hw).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hz)))
    obtain ⟨c,hc,hc',hz'⟩ := hu.exists
    have hh := (fixed h₁ h₂ c hc).sub (initial h₁ w (positive hw) c hc')
    rw [sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,hh.eventually (lt_mem_nhds hz')] with x hx h
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (compare_scales x hx w (positive hw) c).1 (by positivity)
  · intro z hz
    have hh := fixed h₁ h₂ w hw
    filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hz)] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (compare_scales x hx w (positive hw) w).2 (by positivity)) h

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

lemma empty_iff (k h : ℕ) :
    let p := Nat.nth Nat.Prime
    ((Ioc (p k) (p k+h)).filter Nat.Prime).card = 0 ↔ p k+h < p (k+1) := by
  intro p
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro he
    by_contra! hle
    exact he (p (k+1)) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm (by omega),hle⟩,
      Nat.prime_nth_prime _⟩)
  · intro hlt q hq
    obtain ⟨ht,hp⟩ := mem_filter.mp hq
    have h : p (Nat.count Nat.Prime q) = q := Nat.nth_count hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp ht
    have hk : k < Nat.count Nat.Prime q := hm.lt_iff_lt.mp (by rwa [h])
    have hq' := hm.monotone (show k+1 ≤ Nat.count Nat.Prime q from hk)
    rw [h] at hq'
    exact (not_le_of_gt hlt) (hq'.trans hb)

lemma gap_iff (k : ℕ) (w : ℝ) (hw : 0 < w) :
    let p := Nat.nth Nat.Prime
    ((Ioc (p k) (p k+⌊w * Real.log (k+2:ℕ)⌋₊)).filter Nat.Prime).card = 0 ↔
      w * Real.log (k+2:ℕ) < (p (k+1) : ℝ) - p k := by
  intro p
  have h := empty_iff k ⌊w * Real.log (k+2:ℕ)⌋₊
  change _ ↔ p k + _ < p (k+1) at h
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k+2) : 1 ≤ ((k+2:ℕ):ℝ))
  rw [h,← Nat.cast_sub (hm (show k < k+1 by omega)).le,← Nat.floor_lt (by positivity)]
  omega

lemma shift_two (f : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, f (k+2)) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Icc 3 n, f i) / n) atTop (𝓝 L) := by
  have hq := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (h.comp (tendsto_sub_atTop_nat 2)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hq)
  rw [sub_zero,mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hs : (∑ k ∈ Icc 1 (n-2), f (k+2)) = (∑ i ∈ Icc 3 n, f i) := by
    rw [← Ico_succ_right_eq_Icc,← Ico_succ_right_eq_Icc,sum_Ico_add']
    rw [Order.succ_eq_add_one,Order.succ_eq_add_one,show n-2+1+2 = n+1 by omega]
  have ht : 2 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,hs,Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_ofNat]
  have hp : 0 < (n:ℝ)-2 := by linarith
  field_simp

theorem main : H1 → H2 → OMA.R_oeis_a342877_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_oeis_a342877_R1.H1
  intro gap w hw
  let f := fun t : ℕ => if ((Ioc t (t+⌊w * Real.log (Nat.count Nat.Prime t + 2:ℕ)⌋₊)).filter
    Nat.Prime).card = 0 then (-1:ℝ) else 0
  have h := (reindex f _ (moving h₁ h₂ w hw)).neg
  rw [neg_neg] at h
  refine shift_two (fun i => if w * Real.log i < gap i then (1:ℝ) else 0) _ ?_
  refine h.congr fun n => ?_
  simp only [← neg_div,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have hk := gap_iff k w (positive hw)
  dsimp only at hk
  unfold f gap
  simp only [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,hk,Nat.add_sub_cancel,
    show k+2-1 = k+1 by omega]
  split <;> simp

end OMA.R_oeis_a342877_R1_H1_R1
