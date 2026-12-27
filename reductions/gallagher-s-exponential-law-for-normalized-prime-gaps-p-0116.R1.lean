import OMAStatements.S_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116
import Mathlib

-- Reduction gallagher-s-exponential-law-for-normalized-prime-gaps-p-0116.R1 of Gallagher's exponential law for normalized prime gaps
-- Credit: @kumagi
-- Source: https://doi.org/10.1112/S0025579300016442
-- The discrete differentiation and incidence arguments adapt our earlier work.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379361
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379395
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379456
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379491

/-!
# From prime tuples to consecutive gaps

At a fixed logarithmic scale count all unordered tuples of distinct shifts.
The signed error is summed before passing to the limit. No distinguished
shift is required to be zero. Truncate the singular product at the window
width, beyond which distinct shifts occupy distinct residues.

Difference the resulting binomial moments in the window length, with the
two endpoints controlled by a power of the logarithm. Monotone secants
give the moments at a prime anchor. Change the scale to the logarithm of
that prime and use finite inclusion-exclusion with an explicit remainder
before indexing by primes. H2 is conjectural.
-/

namespace OMA.R_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1

open Filter Finset OMA.S_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116
open scoped Topology

/-- Counting form of the prime number theorem. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)

/-- Signed average of the Hardy-Littlewood tuple errors. -/
def H2 : Prop :=
  let W := fun (L : ℕ) (S : Finset ℕ) =>
    ∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q:ℝ))^S.card
  ∀ r : ℕ, 2 ≤ r → ∀ c : ℝ, 0 < c → Tendsto (fun x : ℕ =>
    let h := ⌊c * Real.log x⌋₊
    ∑ D ∈ (range h).powersetCard r,
      ((((range (x+1)).filter fun t => ∀ d ∈ D, Nat.Prime (t+d)).card : ℝ) / x -
        W h D / (Real.log x)^r)) atTop (𝓝 0)

/-- Gallagher mean for truncated singular products on unordered sets. -/
def H3 : Prop :=
  let W := fun (L : ℕ) (S : Finset ℕ) =>
    ∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q:ℝ))^S.card
  ∀ r : ℕ, 2 ≤ r → Tendsto (fun h : ℕ =>
    (∑ D ∈ (range h).powersetCard r, W h D) / (h:ℝ)^r) atTop (𝓝 (1/(r.factorial:ℝ)))

lemma incidence (x H r : ℕ) :
    (∑ t ∈ range (x+1), (((Ico t (t+H)).filter Nat.Prime).card.choose r : ℝ)) =
    ∑ D ∈ (range H).powersetCard r,
      (((range (x+1)).filter fun p => ∀ d ∈ D, Nat.Prime (p+d)).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm (s := (range H).powersetCard r)]
  refine sum_congr rfl fun p _ => ?_
  have hw : (Ico p (p+H)).filter Nat.Prime =
      ((range H).filter fun d => Nat.Prime (p+d)).image (p+·) := by
    ext n
    simp only [mem_filter,mem_Ico,mem_image,mem_range]
    constructor
    · rintro ⟨⟨hl,hu⟩,hn⟩
      exact ⟨n-p,⟨by omega,by rwa [Nat.add_sub_of_le hl]⟩,by omega⟩
    · rintro ⟨d,⟨hd,hp⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hp⟩
  rw [hw,card_image_of_injective _ (add_right_injective p)]
  rw [sum_boole,← card_powersetCard]
  have he : ((range H).filter fun d => Nat.Prime (p+d)).powersetCard r =
      ((range H).powersetCard r).filter (fun D => ∀ d ∈ D, Nat.Prime (p+d)) := by
    ext D
    simp only [mem_powersetCard,mem_filter,subset_iff]
    grind
  rw [he]

lemma interpolate (h₂ : H2) (h₃ : H3) (r : ℕ) (hr : 2 ≤ r) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1),
      (((Ico t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card.choose r : ℝ)) / x)
      atTop (𝓝 (c^r / r.factorial)) := by
  let H := fun x : ℕ => ⌊c * Real.log x⌋₊
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh : Tendsto H atTop atTop := tendsto_nat_floor_atTop.comp (hl.const_mul_atTop hc)
  have hu := ((h₃ r hr).comp hh).mul (((tendsto_nat_floor_mul_div_atTop hc.le).comp hl).pow r)
  have hv := (h₂ r hr c hc).add hu
  rw [zero_add,one_div,inv_mul_eq_div] at hv
  refine hv.congr' ?_
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with x hx
  have hn : (H x : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, sum_sub_distrib, ← sum_div, incidence, div_pow, H]
  rw [div_mul_div_comm,mul_comm _ (Real.log x ^ r), mul_div_mul_right _ _ (pow_ne_zero r hn), sub_add_cancel]

lemma window (t h : ℕ) :
    (Ico t (t+(h+1))).filter Nat.Prime =
      if t.Prime then insert t ((Ioc t (t+h)).filter Nat.Prime)
      else (Ioc t (t+h)).filter Nat.Prime := by
  ext p
  split <;> simp only [mem_filter,mem_Ico,mem_insert,mem_Ioc] <;> grind

lemma difference (t h r : ℕ) :
    let A := fun t h : ℕ => (((Ico t (t+h)).filter Nat.Prime).card.choose (r+1) : ℝ)
    A t (h+1) - A (t+1) h =
      if t.Prime then (((Ioc t (t+h)).filter Nat.Prime).card.choose r : ℝ) else 0 := by
  intro A
  have e : Ico (t+1) (t+1+h) = Ioc t (t+h) := by
    ext p; simp only [mem_Ico,mem_Ioc]; omega
  unfold A
  rw [e, window]
  split
  · rw [card_insert_of_notMem (by simp),Nat.choose_succ_succ,Nat.cast_add]
    ring
  · simp

lemma telescope (x h r : ℕ) :
    let A := fun t h : ℕ => (((Ico t (t+h)).filter Nat.Prime).card.choose (r+1) : ℝ)
    let B := fun j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      (((Ioc t (t+j)).filter Nat.Prime).card.choose r : ℝ)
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
      exact sum_congr rfl fun t _ => (difference t h r).symm
    rw [sum_sub_distrib] at he
    rw [he]
    have hh := sum_range_sub' (fun t => A t h) (x+1)
    rw [sum_sub_distrib] at hh
    linarith

lemma endpoint (x h r : ℕ) :
    let A := fun t h : ℕ => (((Ico t (t+h)).filter Nat.Prime).card.choose (r+1) : ℝ)
    |∑ j ∈ range h, (A 0 j - A (x+1) j)| ≤ (h:ℝ)^(r+2) := by
  intro A
  have hm (t j : ℕ) (hj : j ∈ range h) : A t j ≤ (h:ℝ)^(r+1) := by
    have hc := card_filter_le (Ico t (t+j)) Nat.Prime
    simp only [Nat.card_Ico,Nat.add_sub_cancel_left] at hc
    unfold A
    exact_mod_cast (Nat.choose_le_pow _ (r+1)).trans
      (Nat.pow_le_pow_left (hc.trans (mem_range.mp hj).le) (r+1))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range h, (h:ℝ)^(r+1) := by
      apply sum_le_sum
      intro j hj
      have a := hm 0 j hj
      have b := hm (x+1) j hj
      have hp (t : ℕ) : 0 ≤ A t j := by unfold A; positivity
      rw [abs_le]
      constructor <;> linarith [hp 0,hp (x+1)]
    _ = _ := by simp [pow_succ]; ring

lemma log_power (k : ℕ) (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℕ => (c * Real.log x)^k / (x:ℝ)^s) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^k)
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero,mul_pow,
    mul_div_assoc] using h

lemma mass (h₂ : H2) (h₃ : H3) (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 < c) :
    let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
      (((Ioc t (t+j)).filter Nat.Prime).card.choose r : ℝ)
    Tendsto (fun x : ℕ => (∑ j ∈ range ⌊c * Real.log x⌋₊, B x j) / x)
      atTop (𝓝 (c^(r+1) / (r+1).factorial)) := by
  intro B
  let A := fun t h : ℕ => (((Ico t (t+h)).filter Nat.Prime).card.choose (r+1) : ℝ)
  let H := fun x : ℕ => ⌊c * Real.log x⌋₊
  have he : Tendsto (fun x : ℕ => (∑ j ∈ range (H x), (A 0 j - A (x+1) j)) / x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := log_power (r+2) c 1 (by norm_num)
    simp only [Real.rpow_one] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Function.comp_apply, abs_div, Nat.abs_cast]
    have h0 := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    exact div_le_div_of_nonneg_right ((endpoint x (H x) r).trans
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _)) (by positivity)
  have hl := (interpolate h₂ h₃ (r+1) (by omega) c hc).add he
  rw [add_zero] at hl
  refine hl.congr fun x => ?_
  rw [← add_div, telescope x (H x) r]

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

lemma fixed (h₁ : H1) (h₂ : H2) (h₃ : H3) (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      (((Ioc t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card.choose r : ℝ)) /
        Nat.primeCounting x) atTop (𝓝 (c^r / r.factorial)) := by
  let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
    (((Ioc t (t+j)).filter Nat.Prime).card.choose r : ℝ)
  refine differentiate h₁ B ?_ (fun a => a^(r+1) / (r+1).factorial)
    c _ hc ?_ (mass h₂ h₃ r hr)
  · intro x i j hij
    apply sum_le_sum
    intro t _
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (card_le_card
      (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left hij t)))))
  · have hd := (hasDerivAt_pow (r+1) c).div_const ((r+1).factorial : ℝ)
    rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)] at hd
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact hd

lemma initial (h₁ : H1) (r : ℕ) (w : ℝ) (hw : 0 < w) (c : ℝ) (hc : 0 < c) (hc' : c < w) :
    Tendsto (fun x : ℕ => (x:ℝ)^(c/w) * (c * Real.log x)^r / Nat.primeCounting x)
      atTop (𝓝 0) := by
  have h := (log_power (r+1) c (1-c/w) (sub_pos.mpr ((div_lt_one hw).mpr hc'))).div
    ((show Tendsto _ _ _ from h₁).const_mul c) (by positivity)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hp : 0 < Nat.primeCounting x :=
    lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hx)
  simp only [Pi.div_apply]
  rw [Real.rpow_sub (by positivity),Real.rpow_one,pow_succ]
  field_simp

lemma compare_scales (x r : ℕ) (hx : 1 ≤ x) (w : ℝ) (hw : 0 < w) (c : ℝ) (hc : 0 < c) :
    let S := (range (x+1)).filter Nat.Prime
    let f := fun (t : ℕ) (u : ℝ) =>
      (((Ioc t (t+⌊u⌋₊)).filter Nat.Prime).card.choose r : ℝ)
    (∑ t ∈ S, f t (c * Real.log x)) ≤
      (∑ t ∈ S, f t (w * Real.log t)) + (x:ℝ)^(c/w) * (c * Real.log x)^r ∧
    (∑ t ∈ S, f t (w * Real.log t)) ≤ ∑ t ∈ S, f t (w * Real.log x) := by
  intro S f
  have hmono (t : ℕ) : Monotone (f t) := by
    intro u v huv
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (card_le_card
      (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left (Nat.floor_mono huv) t)))))
  have hx' : 0 < (x:ℝ) := by positivity
  have hl := Real.log_nonneg (by exact_mod_cast hx : 1 ≤ (x:ℝ))
  constructor
  · let y := (x:ℝ)^(c/w)
    let C := (c * Real.log x)^r
    have hy : 0 < y := by unfold y; positivity
    have hC : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ∑ t ∈ S, (f t (w * Real.log t) + if (t:ℝ) ≤ y then C else 0) := by
        apply sum_le_sum
        intro t _
        split
        · have hcard := card_filter_le (Ioc t (t+⌊c * Real.log x⌋₊)) Nat.Prime
          simp only [Nat.card_Ioc,Nat.add_sub_cancel_left] at hcard
          have hu : f t (c * Real.log x) ≤ (⌊c * Real.log x⌋₊:ℝ)^r := by
            unfold f
            exact_mod_cast (Nat.choose_le_pow _ r).trans (Nat.pow_le_pow_left hcard r)
          have hpos : 0 ≤ f t (w * Real.log t) := by unfold f; positivity
          exact (hu.trans (pow_le_pow_left₀ (by positivity)
            (Nat.floor_le (by positivity)) r)).trans (le_add_of_nonneg_left hpos)
        · rename_i ht
          rw [add_zero]
          apply hmono
          have h := Real.log_le_log hy (le_of_not_ge ht)
          unfold y at h
          rw [Real.log_rpow hx'] at h
          rw [div_mul_eq_mul_div] at h
          exact (div_le_iff₀ hw).mp h |>.trans (le_of_eq (mul_comm _ _))
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
        apply add_le_add_right
        refine mul_le_mul_of_nonneg_right ?_ hC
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

lemma moving (h₁ : H1) (h₂ : H2) (h₃ : H3) (r : ℕ) (hr : 1 ≤ r) (w : ℝ) (hw : 0 < w) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      (((Ioc t (t+⌊w * Real.log t⌋₊)).filter Nat.Prime).card.choose r : ℝ)) /
        Nat.primeCounting x) atTop (𝓝 (w^r / r.factorial)) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have hlim : Tendsto (fun c : ℝ => c^r / r.factorial) (𝓝[<] w)
        (𝓝 (w^r / r.factorial)) :=
      ((tendsto_id.pow r).div_const _).mono_left nhdsWithin_le_nhds
    have hu : ∀ᶠ c : ℝ in 𝓝[<] w, 0 < c ∧ c < w ∧ z < c^r / r.factorial :=
      ((lt_mem_nhds hw).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hz)))
    obtain ⟨c,hc,hc',hz'⟩ := hu.exists
    have hh := (fixed h₁ h₂ h₃ r hr c hc).sub (initial h₁ r w hw c hc hc')
    rw [sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,hh.eventually (lt_mem_nhds hz')] with x hx h
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (compare_scales x r hx w hw c hc).1 (by positivity)
  · intro z hz
    have hh := fixed h₁ h₂ h₃ r hr w hw
    filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hz)] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (compare_scales x r hx w hw w hw).2 (by positivity)) h

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379301
-- Credit: @wesleyfei1, following the moment method of Will Sawin (https://mathoverflow.net/a/413344).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c6b0976522f5b6fd4af8a813bf97f8af18adf66/reductions/Erdos912.erdos_912.R2.H2.R1.H2.R2.lean#L18-L35
lemma alternatingError (m k : ℕ) :
    (1 : ℝ) - ∑ r ∈ range k, (-1 : ℝ)^r * ((m+1).choose (r+1) : ℝ) =
      (-1 : ℝ)^k * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, ← sub_sub, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

lemma binomialError (m k : ℕ) :
    |(if 0 < m then (1 : ℝ) else 0) -
      ∑ r ∈ range k, (-1 : ℝ)^r * (m.choose (r+1) : ℝ)| ≤ (m.choose (k+1) : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [if_pos (Nat.succ_pos _), alternatingError, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity), Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

lemma truncated (c : ℝ) :
    Tendsto (fun j : ℕ => ∑ r ∈ range j, (-1:ℝ)^r * (c^(r+1) / (r+1).factorial))
      atTop (𝓝 (1 - Real.exp (-c))) := by
  have h := (Real.summable_pow_div_factorial (-c)).hasSum.tendsto_sum_nat
  rw [← show Real.exp (-c) = ∑' r : ℕ, (-c)^r / r.factorial by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]] at h
  refine ((tendsto_const_nhds (x := (1:ℝ))).sub (h.comp (tendsto_add_atTop_nat 1))).congr
    fun j => ?_
  simp only [Function.comp_apply,sum_range_succ',pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one]
  rw [show ∀ y : ℝ, 1 - (y + 1) = -y by intros;ring,← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [neg_pow c, pow_succ (-1:ℝ)]
  ring

lemma approximate (D : ℕ → ℝ) (A B : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) (L : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 0))
    (hA : ∀ j, Tendsto (A j) atTop (𝓝 (a j)))
    (hB : ∀ j, Tendsto (B j) atTop (𝓝 (b j)))
    (he : ∀ j x, |D x - A j x| ≤ B j x) : Tendsto D atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have h := ha.sub hb
    rw [sub_zero] at h
    obtain ⟨j,hj⟩ := (h.eventually (lt_mem_nhds hz)).exists
    filter_upwards [((hA j).sub (hB j)).eventually (lt_mem_nhds hj)] with x hx
    exact lt_of_lt_of_le hx (by linarith [(abs_le.mp (he j x)).1])
  · intro z hz
    have h := ha.add hb
    rw [add_zero] at h
    obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds hz)).exists
    filter_upwards [((hA j).add (hB j)).eventually (gt_mem_nhds hj)] with x hx
    exact lt_of_le_of_lt (by linarith [(abs_le.mp (he j x)).2]) hx

/-- The error bound is averaged before taking either limit. -/
lemma occupancy (h₁ : H1) (h₂ : H2) (h₃ : H3) (c : ℝ) (hc : 0 < c) :
    let m := fun t : ℕ => ((Ioc t (t+⌊c * Real.log t⌋₊)).filter Nat.Prime).card
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      if 0 < m t then (1:ℝ) else 0) / Nat.primeCounting x)
      atTop (𝓝 (1 - Real.exp (-c))) := by
  intro m
  let B := fun r x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
    ((m t).choose (r+1) : ℝ)) / Nat.primeCounting x
  let b := fun r : ℕ => c^(r+1) / (r+1).factorial
  have hB : ∀ j, Tendsto (B j) atTop (𝓝 (b j)) :=
    fun j => moving h₁ h₂ h₃ (j+1) (by omega) c hc
  refine approximate _ (fun j x => ∑ r ∈ range j, (-1:ℝ)^r * B r x) B
    _ b _ (truncated c)
    ((Real.summable_pow_div_factorial c).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
    (fun j => tendsto_finsetSum _ fun r _ => (hB r).const_mul _) hB ?_
  intro j x
  simp only [B,← mul_div_assoc,← sum_div,← sub_div,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_sum]
  rw [sum_comm (s := range j),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => binomialError (m t) j)

lemma reindex (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto (fun x : ℕ =>
      (∑ t ∈ range (x+1) with Nat.Prime t, f t) / Nat.primeCounting x) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, f (Nat.nth Nat.Prime k)) / n) atTop (𝓝 L) := by
  let p := Nat.nth Nat.Prime
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime (n : ℕ) : Nat.Prime (p n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hcount (n : ℕ) : Nat.primeCounting (p n) = n+1 := by
    change Nat.count Nat.Prime (p n + 1) = _
    rw [Nat.count_succ,if_pos (hprime n),Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hsum (n : ℕ) : (∑ t ∈ range (p n+1) with Nat.Prime t, f t) =
      ∑ k ∈ range (n+1), f (p k) := by
    have him : (range (p n+1)).filter Nat.Prime = (range (n+1)).image p := by
      ext t
      simp only [mem_filter,mem_image,mem_range,Nat.lt_succ_iff]
      constructor
      · rintro ⟨ht,htp⟩
        refine ⟨Nat.count Nat.Prime t,hmono.le_iff_le.mp ?_,Nat.nth_count htp⟩
        rwa [show p (Nat.count Nat.Prime t) = t from Nat.nth_count htp]
      · rintro ⟨k,hk,rfl⟩
        exact ⟨hmono.monotone hk,hprime k⟩
    rw [him,sum_image hmono.injective.injOn]
  refine (hf.comp (hmono.tendsto_atTop.comp (tendsto_sub_atTop_nat 1))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,hsum,hcount,Nat.sub_add_cancel hn]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379535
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
    ((Ioc (p k) (p k+⌊w * Real.log (p k)⌋₊)).filter Nat.Prime).card = 0 ↔
      w * Real.log (p k) < (p (k+1) : ℝ) - p k := by
  intro p
  have h := empty_iff k ⌊w * Real.log (p k)⌋₊
  change _ ↔ p k + _ < p (k+1) at h
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl := Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime k).one_le : 1 ≤ ((p k):ℝ))
  rw [h,← Nat.cast_sub (hm (show k < k+1 by omega)).le,← Nat.floor_lt (by positivity)]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116.main := by
  intro h₁ h₂ h₃ c hc
  let m := fun t : ℕ => ((Ioc t (t+⌊c * Real.log t⌋₊)).filter Nat.Prime).card
  let f := fun t => if 0 < m t then (1:ℝ) else 0
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (reindex f _ (occupancy h₁ h₂ h₃ c hc))
  rw [sub_sub_cancel] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← sum_boole,← Ico_succ_right_eq_Icc,Order.succ_eq_add_one,
    ← sum_Ico_add' _ 0 n 1,Nat.Ico_zero_eq_range]
  have he : (1:ℝ) = (∑ _k ∈ range n, (1:ℝ)) / n := by
    simp [div_self (by positivity : (n:ℝ) ≠ 0)]
  conv_lhs => lhs; rw [he]
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [p,Nat.add_sub_cancel]
  have hg := gap_iff k c hc
  change m (Nat.nth Nat.Prime k) = 0 ↔ _ at hg
  by_cases hk : m (Nat.nth Nat.Prime k) = 0
  · rw [if_pos (hg.mp hk)]
    simp [f,hk]
  · rw [if_neg (mt hg.mpr hk)]
    simp [f,Nat.pos_of_ne_zero hk]
end OMA.R_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1
