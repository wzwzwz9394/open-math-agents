import OMAReductions.R_oeis_a395565_R1_H2_R1
import Mathlib

-- Reduction oeis-a395565.R1.H2.R1.H1.R1 of step oeis-a395565.R1.H2.R1.H1
-- Credit: @kumagi

/-!
# Recovering marked prime windows from ordinary short interval moments

The unconditioned input is the factorial moment prediction in the spirit
of Gallagher, On the distribution of primes in short intervals (1976).
There is no conditioning on a prime at either end in H2.

Take a discrete difference in the length, translating the window one step
to isolate a prime at its left endpoint. Endpoint errors telescope. The
anchored counts are monotone, so secants suffice to recover the derivative
of the limiting polynomial. Only fixed scales are used. Finally pass from
the global log scale to the logarithm of the anchor.
-/

namespace OMA.R_oeis_a395565_R1_H2_R1_H1_R1

open Filter Finset
open scoped Topology

/-- The prime number theorem in counting form. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)

/-- Binomial moments on intervals starting at all integers. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ c : ℝ, 0 < c → Tendsto (fun x : ℕ =>
    let h := ⌊c * Real.log x⌋₊
    (∑ t ∈ range (x+1), (((Ico t (t+h)).filter Nat.Prime).card.choose r : ℝ)) / x)
    atTop (𝓝 (c^r / r.factorial))

lemma mark (m k : ℕ) :
    (m:ℝ) * ((m-1).choose k : ℝ) = ((m.choose (k+1)):ℝ) * (k+1:ℝ) := by
  cases m with
  | zero => simp
  | succ m => exact_mod_cast Nat.add_one_mul_choose_eq m k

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

lemma mass (h₂ : H2) (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 < c) :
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
  have hl := (h₂ (r+1) (by omega) c hc).add he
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

lemma fixed (h₁ : H1) (h₂ : H2) (r : ℕ) (hr : 1 ≤ r) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      (((Ioc t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card.choose r : ℝ)) /
        Nat.primeCounting x) atTop (𝓝 (c^r / r.factorial)) := by
  let B := fun x j : ℕ => ∑ t ∈ range (x+1) with Nat.Prime t,
    (((Ioc t (t+j)).filter Nat.Prime).card.choose r : ℝ)
  refine differentiate h₁ B ?_ (fun a => a^(r+1) / (r+1).factorial)
    c _ hc ?_ (mass h₂ r hr)
  · intro x i j hij
    apply sum_le_sum
    intro t _
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (card_le_card
      (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left hij t)))))
  · have hd := (hasDerivAt_pow (r+1) c).div_const ((r+1).factorial : ℝ)
    rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)] at hd
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact hd

lemma initial (h₁ : H1) (r : ℕ) (c : ℝ) (hc : 0 < c) (hc' : c < 2) :
    Tendsto (fun x : ℕ => (x:ℝ)^(c/2) * (c * Real.log x)^r / Nat.primeCounting x)
      atTop (𝓝 0) := by
  have h := (log_power (r+1) c (1-c/2) (by linarith)).div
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

lemma represent (t : ℕ) (ht : Nat.Prime t) :
    ((Ioc t (3*t)).filter fun q => Nat.Prime q ∧ (q:ℝ)-t ≤ 2*Real.log t) =
      (Ioc t (t+⌊2 * Real.log t⌋₊)).filter Nat.Prime := by
  have h0 := Real.log_nonneg (by exact_mod_cast ht.pos : 1 ≤ (t:ℝ))
  have hh : ⌊2 * Real.log t⌋₊ ≤ 2*t := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 2*Real.log t)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by norm_num))
  ext q
  simp only [mem_filter,mem_Ioc]
  by_cases hq : t < q
  · rw [← Nat.cast_sub hq.le,← Nat.le_floor_iff (by positivity)]
    constructor
    · rintro ⟨⟨_,_⟩,hp,hd⟩
      exact ⟨⟨hq,by omega⟩,hp⟩
    · rintro ⟨⟨_,hu⟩,hp⟩
      exact ⟨⟨hq,by omega⟩,hp,by omega⟩
  · simp [hq]

lemma compare_scales (x r : ℕ) (hx : 1 ≤ x) (c : ℝ) (hc : 0 < c) :
    let S := (range (x+1)).filter Nat.Prime
    let f := fun (t : ℕ) (u : ℝ) =>
      (((Ioc t (t+⌊u⌋₊)).filter Nat.Prime).card.choose r : ℝ)
    (∑ t ∈ S, f t (c * Real.log x)) ≤
      (∑ t ∈ S, f t (2 * Real.log t)) + (x:ℝ)^(c/2) * (c * Real.log x)^r ∧
    (∑ t ∈ S, f t (2 * Real.log t)) ≤ ∑ t ∈ S, f t (2 * Real.log x) := by
  intro S f
  have hmono (t : ℕ) : Monotone (f t) := by
    intro u v huv
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (card_le_card
      (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left (Nat.floor_mono huv) t)))))
  have hx' : 0 < (x:ℝ) := by positivity
  have hl := Real.log_nonneg (by exact_mod_cast hx : 1 ≤ (x:ℝ))
  constructor
  · let y := (x:ℝ)^(c/2)
    let C := (c * Real.log x)^r
    have hy : 0 < y := by unfold y; positivity
    have hC : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ∑ t ∈ S, (f t (2 * Real.log t) + if (t:ℝ) ≤ y then C else 0) := by
        apply sum_le_sum
        intro t _
        split
        · have hcard := card_filter_le (Ioc t (t+⌊c * Real.log x⌋₊)) Nat.Prime
          simp only [Nat.card_Ioc,Nat.add_sub_cancel_left] at hcard
          have hu : f t (c * Real.log x) ≤ (⌊c * Real.log x⌋₊:ℝ)^r := by
            unfold f
            exact_mod_cast (Nat.choose_le_pow _ r).trans (Nat.pow_le_pow_left hcard r)
          have hpos : 0 ≤ f t (2 * Real.log t) := by unfold f; positivity
          exact (hu.trans (pow_le_pow_left₀ (by positivity)
            (Nat.floor_le (by positivity)) r)).trans (le_add_of_nonneg_left hpos)
        · rename_i ht
          rw [add_zero]
          apply hmono
          have h := Real.log_le_log hy (le_of_not_ge ht)
          unfold y at h
          rw [Real.log_rpow hx'] at h
          linarith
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
  · refine sum_le_sum fun t ht => hmono t (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h := mem_filter.mp ht
    exact Real.log_le_log (by exact_mod_cast h.2.pos)
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp h.1))

lemma moving (h₁ : H1) (h₂ : H2) (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1) with Nat.Prime t,
      (((Ioc t (t+⌊2 * Real.log t⌋₊)).filter Nat.Prime).card.choose r : ℝ)) /
        Nat.primeCounting x) atTop (𝓝 ((2:ℝ)^r / r.factorial)) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have hlim : Tendsto (fun c : ℝ => c^r / r.factorial) (𝓝[<] 2)
        (𝓝 ((2:ℝ)^r / r.factorial)) :=
      ((tendsto_id.pow r).div_const _).mono_left nhdsWithin_le_nhds
    have hu : ∀ᶠ c : ℝ in 𝓝[<] 2, 0 < c ∧ c < 2 ∧ z < c^r / r.factorial :=
      ((lt_mem_nhds (by norm_num : (0:ℝ) < 2)).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hz)))
    obtain ⟨c,hc,hc',hz'⟩ := hu.exists
    have hh := (fixed h₁ h₂ r hr c hc).sub (initial h₁ r c hc hc')
    rw [sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,hh.eventually (lt_mem_nhds hz')] with x hx h
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (compare_scales x r hx c hc).1 (by positivity)
  · intro z hz
    have hh := fixed h₁ h₂ r hr 2 (by norm_num)
    filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hz)] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (compare_scales x r hx 2 (by norm_num)).2 (by positivity)) h

theorem main : H1 → H2 → OMA.R_oeis_a395565_R1_H2_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_oeis_a395565_R1_H2_R1.H1
  intro b k
  have hh := (moving h₁ h₂ (k+1) (by omega)).mul_const (k+1:ℝ)
  have he : (2:ℝ)^(k+1) / (k+1).factorial * (k+1:ℝ) = 2 * (2^k / k.factorial) := by
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [he] at hh
  refine hh.congr fun x => ?_
  rw [div_mul_eq_mul_div,sum_mul]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [mark]
  unfold b
  rw [represent t (mem_filter.mp ht).2]

end OMA.R_oeis_a395565_R1_H2_R1_H1_R1
