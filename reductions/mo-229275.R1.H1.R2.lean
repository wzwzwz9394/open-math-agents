import OMAReductions.R_mo_229275_R1
import Mathlib

-- Reduction mo-229275.R1.H1.R2 of step mo-229275.R1.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379361
-- Generalized from our marked-window argument for OEIS A395565.

/-!
# Prime-anchored moments from ordinary moments at rational scales

The unconditioned input is the factorial moment prediction in the spirit
of Gallagher, On the distribution of primes in short intervals (1976).
There is no conditioning on a prime at either end in H2.

Take a discrete difference in the length, translating the window one step
to isolate a prime at its left endpoint. Endpoint errors telescope. The
anchored counts are monotone, so secants suffice to recover the derivative
of the limiting polynomial. Only fixed scales are used. Monotonicity also extends the
input from rational to real scales. Pass from the global log scale to the
logarithm of the anchor and reindex at the nth prime, omitting p₀ = 2.
-/

namespace OMA.R_mo_229275_R1_H1_R2

open Filter Finset
open scoped Topology

/-- The prime number theorem in counting form. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1)

/-- Binomial moments on intervals starting at all integers. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ q : ℚ, 0 < q → Tendsto (fun x : ℕ =>
    let h := ⌊(q:ℝ) * Real.log x⌋₊
    (∑ t ∈ range (x+1), (((Ico t (t+h)).filter Nat.Prime).card.choose r : ℝ)) / x)
    atTop (𝓝 ((q:ℝ)^r / r.factorial))

lemma interpolate (h₂ : H2) (r : ℕ) (hr : 2 ≤ r) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (∑ t ∈ range (x+1),
      (((Ico t (t+⌊c * Real.log x⌋₊)).filter Nat.Prime).card.choose r : ℝ)) / x)
      atTop (𝓝 (c^r / r.factorial)) := by
  let M := fun a : ℝ => fun x : ℕ => (∑ t ∈ range (x+1),
      (((Ico t (t+⌊a * Real.log x⌋₊)).filter Nat.Prime).card.choose r : ℝ)) / x
  let F := fun a : ℝ => a^r / r.factorial
  have hm (x : ℕ) (hx : 1 ≤ x) (a b : ℝ) (hab : a ≤ b) : M a x ≤ M b x := by
    have hl := Real.log_nonneg (by exact_mod_cast hx : 1 ≤ (x:ℝ))
    refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (by positivity)
    have he := Nat.floor_mono (mul_le_mul_of_nonneg_right hab hl)
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (card_le_card
      (filter_subset_filter _ (Ico_subset_Ico_right (Nat.add_le_add_left he t)))))
  have hf (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : F a ≤ F b :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le hab r) (by positivity)
  have cont : Tendsto F (𝓝 c) (𝓝 (F c)) := (tendsto_id.pow r).div_const _
  change Tendsto (M c) atTop (𝓝 (F c))
  rw [tendsto_order]
  constructor
  · intro z hz
    have he : ∀ᶠ a in 𝓝[<] c, 0 < a ∧ a < c ∧ z < F a :=
      ((lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and
        (Eventually.and self_mem_nhdsWithin
          ((cont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz)))
    obtain ⟨a,ha,hab,hz'⟩ := he.exists
    obtain ⟨q,hq,hqc⟩ := exists_rat_btwn hab
    have hp : 0 < q := by exact_mod_cast ha.trans hq
    have h := h₂ r hr q hp
    filter_upwards [eventually_ge_atTop 1,h.eventually
      (lt_mem_nhds (hz'.trans_le (hf _ _ ha hq.le)))] with x hx hxx
    exact lt_of_lt_of_le hxx (hm x hx _ _ hqc.le)
  · intro z hz
    have he : ∀ᶠ b in 𝓝[>] c, c < b ∧ F b < z :=
      Eventually.and self_mem_nhdsWithin
        ((cont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz))
    obtain ⟨b,hb,hz'⟩ := he.exists
    obtain ⟨q,hcq,hq⟩ := exists_rat_btwn hb
    have hp : 0 < q := by exact_mod_cast hc.trans hcq
    have h := h₂ r hr q hp
    filter_upwards [eventually_ge_atTop 1,h.eventually
      (gt_mem_nhds ((hf _ _ (hc.trans hcq) hq.le).trans_lt hz'))] with x hx hxx
    exact lt_of_le_of_lt (hm x hx _ _ hcq.le) hxx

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
  have hl := (interpolate h₂ (r+1) (by omega) c hc).add he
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

lemma moving (h₁ : H1) (h₂ : H2) (r : ℕ) (hr : 1 ≤ r) (w : ℝ) (hw : 0 < w) :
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
    have hh := (fixed h₁ h₂ r hr c hc).sub (initial h₁ r w hw c hc hc')
    rw [sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,hh.eventually (lt_mem_nhds hz')] with x hx h
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add,← add_div]
    exact div_le_div_of_nonneg_right (compare_scales x r hx w hw c hc).1 (by positivity)
  · intro z hz
    have hh := fixed h₁ h₂ r hr w hw
    filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hz)] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (compare_scales x r hx w hw w hw).2 (by positivity)) h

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

theorem main : H1 → H2 → OMA.R_mo_229275_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_mo_229275_R1.H1
  intro p C w hw j
  simp only [C,remove_anchor]
  rcases j with _ | j
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Nat.card_Icc,hn.ne']
  rcases hw.eq_or_lt with h | h
  · subst w
    simp
  exact reindex (fun t => (((Ioc t (t+⌊w * Real.log t⌋₊)).filter Nat.Prime).card.choose
    (j+1) : ℝ)) _ (moving h₁ h₂ (j+1) (by omega) w h)

end OMA.R_mo_229275_R1_H1_R2
