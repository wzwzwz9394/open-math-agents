import OMAReductions.R_oeis_a082885_R1
import Mathlib

/-!
# Short prime windows and rank inversion for A082885
Credit: @Zihanbubu. Source: https://oeis.org/A082885
Following the relative-density heuristic of @kkvirani in the parent reduction.
H1 tests the prime-window generating functions only at fixed positive arguments.
H2 is the nth-prime form of the prime number theorem. No prime-gap law is asserted.
-/

namespace OMA.R_oeis_a082885_R1_H1_R1
open Filter Finset OMA.S_oeis_a082885
open scoped Topology

open scoped Classical

def H1 : Prop :=
  ∀ z : ℝ, 0 < z → z < 1 →
    Tendsto (fun n : ℕ =>
      (∑ p ∈ (range (Nat.nth Nat.Prime n)).filter Nat.Prime,
        z ^ ((Ioc p (p + ⌊Real.log p⌋₊)).filter Nat.Prime).card) / (n : ℝ))
      atTop (𝓝 (Real.exp (z - 1)))

def H2 : Prop :=
  Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / (n * Real.log n)) atTop (𝓝 1)

lemma empty_iff (p : ℕ) (hp : p.Prime) :
    ((Ioc p (p + ⌊Real.log p⌋₊)).filter Nat.Prime).card = 0 ↔ IsA082885 p := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  change p + 1 ≤ nextPrime p ∧ Nat.Prime (nextPrime p) at h
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro he
    refine ⟨hp, ?_⟩
    by_contra! hbad
    apply he (nextPrime p)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1, ?_⟩, h.2⟩
    have : nextPrime p - p ≤ ⌊Real.log p⌋₊ := by
      rw [Nat.le_floor_iff hl, Nat.cast_sub (le_of_lt h.1)]
      exact hbad
    omega
  · rintro ⟨_, hg⟩ q hq
    obtain ⟨hq', hqP⟩ := mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hq'
    have hmin : nextPrime p ≤ q :=
      Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨hlo,hqP⟩
    have hb : (nextPrime p : ℝ) ≤ (p : ℝ) + (⌊Real.log p⌋₊ : ℝ) := by
      exact_mod_cast hmin.trans hhi
    linarith [Nat.floor_le hl]

lemma sandwich (z : ℝ) (hz : 0 < z) (hz' : z < 1) (n : ℕ) (hn : 0 < n) :
    let ps := (range (Nat.nth Nat.Prime n)).filter Nat.Prime
    let F := (∑ p ∈ ps, z ^ ((Ioc p (p + ⌊Real.log p⌋₊)).filter Nat.Prime).card) / (n : ℝ)
    let A := ((ps.filter IsA082885).card : ℝ) / n
    F - z ≤ A ∧ A ≤ F := by
  classical
  intro ps F A
  have cardp : ps.card = n := by
    exact (Nat.count_eq_card_filter_range Nat.Prime _).symm.trans
      (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n)
  have hp (p : ℕ) (h : p ∈ ps) := empty_iff p (mem_filter.mp h).2
  let w (p : ℕ) := z ^ ((Ioc p (p + ⌊Real.log p⌋₊)).filter Nat.Prime).card
  let e (p : ℕ) : ℝ := if IsA082885 p then 1 else 0
  have he : ∑ p ∈ ps, e p = ((ps.filter IsA082885).card : ℝ) := by
    simp [e]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · have up : ∑ p ∈ ps, w p ≤ ∑ p ∈ ps, (e p + z) := by
      refine sum_le_sum fun p hm => ?_
      dsimp [w, e]
      split_ifs with h
      · rw [(hp p hm).mpr h, pow_zero]
        linarith
      · rw [zero_add]
        exact pow_le_of_le_one hz.le hz'.le (mt (hp p hm).mp h)
    rw [sum_add_distrib, he, sum_const, cardp, nsmul_eq_mul] at up
    change (∑ p ∈ ps, w p) / (n : ℝ) - z ≤ _
    rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · apply div_le_div_of_nonneg_right _ hn'.le
    rw [← he]
    refine sum_le_sum fun p hm => ?_
    dsimp [e]
    split_ifs with h
    · rw [(hp p hm).mpr h, pow_zero]
    · positivity

lemma density (h : H1) :
    Tendsto (fun n : ℕ => (Nat.count IsA082885 (Nat.nth Nat.Prime n) : ℝ) / n)
      atTop (𝓝 (Real.exp (-1))) := by
  let D (n : ℕ) := (Nat.count IsA082885 (Nat.nth Nat.Prime n) : ℝ) / n
  let F (z : ℝ) (n : ℕ) :=
    (∑ p ∈ (range (Nat.nth Nat.Prime n)).filter Nat.Prime,
      z ^ ((Ioc p (p + ⌊Real.log p⌋₊)).filter Nat.Prime).card) / (n : ℝ)
  have bounds (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
      ∀ᶠ n in atTop, F z n - z ≤ D n ∧ D n ≤ F z n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [D]
    rw [Nat.count_eq_card_filter_range]
    have eq : (fun p => Nat.Prime p ∧ IsA082885 p) = IsA082885 := by
      ext p
      exact ⟨And.right, fun hp => ⟨hp.1, hp⟩⟩
    simpa only [filter_filter, eq] using sandwich z hz hz' n hn
  have cont : Tendsto (fun z : ℝ => Real.exp (z - 1)) (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
    have hh : ContinuousWithinAt (fun z : ℝ => Real.exp (z - 1)) (Set.Ioi 0) 0 := by fun_prop
    simpa only [zero_sub] using hh.tendsto
  have near : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ z < 1 :=
    (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  apply tendsto_order.2
  constructor
  · intro a ha
    have hc : Tendsto (fun z : ℝ => Real.exp (z - 1) - z) (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
      simpa using cont.sub (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨z, ⟨hz,hz'⟩, hza⟩ := (near.and (hc.eventually (lt_mem_nhds ha))).exists
    filter_upwards [((h z hz hz').sub_const z).eventually (lt_mem_nhds hza),
      bounds z hz hz'] with n hn hb
    exact lt_of_lt_of_le hn hb.1
  · intro a ha
    obtain ⟨z, ⟨hz,hz'⟩, hza⟩ := (near.and (cont.eventually (gt_mem_nhds ha))).exists
    filter_upwards [(h z hz hz').eventually (gt_mem_nhds hza),
      bounds z hz hz'] with n hn hb
    exact lt_of_le_of_lt hb.2 hn

lemma ranks (hd :
    Tendsto (fun n : ℕ => (Nat.count IsA082885 (Nat.nth Nat.Prime n) : ℝ) / n)
      atTop (𝓝 (Real.exp (-1)))) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      (∀ n, Nat.nth Nat.Prime (r n) = a n) ∧
      Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 (Real.exp 1)) := by
  have nt : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inf : (Set.ofPred IsA082885).Infinite := by
    intro hf
    have big := hd.pos_mul_atTop (Real.exp_pos _) nt
    obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (big.eventually (eventually_gt_atTop (hf.toFinset.card : ℝ)))).exists
    change _ < (_ / (n : ℝ)) * n at hlt
    rw [div_mul_cancel₀ _ (by positivity)] at hlt
    exact (not_lt.mpr (show (Nat.count IsA082885 (Nat.nth Nat.Prime n) : ℝ) ≤ _ by
      exact_mod_cast Nat.count_le_card hf (Nat.nth Nat.Prime n))) hlt
  let r (n : ℕ) := Nat.count Nat.Prime (a n)
  have eq (n : ℕ) : Nat.nth Nat.Prime (r n) = a n :=
    Nat.nth_count (show Nat.Prime (a n) from (Nat.nth_mem_of_infinite inf n).1)
  have rm : StrictMono r := by
    intro i j hij
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    rw [eq, eq]
    exact Nat.nth_strictMono inf hij
  refine ⟨r, rm.tendsto_atTop, eq, ?_⟩
  have rev : Tendsto (fun n : ℕ => (n : ℝ) / r n) atTop (𝓝 (Real.exp (-1))) := by
    refine (hd.comp rm.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, eq, a, Nat.count_nth_of_infinite inf]
  simpa only [Real.exp_neg, inv_inv, inv_div] using rev.inv₀ (Real.exp_pos _).ne'

lemma interpolate (hp : H2) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (he : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 (Real.exp 1))) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (r n) : ℝ) / Nat.nth Nat.Prime n)
      atTop (𝓝 (Real.exp 1)) := by
  have hl : Tendsto (fun n : ℕ => Real.log (r n) / Real.log n) atTop (𝓝 1) := by
    have hh := (he.log (Real.exp_pos _).ne').div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hsum := hh.add_const 1
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hr.eventually (eventually_gt_atTop 1)] with n hn hnr
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hn'' := (Real.log_pos hn').ne'
    simp only [Function.comp_apply, Real.log_div (by positivity : (r n : ℝ) ≠ 0)
      (by positivity : (n : ℝ) ≠ 0)]
    field_simp
    ring
  unfold H2 at hp
  have prod := ((hp.comp hr).div hp one_ne_zero).mul (he.mul hl)
  rw [div_one, one_mul, mul_one] at prod
  refine prod.congr' ?_
  filter_upwards [eventually_gt_atTop 1, hr.eventually (eventually_gt_atTop 1)] with n hn hnr
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hnr' : 1 < (r n : ℝ) := by exact_mod_cast hnr
  have hlog := Real.log_pos hn'
  have hlog' := Real.log_pos hnr'
  have hprime := (Nat.prime_nth_prime n).pos
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

theorem main : H1 → H2 → OMA.R_oeis_a082885_R1.H1 := by
  intro h hp
  obtain ⟨r, hr, eq, he⟩ := ranks (density h)
  change Tendsto (fun n : ℕ => (a n : ℝ) / Nat.nth Nat.Prime n) atTop (𝓝 (Real.exp 1))
  simpa only [eq] using interpolate hp r hr he

end OMA.R_oeis_a082885_R1_H1_R1
