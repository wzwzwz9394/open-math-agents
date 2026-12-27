import OMAReductions.R_Erdos912_erdos_912_R1
import Mathlib

/-!
# Erdős 912: tightness of the multiplicity distribution

The exponents in n! and the integer quotients n/p induce exactly the same
partition of the primes up to n. Among the distinct quotients, those with
more than m² representatives are at most 11 sqrt(n/log n) / m, uniformly
for n ≥ 3. Thus fixed, exact multiplicities suffice, with no assumption
about tails, high moments, or the values of the individual limits.

The multiplicity statistics are suggested by Owmire09 and the observation
on dropping higher powers appears in Tao's edit at
https://www.erdosproblems.com/forum/thread/912 .
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos912.erdos_912.R2.lean
-- Credit: @cj-55m for factorization_of_large_prime, log_le_sqrt,
-- prime_count_upper and the scale calculations adapted in tail_bound.
-/

open Finset Filter
open scoped Topology

namespace OMA.R_Erdos912_erdos_912_R1_H2_R2

theorem factorization_of_large_prime {p n : ℕ} (hp : p.Prime) (hn : n < p * p) :
    n.factorial.factorization p = n / p := by
  have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) (by simpa [pow_two] using hn)
  rw [Nat.factorization_factorial hp hl]
  norm_num

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ √x := by
  have h : 0 < √x / 2 := by positivity
  have heq : Real.log (√x / 2) = Real.log x / 2 - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le]
  linarith only [Real.log_le_sub_one_of_pos h, heq, Real.log_two_lt_d9]

theorem prime_count_upper {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 5 * x / Real.log x := by
  have hx' : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hroot : √x ≤ x / Real.log x := by
    apply (le_div_iff₀ hl).2
    calc
      _ ≤ √x * √x := mul_le_mul_of_nonneg_left (log_le_sqrt hx') (Real.sqrt_nonneg _)
      _ = x := by rw [← pow_two, Real.sq_sqrt hx'.le]
  have hp := Chebyshev.pi_le_log4_mul_div hx
  rw [Real.log_sqrt hx'.le] at hp
  have hl4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have he : Real.log 4 * x / (Real.log x / 2) = (2 * Real.log 4) * (x / Real.log x) := by ring
  rw [he] at hp
  have hmul := mul_le_mul_of_nonneg_right (show 2 * Real.log 4 ≤ 4 by linarith only [hl4])
    (div_nonneg hx'.le hl.le)
  rw [mul_div_assoc]
  linarith only [hp, hroot, hmul]

lemma quotient_strict {n p q : ℕ} (hp : 0 < p) (hpq : p < q) (hs : p*p ≤ n) :
    n/q < n/p := by
  have h := (Nat.le_div_iff_mul_le hp).mpr hs
  apply (Nat.div_lt_iff_lt_mul (hp.trans hpq)).mpr
  have ht := Nat.mul_le_mul_left (n/p) hpq
  rw [Nat.mul_succ] at ht
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n/p))
  rw [Nat.succ_mul] at hi
  omega

lemma small_strict {n p : ℕ} (hp : p.Prime) (hs : p*p ≤ n) :
    n/p < n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 3 by omega)]
  have sub : ({1,2} : Finset ℕ) ⊆ Ico 1 (Nat.log p n + 3) := by
    intro i hi
    simp at hi
    rw [mem_Ico]
    omega
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  have h := Nat.div_pos hs (Nat.mul_pos hp.pos hp.pos)
  simp [pow_two, h]

lemma ordered {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    n.factorial.factorization p = n.factorial.factorization q ↔ n/p = n/q := by
  by_cases hs : p*p ≤ n
  · have hh := (Nat.factorization_factorial_le_div_pred hq n).trans
      (Nat.div_le_div_left (show p ≤ q-1 by omega) hp.pos)
    have h₁ := small_strict hp hs
    have h₂ := quotient_strict hp.pos hlt hs
    omega
  · have hq' := (lt_of_not_ge hs).trans_le (Nat.mul_le_mul hlt.le hlt.le)
    rw [factorization_of_large_prime hp (lt_of_not_ge hs), factorization_of_large_prime hq hq']

lemma same_fibers {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    n.factorial.factorization p = n.factorial.factorization q ↔ n/p = n/q := by
  rcases lt_trichotomy p q with h|h|h
  · exact ordered hp hq h
  · subst q; simp
  · rw [eq_comm, ordered hq hp h, eq_comm]

theorem exact_count (n : ℕ) :
    Erdos912.h n = ((Nat.primesLE n).image (fun p => n/p)).card := by
  classical
  let e := n.factorial.factorization
  have rep : ∀ a ∈ e.frange, ∃ p ∈ Nat.primesLE n, e p = a := by
    intro a ha
    obtain ⟨h0,p,rfl⟩ := Finsupp.mem_frange.mp ha
    have hp : p.Prime := by
      by_contra hn
      exact h0 (Nat.factorization_eq_zero_of_not_prime _ hn)
    have hpn : p ≤ n := by
      by_contra! hn
      exact h0 (Nat.factorization_factorial_eq_zero_of_lt hn)
    exact ⟨p, Nat.mem_primesLE.mpr ⟨hpn,hp⟩,rfl⟩
  choose f hf he using rep
  have prime := fun a ha => (Nat.mem_primesLE.mp (hf a ha)).2
  change e.frange.card = _
  refine card_bij (fun a ha => n/f a ha) (fun a ha => mem_image_of_mem _ (hf a ha)) ?_ ?_
  · intro a ha b hb hab
    exact (he a ha).symm.trans (((same_fibers (prime a ha) (prime b hb)).mpr hab).trans (he b hb))
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨hpn,hpr⟩ := Nat.mem_primesLE.mp hp
    have hnz : e p ≠ 0 := by
      by_cases hs : p*p ≤ n
      · exact (lt_of_le_of_lt (Nat.zero_le _) (small_strict hpr hs)).ne'
      · exact (factorization_of_large_prime hpr (lt_of_not_ge hs)).trans_ne
          (Nat.div_pos hpn hpr.pos).ne'
    have hm : e p ∈ e.frange := Finsupp.mem_frange.mpr ⟨hnz,p,rfl⟩
    exact ⟨e p,hm,(same_fibers (prime _ hm) hpr).mp (he _ hm)⟩

section Counts

variable (d : ℕ → ℕ → ℕ)
  (hd : ∀ n k, d n k = Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1)))
include hd

lemma fiber (n k : ℕ) (hk : 1 ≤ k) :
    d n k = ((Nat.primesLE n).filter (fun p => n/p = k)).card := by
  have seteq : (Nat.primesLE n).filter (fun p => n/p = k) =
      Nat.primesLE (n/k) \ Nat.primesLE (n/(k+1)) := by
    ext p
    rw [mem_filter, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.mem_primesLE]
    by_cases hp : p.Prime
    · have hp0 := hp.pos
      have h1 : p ≤ n/k ↔ k ≤ n/p := by
        rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hp0, mul_comm]
      have h2 : p ≤ n/(k+1) ↔ k+1 ≤ n/p := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.le_div_iff_mul_le hp0, mul_comm]
      have hh := Nat.div_le_self n k
      simp only [hp, and_true, h1, h2]
      omega
    · simp [hp]
  rw [hd, seteq, card_sdiff_of_subset (Nat.primesLE_mono (Nat.div_le_div_left
    (Nat.le_succ k) hk)), Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

lemma decompose (n R : ℕ) :
    Erdos912.h n = (∑ r ∈ Icc 1 R, ((Icc 1 n).filter (fun k => d n k = r)).card) +
      ((Icc 1 n).filter (fun k => R < d n k)).card := by
  have bins : (Nat.primesLE n).image (fun p => n/p) =
      (Icc 1 n).filter (fun k => 0 < d n k) := by
    ext k
    rw [mem_image, mem_filter]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
      have pos := Nat.div_pos hle hprime.pos
      refine ⟨mem_Icc.mpr ⟨pos,Nat.div_le_self _ _⟩, ?_⟩
      rw [fiber d hd n _ pos]
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    · rintro ⟨hk,hpos⟩
      rw [fiber d hd n _ (mem_Icc.mp hk).1] at hpos
      obtain ⟨p,hp⟩ := card_pos.mp hpos
      exact ⟨p,mem_filter.mp hp⟩
  rw [exact_count, bins, sum_card_fiberwise_eq_card_filter]
  set S := (Icc 1 n).filter (fun k => 0 < d n k)
  have left : S.filter (fun k => d n k ≤ R) =
      (Icc 1 n).filter (fun k => d n k ∈ Icc 1 R) := by
    ext k
    simp only [S, mem_filter, mem_Icc]
    omega
  have right : S.filter (fun k => ¬ d n k ≤ R) =
      (Icc 1 n).filter (fun k => R < d n k) := by
    ext k
    simp only [S, mem_filter, mem_Icc]
    omega
  rw [← left, ← right, card_filter_add_card_filter_not]

lemma heavy (n m : ℕ) (X Y : ℝ) (hy : 0 < Y) (hxy : X*Y = n) :
    let T := (Icc 1 n).filter (fun k => m^2 < d n k)
    T.card ≤ ⌊Y⌋₊ + (T.filter (fun k : ℕ => Y < (k : ℝ))).card ∧
      (T.filter (fun k : ℕ => Y < (k : ℝ))).card * m^2 ≤ Nat.primeCounting ⌊X⌋₊ := by
  intro T
  let U := T.filter (fun k : ℕ => Y < (k : ℝ))
  constructor
  · have h : T ⊆ Icc 1 ⌊Y⌋₊ ∪ U := by
      intro k hk
      by_cases h : Y < (k : ℝ)
      · exact mem_union_right _ (mem_filter.mpr ⟨hk,h⟩)
      · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,
          Nat.le_floor (le_of_not_gt h)⟩)
    have hc := (card_le_card h).trans (card_union_le _ _)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc
  · have sub : (Nat.primesLE n).filter (fun p => n/p ∈ U) ⊆ Nat.primesLE ⌊X⌋₊ := by
      intro p hp
      obtain ⟨hp',hu⟩ := mem_filter.mp hp
      refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,(Nat.mem_primesLE.mp hp').2⟩
      have ha : Y < ((n/p : ℕ) : ℝ) := (mem_filter.mp hu).2
      have hb : (p : ℝ) * ((n/p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n p
      apply le_of_mul_le_mul_right _ hy
      rw [hxy]
      exact (mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg p)).trans hb
    calc
      U.card * m^2 = ∑ _k ∈ U, m^2 := by simp
      _ ≤ ∑ k ∈ U, ((Nat.primesLE n).filter (fun p => n/p = k)).card := by
        apply sum_le_sum
        intro k hk
        have h := mem_filter.mp (mem_filter.mp hk).1
        rw [← fiber d hd n k (mem_Icc.mp h.1).1]
        exact h.2.le
      _ ≤ Nat.primeCounting ⌊X⌋₊ := by
        rw [sum_card_fiberwise_eq_card_filter, ← Nat.primesLE_card_eq_primeCounting]
        exact card_le_card sub

/-- A uniform bound independent of any conjecture on prime gaps. -/
theorem tail_bound (n m : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) :
    (((Icc 1 n).filter (fun k => m^2 < d n k)).card : ℝ) ≤
      11 / m * ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < L := by linarith
  set X := √((n : ℝ) * L) with hXdef
  set Y := √((n : ℝ) / L) with hYdef
  have hY0 : 0 < Y := Real.sqrt_pos.2 (div_pos hn0 hL0)
  have hXY : X = Y * L := by
    rw [hXdef, hYdef, show (n : ℝ) * L = ((n : ℝ) / L) * L ^ 2 by field_simp,
      Real.sqrt_mul (div_nonneg hn0.le hL0.le), Real.sqrt_sq hL0.le]
  have hXYn : X * Y = n := by
    rw [hXdef, hYdef, ← Real.sqrt_mul (by positivity), show (n : ℝ) * L * ((n : ℝ) / L) = n ^ 2 by
      field_simp, Real.sqrt_sq hn0.le]
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    apply Real.one_le_sqrt.2
    rw [le_div_iff₀ hL0, one_mul]
    linarith [Real.log_le_sub_one_of_pos hn0]
  have hX0 : 0 < X := by rw [hXY]; positivity
  have hX1 : 1 < X := by rw [hXY]; nlinarith
  have hmx : X ≤ m * X := le_mul_of_one_le_left hX0.le hm1
  have hpi := prime_count_upper (hX1.trans_le hmx)
  have hlog : L/2 ≤ Real.log (m * X) := by
    apply le_trans _ (Real.log_le_log hX0 hmx)
    rw [hXdef, Real.log_sqrt (by positivity), Real.log_mul hn0.ne' hL0.ne']
    linarith [Real.log_nonneg hL1]
  have hpi' : (Nat.primeCounting ⌊m * X⌋₊ : ℝ) ≤ 10 * m * Y := by
    apply hpi.trans
    rw [div_le_iff₀ (by linarith)]
    calc
      5 * (m * X) = 10 * m * Y * (L/2) := by rw [hXY]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  let T := (Icc 1 n).filter (fun k => m^2 < d n k)
  let U := T.filter (fun k : ℕ => Y / m < (k : ℝ))
  have hy : 0 < Y / m := by positivity
  have prod : (m * X) * (Y / m) = (n : ℝ) := by
    calc
      _ = X * Y := by field_simp
      _ = _ := hXYn
  obtain ⟨hT,hU⟩ := heavy d hd n m (m * X) (Y / m) hy prod
  have hT' : (T.card : ℝ) ≤ (⌊Y / m⌋₊ : ℝ) + (U.card : ℝ) := by exact_mod_cast hT
  have hU' : (U.card : ℝ) * (m : ℝ)^2 ≤ Nat.primeCounting ⌊m * X⌋₊ := by exact_mod_cast hU
  have bound : (U.card : ℝ) ≤ 10 * Y / m := by
    apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ)^2 by positivity)
    exact (hU'.trans hpi').trans_eq (by field_simp)
  rw [← Real.sqrt_eq_rpow]
  change (T.card : ℝ) ≤ 11 / m * Y
  exact (hT'.trans (add_le_add (Nat.floor_le hy.le) bound)).trans_eq (by ring)

end Counts

/-- Quotient intervals containing just one prime. -/
def H1 : Prop :=
  ∃ c : ℝ, Tendsto (fun n : ℕ =>
    (((Icc 1 n).filter (fun k => Nat.primeCounting (n/k) -
      Nat.primeCounting (n/(k+1)) = 1)).card : ℝ) /
        ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)) atTop (𝓝 c)

/-- Multiple occupancy, one fixed multiplicity at a time. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, Tendsto (fun n : ℕ =>
    (((Icc 1 n).filter (fun k => Nat.primeCounting (n/k) -
      Nat.primeCounting (n/(k+1)) = r)).card : ℝ) /
        ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)) atTop (𝓝 c)

lemma approximate (d : ℕ → ℕ → ℕ)
    (hd : ∀ n k, d n k = Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1)))
    (n m : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) :
    let Y := ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)
    dist ((Erdos912.h n : ℝ) / Y)
      (∑ r ∈ Icc 1 (m^2), (((Icc 1 n).filter (fun k => d n k = r)).card : ℝ) / Y)
      ≤ 11 / (m : ℝ) := by
  intro Y
  have hp : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hp
  have hy : 0 < Y := Real.rpow_pos_of_pos (div_pos (by positivity) hl) _
  rw [Real.dist_eq, decompose d hd n (m^2), Nat.cast_add, Nat.cast_sum, add_div, sum_div,
    add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ hy).mpr (tail_bound d hd n m hn hm)

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_R1.H2 := by
  intro single multiple
  let d := fun n k : ℕ => Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1))
  let Y := fun n : ℕ => ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)
  let F := fun r n : ℕ => (((Icc 1 n).filter (fun k => d n k = r)).card : ℝ) / Y n
  let H := fun n : ℕ => (Erdos912.h n : ℝ) / Y n
  have limits : ∀ r : ℕ, 1 ≤ r → ∃ c : ℝ, Tendsto (F r) atTop (𝓝 c) := by
    intro r hr
    rcases hr.eq_or_lt with h|h
    · subst r; exact single
    · exact multiple r h
  choose! c hc using limits
  change ∃ L : ℝ, Tendsto H atTop (𝓝 L)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (33 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have small : 11 / (m : ℝ) < ε/3 := by
    rw [div_lt_iff₀ hm0]
    linarith [(div_lt_iff₀ hε).mp hm]
  let G := fun n => ∑ r ∈ Icc 1 (m^2), F r n
  have hg : Tendsto G atTop (𝓝 (∑ r ∈ Icc 1 (m^2), c r)) :=
    tendsto_finsetSum _ fun r hr => hc r (mem_Icc.mp hr).1
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/3) (by positivity)
  have close : ∀ n ≥ 3, dist (H n) (G n) < ε/3 :=
    fun n hn => (approximate d (fun _ _ => rfl) n m hn hm1).trans_lt small
  refine ⟨max N 3, ?_⟩
  intro i hi j hj
  have hi' := close i (by omega)
  have hj' := close j (by omega)
  have mid := hN i (by omega) j (by omega)
  rw [dist_comm (H j)] at hj'
  linarith only [hi', hj', mid, dist_triangle (H i) (G i) (H j),
    dist_triangle (G i) (G j) (H j)]

end OMA.R_Erdos912_erdos_912_R1_H2_R2
