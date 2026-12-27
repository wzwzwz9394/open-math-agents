import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2
import Mathlib

/-!
# Erdős 912, Tao upper bound via weighted counts of primes

Let V(r) count primes p ≤ n whose quotient ⌊n/p⌋ occurs exactly r times.
The number of distinct quotients of multiplicity r is V(r)/r. For a
Poisson law with intensity 2/t² integrated over t > 0, consecutive
prime-weighted masses have ratio (2r-1)/(2r), by the gamma recurrence.
We use only a one-sided inequality for the *sum* of the resulting
discrepancies over each fixed dyadic block. This permits cancellation.

The discrepancy 2 V(r+1) - (2-1/r) V(r) telescopes up to V(r)/r.
Consequently the total count is bounded by twice the singleton count,
the block errors, and an unconditional O(1/m) normalized truncation error.
No uniformity across the blocks or convergence of the separate counts
is required. The two prime estimates below remain conjectural.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382163
-- Credit: @kumagi for the exact counts and uniform tail bound reused here.
See also Heyman and Miraj https://arxiv.org/abs/2309.16072 §3 for the
quotient identity. The prime model and the multiplicity question come
from Tao and Owmire09 at https://www.erdosproblems.com/forum/thread/912 .
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos912.erdos_912.R2.lean
-- Credit: @cj-55m for factorization_of_large_prime, log_le_sqrt,
-- prime_count_upper and the scale calculations adapted in tail_bound.
-/

open Finset Filter
open scoped Topology

namespace OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R3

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

section Weighted

variable (d : ℕ → ℕ → ℕ)
  (hd : ∀ n k, d n k = Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1)))
  (V : ℕ → ℕ → ℝ)
  (hV : ∀ n r, V n r = (((Nat.primesLE n).filter (fun p => d n (n/p) = r)).card : ℝ))

include hd hV

lemma weight (n r : ℕ) :
    V n r = (((Icc 1 n).filter (fun k => d n k = r)).card : ℝ) * r := by
  let K := (Icc 1 n).filter (fun k => d n k = r)
  have eq : (Nat.primesLE n).filter (fun p => d n (n/p) = r) =
      (Nat.primesLE n).filter (fun p => n/p ∈ K) := by
    ext p
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hp => ?_
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    have hk : n/p ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.div_pos hle hprime.pos,Nat.div_le_self _ _⟩
    simp only [K, mem_filter, hk, true_and]
  rw [hV, eq, ← sum_card_fiberwise_eq_card_filter]
  have h : ∀ k ∈ K, ((Nat.primesLE n).filter (fun p => n/p = k)).card = r := by
    intro k hk
    obtain ⟨hk',he⟩ := mem_filter.mp hk
    rwa [← fiber d hd n _ (mem_Icc.mp hk').1]
  rw [sum_const_nat h, Nat.cast_mul]

lemma telescope (n R : ℕ) (hR : 1 ≤ R) :
    (∑ r ∈ Ico 1 R, (2 * V n (r+1) - (2 - 1/(r : ℝ)) * V n r)) =
      2 * V n R - 2 * V n 1 +
        ∑ r ∈ Ico 1 R, (((Icc 1 n).filter (fun k => d n k = r)).card : ℝ) := by
  rw [← sum_Ico_sub (fun i => 2 * V n i) hR, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have h : (0 : ℝ) < r := by exact_mod_cast (mem_Ico.mp hr).1
  rw [weight d hd V hV n r]
  field_simp
  ring

/-- The end term has a good sign, even without an estimate for V(n,R). -/
lemma upper (n m R : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) (hR : m^2 < R) :
    (Erdos912.h n : ℝ) ≤ 2 * V n 1 +
      (∑ r ∈ Ico 1 R, (2 * V n (r+1) - (2 - 1/(r : ℝ)) * V n r)) +
        11 / m * ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ) := by
  have hsub : Icc 1 (m^2) ⊆ Ico 1 R :=
    fun r hr => mem_Ico.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans_lt hR⟩
  have hpos : 0 ≤ V n R := by rw [hV]; positivity
  rw [decompose d hd n (m^2), Nat.cast_add, Nat.cast_sum, telescope d hd V hV n R (by omega)]
  apply add_le_add _ (tail_bound d hd n m hn hm)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
  linarith only [hpos]

end Weighted

lemma blocks (F : ℕ → ℕ → ℝ) (Y : ℕ → ℝ)
    (h : ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ Ico (2^j) (2^(j+1)), F n r) ≤ δ * Y n)
    (j : ℕ) (δ : ℝ) (hδ : 0 < δ) (hy : ∀ᶠ n in atTop, 0 ≤ Y n) :
    ∀ᶠ n : ℕ in atTop, (∑ r ∈ Ico 1 (2^j), F n r) ≤ δ * Y n := by
  induction j generalizing δ with
  | zero =>
    filter_upwards [hy] with n hn
    simpa using mul_nonneg hδ.le hn
  | succ j ih =>
    filter_upwards [ih (δ/2) (by positivity), h j (δ/2) (by positivity)] with n hn hn'
    have a : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
    have b : (2 : ℕ)^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    rw [← sum_Ico_consecutive (F n) a b]
    linarith only [hn,hn']

/-- Primes alone in their reciprocal interval. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let d := fun k : ℕ => Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1))
    (((Nat.primesLE n).filter (fun p => d (n/p) = 1)).card : ℝ) ≤
      (Real.sqrt (2 * Real.pi) / 2 + δ) * ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)

/-- Adjacent multiplicity discrepancies, pooled over each fixed dyadic block.
Each prime contributes its own weight. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let d := fun k : ℕ => Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1))
    let v := fun r : ℕ => (((Nat.primesLE n).filter (fun p => d (n/p) = r)).card : ℝ)
    (∑ r ∈ Ico (2^j) (2^(j+1)), (2 * v (r+1) - (2 - 1/(r : ℝ)) * v r)) ≤
      δ * ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_variants_tao_R2.H1 := by
  intro one many ε hε
  let d := fun n k : ℕ => Nat.primeCounting (n/k) - Nat.primeCounting (n/(k+1))
  let V := fun n r : ℕ => (((Nat.primesLE n).filter (fun p => d n (n/p) = r)).card : ℝ)
  let Y := fun n : ℕ => ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)
  let F := fun n r : ℕ => 2 * V n (r+1) - (2 - 1/(r : ℝ)) * V n r
  have hy : ∀ᶠ n in atTop, 0 ≤ Y n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    dsimp [Y]
    positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (33 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hs : 11 / (m : ℝ) ≤ ε/3 := by
    rw [div_le_iff₀ hm0]
    linarith [(div_lt_iff₀ hε).mp hm]
  -- Use the first dyadic endpoint strictly greater than m².
  let j := (Nat.log 2 (m^2)).succ
  have hR : m^2 < 2^j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hblocks := blocks F Y many j (ε/3) (by positivity) hy
  filter_upwards [one (ε/6) (by positivity), hblocks, hy, eventually_ge_atTop 3]
    with n hn hb hy' hn3
  change V n 1 ≤ (Real.sqrt (2 * Real.pi) / 2 + ε/6) * Y n at hn
  refine le_trans (upper d (fun _ _ => rfl) V (fun _ _ => rfl) n m (2^j)
    hn3 hm1 hR) ?_
  change 2 * V n 1 + (∑ r ∈ Ico 1 (2^j), F n r) + 11 / m * Y n ≤
    (Real.sqrt (2 * Real.pi) + ε) * Y n
  linarith only [hn, hb, mul_le_mul_of_nonneg_right hs hy']

end OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R3
