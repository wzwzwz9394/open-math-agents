import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Prime valuations of an LCM increment rise by at most one. The gcd
strips the small bases, leaving each prime in the interval once. -/

namespace OMA.P_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H3

open Finset OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1
private def increment (n : ℕ) : ℕ :=
  Nat.lcmUpto ((n + 1) ^ 2 - 1) / Nat.lcmUpto (n ^ 2)

private def removed (n : ℕ) : ℕ :=
  Nat.gcd (increment n) (Nat.lcmUpto n)

private def strip (n : ℕ) : ℕ :=
  increment n / removed n

private def primes (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime


private theorem inc_pos (n : ℕ) : 0 < increment n :=
  OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.inc_pos n

private theorem strip_pos (n : ℕ) : 0 < strip n :=
  OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.strip_pos n

private theorem inc_val (n p : ℕ) (hp : p.Prime) :
    (increment n).factorization p = p.log ((n + 1) ^ 2 - 1) - p.log (n ^ 2) := by
  have h : n ^ 2 ≤ (n + 1) ^ 2 - 1 := by rw [endpoint]; omega
  unfold increment
  rw [Nat.factorization_div (lcm_dvd_lcm h), Finsupp.tsub_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]

private theorem inc_val_le_one (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime) :
    (increment n).factorization p ≤ 1 := by
  rw [inc_val n p hp]
  by_contra! h
  have hpow : p ^ (p.log (n ^ 2) + 2) ≤ (n + 1) ^ 2 - 1 :=
    Nat.pow_le_of_le_log (by rw [endpoint]; omega) (by omega)
  have hlt : n ^ 2 < p ^ (p.log (n ^ 2) + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hdbl : 2 * n ^ 2 < p ^ (p.log (n ^ 2) + 2) := calc
    _ < 2 * p ^ (p.log (n ^ 2) + 1) := by omega
    _ ≤ _ := by
      rw [show p.log (n ^ 2) + 2 = p.log (n ^ 2) + 1 + 1 by omega, pow_succ]
      calc
        _ ≤ p * p ^ (p.log (n ^ 2) + 1) := Nat.mul_le_mul_right _ hp.two_le
        _ = _ := Nat.mul_comm _ _
  have hn_sq : 3 * n ≤ n ^ 2 := by
    calc
      _ ≤ n * n := Nat.mul_le_mul_right _ hn
      _ = _ := (pow_two n).symm
  rw [endpoint] at hpow
  omega

private theorem prod_val (n p : ℕ) :
    (∏ q ∈ primes n, q).factorization p = if p ∈ primes n then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => (mem_filter.1 hq).2.ne_zero)]
  calc
    _ = ∑ q ∈ primes n, if q = p then 1 else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [(mem_filter.1 hq).2.factorization, Finsupp.single_apply]
    _ = _ := by simp

-- Below the upper square, a prime above n can only enter at exponent one.
theorem strip_eq_prod (n : ℕ) (hn : 3 ≤ n) : strip n = ∏ p ∈ primes n, p := by
  apply Nat.factorization_inj (strip_pos n).ne'
    (Finset.prod_ne_zero_iff.2 fun p hp => (mem_filter.1 hp).2.ne_zero)
  ext p
  rw [prod_val]
  by_cases hp : p.Prime
  · have hstrip : (strip n).factorization p =
        (increment n).factorization p -
          min ((increment n).factorization p) (p.log n) := by
      unfold strip removed
      rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd (inc_pos n).ne' (Nat.lcmUpto_ne_zero _),
        Finsupp.inf_apply, Nat.factorization_lcmUpto n hp]
    rw [hstrip]
    have hval := inc_val_le_one n p hn hp
    simp only [primes, mem_filter, mem_Ioo, hp, and_true]
    by_cases hpn : p ≤ n
    · have hn_sq : n ≤ n ^ 2 := by nlinarith
      have hlog : 1 ≤ p.log n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
      rw [min_eq_left (hval.trans hlog), Nat.sub_self, if_neg (by omega)]
    · have hlog : p.log n = 0 := Nat.log_of_lt (by omega)
      rw [hlog, _root_.min_zero, Nat.sub_zero, inc_val n p hp]
      have hU : (n + 1) ^ 2 - 1 < p * p := by
        have hs := Nat.pow_le_pow_left (show n + 1 ≤ p by omega) 2
        rw [pow_two p] at hs
        have hz : 0 < (n + 1) ^ 2 := by positivity
        omega
      have hL : n ^ 2 < p * p := by rw [endpoint] at hU; omega
      have hlog01 (x : ℕ) (hx : x < p * p) :
          p.log x = if p ≤ x then 1 else 0 := by
        split_ifs with hpx
        · exact Nat.log_eq_one_iff.2 ⟨hx, hp.one_lt, hpx⟩
        · exact Nat.log_of_lt (by omega)
      rw [hlog01 _ hU, hlog01 _ hL]
      split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, if_neg]
    exact fun hm => hp (mem_filter.1 hm).2


end OMA.P_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H3.strip_eq_prod
