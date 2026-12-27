import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_R1
import Mathlib

/-!
# Two short divisor sums for the counting leaf

Put q = 4^n and take k below q in the class 1 modulo 6. Then kq+1
is 2 modulo 3, excluding squares. An odd power equal to kq+1
would have base 1 modulo q, since the geometric cofactor is odd.
The base would exceed q, ruling out every higher prime power.

In the logarithmic convolution at kq+1, the divisors above q correspond
exactly to complementary divisors at most k. The two open estimates
bound the short divisor sum from below on unbounded rows and control
the negative contribution from the complementary sum on all late rows.
Together they give positive prime weight with no prime-power error.
-/

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_R1_H2_R1

open Finset ArithmeticFunction ProthPrime
open scoped ArithmeticFunction.Moebius

private lemma odd_exponent {n k p e : ℕ} (hk : k % 6 = 1)
    (he : p ^ e = k * 4 ^ n + 1) : Odd e := by
  have h4 := (show 4 ≡ 1 [MOD 3] by decide).pow n
  rw [one_pow] at h4
  have h3 : k ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
  have hr := (h3.mul h4).add (Nat.ModEq.refl 1)
  rw [← he] at hr
  apply Nat.not_even_iff_odd.mp
  rintro ⟨a, rfl⟩
  rw [pow_add] at hr
  unfold Nat.ModEq at hr
  rw [Nat.mul_mod] at hr
  have hm : p ^ a % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : p ^ a % 3 <;> norm_num [h] at hr

private lemma base_congruence {n k p e : ℕ} (hp : p.Prime) (ho : Odd e)
    (he : p ^ e = k * 4 ^ n + 1) (hn : 0 < n) : 4 ^ n ∣ p - 1 := by
  have hq : Even (4 ^ n) := Nat.even_pow.mpr ⟨by decide, hn.ne'⟩
  have hodd : Odd p := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have hpow := Nat.even_pow.mpr ⟨h, ho.pos.ne'⟩
    rw [he] at hpow
    have hprod := hq.mul_left k
    rw [Nat.even_iff] at hpow hprod
    omega
  have hsum : Odd (∑ i ∈ range e, p ^ i) := by
    have hcong : ∑ i ∈ range e, p ^ i ≡ ∑ _i ∈ range e, 1 [MOD 2] := by
      apply Nat.ModEq.sum
      intro i _
      have h : p ≡ 1 [MOD 2] := Nat.odd_iff.mp hodd
      simpa only [one_pow] using h.pow i
    simpa [Nat.odd_iff, Nat.ModEq] using hcong.trans (by
      simpa [Nat.ModEq] using Nat.odd_iff.mp ho : (∑ _i ∈ range e, 1) ≡ 1 [MOD 2])
  have cop := (Nat.coprime_two_left.mpr hsum).pow_left (2 * n)
  rw [pow_mul, show (2 : ℕ)^2 = 4 by decide] at cop
  apply cop.dvd_of_dvd_mul_right
  have h := geom_sum_mul_add (p - 1) e
  rw [Nat.sub_add_cancel hp.one_le, he, Nat.add_left_inj] at h
  rw [mul_comm, h]
  exact dvd_mul_left _ _

private lemma no_higher_power {k n : ℕ} (hn : 0 < n) (hk : k % 6 = 1)
    (hlt : k < 4 ^ n) (h : IsPrimePow (k * 4 ^ n + 1)) :
    (k * 4 ^ n + 1).Prime := by
  obtain ⟨p, e, hp, he, eq⟩ := (isPrimePow_nat_iff _).mp h
  by_cases h1 : e = 1
  · rwa [← eq, h1, pow_one]
  have hd := base_congruence hp (odd_exponent hk eq) eq hn
  have hbase := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  have hsmall := Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 4 ^ n)
  have hbig := Nat.pow_lt_pow_left (show 4 ^ n < p by omega) (by decide : (2 : ℕ) ≠ 0)
  have hb := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
  simp only [sq] at hbig
  rw [sq, eq] at hb
  omega

private lemma split_weight (k q : ℕ) (hq : 0 < q) :
    (∑ d ∈ (k*q+1).divisors with d ≤ q, (μ d : ℝ) * Real.log ↑((k*q+1)/d)) +
    (∑ m ∈ (k*q+1).divisors with m ≤ k, (μ ((k*q+1)/m) : ℝ) * Real.log ↑m) =
      vonMangoldt (k*q+1) := by
  have hinv : (μ : ArithmeticFunction ℝ) * log = vonMangoldt := by
    rw [← vonMangoldt_mul_zeta, mul_comm, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  rw [← hinv, ArithmeticFunction.mul_apply]
  simp only [intCoe_apply, log_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun d m => (μ d : ℝ) * Real.log ↑m)]
  rw [← sum_filter_add_sum_filter_not (k*q+1).divisors (fun d => d ≤ q)]
  congr 1
  rw [sum_filter, ← Nat.sum_div_divisors, sum_filter]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hd
  rw [Nat.div_div_self hdvd hne]
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos _)
  have hiff : (k*q+1)/d ≤ k ↔ ¬ d ≤ q := by
    rw [Nat.div_le_iff_le_mul hdpos]
    constructor
    · intro hle h
      have := Nat.mul_le_mul_left k h
      have hm := Nat.div_mul_cancel hdvd
      have hu := Nat.mul_le_mul_right d (show (k*q+1)/d ≤ k by
        rwa [Nat.div_le_iff_le_mul hdpos])
      omega
    · intro h
      have := Nat.mul_le_mul_left k (show q < d by omega).le
      omega
  simp only [hiff]

/-- A positive main term from small divisors along arbitrarily late rows. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
    let q : ℕ := 4 ^ n
    (q : ℝ) ≤ 8 * ∑ k ∈ (range q).filter (fun k => k % 6 = 1),
      ∑ d ∈ (k*q+1).divisors with d ≤ q, (μ d : ℝ) * Real.log ↑((k*q+1)/d)

/-- One-sided cancellation for the sum indexed by small cofactors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let q : ℕ := 4 ^ n
    0 - (q : ℝ) ≤ 16 * ∑ k ∈ (range q).filter (fun k => k % 6 = 1),
      ∑ m ∈ (k*q+1).divisors with m ≤ k, (μ ((k*q+1)/m) : ℝ) * Real.log ↑m

theorem main : H1 → H2 → OMA.R_ProthPrime_infinitely_many_proth_primes_R1.H2 := by
  intro short long
  obtain ⟨B, hl⟩ := long
  have inf : {p : ℕ | IsProthPrime p}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M, hM⟩
    obtain ⟨n, hn, hs⟩ := short (B + M + 1)
    have ht := hl n (by omega)
    let q : ℕ := 4 ^ n
    let row := (range q).filter fun k => k % 6 = 1
    have hq : 0 < q := by unfold q; positivity
    have empty : ∑ k ∈ row, vonMangoldt (k*q+1) = 0 := by
      apply sum_eq_zero
      intro k hk
      obtain ⟨hlt, hr⟩ := mem_filter.mp hk
      have hlt' := mem_range.mp hlt
      apply vonMangoldt_eq_zero_iff.mpr
      intro h
      have hp := no_higher_power (by omega : 0 < n) hr hlt' h
      have hodd : Odd k := by rw [Nat.odd_iff]; omega
      have hex : IsProthPrime (k*q+1) :=
        ⟨hp, k, 2*n, hodd, by omega, by rw [pow_mul]; exact hlt', by rw [pow_mul]; rfl⟩
      have hle : k*q+1 ≤ M := hM hex
      have hbig : n < q := Nat.lt_pow_self (by decide : 1 < 4)
      have := Nat.le_mul_of_pos_left q hodd.pos
      omega
    simp_rw [← split_weight _ q hq] at empty
    rw [sum_add_distrib] at empty
    have hqr : 0 < (q : ℝ) := by positivity
    dsimp only at hs ht
    unfold row q at empty
    unfold q at hqr
    linarith
  intro m
  obtain ⟨t, hsub, hfin, hcard⟩ := inf.exists_subset_ncard_eq m
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, hcard ▸ ?_⟩
  apply Set.ncard_le_ncard _ ((Set.finite_Iio _).subset Set.inter_subset_right)
  exact fun p hp => ⟨hsub hp, Nat.lt_succ_of_le (hN hp)⟩

end OMA.R_ProthPrime_infinitely_many_proth_primes_R1_H2_R1
