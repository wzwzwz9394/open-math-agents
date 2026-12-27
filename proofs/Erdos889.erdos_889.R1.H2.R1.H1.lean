import OMAReductions.R_Erdos889_erdos_889_R1_H2_R1

/-! Factorial bounds for the logarithmically weighted prime sum give a uniform
reciprocal mass on each interval from k to k^32. -/

open Finset Real
open scoped Nat

private lemma splitBand {a b c : ℕ} (h : a ≤ b) (g : b ≤ c) (f : ℕ → ℝ) :
    ∑ p ∈ (Ioc a c).filter Nat.Prime, f p =
    (∑ p ∈ (Ioc a b).filter Nat.Prime, f p) +
    ∑ p ∈ (Ioc b c).filter Nat.Prime, f p := by
  rw [← Ioc_union_Ioc_eq_Ioc h g, filter_union, sum_union]
  simp only [disjoint_left, mem_filter, mem_Ioc]
  grind

private noncomputable def weight (n : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 n).filter Nat.Prime, log p / p

private lemma factorialLog (n : ℕ) :
    log (n ! : ℝ) = ∑ p ∈ (Ioc 0 n).filter Nat.Prime,
      ((n !).factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_Ioc]
  exact ⟨fun ⟨hp, hd⟩ => ⟨⟨hp.pos, hp.dvd_factorial.mp hd.1⟩, hp⟩,
    fun ⟨⟨_, hl⟩, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hl, Nat.factorial_ne_zero n⟩⟩

private lemma upperWeight (n : ℕ) (hn : 0 < n) : weight n ≤ 2 * log n := by
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hn)
  calc
    _ ≤ 2 * log (n ! : ℝ) := by
      rw [factorialLog, weight, mul_sum, mul_sum]
      apply sum_le_sum
      intro p h
      obtain ⟨⟨hp, hl⟩, hprime⟩ := (mem_filter.mp h).imp_left mem_Ioc.mp
      have hv := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero n)).mpr
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
      rw [Nat.factorization_factorial_mul hprime] at hv
      have h1 := Nat.mul_le_mul_left p ((Nat.le_add_left _ _).trans hv)
      have h2 := Nat.div_add_mod n p
      have h3 := Nat.mod_lt n hp
      have h4 := Nat.mul_le_mul_left p (Nat.one_le_div_iff hp |>.mpr hl)
      have hb : (n : ℝ) ≤ 2 * ((n !).factorization p : ℝ) * p := by
        exact_mod_cast (show n ≤ 2 * (n !).factorization p * p by
          rw [mul_assoc, mul_comm _ p]
          omega)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < p)]
      have := mul_le_mul_of_nonneg_right hb (log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p))
      linarith
    _ ≤ _ := by
      have h := log_le_log (by positivity : (0 : ℝ) < n !) (Nat.cast_le (α := ℝ) |>.mpr (Nat.factorial_le_pow n))
      rw [Nat.cast_pow, log_pow] at h
      linarith

private lemma logUpper (n : ℕ) : log (n ! : ℝ) ≤ 2 * n * weight n := by
  rw [factorialLog, weight, mul_sum]
  apply sum_le_sum
  intro p h
  obtain ⟨⟨hp, _⟩, hprime⟩ := (mem_filter.mp h).imp_left mem_Ioc.mp
  have hv := (Nat.le_div_iff_mul_le (by have := hprime.two_le; omega : 0 < p - 1)).mp
    (Nat.factorization_factorial_le_div_pred hprime n)
  have hb : ((n !).factorization p : ℝ) * p ≤ 2 * n := by
    exact_mod_cast (show (n !).factorization p * p ≤ 2 * n by
      have := hprime.two_le
      nlinarith [Nat.mul_le_mul_left ((n !).factorization p) (show p ≤ 2 * (p - 1) by omega)])
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < p)]
  have := mul_le_mul_of_nonneg_right hb (log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p))
  linarith

private lemma lowerWeight (k : ℕ) (hk : 2 ≤ k) :
    4 * log k ≤ weight (k ^ 32) := by
  let m := k ^ 16
  let n := k ^ 32
  have hm : 2 ≤ m := hk.trans (Nat.le_self_pow (by decide) k)
  have hn : 2 * m ≤ n := by
    calc
      _ ≤ m * m := Nat.mul_le_mul_right _ hm
      _ = n := by dsimp [m, n]; ring
  have hmn : m ≤ n := by omega
  have h : m ^ (n - m) ≤ n ! :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
      (Nat.factorial_mul_pow_sub_le_factorial hmn)
  have hmpos : 0 < m := by omega
  have hl := (log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr h)).trans (logUpper n)
  rw [Nat.cast_pow, log_pow, Nat.cast_sub hmn, show (m : ℝ) = (k : ℝ)^16 by
    simp [m], log_pow] at hl
  have hn' : 2 * (k : ℝ)^16 ≤ n := by exact_mod_cast hn
  have hk' : 0 ≤ log k := log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  change _ ≤ weight n
  have hnpos : 0 < n := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (n : ℝ) by positivity)
  norm_num at hl
  linarith [mul_le_mul_of_nonneg_right hn' hk']

private lemma band (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / 16 ≤ ∑ p ∈ (Ioc k (k ^ 32)).filter Nat.Prime, (1 : ℝ) / p := by
  have lo := lowerWeight k hk
  have hi := upperWeight k (by omega)
  unfold weight at lo hi
  rw [splitBand (Nat.zero_le k) (Nat.le_self_pow (by decide : 32 ≠ 0) k)] at lo
  have h : (∑ p ∈ (Ioc k (k ^ 32)).filter Nat.Prime, log p / p) ≤
      32 * log k * ∑ p ∈ (Ioc k (k ^ 32)).filter Nat.Prime, (1 : ℝ) / p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨ha, hb⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hp' : 0 < p := by omega
    rw [← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hb)
    rw [Nat.cast_pow, log_pow] at this
    norm_num at this
    exact this
  apply le_of_mul_le_mul_left _ (log_pos (by exact_mod_cast (show 1 < k by omega) : (1 : ℝ) < k))
  linarith

private lemma bands (k : ℕ) (hk : 2 ≤ k) (t : ℕ) :
    (t : ℝ) / 16 ≤ ∑ p ∈ (Ioc k (k ^ (32 ^ t))).filter Nat.Prime, (1 : ℝ) / p := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : k ≤ k ^ (32 ^ t) := Nat.le_self_pow (by positivity) k
    rw [pow_succ, pow_mul, splitBand h (Nat.le_self_pow (by decide : 32 ≠ 0) _)]
    push_cast
    linarith [band _ (hk.trans h)]

theorem OMA.solution : OMA.R_Erdos889_erdos_889_R1_H2_R1.H1 := by
  intro M
  refine ⟨32 ^ (16 * (M + 1)), 2, ?_⟩
  intro k hk
  have h := bands k hk (16 * (M + 1))
  push_cast at h
  rw [show (16 * ((M : ℝ) + 1)) / 16 = M + 1 by ring] at h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h
