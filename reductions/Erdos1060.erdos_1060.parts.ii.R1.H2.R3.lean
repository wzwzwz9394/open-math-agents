import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1

-- Credit: @PythonProgrammer77

/-! A large prime factor of the target makes the possible inputs sparse.
If p divides k, use the positive index k/p. Otherwise p divides the divisor
sum of a prime-power block of k, which bounds the complementary index
σ(k)/p. Only targets with all prime factors below sqrt(n/log n) remain. -/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3

open Finset Filter
open scoped ArithmeticFunction.sigma

/-- A uniform finite bound for every prime divisor of the target. For p²>n
the first term is zero and the second is at most one. -/
def H1 : Prop := ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n →
    (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card ≤
      n / p ^ 2 + (2*n-1) / p ^ 2

/-- The remaining upper bound concerns only targets with every prime
factor strictly below sqrt(n/log n). -/
def H2 : Prop := ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    (∀ p ∈ n.primeFactors, (p : ℝ)^2 * Real.log n < n) →
      ((n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card : ℝ) ≤
        (Real.log n)^m

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1.H2 := by
  intro bound residual
  obtain ⟨m, hm⟩ := residual
  refine ⟨max 2 m, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 3 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [hm, hlog, eventually_ge_atTop 1] with n hr hl hn
  have hlog_one : 1 ≤ Real.log n := by linarith
  by_cases h : ∀ p ∈ n.primeFactors, (p : ℝ)^2 * Real.log n < n
  · exact (hr h).trans (pow_le_pow_right₀ hlog_one (le_max_right _ _))
  push Not at h
  obtain ⟨p, hp, hscale⟩ := h
  have hpr := Nat.prime_of_mem_primeFactors hp
  have count := bound n p hn hpr (Nat.dvd_of_mem_primeFactors hp)
  let F := (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card
  have hc : F * p^2 ≤ 3*n := calc
    F * p^2 ≤ (n / p^2 + (2*n-1) / p^2) * p^2 := Nat.mul_le_mul_right _ count
    _ ≤ n + (2*n-1) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    _ ≤ 3*n := by omega
  have hc' : (F : ℝ) * (p : ℝ)^2 ≤ 3*(n : ℝ) := by exact_mod_cast hc
  have hp' : 0 < (p : ℝ)^2 := by exact_mod_cast (pow_pos hpr.pos 2)
  have small : (F : ℝ) ≤ 3 * Real.log n := by
    apply (mul_le_mul_iff_left₀ hp').mp
    nlinarith [hscale]
  exact (small.trans (show 3*Real.log n ≤ (Real.log n)^2 by nlinarith))
    |>.trans (pow_le_pow_right₀ hlog_one (le_max_left _ _))

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3
