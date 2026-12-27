import OMAReductions.R_oeis_a136612_R1

/-!
# Reduction of oeis-a136612.R1.H1 to a pure `ℕ` base-2 integer-logarithm prime-gap bound

For every `n ≥ 2`, `2 ^ (Nat.log 2 n) ≤ n < Nat.nth Nat.Prime n`, so
`(Nat.log 2 n : ℝ) * log 2 ≤ log (Nat.nth Nat.Prime n)`. Squaring eliminates `ℝ` and `Real.log`
from Cramér's prime-gap bound in favor of `Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ K * (Nat.log 2 n) ^ 2`.
-/

namespace OMA.R_oeis_a136612_R1_H1_R1

/-- Base-2 integer logarithm comparison `(Nat.log 2 n)^2 ≤ (log p_n / log 2)^2` for `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((Nat.log 2 n : ℝ)) ^ 2 ≤
      (1 / (Real.log 2) ^ 2) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

/-- Pure `ℕ` prime-gap upper bound in terms of `(Nat.log 2 n) ^ 2`. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ K * (Nat.log 2 n) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a136612_R1.H1 := by
  intro hlog ⟨K, N, hgap⟩
  refine ⟨(K : ℝ) * (1 / (Real.log 2) ^ 2), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 2 N, fun n hn => ?_⟩
  have h1 : ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
      (K : ℝ) * ((Nat.log 2 n : ℝ)) ^ 2 := by
    exact_mod_cast hgap n (le_of_max_le_right hn)
  have h2 := mul_le_mul_of_nonneg_left (hlog n (le_of_max_le_left hn)) (Nat.cast_nonneg K)
  linarith

end OMA.R_oeis_a136612_R1_H1_R1
