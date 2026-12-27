import OMAReductions.R_oeis_a205989_R1

namespace OMA.R_oeis_a205989_R1_H2_R1

open OMA.S_oeis_a205989

/-- Unconditionally verifies Wilson's decimal-block conjecture for `1 ≤ n ≤ 4` via explicit primitive-root primes `17, 109, 1019, 10007` and exclusion of `k ∈ {15, 16}` at `n = 1`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → n ≤ 4 → IsLeast (Cands n) p →
    ∀ k : ℕ, 3 * 10 ^ n ≤ 2 * k → k < p →
      ¬ (∀ a < 10 ^ n, ∃ i : ℕ, 10 ^ n * (10 ^ i % k) / k = a)

/-- Remaining open decimal block lengths `5 ≤ n`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 5 ≤ n → IsLeast (Cands n) p →
    ∀ k : ℕ, 3 * 10 ^ n ≤ 2 * k → k < p →
      ¬ (∀ a < 10 ^ n, ∃ i : ℕ, 10 ^ n * (10 ^ i % k) / k = a)

theorem main : H1 → H2 → OMA.R_oeis_a205989_R1.H2 := by
  intro h1 h2 n p hn hp k hk hlt
  by_cases hle : n ≤ 4
  · exact h1 n p hn hle hp k hk hlt
  · exact h2 n p (by omega) hp k hk hlt

end OMA.R_oeis_a205989_R1_H2_R1
