import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1
-- Credit: @bigdegenenergy
-- Split of the end-smooth core 68 <= k at k = 72. For 68 <= k <= 71 the interval lcm is fixed
-- (lcm(1, ..., 70) = lcm(1, ..., 67)), so the anchor ranges over the divisors of one number and
-- the finite divisor kit of the sibling steps applies (Python mirror: every bad window holds one
-- of 23 listed primes). H2 is the remaining open core 72 <= k.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- End-smooth core for `68 ≤ k ≤ 71`. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    68 ≤ k → k ≤ 71 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `72 ≤ k`. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    72 ≤ k →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 n k S A hc hsq hL hk hanchor h0 hlast hcard
  by_cases hk71 : k ≤ 71
  · exact h1 n k hc hsq hL hk hk71 hanchor h0 hlast hcard
  exact h2 n k hc hsq hL (by omega) hanchor h0 hlast hcard

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
