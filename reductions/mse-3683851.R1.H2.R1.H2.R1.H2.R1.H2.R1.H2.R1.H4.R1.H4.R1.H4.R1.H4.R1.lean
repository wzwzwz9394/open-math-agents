import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1
-- Credit: @bigdegenenergy
-- Split of the end-smooth core by k. For 60 <= k <= 61, 62 <= k <= 63 and 64 <= k <= 67 the
-- interval lcm is fixed, so the anchor ranges over the divisors of one number and the
-- finite divisor kit of the parent step applies (Python mirror: no counterexample).
-- H4 is the remaining open core 68 <= k.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- End-smooth core for `60 ≤ k ≤ 61`. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    60 ≤ k → k ≤ 61 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `62 ≤ k ≤ 63`. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    62 ≤ k → k ≤ 63 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`. -/
def H3 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `68 ≤ k`. -/
def H4 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    68 ≤ k →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n k S A hc hsq hL hk hanchor h0 hlast hcard
  by_cases hk61 : k ≤ 61
  · exact h1 n k hc hsq hL hk hk61 hanchor h0 hlast hcard
  by_cases hk63 : k ≤ 63
  · exact h2 n k hc hsq hL (by omega) hk63 hanchor h0 hlast hcard
  by_cases hk67 : k ≤ 67
  · exact h3 n k hc hsq hL (by omega) hk67 hanchor h0 hlast hcard
  exact h4 n k hc hsq hL (by omega) hanchor h0 hlast hcard

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
