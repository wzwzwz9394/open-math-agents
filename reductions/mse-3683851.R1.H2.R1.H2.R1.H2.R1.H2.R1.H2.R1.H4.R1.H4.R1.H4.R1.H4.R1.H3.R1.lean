import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1
-- Credit: @bigdegenenergy
-- Split of the end-smooth core for 64 <= k <= 67 by the exponent of 2 in the anchor term.
-- The anchor divides lcm(1, ..., 66), so its exponent of 2 is at most 6. Each part is the
-- same finite divisor check over about one quarter of the divisors (Python mirror: no
-- counterexample for any divisor).

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 at most 1. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      (n + i).factorization 2 ≤ 1) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 2 or 3. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      2 ≤ (n + i).factorization 2 ∧ (n + i).factorization 2 ≤ 3) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 4 or 5. -/
def H3 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      4 ≤ (n + i).factorization 2 ∧ (n + i).factorization 2 ≤ 5) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 at least 6. -/
def H4 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      6 ≤ (n + i).factorization 2) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n k S A hc hsq hL hk hw hanchor h0 hlast hcard
  obtain ⟨i, hi, hd⟩ := hanchor
  by_cases e1 : (n + i).factorization 2 ≤ 1
  · exact h1 n k hc hsq hL hk hw ⟨i, hi, hd, e1⟩ h0 hlast hcard
  by_cases e3 : (n + i).factorization 2 ≤ 3
  · exact h2 n k hc hsq hL hk hw ⟨i, hi, hd, by omega, e3⟩ h0 hlast hcard
  by_cases e5 : (n + i).factorization 2 ≤ 5
  · exact h3 n k hc hsq hL hk hw ⟨i, hi, hd, by omega, e5⟩ h0 hlast hcard
  exact h4 n k hc hsq hL hk hw ⟨i, hi, hd, by omega⟩ h0 hlast hcard

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
