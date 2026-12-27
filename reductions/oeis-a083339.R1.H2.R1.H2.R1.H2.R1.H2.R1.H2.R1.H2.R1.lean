import OMAReductions.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a083339.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1202 with explicit witnesses. -/

namespace OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_903 (k : ℕ) (hlo : 903 ≤ k) (hhi : k ≤ 927) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_928 (k : ℕ) (hlo : 928 ≤ k) (hhi : k ≤ 952) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨31, 1831, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 1879, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 1879, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_953 (k : ℕ) (hlo : 953 ≤ k) (hhi : k ≤ 977) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨43, 1879, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨13, 1933, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_978 (k : ℕ) (hlo : 978 ≤ k) (hhi : k ≤ 1002) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 1951, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 1951, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1003 (k : ℕ) (hlo : 1003 ≤ k) (hhi : k ≤ 1027) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨37, 2017, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1028 (k : ℕ) (hlo : 1028 ≤ k) (hhi : k ≤ 1052) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1053 (k : ℕ) (hlo : 1053 ≤ k) (hhi : k ≤ 1077) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 2143, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1078 (k : ℕ) (hlo : 1078 ≤ k) (hhi : k ≤ 1102) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 2143, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 2179, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1103 (k : ℕ) (hlo : 1103 ≤ k) (hhi : k ≤ 1127) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 2203, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1128 (k : ℕ) (hlo : 1128 ≤ k) (hhi : k ≤ 1152) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨13, 2269, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 2287, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1153 (k : ℕ) (hlo : 1153 ≤ k) (hhi : k ≤ 1177) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 2311, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 2311, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)

private theorem block_1178 (k : ℕ) (hlo : 1178 ≤ k) (hhi : k ≤ 1202) :
    k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k := by
  interval_cases k
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨19, 2347, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 2371, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, 2383, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ k : ℕ, 902 < k → k ≤ 1202 → k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k

def H2 : Prop := ∀ k : ℕ, 1202 < k → k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge k 928 with g927 | g927
  · exact block_903 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 953 with g952 | g952
  · exact block_928 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 978 with g977 | g977
  · exact block_953 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1003 with g1002 | g1002
  · exact block_978 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1028 with g1027 | g1027
  · exact block_1003 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1053 with g1052 | g1052
  · exact block_1028 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1078 with g1077 | g1077
  · exact block_1053 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1103 with g1102 | g1102
  · exact block_1078 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1128 with g1127 | g1127
  · exact block_1103 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1153 with g1152 | g1152
  · exact block_1128 k (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge k 1178 with g1177 | g1177
  · exact block_1153 k (by omega) (by omega) h0 h1 h2
  exact block_1178 k (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB k hlo h0 h1 h2
  by_cases hle : k ≤ 1202
  · exact hA k (by omega) hle h0 h1 h2
  · exact hB k (by omega) h0 h1 h2

end OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
