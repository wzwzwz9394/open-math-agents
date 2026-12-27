import OMAReductions.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a189025.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1201 with explicit witnesses. -/

namespace OMA.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_902 (n : ℕ) (hlo : 902 ≤ n) (hhi : n ≤ 926) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨853, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨853, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨853, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨853, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨857, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨857, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨863, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨863, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨877, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_927 (n : ℕ) (hlo : 927 ≤ n) (hhi : n ≤ 951) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact ⟨877, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨877, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨877, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨877, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨881, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨883, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨887, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_952 (n : ℕ) (hlo : 952 ≤ n) (hhi : n ≤ 976) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨907, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨911, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨919, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_977 (n : ℕ) (hlo : 977 ≤ n) (hhi : n ≤ 1001) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨919, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨919, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨929, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨929, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨929, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨937, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨937, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨937, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨941, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1002 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1026) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨941, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨947, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨947, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨953, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨953, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨967, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨967, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨967, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1027 (n : ℕ) (hlo : 1027 ≤ n) (hhi : n ≤ 1051) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact ⟨967, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨967, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨971, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨977, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨977, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨983, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨983, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨983, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_1052 (n : ℕ) (hlo : 1052 ≤ n) (hhi : n ≤ 1076) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨991, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨991, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨997, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨997, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1009, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1009, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1009, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1009, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1013, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1077 (n : ℕ) (hlo : 1077 ≤ n) (hhi : n ≤ 1101) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact ⟨1013, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1019, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1019, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1019, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1021, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1031, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1031, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1033, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1039, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_1102 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1126) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1039, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1049, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1049, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1049, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1049, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1061, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1061, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1061, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1127 (n : ℕ) (hlo : 1127 ≤ n) (hhi : n ≤ 1151) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact ⟨1061, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1069, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1069, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1069, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1087, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_1152 (n : ℕ) (hlo : 1152 ≤ n) (hhi : n ≤ 1176) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1091, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1091, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1091, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1093, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1097, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1103, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1103, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1109, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1109, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1177 (n : ℕ) (hlo : 1177 ≤ n) (hhi : n ≤ 1201) :
    Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · intro h0 h1; exact ⟨1109, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1117, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1117, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1117, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1123, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1123, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1129, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1129, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact ⟨1151, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 901 < n → n ≤ 1201 → Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 1201 < n → Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  rcases Nat.lt_or_ge n 927 with g926 | g926
  · exact block_902 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 952 with g951 | g951
  · exact block_927 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 977 with g976 | g976
  · exact block_952 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1002 with g1001 | g1001
  · exact block_977 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1027 with g1026 | g1026
  · exact block_1002 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1052 with g1051 | g1051
  · exact block_1027 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1077 with g1076 | g1076
  · exact block_1052 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1102 with g1101 | g1101
  · exact block_1077 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1127 with g1126 | g1126
  · exact block_1102 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1152 with g1151 | g1151
  · exact block_1127 n (by omega) (by omega) h0 h1
  rcases Nat.lt_or_ge n 1177 with g1176 | g1176
  · exact block_1152 n (by omega) (by omega) h0 h1
  exact block_1177 n (by omega) (by omega) h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo h0 h1
  by_cases hle : n ≤ 1201
  · exact hA n (by omega) hle h0 h1
  · exact hB n (by omega) h0 h1

end OMA.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
