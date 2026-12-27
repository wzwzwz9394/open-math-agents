import OMAReductions.R_oeis_a340274_R1_H2_R1
import Mathlib

/-! H1 of oeis-a340274.R1.H2.R1: explicit witnesses for p up to 253. -/

namespace OMA.R_oeis_a340274_R1_H2_R1_H1_R1

open OMA.R_oeis_a340274_R1_H2_R1

private theorem block_4 (p : ℕ) (hlo : 4 ≤ p) (hhi : p ≤ 28) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨6, 3, 2, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨9, 9, 1, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_29 (p : ℕ) (hlo : 29 ≤ p) (hhi : p ≤ 53) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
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
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨13, 4, 26, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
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

private theorem block_54 (p : ℕ) (hlo : 54 ≤ p) (hhi : p ≤ 78) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨14, 10, 35, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨3, 3, 61, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_79 (p : ℕ) (hlo : 79 ≤ p) (hhi : p ≤ 103) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨28, 35, 20, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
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
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)

private theorem block_104 (p : ℕ) (hlo : 104 ≤ p) (hhi : p ≤ 128) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨42, 30, 35, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_129 (p : ℕ) (hlo : 129 ≤ p) (hhi : p ≤ 153) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨12, 51, 68, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨9, 36, 94, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_154 (p : ℕ) (hlo : 154 ≤ p) (hhi : p ≤ 178) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨13, 20, 130, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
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

private theorem block_179 (p : ℕ) (hlo : 179 ≤ p) (hhi : p ≤ 203) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact ⟨57, 84, 38, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_204 (p : ℕ) (hlo : 204 ≤ p) (hhi : p ≤ 228) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨27, 27, 157, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨57, 60, 110, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_229 (p : ℕ) (hlo : 229 ≤ p) (hhi : p ≤ 253) :
    p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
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
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨6, 210, 35, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ p : ℕ, 3 < p → p ≤ 253 → p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ p : ℕ, 253 < p → p.Prime → p % 4 = 3 → p % 8 = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧ IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge p 29 with g28 | g28
  · exact block_4 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 54 with g53 | g53
  · exact block_29 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 79 with g78 | g78
  · exact block_54 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 104 with g103 | g103
  · exact block_79 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 129 with g128 | g128
  · exact block_104 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 154 with g153 | g153
  · exact block_129 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 179 with g178 | g178
  · exact block_154 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 204 with g203 | g203
  · exact block_179 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 229 with g228 | g228
  · exact block_204 p (by omega) (by omega) h0 h1 h2
  exact block_229 p (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a340274_R1_H2_R1.H1 := by
  intro hA hB p s0 s1 s2 s3
  by_cases hle : p ≤ 253
  · exact hA p (by omega) hle s0 s1 s2
  · exact hB p (by omega) s0 s1 s2

end OMA.R_oeis_a340274_R1_H2_R1_H1_R1
