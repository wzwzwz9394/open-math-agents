import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H1_R2
import Mathlib

/-! Threshold split of H1 of OeisA103151.conjecture.R1.H3.R1.H1.R2 at n = 53 with explicit witnesses. -/

namespace OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R2_H1_R1

open OeisA103151

private theorem block_4 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 28) :
    n < 10000000 → n % 6 = 0 → ¬ (2 * n - 5).Prime → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ (2 * n + 1 - 2 * p).Prime := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_29 (n : ℕ) (hlo : 29 ≤ n) (hhi : n ≤ 53) :
    n < 10000000 → n % 6 = 0 → ¬ (2 * n - 5).Prime → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ (2 * n + 1 - 2 * p).Prime := by
  interval_cases n
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 53 → n < 10000000 → n % 6 = 0 → ¬ (2 * n - 5).Prime → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ (2 * n + 1 - 2 * p).Prime

def H2 : Prop := ∀ n : ℕ, 53 < n → n < 10000000 → n % 6 = 0 → ¬ (2 * n - 5).Prime → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ (2 * n + 1 - 2 * p).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge n 29 with g28 | g28
  · exact block_4 n (by omega) (by omega) h0 h1 h2
  exact block_29 n (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R2.H1 := by
  intro hA hB n hlo h0 h1 h2
  by_cases hle : n ≤ 53
  · exact hA n (by omega) hle h0 h1 h2
  · exact hB n (by omega) h0 h1 h2

end OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R2_H1_R1
