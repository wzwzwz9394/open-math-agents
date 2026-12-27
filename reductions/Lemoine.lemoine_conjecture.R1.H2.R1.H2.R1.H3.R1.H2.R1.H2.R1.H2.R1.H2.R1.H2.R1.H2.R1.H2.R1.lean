import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of Lemoine.lemoine_conjecture.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 11801 with explicit witnesses. -/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_11502 (n : ℕ) (hlo : 11502 ≤ n) (hhi : n ≤ 11526) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11527 (n : ℕ) (hlo : 11527 ≤ n) (hhi : n ≤ 11551) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h8 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11552 (n : ℕ) (hlo : 11552 ≤ n) (hhi : n ≤ 11576) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact ⟨181, 5693, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11577 (n : ℕ) (hlo : 11577 ≤ n) (hhi : n ≤ 11601) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h13 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11602 (n : ℕ) (hlo : 11602 ≤ n) (hhi : n ≤ 11626) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11627 (n : ℕ) (hlo : 11627 ≤ n) (hhi : n ≤ 11651) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h8 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h7 (by first | (norm_num; done) | decide +kernel)

private theorem block_11652 (n : ℕ) (hlo : 11652 ≤ n) (hhi : n ≤ 11676) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h10 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact ⟨43, 5813, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11677 (n : ℕ) (hlo : 11677 ≤ n) (hhi : n ≤ 11701) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11702 (n : ℕ) (hlo : 11702 ≤ n) (hhi : n ≤ 11726) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h10 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11727 (n : ℕ) (hlo : 11727 ≤ n) (hhi : n ≤ 11751) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11752 (n : ℕ) (hlo : 11752 ≤ n) (hhi : n ≤ 11776) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h9 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h13 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_11777 (n : ℕ) (hlo : 11777 ≤ n) (hhi : n ≤ 11801) :
    n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h7 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; exact absurd h6 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 11501 < n → n ≤ 11801 → n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n

def H2 : Prop := ∀ n : ℕ, 11801 < n → n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11527 with g11526 | g11526
  · exact block_11502 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11552 with g11551 | g11551
  · exact block_11527 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11577 with g11576 | g11576
  · exact block_11552 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11602 with g11601 | g11601
  · exact block_11577 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11627 with g11626 | g11626
  · exact block_11602 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11652 with g11651 | g11651
  · exact block_11627 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11677 with g11676 | g11676
  · exact block_11652 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11702 with g11701 | g11701
  · exact block_11677 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11727 with g11726 | g11726
  · exact block_11702 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11752 with g11751 | g11751
  · exact block_11727 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rcases Nat.lt_or_ge n 11777 with g11776 | g11776
  · exact block_11752 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  exact block_11777 n (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  by_cases hle : n ≤ 11801
  · exact hA n (by omega) hle h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  · exact hB n (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
