import OMAReductions.R_oeis_a006881_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a006881.R2.H1.R1 at m = 100120 with explicit witnesses. -/

namespace OMA.R_oeis_a006881_R2_H1_R1_H2_R1


private theorem block_100001 (m : ℕ) (hlo : 100001 ≤ m) (hhi : m ≤ 100025) :
    m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_100026 (m : ℕ) (hlo : 100026 ≤ m) (hhi : m ≤ 100050) :
    m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h5 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_100051 (m : ℕ) (hlo : 100051 ≤ m) (hhi : m ≤ 100075) :
    m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h9 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_100076 (m : ℕ) (hlo : 100076 ≤ m) (hhi : m ≤ 100100) :
    m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h4 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h6 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h5 (by first | (norm_num; done) | decide +kernel)

private theorem block_100101 (m : ℕ) (hlo : 100101 ≤ m) (hhi : m ≤ 100120) :
    m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r := by
  interval_cases m
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h8 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ m : ℕ, 100000 < m → m ≤ 100120 → m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r

def H2 : Prop := ∀ m : ℕ, 100120 < m → m % 6 = 2 → ¬ (m - 3).Prime → ¬ (m - 7).Prime → ¬ (m - 13).Prime → ¬ (m - 19).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 43).Prime → ¬ (m - 61).Prime → ¬ (m - 67).Prime → ¬ (m - 73).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ m = q + r

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rcases Nat.lt_or_ge m 100026 with g100025 | g100025
  · exact block_100001 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rcases Nat.lt_or_ge m 100051 with g100050 | g100050
  · exact block_100026 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rcases Nat.lt_or_ge m 100076 with g100075 | g100075
  · exact block_100051 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rcases Nat.lt_or_ge m 100101 with g100100 | g100100
  · exact block_100076 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact block_100101 m (by omega) (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem main : H1 → H2 → OMA.R_oeis_a006881_R2_H1_R1.H2 := by
  intro hA hB m hlo h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hle : m ≤ 100120
  · exact hA m (by omega) hle h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact hB m (by omega) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

end OMA.R_oeis_a006881_R2_H1_R1_H2_R1
