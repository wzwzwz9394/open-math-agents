import OMAReductions.R_oeis_a078611_R2_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a078611.R2.H1.R1.H4.R1.H2.R1 at p = 9600 with explicit witnesses. -/

namespace OMA.R_oeis_a078611_R2_H1_R1_H4_R1_H2_R1_H2_R1


private theorem block_9451 (p : ℕ) (hlo : 9451 ≤ p) (hhi : p ≤ 9475) :
    p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨30, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_9476 (p : ℕ) (hlo : 9476 ≤ p) (hhi : p ≤ 9500) :
    p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨24, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_9501 (p : ℕ) (hlo : 9501 ≤ p) (hhi : p ≤ 9525) :
    p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨30, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_9526 (p : ℕ) (hlo : 9526 ≤ p) (hhi : p ≤ 9550) :
    p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨54, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_9551 (p : ℕ) (hlo : 9551 ≤ p) (hhi : p ≤ 9575) :
    p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_9576 (p : ℕ) (hlo : 9576 ≤ p) (hhi : p ≤ 9600) :
    p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ p : ℕ, 9450 < p → p ≤ 9600 → p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

def H2 : Prop := ∀ p : ℕ, 9600 < p → p % 4 = 1 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge p 9476 with g9475 | g9475
  · exact block_9451 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 9501 with g9500 | g9500
  · exact block_9476 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 9526 with g9525 | g9525
  · exact block_9501 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 9551 with g9550 | g9550
  · exact block_9526 p (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge p 9576 with g9575 | g9575
  · exact block_9551 p (by omega) (by omega) h0 h1 h2
  exact block_9576 p (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a078611_R2_H1_R1_H4_R1_H2_R1.H2 := by
  intro hA hB p hlo h0 h1 h2
  by_cases hle : p ≤ 9600
  · exact hA p (by omega) hle h0 h1 h2
  · exact hB p (by omega) h0 h1 h2

end OMA.R_oeis_a078611_R2_H1_R1_H4_R1_H2_R1_H2_R1
