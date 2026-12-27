import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2
import Mathlib

/-! Threshold split of H1 of OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2 at q = 2098 with explicit witnesses. -/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2_H1_R1


private theorem block_2049 (q : ℕ) (hlo : 2049 ≤ q) (hhi : q ≤ 2073) :
    q ≤ 100000000 → q.Prime → q % 6 = 1 → ∃ k : ℕ, 6 * k + 1 ≤ q ∧ (6 * q * k + (q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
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

private theorem block_2074 (q : ℕ) (hlo : 2074 ≤ q) (hhi : q ≤ 2098) :
    q ≤ 100000000 → q.Prime → q % 6 = 1 → ∃ k : ℕ, 6 * k + 1 ≤ q ∧ (6 * q * k + (q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ q : ℕ, 2048 < q → q ≤ 2098 → q ≤ 100000000 → q.Prime → q % 6 = 1 → ∃ k : ℕ, 6 * k + 1 ≤ q ∧ (6 * q * k + (q - 2)).Prime

def H2 : Prop := ∀ q : ℕ, 2098 < q → q ≤ 100000000 → q.Prime → q % 6 = 1 → ∃ k : ℕ, 6 * k + 1 ≤ q ∧ (6 * q * k + (q - 2)).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge q 2074 with g2073 | g2073
  · exact block_2049 q (by omega) (by omega) h0 h1 h2
  exact block_2074 q (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2.H1 := by
  intro hA hB q hlo h0 h1 h2
  by_cases hle : q ≤ 2098
  · exact hA q (by omega) hle h0 h1 h2
  · exact hB q (by omega) h0 h1 h2

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2_H1_R1
