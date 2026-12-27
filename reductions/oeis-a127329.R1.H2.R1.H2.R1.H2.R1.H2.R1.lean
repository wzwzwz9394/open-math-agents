import OMAReductions.R_oeis_a127329_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a127329.R1.H2.R1.H2.R1.H2.R1 at q = 24599 with explicit witnesses. -/

namespace OMA.R_oeis_a127329_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_24450 (q : ℕ) (hlo : 24450 ≤ q) (hhi : q ≤ 24474) :
    q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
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
  · intro h0 h1 h2; exact ⟨54, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_24475 (q : ℕ) (hlo : 24475 ≤ q) (hhi : q ≤ 24499) :
    q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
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
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)

private theorem block_24500 (q : ℕ) (hlo : 24500 ≤ q) (hhi : q ≤ 24524) :
    q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨102, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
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
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_24525 (q : ℕ) (hlo : 24525 ≤ q) (hhi : q ≤ 24549) :
    q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨84, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨60, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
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
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_24550 (q : ℕ) (hlo : 24550 ≤ q) (hhi : q ≤ 24574) :
    q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨42, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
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

private theorem block_24575 (q : ℕ) (hlo : 24575 ≤ q) (hhi : q ≤ 24599) :
    q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  interval_cases q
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
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨66, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ q : ℕ, 24449 < q → q ≤ 24599 → q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

def H2 : Prop := ∀ q : ℕ, 24599 < q → q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge q 24475 with g24474 | g24474
  · exact block_24450 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 24500 with g24499 | g24499
  · exact block_24475 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 24525 with g24524 | g24524
  · exact block_24500 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 24550 with g24549 | g24549
  · exact block_24525 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 24575 with g24574 | g24574
  · exact block_24550 q (by omega) (by omega) h0 h1 h2
  exact block_24575 q (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a127329_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB q hlo h0 h1 h2
  by_cases hle : q ≤ 24599
  · exact hA q (by omega) hle h0 h1 h2
  · exact hB q (by omega) h0 h1 h2

end OMA.R_oeis_a127329_R1_H2_R1_H2_R1_H2_R1_H2_R1
