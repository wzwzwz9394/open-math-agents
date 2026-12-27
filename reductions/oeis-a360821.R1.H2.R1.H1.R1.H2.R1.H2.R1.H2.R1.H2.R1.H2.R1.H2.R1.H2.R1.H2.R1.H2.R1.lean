import OMAReductions.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a360821.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at a = 2103 with explicit witnesses. -/

namespace OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_2054 (a : ℕ) (hlo : 2054 ≤ a) (hhi : a ≤ 2078) :
    ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1) := by
  interval_cases a
  · exact ⟨2056, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2056, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2064, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2074, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2080, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2080, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2080, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2080, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2080, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_2079 (a : ℕ) (hlo : 2079 ≤ a) (hhi : a ≤ 2103) :
    ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1) := by
  interval_cases a
  · exact ⟨2080, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2084, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2084, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2084, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2084, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2086, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2086, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2094, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2096, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2096, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨2106, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ a : ℕ, 2053 < a → a ≤ 2103 → ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1)

def H2 : Prop := ∀ a : ℕ, 2103 < a → ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1)

theorem H1_holds : H1 := by
  intro a hlo hhi
  rcases Nat.lt_or_ge a 2079 with g2078 | g2078
  · exact block_2054 a (by omega) (by omega)
  exact block_2079 a (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB a hlo
  by_cases hle : a ≤ 2103
  · exact hA a (by omega) hle
  · exact hB a (by omega)

end OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
