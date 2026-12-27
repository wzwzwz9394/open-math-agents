import OMAReductions.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a071636.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at k = 924 with explicit witnesses. -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_625 (k : ℕ) (hlo : 625 ≤ k) (hhi : k ≤ 649) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_650 (k : ℕ) (hlo : 650 ≤ k) (hhi : k ≤ 674) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_675 (k : ℕ) (hlo : 675 ≤ k) (hhi : k ≤ 699) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_700 (k : ℕ) (hlo : 700 ≤ k) (hhi : k ≤ 724) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_725 (k : ℕ) (hlo : 725 ≤ k) (hhi : k ≤ 749) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨18, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_750 (k : ℕ) (hlo : 750 ≤ k) (hhi : k ≤ 774) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_775 (k : ℕ) (hlo : 775 ≤ k) (hhi : k ≤ 799) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_800 (k : ℕ) (hlo : 800 ≤ k) (hhi : k ≤ 824) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_825 (k : ℕ) (hlo : 825 ≤ k) (hhi : k ≤ 849) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_850 (k : ℕ) (hlo : 850 ≤ k) (hhi : k ≤ 874) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨14, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_875 (k : ℕ) (hlo : 875 ≤ k) (hhi : k ≤ 899) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_900 (k : ℕ) (hlo : 900 ≤ k) (hhi : k ≤ 924) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨14, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ k : ℕ, 624 < k → k ≤ 924 → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

def H2 : Prop := ∀ k : ℕ, 924 < k → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

theorem H1_holds : H1 := by
  intro k hlo hhi
  rcases Nat.lt_or_ge k 650 with g649 | g649
  · exact block_625 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 675 with g674 | g674
  · exact block_650 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 700 with g699 | g699
  · exact block_675 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 725 with g724 | g724
  · exact block_700 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 750 with g749 | g749
  · exact block_725 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 775 with g774 | g774
  · exact block_750 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 800 with g799 | g799
  · exact block_775 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 825 with g824 | g824
  · exact block_800 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 850 with g849 | g849
  · exact block_825 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 875 with g874 | g874
  · exact block_850 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 900 with g899 | g899
  · exact block_875 k (by omega) (by omega)
  exact block_900 k (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 924
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
