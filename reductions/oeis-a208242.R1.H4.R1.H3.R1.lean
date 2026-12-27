import OMAReductions.R_oeis_a208242_R1_H4_R1

namespace OMA.R_oeis_a208242_R1_H4_R1_H3_R1

open OMA.S_oeis_a208242

/-- Base `b = 2` across `4 < m ≤ 13` (`m ∈ {5, 7, 11, 13}`), ruled out across all `1 < y` and `3 ≤ e` via Mersenne primes `31, 127, 8191` and `23 ∥ 2047`. -/
def H1 : Prop :=
  ∀ b m y e : ℕ, 1 < b → b ≤ 2 → 4 < m → m ≤ 13 → Odd m → ¬ 3 ∣ m →
    1 < y → e.Prime → 3 ≤ e → repunit b m ≠ y ^ e

/-- Remaining regime `2 < b ∨ 13 < m`. -/
def H2 : Prop :=
  ∀ b m y e : ℕ, 1 < b → 4 < m → (2 < b ∨ 13 < m) → Odd m → ¬ 3 ∣ m →
    1 < y → e.Prime → 3 ≤ e → repunit b m ≠ y ^ e

theorem main : H1 → H2 → OMA.R_oeis_a208242_R1_H4_R1.H3 := by
  intro h1 h2 b m y e hb hm hodd hnot3 hy hepr he3
  by_cases hcase : b ≤ 2 ∧ m ≤ 13
  · exact h1 b m y e hb hcase.1 hm hcase.2 hodd hnot3 hy hepr he3
  · exact h2 b m y e hb hm (by omega) hodd hnot3 hy hepr he3

end OMA.R_oeis_a208242_R1_H4_R1_H3_R1
