import OMAReductions.R_mse_3261953_R2_H1_R1

-- Reduction mse-3261953.R2.H1.R1.H2.R1 of step mse-3261953.R2.H1.R1.H2
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Odysseus

/-!
Split H2 of mse-3261953.R2.H1.R1 by peeling off the fourth-order prime-quadruple
lower bound (`j = 4`) from the remaining even orders `j ∈ {6, 8}`. Combining the
two eventual bounds via `Filter.Eventually.and` yields the full `{4, 6, 8}` statement.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H2_R1

open Finset Filter
open scoped Classical

/-- Lower estimate for unordered prime quadruples (`j = 4`). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^4 * N^2 ≤ 24 * 1000^4 *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 4

/-- Lower estimates for unordered prime tuples of even orders `j ∈ {6, 8}`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop, ∀ j ∈ ({6, 8} : Finset ℕ),
    2999^j * N^2 ≤ 1000^j * j.factorial *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose j

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2 j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | hj'
  · simpa [Nat.factorial, mul_comm] using hN1
  · exact hN2 j (by simpa [Finset.mem_insert, Finset.mem_singleton] using hj')

end OMA.R_mse_3261953_R2_H1_R1_H2_R1
