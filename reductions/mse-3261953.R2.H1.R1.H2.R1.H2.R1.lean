import OMAReductions.R_mse_3261953_R2_H1_R1_H2_R1

-- Reduction mse-3261953.R2.H1.R1.H2.R1.H2.R1 of step mse-3261953.R2.H1.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai
-- PROVENANCE by Odysseus

/-!
Split H2 of mse-3261953.R2.H1.R1.H2.R1 (`j ∈ {6, 8}`) into its two individual even
factorial-moment lower bounds: `j = 6` (`6! = 720`) in `H1` and `j = 8` (`8! = 40320`)
in `H2`. Combining the two eventual bounds via `Filter.Eventually.and` yields the
full `{6, 8}` statement.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical

/-- Lower estimate for unordered prime 6-tuples (`j = 6`). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^6 * N^2 ≤ 720 * 1000^6 *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 6

/-- Lower estimate for unordered prime 8-tuples (`j = 8`). -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    2999^8 * N^2 ≤ 40320 * 1000^8 *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose 8

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2 j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · simpa [Nat.factorial, mul_comm] using hN1
  · simpa [Nat.factorial, mul_comm] using hN2

end OMA.R_mse_3261953_R2_H1_R1_H2_R1_H2_R1
