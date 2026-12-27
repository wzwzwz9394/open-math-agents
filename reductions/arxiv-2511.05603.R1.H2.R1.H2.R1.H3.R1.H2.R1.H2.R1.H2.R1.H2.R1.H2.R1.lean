import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The finite range uses prime witnesses. The tail keeps the square-window transition form. -/
namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The finite extension through 196608. -/
def H1 : Prop :=
  ∀ n : ℕ, 180224 < n → n ≤ 196608 → ∃ p : ℕ, p.Prime ∧ p.sqrt = n

/-- Beyond 196608, two primes in the next square window give a prime in the current window. -/
def H2 : Prop :=
  ∀ n : ℕ, 196608 < n →
    2 ≤ ((Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)).filter Nat.Prime).card →
    ∃ p : ℕ, p.Prime ∧ p.sqrt = n

theorem main : H1 → H2 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hfinite htail n hn htwo
  by_cases hb : n ≤ 196608
  · exact hfinite n hn hb
  · exact htail n (by omega) htwo

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
