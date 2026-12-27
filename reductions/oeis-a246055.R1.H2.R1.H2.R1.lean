import OMAReductions.R_oeis_a246055_R1_H2_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_oeis_a246055_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 369 / 884 < x → x < 1679 / 3844 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 369 / 884 < x → x < 1679 / 3844 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

theorem main : H1 → H2 → OMA.R_oeis_a246055_R1_H2_R1.H2 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_oeis_a246055_R1_H2_R1_H2_R1
