import OMAReductions.R_oeis_a060464_R1_H1_R1

-- Credit: @samuelkahessay
-- Separate the 100 tabulated cases from 114. In the remaining search,
-- d is the sum of two cubes' bases, w their difference, and q the
-- quotient of 114 - z³ by d. This is the two-cube discriminant test.
-- See Booker and Sutherland, https://arxiv.org/abs/2007.01209.

namespace OMA.R_oeis_a060464_R1_H1_R1_H1_R1

private lemma squareParity (t : ℤ) : t ^ 2 % 2 = t % 2 := by
  rw [sq, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one t with h | h <;> rw [h] <;> decide

private lemma twoCubes (d q w : ℤ) (h : 4 * q = d ^ 2 + 3 * w ^ 2) :
    ∃ x y : ℤ, d * q = x ^ 3 + y ^ 3 := by
  have hd := squareParity d
  have hw := squareParity w
  let x := (d + w) / 2
  have hsum : 2 * x = d + w := by dsimp [x]; omega
  refine ⟨x, d - x, ?_⟩
  rw [show w = 2 * x - d by omega] at h
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination d * h

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 3 = 0 → n ≠ 114 →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∃ z d q w : ℤ, d ≠ 0 ∧ 114 - z ^ 3 = d * q ∧ 4 * q = d ^ 2 + 3 * w ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a060464_R1_H1_R1.H1 := by
  intro h1 h2 n hn hd
  by_cases he : n = 114
  · subst n
    obtain ⟨z, d, q, w, _, hprod, hdisc⟩ := h2
    obtain ⟨x, y, hxy⟩ := twoCubes d q w hdisc
    refine ⟨x, y, z, ?_⟩
    change (114 : ℤ) = _
    rw [← hxy, ← hprod]
    ring
  · exact h1 n hn hd he

end OMA.R_oeis_a060464_R1_H1_R1_H1_R1
