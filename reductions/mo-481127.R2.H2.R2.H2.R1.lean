import OMAReductions.R_mo_481127_R2_H2_R2

/-!
Split H2 at x = 0.
-/

namespace OMA.R_mo_481127_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ x y z : ℤ, x ≤ 0 → Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    1000 ≤ |x - y| → 2 * x ^ 5 + 3 * y ^ 5 ≠ 5 * z ^ 5

def H2 : Prop :=
  ∀ x y z : ℤ, 0 < x → Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    1000 ≤ |x - y| → 2 * x ^ 5 + 3 * y ^ 5 ≠ 5 * z ^ 5

theorem main : H1 → H2 → OMA.R_mo_481127_R2_H2_R2.H2 := by
  intro h1 h2 x y z
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x y z hle
  · exact h2 x y z hgt

end OMA.R_mo_481127_R2_H2_R2_H2_R1
