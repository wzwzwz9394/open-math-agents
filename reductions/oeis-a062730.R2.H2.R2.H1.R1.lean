import OMAReductions.R_oeis_a062730_R2_H2_R2

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a062730_R2_H2_R2_H1_R1

open OMA.S_oeis_a062730

def H1 : Prop :=
  ∀ r i j k : ℕ, r ≤ 300 → 24 ≤ r → i < j → j < k → 2 * k ≤ r →
    3 ≤ j - i → j - i < k - j →
    (k - j) ^ 2 < 2 * (j - i) * (k - j) + (j - i) ^ 2 →
    ((k - j) - (j - i)) * (r - 2 * j) < (j - i) ^ 2 + (k - j) ^ 2 →
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) →
    2 * r.choose j = r.choose i + r.choose k →
    IsSquare (r + 2) ∨ IsSquare (r + 4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 300 < r → 24 ≤ r → i < j → j < k → 2 * k ≤ r →
    3 ≤ j - i → j - i < k - j →
    (k - j) ^ 2 < 2 * (j - i) * (k - j) + (j - i) ^ 2 →
    ((k - j) - (j - i)) * (r - 2 * j) < (j - i) ^ 2 + (k - j) ^ 2 →
    (r + 1 - k) ^ (k - j) < 2 * k ^ (k - j) →
    2 * r.choose j = r.choose i + r.choose k →
    IsSquare (r + 2) ∨ IsSquare (r + 4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2_H2_R2.H1 := by
  intro h1 h2 r i j k
  by_cases h : r ≤ 300
  · exact h1 r i j k h
  · exact h2 r i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R2_H2_R2_H1_R1
