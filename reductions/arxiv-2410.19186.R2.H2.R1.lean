import OMAReductions.R_arxiv_2410_19186_R2

/-!
Split H2 at a = 0.
-/

namespace OMA.R_arxiv_2410_19186_R2_H2_R1

def H1 : Prop :=
  ∀ a b c : ℤ, a ≤ 0 → (b ≠ 0 ∨ c ≠ 0) →
    ((∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
        ((1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a *
            (1 + (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ b *
            (1 - 4 * (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ c /
            (RatFunc.X : RatFunc ℂ) ^ (a + b + c + 1)) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)) ↔
    ((a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
      (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
      (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        (a, b, c) = (0, -2 * (m : ℤ) - 2, 2 * (m : ℤ) + 1) ∨
        (a, b, c) = (2 * (m : ℤ) + 1, 0, 0) ∨
        (a, b, c) = (-2 * (m : ℤ) - 2, 0, 0) ∨
        (a, b, c) = (0, 2 * (m : ℤ) + 1, -2 * (m : ℤ) - 2)))

def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → (b ≠ 0 ∨ c ≠ 0) →
    ((∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
        ((1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ a *
            (1 + (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ b *
            (1 - 4 * (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ)) ^ c /
            (RatFunc.X : RatFunc ℂ) ^ (a + b + c + 1)) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)) ↔
    ((a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
      (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
      (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
      ∃ m : ℕ,
        (a, b, c) = (0, -2 * (m : ℤ) - 2, 2 * (m : ℤ) + 1) ∨
        (a, b, c) = (2 * (m : ℤ) + 1, 0, 0) ∨
        (a, b, c) = (-2 * (m : ℤ) - 2, 0, 0) ∨
        (a, b, c) = (0, 2 * (m : ℤ) + 1, -2 * (m : ℤ) - 2)))

theorem main : H1 → H2 → OMA.R_arxiv_2410_19186_R2.H2 := by
  intro h1 h2 a b c
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b c hle
  · exact h2 a b c hgt

end OMA.R_arxiv_2410_19186_R2_H2_R1
