import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b t : ℕ, a ≤ 300 → ∀ u x y : ℤ,
    0 < a → 7 ∣ a → 612985625948887 ≤ b → 0 < t →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 →
    (b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79) →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 7 * x * y → x ≠ 0 → x % 2 = 1 →
    IsCoprime u x → IsCoprime (7 * x) y → ¬ (3 : ℤ) ∣ u →
    (u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48) →
    y % 252 = 127 → 127 ≤ y.natAbs →
    (b % 4 = 1 → y % 504 = 127) → (b % 4 = 3 → y % 504 = 379) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41) →
    3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14 →
    7 * y ^ 7 ≠ 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6

def H2 : Prop :=
  ∀ a b t : ℕ, 300 < a → ∀ u x y : ℤ,
    0 < a → 7 ∣ a → 612985625948887 ≤ b → 0 < t →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 →
    (b % 294 = 1 ∨ b % 294 = 67 ∨ b % 294 = 79) →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 7 * x * y → x ≠ 0 → x % 2 = 1 →
    IsCoprime u x → IsCoprime (7 * x) y → ¬ (3 : ℤ) ∣ u →
    (u % 49 = 1 ∨ u % 49 = 18 ∨ u % 49 = 19 ∨ u % 49 = 30 ∨ u % 49 = 31 ∨ u % 49 = 48) →
    y % 252 = 127 → 127 ≤ y.natAbs →
    (b % 4 = 1 → y % 504 = 127) → (b % 4 = 3 → y % 504 = 379) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ y → q % 42 = 1 ∨ q % 42 = 41) →
    3 ^ 11 * (a : ℤ) ^ 14 + (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (b : ℤ) = u ^ 2 - 28588707 * u * x ^ 7 + 817314167931849 * x ^ 14 →
    7 * y ^ 7 ≠ 7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * (28588707 * x ^ 7) ^ 2 +
      63 * (b : ℤ) * (28588707 * x ^ 7) ^ 4 - 27 * (28588707 * x ^ 7) ^ 6

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b t
  by_cases h : a ≤ 300
  · exact h1 a b t h
  · exact h2 a b t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1
