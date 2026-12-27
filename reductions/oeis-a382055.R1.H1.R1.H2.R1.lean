import OMAReductions.R_oeis_a382055_R1_H1_R1

/-!
Split H2 at n = 304.
-/

namespace OMA.R_oeis_a382055_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → n % 4 = 0 → ¬ IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (a b x y : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧
        a * b = n - 1 ∧ Nat.Coprime a b ∧
        0 < a * x ∧ a * x + 1 = b * y ∧
        Nat.ofDigits n digits = (n - 1) * (x * y)

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → n % 4 = 0 → ¬ IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (a b x y : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧
        a * b = n - 1 ∧ Nat.Coprime a b ∧
        0 < a * x ∧ a * x + 1 = b * y ∧
        Nat.ofDigits n digits = (n - 1) * (x * y)

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 304
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a382055_R1_H1_R1_H2_R1
