import OMAReductions.R_oeis_a399572_R2_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a399572_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b c k : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → a < b → a ≠ c → b ≠ c →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (a ^ 2 + 2 * b * c) = k * (k + 1) →
    a ^ 2 + 2 * b * c ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

def H2 : Prop :=
  ∀ a b c k : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → a < b → a ≠ c → b ≠ c →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (a ^ 2 + 2 * b * c) = k * (k + 1) →
    a ^ 2 + 2 * b * c ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a399572_R2_H1_R1.H1 := by
  intro h1 h2 a b c k
  by_cases h : a ≤ 300
  · exact h1 a b c k h
  · exact h2 a b c k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399572_R2_H1_R1_H1_R1
