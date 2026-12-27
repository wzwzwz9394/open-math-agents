import OMAReductions.R_oeis_a088703_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a088703_R1_H2_R1

def H1 : Prop :=
  ∀ a b c d : ℕ, a ≤ 300 → 0 < a → a < c → c ≤ d → d < b →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    ¬ (5 ∣ a + b) → (a + b) % 5 = (c + d) % 5 →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

def H2 : Prop :=
  ∀ a b c d : ℕ, 300 < a → 0 < a → a < c → c ≤ d → d < b →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    ¬ (5 ∣ a + b) → (a + b) % 5 = (c + d) % 5 →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a088703_R1.H2 := by
  intro h1 h2 a b c d
  by_cases h : a ≤ 300
  · exact h1 a b c d h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a088703_R1_H2_R1
