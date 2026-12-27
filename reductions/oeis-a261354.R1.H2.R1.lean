import OMAReductions.R_oeis_a261354_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_oeis_a261354_R1_H2_R1

open OMA.S_oeis_a261354

def H1 : Prop :=
  ∀ a b c : ℤ, a ≤ 0 → 0 < a → Int.gcd (Int.gcd a b) c = 1 → ¬ IsSquare (b ^ 2 - 4 * a * c) → Odd (a + b + c) → ¬ (3 : ℤ) ∣ (Int.gcd b (a + c) : ℤ) → {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ a * (prime pq.1 : ℤ) ^ 2 + b * prime pq.1 + c = prime pq.2}.Infinite

def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → 0 < a → Int.gcd (Int.gcd a b) c = 1 → ¬ IsSquare (b ^ 2 - 4 * a * c) → Odd (a + b + c) → ¬ (3 : ℤ) ∣ (Int.gcd b (a + c) : ℤ) → {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ a * (prime pq.1 : ℤ) ^ 2 + b * prime pq.1 + c = prime pq.2}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a261354_R1.H2 := by
  intro h1 h2 a b c
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b c hle
  · exact h2 a b c hgt

end OMA.R_oeis_a261354_R1_H2_R1
