import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p a k n m : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → 0 < a → 0 < k → 0 < m →
    ¬ p ∣ m → n = p ^ (k * 2) * m → ¬ 2 ∣ n → ¬ IsSquare (p * a) →
    ¬ IsSquare m → (∃ t : ℕ, t < p ∧ m ≡ t ^ 2 [MOD p]) →
    ∀ w : ℕ, ¬ p ∣ w → p ^ (n - k * 2) * a ^ n + m ≠ w ^ 2

def H2 : Prop :=
  ∀ p a k n m : ℕ, 300 < p → p.Prime → p ≠ 2 → 0 < a → 0 < k → 0 < m →
    ¬ p ∣ m → n = p ^ (k * 2) * m → ¬ 2 ∣ n → ¬ IsSquare (p * a) →
    ¬ IsSquare m → (∃ t : ℕ, t < p ∧ m ≡ t ^ 2 [MOD p]) →
    ∀ w : ℕ, ¬ p ∣ w → p ^ (n - k * 2) * a ^ n + m ≠ w ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 p a k n m
  by_cases h : p ≤ 300
  · exact h1 p a k n m h
  · exact h2 p a k n m (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_3_R1_H1_R3_H2_R1_H2_R1
