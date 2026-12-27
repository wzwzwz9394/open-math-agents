import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H1_R1_H3_R1

open OMA.R_OeisA1146_conjecture_R2

def H1 : Prop :=
  ∀ k q p : ℕ, k ≤ 300 → p.Prime → 5 ≤ p →
    4 * p ∣ k → 4 * p ^ 2 ≤ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 → q % 4 = 3 →
    2 * p ∣ q - 1 → 2 * p ∣ (k - 1) / q + 1 →
    ((k - 1) / q) % 4 = 1 →
    p ∣ orderOf (2 : ZMod q) →
    False

def H2 : Prop :=
  ∀ k q p : ℕ, 300 < k → p.Prime → 5 ≤ p →
    4 * p ∣ k → 4 * p ^ 2 ≤ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 → q % 4 = 3 →
    2 * p ∣ q - 1 → 2 * p ∣ (k - 1) / q + 1 →
    ((k - 1) / q) % 4 = 1 →
    p ∣ orderOf (2 : ZMod q) →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H1_R1.H3 := by
  intro h1 h2 k q p
  by_cases h : k ≤ 300
  · exact h1 k q p h
  · exact h2 k q p (Nat.lt_of_not_ge h)

end OMA.R_OeisA1146_conjecture_R2_H1_R1_H3_R1
