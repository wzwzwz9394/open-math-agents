import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ a b c x y z : ℕ, a ≤ 300 → 0 < a → 0 < b → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b)) →
    ((x = 4 ∧ y = 4 ∧ z.Prime ∧ Odd z ∧ 2 ∣ b ∧ 697 ≤ c ∧ c % 16 = 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ c → q % 8 = 1) ∨
      (x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        (2 ∣ b → c % 8 = 1 ∧ (5 ≤ y → c % 16 = 1)) ∧
        (2 ∣ c → b % 8 = 7 ∧ (5 ≤ z → b % 16 = 15))) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        (2 ∣ b → a % 8 = c % 8 ∧ a ^ x % 16 = c ^ z % 16) ∧
        (2 ∣ c → a % 8 = 7 ∧ (5 ≤ z → a % 16 = 15))) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        (2 ∣ b → a % 8 = 1 ∧ (5 ≤ y → a % 16 = 1)) ∧
        (2 ∣ c → 8 ∣ a + b))) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z : ℕ, 300 < a → 0 < a → 0 < b → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ c ∧ q ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b)) →
    ((x = 4 ∧ y = 4 ∧ z.Prime ∧ Odd z ∧ 2 ∣ b ∧ 697 ≤ c ∧ c % 16 = 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ c → q % 8 = 1) ∨
      (x = 4 ∧ y.Prime ∧ Odd y ∧ z.Prime ∧ Odd z ∧
        (2 ∣ b → c % 8 = 1 ∧ (5 ≤ y → c % 16 = 1)) ∧
        (2 ∣ c → b % 8 = 7 ∧ (5 ≤ z → b % 16 = 15))) ∨
      (x.Prime ∧ Odd x ∧ y = 4 ∧ z.Prime ∧ Odd z ∧
        (2 ∣ b → a % 8 = c % 8 ∧ a ^ x % 16 = c ^ z % 16) ∧
        (2 ∣ c → a % 8 = 7 ∧ (5 ≤ z → a % 16 = 15))) ∨
      (x.Prime ∧ Odd x ∧ y.Prime ∧ Odd y ∧ z = 4 ∧
        (2 ∣ b → a % 8 = 1 ∧ (5 ≤ y → a % 16 = 1)) ∧
        (2 ∣ c → 8 ∣ a + b))) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 a b c x y z
  by_cases h : a ≤ 300
  · exact h1 a b c x y z h
  · exact h2 a b c x y z (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H3_R1
