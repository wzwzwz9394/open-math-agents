import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1

/-!
Split H4 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H4_R1

def H1 : Prop :=
  ∀ a b c x y z p q : ℕ, a ≤ 300 → 3 ≤ a → 6 ≤ b → 15 ≤ c →
    Odd a → 2 ∣ b → Odd c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) →
    a % 8 = c % 8 → (5 ≤ y → 32 ∣ b ^ y) →
    a ^ x + b ^ y ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z p q : ℕ, 300 < a → 3 ≤ a → 6 ≤ b → 15 ≤ c →
    Odd a → 2 ∣ b → Odd c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    x.Prime → Odd x → y.Prime → Odd y → z.Prime → Odd z →
    ¬ (x = y ∧ y = z) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) →
    a % 8 = c % 8 → (5 ≤ y → 32 ∣ b ^ y) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1.H4 := by
  intro h1 h2 a b c x y z p q
  by_cases h : a ≤ 300
  · exact h1 a b c x y z p q h
  · exact h2 a b c x y z p q (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H4_R1
