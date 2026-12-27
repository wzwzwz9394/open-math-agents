import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b c p q u v : ℕ, a ≤ 300 → 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    ¬ p ∣ c → 0 < u → 0 < v → u * v = c → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (a + b) % 3 = c % 3 →
    a + b = u ^ q →
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ q →
    (2 ∣ c → 2 ^ q ∣ a + b ∧ 2 ∣ u) →
    (¬ 2 ∣ c → Odd u) →
    a ^ p + b ^ p ≠ c ^ q

def H2 : Prop :=
  ∀ a b c p q u v : ℕ, 300 < a → 0 < a → a < b → 2 ≤ c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    ¬ p ∣ c → 0 < u → 0 < v → u * v = c → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (a + b) % 3 = c % 3 →
    a + b = u ^ q →
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ q →
    (2 ∣ c → 2 ^ q ∣ a + b ∧ 2 ∣ u) →
    (¬ 2 ∣ c → Odd u) →
    a ^ p + b ^ p ≠ c ^ q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H1_R1.H1 := by
  intro h1 h2 a b c p q u v
  by_cases h : a ≤ 300
  · exact h1 a b c p q u v h
  · exact h2 a b c p q u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H1_R1_H1_R1
