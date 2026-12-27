import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c p u v : ℕ, a ≤ 300 → 0 < a → 0 < b → b < c → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → Odd p → 5 ≤ p →
    0 < u → 0 < v → Odd u → Odd v → ¬ p ∣ v → u.Coprime v →
    (∃ r1 r2 : ℕ, r1.Prime ∧ r2.Prime ∧ r1 ≠ r2 ∧ r1 ∣ c ∧ r2 ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8) →
    (2 ∣ c → 8 ∣ a + b) →
    ((¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = p * v ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

def H2 : Prop :=
  ∀ a b c p u v : ℕ, 300 < a → 0 < a → 0 < b → b < c → 6 ≤ c → Odd a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → Odd p → 5 ≤ p →
    0 < u → 0 < v → Odd u → Odd v → ¬ p ∣ v → u.Coprime v →
    (∃ r1 r2 : ℕ, r1.Prime ∧ r2.Prime ∧ r1 ≠ r2 ∧ r1 ∣ c ∧ r2 ∣ c) →
    ((Even b ∧ Odd c) ∨ (Odd b ∧ Even c)) →
    (2 ∣ b → 6 ≤ b ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ b) ∧ a % 8 = c % 8) →
    (2 ∣ c → 8 ∣ a + b) →
    ((¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧
        (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = p * v ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b c p u v
  by_cases h : a ≤ 300
  · exact h1 a b c p u v h
  · exact h2 a b c p u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1
