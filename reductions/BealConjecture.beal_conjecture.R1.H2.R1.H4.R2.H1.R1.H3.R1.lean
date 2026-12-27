import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1

/-!
Split H3 at A = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ A B C p u v : ℕ, A ≤ 300 → 0 < A → A < B → 2 ≤ C →
    p.Prime → 5 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ¬ p ∣ C → 2 ≤ u → 2 * p + 1 ≤ v → u * v = C → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A + B = u ^ 4 →
    (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ p + B ^ p ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C p u v : ℕ, 300 < A → 0 < A → A < B → 2 ≤ C →
    p.Prime → 5 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ¬ p ∣ C → 2 ≤ u → 2 * p + 1 ≤ v → u * v = C → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A + B = u ^ 4 →
    (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    A ^ p + B ^ p ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1.H3 := by
  intro h1 h2 A B C p u v
  by_cases h : A ≤ 300
  · exact h1 A B C p u v h
  · exact h2 A B C p u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H1_R1_H3_R1
