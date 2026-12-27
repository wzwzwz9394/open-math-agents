import OMAReductions.R_oeis_a362631_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a362631_R1_H1_R1_H2_R1

open OMA.S_oeis_a362631

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → ∀ i : ℕ, 2 ≤ i → p*p ≤ a i →
    (∀ q : ℕ, q.Prime → q ∣ a i → q ∣ a (i+1)) →
    (∀ k > i, p*p ≤ a k → ∃ q : ℕ, q.Prime ∧ q ∣ a k ∧ ¬ q ∣ a (k+1)) →
    ∃ j > i, p*p ≤ a j ∧ p ∣ a j ∧ (¬ p ∣ a (j+1)) ∧
      ∀ q : ℕ, q.Prime → q ∣ a j → (¬ q ∣ a (j+1)) → q ≤ p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → ∀ i : ℕ, 2 ≤ i → p*p ≤ a i →
    (∀ q : ℕ, q.Prime → q ∣ a i → q ∣ a (i+1)) →
    (∀ k > i, p*p ≤ a k → ∃ q : ℕ, q.Prime ∧ q ∣ a k ∧ ¬ q ∣ a (k+1)) →
    ∃ j > i, p*p ≤ a j ∧ p ∣ a j ∧ (¬ p ∣ a (j+1)) ∧
      ∀ q : ℕ, q.Prime → q ∣ a j → (¬ q ∣ a (j+1)) → q ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a362631_R1_H1_R1.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a362631_R1_H1_R1_H2_R1
