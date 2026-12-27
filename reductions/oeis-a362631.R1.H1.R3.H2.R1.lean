import OMAReductions.R_oeis_a362631_R1_H1_R3

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a362631_R1_H1_R3_H2_R1

open OMA.S_oeis_a362631

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → 3 ≤ p →
    (∀ e : ℕ, 0 < e → ∃ i : ℕ, 0 < i ∧ a i = p * 2^e) →
    ∀ k : ℕ, p+1 ≤ k →
    (∀ m : ℕ, 0 < m → m ≤ k → ∃ i : ℕ, 0 < i ∧ a i = p*m) →
    ∃ i e b : ℕ, 0 < i ∧ k < 2^e ∧ a i = p * 2^e ∧
      0 < b ∧ 2 ∣ b ∧ b < a i ∧ ∀ j : ℕ, 0 < j → j < i → a j ≠ b

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → 3 ≤ p →
    (∀ e : ℕ, 0 < e → ∃ i : ℕ, 0 < i ∧ a i = p * 2^e) →
    ∀ k : ℕ, p+1 ≤ k →
    (∀ m : ℕ, 0 < m → m ≤ k → ∃ i : ℕ, 0 < i ∧ a i = p*m) →
    ∃ i e b : ℕ, 0 < i ∧ k < 2^e ∧ a i = p * 2^e ∧
      0 < b ∧ 2 ∣ b ∧ b < a i ∧ ∀ j : ℕ, 0 < j → j < i → a j ≠ b

theorem main : H1 → H2 → OMA.R_oeis_a362631_R1_H1_R3.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a362631_R1_H1_R3_H2_R1
