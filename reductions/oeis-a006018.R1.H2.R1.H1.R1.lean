import OMAReductions.R_oeis_a006018_R1_H2_R1

/-!
Split H1 at C 0 0 = 300.
-/

namespace OMA.R_oeis_a006018_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, C 0 0 ≤ 300 → ((∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
             C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) →
    ∀ k : ℕ, 2 ≤ k →
      ∃ N, ∀ a < 8*k-1, ∀ j, N ≤ C a j → C a j < j + 4*k

def H2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, 300 < C 0 0 → ((∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
             C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) →
    ∀ k : ℕ, 2 ≤ k →
      ∃ N, ∀ a < 8*k-1, ∀ j, N ≤ C a j → C a j < j + 4*k

theorem main : H1 → H2 → OMA.R_oeis_a006018_R1_H2_R1.H1 := by
  intro h1 h2 C
  by_cases h : C 0 0 ≤ 300
  · exact h1 C h
  · exact h2 C (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006018_R1_H2_R1_H1_R1
