import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1

/-!
Split H1 at A = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ A B C : ℕ, A ≤ 300 → A ≠ 0 → B ≠ 0 → 8 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ 3 + B ^ 5 →
    ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) →
    ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ 5 ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    ((5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ 5 ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C : ℕ, 300 < A → A ≠ 0 → B ≠ 0 → 8 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ 3 + B ^ 5 →
    ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) →
    ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ 5 ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    ((5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ 5 ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1.H1 := by
  intro h1 h2 A B C
  by_cases h : A ≤ 300
  · exact h1 A B C h
  · exact h2 A B C (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1_H1_R1
