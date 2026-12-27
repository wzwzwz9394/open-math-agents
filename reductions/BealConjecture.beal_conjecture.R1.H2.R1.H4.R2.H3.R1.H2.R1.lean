import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1

/-!
Split H2 at A = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ A B C q : ℕ, A ≤ 300 → A ≠ 0 → B ≠ 0 → 7 ≤ C → q.Prime → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((4 ∣ A ∧ 64 ∣ A ^ 3 ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
      (2 ∣ B ∧ 32 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    (q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C q : ℕ, 300 < A → A ≠ 0 → B ≠ 0 → 7 ≤ C → q.Prime → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((4 ∣ A ∧ 64 ∣ A ^ 3 ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
      (2 ∣ B ∧ 32 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    (q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1.H2 := by
  intro h1 h2 A B C q
  by_cases h : A ≤ 300
  · exact h1 A B C q h
  · exact h2 A B C q (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1_H2_R1
