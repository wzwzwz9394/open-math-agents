import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1

/-!
Split H4 at e = 4000000000000000300.
-/

namespace OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ e : ℕ, 4000000000000000000 < e → e ≤ 4000000000000000300 → Even e →
    ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧
      (p ≤ 128 ∨ 16 * p < e)

def H2 : Prop :=
  ∀ e : ℕ, 4000000000000000300 < e → Even e →
    ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧
      (p ≤ 128 ∨ 16 * p < e)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 e hn
  by_cases h : e ≤ 4000000000000000300
  · exact h1 e hn h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1
