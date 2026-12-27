import OMAReductions.R_OeisA167918_conjecture_infinite_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA167918_conjecture_infinite_R2_H1_R1

open OeisA167918

def H1 : Prop :=
  ∀ p e n : ℕ, p ≤ 300 → p.Prime → 0 < e → p ^ e ∣ S n →
    ∀ b : ℕ, ∃ k > b, p ^ e ∣ S k

def H2 : Prop :=
  ∀ p e n : ℕ, 300 < p → p.Prime → 0 < e → p ^ e ∣ S n →
    ∀ b : ℕ, ∃ k > b, p ^ e ∣ S k

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture_infinite_R2.H1 := by
  intro h1 h2 p e n
  by_cases h : p ≤ 300
  · exact h1 p e n h
  · exact h2 p e n (Nat.lt_of_not_ge h)

end OMA.R_OeisA167918_conjecture_infinite_R2_H1_R1
