import OMAReductions.R_OeisA217703_conjecture_1_R2_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H1_R1

open Polynomial OeisA217703 Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (d : ℤ), 3 ≤ n → Odd n → 1 < d → d ≤ n → 4 ∣ d - 1 → d % 3 ≠ 2 →
    padicValNat 2 (n - 1) < padicValInt 2 (1 - d) →
    (polyS n).eval (1 - d) ≠ 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (d : ℤ), 3 ≤ n → Odd n → 1 < d → d ≤ n → 4 ∣ d - 1 → d % 3 ≠ 2 →
    padicValNat 2 (n - 1) < padicValInt 2 (1 - d) →
    (polyS n).eval (1 - d) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R2_H2_R2.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H1_R1
