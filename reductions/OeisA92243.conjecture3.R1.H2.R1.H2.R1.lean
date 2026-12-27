import OMAReductions.R_OeisA92243_conjecture3_R1_H2_R1

/-!
Split H2 at L = 0.
-/

namespace OMA.R_OeisA92243_conjecture3_R1_H2_R1_H2_R1

open OeisA92243

def H1 : Prop :=
  ∀ L : ℤ, L ≤ 0 → 0 ≤ L → ∃ C : ℤ, ∀ i j k : ℕ,
    i < j → j < k → a i = L → a k = L →
    (∀ m : ℕ, i < m → m < k → L < a m) → a j ≤ C

def H2 : Prop :=
  ∀ L : ℤ, 0 < L → 0 ≤ L → ∃ C : ℤ, ∀ i j k : ℕ,
    i < j → j < k → a i = L → a k = L →
    (∀ m : ℕ, i < m → m < k → L < a m) → a j ≤ C

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture3_R1_H2_R1.H2 := by
  intro h1 h2 L
  rcases le_or_gt L 0 with hle | hgt
  · exact h1 L hle
  · exact h2 L hgt

end OMA.R_OeisA92243_conjecture3_R1_H2_R1_H2_R1
