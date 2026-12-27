import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3

/-!
Split H2 at x = 300.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∀ x y m n : ℕ, x ≤ 300 → 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    Goormaghtigh.repunit x m = 31 ∨ Goormaghtigh.repunit x m = 8191

def H2 : Prop :=
  ∀ x y m n : ℕ, 300 < x → 2 ≤ y → y < x → 4 ≤ m → m < n → (Even m ∨ Even n) →
    ¬ (y = 2 ∧ n = 5) → ¬ (y = 2 ∧ n = 13) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    Goormaghtigh.repunit x m = 31 ∨ Goormaghtigh.repunit x m = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3.H2 := by
  intro h1 h2 x y m n
  by_cases h : x ≤ 300
  · exact h1 x y m n h
  · exact h2 x y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R3_H2_R1
