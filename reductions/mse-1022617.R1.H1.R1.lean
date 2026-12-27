import OMAReductions.R_mse_1022617_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_mse_1022617_R1_H1_R1

open OMA.S_mse_1022617

def H1 : Prop :=
  ∀ m R N : ℕ, m ≤ 300 → 2 ≤ m → 2 ≤ R →
    ∃ i≥N, ∃ c : ℕ, ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ j < m, Nat.nth Nat.Prime (i+j)=c+R^(h j)

def H2 : Prop :=
  ∀ m R N : ℕ, 300 < m → 2 ≤ m → 2 ≤ R →
    ∃ i≥N, ∃ c : ℕ, ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ j < m, Nat.nth Nat.Prime (i+j)=c+R^(h j)

theorem main : H1 → H2 → OMA.R_mse_1022617_R1.H1 := by
  intro h1 h2 m R N
  by_cases h : m ≤ 300
  · exact h1 m R N h
  · exact h2 m R N (Nat.lt_of_not_ge h)

end OMA.R_mse_1022617_R1_H1_R1
