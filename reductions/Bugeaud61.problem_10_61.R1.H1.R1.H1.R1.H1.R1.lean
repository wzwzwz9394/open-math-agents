import OMAReductions.R_Bugeaud61_problem_10_61_R1_H1_R1_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H1_R1_H1_R1

open Bugeaud61

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (a : ℝ), Even m → 2 ≤ m → m ≤ 5 → IsPisot a → 2 < a →
    a ^ 3 = (m : ℝ) * a ^ 2 + 1 → ∀ x ∈ pisotCantorSet a,
    ¬ IsEquidistributedModuloOne (fun n : ℕ => x * a ^ (n + 1))

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (a : ℝ), Even m → 2 ≤ m → m ≤ 5 → IsPisot a → 2 < a →
    a ^ 3 = (m : ℝ) * a ^ 2 + 1 → ∀ x ∈ pisotCantorSet a,
    ¬ IsEquidistributedModuloOne (fun n : ℕ => x * a ^ (n + 1))

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Bugeaud61_problem_10_61_R1_H1_R1_H1_R1_H1_R1
