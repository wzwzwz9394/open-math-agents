import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R1_H1_R1

open OMA.S_aist_zieve_conjecture_three_branch_points
open OMA.R_aist_zieve_conjecture_three_branch_points_R1

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d →
    c.card + 6 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d →
    c.card + 6 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d
  by_cases h : d ≤ 300
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R1_H1_R1
