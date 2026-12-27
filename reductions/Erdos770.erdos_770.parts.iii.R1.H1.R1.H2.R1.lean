import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 300 → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, 3 ≤ H.index →
    79951 ≤ Nat.card H →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 300 < q → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, 3 ≤ H.index →
    79951 ≤ Nat.card H →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1.H2 := by
  intro h1 h2 q hg
  by_cases h : q ≤ 300
  · exact h1 q hg h
  · exact h2 q hg (Nat.lt_of_not_ge h)

end OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1
