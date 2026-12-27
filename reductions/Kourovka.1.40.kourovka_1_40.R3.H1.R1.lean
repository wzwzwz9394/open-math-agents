import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R3

/-!
Split H1 into abelian and non-abelian groups.
-/

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R3_H1_R1

open Kourovka.«1.40» Subgroup
open scoped commutatorElement IsMulCommutative

def H1 : Prop :=
  ∀ (I : Type) [Group I], (∀ a b : I, a * b = b * a) → Group.FG I → IsEngelGroup I →
    (∀ x : I, x ≠ 1 → ∃ N : Subgroup I, N.Normal ∧ Finite (I ⧸ N) ∧ x ∉ N) →
    Group.IsNilpotent I

def H2 : Prop :=
  ∀ (I : Type) [Group I], ¬ (∀ a b : I, a * b = b * a) → Group.FG I → IsEngelGroup I →
    (∀ x : I, x ≠ 1 → ∃ N : Subgroup I, N.Normal ∧ Finite (I ⧸ N) ∧ x ∉ N) →
    Group.IsNilpotent I

theorem main : H1 → H2 → OMA.R_Kourovka_1_40_kourovka_1_40_R3.H1 := by
  intro h1 h2 I _
  by_cases h : ∀ a b : I, a * b = b * a
  · exact h1 I h
  · exact h2 I h

end OMA.R_Kourovka_1_40_kourovka_1_40_R3_H1_R1
