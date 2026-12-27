import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1

namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1

def H1 : Prop :=
  let N := Subgroup.normalClosure {y : FreeGroup (Fin 2) |
    ∃ x : FreeGroup (Fin 2), y = x ^ 667}
  ∀ a b : List (Fin 2), a.length ≤ 3 ∧ b.length ≤ 3 →
    (∀ (l u r : List (Fin 2)), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) →
    (∀ (l u r : List (Fin 2)), u ≠ [] → b ≠ l ++ u ++ u ++ u ++ r) →
    QuotientGroup.mk' N (a.map FreeGroup.of).prod =
      QuotientGroup.mk' N (b.map FreeGroup.of).prod → a = b

def H2 : Prop :=
  let N := Subgroup.normalClosure {y : FreeGroup (Fin 2) |
    ∃ x : FreeGroup (Fin 2), y = x ^ 667}
  ∀ a b : List (Fin 2), ¬ (a.length ≤ 3 ∧ b.length ≤ 3) →
    (∀ (l u r : List (Fin 2)), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) →
    (∀ (l u r : List (Fin 2)), u ≠ [] → b ≠ l ++ u ++ u ++ u ++ r) →
    QuotientGroup.mk' N (a.map FreeGroup.of).prod =
      QuotientGroup.mk' N (b.map FreeGroup.of).prod → a = b

theorem main :
    H1 → H2 → OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1.H2 := by
  intro h1 h2 a b
  by_cases hlen : a.length ≤ 3 ∧ b.length ≤ 3
  · exact h1 a b hlen
  · exact h2 a b hlen

end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1
