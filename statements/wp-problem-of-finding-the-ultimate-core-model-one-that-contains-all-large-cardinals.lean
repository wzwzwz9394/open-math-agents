import Mathlib.Init

namespace OMA.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals

/-- `M` contains every class in the family `LargeCard`. -/
def ContainsAllLarge {α : Type} (M : α → Prop) (LargeCard : (α → Prop) → Prop) : Prop :=
  ∀ C, LargeCard C → ∀ x, C x → M x

/-- `M` is an ultimate core model relative to a class of core models `Core`
    and a class of large-cardinal principles `LargeCard` if `M` is a core model,
    contains all large cardinals, and is contained in every such core model. -/
def IsUltimateCoreModel {α : Type}
    (Core : (α → Prop) → Prop)
    (LargeCard : (α → Prop) → Prop)
    (M : α → Prop) : Prop :=
  Core M ∧
  ContainsAllLarge M LargeCard ∧
  ∀ N, Core N → ContainsAllLarge N LargeCard → ∀ x, M x → N x

/-- The intersection of all core models containing all large cardinals. -/
def CoreIntersection {α : Type}
    (Core : (α → Prop) → Prop)
    (LargeCard : (α → Prop) → Prop) (x : α) : Prop :=
  ∀ N, Core N → ContainsAllLarge N LargeCard → N x

theorem main :
    (∀ {α : Type} (Core : (α → Prop) → Prop) (LargeCard : (α → Prop) → Prop)
      (M₁ M₂ : α → Prop),
      IsUltimateCoreModel Core LargeCard M₁ →
      IsUltimateCoreModel Core LargeCard M₂ →
      ∀ x, M₁ x ↔ M₂ x) ∧
    (∀ {α : Type} (Core : (α → Prop) → Prop) (LargeCard : (α → Prop) → Prop)
      (M : α → Prop),
      IsUltimateCoreModel Core LargeCard M →
      ∀ x, M x ↔ CoreIntersection Core LargeCard x) ∧
    (∀ {α : Type} (Core : (α → Prop) → Prop)
      (LC₁ LC₂ : (α → Prop) → Prop) (M₁ M₂ : α → Prop),
      (∀ C, LC₁ C → LC₂ C) →
      IsUltimateCoreModel Core LC₁ M₁ →
      IsUltimateCoreModel Core LC₂ M₂ →
      ∀ x, M₁ x → M₂ x) := by
  sorry

end OMA.S_wp_problem_of_finding_the_ultimate_core_model_one_that_contains_all_large_cardinals
