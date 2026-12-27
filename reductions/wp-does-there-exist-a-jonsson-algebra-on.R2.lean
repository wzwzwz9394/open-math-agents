import OMAStatements.S_wp_does_there_exist_a_jonsson_algebra_on

/-!
# Cofinal `ℵ_n`-filtration decomposition for a Jónsson algebra on `ℵ_ω`

Reduces `OMA.S_wp_does_there_exist_a_jonsson_algebra_on.main` by proving unconditionally:
1. For any type `X : Type` with `#X = ℵ_ω` equipped with an increasing exhaustion `A : ℕ → Set X`
   whose stages satisfy `∀ n, #(A n) < ℵ_ω`, every subset `H : Set X` of cardinality `ℵ_ω` must
   escape every stage (`∀ n, ∃ y ∈ H, y ∉ A n`), since `H ⊆ A n` would force `ℵ_ω ≤ #(A n) < ℵ_ω`.
2. Splits the existence of a Jónsson algebra on `ℵ_ω` into:
   * `H1`: Construction of a ground set `X : Type` of cardinality `ℵ_ω` with a strictly
     sub-`ℵ_ω` countable filtration `A : ℕ → Set X` (`⋃ n, A n = Set.univ`, `∀ n, #(A n) < ℵ_ω`).
   * `H2`: Construction of a Jónsson operation `f : Finset X → X` on any such filtered `ℵ_ω`-set,
     where every cardinality-`ℵ_ω` subset `H` is already known to be cofinal (`∀ n, ∃ y ∈ H, y ∉ A n`).
-/

namespace OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R2

open Cardinal

private lemma cofinal_of_card_eq_aleph_omega {X : Type} {A : ℕ → Set X}
    (hsmall : ∀ n : ℕ, Cardinal.mk (A n) < Cardinal.aleph Ordinal.omega0)
    {H : Set X} (hH : Cardinal.mk H = Cardinal.aleph Ordinal.omega0) :
    ∀ n : ℕ, ∃ y ∈ H, y ∉ A n := by
  intro n
  by_contra h
  push Not at h
  have hsub : H ⊆ A n := fun y hy => h y hy
  have hle : Cardinal.mk H ≤ Cardinal.mk (A n) := Cardinal.mk_le_mk_of_subset hsub
  have hlt : Cardinal.mk (A n) < Cardinal.mk H := hH ▸ hsmall n
  exact not_le_of_gt hlt hle

/-- Existence of a countable filtration of a set of cardinality `ℵ_ω` by strictly smaller stages. -/
def H1 : Prop :=
  ∃ (X : Type) (A : ℕ → Set X),
    Cardinal.mk X = Cardinal.aleph Ordinal.omega0 ∧
    (⋃ n : ℕ, A n) = Set.univ ∧
    (∀ n : ℕ, Cardinal.mk (A n) < Cardinal.aleph Ordinal.omega0)

/-- Existence of a Jónsson operation `f : Finset X → X` on any filtered `ℵ_ω`-set `(X, A)`,
restricted to subsets `H` of cardinality `ℵ_ω` that escape every stage `A n`. -/
def H2 : Prop :=
  ∀ (X : Type) (A : ℕ → Set X),
    Cardinal.mk X = Cardinal.aleph Ordinal.omega0 →
    (⋃ n : ℕ, A n) = Set.univ →
    (∀ n : ℕ, Cardinal.mk (A n) < Cardinal.aleph Ordinal.omega0) →
    ∃ f : Finset X → X,
      ∀ H : Set X, Cardinal.mk H = Cardinal.aleph Ordinal.omega0 →
        (∀ n : ℕ, ∃ y ∈ H, y ∉ A n) →
        ∀ x : X, ∃ s : Finset X, (s : Set X) ⊆ H ∧ f s = x

theorem main : H1 → H2 → type_of% @OMA.S_wp_does_there_exist_a_jonsson_algebra_on.main := by
  intro h1 h2
  obtain ⟨X, A, hX, hcov, hsmall⟩ := h1
  obtain ⟨f, hf⟩ := h2 X A hX hcov hsmall
  exact ⟨X, f, hX, fun H hH => hf H hH (cofinal_of_card_eq_aleph_omega hsmall hH)⟩

end OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R2
