import OMAStatements.S_mo_450397

/-!
# Explicit `Fin n`-Cardinality Equivalence and Isomorphism Invariance for mo-450397

`IsMaximalUnramifiedRealization` is invariant under multiplicative isomorphism `G₁ ≃* G₂`, and any
type admitting an equivalence `G ≃ Fin n` is `Finite`.
-/

namespace OMA.R_mo_450397_R1

open OMA.S_mo_450397

/-- Finiteness from `G ≃ Fin n` and isomorphism invariance of `IsMaximalUnramifiedRealization`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (G : Type), Nonempty (G ≃ Fin n) → Finite G) ∧
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂], Nonempty (G₁ ≃* G₂) →
    (IsMaximalUnramifiedRealization G₁ ↔ IsMaximalUnramifiedRealization G₂)

/-- Existence of an explicit `Fin n`-indexed finite group without maximal unramified realization. -/
def H2 : Prop :=
  ∃ (n : ℕ) (G : Type) (_ : Group G),
    0 < n ∧ Nonempty (G ≃ Fin n) ∧ ¬ IsMaximalUnramifiedRealization G

theorem main : H1 → H2 → type_of% @OMA.S_mo_450397.main := by
  rintro ⟨hfin, _⟩ ⟨n, G, hG, _, heq, hnot⟩
  exact ⟨G, hG, hfin n G heq, hnot⟩

end OMA.R_mo_450397_R1
