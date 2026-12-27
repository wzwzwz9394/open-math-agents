import OMAStatements.S_mo_225911
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_225911

namespace IndepHelpers

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem bounded :
    BddAbove {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact S.card_le_univ

private theorem attained :
    ∃ S : Finset V, IsIndepSet G S ∧ S.card = indepNum G := by
  refine Nat.sSup_mem (s := {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k})
    ?_ (bounded G)
  exact ⟨0, ∅, by simp [IsIndepSet], rfl⟩

end IndepHelpers

open IndepHelpers

theorem OMA.solution : type_of% @OMA.S_mo_225911.main := by
  intro V W _ _ G H
  have prodIndep (S : Finset V) (T : Finset W)
      (hS : IsIndepSet G S) (hT : IsIndepSet H T) :
      IsIndepSet (strongProd G H) (S ×ˢ T) := by
    intro p hp q hq hadj
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    exact hadj.1 (Prod.ext (hadj.2.1.resolve_right (hS _ hp₁ _ hq₁))
      (hadj.2.2.resolve_right (hT _ hp₂ _ hq₂)))
  refine ⟨fun S T hS hT => ⟨prodIndep S T hS hT, Finset.card_product S T⟩, ?_⟩
  obtain ⟨S, hS, eS⟩ := attained G
  obtain ⟨T, hT, eT⟩ := attained H
  exact le_csSup (bounded (strongProd G H))
    ⟨S ×ˢ T, prodIndep S T hS hT, by rw [Finset.card_product, eS, eT]⟩
