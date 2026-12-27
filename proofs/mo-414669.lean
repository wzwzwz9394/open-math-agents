import OMAStatements.S_mo_414669

namespace OMA.P_mo_414669

open CategoryTheory Simplicial
open OMA.S_mo_414669

universe u

abbrev degree (n : ℕ) : SimplexCategoryᵒᵖ := Opposite.op ⦋n⦌

def vertex (X : SSet.{u}) (i : Fin 3) (x : X.obj (degree 2)) :
    X.obj (degree 0) :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op x

def repeatedFirst (X : SSet.{u}) (x : X.obj (degree 2)) : Prop :=
  vertex X 0 x = vertex X 1 x ∧ vertex X 1 x ≠ vertex X 2 x

abbrev Selected (X : SSet.{u}) := {x : X.obj (degree 2) // repeatedFirst X x}

theorem card_invariant {X Y : SSet.{u}} (e : X ≅ Y) :
    Nat.card (Selected X) = Nat.card (Selected Y) := by
  let e₀ := (Iso.app e (degree 0)).toEquiv
  let e₂ := (Iso.app e (degree 2)).toEquiv
  have commute (i : Fin 3) (x : X.obj (degree 2)) :
      e₀ (vertex X i x) = vertex Y i (e₂ x) :=
    ConcreteCategory.congr_hom
      (e.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op) x
  apply Nat.card_congr (e₂.subtypeEquiv _)
  intro x
  change (vertex X 0 x = vertex X 1 x ∧ vertex X 1 x ≠ vertex X 2 x) ↔
    (vertex Y 0 (e₂ x) = vertex Y 1 (e₂ x) ∧ vertex Y 1 (e₂ x) ≠ vertex Y 2 (e₂ x))
  rw [← commute 0, ← commute 1, ← commute 2]
  simp [Equiv.apply_eq_iff_eq]

instance (n : SimplexCategory) (f : Fin (n.len + 1) → Fin 2) :
    Decidable (Monotone f) :=
  inferInstanceAs (Decidable (∀ a b, a ≤ b → f a ≤ f b))

def intervalEquiv (n : SimplexCategory) :
    (n ⟶ ⦋1⦌) ≃ {f : Fin (n.len + 1) → Fin 2 // Monotone f} where
  toFun t := ⟨t.toOrderHom, t.toOrderHom.monotone⟩
  invFun f := SimplexCategory.Hom.mk ⟨f.val, f.property⟩
  left_inv t := by
    apply SimplexCategory.Hom.ext
    ext i
    rfl
  right_inv f := rfl

instance (n : SimplexCategory) : Fintype (n ⟶ ⦋1⦌) :=
  Fintype.ofEquiv _ (intervalEquiv n).symm

abbrev point : SSet.{u} := (Functor.const _).obj (PUnit.{u + 1} : Type u)

instance (n : SimplexCategoryᵒᵖ) : Fintype (point.obj n) :=
  inferInstanceAs (Fintype PUnit)

instance (n : SimplexCategoryᵒᵖ) : DecidableEq (point.obj n) :=
  inferInstanceAs (DecidableEq PUnit)

instance (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    [Fintype (A.obj n)] [Fintype (B.obj n)] : Fintype ((joinObj A B).obj n) :=
  inferInstanceAs (Fintype (Cell A B n))

instance (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    [DecidableEq (A.obj n)] [DecidableEq (B.obj n)] : DecidableEq ((joinObj A B).obj n) :=
  inferInstanceAs (DecidableEq (Cell A B n))

instance (X : SSet.{u}) [DecidableEq (X.obj (degree 0))]
    (x : X.obj (degree 2)) : Decidable (repeatedFirst X x) :=
  inferInstanceAs (Decidable (vertex X 0 x = vertex X 1 x ∧ vertex X 1 x ≠ vertex X 2 x))

abbrev leftWitness : SSet.{u} := joinObj (joinObj point point) point
abbrev rightWitness : SSet.{u} := joinObj point (joinObj point point)

set_option maxHeartbeats 1000000 in
theorem left_count : Nat.card (Selected leftWitness.{u}) = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

set_option maxHeartbeats 1000000 in
theorem right_count : Nat.card (Selected rightWitness.{u}) = 5 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem noAssociator : IsEmpty (leftAssoc.{u} ≅ rightAssoc.{u}) := by
  constructor
  intro e
  have component : leftWitness.{u} ≅ rightWitness.{u} := Iso.app e (point, point, point)
  have h := card_invariant component
  rw [left_count, right_count] at h
  exact (by decide : (4 : ℕ) ≠ 5) h

end OMA.P_mo_414669

theorem OMA.solution : type_of% @OMA.S_mo_414669.main := by
  exact OMA.P_mo_414669.noAssociator
