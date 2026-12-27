import Mathlib

/-!
# Localization at the left edge of a coherent left horn inclusion (MO 313279)

Source: https://mathoverflow.net/questions/313279

For `n > 1`, let `Λ[n, 0] ↪ Δ[n]` be the left horn inclusion, let `C(Λ[n, 0]) → C(Δ[n])`
be the induced map of rigidifications (left adjoint to Mathlib's `SimplicialNerve`), and
let `PLam → PDelta` be the induced map on pushouts along `[1]_{Δ^0} = C(Δ[1]) → I`, where
`I` is the simplicial category with two objects and every Hom-object equal to `Δ[0]`.
We state existence of the rigidification and pushouts, the exact description of every
pairwise Hom space and map, and that `PLam → PDelta` is a Dwyer–Kan equivalence
(bijective on objects, simplicial homotopy equivalence and `π₀`-bijection on every
pairwise Hom space).
-/

namespace OMA.S_mo_313279

open CategoryTheory Simplicial MonoidalCategory Opposite

/-- The rigidification `C(Δ^n)` of the standard `n`-simplex, using Mathlib's
`SimplicialThickening`. -/
abbrev CDelta (n : ℕ) : Type :=
  SimplicialThickening (ULift.{0} (Fin (n + 1)))

/-- Postcomposition map on `SimplicialNerve` induced by an enriched functor of small
simplicial categories. -/
def simplicialNerveMap
    {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := TypeCat.ofHom fun G => G.comp SSet.{0} F
  naturality _ _ _ :=
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ =>
      EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun _ _ =>
        (Category.comp_id _).trans (Category.assoc _ _ _)))

/-- Universal property of the rigidification `C(X)` of a simplicial set `X` as the
left adjoint to `SimplicialNerve`. -/
def IsRigidification
    (X : SSet.{0}) (C : Type) [Category.{0} C] [SimplicialCategory C]
    (η : X ⟶ SimplicialNerve C) : Prop :=
  ∀ (E : Type) [Category.{0} E] [SimplicialCategory E],
    Function.Bijective (fun F : EnrichedFunctor SSet.{0} C E => η ≫ simplicialNerveMap F)

/-- Canonical unit map `Δ[n] ⟶ SimplicialNerve (CDelta n)`. -/
noncomputable def etaDelta (n : ℕ) : (Δ[n] : SSet.{0}) ⟶ SimplicialNerve (CDelta n) :=
  SSet.yonedaEquiv.symm (EnrichedFunctor.id SSet.{0} (CDelta n))

/-- The unique `m`-simplex of `Δ[0]`. -/
def pt0 (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{0}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)

/-- Every `m`-simplex of `Δ[0]` is unique. -/
instance (m : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{0}).obj m) where
  allEq x y :=
    SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _
          (funext fun i =>
            Fin.ext ((Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv x).toOrderHom i).isLt).trans
              (Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv y).toOrderHom i).isLt).symm))))

/-- Unique morphism from any simplicial set to `Δ[0]`. -/
def toPt0 (X : SSet.{0}) : X ⟶ (Δ[0] : SSet.{0}) where
  app m := TypeCat.ofHom fun _ => pt0 m
  naturality _ _ _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => Subsingleton.elim _ _))

/-- The simplicial category `I` with two objects and every Hom-object equal to `Δ[0]`. -/
inductive WalkIso where
  | obj0
  | obj1

instance : Category.{0} WalkIso where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : EnrichedCategory SSet.{0} WalkIso where
  Hom _ _ := (Δ[0] : SSet.{0})
  id _ := toPt0 (𝟙_ SSet.{0})
  comp _ _ _ := toPt0 ((Δ[0] : SSet.{0}) ⊗ (Δ[0] : SSet.{0}))
  id_comp _ _ :=
    NatTrans.ext (funext fun _ =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => Subsingleton.elim _ _)))
  comp_id _ _ :=
    NatTrans.ext (funext fun _ =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => Subsingleton.elim _ _)))
  assoc _ _ _ _ :=
    NatTrans.ext (funext fun _ =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => Subsingleton.elim _ _)))

instance : SimplicialCategory WalkIso where
  homEquiv :=
    { toFun := fun _ => toPt0 (𝟙_ SSet.{0})
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ =>
        NatTrans.ext (funext fun _ =>
          TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => Subsingleton.elim _ _))) }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ :=
    NatTrans.ext (funext fun m =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ =>
        @Subsingleton.elim ((Δ[0] : SSet.{0}).obj m) _ _ _)))

/-- The canonical simplicial functor `[1]_{Δ^0} = C(Δ^1) ⟶ I`. -/
def arrowToIso : EnrichedFunctor SSet.{0} (CDelta 1) WalkIso where
  obj x := if x.as.down = 0 then .obj0 else .obj1
  map x y := toPt0 (x ⟶[SSet.{0}] y)
  map_id _ :=
    NatTrans.ext (funext fun m =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ =>
        @Subsingleton.elim ((Δ[0] : SSet.{0}).obj m) _ _ _)))
  map_comp _ _ _ :=
    NatTrans.ext (funext fun m =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ =>
        @Subsingleton.elim ((Δ[0] : SSet.{0}).obj m) _ _ _)))

/-- Order-preserving inclusion `{0, 1} ↪ {0, ..., n}` for `1 < n`. -/
def edge01OrderHom (n : ℕ) (hn : 1 < n) : Fin 2 →o Fin (n + 1) where
  toFun i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hn (Nat.le_succ n))⟩
  monotone' _ _ h := h

/-- The edge `{0, 1} ⊆ Λ[n, 0]` as a morphism `Δ[1] ⟶ Λ[n, 0]` for `1 < n`. -/
def edge01Simplex (n : ℕ) (hn : 1 < n) :
    (Δ[1] : SSet.{0}) ⟶ ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) where
  app m := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (SimplexCategory.Hom.mk (edge01OrderHom n hn))).app m x,
      fun hEq =>
        let two : Fin (n + 1) := ⟨2, Nat.succ_lt_succ hn⟩
        Or.elim (Set.eq_univ_iff_forall.mp hEq two)
          (fun hRange =>
            Exists.elim hRange fun i hi =>
              Nat.not_lt_of_ge (Nat.le_of_eq (congrArg Fin.val hi).symm)
                ((SSet.stdSimplex.objEquiv x).toOrderHom i).isLt)
          (fun hZero => Nat.noConfusion (congrArg Fin.val hZero))⟩
  naturality _ _ _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => Subtype.ext rfl))

/-- The inclusion `[1]_{Δ^0} ⟶ C(Δ^n)` induced by `{0, 1} ⊆ Δ^n`. -/
def edge01Delta (n : ℕ) (hn : 1 < n) :
    EnrichedFunctor SSet.{0} (CDelta 1) (CDelta n) :=
  SimplicialThickening.functor (edge01OrderHom n hn).uliftMap

/-- Universal property of a pushout in small simplicial categories (`SimplicialCategory`). -/
def IsSimplicialPushout
    {A B C P : Type}
    [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} P]
    [SimplicialCategory A] [SimplicialCategory B] [SimplicialCategory C] [SimplicialCategory P]
    (f : EnrichedFunctor SSet.{0} A B) (g : EnrichedFunctor SSet.{0} A C)
    (inl : EnrichedFunctor SSet.{0} B P) (inr : EnrichedFunctor SSet.{0} C P) : Prop :=
  f.comp SSet.{0} inl = g.comp SSet.{0} inr ∧
  ∀ (E : Type) [Category.{0} E] [SimplicialCategory E]
    (u : EnrichedFunctor SSet.{0} B E) (v : EnrichedFunctor SSet.{0} C E),
    f.comp SSet.{0} u = g.comp SSet.{0} v →
    ∃! h : EnrichedFunctor SSet.{0} P E,
      inl.comp SSet.{0} h = u ∧ inr.comp SSet.{0} h = v

/-- The explicit subcomplex `C(Λ^n_0)(0, n) ⊆ C(Δ^n)(0, n) = N(P_{0,n})` omitting chains
whose minimum is contained in `{0, 1, n}` and whose maximum contains `{1, ..., n}`. -/
def hornHom0n (n : ℕ) :
    (SimplicialCategory.sHom
      (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))))
      (SimplicialThickening.mk (ULift.up (Fin.last n)))).Subcomplex where
  obj m := Set.ofPred fun φ =>
    ¬ ((∀ t : Fin (n + 1), 1 ≤ t.val →
          ULift.up t ∈ (φ.obj (Fin.last m.unop.len)).I) ∧
       (∀ t : Fin (n + 1),
          ULift.up t ∈ (φ.obj 0).I → t.val ≤ 1 ∨ t.val = n))
  map α φ hφ hbad :=
    hφ ⟨fun t ht =>
          (φ.map (homOfLE (Fin.le_last (α.unop.toOrderHom (Fin.last _))))).1.1.1 (hbad.1 t ht),
        fun t ht =>
          hbad.2 t ((φ.map (homOfLE (Fin.zero_le (α.unop.toOrderHom 0)))).1.1.1 ht)⟩

/-- Equivalence relation generated by `SSet.Homotopy`. -/
def SimplicialHomotopyRel {X Y : SSet.{0}} : (X ⟶ Y) → (X ⟶ Y) → Prop :=
  Relation.EqvGen fun f g => Nonempty (SSet.Homotopy f g)

/-- `f : X ⟶ Y` is a simplicial homotopy equivalence (two-sided inverse up to finite
zigzags of `SSet.Homotopy`). -/
def IsSimplicialHomotopyEquiv {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X,
    SimplicialHomotopyRel (f ≫ g) (𝟙 X) ∧ SimplicialHomotopyRel (g ≫ f) (𝟙 Y)

/-- Statement of MO 313279: existence of the rigidification `C(Λ^n_0)` and the pushouts
along `[1]_{Δ^0} → I`, complete characterization of the induced map on all pairwise
Hom spaces for `n > 1`, and proof that it is a Dwyer–Kan equivalence (bijective on
objects, simplicial homotopy equivalence and `π₀`-bijection on every pairwise Hom space). -/
theorem main :
    ∀ (n : ℕ) (hn : 1 < n),
      (∃ (CLam : Type) (_ : Category.{0} CLam) (_ : SimplicialCategory CLam)
          (ηLam : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶
            SimplicialNerve CLam)
          (j : EnrichedFunctor SSet.{0} CLam (CDelta n))
          (eLam : EnrichedFunctor SSet.{0} (CDelta 1) CLam)
          (PLam : Type) (_ : Category.{0} PLam) (_ : SimplicialCategory PLam)
          (inlLam : EnrichedFunctor SSet.{0} CLam PLam)
          (inrLam : EnrichedFunctor SSet.{0} WalkIso PLam)
          (PDelta : Type) (_ : Category.{0} PDelta) (_ : SimplicialCategory PDelta)
          (inlDelta : EnrichedFunctor SSet.{0} (CDelta n) PDelta)
          (inrDelta : EnrichedFunctor SSet.{0} WalkIso PDelta),
        IsRigidification ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) CLam ηLam ∧
        ηLam ≫ simplicialNerveMap j = (SSet.horn n 0).ι ≫ etaDelta n ∧
        etaDelta 1 ≫ simplicialNerveMap eLam = edge01Simplex n hn ≫ ηLam ∧
        IsSimplicialPushout eLam arrowToIso inlLam inrLam ∧
        IsSimplicialPushout (edge01Delta n hn) arrowToIso inlDelta inrDelta) ∧
      (∀ (CLam : Type) [Category.{0} CLam] [SimplicialCategory CLam]
          (ηLam : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶
            SimplicialNerve CLam)
          (j : EnrichedFunctor SSet.{0} CLam (CDelta n))
          (eLam : EnrichedFunctor SSet.{0} (CDelta 1) CLam)
          (PLam : Type) [Category.{0} PLam] [SimplicialCategory PLam]
          (inlLam : EnrichedFunctor SSet.{0} CLam PLam)
          (inrLam : EnrichedFunctor SSet.{0} WalkIso PLam)
          (PDelta : Type) [Category.{0} PDelta] [SimplicialCategory PDelta]
          (inlDelta : EnrichedFunctor SSet.{0} (CDelta n) PDelta)
          (inrDelta : EnrichedFunctor SSet.{0} WalkIso PDelta)
          (jTilde : EnrichedFunctor SSet.{0} PLam PDelta),
        IsRigidification ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) CLam ηLam →
        ηLam ≫ simplicialNerveMap j = (SSet.horn n 0).ι ≫ etaDelta n →
        etaDelta 1 ≫ simplicialNerveMap eLam = edge01Simplex n hn ≫ ηLam →
        IsSimplicialPushout eLam arrowToIso inlLam inrLam →
        IsSimplicialPushout (edge01Delta n hn) arrowToIso inlDelta inrDelta →
        inlLam.comp SSet.{0} jTilde = j.comp SSet.{0} inlDelta →
        inrLam.comp SSet.{0} jTilde = inrDelta →
        Function.Bijective j.obj ∧
        Function.Bijective inlLam.obj ∧
        Function.Bijective inlDelta.obj ∧
        Function.Bijective jTilde.obj ∧
        (∀ x y : PLam,
          IsSimplicialHomotopyEquiv (jTilde.map x y) ∧
          Function.Bijective (SSet.mapπ₀ (jTilde.map x y))) ∧
        (∀ x y : CLam,
          let a : Fin (n + 1) := (j.obj x).as.down
          let b : Fin (n + 1) := (j.obj y).as.down
          let p : PLam := inlLam.obj x
          let q : PLam := inlLam.obj y
          (a.val ≤ 1 ∧ b.val ≤ 1 →
            Nonempty (SimplicialCategory.sHom p q ≅ (Δ[0] : SSet.{0})) ∧
            Nonempty (SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅ (Δ[0] : SSet.{0})) ∧
            IsIso (jTilde.map p q)) ∧
          (2 ≤ a.val ∧ b.val ≤ 1 →
            (∀ m, IsEmpty ((SimplicialCategory.sHom p q).obj m)) ∧
            (∀ m, IsEmpty ((SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q)).obj m)) ∧
            IsIso (jTilde.map p q)) ∧
          (2 ≤ a.val ∧ 2 ≤ b.val →
            Nonempty (SimplicialCategory.sHom p q ≅
              SimplicialCategory.sHom (j.obj x) (j.obj y)) ∧
            Nonempty (SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅
              SimplicialCategory.sHom (j.obj x) (j.obj y)) ∧
            IsIso (jTilde.map p q)) ∧
          (a.val ≤ 1 ∧ 2 ≤ b.val ∧ b.val < n →
            Nonempty (SimplicialCategory.sHom p q ≅
              SimplicialCategory.sHom
                (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1)))) (j.obj y)) ∧
            Nonempty (SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅
              SimplicialCategory.sHom
                (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1)))) (j.obj y)) ∧
            IsIso (jTilde.map p q)) ∧
          (a.val ≤ 1 ∧ b.val = n →
            ∃ (eL : SimplicialCategory.sHom p q ≅ ((hornHom0n n : SSet.{0})))
              (eD : SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅
                SimplicialCategory.sHom
                  (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))))
                  (SimplicialThickening.mk (ULift.up (Fin.last n)))),
              eL.inv ≫ jTilde.map p q ≫ eD.hom = (hornHom0n n).ι))) := by
  sorry

end OMA.S_mo_313279
