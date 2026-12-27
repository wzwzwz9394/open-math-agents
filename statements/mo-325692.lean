import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Homotopy.HomotopyGroup

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped Topology unitInterval

namespace OMA.S_mo_325692

/-!
# MathOverflow 325692: Gamma-sets vs Gamma-spaces

Following Segal (1974) and Bousfield-Friedlander (1978, Sections 3-5), a Gamma-space is a
functor `X : GammaOp ⥤ PointedSSet` from the opposite `Γᵒᵖ` of Segal's category (finite pointed
sets and basepoint-preserving maps) to pointed simplicial sets `sSet_*` sending the one-point
set `0⁺` to a one-point simplicial set. Applying the vertices functor `K ↦ K([0])` levelwise in
`Γᵒᵖ` yields a discrete Gamma-space (Gamma-set) `X₀` and a natural morphism `X₀ ⟶ X`.

In the Bousfield-Friedlander stable model structure on Gamma-spaces, cofibrations are the
Bousfield-Friedlander (generalized Reedy) cofibrations, weak equivalences are the stable weak
equivalences (inducing bijections on all stable homotopy groups of the associated spectrum
`n ↦ X(S^n)`), and fibrant objects are the Gamma-spaces `X` such that `X ⟶ *` has the right
lifting property with respect to all stably acyclic cofibrations.

Question: Given a Gamma-space `X` fibrant in the Bousfield-Friedlander model structure, is
the natural morphism `X₀ ⟶ X` a stable weak equivalence?
-/

/-- The opposite `Γᵒᵖ` of Segal's category: finite pointed sets in universe `0`. -/
structure GammaOp where
  carrier : Type
  fintype : Fintype carrier
  basepoint : carrier

instance instFintypeGammaOp (S : GammaOp) : Fintype S.carrier := S.fintype

/-- Basepoint-preserving maps of finite pointed sets. -/
instance instCategoryGammaOp : Category GammaOp where
  Hom S T := { f : S.carrier → T.carrier // f S.basepoint = T.basepoint }
  id _ := ⟨id, rfl⟩
  comp f g := ⟨g.1 ∘ f.1, (congrArg g.1 f.2).trans g.2⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- The zero object `0⁺` (one-point set) of `Γᵒᵖ`. -/
def zeroGammaOp : GammaOp where
  carrier := PUnit
  fintype := inferInstance
  basepoint := PUnit.unit

/-- The category `sSet_*` of pointed simplicial sets in universe `0`. -/
structure PointedSSet where
  carrier : SSet.{0}
  basepoint : carrier _⦋0⦌

/-- Basepoint-preserving morphisms of pointed simplicial sets. -/
instance instCategoryPointedSSet : Category PointedSSet where
  Hom K L := { f : K.carrier ⟶ L.carrier // f.app (op ⦋0⦌) K.basepoint = L.basepoint }
  id _ := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, (congrArg (g.1.app (op ⦋0⦌)) f.2).trans g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The degenerate basepoint simplex of `K : PointedSSet` in simplicial degree `k`. -/
abbrev PointedSSet.ptSimplex (K : PointedSSet) (k : SimplexCategoryᵒᵖ) : K.carrier.obj k :=
  K.carrier.map (SimplexCategory.const (unop k) ⦋0⦌ 0).op K.basepoint

/-- The basepoint of the geometric realization `|K.carrier|` of `K : PointedSSet`. -/
noncomputable def PointedSSet.realizedBasepoint (K : PointedSSet) : |K.carrier| :=
  SSet.toTop.map (SSet.const K.basepoint : (Δ[0] : SSet.{0}) ⟶ K.carrier) default

/-- A Gamma-space (Bousfield-Friedlander 1978, Section 3.1): a functor `GammaOp ⥤ PointedSSet`
sending `0⁺` to a one-point simplicial set. -/
structure GammaSpace where
  toFunctor : GammaOp ⥤ PointedSSet
  reduced : ∀ k : SimplexCategoryᵒᵖ, Subsingleton ((toFunctor.obj zeroGammaOp).carrier.obj k)

/-- Morphisms of Gamma-spaces are natural transformations. -/
instance instCategoryGammaSpace : Category GammaSpace where
  Hom X Y := X.toFunctor ⟶ Y.toFunctor
  id X := 𝟙 X.toFunctor
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- A pointed set `(A, a₀)` viewed as a discrete (constant) pointed simplicial set. -/
abbrev discretePointedSSet (A : Type) (a₀ : A) : PointedSSet where
  carrier := (Functor.const SimplexCategoryᵒᵖ).obj A
  basepoint := a₀

/-- The discrete Gamma-space (Gamma-set) `X₀` obtained by applying the vertices functor
`K ↦ K([0])` levelwise in `Γᵒᵖ`. -/
abbrev verticesGammaSpace (X : GammaSpace) : GammaSpace where
  toFunctor :=
    { obj := fun S =>
        discretePointedSSet ((X.toFunctor.obj S).carrier _⦋0⦌) (X.toFunctor.obj S).basepoint
      map := fun u =>
        ⟨(Functor.const SimplexCategoryᵒᵖ).map ((X.toFunctor.map u).1.app (op ⦋0⦌)),
          (X.toFunctor.map u).2⟩
      map_id := fun S => Subtype.ext (NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ (fun x =>
          ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) (op ⦋0⦌))
            (X.toFunctor.map_id S)) x)))
      map_comp := fun u v => Subtype.ext (NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ (fun x =>
          ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) (op ⦋0⦌))
            (X.toFunctor.map_comp u v)) x))) }
  reduced := fun _ => X.reduced (op ⦋0⦌)

/-- The canonical natural morphism `X₀ ⟶ X` of Gamma-spaces. -/
def verticesInclusion (X : GammaSpace) : verticesGammaSpace X ⟶ X where
  app S :=
    ⟨{ app := fun k => TypeCat.ofHom (fun x : (X.toFunctor.obj S).carrier _⦋0⦌ =>
         ((X.toFunctor.obj S).carrier.map (SimplexCategory.const (unop k) ⦋0⦌ 0).op x :
           (X.toFunctor.obj S).carrier.obj k))
       naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ (fun x =>
         (congrArg (fun φ : unop l ⟶ ⦋0⦌ => (X.toFunctor.obj S).carrier.map φ.op x)
           (Subsingleton.elim (SimplexCategory.const (unop l) ⦋0⦌ 0)
             (θ.unop ≫ SimplexCategory.const (unop k) ⦋0⦌ 0))).trans
           (Functor.map_comp_apply (X.toFunctor.obj S).carrier
             (SimplexCategory.const (unop k) ⦋0⦌ 0).op θ x)) },
     (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (X.toFunctor.obj S).carrier.map φ.op
       (X.toFunctor.obj S).basepoint) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
       (Functor.map_id_apply (X.toFunctor.obj S).carrier (op ⦋0⦌) (X.toFunctor.obj S).basepoint)⟩
  naturality {_ _} u := Subtype.ext (NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ (fun x =>
      (ConcreteCategory.congr_hom ((X.toFunctor.map u).1.naturality
        (SimplexCategory.const (unop k) ⦋0⦌ 0).op) x).symm)))

/-- Non-basepoint `p`-simplices of the standard simplicial circle `S¹ = Δ[1] / ∂Δ[1]`:
surjective monotone maps `⦋p⦌ ⟶ ⦋1⦌`. -/
abbrev CircleCell (p : ℕ) : Type :=
  { α : ⦋p⦌ ⟶ ⦋1⦌ // α.toOrderHom 0 = 0 ∧ α.toOrderHom (Fin.last p) = 1 }

instance instFintypeCircleCell (p : ℕ) : Fintype (CircleCell p) :=
  Fintype.ofEquiv { f : Fin (p + 1) → Fin 2 //
      Monotone f ∧ f 0 = 0 ∧ f (Fin.last p) = 1 }
    { toFun := fun g => ⟨SimplexCategory.Hom.mk ⟨g.1, g.2.1⟩, g.2.2⟩
      invFun := fun α => ⟨α.1.toOrderHom, α.1.toOrderHom.monotone, α.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) }

/-- Predicate that `α : ⦋p⦌ ⟶ ⦋1⦌` defines a non-basepoint cell of `S¹ = Δ[1] / ∂Δ[1]`. -/
def IsCircleCell {p : ℕ} (α : ⦋p⦌ ⟶ ⦋1⦌) : Prop :=
  α.toOrderHom 0 = 0 ∧ α.toOrderHom (Fin.last p) = 1

instance instDecidableIsCircleCell {p : ℕ} (α : ⦋p⦌ ⟶ ⦋1⦌) : Decidable (IsCircleCell α) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Action of `θ : ⦋q⦌ ⟶ ⦋p⦌` on `Option (Fin n → CircleCell p)`, the `p`-simplices of the
simplicial `n`-sphere `S^n = (S¹)^{∧ n}`. -/
abbrev sphereStep (n : ℕ) {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌)
    (o : Option (Fin n → CircleCell p)) : Option (Fin n → CircleCell q) :=
  match o with
  | none => none
  | some v =>
    if h : ∀ a : Fin n, IsCircleCell (θ ≫ (v a).1) then
      some (fun a => ⟨θ ≫ (v a).1, h a⟩)
    else none

/-- The simplicial `n`-sphere `S^n = (Δ[1] / ∂Δ[1])^{∧ n} : SimplexCategoryᵒᵖ ⥤ GammaOp`
(with `S^0 = 1⁺`). -/
abbrev sphereFunctor (n : ℕ) : SimplexCategoryᵒᵖ ⥤ GammaOp where
  obj k := { carrier := Option (Fin n → CircleCell k.unop.len)
             fintype := inferInstance
             basepoint := none }
  map θ := ⟨sphereStep n θ.unop, rfl⟩
  map_id _ := Subtype.ext (funext fun o => match o with
    | none => rfl
    | some v =>
      (dif_pos (fun a => (v a).2)).trans
        (congrArg some (funext fun a => Subtype.ext (Category.id_comp (v a).1))))
  map_comp θ₁ θ₂ := Subtype.ext (funext fun o => match o with
    | none => rfl
    | some v =>
      dite (∀ a : Fin n, IsCircleCell (θ₁.unop ≫ (v a).1))
        (fun h₁ =>
          have hrhs : sphereStep n θ₂.unop (sphereStep n θ₁.unop (some v)) =
              sphereStep n θ₂.unop (some fun a => ⟨θ₁.unop ≫ (v a).1, h₁ a⟩) :=
            congrArg (sphereStep n θ₂.unop) (dif_pos h₁)
          dite (∀ a : Fin n, IsCircleCell ((θ₂.unop ≫ θ₁.unop) ≫ (v a).1))
            (fun h₁₂ => (dif_pos h₁₂).trans (hrhs.trans (dif_pos h₁₂)).symm)
            (fun h₁₂ => (dif_neg h₁₂).trans (hrhs.trans (dif_neg h₁₂)).symm))
        (fun h₁ =>
          have h₁₂ : ¬ ∀ a : Fin n, IsCircleCell ((θ₂.unop ≫ θ₁.unop) ≫ (v a).1) :=
            fun hall => h₁ fun a =>
              ⟨Fin.le_zero_iff.mp (le_trans ((v a).1.toOrderHom.monotone
                 (θ₁.unop.toOrderHom.monotone (Fin.zero_le _))) (le_of_eq (hall a).1)),
               le_antisymm (Fin.le_last _) (le_trans (le_of_eq (hall a).2.symm)
                 ((v a).1.toOrderHom.monotone
                   (θ₁.unop.toOrderHom.monotone (Fin.le_last _))))⟩
          have hrhs : sphereStep n θ₂.unop (sphereStep n θ₁.unop (some v)) = none :=
            congrArg (sphereStep n θ₂.unop)
              (show sphereStep n θ₁.unop (some v) = none from dif_neg h₁)
          (dif_neg h₁₂).trans hrhs.symm))

/-- Evaluation `X(S^n)` of a Gamma-space `X` on the simplicial `n`-sphere `S^n` (the `n`-th
space of the Bousfield-Friedlander spectrum, Section 4.1): diagonal of `([p], [q]) ↦ X(S^n_p)_q`. -/
abbrev evalSphere (X : GammaSpace) (n : ℕ) : PointedSSet where
  carrier :=
    { obj := fun k => (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.obj k
      map := fun {k l} θ => TypeCat.ofHom fun x =>
        (X.toFunctor.map ((sphereFunctor n).map θ)).1.app l
          ((X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map θ x)
      map_id := fun k => ConcreteCategory.hom_ext _ _ (fun x =>
        (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) k)
          ((congrArg X.toFunctor.map ((sphereFunctor n).map_id k)).trans
            (X.toFunctor.map_id _))) _).trans
          (Functor.map_id_apply (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier k x))
      map_comp := fun {k _ m} θ₁ θ₂ => ConcreteCategory.hom_ext _ _ (fun x =>
        (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) m)
          ((congrArg X.toFunctor.map ((sphereFunctor n).map_comp θ₁ θ₂)).trans
            (X.toFunctor.map_comp _ _))) _).trans
          (congrArg ((X.toFunctor.map ((sphereFunctor n).map θ₂)).1.app m)
            ((congrArg ((X.toFunctor.map ((sphereFunctor n).map θ₁)).1.app m)
              (Functor.map_comp_apply
                (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier θ₁ θ₂ x)).trans
              (ConcreteCategory.congr_hom
                ((X.toFunctor.map ((sphereFunctor n).map θ₁)).1.naturality θ₂)
                ((X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map θ₁ x))))) }
  basepoint := (X.toFunctor.obj ((sphereFunctor n).obj (op ⦋0⦌))).basepoint

/-- Functorial action `X(S^n) ⟶ Y(S^n)` of a morphism `f : X ⟶ Y` of Gamma-spaces. -/
abbrev evalSphereMap {X Y : GammaSpace} (f : X ⟶ Y) (n : ℕ) : evalSphere X n ⟶ evalSphere Y n :=
  ⟨{ app := fun k => ((f.app ((sphereFunctor n).obj k)).1.app k :
       (evalSphere X n).carrier.obj k ⟶ (evalSphere Y n).carrier.obj k)
     naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ (fun x =>
       (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) l)
         (f.naturality ((sphereFunctor n).map θ))) _).trans
         (congrArg ((Y.toFunctor.map ((sphereFunctor n).map θ)).1.app l)
           (ConcreteCategory.congr_hom
             ((f.app ((sphereFunctor n).obj k)).1.naturality θ) x))) },
   (f.app ((sphereFunctor n).obj (op ⦋0⦌))).2⟩

/-- Slice embedding `S^n_p ⟶ S^{n+1}_p` indexed by a non-basepoint cell `α` of `S¹_p`. -/
def sphereSlice (n : ℕ) (k : SimplexCategoryᵒᵖ) (α : CircleCell k.unop.len) :
    (sphereFunctor n).obj k ⟶ (sphereFunctor (n + 1)).obj k :=
  ⟨fun (o : Option (Fin n → CircleCell k.unop.len)) =>
    (Option.map (fun v : Fin n → CircleCell k.unop.len =>
      (Fin.cons (α := fun _ => CircleCell k.unop.len) α v :
        Fin (n + 1) → CircleCell k.unop.len)) o :
      ((sphereFunctor (n + 1)).obj k).carrier),
   rfl⟩

/-- The simplicial spectrum structure morphism `Δ[1] ⊗ X(S^n) ⟶ X(S^{n+1})`, composing the
quotient `Δ[1] ↠ Δ[1] / ∂Δ[1] = S¹` with the Bousfield-Friedlander assembly morphism
`S¹ ∧ X(S^n) ⟶ X(S^{n+1})` (Section 4.1). -/
abbrev spectrumBondSSet (X : GammaSpace) (n : ℕ) :
    (Δ[1] ⊗ (evalSphere X n).carrier : SSet.{0}) ⟶ (evalSphere X (n + 1)).carrier where
  app k := TypeCat.ofHom fun (pair : (Δ[1] : SSet.{0}).obj k ×
      (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.obj k) =>
    (let α : ⦋k.unop.len⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv pair.1
     if h : IsCircleCell α then
       (X.toFunctor.map (sphereSlice n k ⟨α, h⟩)).1.app k pair.2
     else
       (X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).ptSimplex k :
     (evalSphere X (n + 1)).carrier.obj k)
  naturality {k l} θ := ConcreteCategory.hom_ext _ _ (fun
      (pair : (Δ[1] : SSet.{0}).obj k ×
        (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.obj k) =>
    let α : ⦋k.unop.len⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv pair.1
    let α' : ⦋l.unop.len⦌ ⟶ ⦋1⦌ := θ.unop ≫ α
    let y := (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map θ pair.2
    have hptNat : ∀ {S T : GammaOp} (u : S ⟶ T),
        (X.toFunctor.map u).1.app l ((X.toFunctor.obj S).ptSimplex l) =
          (X.toFunctor.obj T).ptSimplex l := fun {S T} u =>
      (ConcreteCategory.congr_hom ((X.toFunctor.map u).1.naturality
        (SimplexCategory.const l.unop ⦋0⦌ 0).op) (X.toFunctor.obj S).basepoint).trans
        (congrArg ((X.toFunctor.obj T).carrier.map (SimplexCategory.const l.unop ⦋0⦌ 0).op)
          (X.toFunctor.map u).2)
    let lhs0 : (evalSphere X (n + 1)).carrier.obj l :=
      if h' : IsCircleCell α' then
        (X.toFunctor.map (sphereSlice n l ⟨α', h'⟩)).1.app l
          ((X.toFunctor.map ((sphereFunctor n).map θ)).1.app l y)
      else (X.toFunctor.obj ((sphereFunctor (n + 1)).obj l)).ptSimplex l
    let mid0 : (evalSphere X (n + 1)).carrier.obj k :=
      if hc : IsCircleCell α then
        (X.toFunctor.map (sphereSlice n k ⟨α, hc⟩)).1.app k pair.2
      else (X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).ptSimplex k
    have hnat : lhs0 = (X.toFunctor.map ((sphereFunctor (n + 1)).map θ)).1.app l
        ((X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier.map θ mid0) :=
    dite (IsCircleCell α)
      (fun h =>
        dite (IsCircleCell α')
          (fun h' =>
            have hcomm : sphereSlice n k ⟨α, h⟩ ≫ (sphereFunctor (n + 1)).map θ =
                (sphereFunctor n).map θ ≫ sphereSlice n l ⟨α', h'⟩ :=
              Subtype.ext (funext fun o =>
                match (o : Option (Fin n → CircleCell k.unop.len)) with
                | none => rfl
                | some v =>
                  let cv : Fin (n + 1) → CircleCell k.unop.len :=
                    Fin.cons (α := fun _ => CircleCell k.unop.len) ⟨α, h⟩ v
                  let cadd : (Fin n → CircleCell l.unop.len) →
                      Fin (n + 1) → CircleCell l.unop.len :=
                    Fin.cons (α := fun _ => CircleCell l.unop.len) ⟨α', h'⟩
                  dite (∀ a : Fin n, IsCircleCell (θ.unop ≫ (v a).1))
                    (fun hv =>
                      have hcv : ∀ i : Fin (n + 1), IsCircleCell (θ.unop ≫ (cv i).1) :=
                        Fin.cases h' hv
                      (show sphereStep (n + 1) θ.unop (some cv) =
                          Option.map cadd (sphereStep n θ.unop (some v)) from
                        (dif_pos hcv).trans
                          ((congrArg some (funext fun i => Fin.cases (motive := fun i =>
                            (⟨θ.unop ≫ (cv i).1, hcv i⟩ : CircleCell l.unop.len) =
                              cadd (fun a => ⟨θ.unop ≫ (v a).1, hv a⟩) i)
                            rfl (fun _ => rfl) i)).trans
                            (congrArg (Option.map cadd)
                              (show sphereStep n θ.unop (some v) = _ from dif_pos hv)).symm)))
                    (fun hv =>
                      have hncv : ¬ ∀ i : Fin (n + 1), IsCircleCell (θ.unop ≫ (cv i).1) :=
                        fun hall => hv fun a => hall a.succ
                      (show sphereStep (n + 1) θ.unop (some cv) =
                          Option.map cadd (sphereStep n θ.unop (some v)) from
                        (dif_neg hncv).trans
                          (congrArg (Option.map cadd)
                            (show sphereStep n θ.unop (some v) = none from dif_neg hv)).symm)))
            (show lhs0 = _ from dif_pos h').trans
              ((ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) l)
                ((X.toFunctor.map_comp _ _).symm.trans
                  ((congrArg X.toFunctor.map hcomm.symm).trans
                    (X.toFunctor.map_comp _ _)))) y).trans
                (congrArg ((X.toFunctor.map ((sphereFunctor (n + 1)).map θ)).1.app l)
                  ((ConcreteCategory.congr_hom
                    ((X.toFunctor.map (sphereSlice n k ⟨α, h⟩)).1.naturality θ)
                    pair.2).trans
                    (congrArg ((X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier.map θ)
                      (show mid0 = _ from dif_pos h).symm)))))
          (fun h' =>
            let z1 : (sphereFunctor n).obj k ⟶ zeroGammaOp := ⟨fun _ => PUnit.unit, rfl⟩
            let z2 : zeroGammaOp ⟶ (sphereFunctor (n + 1)).obj l :=
              ⟨fun _ => (none : Option (Fin (n + 1) → CircleCell l.unop.len)), rfl⟩
            have hzero : sphereSlice n k ⟨α, h⟩ ≫ (sphereFunctor (n + 1)).map θ = z1 ≫ z2 :=
              Subtype.ext (funext fun o =>
                match (o : Option (Fin n → CircleCell k.unop.len)) with
                | none => rfl
                | some v =>
                  let cv : Fin (n + 1) → CircleCell k.unop.len :=
                    Fin.cons (α := fun _ => CircleCell k.unop.len) ⟨α, h⟩ v
                  (show sphereStep (n + 1) θ.unop (some cv) = none from
                    dif_neg fun (hall : ∀ i : Fin (n + 1), IsCircleCell (θ.unop ≫ (cv i).1)) =>
                      h' (hall 0)))
            have hkill : (X.toFunctor.map (z1 ≫ z2)).1.app l y =
                (X.toFunctor.obj ((sphereFunctor (n + 1)).obj l)).ptSimplex l :=
              (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) l)
                (X.toFunctor.map_comp z1 z2)) y).trans
                ((congrArg ((X.toFunctor.map z2).1.app l)
                  (@Subsingleton.elim _ (X.reduced l) _
                    ((X.toFunctor.obj zeroGammaOp).ptSimplex l))).trans (hptNat z2))
            (show lhs0 = _ from dif_neg h').trans
              (hkill.symm.trans ((ConcreteCategory.congr_hom
                (congrArg (fun t => NatTrans.app (Subtype.val t) l)
                ((congrArg X.toFunctor.map hzero.symm).trans
                  (X.toFunctor.map_comp _ _))) y).trans
                (congrArg ((X.toFunctor.map ((sphereFunctor (n + 1)).map θ)).1.app l)
                  ((ConcreteCategory.congr_hom
                    ((X.toFunctor.map (sphereSlice n k ⟨α, h⟩)).1.naturality θ)
                    pair.2).trans
                    (congrArg ((X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier.map θ)
                      (show mid0 = _ from dif_pos h).symm)))))))
      (fun h =>
        have h' : ¬ IsCircleCell α' := fun hh => h
          ⟨Fin.le_zero_iff.mp (le_trans (α.toOrderHom.monotone (Fin.zero_le _))
             (le_of_eq hh.1)),
           le_antisymm (Fin.le_last _) (le_trans (le_of_eq hh.2.symm)
             (α.toOrderHom.monotone (Fin.le_last _)))⟩
        (show lhs0 = _ from dif_neg h').trans
          ((congrArg ((X.toFunctor.map ((sphereFunctor (n + 1)).map θ)).1.app l)
            ((congrArg ((X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier.map θ)
              (show mid0 = _ from dif_neg h)).trans
              (Functor.map_comp_apply (X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier
                (SimplexCategory.const (unop k) ⦋0⦌ 0).op θ _).symm)).trans (hptNat _)).symm)
    hnat)

/-- Pushforward of a generalized `m`-loop along a pointed simplicial morphism. -/
noncomputable def mapGenLoop (m : ℕ) {K L : PointedSSet} (g : K ⟶ L)
    (γ : GenLoop (Fin m) |K.carrier| K.realizedBasepoint) :
    GenLoop (Fin m) |L.carrier| L.realizedBasepoint :=
  ⟨(SSet.toTop.map g.1).hom.comp γ.1, fun u hu =>
    (congrArg (SSet.toTop.map g.1) (γ.2 u hu)).trans
      ((ConcreteCategory.congr_hom (SSet.toTop.map_comp
        (SSet.const K.basepoint : (Δ[0] : SSet.{0}) ⟶ K.carrier) g.1).symm default).trans
        (congrArg (fun h : (Δ[0] : SSet.{0}) ⟶ L.carrier => SSet.toTop.map h default)
          ((SSet.const_comp K.basepoint g.1).trans (congrArg SSet.const g.2))))⟩

/-- Induced map on homotopy groups `π_m(|K|, *) → π_m(|L|, *)` of a pointed simplicial map. -/
noncomputable def pointedPiMap (m : ℕ) {K L : PointedSSet} (g : K ⟶ L) :
    π_ m |K.carrier| K.realizedBasepoint → π_ m |L.carrier| L.realizedBasepoint :=
  Quotient.map' (mapGenLoop m g)
    (fun _ _ h => Nonempty.map (fun H => H.compContinuousMap (SSet.toTop.map g.1).hom) h)

/-- The suspension bonding relation `Σ_* α = β` from `π_m(|X(S^n)|, *)` to
`π_{m+1}(|X(S^{n+1})|, *)` induced by `spectrumBondSSet X n : Δ[1] ⊗ X(S^n) ⟶ X(S^{n+1})`
via the product homeomorphism `|Δ[1] ⊗ X(S^n)| ≃ₜ |Δ[1]| × |X(S^n)|`. -/
def SuspStep (X : GammaSpace) (n m : ℕ)
    (α : π_ m |(evalSphere X n).carrier| (evalSphere X n).realizedBasepoint)
    (β : π_ (m + 1) |(evalSphere X (n + 1)).carrier|
      (evalSphere X (n + 1)).realizedBasepoint) : Prop :=
  ∃ (γ : GenLoop (Fin m) |(evalSphere X n).carrier| (evalSphere X n).realizedBasepoint)
    (lift : C(unitInterval × (Fin m → unitInterval),
      |(Δ[1] ⊗ (evalSphere X n).carrier : SSet.{0})|))
    (hbd : ∀ u ∈ Cube.boundary (Fin (m + 1)),
      SSet.toTop.map (spectrumBondSSet X n) (lift (u 0, Fin.tail u)) =
        (evalSphere X (n + 1)).realizedBasepoint),
    ⟦γ⟧ = α ∧
    (∀ (t : unitInterval) (s : Fin m → unitInterval),
      SSet.toTop.map (CartesianMonoidalCategory.fst _ _) (lift (t, s)) =
        SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t) ∧
      SSet.toTop.map (CartesianMonoidalCategory.snd _ _) (lift (t, s)) = γ s) ∧
    (⟦(⟨(SSet.toTop.map (spectrumBondSSet X n)).hom.comp
        (lift.comp ⟨fun u : Fin (m + 1) → unitInterval => (u 0, Fin.tail u),
          (continuous_apply 0).prodMk
            (continuous_pi fun i => continuous_apply i.succ)⟩),
      hbd⟩ : GenLoop (Fin (m + 1)) |(evalSphere X (n + 1)).carrier|
        (evalSphere X (n + 1)).realizedBasepoint)⟧ :
      π_ (m + 1) |(evalSphere X (n + 1)).carrier|
        (evalSphere X (n + 1)).realizedBasepoint) = β

/-- Directed-system elements for the `k`-th stable homotopy group
`π_k^s(X) = colim_n π_{k+n}(|X(S^n)|, *)`, with `n = (-k).toNat + r` and `k + n = k.toNat + r`. -/
abbrev StablePiTerm (k : ℤ) (X : GammaSpace) : Type :=
  Σ r : ℕ,
    π_ (k.toNat + r) |(evalSphere X ((-k).toNat + r)).carrier|
      (evalSphere X ((-k).toNat + r)).realizedBasepoint

/-- Generating relation of the sequential colimit `π_k^s(X)`. -/
inductive StablePiRel (k : ℤ) (X : GammaSpace) :
    StablePiTerm k X → StablePiTerm k X → Prop where
  | step (r : ℕ)
      (α : π_ (k.toNat + r) |(evalSphere X ((-k).toNat + r)).carrier|
        (evalSphere X ((-k).toNat + r)).realizedBasepoint)
      (β : π_ (k.toNat + (r + 1)) |(evalSphere X ((-k).toNat + (r + 1))).carrier|
        (evalSphere X ((-k).toNat + (r + 1))).realizedBasepoint) :
      SuspStep X ((-k).toNat + r) (k.toNat + r) α β →
      StablePiRel k X ⟨r, α⟩ ⟨r + 1, β⟩

/-- The `k`-th stable homotopy group `π_k^s(X)` of a Gamma-space `X` (`k : ℤ`). -/
def StablePi (k : ℤ) (X : GammaSpace) : Type :=
  Quot (StablePiRel k X)

/-- Induced map `π_k^s(X) → π_k^s(Y)` on the `k`-th stable homotopy group. -/
noncomputable def stablePiMap (k : ℤ) {X Y : GammaSpace} (f : X ⟶ Y) :
    StablePi k X → StablePi k Y :=
  Quot.lift
    (fun a => Quot.mk _ ⟨a.1, pointedPiMap (k.toNat + a.1)
      (evalSphereMap f ((-k).toNat + a.1)) a.2⟩)
    (fun _ _ hr =>
      StablePiRel.casesOn hr fun r _ _ hs =>
        let n := (-k).toNat + r
        let m := k.toNat + r
        Quot.sound (StablePiRel.step r _ _ (
        Exists.elim hs fun γ h1 => Exists.elim h1 fun lift h2 =>
        Exists.elim h2 fun hbd ⟨hγ, hlift, hβ⟩ =>
          let fn := evalSphereMap f n
          let fn1 := evalSphereMap f (n + 1)
          let splitMap : C(Fin (m + 1) → unitInterval, unitInterval × (Fin m → unitInterval)) :=
            ⟨fun u => (u 0, Fin.tail u),
              (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)⟩
          have hbond : (Δ[1] ◁ fn.1) ≫ spectrumBondSSet Y n = spectrumBondSSet X n ≫ fn1.1 :=
            NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ (fun
                (pair : (Δ[1] : SSet.{0}).obj q ×
                  (X.toFunctor.obj ((sphereFunctor n).obj q)).carrier.obj q) =>
              let α : ⦋q.unop.len⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv pair.1
              let lhs : (evalSphere Y (n + 1)).carrier.obj q :=
                if hα : IsCircleCell α then
                  (Y.toFunctor.map (sphereSlice n q ⟨α, hα⟩)).1.app q
                    ((f.app ((sphereFunctor n).obj q)).1.app q pair.2)
                else (Y.toFunctor.obj ((sphereFunctor (n + 1)).obj q)).ptSimplex q
              let mid : (evalSphere X (n + 1)).carrier.obj q :=
                if hα : IsCircleCell α then
                  (X.toFunctor.map (sphereSlice n q ⟨α, hα⟩)).1.app q pair.2
                else (X.toFunctor.obj ((sphereFunctor (n + 1)).obj q)).ptSimplex q
              have hcore : lhs = (f.app ((sphereFunctor (n + 1)).obj q)).1.app q mid :=
                dite (IsCircleCell α)
                  (fun hα => (show lhs = _ from dif_pos hα).trans
                    ((ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app (Subtype.val t) q)
                      (f.naturality (sphereSlice n q ⟨α, hα⟩))) pair.2).symm.trans
                      (congrArg ((f.app ((sphereFunctor (n + 1)).obj q)).1.app q)
                        (show mid = _ from dif_pos hα).symm)))
                  (fun hα => (show lhs = _ from dif_neg hα).trans
                    (((ConcreteCategory.congr_hom
                      ((f.app ((sphereFunctor (n + 1)).obj q)).1.naturality
                        (SimplexCategory.const (unop q) ⦋0⦌ 0).op) _).trans
                      (congrArg ((Y.toFunctor.obj ((sphereFunctor (n + 1)).obj q)).carrier.map _)
                        (f.app ((sphereFunctor (n + 1)).obj q)).2)).symm.trans
                      (congrArg ((f.app ((sphereFunctor (n + 1)).obj q)).1.app q)
                        (show mid = _ from dif_neg hα).symm)))
              have hlhs : ((spectrumBondSSet Y n).app q) (pair.1, fn.1.app q pair.2) = lhs := rfl
              have hrhs : (f.app ((sphereFunctor (n + 1)).obj q)).1.app q mid =
                  ((spectrumBondSSet X n ≫ fn1.1).app q) pair := rfl
              (congrArg ((spectrumBondSSet Y n).app q)
                (SSet.whiskerLeft_app_apply (Δ[1] : SSet.{0}) fn.1 pair)).trans
                (hlhs.trans (hcore.trans hrhs))))
          let lift' : C(unitInterval × (Fin m → unitInterval),
              |(Δ[1] ⊗ (evalSphere Y n).carrier : SSet.{0})|) :=
            (SSet.toTop.map (Δ[1] ◁ fn.1)).hom.comp lift
          let loopX : GenLoop (Fin (m + 1)) |(evalSphere X (n + 1)).carrier|
              (evalSphere X (n + 1)).realizedBasepoint :=
            ⟨(SSet.toTop.map (spectrumBondSSet X n)).hom.comp (lift.comp splitMap), hbd⟩
          have hfun : (SSet.toTop.map (spectrumBondSSet Y n)).hom.comp (lift'.comp splitMap) =
              (mapGenLoop (m + 1) fn1 loopX).1 :=
            ContinuousMap.ext fun u =>
              ConcreteCategory.congr_hom
                ((SSet.toTop.map_comp _ _).symm.trans
                  ((congrArg SSet.toTop.map hbond).trans (SSet.toTop.map_comp _ _)))
                (lift (u 0, Fin.tail u))
          have hbd' : ∀ u ∈ Cube.boundary (Fin (m + 1)),
              SSet.toTop.map (spectrumBondSSet Y n) (lift' (u 0, Fin.tail u)) =
                (evalSphere Y (n + 1)).realizedBasepoint :=
            fun u hu =>
              (ContinuousMap.congr_fun hfun u).trans ((mapGenLoop (m + 1) fn1 loopX).2 u hu)
          have hloop :
              (⟨(SSet.toTop.map (spectrumBondSSet Y n)).hom.comp (lift'.comp splitMap), hbd'⟩ :
              GenLoop (Fin (m + 1)) |(evalSphere Y (n + 1)).carrier|
                (evalSphere Y (n + 1)).realizedBasepoint) = mapGenLoop (m + 1) fn1 loopX :=
            Subtype.ext hfun
          ⟨mapGenLoop m fn γ, lift', hbd',
           hγ ▸ rfl,
           fun t s =>
             ⟨(ConcreteCategory.congr_hom ((SSet.toTop.map_comp _ _).symm.trans
                (congrArg SSet.toTop.map
                  (CartesianMonoidalCategory.whiskerLeft_fst Δ[1] fn.1)))
                (lift (t, s))).trans (hlift t s).1,
              (ConcreteCategory.congr_hom ((SSet.toTop.map_comp _ _).symm.trans
                ((congrArg SSet.toTop.map
                  (CartesianMonoidalCategory.whiskerLeft_snd Δ[1] fn.1)).trans
                  (SSet.toTop.map_comp _ _)))
                (lift (t, s))).trans (congrArg (SSet.toTop.map fn.1) (hlift t s).2)⟩,
           (congrArg Quotient.mk' hloop).trans (congrArg (pointedPiMap (m + 1) fn1) hβ)⟩)))

/-- A morphism `f : X ⟶ Y` of Gamma-spaces is a stable weak equivalence (Bousfield-Friedlander
1978, Section 4.1) if it induces a bijection on `π_k^s` for every integer `k`. -/
def IsStableEquivalence {X Y : GammaSpace} (f : X ⟶ Y) : Prop :=
  ∀ k : ℤ, Function.Bijective (stablePiMap k f)

/-- Membership in the latching subset `L_S(B)_k` of a Gamma-space `B` at `S : GammaOp`: simplices
factoring through `B(T)_k` for some finite pointed set `T` of strictly smaller cardinality. -/
def InLatching (B : GammaSpace) (S : GammaOp) (k : SimplexCategoryᵒᵖ)
    (x : (B.toFunctor.obj S).carrier.obj k) : Prop :=
  ∃ T : GammaOp, Fintype.card T.carrier < Fintype.card S.carrier ∧
    ∃ (u : T ⟶ S) (y : (B.toFunctor.obj T).carrier.obj k),
      (B.toFunctor.map u).1.app k y = x

/-- A morphism `i : A ⟶ B` of Gamma-spaces is a Bousfield-Friedlander cofibration
(Bousfield-Friedlander 1978, Section 3.3 and Theorem 3.5; Berger-Moerdijk 2011, Example 7.7b)
if it is a levelwise monomorphism and, for every `S : GammaOp`, the group of pointed
automorphisms of `S` acts freely on simplices of `B(S)` outside the image of `A(S)` and the
latching subset `L_S(B)`. -/
def IsBFCofibration {A B : GammaSpace} (i : A ⟶ B) : Prop :=
  (∀ (S : GammaOp) (k : SimplexCategoryᵒᵖ), Function.Injective ((i.app S).1.app k)) ∧
  (∀ (S : GammaOp) (k : SimplexCategoryᵒᵖ) (x : (B.toFunctor.obj S).carrier.obj k),
    x ∉ Set.range ((i.app S).1.app k) → ¬ InLatching B S k x →
    ∀ (τ : Equiv.Perm S.carrier) (hτ : τ S.basepoint = S.basepoint),
      (B.toFunctor.map ⟨τ, hτ⟩).1.app k x = x → τ = Equiv.refl S.carrier)

/-- A Gamma-space `X` is fibrant in the Bousfield-Friedlander stable model structure
(Bousfield-Friedlander 1978, Section 5.1 and Theorem 5.8) if `X ⟶ *` has the right lifting
property with respect to all stably acyclic Bousfield-Friedlander cofibrations. -/
def IsBFFibrant (X : GammaSpace) : Prop :=
  ∀ ⦃A B : GammaSpace⦄ (i : A ⟶ B),
    IsBFCofibration i → IsStableEquivalence i →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, i ≫ g = f

/-- For every Gamma-space `X` fibrant in the Bousfield-Friedlander stable model structure, the
natural morphism `X₀ ⟶ X` from its levelwise discrete Gamma-set of vertices is a stable weak
equivalence. -/
theorem main :
    ∀ X : GammaSpace, IsBFFibrant X → IsStableEquivalence (verticesInclusion X) := by
  sorry

end OMA.S_mo_325692
