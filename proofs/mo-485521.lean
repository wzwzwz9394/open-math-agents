import OMAStatements.S_mo_485521
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Categorical Trace of the Double Simplex Category and Planar Lattice Automorphisms

This module gives a complete resolution of MathOverflow question 485521 (posed by Emily on
January 7, 2025), determining the categorical traces and canonical trace maps of both double
simplex categories `Delta2` (the full subcategory of `Pos` spanned by `[n] x [m]`) and
`Delta2Prime` (the full subcategory of `Pos` spanned by `[n]` and `[n] x [m]`).

We prove that both `CatTrace Delta2` and `CatTrace Delta2Prime` are in canonical bijection with
`PlanarLatticeAutClass`, the set of equivariant order-isomorphism classes of finite nonempty
lattices of Dushnik-Miller order dimension at most `2` (equivalently, finite planar lattices)
equipped with an order-automorphism, with each trace map assigning to a monotone endomorphism its
eventual image and restricted order-automorphism. The proof combines Karoubi trace invariance,
Banaschewski complete-lattice retraction, join-closure reduction, a dimension-free automorphism
criterion for strictly monotone maps covering all join-irreducibles, and a cover-contraction
closure theorem specific to order dimension at most `2` (together with its sharp `6`-versus-`6`
cover dichotomy on the three-dimensional Boolean cube). We further establish functorial trace
comparisons, group-theoretic universality and partition fibers over height-two diamonds, the
exact prime-power period spectrum on every grid `[n] x [m]`, the sharp cardinality-`5` threshold
of order duality, a free noncommutative monoid decomposition under coalesced vertical sum, and
exact low-cardinality and small-grid trace enumerations.
-/

namespace Mathoverflow485521

open CategoryTheory
open Finset (univ Icc Ico Iio sum_empty sum_insert sum_singleton sum_add_distrib card_empty)
open Finset (card_singleton card_range card_univ card_image_of_injective card_image_le)
open Finset (notMem_empty mem_erase card_erase_of_mem eq_empty_iff_forall_notMem)
open Finset (eq_singleton_iff_unique_mem filter_true_of_mem filter_false_of_mem prod_insert)
open Finset (prod_empty sup'_le le_sup' inf'_le le_inf')
open Fintype (card)

private abbrev mA {α : Type*} := @Function.iterate_succ_apply' α
private abbrev mB {α : Type*} := @Function.iterate_succ_apply α
private abbrev mC {α β : Type*} := @Function.Bijective α β
private abbrev mD {α β : Type*} := @Function.Injective α β
private abbrev mE {α β : Type*} := @Function.Surjective α β
private abbrev mF {α : Type*} := @Finset.mem_filter α
private abbrev mG {α : Type*} [DecidableEq α] := @Finset.mem_insert α _
private abbrev mH {α : Type*} := @Finset.mem_singleton α
private abbrev mI {α : Type*} [Fintype α] := @Finset.mem_univ α _
private abbrev mJ {α : Type*} [DecidableEq α] {a : α} {s : Finset α} :=
 Finset.card_insert_of_notMem (a:=a) (s:=s)
private abbrev mK {α β : Type*} [Fintype α] [Fintype β] := @Fintype.card_congr α β _ _
private abbrev mL := @Fintype.card_fin
private abbrev mM {α : Type*} [Fintype α] := @Nat.card_eq_fintype_card α _
private abbrev mN {α β : Type*} := @Nat.card_congr α β
private abbrev mO := @Nat.not_succ_le_zero
private noncomputable abbrev mP {α β : Type*} := @Equiv.ofBijective α β
private abbrev mQ {α : Type*} {p : α → Prop} {a b : {x // p x}} := @Subtype.ext α p a b
private abbrev mR {C : Sort*} := @False.elim C
private abbrev mS {α : Type*} [PartialOrder α] {a b : α} := @le_antisymm α _ a b
private abbrev mT {α β : Sort*} {a b : α} := @congrArg α β a b
private abbrev mU {α : Type*} [Fintype α] := @Finset.card_le_univ α _
private abbrev mV {n : ℕ} := @Fin.zero_le n
private abbrev mW {n : ℕ} := @Fin.le_last n
private abbrev mX {α β : Type*} [Preorder α] [Preorder β] := @OrderHom.ext α β _ _
private abbrev mY (C : Type*) [CategoryTheory.Category C] :=
 @CategoryTheory.Idempotents.Karoubi C _
private abbrev mZ (C : Type*) [CategoryTheory.Category C] :=
 @CategoryTheory.Idempotents.toKaroubi C _
private abbrev ma (C D : Type*) [CategoryTheory.Category C] [CategoryTheory.Category D] :=
 @CategoryTheory.Functor C _ D _
private abbrev mb := Equiv.Perm
private abbrev mc := Nat.Partition
private abbrev md {α : Type*} := @Function.iterate_add_apply α
private abbrev me {n : ℕ} {a b : Fin n} := @Fin.ext n a b
private abbrev mf := PartialOrder
private abbrev mg := LinearOrder
private abbrev mh := Nonempty
private abbrev mi := Fintype
private abbrev mj {α : Type*} [Preorder α] {a b c : α} := @le_trans α _ a b c
private abbrev ml {α : Type*} [PartialOrder α] {a b : α} := @lt_of_le_of_ne α _ a b
private abbrev mm {α β : Type*} {x y : α × β} := @Prod.ext α β x y
private abbrev mn {α : Type*} [PartialOrder α] {a b : α} := @lt_iff_le_not_ge α _ a b
private abbrev mo {α : Type*} [Preorder α] {a b : α} := @le_of_lt α _ a b
private abbrev mq {n : ℕ} := @Nat.pos_of_ne_zero n
private abbrev mr := @Fintype.card_prod
private abbrev ms := @Quot.exists_rep
private abbrev mt := @Quot.sound

private structure qr (α : Type*) (p : mf α) : Type _ where
 val : α
private instance {α : Type*} (p : mf α) : mf (qr α p) where
 le a b:=@LE.le α p.toLE a.val b.val
 lt a b:=@LT.lt α p.toLT a.val b.val
 le_refl a:=p.le_refl a.val
 le_trans a b c:=p.le_trans a.val b.val c.val
 lt_iff_le_not_ge a b:=p.lt_iff_le_not_ge a.val b.val
 le_antisymm a b h₁ h₂:=by
  cases a;cases b
  exact mT qr.mk (p.le_antisymm _ _ h₁ h₂)
private instance {α : Type*} [mi α] (p : mf α) : mi (qr α p) :=
 Fintype.ofEquiv α ⟨qr.mk,qr.val,fun _=>rfl,fun⟨_⟩=>rfl⟩
private instance {α : Type*} [mh α] (p : mf α) : mh (qr α p) :=
 let⟨a⟩ := ‹mh α›; ⟨⟨a⟩⟩
private structure qf (α : Type*) (L : Lattice α) : Type _ where
 val : α
private instance {α : Type*} (L : Lattice α) : Lattice (qf α L) where
 le a b:=@LE.le α L.toLE a.val b.val
 lt a b:=@LT.lt α L.toLT a.val b.val
 le_refl a:=L.le_refl a.val
 le_trans a b c:=L.le_trans a.val b.val c.val
 lt_iff_le_not_ge a b:=L.lt_iff_le_not_ge a.val b.val
 le_antisymm a b h₁ h₂:=by
  cases a;cases b
  exact mT qf.mk (L.le_antisymm _ _ h₁ h₂)
 sup a b:=⟨@Max.max α L.toSemilatticeSup.toMax a.val b.val⟩
 le_sup_left a b:=@SemilatticeSup.le_sup_left α L.toSemilatticeSup a.val b.val
 le_sup_right a b:=@SemilatticeSup.le_sup_right α L.toSemilatticeSup a.val b.val
 sup_le a b c:=@SemilatticeSup.sup_le α L.toSemilatticeSup a.val b.val c.val
 inf a b:=⟨@Min.min α L.toSemilatticeInf.toMin a.val b.val⟩
 inf_le_left a b:=@SemilatticeInf.inf_le_left α L.toSemilatticeInf a.val b.val
 inf_le_right a b:=@SemilatticeInf.inf_le_right α L.toSemilatticeInf a.val b.val
 le_inf a b c:=@SemilatticeInf.le_inf α L.toSemilatticeInf a.val b.val c.val
private instance {α : Type*} [mi α] (L : Lattice α) : mi (qf α L) :=
 Fintype.ofEquiv α ⟨qf.mk,qf.val,fun _=>rfl,fun⟨_⟩=>rfl⟩
private instance {α : Type*} [mh α] (L : Lattice α) : mh (qf α L) :=
 let⟨a⟩ := ‹mh α›; ⟨⟨a⟩⟩
private def qH {α β : Type*} (p : mf α) (q : mf β) (φ : @OrderIso α β p.toLE q.toLE) :
  @OrderHom α β p.toPreorder q.toPreorder :=
 @OrderHom.mk α β p.toPreorder q.toPreorder φ (fun _ _ h => φ.map_rel_iff.mpr h)
private def xC {α : Type*} (p : mf α) (σ : @OrderIso α α p.toLE p.toLE) :
  qr α p≃oqr α p where
 toFun a:=⟨σ a.val⟩
 invFun a:=⟨σ.toEquiv.symm a.val⟩
 left_inv a:=mT qr.mk (σ.toEquiv.symm_apply_apply a.val)
 right_inv a:=mT qr.mk (σ.toEquiv.apply_symm_apply a.val)
 map_rel_iff' := σ.map_rel_iff
private def zn {α : Type*} (L : Lattice α) (σ : @OrderIso α α L.toLE L.toLE) :
  qf α L≃oqf α L where
 toFun a:=⟨σ a.val⟩
 invFun a:=⟨σ.toEquiv.symm a.val⟩
 left_inv a:=mT qf.mk (σ.toEquiv.symm_apply_apply a.val)
 right_inv a:=mT qf.mk (σ.toEquiv.apply_symm_apply a.val)
 map_rel_iff' := σ.map_rel_iff
private def q2 {α β : Type*} (p : mf α) (q : mf β)
    (f : @OrderHom α β p.toPreorder q.toPreorder) : qr α p→oqr β q where
 toFun a:=⟨f a.val⟩
 monotone' _ _ h:=f.monotone h
private def qX {α β : Type*} (L₁ : Lattice α) (L₂ : Lattice β)
    (f : @OrderHom α β L₁.toPartialOrder.toPreorder L₂.toPartialOrder.toPreorder) :
  qf α L₁→oqf β L₂ where
 toFun a:=⟨f a.val⟩
 monotone' _ _ h:=f.monotone h
private noncomputable abbrev xv {α β : Type*} [mf α] (e : α ≃ β) :
  mf β where
 le x y:=e.symm x≤e.symm y
 lt x y:=e.symm x<e.symm y
 le_refl x:=le_refl (e.symm x)
 le_trans _ _ _:=mj
 lt_iff_le_not_ge _ _:=mn
 le_antisymm _ _ h₁ h₂:=e.symm.injective (mS h₁ h₂)
private noncomputable abbrev zw {α β : Type*} [Lattice α] (e : α ≃ β) : Lattice β where
 toPartialOrder:=xv e
 sup x y:=e (e.symm x⊔e.symm y)
 le_sup_left x y:=by
  change e.symm x≤e.symm (e (e.symm x⊔e.symm y));rw[Equiv.symm_apply_apply];exact le_sup_left
 le_sup_right x y:=by
  change e.symm y≤e.symm (e (e.symm x⊔e.symm y));rw[Equiv.symm_apply_apply];exact le_sup_right
 sup_le x y z hx hy:=by
  change e.symm (e (e.symm x⊔e.symm y))≤e.symm z;rw[Equiv.symm_apply_apply];exact sup_le hx hy
 inf x y:=e (e.symm x⊓e.symm y)
 inf_le_left x y:=by
  change e.symm (e (e.symm x⊓e.symm y))≤e.symm x;rw[Equiv.symm_apply_apply];exact inf_le_left
 inf_le_right x y:=by
  change e.symm (e (e.symm x⊓e.symm y))≤e.symm y;rw[Equiv.symm_apply_apply];exact inf_le_right
 le_inf z x y hx hy:=by
  change e.symm z≤e.symm (e (e.symm x⊓e.symm y));rw[Equiv.symm_apply_apply];exact le_inf hx hy
private noncomputable def qam {α β : Type*} [mf α] (e : α ≃ β) :
  α ≃o qr β (xv e) where
 toFun a:=⟨e a⟩
 invFun b:=e.symm b.val
 left_inv:=e.left_inv
 right_inv b:=mT qr.mk (e.right_inv b.val)
 map_rel_iff':=by
  intro a b;change e.symm (e a)≤e.symm (e b)↔a≤b;rw[e.symm_apply_apply,e.symm_apply_apply]
private noncomputable def zY {α β : Type*} [Lattice α] (e : α ≃ β) :
  α ≃o qf β (zw e) where
 toFun a:=⟨e a⟩
 invFun b:=e.symm b.val
 left_inv:=e.left_inv
 right_inv b:=mT qf.mk (e.right_inv b.val)
 map_rel_iff':=by
  intro a b;change e.symm (e a)≤e.symm (e b)↔a≤b;rw[e.symm_apply_apply,e.symm_apply_apply]
private lemma qar {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b:=by
 let f:Quot r→Prop:=Quot.lift (fun z=>r a z)
  (fun u v huv=>propext ⟨fun hau=>hr.trans hau huv,fun hav=>hr.trans hav (hr.symm huv)⟩)
 exact(mT f h).mp (hr.refl a)

/-! ## Section 1: Categorical Center, Coend Trace, Karoubi Invariance, and Eventual Cores -/

/-- The product poset `[n] x [m] = Fin (n + 1) x Fin (m + 1)` with the componentwise order. -/
abbrev SimplexGrid (p : ℕ × ℕ) : Type :=
  Fin (p.1 + 1) × Fin (p.2 + 1)
private abbrev m6 := SimplexGrid

/-- The simplex category `SimplexCat`, the full subcategory of `Pos` on `[n] = Fin (n + 1)`. -/
structure SimplexCat : Type where
  /-- One less than the cardinality of the nonempty finite chain `[len]`. -/
  len : ℕ
private abbrev m5 := SimplexCat

instance : CategoryTheory.SmallCategory SimplexCat where
  Hom A B := Fin (A.len + 1) →o Fin (B.len + 1)
  id _ := OrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The double simplex category `Delta2`, the full subcategory of `Pos` on `[n] x [m]`. -/
structure Delta2 : Type where
  /-- The underlying pair of simplex dimensions `(n, m)`. -/
  dims : ℕ × ℕ
private abbrev m8 := Delta2

instance : CategoryTheory.SmallCategory Delta2 where
  Hom A B := SimplexGrid A.dims →o SimplexGrid B.dims
  id _ := OrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Underlying finite poset of an object `[n]` or `[n] x [m]` in `Delta2Prime`. -/
def Delta2PrimeCarrier : ℕ ⊕ (ℕ × ℕ) → Type
  | Sum.inl n => Fin (n + 1)
  | Sum.inr p => Fin (p.1 + 1) × Fin (p.2 + 1)

instance (s : ℕ ⊕ (ℕ × ℕ)) : PartialOrder (Delta2PrimeCarrier s) :=
  match s with
  | Sum.inl n => (inferInstance : PartialOrder (Fin (n + 1)))
  | Sum.inr p => (inferInstance : PartialOrder (Fin (p.1 + 1) × Fin (p.2 + 1)))

instance (s : ℕ ⊕ (ℕ × ℕ)) : Fintype (Delta2PrimeCarrier s) :=
  match s with
  | Sum.inl n => (inferInstance : Fintype (Fin (n + 1)))
  | Sum.inr p => (inferInstance : Fintype (Fin (p.1 + 1) × Fin (p.2 + 1)))

instance (s : ℕ ⊕ (ℕ × ℕ)) : Nonempty (Delta2PrimeCarrier s) :=
  match s with
  | Sum.inl n => ⟨(0 : Fin (n + 1))⟩
  | Sum.inr p => ⟨((0 : Fin (p.1 + 1)), (0 : Fin (p.2 + 1)))⟩

/-- The enlarged double simplex category `Delta2Prime` spanned by `[n]` and `[n] x [m]`. -/
structure Delta2Prime : Type where
  /-- Either `Sum.inl n` for `[n]` or `Sum.inr (n, m)` for `[n] x [m]`. -/
  shape : ℕ ⊕ (ℕ × ℕ)
private abbrev m7 := Delta2Prime

instance : CategoryTheory.SmallCategory Delta2Prime where
  Hom A B := Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape
  id _ := OrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Small category `FinPosCat` of finite nonempty partially ordered sets on `Fin (rank + 1)`. -/
structure FinPosCat : Type where
  /-- One less than the cardinality of the finite nonempty poset. -/
  rank : ℕ
  /-- Partial order structure on `Fin (rank + 1)`. -/
  ord : PartialOrder (Fin (rank + 1))
private abbrev nE := FinPosCat

instance : CategoryTheory.SmallCategory FinPosCat where
  Hom A B := @OrderHom (Fin (A.rank + 1)) (Fin (B.rank + 1)) A.ord.toPreorder B.ord.toPreorder
  id A := @OrderHom.id (Fin (A.rank + 1)) A.ord.toPreorder
  comp {A B C} f g :=
    @OrderHom.comp (Fin (A.rank + 1)) (Fin (B.rank + 1)) (Fin (C.rank + 1))
      A.ord.toPreorder B.ord.toPreorder C.ord.toPreorder g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The canonical full inclusion functor from `Delta2` into `Delta2Prime`. -/
def inclDelta2 : CategoryTheory.Functor Delta2 Delta2Prime where
  obj A := ⟨Sum.inr A.dims⟩
  map {A B} f := (f : SimplexGrid A.dims →o SimplexGrid B.dims)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Associated grid dimension `(n, 0)` or `(n, m)` of a `Delta2Prime` shape. -/
def shapeToDims : ℕ ⊕ (ℕ × ℕ) → ℕ × ℕ
  | Sum.inl n => (n, 0)
  | Sum.inr p => p

/-- Canonical order-isomorphism embedding `Delta2PrimeCarrier s` onto `SimplexGrid`. -/
def shapeToGrid : ∀ s : ℕ ⊕ (ℕ × ℕ), Delta2PrimeCarrier s ≃o SimplexGrid (shapeToDims s)
  | Sum.inl n =>
      { toFun := fun i : Fin (n + 1) => (i, (0 : Fin 1))
        invFun := fun x : Fin (n + 1) × Fin 1 => x.1
        left_inv := fun _ => rfl
        right_inv := fun x => Prod.ext rfl (Fin.eq_zero x.2).symm
        map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩ }
  | Sum.inr p => OrderIso.refl (SimplexGrid p)

/-- Quasi-inverse functor `Delta2Prime -> Delta2` identifying `[n]` with `[n] x [0]`. -/
def retractDelta2Prime : CategoryTheory.Functor Delta2Prime Delta2 where
  obj A := ⟨shapeToDims A.shape⟩
  map {A B} f :=
    (shapeToGrid B.shape).toOrderEmbedding.toOrderHom.comp
      ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f).comp
        (shapeToGrid A.shape).symm.toOrderEmbedding.toOrderHom)
  map_id A := OrderHom.ext _ _ (funext fun x => (shapeToGrid A.shape).apply_symm_apply x)
  map_comp {A B C} f g := OrderHom.ext _ _ (funext fun x =>
    congrArg (fun y => shapeToGrid C.shape
      ((show Delta2PrimeCarrier B.shape →o Delta2PrimeCarrier C.shape from g) y))
      ((shapeToGrid B.shape).symm_apply_apply
        ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f)
          ((shapeToGrid A.shape).symm x))).symm)

/-- Canonical equivalence of categories between `Delta2` and `Delta2Prime`. -/
def delta2EquivDelta2Prime : CategoryTheory.Equivalence Delta2 Delta2Prime where
  functor := inclDelta2
  inverse := retractDelta2Prime
  unitIso := CategoryTheory.NatIso.ofComponents (fun A => CategoryTheory.Iso.refl A)
    (fun _ => rfl)
  counitIso :=
    { hom :=
        { app := fun A =>
            ((shapeToGrid A.shape).symm.toOrderEmbedding.toOrderHom :
              inclDelta2.obj (retractDelta2Prime.obj A) ⟶ A)
          naturality := fun A B f => OrderHom.ext _ _ (funext fun x =>
            (shapeToGrid B.shape).symm_apply_apply
              ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f)
                ((shapeToGrid A.shape).symm x))) }
      inv :=
        { app := fun A =>
            ((shapeToGrid A.shape).toOrderEmbedding.toOrderHom :
              A ⟶ inclDelta2.obj (retractDelta2Prime.obj A))
          naturality := fun A B f => OrderHom.ext _ _ (funext fun x =>
            congrArg (fun y => shapeToGrid B.shape
              ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f) y))
              ((shapeToGrid A.shape).symm_apply_apply x).symm) }
      hom_inv_id := CategoryTheory.NatTrans.ext (funext fun A =>
        OrderHom.ext _ _ (funext fun x => (shapeToGrid A.shape).apply_symm_apply x))
      inv_hom_id := CategoryTheory.NatTrans.ext (funext fun A =>
        OrderHom.ext _ _ (funext fun x => (shapeToGrid A.shape).symm_apply_apply x)) }
  functor_unitIso_comp _ := rfl

/-- The full inclusion functor from `SimplexCat` into `Delta2Prime` sending `[n]` to `[n]`. -/
def simplexToDelta2Prime : CategoryTheory.Functor SimplexCat Delta2Prime where
  obj A := ⟨Sum.inl A.len⟩
  map {A B} f := (show Fin (A.len + 1) →o Fin (B.len + 1) from f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The full inclusion functor from `SimplexCat` into `Delta2` sending `[n]` to `[n] x [0]`. -/
def simplexToDelta2 : CategoryTheory.Functor SimplexCat Delta2 where
  obj A := ⟨(A.len, 0)⟩
  map {A B} f :=
    ⟨fun x : Fin (A.len + 1) × Fin 1 =>
      ((show Fin (A.len + 1) →o Fin (B.len + 1) from f) x.1, (0 : Fin 1)),
      fun _ _ h => ⟨(show Fin (A.len + 1) →o Fin (B.len + 1) from f).monotone h.1, le_rfl⟩⟩
  map_id _ := OrderHom.ext _ _ (funext fun x => Prod.ext rfl (Fin.eq_zero x.2).symm)
  map_comp _ _ := rfl
private abbrev nF := simplexToDelta2

/-- The non-full product functor from `SimplexCat x SimplexCat` to `Delta2` sending
`([n], [m])` to `[n] x [m]` and `(f, g)` to `f x g`. -/
def prodSimplexToDelta2 : CategoryTheory.Functor (SimplexCat × SimplexCat) Delta2 where
  obj P := ⟨(P.1.len, P.2.len)⟩
  map {P Q} fg :=
    OrderHom.prodMap (show Fin (P.1.len + 1) →o Fin (Q.1.len + 1) from fg.1)
      (show Fin (P.2.len + 1) →o Fin (Q.2.len + 1) from fg.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The categorical center `Z(C) = Nat(id_C, id_C)` of a category `C`. -/
abbrev CatCenter (C : Type*) [CategoryTheory.Category C] :=
  CategoryTheory.NatTrans (CategoryTheory.Functor.id C) (CategoryTheory.Functor.id C)

/-- The disjoint union of endomorphism sets `Hom_C(A, A)` over all objects `A` of `C`. -/
abbrev CatEndo (C : Type*) [CategoryTheory.Category C] :=
  Σ A : C, Quiver.Hom A A
private abbrev nB := CatEndo

/-- Elementary cyclic relation `g o f ~ f o g` generating categorical trace equivalence. -/
inductive TraceRel (C : Type*) [CategoryTheory.Category C] : CatEndo C → CatEndo C → Prop
  /-- Cyclic identification of `f >> g` at `A` with `g >> f` at `B`. -/
  | swap {A B : C} (f : Quiver.Hom A B) (g : Quiver.Hom B A) :
      TraceRel C ⟨A, CategoryTheory.CategoryStruct.comp f g⟩
        ⟨B, CategoryTheory.CategoryStruct.comp g f⟩

/-- The categorical trace `Tr(C)` of a category `C`, defined as the coend quotient of
endomorphisms by `TraceRel C`. -/
def CatTrace (C : Type*) [CategoryTheory.Category C] :=
  Quot (TraceRel C)
private abbrev nA := CatTrace

/-- The canonical trace map `tr_C` from `CatEndo C` to `CatTrace C`. -/
def traceMap (C : Type*) [CategoryTheory.Category C] : CatEndo C → CatTrace C :=
  Quot.mk (TraceRel C)

/-- Induced map `Tr(F) : Tr(C) -> Tr(D)` of a functor `F : C -> D` on categorical traces. -/
def traceFunctor {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    (F : CategoryTheory.Functor C D) : CatTrace C → CatTrace D :=
  Quot.lift (fun e => traceMap D ⟨F.obj e.1, F.map e.2⟩) (fun _ _ h =>
    match h with
    | TraceRel.swap f g =>
        Eq.trans
          (congrArg (fun k => traceMap D ⟨F.obj _, k⟩) (F.map_comp f g))
          (Eq.trans
            (Quot.sound (TraceRel.swap (F.map f) (F.map g)))
            (congrArg (fun k => traceMap D ⟨F.obj _, k⟩) (Eq.symm (F.map_comp g f)))))

/-- A dinatural cowedge from the hom-bifunctor of `C` to a target type `X`. -/
structure TraceCowedge (C : Type*) [CategoryTheory.Category C] (X : Type*) where
  /-- Component map on endomorphisms of each object `A`. -/
  app : ∀ A : C, Quiver.Hom A A → X
  /-- Cyclic invariance `app A (f >> g) = app B (g >> f)` for all `f : A -> B`, `g : B -> A`. -/
  dinatural : ∀ {A B : C} (f : Quiver.Hom A B) (g : Quiver.Hom B A),
    app A (CategoryTheory.CategoryStruct.comp f g) =
      app B (CategoryTheory.CategoryStruct.comp g f)

/-- Universal coend bijection between functions `CatTrace C -> X` and dinatural cowedges. -/
def catTraceCowedgeEquiv (C : Type*) [CategoryTheory.Category C] (X : Type*) :
    (CatTrace C → X) ≃ TraceCowedge C X where
  toFun h :=
    { app := fun A f => h (traceMap C ⟨A, f⟩)
      dinatural := fun f g => congrArg h (Quot.sound (TraceRel.swap f g)) }
  invFun w :=
    Quot.lift (fun e => w.app e.1 e.2)
      (fun _ _ r => match r with | TraceRel.swap f g => w.dinatural f g)
  left_inv _ := funext (Quot.ind fun _ => rfl)
  right_inv _ := rfl

private lemma traceFunctor_id_apply {C : Type*} [CategoryTheory.Category C] :
  ∀ z:nA C,traceFunctor (CategoryTheory.Functor.id C) z=z :=
 Quot.ind fun _=>rfl
private lemma traceFunctor_comp_apply {C D E : Type*}
    [CategoryTheory.Category C] [CategoryTheory.Category D] [CategoryTheory.Category E]
    (F : ma C D) (G : ma D E) :
  ∀ z:nA C,traceFunctor (F.comp G) z=traceFunctor G (traceFunctor F z) :=
 Quot.ind fun _=>rfl
private lemma traceFunctor_congr_iso {C D : Type*}
    [CategoryTheory.Category C] [CategoryTheory.Category D]
    {F G : ma C D} (α : F ≅ G) :
  traceFunctor F=traceFunctor G:=by
 refine funext (Quot.ind fun e => ?_)
 rcases e with ⟨A,f⟩
 change traceMap D ⟨F.obj A,F.map f⟩=traceMap D ⟨G.obj A,G.map f⟩
 have h1:F.map f=(F.map f ≫ α.hom.app A) ≫ α.inv.app A:=by
  rw[CategoryTheory.Category.assoc, α.hom_inv_id_app,CategoryTheory.Category.comp_id]
 have h2 : α.inv.app A≫(F.map f ≫ α.hom.app A)=G.map f:=by
  rw[α.hom.naturality f,←CategoryTheory.Category.assoc,
   α.inv_hom_id_app,CategoryTheory.Category.id_comp]
 rw[h1,←h2];exact mt (TraceRel.swap (F.map f ≫ α.hom.app A) (α.inv.app A))

/-- Universal coend characterization and 2-functoriality of the categorical trace `CatTrace`. -/
theorem catTrace_cowedge_equiv (C : Type*) [CategoryTheory.Category C] :
    (∀ (X : Type*) (h : CatTrace C → X) (A : C) (f : A ⟶ A),
      (catTraceCowedgeEquiv C X h).app A f = h (traceMap C ⟨A, f⟩)) ∧
    traceFunctor (CategoryTheory.Functor.id C) = id ∧
    (∀ (D E : Type*) [CategoryTheory.Category D] [CategoryTheory.Category E]
      (F : CategoryTheory.Functor C D) (G : CategoryTheory.Functor D E),
      traceFunctor (F.comp G) = traceFunctor G ∘ traceFunctor F) ∧
    (∀ (D : Type*) [CategoryTheory.Category D]
      (F G : CategoryTheory.Functor C D), Nonempty (F ≅ G) →
      traceFunctor F = traceFunctor G) :=
  ⟨fun _ _ _ _ => rfl, funext traceFunctor_id_apply,
    fun _ _ _ _ F G => funext (traceFunctor_comp_apply F G),
    fun _ _ _ _ ⟨α⟩ => traceFunctor_congr_iso α⟩

/-- Forgetful trace map `Tr(Karoubi C) -> Tr(C)` sending `(P, f)` to the trace of `f.f`. -/
def karoubiTraceForget (C : Type*) [CategoryTheory.Category C] :
    CatTrace (CategoryTheory.Idempotents.Karoubi C) → CatTrace C :=
  Quot.lift (fun e => traceMap C ⟨e.1.X, e.2.f⟩)
    (fun _ _ h => match h with | TraceRel.swap f g => Quot.sound (TraceRel.swap f.f g.f))

private lemma qaa {C : Type*} [CategoryTheory.Category C] : ∀ w:nA (mY C),
   traceFunctor (mZ C) (karoubiTraceForget C w)=w :=
 Quot.ind fun e=>by
 rcases e with ⟨P,f⟩
 let K:=mY C
 have hu:f.f = 𝟙 P.X≫f.f≫P.p:=by
  rw[CategoryTheory.Category.id_comp,CategoryTheory.Idempotents.Karoubi.comp_p]
 have hv:P.p=P.p≫P.p ≫ 𝟙 P.X:=by rw[CategoryTheory.Category.comp_id,P.idem]
 let u:(mZ C).obj P.X⟶P:=⟨f.f,hu.symm⟩;let v:P⟶(mZ C).obj P.X:=⟨P.p,hv.symm⟩
 have huv:u≫v=(mZ C).map f.f :=
  CategoryTheory.Idempotents.Karoubi.hom_ext_iff.mpr
   (CategoryTheory.Idempotents.Karoubi.comp_p f)
 have hvu:v≫u=f :=
  CategoryTheory.Idempotents.Karoubi.hom_ext_iff.mpr
   (CategoryTheory.Idempotents.Karoubi.p_comp f)
 change traceMap K ⟨(mZ C).obj P.X,(mZ C).map f.f⟩=traceMap K ⟨P,f⟩;rw[←huv,←hvu]
 exact mt (TraceRel.swap u v)

/-- Equivalence invariance and Karoubi idempotent-completion invariance of `CatTrace`. -/
theorem catTrace_equivalence_and_karoubi (C : Type*) [CategoryTheory.Category C] :
    (∀ (D : Type*) [CategoryTheory.Category D] (E : CategoryTheory.Equivalence C D),
      Function.LeftInverse (traceFunctor E.inverse) (traceFunctor E.functor) ∧
      Function.RightInverse (traceFunctor E.inverse) (traceFunctor E.functor)) ∧
    Function.LeftInverse (karoubiTraceForget C)
      (traceFunctor (CategoryTheory.Idempotents.toKaroubi C)) ∧
    Function.RightInverse (karoubiTraceForget C)
      (traceFunctor (CategoryTheory.Idempotents.toKaroubi C)) := by
 refine⟨?_,Quot.ind fun _=>rfl,qaa⟩
 intro D _ E;refine⟨fun z => ?_,fun w => ?_⟩
 · rw[←traceFunctor_comp_apply,←traceFunctor_congr_iso E.unitIso,traceFunctor_id_apply]
 · rw[←traceFunctor_comp_apply,traceFunctor_congr_iso E.counitIso,traceFunctor_id_apply]
private lemma xV {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    (E : CategoryTheory.Equivalence C D) : mC (traceFunctor E.functor):=by
 obtain⟨hl,hr⟩:=(catTrace_equivalence_and_karoubi C).1 D E;exact⟨hl.injective,hr.surjective⟩

/-- Triviality of the centers of `SimplexCat`, `Delta2`, and `Delta2Prime`, equivalence of
`Delta2` with `Delta2Prime` (inducing a bijection `Tr(Delta2) -> Tr(Delta2Prime)`), full
faithfulness of `SimplexCat -> Delta2Prime`, and failure of fullness of
`SimplexCat x SimplexCat -> Delta2`. -/
theorem centers_trivial_and_delta2_equiv :
    (∀ η : CatCenter SimplexCat, η = CategoryTheory.NatTrans.id _) ∧
    (∀ η : CatCenter Delta2, η = CategoryTheory.NatTrans.id _) ∧
    (∀ η : CatCenter Delta2Prime, η = CategoryTheory.NatTrans.id _) ∧
    Function.Bijective (traceFunctor inclDelta2) ∧
    (∀ A B : SimplexCat,
      Function.Bijective (fun f : A ⟶ B => simplexToDelta2Prime.map f)) ∧
    (∀ P Q : SimplexCat × SimplexCat,
      Function.Injective (fun f : P ⟶ Q => prodSimplexToDelta2.map f)) ∧
    ¬ (∀ P Q : SimplexCat × SimplexCat,
      Function.Surjective (fun f : P ⟶ Q => prodSimplexToDelta2.map f)) := by
 refine⟨?_, ?_, ?_,xV delta2EquivDelta2Prime,fun _ _=>Function.bijective_id, ?_, ?_⟩
 · intro η;refine CategoryTheory.NatTrans.ext (funext fun A=>mX _ _ (funext fun x => ?_))
   let c:(⟨0⟩:m5)⟶A:=OrderHom.const _ x
   have h:=mT (fun k:Fin 1→oFin (A.len+1)=>k 0) (η.naturality c);exact h
 · intro η;refine CategoryTheory.NatTrans.ext (funext fun A=>mX _ _ (funext fun x => ?_))
   let c:(⟨(0,0)⟩:m8)⟶A:=OrderHom.const _ x
   have h:=mT (fun k:m6 (0,0)→om6 A.dims=>k (0,0)) (η.naturality c);exact h
 · intro η;refine CategoryTheory.NatTrans.ext (funext fun A=>mX _ _ (funext fun x => ?_))
   let c:(⟨Sum.inl 0⟩:m7)⟶A:=OrderHom.const _ x
   have h:=mT (fun k:Fin 1→oDelta2PrimeCarrier A.shape=>k 0) (η.naturality c);exact h
 · intro P Q fg₁ fg₂ h;apply mm
   · exact mX _ _ (funext fun i =>
     mT Prod.fst (mT (fun k:m6 (P.1.len,P.2.len)→om6 (Q.1.len,Q.2.len) =>k (i,0)) h))
   · exact mX _ _ (funext fun j =>
     mT Prod.snd (mT (fun k:m6 (P.1.len,P.2.len)→om6 (Q.1.len,Q.2.len) =>k (0,j)) h))
 · intro hfull;let P:m5×m5:=(⟨1⟩,⟨1⟩)
   let sw:prodSimplexToDelta2.obj P⟶prodSimplexToDelta2.obj P :=⟨Prod.swap,fun _ _ h=>⟨h.2,h.1⟩⟩
   obtain⟨fg,hfg⟩:=hfull P P sw;have h00:=mT Prod.fst (mT (fun k:m6 (1,1)→om6 (1,1)=>k (0,0)) hfg)
   have h01:=mT Prod.fst (mT (fun k:m6 (1,1)→om6 (1,1)=>k (0,1)) hfg);let f1:Fin 2→oFin 2:=fg.1
   change f1 0=(0:Fin 2) at h00;change f1 0=(1:Fin 2) at h01
   exact absurd (mT Fin.val (h00.symm.trans h01)) (by omega)

/-- The eventual image `K(f)` of a monotone endomorphism `f : P -> P`, consisting of elements
lying in the image of every iterate `f^[k]`. -/
abbrev EventualCore {P : Type*} [PartialOrder P] (f : P →o P) :=
  { x : P // ∀ k : ℕ, ∃ y : P, (f^[k]) y = x }

/-- The restricted monotone endomorphism of `f` on its eventual image `EventualCore f`. -/
def eventualCoreMap {P : Type*} [PartialOrder P] (f : P →o P) :
    EventualCore f →o EventualCore f where
  toFun x :=
    ⟨f x.1, fun k =>
      match k with
      | 0 => ⟨f x.1, rfl⟩
      | m + 1 =>
          match x.2 m with
          | ⟨y, hy⟩ => ⟨y, Eq.trans (Function.iterate_succ_apply' f m y) (congrArg f hy)⟩⟩
  monotone' _ _ h := f.monotone h

/-- Equivariant order-isomorphism between the eventual images of `f` and `g`. -/
def CoreAutEquiv {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P →o P) (g : Q →o Q) : Prop :=
  ∃ φ : EventualCore f ≃o EventualCore g,
    ∀ x : EventualCore f, φ (eventualCoreMap f x) = eventualCoreMap g (φ x)

/-- The `k`-th iterate of a monotone endomorphism `f : P -> P` as an `OrderHom`. -/
def iterOrderHom {P : Type*} [PartialOrder P] (f : P →o P) : ℕ → (P →o P)
  | 0 => OrderHom.id
  | k + 1 => f.comp (iterOrderHom f k)

private lemma qy {P : Type*} [mf P] (f : P →o P) : ∀(k : ℕ) (x:P),iterOrderHom f k x=(f^[k]) x
 | 0,_=>rfl
 | k+1,x=>by
  change f (iterOrderHom f k x)=(f^[k+1]) x;rw[qy f k x,mA]
private lemma qaJ {P : Type*} [mf P] (f : P →o P) (k : ℕ) : Monotone (f^[k]):=by
 intro a b h;rw[←qy,←qy];exact(iterOrderHom f k).monotone h
private lemma qav {α : Type*} (f : α → α) (k : ℕ) : Set.range (f^[k+1])⊆Set.range (f^[k]):=by
 rintro _ ⟨x,rfl⟩;exact⟨f x,(mB f k x).symm⟩
private lemma qay {α : Type*} (f : α → α) {j k : ℕ} (h : j ≤ k) :
  Set.range (f^[k])⊆Set.range (f^[j]):=by
 induction h with
 | refl=>exact Set.Subset.rfl
 | @step m _ ih=>exact(qav f m).trans ih
private lemma xA {α : Type*} (f : α → α) {m : ℕ} (hm : Set.range (f^[m + 1]) = Set.range (f^[m])) :
  ∀ d : ℕ, Set.range (f^[m+d])=Set.range (f^[m])
 | 0=>rfl
 | d+1=>by
   have ih:=xA f hm d;apply Set.Subset.antisymm (qay f (Nat.le_add_right m (d+1)))
   rintro _ ⟨x,rfl⟩
   have hx:(f^[m]) x∈Set.range (f^[m+1]):=by rw[hm];exact⟨x,rfl⟩
   rcases hx with ⟨z,hz0⟩
   rw[←hz0]
   have hz:(f^[m]) z∈Set.range (f^[m+d]):=by rw[ih];exact⟨z,rfl⟩
   rcases hz with ⟨w,hw⟩
   refine⟨w, ?_⟩
   rw[show m+(d+1)=(m+d)+1 by omega,mA,hw,
    ← mA f m z]
private lemma z6 {α : Type*} [mi α] (f : α → α) :
  ∀ k : ℕ, card α ≤ k→Set.range (f^[k])=Set.range (f^[card α]):=by
 classical
 let c : ℕ → ℕ := fun i=>(univ.image (f^[i])).card
 have hc_anti : ∀ i,c (i+1)≤c i:=by
  intro i;apply Finset.card_le_card;intro x hx
  rcases Finset.mem_image.mp hx with ⟨y,_,rfl⟩
  exact Finset.mem_image.mpr ⟨f y,mI _,(mB f i y).symm⟩
 have hstab : ∃ m≤card α, c (m+1)=c m:=by
  by_contra h
  push Not at h
  have hdec : ∀ i≤card α, c i+i≤card α := by
   intro i hi
   induction i with
   | zero=>simpa only[Nat.add_zero] using mU (univ.image (f^[0]))
   | succ j ih =>
    have hlt:c (j+1)<c j:=ml (hc_anti j) (h j (Nat.le_of_succ_le hi))
    have:=ih (Nat.le_of_succ_le hi)
    omega
  have hN:=hdec (card α) le_rfl
  have hcN:c (card α)=0:=by omega
  have hemp:univ.image (f^[card α]) = ∅ := Finset.card_eq_zero.mp hcN
  have hα : IsEmpty α :=
   ⟨fun a=>notMem_empty ((f^[card α]) a) (hemp▸Finset.mem_image_of_mem _ (mI a))⟩
  have h0:card α = 0:=Fintype.card_eq_zero;have hc0:c 0=0:=h0▸hcN
  exact h 0 (Nat.zero_le _) (mS (hc_anti 0) (by rw[hc0];exact Nat.zero_le _))
 rcases hstab with ⟨m,hm,hcm⟩
 have hfeq:univ.image (f^[m+1])=univ.image (f^[m]):=by
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcm.symm)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y,_,rfl⟩
  exact Finset.mem_image.mpr ⟨f y,mI _,(mB f m y).symm⟩
 have hreq:Set.range (f^[m+1])=Set.range (f^[m]):=by
  ext x
  have:=Finset.ext_iff.mp hfeq x
  simpa only[Set.mem_range,Finset.mem_image,mI,true_and] using this
 have hcard:Set.range (f^[card α])=Set.range (f^[m]):=by
  simpa only[show m+(card α - m)=card α by omega] using
   xA f hreq (card α - m)
 intro k hk;rw[hcard]
 simpa only[show m+(k-m)=k by omega] using xA f hreq (k-m)
private lemma qU {P : Type*} [mf P] [mi P] (f : P →o P) (x : P) :
  (∀ k : ℕ, ∃ y:P,(f^[k]) y=x)↔x∈Set.range (f^[card P]):=by
 refine⟨fun h=>h (card P),fun hx k => ?_⟩
 by_cases hk:card P≤k
 · rwa[←z6 f k hk] at hx
 · exact qay f (by omega) hx
private noncomputable abbrev qj {P : Type*} [mf P] [mi P] (f : P →o P) : mi (EventualCore f) :=
 @Subtype.fintype P (fun x => ∀ k : ℕ, ∃ y:P,(f^[k]) y=x) (fun _=>Classical.dec _) _
private lemma qm {P : Type*} [mf P] [Finite P] [mh P] (f : P →o P) : mh (EventualCore f):=by
 cases nonempty_fintype P
 obtain⟨x₀⟩ := ‹mh P›;exact⟨⟨(f^[card P]) x₀,(qU f _).mpr ⟨x₀,rfl⟩⟩⟩
private lemma qJ {P : Type*} [mf P] [Finite P] (f : P →o P) : mC (eventualCoreMap f):=by
 cases nonempty_fintype P
 have hsurj:mE (eventualCoreMap f):=by
  intro x
  rcases x.2 (card P+1) with ⟨y,hy⟩
  rw[mA f (card P) y] at hy;exact⟨⟨(f^[card P]) y,(qU f _).mpr ⟨y,rfl⟩⟩,mQ hy⟩
 exact(Finite.surjective_iff_bijective (f:=eventualCoreMap f)).mp hsurj
private lemma qas {Q : Type*} [mf Q] [Finite Q] (g : Q →o Q) (hbij : mC g) (a b : Q) :
  g a≤g b↔a≤b:=by
 refine⟨fun h => ?_,fun h=>g.monotone h⟩
 let e:mb Q:=mP g hbij;obtain⟨r,hr,h1⟩:=(isOfFinOrder_of_finite e).exists_pow_eq_one
 have hiter : ∀ k (x:Q),(g^[k]) x=(e^k) x:=by
  intro k
  induction k with
  | zero=>intro _;rfl
  | succ m ih =>
   intro x;rw[mA,pow_succ',Equiv.Perm.mul_apply,ih];rfl
 have hcan : ∀ x:Q,(g^[r-1]) (g x)=x:=by
  intro x;have hstep:(g^[r-1]) (g x)=(g^[r-1+1]) x :=(mB g (r-1) x).symm
  rw[hstep,Nat.sub_add_cancel hr,hiter,h1];rfl
 rw[←hcan a,←hcan b];exact qaJ g (r-1) h
private noncomputable def qD {Q : Type*} [mf Q] [Finite Q]
    (g : Q →o Q) (hbij : mC g) : Q≃oQ where
 toEquiv:=mP g hbij
 map_rel_iff':=qas g hbij _ _
private lemma qaW {P : Type*} [mf P] [Finite P] (f : P →o P) :
  ∃ σ : EventualCore f≃oEventualCore f, ∀ x, σ x=eventualCoreMap f x :=
 ⟨qD (eventualCoreMap f) (qJ f),fun _=>rfl⟩
private noncomputable def zi {P : Type*} [mf P] [Finite P]
    (f : P →o P) : EventualCore f≃oEventualCore f :=
 qD (eventualCoreMap f) (qJ f)
private lemma zf {P : Type*} [mf P] [Finite P] (f : P →o P) :
   ∃ e:P→oP,(∃ r : ℕ, 1≤r∧iterOrderHom f r=e) ∧e.comp e=e ∧(∀ x:P,(∃ y:P,e y=x)↔e x=x) ∧
    (∀ x:P,e x=x↔(∀ k : ℕ, ∃ y:P,(f^[k]) y=x)) ∧
    (∀ d:P→oP,(∃ s : ℕ, 1≤s∧iterOrderHom f s=d)→d.comp d=d→d=e):=by
 cases nonempty_fintype P
 let σ : mb (EventualCore f):=(zi f).toEquiv
 obtain⟨p,hp,hp1⟩:=(isOfFinOrder_of_finite σ).exists_pow_eq_one;let r : ℕ := (card P+1)*p
 have hr:1≤r:=Nat.mul_pos (Nat.succ_pos _) hp
 have hrN:card P≤r :=le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hp)
 have hσ_iter : ∀ k (x:EventualCore f),(f^[k]) x.1=((σ ^ k) x).1:=by
   intro k
   induction k with
   | zero=>intro _;rfl
   | succ m ih =>
    intro x;rw[mA,pow_succ',Equiv.Perm.mul_apply];exact mT (f:P→P) (ih x)
 have hfix_core : ∀ x:EventualCore f,(f^[r]) x.1=x.1:=by
   intro x
   rw[hσ_iter,show r=p*(card P+1) by ring,pow_mul,hp1,one_pow]
   rfl
 have hidem_pt : ∀ x:P,(f^[r]) ((f^[r]) x)=(f^[r]) x:=by
   intro x
   have hmem : ∀ k, ∃ y,(f^[k]) y=(f^[r]) x :=
    (qU f _).mpr
     (by rw[←z6 f r hrN];exact⟨x,rfl⟩)
   exact hfix_core ⟨(f^[r]) x,hmem⟩
 let e:P→oP:=iterOrderHom f r
 have hee:e.comp e=e:=mX _ _ (funext fun x=>by
   change iterOrderHom f r (iterOrderHom f r x)=iterOrderHom f r x;rw[qy,qy]
   exact hidem_pt x)
 refine⟨e,⟨r,hr,rfl⟩,hee, ?_, ?_, ?_⟩
 · intro x;refine⟨fun⟨y,hy⟩ => ?_,fun hx=>⟨x,hx⟩⟩;rw[←hy];exact mT (fun q:P→oP=>q y) hee
 · intro x;rw[qy];refine⟨fun hx => ?_,fun hx=>hfix_core ⟨x,hx⟩⟩;apply (qU f x).mpr;rw[←z6 f r hrN]
   exact⟨x,hx⟩
 · intro d ⟨s,hs,hds⟩ hdd
   have hpow_idem : ∀(g:P→oP),g.comp g=g → ∀ m : ℕ, 1≤m→(g^[m])=g:=by
    intro g hgg m hm
    induction m with
    | zero=>omega
    | succ k ih =>
     cases k with
     | zero=>rfl
     | succ k' =>
      funext x
      rw[mA,ih (Nat.succ_pos k')];exact mT (fun q:P→oP=>q x) hgg
   refine mX _ _ (funext fun x => ?_)
   have h1:((d:P→P)^[r]) x=d x:=congrFun (hpow_idem d hdd r hr) x
   have h2:((e:P→P)^[s]) x=e x:=congrFun (hpow_idem e hee s hs) x
   have hd_fn:(d:P→P)=(f^[s]):=funext fun y=>by rw[←hds];exact qy f s y
   have he_fn:(e:P→P)=(f^[r]):=funext (qy f r)
   rw[←h1,←h2,hd_fn,he_fn,←Function.iterate_mul,←Function.iterate_mul,Nat.mul_comm]
private lemma x4 {α β : Type*} (u : α → β) (v : β → α) :
  ∀ k (x : α),u (((v∘u)^[k]) x)=((u∘v)^[k]) (u x)
 | 0,_=>rfl
 | k+1,x=>by
   rw[mA,mA,Function.comp_apply,Function.comp_apply,x4 u v k x]
private lemma q4 {P Q : Type*} [mf P] [mf Q] [Finite P] [Finite Q] (u : P →o Q) (v : Q →o P) :
    CoreAutEquiv (v.comp u) (u.comp v):=by
  let f:P→oP:=v.comp u;let g:Q→oQ:=u.comp v
  have hu : ∀ x:EventualCore f, ∀ k : ℕ, ∃ y:Q,(g^[k]) y=u x.1:=by
    intro x k
    rcases x.2 k with ⟨z,hz⟩
    exact⟨u z,by rw[←hz];exact(x4 u v k z).symm⟩
  have hv : ∀ y:EventualCore g, ∀ k : ℕ, ∃ x:P,(f^[k]) x=v y.1:=by
    intro y k
    rcases y.2 k with ⟨w,hw⟩
    exact⟨v w,by rw[←hw];exact(x4 v u k w).symm⟩
  let uK:EventualCore f→oEventualCore g :=⟨fun x=>⟨u x.1,hu x⟩,fun _ _ h=>u.monotone h⟩
  let vK:EventualCore g→oEventualCore f :=⟨fun y=>⟨v y.1,hv y⟩,fun _ _ h=>v.monotone h⟩
  let invK:EventualCore g→oEventualCore f :=((zi f).symm.toOrderEmbedding.toOrderHom).comp vK
  have hleft : ∀ x:EventualCore f,invK (uK x)=x :=fun x=>(zi f).symm_apply_apply x
  have hright : ∀ y:EventualCore g,uK (invK y)=y:=by
    intro y;apply (zi g).injective;have hstep:zi g (uK (invK y))=uK (zi f (invK y)) :=mQ rfl
    have hcan:zi f (invK y)=vK y:=(zi f).apply_symm_apply (vK y);rw[hstep,hcan];exact mQ rfl
  exact ⟨{ toFun := uK
           invFun:=invK
           left_inv:=hleft
           right_inv:=hright
           map_rel_iff':=fun{a b} =>⟨fun h=>by
               have hm:invK (uK a) ≤ invK (uK b):=invK.monotone h
               rwa[hleft a,hleft b] at hm,
              fun h=>uK.monotone h⟩},fun _=>mQ rfl⟩
private lemma xI {P Q : Type*} [mf P] [mf Q]
    {f : P →o P} {g : Q →o Q} (h : CoreAutEquiv f g) : CoreAutEquiv g f:=by
 rcases h with ⟨φ, hφ⟩
 refine⟨φ.symm,fun y => φ.injective
  ((φ.apply_symm_apply _).trans
   ((hφ (φ.symm y)).trans (mT (eventualCoreMap g) (φ.apply_symm_apply y))).symm)⟩
private lemma xe {P Q R : Type*} [mf P] [mf Q] [mf R] {f : P →o P} {g : Q →o Q} {k : R →o R}
    (h₁ : CoreAutEquiv f g) (h₂ : CoreAutEquiv g k) : CoreAutEquiv f k:=by
 rcases h₁ with ⟨φ₁,hφ₁⟩
 rcases h₂ with ⟨φ₂,hφ₂⟩
 exact⟨φ₁.trans φ₂,fun x=>by
  change φ₂ (φ₁ (eventualCoreMap f x))=eventualCoreMap k (φ₂ (φ₁ x))
  rw[hφ₁,hφ₂]⟩

/-- Stabilization, unique idempotent positive power, restricted order-automorphism, and cyclic
trace invariance of the eventual image `EventualCore f` on finite nonempty posets. -/
theorem eventualCore_idempotent_and_trace_invariant
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] (f : P →o P) :
    Nonempty (EventualCore f) ∧
    (∀ x : P, (∀ k : ℕ, ∃ y : P, (f^[k]) y = x) ↔ x ∈ Set.range (f^[Fintype.card P])) ∧
    (∃ σ : EventualCore f ≃o EventualCore f, ∀ x : EventualCore f, σ x = eventualCoreMap f x) ∧
    (∃ e : P →o P,
      (∃ r : ℕ, 1 ≤ r ∧ iterOrderHom f r = e) ∧
      e.comp e = e ∧
      (∀ x : P, e x = x ↔ (∀ k : ℕ, ∃ y : P, (f^[k]) y = x)) ∧
      (∀ d : P →o P, (∃ s : ℕ, 1 ≤ s ∧ iterOrderHom f s = d) → d.comp d = d → d = e)) ∧
    (∀ (Q : Type*) [PartialOrder Q] [Finite Q] (u : P →o Q) (v : Q →o P),
      CoreAutEquiv (v.comp u) (u.comp v)) := by
 obtain⟨e,hr,hee,_,hfix,huniq⟩:=zf f
 exact⟨qm f,qU f,qaW f,⟨e,hr,hee,hfix,huniq⟩,fun _ _ _ u v=>q4 u v⟩

/-- A finite nonempty poset on `Fin (rank + 1)` equipped with an order-automorphism. -/
structure FinPosAut : Type where
  /-- One less than the cardinality of the underlying finite nonempty poset. -/
  rank : ℕ
  /-- Partial order structure on `Fin (rank + 1)`. -/
  ord : PartialOrder (Fin (rank + 1))
  /-- Order-automorphism of the finite poset. -/
  aut : @OrderIso (Fin (rank + 1)) (Fin (rank + 1)) ord.toLE ord.toLE

/-- Equivariant order-isomorphism between two finite nonempty poset automorphisms. -/
def FinPosAutRel (X Y : FinPosAut) : Prop :=
  ∃ φ : @OrderIso (Fin (X.rank + 1)) (Fin (Y.rank + 1)) X.ord.toLE Y.ord.toLE,
    ∀ a : Fin (X.rank + 1), φ (X.aut a) = Y.aut (φ a)
private abbrev m9 := FinPosAutRel

/-- The set of equivariant order-isomorphism classes of finite nonempty poset automorphisms. -/
def FinPosAutClass : Type :=
  Quot FinPosAutRel

private lemma qQ (X Y : FinPosAut) : m9 X Y ↔
      ∃ ψ : qr _ X.ord≃oqr _ Y.ord, ∀ a:qr _ X.ord, ψ (xC X.ord X.aut a)=xC Y.ord Y.aut (ψ a):=by
  constructor
  · rintro⟨φ, hφ⟩
    exact ⟨{ toFun := fun a => ⟨φ a.val⟩
             invFun:=fun b=>⟨φ.toEquiv.symm b.val⟩
             left_inv:=fun a=>mT qr.mk (φ.toEquiv.symm_apply_apply a.val)
             right_inv:=fun b=>mT qr.mk (φ.toEquiv.apply_symm_apply b.val)
             map_rel_iff' := φ.map_rel_iff},
      fun a=>mT qr.mk (hφ a.val)⟩
  · rintro⟨ψ, hψ⟩
    exact ⟨{ toFun := fun a => (ψ ⟨a⟩).val
             invFun:=fun b=>(ψ.symm ⟨b⟩).val
             left_inv:=fun a=>mT qr.val (ψ.symm_apply_apply ⟨a⟩)
             right_inv:=fun b=>mT qr.val (ψ.apply_symm_apply ⟨b⟩)
             map_rel_iff' := ψ.map_rel_iff},
      fun a=>mT qr.val (hψ ⟨a⟩)⟩
private lemma qaK : Equivalence m9 where
 refl X:=(qQ X X).mpr ⟨OrderIso.refl _,fun _=>rfl⟩
 symm {X Y} h:=by
  rcases (qQ X Y).mp h with ⟨ψ, hψ⟩
  exact(qQ Y X).mpr
   ⟨ψ.symm,fun b => ψ.injective (by
    rw[ψ.apply_symm_apply]
    exact((hψ (ψ.symm b)).trans (mT _ (ψ.apply_symm_apply b))).symm)⟩
 trans {X Y Z} h₁ h₂:=by
  rcases (qQ X Y).mp h₁ with ⟨ψ₁,hψ₁⟩
  rcases (qQ Y Z).mp h₂ with ⟨ψ₂,hψ₂⟩
  exact(qQ X Z).mpr ⟨ψ₁.trans ψ₂,fun a=>by
    exact(mT ψ₂ (hψ₁ a)).trans (hψ₂ (ψ₁ a))⟩
private lemma xP (X Y : FinPosAut) : Quot.mk m9 X=Quot.mk m9 Y↔m9 X Y :=⟨qar qaK,mt⟩
private noncomputable def q0 {P : Type*} [mf P] [mi P] [mh P] (f : P →o P) : FinPosAut :=
  letI:mi (EventualCore f):=qj f
  haveI:mh (EventualCore f):=qm f
  let rank:=card (EventualCore f)-1
  have hcard:card (EventualCore f)=card (Fin (rank+1)):=by
    have hpos:0<card (EventualCore f):=Fintype.card_pos;rw[mL];omega
  let e:EventualCore f≃Fin (rank+1):=Fintype.equivOfCardEq hcard;let ord:mf (Fin (rank+1)):=xv e
  let φ : EventualCore f≃oqr (Fin (rank+1)) ord:=qam e
  let σB:qr (Fin (rank+1)) ord≃oqr (Fin (rank+1)) ord :=(φ.symm.trans (zi f)).trans φ
  { rank := rank
    ord:=ord
    aut :=
      { toFun := fun a => (σB ⟨a⟩).val
        invFun:=fun a=>(σB.symm ⟨a⟩).val
        left_inv:=fun a=>mT qr.val (σB.symm_apply_apply ⟨a⟩)
        right_inv:=fun a=>mT qr.val (σB.apply_symm_apply ⟨a⟩)
        map_rel_iff' := σB.map_rel_iff}}
private lemma zV {P : Type*} [mf P] [mi P] [mh P] (f : P →o P) :
  ∃ φ : EventualCore f≃oqr _ (q0 f).ord,
   ∀ x:EventualCore f, φ (eventualCoreMap f x)=xC _ (q0 f).aut (φ x):=by
 let X:=q0 f;let ft:mi (EventualCore f):=qj f;have hne:mh (EventualCore f):=qm f
 have hcard:@Fintype.card _ ft=card (Fin (X.rank+1)):=by
  have hpos:0<@Fintype.card _ ft:=@Fintype.card_pos _ ft hne
  rw[mL];change @Fintype.card _ ft=@Fintype.card _ ft-1+1;omega
 let e:EventualCore f≃Fin (X.rank+1):=@Fintype.equivOfCardEq _ _ ft _ hcard
 let φ : EventualCore f≃oqr (Fin (X.rank+1)) X.ord:=qam e;refine⟨φ, fun x => ?_⟩
 change φ (eventualCoreMap f x) = φ (zi f (φ.symm (φ x)));rw[φ.symm_apply_apply];rfl
private lemma z7 {P Q : Type*} [mf P] [mf Q] [mi P] [mi Q] [mh P] [mh Q]
    (f : P →o P) (g : Q →o Q) :
   m9 (q0 f) (q0 g)↔CoreAutEquiv f g:=by
 rw[qQ];obtain⟨φf,hφf⟩:=zV f;obtain⟨φg,hφg⟩:=zV g;constructor
 · rintro⟨ψ, hψ⟩;refine⟨(φf.trans ψ).trans φg.symm,fun x => φg.injective ?_⟩
   change φg (φg.symm (ψ (φf (eventualCoreMap f x)))) =
    φg (eventualCoreMap g (φg.symm (ψ (φf x))))
   rw[φg.apply_symm_apply,hφf,hψ, hφg, φg.apply_symm_apply]
 · rintro⟨θ, hθ⟩;refine⟨(φf.symm.trans θ).trans φg,fun a => ?_⟩
   change φg (θ (φf.symm (xC _ (q0 f).aut a))) =xC _ (q0 g).aut (φg (θ (φf.symm a)))
   rw[← φf.apply_symm_apply a,←hφf, φf.symm_apply_apply,hθ, hφg, φf.symm_apply_apply]
private noncomputable def x5 (e : nB nE) : FinPosAutClass :=
 Quot.mk m9 (q0 (q2 e.1.ord e.1.ord e.2))
private lemma qaz (e₁ e₂ : nB nE) (h : TraceRel nE e₁ e₂) : x5 e₁=x5 e₂:=by
 cases h with
 | @swap A B u v =>
  apply mt
  exact(z7 ((q2 B.ord A.ord v).comp (q2 A.ord B.ord u))
   ((q2 A.ord B.ord u).comp (q2 B.ord A.ord v))).mpr
   (q4 (q2 A.ord B.ord u) (q2 B.ord A.ord v))
private def xw (X : FinPosAut) : nA nE :=traceMap nE ⟨⟨X.rank,X.ord⟩,qH X.ord X.ord X.aut⟩
private lemma xf (X Y : FinPosAut) (h : m9 X Y) : xw X=xw Y:=by
 rcases h with ⟨φ, hφ⟩
 let A:nE:=⟨X.rank,X.ord⟩;let B:nE:=⟨Y.rank,Y.ord⟩
 let u:A⟶B :=
  @OrderHom.mk _ _ X.ord.toPreorder Y.ord.toPreorder
   (fun a => φ (X.aut a)) (fun _ _ hab => φ.map_rel_iff.mpr (X.aut.map_rel_iff.mpr hab))
 let v:B⟶A :=
  @OrderHom.mk _ _ Y.ord.toPreorder X.ord.toPreorder
   (fun b => φ.toEquiv.symm b) (fun b₁ b₂ hab=>by
    have h1:=hab;rw[← φ.toEquiv.apply_symm_apply b₁, ← φ.toEquiv.apply_symm_apply b₂] at h1
    exact φ.map_rel_iff.mp h1)
 have huv:(u≫v:A⟶A)=qH X.ord X.ord X.aut :=
  @OrderHom.ext _ _ X.ord.toPreorder X.ord.toPreorder _ _
   (funext fun a => φ.toEquiv.symm_apply_apply (X.aut a))
 have hvu:(v≫u:B⟶B)=qH Y.ord Y.ord Y.aut :=
  @OrderHom.ext _ _ Y.ord.toPreorder Y.ord.toPreorder _ _
   (funext fun b =>(hφ (φ.toEquiv.symm b)).trans (mT Y.aut (φ.toEquiv.apply_symm_apply b)))
 change traceMap nE ⟨A,qH X.ord X.ord X.aut⟩ =traceMap nE ⟨B,qH Y.ord Y.ord Y.aut⟩;rw[←huv,←hvu]
 exact mt (TraceRel.swap u v)
private lemma qaL : ∀(n : ℕ) (A:nE),A.rank=n → ∀ f:A⟶A,
      traceMap nE ⟨A,f⟩ =xw (q0 (q2 A.ord A.ord f)):=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA f;let fB:qr _ A.ord→oqr _ A.ord:=q2 A.ord A.ord f
    by_cases hsurj:mE fB
    · have hbij:mC fB :=(Finite.surjective_iff_bijective (f:=fB)).mp hsurj;let σB:=qD fB hbij
      let σ : @OrderIso _ _ A.ord.toLE A.ord.toLE :=
        { toFun := fun a => (σB ⟨a⟩).val
          invFun:=fun a=>(σB.symm ⟨a⟩).val
          left_inv:=fun a=>mT qr.val (σB.symm_apply_apply ⟨a⟩)
          right_inv:=fun a=>mT qr.val (σB.apply_symm_apply ⟨a⟩)
          map_rel_iff' := σB.map_rel_iff}
      let ψ : qr _ A.ord≃oEventualCore fB :=
        { toFun := fun x => ⟨x, fun k => Function.Surjective.iterate hsurj k x⟩
          invFun:=Subtype.val
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl
          map_rel_iff':=Iff.rfl}
      obtain⟨φ, hφ⟩:=zV fB
      exact xf ⟨A.rank,A.ord, σ⟩ (q0 fB) ((qQ _ _).mpr ⟨ψ.trans φ, fun a=>hφ (ψ a)⟩)
    · classical
      let S:=Set.range fB;have hne:mh S:=⟨⟨fB ⟨0⟩,⟨0⟩,rfl⟩⟩
      have hlt:card S<A.rank+1:=by
        have h1:card S<card (qr _ A.ord) :=
          Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
            (fun hs=>hsurj fun y=>let⟨⟨_,x,rfl⟩,hy⟩:=hs y;⟨x,hy⟩)
        have h2:card (qr _ A.ord)=A.rank+1 :=
          (mK ⟨qr.val,qr.mk,fun⟨_⟩=>rfl,fun _=>rfl⟩).trans (mL _)
        omega
      have hpos:0<card S:=Fintype.card_pos;let m:=card S-1
      have hcardS:card S=card (Fin (m+1)):=by rw[mL];omega
      let eS:S≃Fin (m+1):=Fintype.equivOfCardEq hcardS;let ordB:mf (Fin (m+1)):=xv eS
      let φS:S≃oqr (Fin (m+1)) ordB:=qam eS;let B:nE:=⟨m,ordB⟩
      let u:A⟶B :=
        @OrderHom.mk _ _ A.ord.toPreorder ordB.toPreorder (fun a=>(φS ⟨fB ⟨a⟩,⟨a⟩,rfl⟩).val)
          (fun _ _ h => φS.map_rel_iff.mpr (fB.monotone h))
      let v:B⟶A :=
        @OrderHom.mk _ _ ordB.toPreorder A.ord.toPreorder (fun b=>(φS.symm ⟨b⟩).1.val)
          (fun _ _ h => φS.symm.map_rel_iff.mpr (show (⟨_⟩:qr _ ordB)≤⟨_⟩ from h))
      have huv:(u≫v:A⟶A)=f :=
        @OrderHom.ext _ _ A.ord.toPreorder A.ord.toPreorder _ _ (funext fun a=>by
            change (φS.symm (φS ⟨fB ⟨a⟩,⟨a⟩,rfl⟩)).1.val=(fB ⟨a⟩).val
            rw[φS.symm_apply_apply])
      have hstep:traceMap nE ⟨A,f⟩=traceMap nE ⟨B,v≫u⟩:=by rw[←huv];exact mt (TraceRel.swap u v)
      rw[hstep,ih m (by omega) B rfl (v≫u)]
      apply xf
      apply (z7 (q2 ordB ordB (v≫u)) fB).mpr
      have hsw:=q4 (q2 A.ord ordB u) (q2 ordB A.ord v)
      have heq1:(q2 ordB A.ord v).comp (q2 A.ord ordB u)=fB:=by
        refine mX _ _ (funext fun x=>mT qr.mk ?_)
        exact mT (fun k:@OrderHom _ _ A.ord.toPreorder A.ord.toPreorder=>k x.val) huv
      rw[heq1] at hsw;exact xI hsw
private noncomputable def xq : nA nE≃FinPosAutClass where
  toFun:=Quot.lift x5 qaz
  invFun:=Quot.lift xw xf
  left_inv:=Quot.ind fun e=>(qaL e.1.rank e.1 rfl e.2).symm
  right_inv:=Quot.ind fun X=>by
    apply mt
    let fB:=q2 X.ord X.ord (qH X.ord X.ord X.aut)
    let ψ : EventualCore fB≃oqr _ X.ord :=
      { toFun := Subtype.val
        invFun:=fun a=>⟨a,fun k =>Function.Surjective.iterate (xC X.ord X.aut).surjective k a⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
        map_rel_iff':=Iff.rfl}
    obtain⟨φ, hφ⟩:=zV fB
    exact(qQ _ _).mpr ⟨φ.symm.trans ψ, fun a=>by
      change ψ (φ.symm (xC _ (q0 fB).aut a)) =xC X.ord X.aut (ψ (φ.symm a));have h1:=hφ (φ.symm a)
      rw[φ.apply_symm_apply] at h1;rw[←h1, φ.symm_apply_apply]
      rfl⟩

/-- Exact trace classification for the category `FinPosCat` of all finite nonempty posets. -/
theorem finPosCat_trace_equiv :
    (∀ X Y : FinPosAut,
      Quot.mk FinPosAutRel X = Quot.mk FinPosAutRel Y ↔ FinPosAutRel X Y) ∧
    (∃ Φ : CatTrace FinPosCat ≃ FinPosAutClass,
      (∀ X : FinPosAut,
        Φ (traceMap FinPosCat ⟨⟨X.rank, X.ord⟩,
          @OrderHom.mk _ _ X.ord.toPreorder X.ord.toPreorder X.aut
            (fun _ _ h => X.aut.map_rel_iff.mpr h)⟩) =
          Quot.mk FinPosAutRel X) ∧
      (∀ e₁ e₂ : CatEndo FinPosCat,
        traceMap FinPosCat e₁ = traceMap FinPosCat e₂ ↔
          @CoreAutEquiv (Fin (e₁.1.rank + 1)) (Fin (e₂.1.rank + 1))
            e₁.1.ord e₂.1.ord e₁.2 e₂.2)) := by
  refine⟨xP,xq,fun X=>xq.right_inv (Quot.mk m9 X), ?_⟩
  intro e₁ e₂;rw[←xq.apply_eq_iff_eq]
  exact(xP _ _).trans ((z7 _ _).trans (by
  have h_goal:=True.intro;clear h_goal
  have boxCore : ∀ e:nB nE,
      ∃ θ : EventualCore (q2 e.1.ord e.1.ord e.2) ≃@EventualCore (Fin (e.1.rank+1)) e.1.ord e.2,
        (∀ a b,@LE.le _ (@Subtype.instLE _ e.1.ord.toLE _) (θ a) (θ b)↔a≤b) ∧
        (∀ x,(θ x).1=x.1.val):=by
    intro e;let ef:@OrderHom _ _ e.1.ord.toPreorder e.1.ord.toPreorder:=e.2
    have hit : ∀(k : ℕ) (a:Fin (e.1.rank+1)),
        (((q2 e.1.ord e.1.ord e.2)^[k]) ⟨a⟩).val=((ef:_→_)^[k]) a:=by
      intro k
      induction k with
      | zero=>intro _;rfl
      | succ m ih =>
        intro a;rw[mA,mA,←ih];rfl
    let θ : EventualCore (q2 e.1.ord e.1.ord e.2) ≃@EventualCore (Fin (e.1.rank+1)) e.1.ord e.2 :=
      { toFun := fun x => ⟨x.1.val, fun k =>
          let⟨y,hy⟩:=x.2 k;⟨y.val,by rw[←hit,hy]⟩⟩
        invFun:=fun x=>⟨⟨x.1⟩,fun k =>
          let⟨y,hy⟩:=x.2 k;⟨⟨y⟩,mT qr.mk ((hit k y).trans hy)⟩⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl}
    exact⟨θ, fun _ _=>Iff.rfl,fun _=>rfl⟩
  obtain⟨θ₁,hr₁,hv₁⟩:=boxCore e₁;obtain⟨θ₂,hr₂,hv₂⟩:=boxCore e₂
  have hsym₁ : ∀ x,(θ₁.symm x).1.val=x.1:=fun x=>by rw[←hv₁, θ₁.apply_symm_apply]
  have hsym₂ : ∀ x,(θ₂.symm x).1.val=x.1:=fun x=>by rw[←hv₂, θ₂.apply_symm_apply]
  constructor
  · rintro⟨φ, hφ⟩
    refine⟨RelIso.mk ((θ₁.symm.trans φ.toEquiv).trans θ₂)
      (fun{a b}=>(hr₂ (φ (θ₁.symm a)) (φ (θ₁.symm b))).trans (φ.map_rel_iff.trans (by
        have h:=hr₁ (θ₁.symm a) (θ₁.symm b);rw[θ₁.apply_symm_apply, θ₁.apply_symm_apply] at h
        exact h.symm))),fun x=>mQ ?_⟩
    have hc:=mT (fun z=>z.1.val) (hφ (θ₁.symm x))
    change (θ₂ (φ (θ₁.symm (@eventualCoreMap _ e₁.1.ord e₁.2 x)))).1 =
      (show @OrderHom _ _ e₂.1.ord.toPreorder e₂.1.ord.toPreorder from e₂.2) (θ₂ (φ (θ₁.symm x))).1
    rw[hv₂,hv₂]
    have hstep:eventualCoreMap (q2 e₁.1.ord e₁.1.ord e₁.2) (θ₁.symm x) =
        θ₁.symm (@eventualCoreMap _ e₁.1.ord e₁.2 x) :=
      mQ (mT qr.mk (by
        change (show @OrderHom _ _ e₁.1.ord.toPreorder e₁.1.ord.toPreorder from e₁.2)
          (θ₁.symm x).1.val=(θ₁.symm _).1.val
        rw[hsym₁,hsym₁];rfl))
    rw[←hstep];exact hc
  · rintro⟨ψ, hψ⟩
    refine ⟨{ toEquiv := (θ₁.trans ψ.toEquiv).trans θ₂.symm
              map_rel_iff':=fun{a b}=>by
                have h:=hr₂ (θ₂.symm (ψ (θ₁ a))) (θ₂.symm (ψ (θ₁ b)))
                rw[θ₂.apply_symm_apply, θ₂.apply_symm_apply] at h
                exact h.symm.trans (ψ.map_rel_iff.trans (hr₁ a b))},
      fun x=>mQ (mT qr.mk ?_)⟩
    have hc:=mT Subtype.val (hψ (θ₁ x))
    change (θ₂.symm (ψ (θ₁ (eventualCoreMap _ x)))).1.val =
      (show @OrderHom _ _ e₂.1.ord.toPreorder e₂.1.ord.toPreorder from e₂.2)
        (θ₂.symm (ψ (θ₁ x))).1.val
    rw[hsym₂,hsym₂]
    have hstep : θ₁ (eventualCoreMap (q2 e₁.1.ord e₁.1.ord e₁.2) x) =
        @eventualCoreMap _ e₁.1.ord e₁.2 (θ₁ x) :=
      mQ (by
        let ef:@OrderHom _ _ e₁.1.ord.toPreorder e₁.1.ord.toPreorder:=e₁.2
        exact(hv₁ _).trans (mT ef (hv₁ x).symm))
    rw[hstep]
    exact hc))
private lemma qW {L : Type*} [mg L] [Finite L] (σ : L ≃o L) : σ = OrderIso.refl L:=by
 cases nonempty_fintype L
 classical
 ext x
 have hcard:(univ.filter (· < σ x)).card=(univ.filter (· < x)).card:=by
   apply Finset.card_bij (fun y _ => σ.toEquiv.symm y)
   · intro y hy;have hlt:y < σ x:=(Finset.mem_filter.mp hy).2;rw[← σ.apply_symm_apply y] at hlt
     exact Finset.mem_filter.mpr ⟨mI _, σ.lt_iff_lt.mp hlt⟩
   · intro _ _ _ _ h;exact σ.symm.injective h
   · intro z hz
     exact⟨σ z,Finset.mem_filter.mpr ⟨mI _,
      σ.lt_iff_lt.mpr (Finset.mem_filter.mp hz).2⟩, σ.toEquiv.symm_apply_apply z⟩
 rcases lt_trichotomy (σ x) x with hlt | heq | hgt
 · have hss:univ.filter (· < σ x) ⊂ univ.filter (· < x) :=
     Finset.ssubset_iff_of_subset
      (fun y hy=>Finset.mem_filter.mpr ⟨mI _,lt_trans (Finset.mem_filter.mp hy).2 hlt⟩) |>.mpr
      ⟨σ x,Finset.mem_filter.mpr ⟨mI _,hlt⟩,fun h=>lt_irrefl _ (Finset.mem_filter.mp h).2⟩
   exact absurd hcard (ne_of_lt (Finset.card_lt_card hss))
 · exact heq
 · have hss:univ.filter (· < x) ⊂ univ.filter (· < σ x) :=
     Finset.ssubset_iff_of_subset
      (fun y hy=>Finset.mem_filter.mpr ⟨mI _,lt_trans (Finset.mem_filter.mp hy).2 hgt⟩) |>.mpr
      ⟨x,Finset.mem_filter.mpr ⟨mI _,hgt⟩,fun h=>lt_irrefl _ (Finset.mem_filter.mp h).2⟩
   exact absurd hcard.symm (ne_of_lt (Finset.card_lt_card hss))
private lemma q9 {L : Type*} [mg L] [Finite L] (f : L →o L) (x : L) :
   (∀ k : ℕ, ∃ y:L,(f^[k]) y=x)↔f x=x:=by
 refine⟨fun hx => ?_,fun hx k=>⟨x, ?_⟩⟩
 · exact mT Subtype.val (mT (fun σ : EventualCore f≃oEventualCore f => σ ⟨x,hx⟩) (qW (zi f)))
 · induction k with
   | zero=>rfl
   | succ m ih=>rw[mA,ih,hx]

/-- Cardinality `|Fix(f)|` of the fixed-point set of a monotone endomorphism `f` of `[n]`. -/
def simplexFixCard {n : ℕ} (f : Fin (n + 1) →o Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n + 1) => f x = x)).card

private lemma zL {n : ℕ} (f : Fin (n + 1) →o Fin (n + 1)) : 0<simplexFixCard f:=by
 obtain⟨⟨x,hx⟩⟩:=qm f;exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨mI _,(q9 f x).mp hx⟩⟩
private lemma xJ {n : ℕ} (f : Fin (n + 1) →o Fin (n + 1)) :
    simplexFixCard f=@Fintype.card (EventualCore f) (qj f):=by
  change (univ.filter (fun x:Fin (n+1)=>f x=x)).card=_;rw[←Fintype.card_coe]
  exact @Fintype.card_congr _ _ _ (qj f)
    { toFun := fun x => ⟨x.1, (q9 f x.1).mpr (Finset.mem_filter.mp x.2).2⟩
      invFun:=fun x=>⟨x.1,Finset.mem_filter.mpr ⟨mI _,(q9 f x.1).mp x.2⟩⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
private lemma xQ (e₁ e₂ : nB m5) (h : TraceRel m5 e₁ e₂) :
  (⟨simplexFixCard e₁.2,zL e₁.2⟩ : ℕ+) =⟨simplexFixCard e₂.2,zL e₂.2⟩:=by
 cases h with
 | @swap A B u v =>
  apply mQ
  let u':Fin (A.len+1)→oFin (B.len+1):=u;let v':Fin (B.len+1)→oFin (A.len+1):=v
  change simplexFixCard (v'.comp u')=simplexFixCard (u'.comp v');rw[xJ,xJ]
  rcases q4 u' v' with ⟨φ, _⟩
  exact @Fintype.card_congr _ _ (qj _) (qj _) φ.toEquiv
private lemma zu : ∀(n : ℕ) (f:Fin (n+1)→oFin (n+1)),traceMap m5 ⟨⟨n⟩,f⟩ =
    traceMap m5 ⟨(⟨simplexFixCard f-1⟩:m5), 𝟙 (⟨simplexFixCard f-1⟩:m5)⟩:=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro f
  by_cases hsurj:mE f
  · have hbij:mC f:=(Finite.surjective_iff_bijective (f:=f)).mp hsurj
    have hid:f=OrderHom.id:=mX _ _ (funext fun x =>
     mT (fun σ : Fin (n+1)≃oFin (n+1) => σ x) (qW (qD f hbij)))
    subst hid
    have hcnt:simplexFixCard (OrderHom.id:Fin (n+1)→oFin (n+1))-1=n:=by
     have hf:univ.filter (fun x:Fin (n+1)=>x=x)=univ :=filter_true_of_mem fun _ _=>rfl
     change (univ.filter (fun x:Fin (n+1)=>x=x)).card-1=n
     rw[hf,card_univ,mL,add_tsub_cancel_right]
    rw[hcnt];rfl
  · let S:Finset (Fin (n+1)):=univ.image f
    have hpos:0<S.card :=Finset.card_pos.mpr ⟨f 0,Finset.mem_image_of_mem f (mI 0)⟩
    have hlt:S.card<n+1:=by
     apply ml ((mU S).trans (le_of_eq (mL _)))
     intro heq;have huniv:S=univ :=Finset.eq_univ_of_card S (heq.trans (mL _).symm)
     exact hsurj fun y =>
      let⟨x,_,hx⟩:=Finset.mem_image.mp (huniv▸mI y);⟨x,hx⟩
    let m:=S.card-1
    let φ : Fin (m+1)≃oS:=S.orderIsoOfFin (by omega)
    let u:(⟨n⟩:m5)⟶⟨m⟩ :=
     ⟨fun x => φ.toEquiv.symm ⟨f x,Finset.mem_image_of_mem f (mI x)⟩,
      fun _ _ h => φ.symm.map_rel_iff.mpr (f.monotone h)⟩
    let v:(⟨m⟩:m5)⟶⟨n⟩ :=⟨fun i=>(φ i).1,fun _ _ h => φ.map_rel_iff.mpr h⟩
    have huv:(u≫v:(⟨n⟩:m5)⟶⟨n⟩)=f :=
     mX _ _ (funext fun x =>mT Subtype.val (φ.apply_symm_apply ⟨f x,_⟩))
    have hsw:traceMap m5 ⟨⟨n⟩,f⟩=traceMap m5 ⟨⟨m⟩,v≫u⟩:=by rw[←huv];exact mt (TraceRel.swap u v)
    have hfc:simplexFixCard (v≫u)=simplexFixCard f:=by
     rw[←huv];exact mT Subtype.val (xQ _ _ (TraceRel.swap u v)).symm
    rw[hsw,ih m (by omega) (v≫u),hfc]
private def qV : nA m5 ≃ ℕ+ where
 toFun:=Quot.lift (fun e=>⟨simplexFixCard e.2,zL e.2⟩) xQ
 invFun k:=traceMap m5 ⟨(⟨(k : ℕ)-1⟩:m5), 𝟙 (⟨(k : ℕ)-1⟩:m5)⟩
 left_inv:=Quot.ind fun e=>(zu e.1.len e.2).symm
 right_inv k:=mQ (by
  have hf:univ.filter (fun x:Fin ((k : ℕ)-1+1)=>x=x)=univ :=filter_true_of_mem fun _ _=>rfl
  change (univ.filter (fun x:Fin ((k : ℕ)-1+1)=>x=x)).card=(k : ℕ);rw[hf,card_univ,mL]
  exact Nat.sub_add_cancel k.2)

/-- Exact trace classification for the ordinary simplex category `SimplexCat` via positive
fixed-point cardinality onto `PNat`, together with failure of transitivity of one-step
primary conjugacy inside `End([2])`. -/
theorem simplexCat_trace_equiv_pnat :
    (∀ (n : ℕ) (f : Fin (n + 1) →o Fin (n + 1)),
      1 ≤ simplexFixCard f ∧
      (∀ x : Fin (n + 1), (∀ k : ℕ, ∃ y, (f^[k]) y = x) ↔ f x = x) ∧
      eventualCoreMap f = OrderHom.id) ∧
    (∃ Φ : CatTrace SimplexCat ≃ ℕ+,
      ∀ e : CatEndo SimplexCat, (Φ (traceMap SimplexCat e) : ℕ) = simplexFixCard e.2) ∧
    (∀ e₁ e₂ : CatEndo SimplexCat,
      traceMap SimplexCat e₁ = traceMap SimplexCat e₂ ↔
        simplexFixCard e₁.2 = simplexFixCard e₂.2) ∧
    (∃ f g h : Fin 3 →o Fin 3,
      (∃ u v : Fin 3 →o Fin 3, f = u.comp v ∧ g = v.comp u) ∧
      (∃ u v : Fin 3 →o Fin 3, g = u.comp v ∧ h = v.comp u) ∧
      ¬ (∃ u v : Fin 3 →o Fin 3, f = u.comp v ∧ h = v.comp u)) := by
 refine⟨fun n f=>⟨zL f,q9 f,mX _ _ (funext fun x=>mQ ((q9 f x.1).mp x.2))⟩,⟨qV,fun _=>rfl⟩,
   fun e₁ e₂=>(qV.apply_eq_iff_eq.symm).trans Subtype.ext_iff, ?_⟩
 let f:Fin 3→oFin 3 :=⟨fun i=>if i.1=2 then 1 else 0,fun a b hab=>by
    have hle:a.1≤b.1:=hab;change (if a.1=2 then (1:Fin 3) else 0)≤(if b.1=2 then 1 else 0)
    by_cases ha:a.1=2 <;> by_cases hb:b.1=2
    · rw[if_pos ha,if_pos hb]
    · omega
    · rw[if_neg ha,if_pos hb];exact mV _
    · rw[if_neg ha,if_neg hb]⟩
 let w:Fin 3→oFin 3 :=⟨fun i=>if i.1=0 then 0 else 1,fun a b hab=>by
    have hle:a.1≤b.1:=hab;change (if a.1=0 then (0:Fin 3) else 1)≤(if b.1=0 then 0 else 1)
    by_cases ha:a.1=0 <;> by_cases hb:b.1=0
    · rw[if_pos ha,if_pos hb]
    · rw[if_pos ha,if_neg hb];exact mV _
    · omega
    · rw[if_neg ha,if_neg hb]⟩
 let g:Fin 3→oFin 3:=OrderHom.const _ 0;let h:Fin 3→oFin 3:=OrderHom.const _ 2
 refine⟨f,g,h,⟨w,f, ?_, ?_⟩,⟨g,h, ?_, ?_⟩, ?_⟩
 · refine mX _ _ (funext fun i => ?_);fin_cases i <;> rfl
 · refine mX _ _ (funext fun i => ?_);fin_cases i <;> rfl
 · refine mX _ _ (funext fun i => ?_);fin_cases i <;> rfl
 · refine mX _ _ (funext fun i => ?_);fin_cases i <;> rfl
 · rintro⟨u,v,hfg,hgf⟩;have hf0:u (v 0)=0:=(mT (fun k:Fin 3→oFin 3=>k 0) hfg).symm
   have hf2:u (v 2)=1:=(mT (fun k:Fin 3→oFin 3=>k 2) hfg).symm
   have hh0:v (u 0)=2:=(mT (fun k:Fin 3→oFin 3=>k 0) hgf).symm
   have hvlt:(v 0).1<(v 2).1:=by
    have hle:(v 0).1≤(v 2).1:=v.monotone (mV 2)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · rw[me heq] at hf0
      exact absurd (mT Fin.val (hf0.symm.trans hf2)) (by omega)
   have hu0pos:0<(u 0).1:=by
    by_cases hz:(u 0).1=0
    · have hu0:u 0=0:=me hz;rw[hu0] at hh0
      have:(v 0).1=2:=mT Fin.val hh0
      omega
    · omega
   have hge:(u 0).1≤(u (v 0)).1:=u.monotone (mV (v 0))
   have:(u (v 0)).1=0:=mT Fin.val hf0
   omega
/-! ## Section 2: Order Dimension Two, Banaschewski Retraction, and the Karoubi Envelope -/

/-- Dushnik-Miller order dimension at most `2`: the partial order is the intersection of two
linear orders on the same carrier. -/
def IsOrderDimLeTwo (K : Type*) [PartialOrder K] : Prop :=
  ∃ L₁ L₂ : LinearOrder K,
    ∀ x y : K, x ≤ y ↔ (@LE.le K L₁.toLE x y ∧ @LE.le K L₂.toLE x y)
private abbrev mx := IsOrderDimLeTwo

private lemma xl (K : Type*) [mg K] : mx K :=
 ⟨inferInstance,inferInstance,fun _ _=>and_self_iff.symm⟩
private lemma qb (A B : Type*) [mg A] [mg B] : mx (A×B):=by
 classical
 let e₁:A×B≃A ×ₗ B:=toLex;let e₂:A×B≃B ×ₗ A:=(Equiv.prodComm A B).trans toLex
 refine⟨LinearOrder.lift' e₁ e₁.injective,LinearOrder.lift' e₂ e₂.injective,fun x y => ?_⟩
 change (x.1≤y.1∧x.2≤y.2)↔(toLex x≤toLex y∧toLex x.swap≤toLex y.swap)
 rw[Prod.Lex.le_iff,Prod.Lex.le_iff];dsimp only[Prod.swap];constructor
 · rintro⟨h1,h2⟩
   exact⟨(lt_or_eq_of_le h1).imp_right fun h=>⟨h,h2⟩,(lt_or_eq_of_le h2).imp_right fun h=>⟨h,h1⟩⟩
 · rintro⟨h1 | ⟨h1,h2⟩,h3 | ⟨h3,_⟩⟩
   · exact⟨mo h1,mo h3⟩
   · exact⟨mo h1,le_of_eq h3⟩
   · exact⟨le_of_eq h1,mo h3⟩
   · exact⟨le_of_eq h1,h2⟩
private lemma qd {K P : Type*} [mf K] [mf P] (ι : K ↪o P) (hP : mx P) : mx K:=by
 classical
 rcases hP with ⟨L₁,L₂,hiff⟩
 refine⟨@LinearOrder.lift' K P L₁ ι ι.injective,
  @LinearOrder.lift' K P L₂ ι ι.injective,fun x y => ?_⟩
 rw[← ι.map_rel_iff,hiff];rfl
private lemma q1 {α : Type*} (L : Lattice α) : @IsOrderDimLeTwo α L.toPartialOrder↔mx (qf α L):=by
 let e : α ≃ qf α L:=⟨qf.mk,qf.val,fun _=>rfl,fun⟨_⟩=>rfl⟩
 have hemb1:@OrderEmbedding α (qf α L) L.toLE _ :=
  {toEmbedding:=e.toEmbedding,map_rel_iff':=Iff.rfl}
 have hemb2:@OrderEmbedding (qf α L) α _ L.toLE :=
  {toEmbedding:=e.symm.toEmbedding,map_rel_iff':=Iff.rfl}
 exact⟨fun h=>@qd (qf α L) α _ L.toPartialOrder hemb2 h,
  fun h=>@qd α (qf α L) L.toPartialOrder _ hemb1 h⟩

/-- Canonical lattice structure inherited by any monotone retract of a lattice. -/
abbrev latticeOfRetract {K P : Type*} [PartialOrder K] [Lattice P]
    (ι : K →o P) (r : P →o K) (hri : ∀ k : K, r (ι k) = k) : Lattice K where
  sup a b := r (ι a ⊔ ι b)
  le_sup_left a _ := Eq.trans_le (hri a).symm (r.monotone le_sup_left)
  le_sup_right _ b := Eq.trans_le (hri b).symm (r.monotone le_sup_right)
  sup_le _ _ c hac hbc :=
    (r.monotone (sup_le (ι.monotone hac) (ι.monotone hbc))).trans_eq (hri c)
  inf a b := r (ι a ⊓ ι b)
  inf_le_left a _ := (r.monotone inf_le_left).trans_eq (hri a)
  inf_le_right _ b := (r.monotone inf_le_right).trans_eq (hri b)
  le_inf a _ _ hab hac :=
    Eq.trans_le (hri a).symm (r.monotone (le_inf (ι.monotone hab) (ι.monotone hac)))

private noncomputable abbrev xm (K : Type*) [Lattice K] [mi K]
    [mh K] : BoundedOrder K where
 top:=univ.sup' Finset.univ_nonempty id
 le_top x:=le_sup' id (mI x)
 bot:=univ.inf' Finset.univ_nonempty id
 bot_le x:=inf'_le id (mI x)
private lemma xW {P : Type*} [mf P] [Finite P] (f : P →o P) :
  ∃ r:P→oEventualCore f, ∀ x:EventualCore f,r x.1=x:=by
 obtain⟨e,_,hee,_,hfix,_⟩:=zf f
 have he : ∀ p:P, ∀ k : ℕ, ∃ y:P,(f^[k]) y=e p :=fun p=>(hfix (e p)).mp (mT (fun q:P→oP=>q p) hee)
 exact⟨⟨fun p=>⟨e p,he p⟩,fun _ _ h=>e.monotone h⟩,fun x=>mQ ((hfix x.1).mpr x.2)⟩
private noncomputable abbrev qz {P : Type*} [Lattice P] [Finite P]
    (f : P →o P) : Lattice (EventualCore f) :=
 latticeOfRetract ⟨Subtype.val,fun _ _ h=>h⟩ (Classical.choose (xW f))
  (Classical.choose_spec (xW f))

/-- Every grid `[n] x [m]` and every `Delta2PrimeCarrier` has Dushnik-Miller order dimension at
most `2`; every eventual image in `Delta2` or `Delta2Prime` is a finite nonempty lattice of order
dimension at most `2`; and such a retract need not be a sublattice of `[n] x [m]` (witnessed by
the `5`-element diamond `M_3` inside `[2] x [2]`). -/
theorem grid_orderDimLeTwo_and_retract_lattice :
    (∀ p : ℕ × ℕ, IsOrderDimLeTwo (SimplexGrid p)) ∧
    (∀ s : ℕ ⊕ (ℕ × ℕ), IsOrderDimLeTwo (Delta2PrimeCarrier s)) ∧
    (∀ {K P : Type*} [PartialOrder K] [PartialOrder P],
      (K ↪o P) → IsOrderDimLeTwo P → IsOrderDimLeTwo K) ∧
    (∀ (p : ℕ × ℕ) (f : SimplexGrid p →o SimplexGrid p),
      (∃ L : Lattice (EventualCore f), ∀ x y : EventualCore f, @LE.le _ L.toLE x y ↔ x ≤ y) ∧
      IsOrderDimLeTwo (EventualCore f)) ∧
    (∃ e : SimplexGrid (2, 2) →o SimplexGrid (2, 2),
      e.comp e = e ∧
      ∃ a b : EventualCore e, ¬ (∀ k, ∃ y, (e^[k]) y = a.1 ⊔ b.1)) := by
 refine⟨fun p=>qb (Fin (p.1+1)) (Fin (p.2+1)), ?_,fun ι hP=>qd ι hP, ?_, ?_⟩
 · intro s
   cases s with
   | inl n=>exact xl (Fin (n+1))
   | inr p=>exact qb (Fin (p.1+1)) (Fin (p.2+1))
 · intro p f;exact⟨⟨qz f,fun _ _=>Iff.rfl⟩,qd (OrderEmbedding.subtype _) (qb _ _)⟩
 · let e:m6 (2,2)→om6 (2,2) :=
    ⟨fun x =>if x.1.1+x.2.1<2 then (0,0) else if x.1.1+x.2.1=2 then x else (2,2),fun a b hab=>by
        have h1:a.1.1≤b.1.1:=hab.1;have h2:a.2.1≤b.2.1:=hab.2;dsimp only
        split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
        · exact le_rfl
        · exact⟨mV _,mV _⟩
        · exact⟨mV _,mV _⟩
        · omega
        · exact hab
        · exact⟨by change a.1.1≤2;omega,by change a.2.1≤2;omega⟩
        · omega
        · omega
        · exact le_rfl⟩
   have hee:e.comp e=e:=mX _ _ (funext fun x=>by
    by_cases h1:x.1.1+x.2.1<2
    · have hx:e x=(0,0):=if_pos h1;change e (e x)=e x;rw[hx];rfl
    · by_cases h2:x.1.1+x.2.1=2
      · have hx:e x=x:=by
         change (if x.1.1+x.2.1<2 then (0,0) else if x.1.1+x.2.1=2 then x else (2,2))=x
         rw[if_neg h1,if_pos h2]
        change e (e x)=e x;rw[hx,hx]
      · have hx:e x=(2,2):=by
         change (if x.1.1+x.2.1<2 then (0,0) else if x.1.1+x.2.1=2 then x else (2,2))=(2,2)
         rw[if_neg h1,if_neg h2]
        change e (e x)=e x;rw[hx];rfl)
   have hfix_mem : ∀ x:m6 (2,2),e x=x → ∀ k, ∃ y,(e^[k]) y=x:=by
    intro x hx k;refine⟨x, ?_⟩
    induction k with
    | zero=>rfl
    | succ m ih=>rw[mA,ih,hx]
   refine⟨e,hee,⟨(2,0),hfix_mem (2,0) rfl⟩,⟨(1,1),hfix_mem (1,1) rfl⟩, ?_⟩
   intro hmem
   rcases hmem 1 with ⟨y,hy⟩
   have hsup:((2,0):m6 (2,2))⊔(1,1)=(2,1):=rfl;rw[hsup,Function.iterate_one] at hy
   have hsum:(e y).1.1+(e y).2.1≠3:=by
    change (if y.1.1+y.2.1<2 then ((0,0):m6 (2,2)) else if y.1.1+y.2.1=2 then y else (2,2)).1.1 +
      (if y.1.1+y.2.1<2 then ((0,0):m6 (2,2))
      else if y.1.1+y.2.1=2 then y else (2,2)).2.1≠3
    split_ifs with h1 h2
    · change 0+0≠3;omega
    · omega
    · change 2+2≠3;omega
   exact hsum (by rw[hy];rfl)

/-- Banaschewski monotone retraction `r : P -> K` for any order-embedding of a finite bounded
lattice `K` into an arbitrary poset `P`. -/
noncomputable def banaschewskiRetraction {K P : Type*} [Lattice K] [OrderBot K] [Fintype K]
    [PartialOrder P] (ι : K ↪o P) : P →o K where
  toFun p :=
    (@Finset.filter K (fun k => ι k ≤ p) (fun _ => Classical.dec _) Finset.univ).sup id
  monotone' _ _ hp :=
    Finset.sup_mono fun _ hk =>
      letI := fun a : K => Classical.dec (ι a ≤ _)
      (@Finset.mem_filter K _ (fun _ => Classical.dec _) _ _).mpr
        ⟨Finset.mem_univ _,
          le_trans ((@Finset.mem_filter K _ (fun _ => Classical.dec _) _ _).mp hk).2 hp⟩

private lemma xh {K P : Type*} [Lattice K] [OrderBot K] [mi K] [mf P] (ι : K ↪o P) (k : K) :
   banaschewskiRetraction ι (ι k)=k:=by
 let d:DecidablePred (fun a:K => ι a ≤ ι k):=fun _=>Classical.dec _
 change (@Finset.filter K (fun a => ι a ≤ ι k) d univ).sup id=k;apply mS
 · apply Finset.sup_le
   intro a ha;exact ι.map_rel_iff.mp ((@Finset.mem_filter K _ d _ _).mp ha).2
 · exact Finset.le_sup (f:=id) ((@Finset.mem_filter K _ d _ _).mpr ⟨mI k,le_rfl⟩)
private noncomputable def zM {K P : Type*} [Lattice K] [mi K] [mh K] [mf P] (ι : K ↪o P) : P→oK :=
 letI:BoundedOrder K:=xm K
 banaschewskiRetraction ι
private lemma zv {K P : Type*} [Lattice K] [mi K] [mh K] [mf P] (ι : K ↪o P) (k : K) :
  zM ι (ι k)=k:=by
 let b:BoundedOrder K:=xm K;exact @xh K P _ b.toOrderBot _ _ ι k
private lemma zp {K : Type*} [mf K] [mi K] [mh K] (hK : mx K) (n : ℕ) (hn : card K = n + 1) :
    mh (K ↪o m6 (n,n)):=by
  classical
  rcases hK with ⟨L₁,L₂,hiff⟩
  let linBox : ∀ L:mg K,mg (qr K L.toPartialOrder):=fun L =>
    { (inferInstance:mf (qr K L.toPartialOrder)) with
      le_total:=fun a b=>@LinearOrder.le_total K L a.val b.val
      toDecidableLE:=fun _ _=>Classical.dec _}
  have hc1:card (qr K L₁.toPartialOrder)=n+1 :=(mK ⟨qr.val,qr.mk,fun⟨_⟩=>rfl,fun _=>rfl⟩).trans hn
  have hc2:card (qr K L₂.toPartialOrder)=n+1 :=(mK ⟨qr.val,qr.mk,fun⟨_⟩=>rfl,fun _=>rfl⟩).trans hn
  let φ₁:=(@Fintype.orderIsoFinOfCardEq _ (linBox L₁) _ (n+1) hc1).symm
  let φ₂:=(@Fintype.orderIsoFinOfCardEq _ (linBox L₂) _ (n+1) hc2).symm
  refine ⟨{ toFun := fun k => (φ₁ ⟨k⟩, φ₂ ⟨k⟩)
            inj':=fun _ _ h=>mT qr.val (φ₁.injective (mT Prod.fst h))
            map_rel_iff':=fun{a b} => ?_}⟩
  change (φ₁ ⟨a⟩ ≤ φ₁ ⟨b⟩ ∧ φ₂ ⟨a⟩ ≤ φ₂ ⟨b⟩)↔a≤b;rw[φ₁.map_rel_iff, φ₂.map_rel_iff]
  exact(hiff a b).symm

/-- A finite nonempty lattice of Dushnik-Miller order dimension at most `2` (on standard carrier
`Fin (rank + 1)`) equipped with an order-automorphism. -/
structure PlanarLatticeAut : Type where
  /-- One less than the cardinality of the underlying lattice. -/
  rank : ℕ
  /-- Finite lattice structure on `Fin (rank + 1)`. -/
  lat : Lattice (Fin (rank + 1))
  /-- Proof that the lattice has Dushnik-Miller order dimension at most `2`. -/
  dim : @IsOrderDimLeTwo (Fin (rank + 1)) lat.toPartialOrder
  /-- Order-automorphism of the lattice. -/
  aut : @OrderIso (Fin (rank + 1)) (Fin (rank + 1)) lat.toLE lat.toLE
private abbrev mu := PlanarLatticeAut

/-- Equivariant order-isomorphism between two finite dimension-at-most-`2` lattice
automorphisms. -/
def PlanarLatticeAutRel (X Y : PlanarLatticeAut) : Prop :=
  ∃ φ : @OrderIso (Fin (X.rank + 1)) (Fin (Y.rank + 1)) X.lat.toLE Y.lat.toLE,
    ∀ a : Fin (X.rank + 1), φ (X.aut a) = Y.aut (φ a)
private abbrev mv := PlanarLatticeAutRel

/-- The set of equivariant order-isomorphism classes of finite nonempty lattices of
Dushnik-Miller order dimension at most `2` equipped with an order-automorphism. -/
def PlanarLatticeAutClass : Type :=
  Quot PlanarLatticeAutRel
private abbrev mw := PlanarLatticeAutClass

/-- Predicate asserting that `c : PlanarLatticeAutClass` is represented by an equivariant
order-isomorphism from the eventual image of `f` onto a member of `c`. -/
def CoreRepresents {P : Type*} [PartialOrder P] (f : P →o P)
    (c : PlanarLatticeAutClass) : Prop :=
  ∃ X : PlanarLatticeAut,
    Quot.mk PlanarLatticeAutRel X = c ∧
      ∃ φ : @OrderIso (EventualCore f) (Fin (X.rank + 1)) inferInstance X.lat.toLE,
        ∀ x : EventualCore f, φ (eventualCoreMap f x) = X.aut (φ x)

private lemma qT (X Y : mu) : mv X Y ↔
      ∃ ψ : qf _ X.lat≃oqf _ Y.lat, ∀ a:qf _ X.lat, ψ (zn X.lat X.aut a)=zn Y.lat Y.aut (ψ a):=by
  constructor
  · rintro⟨φ, hφ⟩
    exact ⟨{ toFun := fun a => ⟨φ a.val⟩
             invFun:=fun b=>⟨φ.toEquiv.symm b.val⟩
             left_inv:=fun a=>mT qf.mk (φ.toEquiv.symm_apply_apply a.val)
             right_inv:=fun b=>mT qf.mk (φ.toEquiv.apply_symm_apply b.val)
             map_rel_iff' := φ.map_rel_iff},
      fun a=>mT qf.mk (hφ a.val)⟩
  · rintro⟨ψ, hψ⟩
    exact ⟨{ toFun := fun a => (ψ ⟨a⟩).val
             invFun:=fun b=>(ψ.symm ⟨b⟩).val
             left_inv:=fun a=>mT qf.val (ψ.symm_apply_apply ⟨a⟩)
             right_inv:=fun b=>mT qf.val (ψ.apply_symm_apply ⟨b⟩)
             map_rel_iff' := ψ.map_rel_iff},
      fun a=>mT qf.val (hψ ⟨a⟩)⟩
private lemma qak : Equivalence mv where
 refl X:=(qT X X).mpr ⟨OrderIso.refl _,fun _=>rfl⟩
 symm {X Y} h:=by
  rcases (qT X Y).mp h with ⟨ψ, hψ⟩
  exact(qT Y X).mpr
   ⟨ψ.symm,fun b => ψ.injective (by
    rw[ψ.apply_symm_apply]
    exact((hψ (ψ.symm b)).trans (mT _ (ψ.apply_symm_apply b))).symm)⟩
 trans {X Y Z} h₁ h₂:=by
  rcases (qT X Y).mp h₁ with ⟨ψ₁,hψ₁⟩
  rcases (qT Y Z).mp h₂ with ⟨ψ₂,hψ₂⟩
  exact(qT X Z).mpr ⟨ψ₁.trans ψ₂,fun a=>by
    exact(mT ψ₂ (hψ₁ a)).trans (hψ₂ (ψ₁ a))⟩
private lemma qq (X Y : mu) : Quot.mk mv X=Quot.mk mv Y↔mv X Y :=⟨qar qak,mt⟩
private lemma qaG {K P : Type*} [mf K] [mf P]
    (ι : K ↪o P) (r : P →o K) (hri : ∀ k : K, r (ι k) = k) (σ : K ≃o K) :
    ∃ φ : EventualCore (ι.toOrderHom.comp ((σ.toOrderEmbedding.toOrderHom).comp r))≃oK,
      ∀ x, φ (eventualCoreMap _ x) = σ (φ x):=by
  let f:P→oP := ι.toOrderHom.comp ((σ.toOrderEmbedding.toOrderHom).comp r)
  have hiter : ∀(m : ℕ) (k:K),(f^[m]) (ι k) = ι ((σ^[m]) k):=by
    intro m
    induction m with
    | zero=>intro _;rfl
    | succ t ih =>
      intro k;rw[mA,ih,mA];change ι (σ (r (ι ((σ^[t]) k)))) = ι (σ ((σ^[t]) k));rw[hri]
  have hcan : ∀(t : ℕ) (a:K),(σ^[t]) ((σ.symm^[t]) a)=a:=by
    intro t
    induction t with
    | zero=>intro _;rfl
    | succ s ihs =>
      intro a;rw[mA,mB,ihs];exact σ.apply_symm_apply a
  have hmem : ∀ p:P,(∀ m : ℕ, ∃ y:P,(f^[m]) y=p) ↔ ∃ k:K, ι k=p :=
    fun p=>⟨fun hp=>let⟨y,hy⟩:=hp 1;⟨σ (r y),hy⟩,
      fun⟨k,hk⟩ m=>⟨ι ((σ.symm^[m]) k),by rw[hiter,hcan,hk]⟩⟩
  refine ⟨{ toFun := fun x => r x.1
            invFun:=fun k=>⟨ι k,(hmem (ι k)).mpr ⟨k,rfl⟩⟩
            left_inv:=fun x=>by
              rcases (hmem x.1).mp x.2 with ⟨k,hk⟩
              exact mQ (by change ι (r x.1)=x.1;rw[←hk,hri])
            right_inv:=hri
            map_rel_iff':=fun{a b}=>by
              rcases (hmem a.1).mp a.2 with ⟨ka,hka⟩
              rcases (hmem b.1).mp b.2 with ⟨kb,hkb⟩
              change r a.1≤r b.1↔a.1≤b.1
              rw[←hka,←hkb,hri,hri, ι.map_rel_iff]},
    fun x=>hri (σ (r x.1))⟩
private lemma xK {n : ℕ} (L : Lattice (Fin (n + 1))) : card (qf (Fin (n+1)) L)=n+1 :=
 (mK ⟨qf.val,qf.mk,fun⟨_⟩=>rfl,fun _=>rfl⟩).trans (mL _)
private lemma qan (X : mu) : ∃ f:m6 (X.rank,X.rank)→om6 (X.rank,X.rank),
      CoreRepresents f (Quot.mk mv X):=by
  have hdimB:mx (qf _ X.lat):=(q1 X.lat).mp X.dim;obtain⟨ι⟩:=zp hdimB X.rank (xK X.lat);let r:=zM ι
  let σB:=zn X.lat X.aut
  let f:m6 (X.rank,X.rank)→om6 (X.rank,X.rank) :=
    ι.toOrderHom.comp ((σB.toOrderEmbedding.toOrderHom).comp r)
  obtain⟨φ, hφ⟩:=qaG ι r (zv ι) σB
  refine⟨f,X,rfl,
    { toFun := fun x => (φ x).val
      invFun:=fun a => φ.toEquiv.symm ⟨a⟩
      left_inv:=fun x => φ.toEquiv.symm_apply_apply x
      right_inv:=fun a=>mT qf.val (φ.toEquiv.apply_symm_apply ⟨a⟩)
      map_rel_iff' := φ.map_rel_iff},
    fun x=>mT qf.val (hφ x)⟩

/-- Banaschewski lattice retraction theorem and exact characterization of finite nonempty grid
retracts (and realized eventual cores in `Delta2`) as finite nonempty lattices of Dushnik-Miller
order dimension at most `2`. -/
theorem banaschewski_retraction_and_grid_realization :
    (∀ (K P : Type*) [Lattice K] [OrderBot K] [Fintype K] [PartialOrder P]
      (ι : K ↪o P) (k : K),
      banaschewskiRetraction ι (ι k) = k) ∧
    (∀ (K : Type*) [PartialOrder K] [Fintype K] [Nonempty K],
      (∃ (p : ℕ × ℕ) (ι : K →o SimplexGrid p) (r : SimplexGrid p →o K),
        ∀ k : K, r (ι k) = k) ↔
      ((∃ L : Lattice K, ∀ x y : K, @LE.le K L.toLE x y ↔ x ≤ y) ∧ IsOrderDimLeTwo K)) ∧
    (∀ X : PlanarLatticeAut,
      ∃ f : SimplexGrid (X.rank, X.rank) →o SimplexGrid (X.rank, X.rank),
        CoreRepresents f (Quot.mk PlanarLatticeAutRel X)) := by
  refine⟨fun _ _ _ _ _ _ ι k=>xh ι k, ?_,qan⟩
  intro K instK _ _;constructor
  · rintro⟨p, ι, r,hri⟩
    have hemb:K ↪o m6 p :=
      { toFun := ι
        inj':=fun a b h=>by rw[←hri a,←hri b,h]
        map_rel_iff':=fun{a b} =>
          ⟨fun h=>by have hm:r (ι a)≤r (ι b):=r.monotone h;rwa[hri a,hri b] at hm,
           fun h => ι.monotone h⟩}
    exact⟨⟨latticeOfRetract ι r hri,fun _ _=>Iff.rfl⟩,qd hemb (qb _ _)⟩
  · rintro⟨⟨L,hL⟩,hdim⟩
    have hdimB:mx (qf K L) :=
      qd
        { toFun := qf.val
          inj':=fun⟨_⟩ ⟨_⟩ h=>mT qf.mk h
          map_rel_iff':=(hL _ _).symm} hdim
    have hpos:0<card K:=Fintype.card_pos;let n:=card K-1
    have hcardB:card (qf K L)=n+1:=by
      have hc:card (qf K L)=card K :=mK ⟨qf.val,qf.mk,fun⟨_⟩=>rfl,fun _=>rfl⟩;omega
    obtain⟨ι⟩:=zp hdimB n hcardB;let r:=zM ι
    have hmono_i:@Monotone K _ instK.toPreorder _ (fun k => ι ⟨k⟩):=by
      intro a b hab;apply ι.monotone;change @LE.le K L.toLE a b;exact(hL a b).mpr hab
    have hmono_r:@Monotone _ K _ instK.toPreorder (fun x=>(r x).val):=by
      intro x y hxy;exact(hL (r x).val (r y).val).mp (r.monotone hxy)
    exact⟨(n,n),@OrderHom.mk K _ instK.toPreorder _ (fun k => ι ⟨k⟩) hmono_i,
      @OrderHom.mk _ K _ instK.toPreorder (fun x=>(r x).val) hmono_r,
      fun k=>mT qf.val (zv ι ⟨k⟩)⟩

/-- Small category `PlanarLatCat` of finite nonempty lattices of Dushnik-Miller order dimension
at most `2` (on standard carriers `Fin (rank + 1)`), with monotone maps as morphisms. -/
structure PlanarLatCat : Type where
  /-- One less than the cardinality of the underlying lattice. -/
  rank : ℕ
  /-- Finite lattice structure on `Fin (rank + 1)`. -/
  lat : Lattice (Fin (rank + 1))
  /-- Proof that the lattice has Dushnik-Miller order dimension at most `2`. -/
  dim : @IsOrderDimLeTwo (Fin (rank + 1)) lat.toPartialOrder
private abbrev nC := PlanarLatCat

instance : CategoryTheory.SmallCategory PlanarLatCat where
  Hom A B :=
    @OrderHom (Fin (A.rank + 1)) (Fin (B.rank + 1))
      A.lat.toPartialOrder.toPreorder B.lat.toPartialOrder.toPreorder
  id A := @OrderHom.id (Fin (A.rank + 1)) A.lat.toPartialOrder.toPreorder
  comp {A B C} f g :=
    @OrderHom.comp (Fin (A.rank + 1)) (Fin (B.rank + 1)) (Fin (C.rank + 1))
      A.lat.toPartialOrder.toPreorder B.lat.toPartialOrder.toPreorder
      C.lat.toPartialOrder.toPreorder g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private noncomputable def qh (A : nC) : qf (Fin (A.rank+1)) A.lat ↪o m6 (A.rank,A.rank) :=
 Classical.choice (zp (K:=qf (Fin (A.rank+1)) A.lat) ((q1 A.lat).mp A.dim) A.rank (xK A.lat))
private noncomputable def qg (A : nC) : m6 (A.rank,A.rank)→oqf _ A.lat :=zM (qh A)
private lemma qx (A : nC) (a : qf _ A.lat) : qg A (qh A a)=a :=zv (qh A) a
private noncomputable def xU (A : nC) : m6 (A.rank,A.rank)→om6 (A.rank,A.rank) :=
 (qh A).toOrderHom.comp (qg A)
private lemma qaM (A : nC) :
  let d:m8:=⟨(A.rank,A.rank)⟩;let p:d⟶d:=xU A
  p≫p=p :=
 mX _ _ (funext fun x=>by
  change qh A (qg A (qh A (qg A x))) =qh A (qg A x)
  rw[qx])
private noncomputable def zj {A B : nC} (f : A ⟶ B) : m6 (A.rank,A.rank)→om6 (B.rank,B.rank) :=
 (qh B).toOrderHom.comp ((qX A.lat B.lat f).comp (qg A))
private lemma qaA {A B : nC} (f : A ⟶ B) :
  let dA:m8:=⟨(A.rank,A.rank)⟩;let dB:m8:=⟨(B.rank,B.rank)⟩;let pA:dA⟶dA:=xU A;let pB:dB⟶dB:=xU B
  let g:dA⟶dB:=zj f
  pA≫g≫pB=g :=
 mX _ _ (funext fun x=>by
  change qh B (qg B (qh B (qX A.lat B.lat f (qg A (qh A (qg A x)))))) =
   qh B (qX A.lat B.lat f (qg A x))
  rw[qx,qx])
private noncomputable def qK :
  ma nC (mY m8) where
 obj A:=⟨⟨(A.rank,A.rank)⟩,xU A,qaM A⟩
 map f:=⟨zj f,qaA f⟩
 map_id _:=rfl
 map_comp {A B C} f g:=CategoryTheory.Idempotents.Karoubi.hom_ext_iff.mpr
  (mX _ _ (funext fun x=>by
   change qh C (qX B.lat C.lat g (qX A.lat B.lat f (qg A x))) =
    qh C (qX B.lat C.lat g (qg B (qh B (qX A.lat B.lat f (qg A x)))))
   rw[qx]))
private lemma qaB (P : mY m8) : ∃ A:nC,mh (qK.obj A ≅ P):=by
  classical
  let p:m6 P.X.dims→om6 P.X.dims:=P.p
  have hpp : ∀ x,p (p x)=p x :=fun x=>mT (fun k:m6 P.X.dims→o_=>k x) P.idem
  let K:={x:m6 P.X.dims // p x=x};have hne:mh K:=⟨⟨p (0,0),hpp (0,0)⟩⟩
  let latK:Lattice K :=
    latticeOfRetract ⟨Subtype.val,fun _ _ h=>h⟩ ⟨fun x=>⟨p x,hpp x⟩,fun _ _ h=>p.monotone h⟩
      (fun k=>mQ k.2)
  have hdimK:mx K :=qd (OrderEmbedding.subtype _) (qb _ _);let n:=card K-1
  have hpos:0<card K:=Fintype.card_pos
  have hcard:card K=card (Fin (n+1)):=by rw[mL];omega
  let e:K≃Fin (n+1):=Fintype.equivOfCardEq hcard
  let latA:Lattice (Fin (n+1)):=@zw K (Fin (n+1)) latK e
  let φ : K≃oqf (Fin (n+1)) latA:=@zY K (Fin (n+1)) latK e
  have hdimA:@IsOrderDimLeTwo (Fin (n+1)) latA.toPartialOrder :=
    (q1 latA).mpr (qd φ.symm.toOrderEmbedding hdimK)
  let A:nC:=⟨n,latA,hdimA⟩
  let homF:m6 (A.rank,A.rank)→om6 P.X.dims :=
    ⟨fun x=>(φ.symm (qg A x)).1,fun _ _ h => φ.symm.map_rel_iff.mpr ((qg A).monotone h)⟩
  let invF:m6 P.X.dims→om6 (A.rank,A.rank) :=
    ⟨fun y=>qh A (φ ⟨p y,hpp y⟩),
      fun _ _ h=>(qh A).map_rel_iff.mpr (φ.map_rel_iff.mpr (p.monotone h))⟩
  refine⟨A,⟨{
    hom :=
      { f := homF
        comm:=mX _ _ (funext fun x=>by
          change p (φ.symm (qg A (qh A (qg A x)))).1 =(φ.symm (qg A x)).1
          rw[qx,(φ.symm (qg A x)).2])}
    inv :=
      { f := invF
        comm:=mX _ _ (funext fun y=>by
          change qh A (qg A (qh A (φ ⟨p (p y),hpp (p y)⟩))) =qh A (φ ⟨p y,hpp y⟩);rw[qx]
          exact mT (fun z=>qh A (φ z)) (mQ (hpp y)))}
    hom_inv_id:=CategoryTheory.Idempotents.Karoubi.hom_ext_iff.mpr (mX _ _ (funext fun x=>by
        change qh A (φ ⟨p (φ.symm (qg A x)).1,_⟩) =qh A (qg A x)
        have hk:(⟨p (φ.symm (qg A x)).1,hpp (φ.symm (qg A x)).1⟩:K) = φ.symm (qg A x) :=
          mQ (φ.symm (qg A x)).2
        rw[hk];exact mT (qh A) (φ.apply_symm_apply _)))
    inv_hom_id:=CategoryTheory.Idempotents.Karoubi.hom_ext_iff.mpr (mX _ _ (funext fun y=>by
        change (φ.symm (qg A (qh A (φ ⟨p y,hpp y⟩)))).1=p y
        rw[qx];exact mT Subtype.val (φ.symm_apply_apply _)))}⟩⟩
private noncomputable def qu : Equivalence nC (mY m8) :=
  have hff:CategoryTheory.Functor.FullyFaithful qK :=
    { preimage := fun {A B} g =>
        @OrderHom.mk _ _ A.lat.toPartialOrder.toPreorder B.lat.toPartialOrder.toPreorder
          (fun a=>(qg B ((show m6 _→o_ from g.f) (qh A ⟨a⟩))).val)
          (fun _ _ h=>(qg B).monotone ((show m6 _→o_ from g.f).monotone ((qh A).monotone h)))
      map_preimage:=fun g=>CategoryTheory.Idempotents.Karoubi.hom_ext_iff.mpr
        (mX _ _ (funext fun x =>(mT (fun k:m6 _→o_=>k x) g.comm)))
      preimage_map:=fun{A B} f =>
        @OrderHom.ext _ _ A.lat.toPartialOrder.toPreorder B.lat.toPartialOrder.toPreorder _ _
          (funext fun a=>by
            change (qg B (qh B (qX A.lat B.lat f (qg A (qh A ⟨a⟩))))).val =
              (qX A.lat B.lat f ⟨a⟩).val
            rw[qx,qx])}
  haveI:CategoryTheory.Functor.EssSurj qK:=⟨qaB⟩
  haveI:Functor.Full qK:=hff.full
  haveI:Functor.Faithful qK:=hff.faithful
  haveI:Functor.IsEquivalence qK:={}
  qK.asEquivalence
private noncomputable def qC :
  nA nC≃nA m8 where
 toFun z:=karoubiTraceForget m8 (traceFunctor qK z)
 invFun w:=traceFunctor qu.inverse (traceFunctor (mZ m8) w)
 left_inv z:=by
  have hl : ∀ x,traceFunctor qu.inverse (traceFunctor qu.functor x)=x:=fun x=>by
   rw[←traceFunctor_comp_apply,←traceFunctor_congr_iso qu.unitIso,traceFunctor_id_apply]
  change traceFunctor qu.inverse
   (traceFunctor (Idempotents.toKaroubi m8)
    (karoubiTraceForget m8 (traceFunctor qu.functor z)))=z
  rw[qaa,hl]
 right_inv w:=by
  have hr : ∀ y,traceFunctor qu.functor (traceFunctor qu.inverse y)=y:=fun y=>by
   rw[←traceFunctor_comp_apply,traceFunctor_congr_iso qu.counitIso,traceFunctor_id_apply]
  have hlK : ∀ x:nA m8,karoubiTraceForget m8 (traceFunctor (Idempotents.toKaroubi m8) x)=x :=
   Quot.ind fun _=>rfl
  change karoubiTraceForget m8 (traceFunctor qu.functor
   (traceFunctor qu.inverse (traceFunctor (Idempotents.toKaroubi m8) w)))=w
  rw[hr,hlK]
private lemma zN {A : nC} (f : A ⟶ A) : CoreAutEquiv (zj f) (qX A.lat A.lat f):=by
 let fB:=qX A.lat A.lat f;let u:m6 (A.rank,A.rank)→oqf _ A.lat :=fB.comp (qg A)
 let v:qf _ A.lat→om6 (A.rank,A.rank) :=(qh A).toOrderHom;have hvu:v.comp u=zj f:=rfl
 have huv:u.comp v=fB:=mX _ _ (funext fun a=>by
  change fB (qg A (qh A a))=fB a
  rw[qx])
 have hsw:=q4 u v;rwa[hvu,huv] at hsw

/-- Equivalence of the Karoubi envelopes `Karoubi Delta2` and `Karoubi Delta2Prime` with the
category `PlanarLatCat` of finite nonempty lattices of Dushnik-Miller order dimension at most
`2`, together with the induced core-preserving bijections on categorical traces. -/
theorem karoubi_delta2_equiv_planarLatCat :
    Nonempty (Equivalence PlanarLatCat
      (CategoryTheory.Idempotents.Karoubi Delta2)) ∧
    Nonempty (Equivalence PlanarLatCat
      (CategoryTheory.Idempotents.Karoubi Delta2Prime)) ∧
    (∃ Ψ : CatTrace PlanarLatCat ≃ CatTrace Delta2,
      ∀ e : CatEndo PlanarLatCat,
        ∃ g : SimplexGrid (e.1.rank, e.1.rank) →o SimplexGrid (e.1.rank, e.1.rank),
          Ψ (traceMap PlanarLatCat e) = traceMap Delta2 ⟨⟨(e.1.rank, e.1.rank)⟩, g⟩ ∧
          @CoreAutEquiv _ (Fin (e.1.rank + 1)) _ e.1.lat.toPartialOrder g e.2) := by
  have hK2:Equivalence (Idempotents.Karoubi m8) (Idempotents.Karoubi m7):=by
    let mapK : ∀{C D:Type} [Category C] [Category D] (H:C ⥤ D),
        Idempotents.Karoubi C ⥤ Idempotents.Karoubi D:=fun H =>
      { obj := fun P => ⟨H.obj P.X, H.map P.p, by rw [← H.map_comp, P.idem]⟩
        map:=fun g=>⟨H.map g.f,by
          change H.map _≫H.map _≫H.map _=H.map _
          rw[←H.map_comp,←H.map_comp,g.comm]⟩
        map_id:=fun _=>rfl
        map_comp:=fun g₁ g₂=>Idempotents.Karoubi.hom_ext_iff.mpr (H.map_comp g₁.f g₂.f)}
    let qHom : ∀ Q:Idempotents.Karoubi m7,
        (mapK inclDelta2).obj ((mapK retractDelta2Prime).obj Q)⟶Q:=fun Q =>
      { f := ((show Delta2PrimeCarrier Q.X.shape →o _ from Q.p).comp
          (shapeToGrid Q.X.shape).symm.toOrderEmbedding.toOrderHom :
          inclDelta2.obj (retractDelta2Prime.obj Q.X)⟶Q.X)
        comm:=mX _ _ (funext fun x=>by
          have hp:=mT (fun k:Delta2PrimeCarrier Q.X.shape→o_=>k
            ((show Delta2PrimeCarrier Q.X.shape→o_ from Q.p)
              ((shapeToGrid Q.X.shape).symm x))) Q.idem
          have hp0:=mT (fun k:Delta2PrimeCarrier Q.X.shape→o_ =>
            k ((shapeToGrid Q.X.shape).symm x)) Q.idem
          let qp:Delta2PrimeCarrier Q.X.shape→oDelta2PrimeCarrier Q.X.shape:=Q.p
          change qp (qp ((shapeToGrid Q.X.shape).symm (shapeToGrid Q.X.shape
            (qp ((shapeToGrid Q.X.shape).symm x)))))=qp ((shapeToGrid Q.X.shape).symm x)
          rw[(shapeToGrid Q.X.shape).symm_apply_apply]
          exact(mT qp hp0).trans hp0)}
    let qInv : ∀ Q:Idempotents.Karoubi m7,
        Q⟶(mapK inclDelta2).obj ((mapK retractDelta2Prime).obj Q):=fun Q =>
      { f := ((shapeToGrid Q.X.shape).toOrderEmbedding.toOrderHom.comp
          (show Delta2PrimeCarrier Q.X.shape→o_ from Q.p) :
          Q.X⟶inclDelta2.obj (retractDelta2Prime.obj Q.X))
        comm:=mX _ _ (funext fun x=>by
          let qp:Delta2PrimeCarrier Q.X.shape→oDelta2PrimeCarrier Q.X.shape:=Q.p
          have hp : ∀ y,qp (qp y)=qp y :=
            fun y=>mT (fun k:Delta2PrimeCarrier Q.X.shape→o_=>k y) Q.idem
          change shapeToGrid Q.X.shape (qp ((shapeToGrid Q.X.shape).symm
            (shapeToGrid Q.X.shape (qp (qp x)))))=shapeToGrid Q.X.shape (qp x)
          rw[(shapeToGrid Q.X.shape).symm_apply_apply,hp,hp])}
    exact
      { functor := mapK inclDelta2
        inverse:=mapK retractDelta2Prime
        unitIso:=NatIso.ofComponents (fun P=>Iso.refl P)
          (fun{X Y} g=>Idempotents.Karoubi.hom_ext_iff.mpr (by
            change g.f≫Y.p=X.p≫g.f
            exact(Idempotents.Karoubi.comp_p g).trans (Idempotents.Karoubi.p_comp g).symm))
        counitIso:=NatIso.ofComponents
          (fun Q =>
            { hom := qHom Q
              inv:=qInv Q
              hom_inv_id:=Idempotents.Karoubi.hom_ext_iff.mpr (mX _ _ (funext fun x=>by
                let qp:Delta2PrimeCarrier Q.X.shape→o_:=Q.p
                have hp:=mT (fun k:Delta2PrimeCarrier Q.X.shape→o_ =>
                  k ((shapeToGrid Q.X.shape).symm x)) Q.idem
                change shapeToGrid Q.X.shape (qp (qp ((shapeToGrid Q.X.shape).symm x))) =
                  shapeToGrid Q.X.shape (qp ((shapeToGrid Q.X.shape).symm x))
                exact mT (shapeToGrid Q.X.shape) hp))
              inv_hom_id:=Idempotents.Karoubi.hom_ext_iff.mpr (mX _ _ (funext fun x=>by
                let qp:Delta2PrimeCarrier Q.X.shape→o_:=Q.p
                change qp ((shapeToGrid Q.X.shape).symm (shapeToGrid Q.X.shape (qp x)))=qp x
                rw[(shapeToGrid Q.X.shape).symm_apply_apply]
                exact mT (fun k:Delta2PrimeCarrier Q.X.shape→o_=>k x) Q.idem))})
          (fun{Q R} g=>Idempotents.Karoubi.hom_ext_iff.mpr (mX _ _ (funext fun x=>by
            let qp:Delta2PrimeCarrier Q.X.shape→o_:=Q.p;let rp:Delta2PrimeCarrier R.X.shape→o_:=R.p
            let gf:Delta2PrimeCarrier Q.X.shape→o_:=g.f
            have h1:=mT (fun k:Delta2PrimeCarrier Q.X.shape→o_ =>
              k ((shapeToGrid Q.X.shape).symm x)) (Idempotents.Karoubi.comp_p g)
            have h2:=mT (fun k:Delta2PrimeCarrier Q.X.shape→o_ =>
              k ((shapeToGrid Q.X.shape).symm x)) (Idempotents.Karoubi.p_comp g)
            change rp ((shapeToGrid R.X.shape).symm (shapeToGrid R.X.shape
              (gf ((shapeToGrid Q.X.shape).symm x)))) =
              gf (qp ((shapeToGrid Q.X.shape).symm x))
            rw[(shapeToGrid R.X.shape).symm_apply_apply]
            exact h1.trans h2.symm)))
        functor_unitIso_comp:=fun P=>Idempotents.Karoubi.hom_ext_iff.mpr (mX _ _ (funext fun x=>by
            let pp:m6 P.X.dims→o_:=P.p;change pp (pp x)=pp x
            exact mT (fun k:m6 P.X.dims→o_=>k x) P.idem))}
  refine⟨⟨qu⟩,⟨qu.trans hK2⟩,qC,fun e=>⟨zj e.2,rfl, ?_⟩⟩
  rcases zN e.2 with ⟨φ, hφ⟩
  let ef:@OrderHom _ _ e.1.lat.toPreorder e.1.lat.toPreorder:=e.2
  have hit : ∀(k : ℕ) (a:Fin (e.1.rank+1)),
      (((qX e.1.lat e.1.lat e.2)^[k]) ⟨a⟩).val =((ef:Fin (e.1.rank+1)→Fin (e.1.rank+1))^[k]) a:=by
    intro k
    induction k with
    | zero=>intro _;rfl
    | succ m ih =>
      intro a;rw[mA,mA,←ih];rfl
  let θe:EventualCore (qX e.1.lat e.1.lat e.2) ≃
      @EventualCore (Fin (e.1.rank+1)) e.1.lat.toPartialOrder e.2 :=
    { toFun := fun x => ⟨x.1.val, fun k =>
        let⟨y,hy⟩:=x.2 k;⟨y.val,by rw[←hit,hy]⟩⟩
      invFun:=fun x=>⟨⟨x.1⟩,fun k =>
        let⟨y,hy⟩:=x.2 k;⟨⟨y⟩,mT qf.mk ((hit k y).trans hy)⟩⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
  refine⟨RelIso.mk (φ.toEquiv.trans θe) (fun{a b} => φ.map_rel_iff),fun x=>mQ ?_⟩
  exact mT (fun z=>z.1.val) (hφ x)

/-! ## Section 3: Three-Pillar Core Reduction and the Exact Trace of Delta2 and Delta2Prime -/

/-- Non-bottom join-irreducible element of a lattice `L`: strictly above some element and
indecomposable under binary joins. -/
def IsJoinIrred {L : Type*} [Lattice L] (j : L) : Prop :=
  (∃ x : L, x < j) ∧ ∀ a b : L, a ⊔ b = j → a = j ∨ b = j

/-- Non-top meet-irreducible element of a lattice `L`: strictly below some element and
indecomposable under binary meets. -/
def IsMeetIrred {L : Type*} [Lattice L] (m : L) : Prop :=
  (∃ x : L, m < x) ∧ ∀ a b : L, a ⊓ b = m → a = m ∨ b = m

/-- Finite-join closure predicate: `x` is either the least element of `L` or the supremum of a
nonempty finite subset of `S`. -/
def IsFinJoinOf {L : Type*} [Lattice L] (S : Set L) (x : L) : Prop :=
  (∀ y : L, x ≤ y) ∨ ∃ (T : Finset L) (hT : T.Nonempty), (∀ t ∈ T, t ∈ S) ∧ T.sup' hT id = x

/-- The join-closure subposet of a subset `S` inside a lattice `L`. -/
abbrev JoinClosureSub {L : Type*} [Lattice L] (S : Set L) :=
  { x : L // IsFinJoinOf S x }

private lemma x6 {L : Type*} [Lattice L] {S : Set L} {s : L} (hs : s ∈ S) : IsFinJoinOf S s :=
 Or.inr ⟨{s},Finset.singleton_nonempty s,
  fun _ ht=>(Finset.mem_singleton.mp ht)▸hs,Finset.sup'_singleton id (b:=s)⟩
private lemma qaV {L : Type*} [Lattice L] [Finite L] [mh L] (S : Set L) :
  ∃ b:L,(∀ y:L,b≤y)∧IsFinJoinOf S b:=by
 cases nonempty_fintype L
 exact⟨univ.inf' Finset.univ_nonempty (id:L→L),fun y=>inf'_le id (mI y),
  Or.inl fun y=>inf'_le id (mI y)⟩
private lemma x7 {L : Type*} [Lattice L] {S : Set L} {x y : L}
    (hx : IsFinJoinOf S x) (hy : IsFinJoinOf S y) : IsFinJoinOf S (x⊔y):=by
 classical
 rcases hx with hx | ⟨T₁,h₁,hS₁,rfl⟩
 · rwa[sup_eq_right.mpr (hx y)]
 · rcases hy with hy | ⟨T₂,h₂,hS₂,rfl⟩
   · rw[sup_eq_left.mpr (hy _)];exact Or.inr ⟨T₁,h₁,hS₁,rfl⟩
   · refine Or.inr ⟨T₁ ∪ T₂,h₁.mono Finset.subset_union_left, ?_, ?_⟩
     · intro t ht;exact(Finset.mem_union.mp ht).elim (hS₁ t) (hS₂ t)
     · exact Finset.sup'_union h₁ h₂ id
private lemma zk {L : Type*} [Lattice L] [Finite L] [mh L]
    (S : Set L) (U : Finset L) (hU : ∀ u ∈ U, IsFinJoinOf S u) :
   ∃ z:L,IsFinJoinOf S z∧(∀ u∈U,u≤z)∧(∀ w:L,(∀ u∈U,u≤w)→z≤w):=by
 classical
 by_cases hne:U.Nonempty
 · have hmem:IsFinJoinOf S (U.sup' hne id):=by
    revert hU
    refine Finset.Nonempty.cons_induction (fun a hU => ?_) (fun a s has hs ih hU => ?_) hne
    · rw[Finset.sup'_singleton];exact hU a (Finset.mem_singleton_self a)
    · rw[Finset.sup'_cons hs]
      exact x7 (hU a (Finset.mem_cons_self a s)) (ih fun u hu=>hU u (Finset.mem_cons_of_mem hu))
   exact⟨U.sup' hne id,hmem,fun u hu=>le_sup' (f:=id) hu,fun w hw=>sup'_le hne id hw⟩
 · rw[Finset.not_nonempty_iff_eq_empty] at hne;subst hne;obtain⟨b,hb,hbJ⟩:=qaV S
   exact⟨b,hbJ,fun _ h=>absurd h (notMem_empty _),fun w _=>hb w⟩
private noncomputable abbrev qag {L : Type*} [Lattice L] [mi L] [mh L]
    (S : Set L) : Lattice (JoinClosureSub S) :=
 let infFn:JoinClosureSub S→JoinClosureSub S→JoinClosureSub S:=fun a b =>
  let d:DecidablePred (fun c:L=>IsFinJoinOf S c∧c≤a.1∧c≤b.1) :=fun _=>Classical.dec _
  let U:=@Finset.filter L (fun c=>IsFinJoinOf S c∧c≤a.1∧c≤b.1) d univ
  have hU : ∀ u∈U,IsFinJoinOf S u :=fun _ hu=>((@Finset.mem_filter L _ d _ _).mp hu).2.1
  ⟨Classical.choose (zk S U hU),(Classical.choose_spec (zk S U hU)).1⟩
 { (inferInstance:mf (JoinClosureSub S)) with
  sup:=fun a b=>⟨a.1⊔b.1,x7 a.2 b.2⟩
  le_sup_left:=fun _ _=>le_sup_left
  le_sup_right:=fun _ _=>le_sup_right
  sup_le:=fun _ _ _=>sup_le
  inf:=infFn
  inf_le_left:=fun a b=>by
   let d:DecidablePred (fun c:L=>IsFinJoinOf S c∧c≤a.1∧c≤b.1) :=fun _=>Classical.dec _
   let U:=@Finset.filter L (fun c=>IsFinJoinOf S c∧c≤a.1∧c≤b.1) d univ
   have hU : ∀ u∈U,IsFinJoinOf S u :=fun _ hu=>((@Finset.mem_filter L _ d _ _).mp hu).2.1
   exact(Classical.choose_spec (zk S U hU)).2.2 a.1
    fun _ hu=>((@Finset.mem_filter L _ d _ _).mp hu).2.2.1
  inf_le_right:=fun a b=>by
   let d:DecidablePred (fun c:L=>IsFinJoinOf S c∧c≤a.1∧c≤b.1) :=fun _=>Classical.dec _
   let U:=@Finset.filter L (fun c=>IsFinJoinOf S c∧c≤a.1∧c≤b.1) d univ
   have hU : ∀ u∈U,IsFinJoinOf S u :=fun _ hu=>((@Finset.mem_filter L _ d _ _).mp hu).2.1
   exact(Classical.choose_spec (zk S U hU)).2.2 b.1
    fun _ hu=>((@Finset.mem_filter L _ d _ _).mp hu).2.2.2
  le_inf:=fun c a b hca hcb=>by
   let d:DecidablePred (fun z:L=>IsFinJoinOf S z∧z≤a.1∧z≤b.1) :=fun _=>Classical.dec _
   let U:=@Finset.filter L (fun z=>IsFinJoinOf S z∧z≤a.1∧z≤b.1) d univ
   have hU : ∀ u∈U,IsFinJoinOf S u :=fun _ hu=>((@Finset.mem_filter L _ d _ _).mp hu).2.1
   exact(Classical.choose_spec (zk S U hU)).2.1 c.1
    ((@Finset.mem_filter L _ d _ _).mpr ⟨mI c.1,c.2,hca,hcb⟩)}
private lemma xT {L : Type*} [Lattice L] {S : Set L} {j : L}
    (hj : IsJoinIrred j) (hJ : IsFinJoinOf S j) : j∈S:=by
 classical
 rcases hJ with hbot | ⟨T,hT,hS,hsup⟩
 · rcases hj.1 with ⟨x,hx⟩
   exact absurd (hbot x) (not_le_of_gt hx)
 · revert hS hsup
   refine Finset.Nonempty.cons_induction (fun a hS hsup => ?_)
     (fun a s has hs ih hS hsup => ?_) hT
   · rw[Finset.sup'_singleton] at hsup;exact hsup▸hS a (Finset.mem_singleton_self a)
   · rw[Finset.sup'_cons hs] at hsup
     rcases hj.2 a (s.sup' hs id) hsup with rfl | hrest
     · exact hS a (Finset.mem_cons_self a s)
     · exact ih (fun t ht=>hS t (Finset.mem_cons_of_mem ht)) hrest
private lemma zd {L : Type*} [Lattice L] [Finite L] (x : L) :
  IsFinJoinOf {j:L | IsJoinIrred j} x:=by
 cases nonempty_fintype L
 classical
 have hmain : ∀(n : ℕ) (z:L),(univ.filter (· ≤ z)).card=n →
   IsFinJoinOf {j:L | IsJoinIrred j} z:=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro z hz
   by_cases hlow : ∃ w:L,w<z
   · by_cases hj:IsJoinIrred z
     · exact x6 hj
     · have hdecomp : ∃ a b:L,a⊔b=z∧a<z∧b<z:=by
        by_contra hno
        apply hj
        refine⟨hlow,fun a b hab => ?_⟩
        by_contra hne
        push Not at hne
        exact hno ⟨a,b,hab,ml (hab▸le_sup_left) hne.1,ml (hab▸le_sup_right) hne.2⟩
       rcases hdecomp with ⟨a,b,hab,haz,hbz⟩
       have hlt_card : ∀ u:L,u<z→(univ.filter (· ≤ u)).card<n:=by
        intro u huz;rw[←hz];apply Finset.card_lt_card
        rw[Finset.ssubset_iff_of_subset fun v hv=>Finset.mem_filter.mpr
         ⟨mI _,mj (Finset.mem_filter.mp hv).2 (mo huz)⟩]
        exact⟨z,Finset.mem_filter.mpr ⟨mI _,le_rfl⟩,
         fun h=>not_le_of_gt huz (Finset.mem_filter.mp h).2⟩
       rw[←hab];exact x7 (ih _ (hlt_card a haz) a rfl) (ih _ (hlt_card b hbz) b rfl)
   · refine Or.inl fun y => ?_
     by_cases hzy:z≤y
     · exact hzy
     · exact absurd (ml inf_le_left
        (fun heq=>hzy (by rw[←heq];exact inf_le_right))) (fun h=>hlow ⟨z⊓y,h⟩)
 exact hmain _ x rfl
private lemma qaR {L : Type*} [Lattice L] {S₁ S₂ : Set L} (h : S₁ ⊆ S₂) {x : L}
    (hx : IsFinJoinOf S₁ x) : IsFinJoinOf S₂ x :=
 hx.imp_right fun⟨T,hT,hS,hsup⟩=>⟨T,hT,fun t ht=>h (hS t ht),hsup⟩

/-- Pillar A (join-closure factorization): every element of a finite lattice is a finite join of
join-irreducibles, and for any monotone `f : L -> L` the join closure of `range f` is a finite
nonempty lattice (inheriting `IsOrderDimLeTwo`) through which `f` factors monotonically, with
strictly smaller cardinality if and only if some join-irreducible of `L` lies outside `range f`. -/
theorem joinClosure_strict_factorization (L : Type*) [Lattice L] [Finite L] [Nonempty L]
    (f : L →o L) :
    (∀ x : L, IsFinJoinOf { j : L | IsJoinIrred j } x) ∧
    Nonempty (JoinClosureSub (Set.range f)) ∧
    (∃ lat : Lattice (JoinClosureSub (Set.range f)),
      ∀ a b : JoinClosureSub (Set.range f), @LE.le _ lat.toLE a b ↔ a ≤ b) ∧
    (IsOrderDimLeTwo L → IsOrderDimLeTwo (JoinClosureSub (Set.range f))) ∧
    (∃ (u : L →o JoinClosureSub (Set.range f)) (v : JoinClosureSub (Set.range f) →o L),
      v.comp u = f) ∧
    ((∃ x : L, ¬ IsFinJoinOf (Set.range f) x) ↔
      ∃ j : L, IsJoinIrred j ∧ j ∉ Set.range f) := by
 cases nonempty_fintype L
 obtain⟨x₀⟩ := ‹mh L›
 refine⟨zd,⟨⟨f x₀,x6 ⟨x₀,rfl⟩⟩⟩,⟨qag (Set.range f),fun _ _=>Iff.rfl⟩,
   qd (OrderEmbedding.subtype _),
   ⟨⟨fun x=>⟨f x,x6 ⟨x,rfl⟩⟩,fun _ _ h=>f.monotone h⟩,⟨Subtype.val,fun _ _ h=>h⟩,rfl⟩, ?_⟩
 constructor
 · rintro⟨x,hx⟩
   by_contra hall
   push Not at hall;exact hx (qaR (fun j hj=>hall j hj) (zd x))
 · rintro⟨j,hj,hnot⟩;exact⟨j,fun hJ=>hnot (xT hj hJ)⟩
private lemma qah {P : Type*} [mf P] [mi P]
    {l : List P} (hc : l.IsChain (· < ·)) : l.length≤card P:=by
 classical
 have hpw:l.Pairwise (· < ·):=List.isChain_iff_pairwise.mp hc;have hnd:l.Nodup:=hpw.imp ne_of_lt
 simpa only[List.toFinset_card_of_nodup hnd] using mU l.toFinset
private noncomputable def zo {P : Type*} [mf P] [mi P] (x : P) : ℕ :=
 let d:DecidablePred (fun k:Fin (card P+1) =>
   ∃ l:List P,l.length=k.1∧l.IsChain (· < ·) ∧ ∀ z∈l,z<x) :=
  fun _=>Classical.dec _
 ((@Finset.filter (Fin (card P+1)) _ d univ).sup id).1
private lemma qab {P : Type*} [mf P] [mi P] (x : P) :
  ∃ l:List P,l.length=zo x∧l.IsChain (· < ·) ∧ ∀ z∈l,z<x:=by
 let pred:Fin (card P+1)→Prop:=fun k => ∃ l:List P,l.length=k.1∧l.IsChain (· < ·) ∧ ∀ z∈l,z<x
 let d:DecidablePred pred:=fun _=>Classical.dec _
 let S:=@Finset.filter (Fin (card P+1)) pred d univ
 have h0:(0:Fin (card P+1))∈S :=
  (@Finset.mem_filter _ _ d _ _).mpr
   ⟨mI _,[],rfl,List.isChain_nil,fun _ h=>absurd h List.not_mem_nil⟩
 have hmem:S.sup id∈S:=by
  obtain⟨m,hm,hmax⟩:=Finset.exists_max_image S id ⟨0,h0⟩
  have heq:S.sup id=m :=
   le_antisymm (Finset.sup_le fun k hk=>le_of_not_gt fun hgt=>not_le_of_gt hgt (hmax k hk))
    (Finset.le_sup (f:=id) hm)
  exact heq▸hm
 exact((@Finset.mem_filter _ _ d _ _).mp hmem).2
private lemma xD {P : Type*} [mf P] [mi P] {x : P}
    {l : List P} (hc : l.IsChain (· < ·)) (hlt : ∀ z ∈ l, z < x) :
  l.length≤zo x:=by
 have hlen:l.length<card P+1:=Nat.lt_succ_of_le (qah hc)
 let pred:Fin (card P+1)→Prop:=fun k => ∃ l':List P,l'.length=k.1∧l'.IsChain (· < ·) ∧ ∀ z∈l',z<x
 let d:DecidablePred pred:=fun _=>Classical.dec _
 have hmem:(⟨l.length,hlen⟩:Fin (card P+1)) ∈ @Finset.filter _ pred d univ :=
  (@Finset.mem_filter _ _ d _ _).mpr ⟨mI _,l,rfl,hc,hlt⟩
 exact Finset.le_sup (f:=id) hmem
private lemma xg {P : Type*} [mf P] [mi P] : StrictMono (zo (P:=P)):=by
 intro a b hab;obtain⟨l,hlen,hc,hlt⟩:=qab a
 have hc':(l ++ [a]).IsChain (· < ·):=by
  rw[List.isChain_iff_pairwise] at hc ⊢;rw[List.pairwise_append]
  exact⟨hc,List.pairwise_singleton _ a,fun z hz w hw=>(List.mem_singleton.mp hw)▸hlt z hz⟩
 have hlt' : ∀ z∈l ++ [a],z<b:=fun z hz =>
  (List.mem_append.mp hz).elim (fun h=>lt_trans (hlt z h) hab)
   (fun h=>(List.mem_singleton.mp h)▸hab)
 have hle:=xD hc' hlt';rw[List.length_append,List.length_singleton,hlen] at hle;exact hle
private lemma zB {P : Type*} [mf P] [mi P]
    {f : P → P} (hf : StrictMono f) (x : P) : zo x≤zo (f x):=by
 obtain⟨l,hlen,hc,hlt⟩:=qab x
 have hc':(l.map f).IsChain (· < ·):=by
  rw[List.isChain_iff_pairwise] at hc ⊢;exact List.Pairwise.map f (fun _ _ h=>hf h) hc
 have hlt' : ∀ z∈l.map f,z < f x:=by
  intro z hz
  rcases List.mem_map.mp hz with ⟨w,hw,rfl⟩
  exact hf (hlt w hw)
 have hle:=xD hc' hlt';rwa[List.length_map,hlen] at hle
private lemma z8 {L : Type*} [Lattice L] [Finite L] (f : L →o L) (hsm : StrictMono f)
    (hJ : ∀ j : L, IsJoinIrred j → j ∈ Set.range f) : mC f:=by
 cases nonempty_fintype L
 classical
 obtain⟨e,⟨r,hr,hre⟩,hee,_,hfix,_⟩:=zf f
 have he_sm:StrictMono e:=by
  have hiter_sm : ∀ k : ℕ, 1≤k→StrictMono (f^[k]):=by
   intro k hk
   induction k with
   | zero=>omega
   | succ m ih =>
     cases m with
     | zero=>exact hsm
     | succ m' =>
      intro a b hab;rw[mA f (m'+1) a,mA f (m'+1) b];exact hsm (ih (Nat.succ_pos m') hab)
  intro a b hab;rw[←hre,qy,qy];exact hiter_sm r hr hab
 have hee_pt : ∀ x:L,e (e x)=e x :=fun x=>mT (fun q:L→oL=>q x) hee
 have hf_fix : ∀ x:L,e x=x→e (f x)=f x:=by
  intro x hx
  have hx':(f^[r]) x=x:=by rw[←qy,hre,hx]
  rw[←hre,qy,←mB f r x,mA f r x,hx']
 have hclosed : ∀ x:L,(∀ i:L,IsJoinIrred i→i≤x→e i=i)→e x=x:=by
  intro x hall
  have hle:x≤e x:=by
   rcases zd x with hbot | ⟨T,hT,hTJ,hsup⟩
   · exact hbot (e x)
   · conv_lhs=>rw[←hsup]
     apply sup'_le hT id
     intro i hi;have hix:i≤x:=hsup▸le_sup' (f:=id) hi;rw[←hall i (hTJ i hi) hix]
     exact e.monotone hix
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · exact absurd (he_sm hlt) (by rw[hee_pt];exact lt_irrefl _)
 have hg_ex : ∀ x:L, ∃ y:L,IsJoinIrred x→f y=x:=fun x =>
  if hx:IsJoinIrred x then let⟨y,hy⟩:=hJ x hx;⟨y,fun _=>hy⟩
  else ⟨x,fun h=>absurd h hx⟩
 let g:L→L:=fun x=>Classical.choose (hg_ex x)
 have hg : ∀ j:L,IsJoinIrred j→f (g j)=j :=fun j hj=>Classical.choose_spec (hg_ex j) hj
 have hJ_fix : ∀(H : ℕ) (j:L),IsJoinIrred j→zo j=H→e j=j:=by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
   intro j₀ hj₀ hH₀;let JH:Finset L:=univ.filter (fun j=>IsJoinIrred j∧zo j=H)
   have hexit : ∀ j∈JH,g j ∉ JH→e j=j:=by
     intro j hj hnot;obtain⟨hjI,hjH⟩:=(Finset.mem_filter.mp hj).2
     have hgj_le:zo (g j)≤H:=by
      have:=zB hsm (g j)
      rwa[hg j hjI,hjH] at this
     have hgj_fix:e (g j)=g j:=by
      apply hclosed
      intro i hi hle
      rcases eq_or_lt_of_le hle with heq_ig | hlt
      · rw[←heq_ig] at hgj_le
        have hltH:zo i<H:=ml hgj_le fun heq =>hnot (heq_ig▸Finset.mem_filter.mpr ⟨mI _,hi,heq⟩)
        exact ih _ hltH i hi rfl
      · exact ih _ (lt_of_lt_of_le (xg hlt) hgj_le) i hi rfl
     rw[←hg j hjI];exact hf_fix (g j) hgj_fix
   have hj₀_mem:j₀∈JH:=Finset.mem_filter.mpr ⟨mI _,hj₀,hH₀⟩
   by_cases hall_in : ∀ m≤JH.card,(g^[m]) j₀∈JH
   · let seq:Fin (JH.card+1)→JH :=fun m=>⟨(g^[m.1]) j₀,hall_in m.1 (Nat.le_of_lt_succ m.2)⟩
     have hnot_inj : ¬mD seq:=fun hinj =>
      absurd (Fintype.card_le_of_injective seq hinj)
        (by rw[Fintype.card_coe,mL];omega)
     have hpair : ∃ a b:Fin (JH.card+1),a.1<b.1∧(g^[a.1]) j₀=(g^[b.1]) j₀:=by
      by_contra hno
      apply hnot_inj
      intro a b hab;have hv:(g^[a.1]) j₀=(g^[b.1]) j₀:=mT Subtype.val hab
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact absurd ⟨a,b,hlt,hv⟩ hno
      · exact me heq
      · exact absurd ⟨b,a,hgt,hv.symm⟩ hno
     rcases hpair with ⟨a,b,hab,heq⟩
     have hf_step : ∀ t,t<b.1→f ((g^[t+1]) j₀)=(g^[t]) j₀:=by
      intro t ht;rw[mA g t j₀]
      exact hg _ (Finset.mem_filter.mp (hall_in t (by omega))).2.1
     have hf_ret : ∀ d,d≤b.1-a.1→(f^[d]) ((g^[b.1]) j₀)=(g^[b.1-d]) j₀:=by
      intro d hd
      induction d with
      | zero=>rfl
      | succ s ihs =>
        rw[mA,ihs (by omega),
         show b.1-s=(b.1-(s+1))+1 by omega,hf_step _ (by omega)]
     have hper:(f^[b.1-a.1]) ((g^[a.1]) j₀)=(g^[a.1]) j₀:=by
      have:=hf_ret (b.1-a.1) le_rfl
      rwa[←heq,show b.1-(b.1-a.1)=a.1 by omega] at this
     have hper_mul : ∀ c : ℕ, (f^[(b.1-a.1)*c]) ((g^[a.1]) j₀)=(g^[a.1]) j₀:=by
      intro c
      induction c with
      | zero=>rfl
      | succ c' ihc =>
        rw[Nat.mul_succ,md,hper,ihc]
     have ha_fix:e ((g^[a.1]) j₀)=(g^[a.1]) j₀ :=
      (hfix _).mpr fun k=>⟨(f^[(b.1-a.1)*k-k]) ((g^[a.1]) j₀),by
        rw[←md,show k+((b.1-a.1)*k-k)=(b.1-a.1)*k by
          have:1≤b.1-a.1:=by omega
          have:k≤(b.1-a.1)*k:=Nat.le_mul_of_pos_left k this
          omega,
         hper_mul]⟩
     have hclimb : ∀ t≤a.1,e ((g^[a.1-t]) j₀)=(g^[a.1-t]) j₀:=by
      intro t ht
      induction t with
      | zero=>simpa only[Nat.sub_zero] using ha_fix
      | succ s ihs =>
        have h1:=hf_fix _ (ihs (by omega))
        rwa[show a.1-s=(a.1-(s+1))+1 by omega,hf_step _ (by omega)] at h1
     have h0:=hclimb a.1 le_rfl;rwa[Nat.sub_self] at h0
   · push Not at hall_in
     let m:=Nat.find hall_in
     obtain⟨hm_le,hm_out⟩:=Nat.find_spec hall_in
     have hm_pos:0<m:=by
      by_contra hz
      have hm0:m=0:=by omega
      exact hm_out (by change (g^[m]) j₀∈JH;rw[hm0];exact hj₀_mem)
     have hprev_in : ∀ t<m,(g^[t]) j₀∈JH:=fun t ht=>by
      by_contra hout
      exact Nat.find_min hall_in ht ⟨by omega,hout⟩
     have hlast:e ((g^[m-1]) j₀)=(g^[m-1]) j₀:=by
      apply hexit _ (hprev_in (m-1) (by omega))
      rw[←mA g (m-1) j₀,
        show (m-1).succ=m by omega]
      exact hm_out
     have hclimb : ∀ t≤m-1,e ((g^[m-1-t]) j₀)=(g^[m-1-t]) j₀:=by
      intro t ht
      induction t with
      | zero=>simpa only[Nat.sub_zero] using hlast
      | succ s ihs =>
        have h1:=hf_fix _ (ihs (by omega))
        have hidx:m-1-s=(m-1-(s+1))+1:=by omega
        rw[hidx,mA g _ j₀,
         hg _ (Finset.mem_filter.mp (hprev_in _ (by omega))).2.1] at h1
        exact h1
     have h0:=hclimb (m-1) le_rfl;rwa[Nat.sub_self] at h0
 have hall_fix : ∀ x:L,(f^[r]) x=x:=fun x=>by
  rw[←qy,hre];exact hclosed x fun i hi _=>hJ_fix _ i hi rfl
 refine(Finite.injective_iff_bijective (f:=f)).mp fun a b hab => ?_
 have hstep : ∀ x:L,(f^[r-1]) (f x)=x:=fun x=>by
  have hs:(f^[r-1]) (f x)=(f^[r-1+1]) x :=(mB f (r-1) x).symm
  rw[hs,Nat.sub_add_cancel hr,hall_fix]
 rw[←hstep a,←hstep b,hab]
private lemma qao : ∃(L:Lattice (Fin 9)),@IsOrderDimLeTwo (Fin 9) L.toPartialOrder ∧
      ∃ f:@OrderHom (Fin 9) (Fin 9) L.toPreorder L.toPreorder,
        (∀ j:Fin 9,@IsJoinIrred (Fin 9) L j→j∈Set.range f) ∧
        (∀ m:Fin 9,@IsMeetIrred (Fin 9) L m→m∈Set.range f) ∧
        ¬mC f:=by
  let w:Fin 9→m6 (3,2)
    | 0=>(0,0)
    | 1=>(0,2)
    | 2=>(1,1)
    | 3=>(2,0)
    | 4=>(1,2)
    | 5=>(2,1)
    | 6=>(3,1)
    | 7=>(2,2)
    | 8=>(3,2)
  have hw_inj:mD w:=by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; cases h)
  let wNat:Fin 9 → ℕ × ℕ
    | 0=>(0,0)
    | 1=>(0,2)
    | 2=>(1,1)
    | 3=>(2,0)
    | 4=>(1,2)
    | 5=>(2,1)
    | 6=>(3,1)
    | 7=>(2,2)
    | 8=>(3,2)
  have hw_eq : ∀ a:Fin 9,((w a).1.1,(w a).2.1)=wNat a:=by
    intro a;fin_cases a <;> rfl
  have hw_le : ∀ a b:Fin 9,w a≤w b↔(wNat a).1≤(wNat b).1∧(wNat a).2≤(wNat b).2:=by
    intro a b;have h1a:(w a).1.1=(wNat a).1:=mT Prod.fst (hw_eq a)
    have h2a:(w a).2.1=(wNat a).2:=mT Prod.snd (hw_eq a)
    have h1b:(w b).1.1=(wNat b).1:=mT Prod.fst (hw_eq b)
    have h2b:(w b).2.1=(wNat b).2:=mT Prod.snd (hw_eq b)
    change ((w a).1.1≤(w b).1.1∧(w a).2.1≤(w b).2.1)↔_;rw[h1a,h2a,h1b,h2b]
  let rRow:Fin 3→Fin 4→Fin 9
    | 0,0=>0 | 0,1=>0 | 0,2=>3 | 0,3=>3
    | 1,0=>0 | 1,1=>2 | 1,2=>5 | 1,3=>6
    | 2,0=>1 | 2,1=>4 | 2,2=>7 | 2,3=>8
  let rFun:m6 (3,2)→Fin 9:=fun p=>rRow p.2 p.1
  have hrw : ∀ a:Fin 9,rFun (w a)=a:=by
    intro a;fin_cases a <;> rfl
  have hr_row_mono : ∀(j:Fin 3) (i₁ i₂:Fin 4),i₁ ≤ i₂ → w (rRow j i₁)≤w (rRow j i₂):=by
    intro j i₁ i₂ hi;rw[hw_le];rw[Fin.le_def] at hi
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
      first
      | exact⟨Nat.le_refl _,Nat.le_refl _⟩
      | exact⟨by dsimp[rRow,wNat];omega,by dsimp[rRow,wNat];omega⟩
      | (exfalso;dsimp at hi;omega)
  have hr_col_mono : ∀(i:Fin 4) (j₁ j₂:Fin 3),j₁≤j₂ → w (rRow j₁ i)≤w (rRow j₂ i):=by
    intro i j₁ j₂ hj;rw[hw_le];rw[Fin.le_def] at hj
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first
      | exact⟨Nat.le_refl _,Nat.le_refl _⟩
      | exact⟨by dsimp[rRow,wNat];omega,by dsimp[rRow,wNat];omega⟩
      | (exfalso;dsimp at hj;omega)
  have hr_mono : ∀ p q:m6 (3,2),p≤q→w (rFun p)≤w (rFun q) :=
    fun p q ⟨hi,hj⟩=>mj (hr_row_mono p.2 p.1 q.1 hi) (hr_col_mono q.1 p.2 q.2 hj)
  let po:mf (Fin 9):=PartialOrder.lift w hw_inj
  let iHom:@OrderHom (Fin 9) (m6 (3,2)) po.toPreorder _ :=
    @OrderHom.mk _ _ po.toPreorder _ w (fun _ _ h=>h)
  let rHom:@OrderHom (m6 (3,2)) (Fin 9) _ po.toPreorder :=
    @OrderHom.mk _ _ _ po.toPreorder rFun hr_mono
  let L:Lattice (Fin 9):=@latticeOfRetract (Fin 9) (m6 (3,2)) po _ iHom rHom hrw
  have hdim:@IsOrderDimLeTwo (Fin 9) L.toPartialOrder :=
    @qd (Fin 9) (m6 (3,2)) po _ {toFun:=w,inj':=hw_inj,map_rel_iff':=Iff.rfl} (qb _ _)
  let fn:Fin 9→Fin 9
    | 0=>0
    | 1=>3
    | 2=>2
    | 3=>1
    | 4=>6
    | 5=>4
    | 6=>7
    | 7=>8
    | 8=>8
  have hfn_row : ∀ a:Fin 9, ∀ b:Fin 9,(wNat a).1≤(wNat b).1∧(wNat a).2≤(wNat b).2 →
      (wNat (fn a)).1≤(wNat (fn b)).1∧(wNat (fn a)).2≤(wNat (fn b)).2:=by
    have hchk : ∀(x1 x2 y1 y2 u1 u2 v1 v2 : ℕ),(x1≤y1∧x2≤y2→u1≤v1∧u2≤v2) →
        (x1≤y1∧x2≤y2→u1≤v1∧u2≤v2):=fun _ _ _ _ _ _ _ _ h=>h
    intro a
    fin_cases a <;> (intro b;fin_cases b <;> (dsimp only[fn,wNat];apply hchk;omega))
  have hfn_mono : ∀ a b:Fin 9,w a≤w b→w (fn a)≤w (fn b) :=
    fun a b hab=>(hw_le _ _).mpr (hfn_row a b ((hw_le a b).mp hab))
  let f:@OrderHom (Fin 9) (Fin 9) L.toPreorder L.toPreorder :=
    @OrderHom.mk _ _ L.toPreorder L.toPreorder fn hfn_mono
  have hhit : ∀ y:Fin 9,y≠5→y∈Set.range f:=by
    intro y hy
    fin_cases y
    · exact⟨0,rfl⟩
    · exact⟨3,rfl⟩
    · exact⟨2,rfl⟩
    · exact⟨1,rfl⟩
    · exact⟨5,rfl⟩
    · exact absurd rfl hy
    · exact⟨4,rfl⟩
    · exact⟨6,rfl⟩
    · exact⟨7,rfl⟩
  have h5_notJ : ¬@IsJoinIrred (Fin 9) L 5:=by
    intro h5;have h23:@Max.max (Fin 9) L.toMax 2 3=5:=rfl
    rcases h5.2 2 3 h23 with h | h <;> exact absurd (mT Fin.val h) (by omega)
  have h5_notM : ¬@IsMeetIrred (Fin 9) L 5:=by
    intro h5;have h67:@Min.min (Fin 9) L.toMin 6 7=5:=rfl
    rcases h5.2 6 7 h67 with h | h <;> exact absurd (mT Fin.val h) (by omega)
  refine⟨L,hdim,f,fun j hj=>hhit j fun h=>h5_notJ (h▸hj),fun m hm=>hhit m fun h=>h5_notM (h▸hm),
    fun hbij => ?_⟩
  have h78:f 7=f 8:=rfl
  exact absurd (mT Fin.val (hbij.1 h78)) (by omega)

/-- Pillar B (dimension-free strictly monotone join-irreducible automorphism theorem): for every
finite lattice `L` (of arbitrary order dimension) and every monotone endomorphism `f : L -> L`,
`f` is bijective (hence an order-automorphism) if and only if `f` is strictly monotone and its
range contains every non-bottom join-irreducible of `L`; neither hypothesis alone suffices, even
on finite lattices of order dimension `2` covering all join- and meet-irreducibles. -/
theorem strictMono_joinIrred_automorphism_iff :
    (∀ (L : Type*) [Lattice L] [Finite L] (f : L →o L),
      (StrictMono f ∧ ∀ j : L, IsJoinIrred j → j ∈ Set.range f) ↔ Function.Bijective f) ∧
    (∃ f : SimplexGrid (1, 1) →o SimplexGrid (1, 1), StrictMono f ∧ ¬ Function.Bijective f) ∧
    (∃ (L : Lattice (Fin 9)),
      @IsOrderDimLeTwo (Fin 9) L.toPartialOrder ∧
      ∃ f : @OrderHom (Fin 9) (Fin 9) L.toPreorder L.toPreorder,
        (∀ j : Fin 9, @IsJoinIrred (Fin 9) L j → j ∈ Set.range f) ∧
        (∀ m : Fin 9, @IsMeetIrred (Fin 9) L m → m ∈ Set.range f) ∧
        ¬ Function.Bijective f) := by
 refine⟨?_, ?_,qao⟩
 · intro L _ _ f;refine⟨fun⟨hsm,hJ⟩=>z8 f hsm hJ,fun hbij => ?_⟩;let σ : L≃oL:=qD f hbij
   exact⟨σ.strictMono,fun j _=>hbij.2 j⟩
 · let f:m6 (1,1)→om6 (1,1) :=
     ⟨fun x=>(x.1⊔x.2,x.1⊓x.2),fun _ _ hab=>⟨sup_le_sup hab.1 hab.2,inf_le_inf hab.1 hab.2⟩⟩
   refine⟨f,fun a b hab => ?_,fun hbij => ?_⟩
   · refine ml (f.monotone (mo hab)) fun heq => ?_
     have h1:a.1.1≤b.1.1:=hab.1.1;have h2:a.2.1≤b.2.1:=hab.1.2
     have hlt:a.1.1<b.1.1∨a.2.1<b.2.1:=by
      by_contra hc
      exact hab.2 ⟨Fin.le_def.mpr (by omega),Fin.le_def.mpr (by omega)⟩
     have hsup:max a.1.1 a.2.1=max b.1.1 b.2.1 :=mT (fun p:m6 (1,1)=>p.1.1) heq
     have hinf:min a.1.1 a.2.1=min b.1.1 b.2.1 :=mT (fun p:m6 (1,1)=>p.2.1) heq;omega
   · have hcol:f (1,0)=f (0,1):=rfl;have hne:=mT (fun p:m6 (1,1)=>p.1.1) (hbij.1 hcol)
     change (1 : ℕ)=0 at hne;omega

/-- Carrier `{ z : L // Not (z = y) }` of the single-cover contraction `L / (x = y)`. -/
abbrev CoverContract {L : Type*} (y : L) :=
  { z : L // z ≠ y }

/-- Quotient relation `u <= v \/ (u <= y /\ x <= v)` of the cover contraction `L / (x = y)`. -/
def CoverContractLE {L : Type*} [LE L] (x y : L) (u v : CoverContract y) : Prop :=
  u.1 ≤ v.1 ∨ (u.1 ≤ y ∧ x ≤ v.1)

/-- Canonical partial order on `CoverContract y` associated with a cover `CovBy x y`. -/
abbrev coverContractPartialOrder {L : Type*} [PartialOrder L] {x y : L} (hxy : x ⋖ y) :
    PartialOrder (CoverContract y) where
  le := CoverContractLE x y
  lt u v := CoverContractLE x y u v ∧ ¬ CoverContractLE x y v u
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inl le_rfl
  le_trans _ _ _ h₁ h₂ :=
    h₁.elim
      (fun h₁ => h₂.elim (fun h₂ => Or.inl (le_trans h₁ h₂))
        (fun h₂ => Or.inr ⟨le_trans h₁ h₂.1, h₂.2⟩))
      (fun h₁ => h₂.elim (fun h₂ => Or.inr ⟨h₁.1, le_trans h₁.2 h₂⟩)
        (fun h₂ => Or.inr ⟨h₁.1, h₂.2⟩))
  le_antisymm u v h₁ h₂ := Subtype.ext (
    h₁.elim
      (fun h₁ => h₂.elim (fun h₂ => le_antisymm h₁ h₂)
        (fun h₂ =>
          have hvx : v.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne (le_trans h₂.2 h₁) (Ne.symm hne)) (lt_of_le_of_ne h₂.1 v.2)
          le_antisymm (hvx ▸ h₁) (hvx ▸ h₂.2)))
      (fun h₁ => h₂.elim
        (fun h₂ =>
          have hux : u.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne (le_trans h₁.2 h₂) (Ne.symm hne)) (lt_of_le_of_ne h₁.1 u.2)
          le_antisymm (hux ▸ h₁.2) (hux ▸ h₂))
        (fun h₂ =>
          have hux : u.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne h₂.2 (Ne.symm hne)) (lt_of_le_of_ne h₁.1 u.2)
          have hvx : v.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne h₁.2 (Ne.symm hne)) (lt_of_le_of_ne h₂.1 v.2)
          hux.trans hvx.symm)))

private lemma qat {L : Type*} [Lattice L] (hdim : mx L)
    {x y : L} (hxy : x ⋖ y) (p q : CoverContract y) :
   ∃ s:CoverContract y,CoverContractLE x y p s∧CoverContractLE x y q s ∧
     ∀ w:CoverContract y,CoverContractLE x y p w→CoverContractLE x y q w →
       CoverContractLE x y s w:=by
 have hcase_cross : ∀(a b:CoverContract y),a.1≤y → ¬a.1≤x → ¬b.1≤y →
     ∃ s:CoverContract y,CoverContractLE x y a s∧CoverContractLE x y b s ∧
       ∀ w:CoverContract y,CoverContractLE x y a w→CoverContractLE x y b w →
        CoverContractLE x y s w:=by
   intro a b hay hnax hnby
   let u₁:L:=a.1⊔b.1;let u₂:L:=x⊔b.1;have hu₁_ne:u₁≠y:=fun h=>hnby (mj le_sup_right (le_of_eq h))
   have hu₂_ne:u₂≠y:=fun h=>hnby (mj le_sup_right (le_of_eq h))
   have hcomp:u₁≤u₂∨u₂≤u₁:=by
     by_contra hnc
     push Not at hnc;have hna : ¬a.1≤u₂:=fun h=>hnc.1 (sup_le h le_sup_right)
     have hnx : ¬x≤u₁:=fun h=>hnc.2 (sup_le h le_sup_right)
     rcases hdim with ⟨L₁,L₂,hiff⟩
     have hsym : ∀(M₁ M₂:mg L),(∀ z₁ z₂:L,z₁≤z₂↔(@LE.le L M₁.toLE z₁ z₂∧@LE.le L M₂.toLE z₁ z₂)) →
        @LT.lt L M₁.toLT u₁ x→False:=by
       intro M₁ M₂ hM hlt₁;have ha_u₁:@LE.le L M₁.toLE a.1 u₁:=((hM _ _).mp le_sup_left).1
       have hb_u₁:@LE.le L M₁.toLE b.1 u₁:=((hM _ _).mp le_sup_right).1
       have hxy₁:@LE.le L M₁.toLE x y:=((hM _ _).mp (mo hxy.1)).1
       have hxu₂:@LE.le L M₁.toLE x u₂:=((hM _ _).mp le_sup_left).1
       have ha_u₂₁:@LE.le L M₁.toLE a.1 u₂ :=
        @le_trans L M₁.toPreorder _ _ _ ha_u₁
         (@le_trans L M₁.toPreorder _ _ _ (@le_of_lt L M₁.toPreorder _ _ hlt₁) hxu₂)
       have hby₁:@LE.le L M₁.toLE b.1 y :=
        @le_trans L M₁.toPreorder _ _ _ hb_u₁
         (@le_trans L M₁.toPreorder _ _ _ (@le_of_lt L M₁.toPreorder _ _ hlt₁) hxy₁)
       have hnot_by₂ : ¬@LE.le L M₂.toLE b.1 y:=fun h=>hnby ((hM _ _).mpr ⟨hby₁,h⟩)
       have hyb₂:@LT.lt L M₂.toLT y b.1:=@lt_of_not_ge L M₂ _ _ hnot_by₂
       have hay₂:@LE.le L M₂.toLE a.1 y:=((hM _ _).mp hay).2
       have hbu₂₂:@LE.le L M₂.toLE b.1 u₂:=((hM _ _).mp le_sup_right).2
       have ha_u₂₂:@LE.le L M₂.toLE a.1 u₂ :=
        @le_trans L M₂.toPreorder _ _ _ hay₂
         (@le_trans L M₂.toPreorder _ _ _ (@le_of_lt L M₂.toPreorder _ _ hyb₂) hbu₂₂)
       exact hna ((hM _ _).mpr ⟨ha_u₂₁,ha_u₂₂⟩)
     have hnot_both : ¬(@LE.le L L₁.toLE x u₁∧@LE.le L L₂.toLE x u₁) :=
       fun h=>hnx ((hiff _ _).mpr h)
     by_cases h1:@LE.le L L₁.toLE x u₁
     · have h2 : ¬@LE.le L L₂.toLE x u₁:=fun h=>hnot_both ⟨h1,h⟩
       exact hsym L₂ L₁ (fun z₁ z₂=>(hiff z₁ z₂).trans and_comm) (@lt_of_not_ge L L₂ _ _ h2)
     · exact hsym L₁ L₂ hiff (@lt_of_not_ge L L₁ _ _ h1)
   have hub : ∀ w:CoverContract y,CoverContractLE x y a w→CoverContractLE x y b w →
       u₁≤w.1∨u₂≤w.1:=by
     intro w haw hbw
     have hbw':b.1≤w.1:=hbw.elim id fun h=>absurd h.1 hnby
     exact haw.elim (fun h=>Or.inl (sup_le h hbw')) (fun h=>Or.inr (sup_le h.2 hbw'))
   rcases hcomp with h12 | h21
   · refine⟨⟨u₁,hu₁_ne⟩,Or.inl le_sup_left,Or.inl le_sup_right,fun w ha hb => ?_⟩
     exact Or.inl ((hub w ha hb).elim id (mj h12))
   · refine⟨⟨u₂,hu₂_ne⟩,Or.inr ⟨hay,le_sup_left⟩,Or.inl le_sup_right,fun w ha hb => ?_⟩
     exact Or.inl ((hub w ha hb).elim (mj h21) id)
 by_cases hpy:p.1≤y <;> by_cases hqy:q.1≤y
 · by_cases heq:p.1⊔q.1=y
   · refine⟨⟨x,ne_of_lt hxy.1⟩,Or.inr ⟨hpy,le_rfl⟩,Or.inr ⟨hqy,le_rfl⟩,fun w hpw hqw => ?_⟩
     rcases hpw with hpw | ⟨_,hxw⟩
     · rcases hqw with hqw | ⟨_,hxw⟩
       · exact Or.inl (mj (mo hxy.1) (mj (le_of_eq heq.symm) (sup_le hpw hqw)))
       · exact Or.inl hxw
     · exact Or.inl hxw
   · refine⟨⟨p.1⊔q.1,heq⟩,Or.inl le_sup_left,Or.inl le_sup_right,fun w hpw hqw => ?_⟩
     have hsy:p.1⊔q.1≤y:=sup_le hpy hqy
     rcases hpw with hpw | ⟨_,hxw⟩
     · rcases hqw with hqw | ⟨_,hxw⟩
       · exact Or.inl (sup_le hpw hqw)
       · exact Or.inr ⟨hsy,hxw⟩
     · exact Or.inr ⟨hsy,hxw⟩
 · by_cases hpx:p.1≤x
   · have hne:p.1⊔q.1≠y:=fun h=>hqy (mj le_sup_right (le_of_eq h))
     refine⟨⟨p.1⊔q.1,hne⟩,Or.inl le_sup_left,Or.inl le_sup_right,fun w hpw hqw => ?_⟩
     have hpw':p.1≤w.1:=hpw.elim id fun h=>mj hpx h.2
     have hqw':q.1≤w.1:=hqw.elim id fun h=>absurd h.1 hqy;exact Or.inl (sup_le hpw' hqw')
   · exact hcase_cross p q hpy hpx hqy
 · by_cases hqx:q.1≤x
   · have hne:p.1⊔q.1≠y:=fun h=>hpy (mj le_sup_left (le_of_eq h))
     refine⟨⟨p.1⊔q.1,hne⟩,Or.inl le_sup_left,Or.inl le_sup_right,fun w hpw hqw => ?_⟩
     have hpw':p.1≤w.1:=hpw.elim id fun h=>absurd h.1 hpy
     have hqw':q.1≤w.1:=hqw.elim id fun h=>mj hqx h.2;exact Or.inl (sup_le hpw' hqw')
   · obtain⟨s,h1,h2,h3⟩:=hcase_cross q p hqy hqx hpy;exact⟨s,h2,h1,fun w hp hq=>h3 w hq hp⟩
 · have hne:p.1⊔q.1≠y:=fun h=>hpy (mj le_sup_left (le_of_eq h))
   refine⟨⟨p.1⊔q.1,hne⟩,Or.inl le_sup_left,Or.inl le_sup_right,fun w hpw hqw => ?_⟩
   exact Or.inl (sup_le (hpw.elim id fun h=>absurd h.1 hpy) (hqw.elim id fun h=>absurd h.1 hqy))
private noncomputable abbrev qO {Q : Type*} (po : mf Q)
    (htot : ∀ a b : Q, @LE.le Q po.toLE a b ∨ @LE.le Q po.toLE b a) : mg Q :=
 letI:DecidableLE Q:=fun a b=>Classical.dec (@LE.le Q po.toLE a b)
 letI:DecidableLT Q:=fun a b=>Classical.dec (@LT.lt Q po.toLT a b)
 letI:DecidableEq Q:=Classical.decEq Q
 { po with
  le_total:=htot
  toDecidableLE := ‹_›
  toDecidableLT := ‹_›
  toDecidableEq := ‹_›
  min:=fun a b=>if @LE.le Q po.toLE a b then a else b
  max:=fun a b=>if @LE.le Q po.toLE a b then b else a
  min_def:=fun _ _=>rfl
  max_def:=fun _ _=>rfl
  compare:=fun a b =>
   if @LT.lt Q po.toLT a b then Ordering.lt else if a=b then Ordering.eq else Ordering.gt
  compare_eq_compareOfLessAndEq:=fun _ _=>rfl}
private noncomputable abbrev zs {Q : Type*} (po : mf Q) [mi Q]
    (bot : Q) (hbot : ∀ a : Q, @LE.le Q po.toLE bot a)
    (hsup : ∀ a b : Q, ∃ s : Q, @LE.le Q po.toLE a s ∧ @LE.le Q po.toLE b s ∧
      ∀ w : Q, @LE.le Q po.toLE a w → @LE.le Q po.toLE b w → @LE.le Q po.toLE s w) :
  Lattice Q :=
 let supFn:Q→Q→Q:=fun a b=>Classical.choose (hsup a b)
 let sl:SemilatticeSup Q :=
  { po with
   sup:=supFn
   le_sup_left:=fun a b=>(Classical.choose_spec (hsup a b)).1
   le_sup_right:=fun a b=>(Classical.choose_spec (hsup a b)).2.1
   sup_le:=fun a b c=>(Classical.choose_spec (hsup a b)).2.2 c}
 let finSup:Finset Q→Q:=fun S =>if hS:S.Nonempty then @Finset.sup' Q Q sl S hS id else bot
 have hle_fs : ∀(S:Finset Q) (u:Q),u∈S→@LE.le Q po.toLE u (finSup S) :=fun S u hu=>by
   have hS:S.Nonempty:=⟨u,hu⟩
   change @LE.le Q sl.toLE u (if h:S.Nonempty then @Finset.sup' Q Q sl S h id else bot)
   rw[dif_pos hS];exact @Finset.le_sup' Q Q sl S id u hu
 have hfs_le : ∀(S:Finset Q) (w:Q),(∀ u∈S,@LE.le Q po.toLE u w)→@LE.le Q po.toLE (finSup S) w :=
  fun S w hw=>by
   change @LE.le Q sl.toLE (if h:S.Nonempty then @Finset.sup' Q Q sl S h id else bot) w
   by_cases hS:S.Nonempty
   · rw[dif_pos hS];exact @Finset.sup'_le Q Q sl S hS id w hw
   · rw[dif_neg hS];exact hbot w
 let lowSet:Q→Q→Finset Q:=fun a b =>
  @Finset.filter Q (fun u:Q=>@LE.le Q po.toLE u a∧@LE.le Q po.toLE u b)
   (fun _=>Classical.dec _) univ
 have hlow : ∀(a b u:Q),u∈lowSet a b↔(@LE.le Q po.toLE u a∧@LE.le Q po.toLE u b) :=fun a b u=>by
   simp only[lowSet,mF,mI,true_and]
 { sl with
  inf:=fun a b=>finSup (lowSet a b)
  inf_le_left:=fun a b=>hfs_le (lowSet a b) a fun u hu=>((hlow a b u).mp hu).1
  inf_le_right:=fun a b=>hfs_le (lowSet a b) b fun u hu=>((hlow a b u).mp hu).2
  le_inf:=fun c a b hca hcb=>hle_fs (lowSet a b) c ((hlow a b c).mpr ⟨hca,hcb⟩)}
private lemma qaC {L : Type*} [mf L] (hdim : mx L) {x y : L} (hxy : x ⋖ y) :
    @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy):=by
  classical
  rcases hdim with ⟨L₁,L₂,hiff⟩
  let tier:mg L→L→Fin 6:=fun M z =>if @LT.lt L M.toLT z x then 0 else if z=x then 2
    else if @LT.lt L M.toLT z y then (if z≤y then 1 else 4)
    else if z=y then 3
    else 5
  let shiftLin : ∀ M:mg L,(∀ a b:L,a≤b→@LE.le L M.toLE a b)→mg L:=fun M _ =>
    qO
      { le := fun a b => (tier M a).1 < (tier M b).1 ∨
          (tier M a=tier M b∧@LE.le L M.toLE a b)
        lt:=fun a b=>(tier M a).1<(tier M b).1 ∨(tier M a=tier M b∧@LT.lt L M.toLT a b)
        le_refl:=fun a=>Or.inr ⟨rfl,@le_refl L M.toPreorder a⟩
        le_trans:=fun a b c h₁ h₂=>by
          rcases h₁ with h₁ | ⟨ht₁,h₁⟩ <;> rcases h₂ with h₂ | ⟨ht₂,h₂⟩
          · exact Or.inl (lt_trans h₁ h₂)
          · exact Or.inl (ht₂▸h₁)
          · exact Or.inl (ht₁.symm▸h₂)
          · exact Or.inr ⟨ht₁.trans ht₂,@le_trans L M.toPreorder _ _ _ h₁ h₂⟩
        lt_iff_le_not_ge:=fun a b=>by
          constructor
          · rintro (h | ⟨ht,h⟩)
            · exact⟨Or.inl h,fun hg=>hg.elim (fun h'=>by omega)
                (fun⟨ht',_⟩=>by rw[ht'] at h;omega)⟩
            · refine⟨Or.inr ⟨ht,@le_of_lt L M.toPreorder _ _ h⟩,fun hg => ?_⟩
              rcases hg with h' | ⟨_,h'⟩
              · rw[ht] at h';omega
              · exact @not_le_of_gt L M.toPreorder _ _ h h'
          · rintro⟨h | ⟨ht,h⟩,hng⟩
            · exact Or.inl h
            · exact Or.inr ⟨ht,@lt_of_le_not_ge L M.toPreorder _ _ h fun hba =>
                hng (Or.inr ⟨ht.symm,hba⟩)⟩
        le_antisymm:=fun a b h₁ h₂=>by
          rcases h₁ with h₁ | ⟨ht₁,h₁⟩ <;> rcases h₂ with h₂ | ⟨ht₂,h₂⟩
          · omega
          · rw[ht₂] at h₁;omega
          · rw[ht₁] at h₂;omega
          · exact @le_antisymm L M.toPartialOrder _ _ h₁ h₂}
      (fun a b=>by
        rcases lt_trichotomy (tier M a).1 (tier M b).1 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact(@le_total L M a b).imp (fun h'=>Or.inr ⟨me h,h'⟩) (fun h'=>Or.inr ⟨me h.symm,h'⟩)
        · exact Or.inr (Or.inl h))
  have htier_cases : ∀(M:mg L),@LT.lt L M.toLT x y →
      ∀ z:L,(tier M z=0∧@LT.lt L M.toLT z x) ∨
        (tier M z=1∧@LT.lt L M.toLT x z∧@LT.lt L M.toLT z y∧z≤y) ∨
        (tier M z=2∧z=x) ∨
        (tier M z=3∧z=y) ∨
        (tier M z=4∧@LT.lt L M.toLT x z∧@LT.lt L M.toLT z y ∧ ¬z≤y) ∨
        (tier M z=5∧@LT.lt L M.toLT y z):=by
    intro M hxyM z;dsimp only[tier]
    by_cases h1:@LT.lt L M.toLT z x
    · rw[if_pos h1];exact Or.inl ⟨rfl,h1⟩
    · rw[if_neg h1]
      by_cases h2:z=x
      · rw[if_pos h2];exact Or.inr (Or.inr (Or.inl ⟨rfl,h2⟩))
      · rw[if_neg h2]
        have hxz:@LT.lt L M.toLT x z :=
          @lt_of_le_of_ne L M.toPartialOrder _ _ (@le_of_not_gt L M _ _ h1) (Ne.symm h2)
        by_cases h3:@LT.lt L M.toLT z y
        · rw[if_pos h3]
          by_cases h4:z≤y
          · rw[if_pos h4];exact Or.inr (Or.inl ⟨rfl,hxz,h3,h4⟩)
          · rw[if_neg h4];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hxz,h3,h4⟩))))
        · rw[if_neg h3]
          by_cases h5:z=y
          · rw[if_pos h5];exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h5⟩)))
          · rw[if_neg h5]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
              @lt_of_le_of_ne L M.toPartialOrder _ _ (@le_of_not_gt L M _ _ h3) (Ne.symm h5)⟩))))
  have hext : ∀(M:mg L) (hM : ∀ a b:L,a≤b→@LE.le L M.toLE a b)
      (a b:L),a≤b→@LE.le L (shiftLin M hM).toLE a b:=by
    intro M hM a b hab
    have hxyM:@LT.lt L M.toLT x y :=
      @lt_of_le_of_ne L M.toPartialOrder _ _ (hM _ _ (mo hxy.1)) (ne_of_lt hxy.1)
    have habM:@LE.le L M.toLE a b:=hM a b hab
    change (tier M a).1<(tier M b).1∨(tier M a=tier M b∧@LE.le L M.toLE a b)
    by_cases hlt:(tier M a).1<(tier M b).1
    · exact Or.inl hlt
    · by_cases heq:tier M a=tier M b
      · exact Or.inr ⟨heq,habM⟩
      · exfalso
        have hgt:(tier M b).1<(tier M a).1:=by
          have:(tier M a).1≠(tier M b).1:=fun h=>heq (me h)
          omega
        have hcontra:@LT.lt L M.toLT b a→False :=fun h=>@not_le_of_gt L M.toPreorder b a h habM
        have htrM : ∀{u v w:L},@LT.lt L M.toLT u v→@LT.lt L M.toLT v w →
            @LT.lt L M.toLT u w:=fun h1 h2=>@lt_trans L M.toPreorder _ _ _ h1 h2
        rcases htier_cases M hxyM a with ⟨ha,ha1⟩ | ⟨ha,ha1,_,_⟩ | ⟨ha,hax⟩ |
          ⟨ha,hay⟩ | ⟨ha,ha1,_,ha3⟩ | ⟨ha,ha1⟩ <;>
        rcases htier_cases M hxyM b with ⟨hb,hb1⟩ | ⟨hb,hb0,hb2,hb3⟩ | ⟨hb,hbx⟩ |
          ⟨hb,hby⟩ | ⟨hb,_,hb2,_⟩ | ⟨hb,hb1⟩
        all_goals
          rw[ha,hb] at hgt;change (_ : ℕ)<_ at hgt
          try omega
          try subst hax
          try subst hay
          try subst hbx
          try subst hby
          try exact hcontra (htrM hb1 (htrM hxyM ha1))
          try exact hcontra (htrM hb1 hxyM)
          try exact hcontra (htrM hb2 ha1)
          try exact hcontra (htrM hxyM ha1)
          try exact hcontra (htrM hb1 ha1)
          try exact hcontra hb1
          try exact hcontra ha1
          try exact hcontra hb2
          try exact hcontra hxyM
          try exact ha3 (mj hab hb3)
          try exact ha3 hab
          try exact(hxy.2 (ml hab fun h=>@lt_irrefl L M.toPreorder _ (h▸hb0))
            (ml hb3 fun h=>@lt_irrefl L M.toPreorder _ (h▸hb2)))
  have hM₁ : ∀ a b:L,a≤b→@LE.le L L₁.toLE a b:=fun a b h=>((hiff a b).mp h).1
  have hM₂ : ∀ a b:L,a≤b→@LE.le L L₂.toLE a b:=fun a b h=>((hiff a b).mp h).2
  let S₁:=shiftLin L₁ hM₁;let S₂:=shiftLin L₂ hM₂
  let Q₁:mg (CoverContract y) :=
    @LinearOrder.lift' (CoverContract y) L S₁ Subtype.val Subtype.val_injective
  let Q₂:mg (CoverContract y) :=
    @LinearOrder.lift' (CoverContract y) L S₂ Subtype.val Subtype.val_injective
  have hcross_le : ∀(M:mg L) (hM : ∀ a b:L,a≤b→@LE.le L M.toLE a b)
      (u v:CoverContract y),u.1≤y→x≤v.1 →
      @LE.le L (shiftLin M hM).toLE u.1 v.1:=by
    intro M hM u v huy hxv;have huyS:=hext M hM u.1 y huy;have hxvS:=hext M hM x v.1 hxv
    have hxyM:@LT.lt L M.toLT x y :=
      @lt_of_le_of_ne L M.toPartialOrder _ _ (hM _ _ (mo hxy.1)) (ne_of_lt hxy.1)
    have htx:tier M x=2:=by
      rcases htier_cases M hxyM x with ⟨h,c⟩ | ⟨h,c,_,_⟩ | ⟨h,_⟩ |
        ⟨h,c⟩ | ⟨h,c,_,_⟩ | ⟨h,c⟩
      · exact absurd c (@lt_irrefl L M.toPreorder x)
      · exact absurd c (@lt_irrefl L M.toPreorder x)
      · exact h
      · exact absurd c (ne_of_lt hxy.1)
      · exact absurd c (@lt_irrefl L M.toPreorder x)
      · exact absurd (@lt_trans L M.toPreorder _ _ _ hxyM c) (@lt_irrefl L M.toPreorder x)
    have hty:tier M y=3:=by
      rcases htier_cases M hxyM y with ⟨h,c⟩ | ⟨h,_,c,_⟩ | ⟨h,c⟩ |
        ⟨h,_⟩ | ⟨h,_,c,_⟩ | ⟨h,c⟩
      · exact absurd (@lt_trans L M.toPreorder _ _ _ hxyM c) (@lt_irrefl L M.toPreorder x)
      · exact absurd c (@lt_irrefl L M.toPreorder y)
      · exact absurd c.symm (ne_of_lt hxy.1)
      · exact h
      · exact absurd c (@lt_irrefl L M.toPreorder y)
      · exact absurd c (@lt_irrefl L M.toPreorder y)
    have huxS:@LE.le L (shiftLin M hM).toLE u.1 x:=by
      change (tier M u.1).1<(tier M y).1∨_ at huyS;rw[hty] at huyS
      change (tier M u.1).1<(tier M x).1∨_;rw[htx]
      rcases huyS with hlt | ⟨heq,_⟩
      · change (tier M u.1).1<3 at hlt
        by_cases h2:(tier M u.1).1=2
        · have hux:u.1=x:=by
            rcases htier_cases M hxyM u.1 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩ |
              ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
            all_goals first | exact h | (rw [h] at h2; change (_ : ℕ) = 2 at h2; omega)
          subst hux;exact Or.inr ⟨htx,@le_refl L M.toPreorder _⟩
        · exact Or.inl (by change (tier M u.1).1<2;omega)
      · exfalso
        rcases htier_cases M hxyM u.1 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ |
          ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩
        · rw[h] at heq;exact absurd (mT Fin.val heq) (by omega)
        · rw[h] at heq;exact absurd (mT Fin.val heq) (by omega)
        · rw[h] at heq;exact absurd (mT Fin.val heq) (by omega)
        · exact u.2 h
        · rw[h] at heq;exact absurd (mT Fin.val heq) (by omega)
        · rw[h] at heq;exact absurd (mT Fin.val heq) (by omega)
    exact @le_trans L (shiftLin M hM).toPreorder _ _ _ huxS hxvS
  have hrev : ∀(M₁ M₂:mg L) (hM₁' : ∀ a b:L,a≤b→@LE.le L M₁.toLE a b)
      (hM₂' : ∀ a b:L,a≤b→@LE.le L M₂.toLE a b),
      (∀ a b:L,a≤b↔(@LE.le L M₁.toLE a b∧@LE.le L M₂.toLE a b)) →
      ∀ u v:CoverContract y,@LE.le L (shiftLin M₁ hM₁').toLE u.1 v.1 →
        @LE.le L (shiftLin M₂ hM₂').toLE u.1 v.1 →
        @LT.lt L M₁.toLT v.1 u.1 →
        u.1≤y∧x≤v.1:=by
    intro M₁ M₂ hM₁' hM₂' hM u v hs₁ hs₂ hvu₁
    have hxy₁:@LT.lt L M₁.toLT x y :=
      @lt_of_le_of_ne L M₁.toPartialOrder _ _ (hM₁' _ _ (mo hxy.1)) (ne_of_lt hxy.1)
    have hxy₂:@LT.lt L M₂.toLT x y :=
      @lt_of_le_of_ne L M₂.toPartialOrder _ _ (hM₂' _ _ (mo hxy.1)) (ne_of_lt hxy.1)
    have hlt_tier:(tier M₁ u.1).1<(tier M₁ v.1).1 :=
      hs₁.elim id fun⟨_,hle⟩=>absurd hle (@not_le_of_gt L M₁.toPreorder _ _ hvu₁)
    rcases htier_cases M₁ hxy₁ u.1 with ⟨hu,hu1⟩ | ⟨hu,_,hu2,hu3⟩ | ⟨hu,hu1⟩ |
      ⟨_,hu1⟩ | ⟨hu,_,hu2,_⟩ | ⟨hu,hu1⟩
    · exfalso
      rcases htier_cases M₁ hxy₁ v.1 with ⟨hv,_⟩ | ⟨_,hv1,_,_⟩ | ⟨_,rfl⟩ |
        ⟨_,hv1⟩ | ⟨_,hv1,_,_⟩ | ⟨_,hv1⟩
      · rw[hu,hv] at hlt_tier;omega
      · exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hu1
          (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁))
      · exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hu1 hvu₁)
      · exact v.2 hv1
      · exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hu1
          (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁))
      · exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hu1
          (@lt_trans L M₁.toPreorder _ _ _ hxy₁ (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁)))
    · refine⟨hu3, ?_⟩
      rcases htier_cases M₁ hxy₁ v.1 with ⟨hv,_⟩ | ⟨hv,_⟩ | ⟨_,hv1⟩ |
        ⟨_,hv1⟩ | ⟨_,hv1,_,hv3⟩ | ⟨_,hv1⟩
      · rw[hu,hv] at hlt_tier;change 1<0 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 1<1 at hlt_tier;omega
      · exact hv1▸le_rfl
      · exact absurd hv1 v.2
      · refine(hM x v.1).mpr ⟨@le_of_lt L M₁.toPreorder _ _ hv1, ?_⟩
        by_contra hnot
        have hvx₂:@LT.lt L M₂.toLT v.1 x:=@lt_of_not_ge L M₂ _ _ hnot
        have htv₂:tier M₂ v.1=0:=by dsimp only[tier];rw[if_pos hvx₂]
        have hvy₁:@LE.le L M₁.toLE v.1 y :=
          @le_of_lt L M₁.toPreorder _ _ (@lt_trans L M₁.toPreorder _ _ _ hvu₁ hu2)
        have hvy₂:@LE.le L M₂.toLE v.1 y :=
          @le_of_lt L M₂.toPreorder _ _ (@lt_trans L M₂.toPreorder _ _ _ hvx₂ hxy₂)
        exact hv3 ((hM v.1 y).mpr ⟨hvy₁,hvy₂⟩)
      · exact absurd (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁)
          (@not_lt_of_gt L M₁.toPreorder _ _ hu2)
    · exfalso
      rcases htier_cases M₁ hxy₁ v.1 with ⟨hv,_⟩ | ⟨hv,_⟩ | ⟨hv,_⟩ |
        ⟨_,hv1⟩ | ⟨_,hv1,_,_⟩ | ⟨_,hv1⟩
      · rw[hu,hv] at hlt_tier;change 2<0 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 2<1 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 2<2 at hlt_tier;omega
      · exact v.2 hv1
      · rw[hu1] at hvu₁
        exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁)
      · rw[hu1] at hvu₁
        exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hxy₁
          (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁))
    · exact absurd hu1 u.2
    · exfalso
      rcases htier_cases M₁ hxy₁ v.1 with ⟨hv,_⟩ | ⟨hv,_⟩ | ⟨hv,_⟩ |
        ⟨hv,_⟩ | ⟨hv,_⟩ | ⟨_,hv1⟩
      · rw[hu,hv] at hlt_tier;change 4<0 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 4<1 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 4<2 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 4<3 at hlt_tier;omega
      · rw[hu,hv] at hlt_tier;change 4<4 at hlt_tier;omega
      · exact @lt_irrefl L M₁.toPreorder _ (@lt_trans L M₁.toPreorder _ _ _ hu2
          (@lt_trans L M₁.toPreorder _ _ _ hv1 hvu₁))
    · exfalso
      have:(tier M₁ v.1).1≤5:=Nat.le_of_lt_succ (tier M₁ v.1).2
      rw[hu] at hlt_tier;change 5<_ at hlt_tier;omega
  refine⟨Q₁,Q₂,fun u v => ?_⟩
  constructor
  · rintro (huv | ⟨huy,hxv⟩)
    · exact⟨hext L₁ hM₁ u.1 v.1 huv,hext L₂ hM₂ u.1 v.1 huv⟩
    · exact⟨hcross_le L₁ hM₁ u v huy hxv,hcross_le L₂ hM₂ u v huy hxv⟩
  · rintro⟨hs₁,hs₂⟩
    by_cases huv:u.1≤v.1
    · exact Or.inl huv
    · by_cases h1:@LE.le L L₁.toLE u.1 v.1
      · have h2 : ¬@LE.le L L₂.toLE u.1 v.1:=fun h=>huv ((hiff _ _).mpr ⟨h1,h⟩)
        exact Or.inr (hrev L₂ L₁ hM₂ hM₁ (fun a b=>(hiff a b).trans and_comm)
          u v hs₂ hs₁ (@lt_of_not_ge L L₂ _ _ h2))
      · exact Or.inr (hrev L₁ L₂ hM₁ hM₂ hiff u v hs₁ hs₂ (@lt_of_not_ge L L₁ _ _ h1))
private lemma xL {L : Type*} [Lattice L] [Finite L] (hdim : mx L) {x y : L} (hxy : x ⋖ y) :
  (∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy) ∧
  @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy) ∧
  (∀ f:L→oL,f x=f y →
   ∃(p:@OrderHom L (CoverContract y) _ (coverContractPartialOrder hxy).toPreorder)
    (h:@OrderHom (CoverContract y) L (coverContractPartialOrder hxy).toPreorder _),
    ∀ z:L,h (p z)=f z):=by
 classical
 cases nonempty_fintype L
 have hneL:mh L:=⟨x⟩;let bL:L:=univ.inf' Finset.univ_nonempty id
 have hbL : ∀ z:L,bL≤z:=fun z=>inf'_le id (mI z)
 have hb_ne:bL≠y:=fun h=>not_le_of_gt hxy.1 (h▸hbL x);let po:=coverContractPartialOrder hxy
 let lat:=zs po ⟨bL,hb_ne⟩ (fun u=>Or.inl (hbL u.1)) (qat hdim hxy)
 have hpo:lat.toPartialOrder=po:=PartialOrder.ext fun _ _=>Iff.rfl
 refine⟨⟨lat,hpo⟩,qaC hdim hxy,fun f hfxy => ?_⟩
 let xSub:CoverContract y:=⟨x,ne_of_lt hxy.1⟩
 let p:@OrderHom L (CoverContract y) _ po.toPreorder :=
  @OrderHom.mk L (CoverContract y) _ po.toPreorder (fun z=>if hz:z=y then xSub else ⟨z,hz⟩)
   (fun a b hab=>by
    by_cases ha:a=y <;> by_cases hb:b=y
    · change CoverContractLE x y (if hz:a=y then xSub else ⟨a,hz⟩)
       (if hz:b=y then xSub else ⟨b,hz⟩)
      rw[dif_pos ha,dif_pos hb];exact Or.inl le_rfl
    · change CoverContractLE x y (if hz:a=y then xSub else ⟨a,hz⟩)
       (if hz:b=y then xSub else ⟨b,hz⟩)
      rw[dif_pos ha,dif_neg hb];exact Or.inl (mj (mo hxy.1) (ha▸hab))
    · change CoverContractLE x y (if hz:a=y then xSub else ⟨a,hz⟩)
       (if hz:b=y then xSub else ⟨b,hz⟩)
      rw[dif_neg ha,dif_pos hb];exact Or.inr ⟨hb▸hab,le_rfl⟩
    · change CoverContractLE x y (if hz:a=y then xSub else ⟨a,hz⟩)
       (if hz:b=y then xSub else ⟨b,hz⟩)
      rw[dif_neg ha,dif_neg hb];exact Or.inl hab)
 let h:@OrderHom (CoverContract y) L po.toPreorder _ :=
  @OrderHom.mk (CoverContract y) L po.toPreorder _ (fun u=>f u.1)
   (fun u v huv=>huv.elim (fun hle=>f.monotone hle)
    fun⟨huy,hxv⟩=>mj (f.monotone huy) (hfxy▸f.monotone hxv))
 refine⟨p,h,fun z => ?_⟩
 change f (if hz:z=y then xSub else ⟨z,hz⟩).1=f z
 by_cases hz:z=y
 · rw[dif_pos hz,hz];exact hfxy
 · rw[dif_neg hz]

/-- Pillar C (planar cover-contraction theorem): for every finite lattice `L` of Dushnik-Miller
order dimension at most `2` and every covering pair `CovBy x y` in `L`, the cover contraction
`CoverContract y` has cardinality `|L| - 1`, carries a finite lattice structure extending
`coverContractPartialOrder hxy`, still has order dimension at most `2`, and factors every
monotone endomorphism `f : L -> L` satisfying `f x = f y`. -/
theorem planar_coverContraction_lattice_and_dim (L : Type*) [Lattice L] [Fintype L]
    (hdim : IsOrderDimLeTwo L) {x y : L} (hxy : x ⋖ y) :
    Nat.card (CoverContract y) + 1 = Fintype.card L ∧
    (∃ lat : Lattice (CoverContract y),
      lat.toPartialOrder = coverContractPartialOrder hxy) ∧
    @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy) ∧
    (∀ f : L →o L, f x = f y →
      ∃ (p : @OrderHom L (CoverContract y) _ (coverContractPartialOrder hxy).toPreorder)
        (h : @OrderHom (CoverContract y) L (coverContractPartialOrder hxy).toPreorder _),
        ∀ z : L, h (p z) = f z) := by
 classical
 have hcard:Nat.card (CoverContract y)+1=card L:=by
  rw[mM];have hpos:1≤card L:=Fintype.card_pos_iff.mpr ⟨x⟩
  have hcompl:card (CoverContract y)=card L-1:=by
   have h0:=Fintype.card_subtype_compl (fun z:L=>z=y)
   have h1:card {z:L // z=y}=1:=Fintype.card_unique;rw[h1] at h0;exact h0
  omega
 exact⟨hcard,xL hdim hxy⟩

/-- The three-dimensional Boolean cube `[1]^3 = Fin 2 x Fin 2 x Fin 2` of cardinality `8`. -/
abbrev BoolCube3 : Type :=
  Fin 2 × Fin 2 × Fin 2
private abbrev nD := BoolCube3

private lemma xM : ¬mx nD:=by
  rintro⟨L₁,L₂,hiff⟩
  let a:Fin 3→nD
    | 0=>(1,0,0)
    | 1=>(0,1,0)
    | 2=>(0,0,1)
  let c:Fin 3→nD
    | 0=>(0,1,1)
    | 1=>(1,0,1)
    | 2=>(1,1,0)
  have hle : ∀ i j:Fin 3,i≠j→a i≤c j:=by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        exact⟨mV _,mV _,mV _⟩ |
        exact⟨le_rfl,mV _,mV _⟩ |
        exact⟨mV _,le_rfl,mV _⟩ |
        exact⟨mV _,mV _,le_rfl⟩
  have hnle : ∀ i:Fin 3, ¬a i≤c i:=by
    intro i
    fin_cases i
    · rintro⟨h,_,_⟩;change (1 : ℕ)≤0 at h;omega
    · rintro⟨_,h,_⟩;change (1 : ℕ)≤0 at h;omega
    · rintro⟨_,_,h⟩;change (1 : ℕ)≤0 at h;omega
  have hcycle : ∀(M:mg nD),(∀ u v:nD,u≤v→@LE.le nD M.toLE u v) →
      ∀ i j:Fin 3,i≠j → @LT.lt nD M.toLT (c i) (a i) → @LT.lt nD M.toLT (c j) (a j)→False:=by
    intro M hM i j hij hi hj
    have h1:@LT.lt nD M.toLT (a i) (a j) :=
      @lt_of_le_of_lt nD M.toPreorder _ _ _ (hM _ _ (hle i j hij)) hj
    have h2:@LT.lt nD M.toLT (a j) (a i) :=
      @lt_of_le_of_lt nD M.toPreorder _ _ _ (hM _ _ (hle j i hij.symm)) hi
    exact @lt_irrefl nD M.toPreorder _ (@lt_trans nD M.toPreorder _ _ _ h1 h2)
  have hchoose : ∀ i:Fin 3,@LT.lt nD L₁.toLT (c i) (a i)∨@LT.lt nD L₂.toLT (c i) (a i):=by
    intro i
    by_cases h1:@LE.le nD L₁.toLE (a i) (c i)
    · have h2 : ¬@LE.le nD L₂.toLE (a i) (c i):=fun h=>hnle i ((hiff _ _).mpr ⟨h1,h⟩)
      exact Or.inr (@lt_of_not_ge nD L₂ _ _ h2)
    · exact Or.inl (@lt_of_not_ge nD L₁ _ _ h1)
  have hM₁ : ∀ u v,u≤v→@LE.le nD L₁.toLE u v:=fun u v h=>((hiff u v).mp h).1
  have hM₂ : ∀ u v,u≤v→@LE.le nD L₂.toLE u v:=fun u v h=>((hiff u v).mp h).2
  rcases hchoose 0 with h0 | h0 <;> rcases hchoose 1 with h1 | h1 <;>
    rcases hchoose 2 with h2 | h2
  · exact hcycle L₁ hM₁ 0 1 (by omega) h0 h1
  · exact hcycle L₁ hM₁ 0 1 (by omega) h0 h1
  · exact hcycle L₁ hM₁ 0 2 (by omega) h0 h2
  · exact hcycle L₂ hM₂ 1 2 (by omega) h1 h2
  · exact hcycle L₁ hM₁ 1 2 (by omega) h1 h2
  · exact hcycle L₂ hM₂ 0 2 (by omega) h0 h2
  · exact hcycle L₂ hM₂ 0 1 (by omega) h0 h1
  · exact hcycle L₂ hM₂ 0 1 (by omega) h0 h1
private def qaN : nD≃onD where
 toFun z:=(z.2.1,z.1,z.2.2)
 invFun z:=(z.2.1,z.1,z.2.2)
 left_inv _:=rfl
 right_inv _:=rfl
 map_rel_iff':=⟨fun⟨h1,h2,h3⟩=>⟨h2,h1,h3⟩,fun⟨h1,h2,h3⟩=>⟨h2,h1,h3⟩⟩
private def qaX : nD≃onD where
 toFun z:=(z.1,z.2.2,z.2.1)
 invFun z:=(z.1,z.2.2,z.2.1)
 left_inv _:=rfl
 right_inv _:=rfl
 map_rel_iff':=⟨fun⟨h1,h2,h3⟩=>⟨h1,h3,h2⟩,fun⟨h1,h2,h3⟩=>⟨h1,h3,h2⟩⟩
private def qaO : nD≃onD where
 toFun z:=(z.2.2,z.2.1,z.1)
 invFun z:=(z.2.2,z.2.1,z.1)
 left_inv _:=rfl
 right_inv _:=rfl
 map_rel_iff':=⟨fun⟨h1,h2,h3⟩=>⟨h3,h2,h1⟩,fun⟨h1,h2,h3⟩=>⟨h3,h2,h1⟩⟩
private lemma xc {L M : Type*} [mf L] [mf M] (φ : L ≃o M) {x y : L} (hxy : x ⋖ y) :
    ∃(hφ : φ x ⋖ φ y),
      mh (@OrderIso (CoverContract y) (CoverContract (φ y))
        (coverContractPartialOrder hxy).toLE (coverContractPartialOrder hφ).toLE):=by
  have hφ : φ x ⋖ φ y :=
    ⟨φ.lt_iff_lt.mpr hxy.1,fun z h1 h2 =>
      hxy.2 (by have h1' := φ.symm.lt_iff_lt.mpr h1;rwa[φ.symm_apply_apply] at h1')
        (by have h2' := φ.symm.lt_iff_lt.mpr h2;rwa[φ.symm_apply_apply] at h2')⟩
  refine⟨hφ,⟨RelIso.mk
    { toFun := fun u => ⟨φ u.1, fun h => u.2 (φ.injective h)⟩
      invFun:=fun v=>⟨φ.symm v.1,fun h=>v.2 (by
        have hv := φ.apply_symm_apply v.1;rw[h] at hv;exact hv.symm)⟩
      left_inv:=fun u=>mQ (φ.symm_apply_apply u.1)
      right_inv:=fun v=>mQ (φ.apply_symm_apply v.1)}
    (fun{a b}=>by
      change (φ a.1 ≤ φ b.1∨(φ a.1 ≤ φ y ∧ φ x ≤ φ b.1)) ↔(a.1≤b.1∨(a.1≤y∧x≤b.1))
      rw[φ.map_rel_iff, φ.map_rel_iff, φ.map_rel_iff])⟩⟩
private lemma qae :
  let x:nD:=(1,0,0);let y:nD:=(1,1,0)
  ∀ hxy:x ⋖ y,
   ¬ ∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy:=by
 rintro x y hxy ⟨lat,hlat⟩
 have hle_eq : ∀ u v:CoverContract y,@LE.le _ lat.toLE u v↔CoverContractLE x y u v:=by
  intro u v;rw[show lat.toLE=(coverContractPartialOrder hxy).toLE from
   mT (fun q:mf _=>q.toLE) hlat];rfl
 let p:CoverContract y:=⟨(0,1,0),fun h=>by
  have:=mT (fun z:nD=>z.1.1) h;change 0=1 at this;omega⟩
 let q:CoverContract y:=⟨(0,0,1),fun h=>by
  have:=mT (fun z:nD=>z.1.1) h;change 0=1 at this;omega⟩
 let u₁:CoverContract y:=⟨(0,1,1),fun h=>by
  have:=mT (fun z:nD=>z.1.1) h;change 0=1 at this;omega⟩
 let u₂:CoverContract y:=⟨(1,0,1),fun h=>by
  have:=mT (fun z:nD=>z.2.1.1) h;change 0=1 at this;omega⟩
 let s:CoverContract y:=@Max.max _ lat.toMax p q
 have hps:CoverContractLE x y p s:=(hle_eq p s).mp (@le_sup_left _ lat.toSemilatticeSup p q)
 have hqs:CoverContractLE x y q s:=(hle_eq q s).mp (@le_sup_right _ lat.toSemilatticeSup p q)
 have hsu₁:CoverContractLE x y s u₁:=(hle_eq s u₁).mp
  (@sup_le _ lat.toSemilatticeSup p q u₁ ((hle_eq p u₁).mpr (Or.inl ⟨le_rfl,le_rfl,mV 1⟩))
   ((hle_eq q u₁).mpr (Or.inl ⟨le_rfl,mV 1,le_rfl⟩)))
 have hsu₂:CoverContractLE x y s u₂:=(hle_eq s u₂).mp
  (@sup_le _ lat.toSemilatticeSup p q u₂
   ((hle_eq p u₂).mpr (Or.inr ⟨⟨mV 1,le_rfl,le_rfl⟩,⟨le_rfl,le_rfl,mV 1⟩⟩))
   ((hle_eq q u₂).mpr (Or.inl ⟨mV 1,le_rfl,le_rfl⟩)))
 have hqs':(0,0,1)≤s.1:=hqs.elim id fun⟨hqy,_⟩ =>
  absurd hqy.2.2 (by change ¬(1 : ℕ)≤0;omega)
 have hs3:s.1.2.2=1:=me (by have:1≤s.1.2.2.1:=hqs'.2.2;omega)
 have hsnoty : ¬s.1≤y:=fun h=>by
  have:s.1.2.2.1≤0:=h.2.2
  rw[hs3] at this;change 1≤0 at this;omega
 have hsu₁':s.1≤(0,1,1):=hsu₁.elim id fun h=>absurd h.1 hsnoty
 have hsu₂':s.1≤(1,0,1):=hsu₂.elim id fun h=>absurd h.1 hsnoty
 have hs1:s.1.1=0:=me (by have:s.1.1.1≤0:=hsu₁'.1;omega)
 have hs2:s.1.2.1=0:=me (by have:s.1.2.1.1≤0:=hsu₂'.2.1;omega)
 rcases hps with hps' | ⟨_,hxs⟩
 · have:1≤s.1.2.1.1:=hps'.2.1;rw[hs2] at this;omega
 · have:1≤s.1.1.1:=hxs.1;rw[hs1] at this;omega
private lemma xn :
    let x:nD:=(0,0,0);let y:nD:=(1,0,0)
    ∀ hxy:x ⋖ y,
      (∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy) ∧
      @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy):=by
  intro x y hxy
  classical
  have hx0:x=(0,0,0):=by
    rcases x with ⟨x1,x2,x3⟩
    have hle:=mo hxy.1;have hne:=ne_of_lt hxy.1
    fin_cases x1 <;> fin_cases x2 <;> fin_cases x3
    · rfl
    all_goals
      first
      | exact absurd rfl hne
      | (exfalso;have:=hle.2.1;change (1 : ℕ)≤0 at this;omega)
      | (exfalso;have:=hle.2.2;change (1 : ℕ)≤0 at this;omega)
  let emb:nD→m6 (2,2)
    | (0,0,0)=>(0,0)
    | (1,0,0)=>(0,0)
    | (0,1,0)=>(1,0)
    | (0,0,1)=>(0,1)
    | (1,1,0)=>(2,0)
    | (0,1,1)=>(1,1)
    | (1,0,1)=>(0,2)
    | (1,1,1)=>(2,2)
  have hemb_iff : ∀ u v:CoverContract y,emb u.1≤emb v.1↔CoverContractLE x y u v:=by
    rintro⟨⟨a1,a2,a3⟩,ha⟩ ⟨⟨b1,b2,b3⟩,hb⟩;rw[hx0];unfold CoverContractLE
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3
    all_goals
      first
      | exact absurd rfl ha
      | (fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
          first
          | exact absurd rfl hb
          | simp[emb,y])
  have hdim:@IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy) :=
    @qd (CoverContract y) (m6 (2,2)) (coverContractPartialOrder hxy) _
      { toFun := fun u => emb u.1
        inj':=fun u v h=>@le_antisymm _ (coverContractPartialOrder hxy) u v
          ((hemb_iff u v).mp (le_of_eq h)) ((hemb_iff v u).mp (le_of_eq h.symm))
        map_rel_iff':=hemb_iff _ _}
      (qb _ _)
  have hneY : ∀ z:nD,(z.1.1=0∨z.2.1.1=1∨z.2.2.1=1)→z≠y :=fun z hz h=>by
      have h1:z.1.1=1:=mT (fun t:nD=>t.1.1) h;have h2:z.2.1.1=0:=mT (fun t:nD=>t.2.1.1) h
      have h3:z.2.2.1=0:=mT (fun t:nD=>t.2.2.1) h;omega
  let rRow:Fin 3→Fin 3→CoverContract y
    | 0,0=>⟨(0,0,0),hneY _ (Or.inl rfl)⟩
    | 0,1=>⟨(0,0,1),hneY _ (Or.inl rfl)⟩
    | 0,2=>⟨(1,0,1),hneY _ (Or.inr (Or.inr rfl))⟩
    | 1,0=>⟨(0,1,0),hneY _ (Or.inl rfl)⟩
    | 1,1=>⟨(0,1,1),hneY _ (Or.inl rfl)⟩
    | 1,2=>⟨(1,1,1),hneY _ (Or.inr (Or.inl rfl))⟩
    | 2,0=>⟨(1,1,0),hneY _ (Or.inr (Or.inl rfl))⟩
    | 2,1=>⟨(1,1,1),hneY _ (Or.inr (Or.inl rfl))⟩
    | 2,2=>⟨(1,1,1),hneY _ (Or.inr (Or.inl rfl))⟩
  let rGrid:m6 (2,2)→CoverContract y:=fun p=>rRow p.1 p.2
  have hri : ∀ u:CoverContract y,rGrid (emb u.1)=u:=by
    rintro⟨⟨a1,a2,a3⟩,ha⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
      first | exact absurd rfl ha | rfl
  have hrmono : ∀ p q:m6 (2,2),p≤q→emb (rGrid p).1≤emb (rGrid q).1:=by
    have hchk : ∀(x1 x2 y1 y2 : ℕ),(x1≤y1∧x2≤y2)→(x1≤y1∧x2≤y2) :=fun _ _ _ _ h=>h
    have hr1 : ∀(j i₁ i₂:Fin 3),i₁ ≤ i₂→emb (rRow i₁ j).1≤emb (rRow i₂ j).1:=by
      intro j i₁ i₂ h;rw[Fin.le_def] at h
      fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
        first
        | (dsimp[rRow,emb];simp only[Prod.mk_le_mk,Fin.le_def];dsimp;apply hchk;omega)
        | (exfalso;dsimp at h;omega)
    have hr2 : ∀(i j₁ j₂:Fin 3),j₁≤j₂→emb (rRow i j₁).1≤emb (rRow i j₂).1:=by
      intro i j₁ j₂ h;rw[Fin.le_def] at h
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first
        | (dsimp[rRow,emb];simp only[Prod.mk_le_mk,Fin.le_def];dsimp;apply hchk;omega)
        | (exfalso;dsimp at h;omega)
    exact fun p q ⟨hi,hj⟩=>mj (hr1 p.2 p.1 q.1 hi) (hr2 q.1 p.2 q.2 hj)
  let po:=coverContractPartialOrder hxy
  let lat:Lattice (CoverContract y) :=
    @latticeOfRetract (CoverContract y) (m6 (2,2)) po _
      (@OrderHom.mk _ _ po.toPreorder _ (fun u=>emb u.1) (fun u v h=>(hemb_iff u v).mpr h))
      (@OrderHom.mk _ _ _ po.toPreorder rGrid (fun p q h=>(hemb_iff _ _).mp (hrmono p q h)))
      hri
  exact⟨⟨lat,PartialOrder.ext fun _ _=>Iff.rfl⟩,hdim⟩
private lemma qaH :
    let x:nD:=(0,1,1);let y:nD:=(1,1,1)
    ∀ hxy:x ⋖ y,
      (∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy) ∧
      @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy):=by
  intro x y hxy;let x₀:nD:=(0,0,0);let y₀:nD:=(1,0,0)
  have hxy₀:x₀ ⋖ y₀:=by
    refine⟨ml ⟨mV 1,le_rfl,le_rfl⟩ (fun h=>by
      have:=mT (fun z:nD=>z.1.1) h;change 0=1 at this;omega), ?_⟩
    rintro⟨z1,z2,z3⟩ h1 h2
    have hz2:z2=0:=me (by have:z2.1≤0:=h2.1.2.1;omega)
    have hz3:z3=0:=me (by have:z3.1≤0:=h2.1.2.2;omega)
    subst hz2 hz3
    fin_cases z1
    · exact h1.2 le_rfl
    · exact h2.2 le_rfl
  obtain⟨⟨lat₀,hlat₀⟩,L₁,L₂,hiff₀⟩:=xn hxy₀;let comp1:Fin 2→Fin 2:=fun i=>1-i
  let neg:nD→nD:=fun z=>(1-z.1,1-z.2.1,1-z.2.2)
  have hneg_inv : ∀ z:nD,neg (neg z)=z:=by
    rintro⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have hneg_anti : ∀ a b:nD,neg a≤neg b↔b≤a:=by
    rintro⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩
    have hbit : ∀ s t:Fin 2,(1-s:Fin 2)≤1-t↔t≤s:=by
      have hchk : ∀ a b c d : ℕ, (a≤b↔c≤d)→(a≤b↔c≤d):=fun _ _ _ _ h=>h
      intro s t;fin_cases s <;> fin_cases t <;> (apply hchk;omega)
    exact⟨fun⟨h1,h2,h3⟩=>⟨(hbit a1 b1).mp h1,(hbit a2 b2).mp h2,(hbit a3 b3).mp h3⟩,
      fun⟨h1,h2,h3⟩=>⟨(hbit a1 b1).mpr h1,(hbit a2 b2).mpr h2,(hbit a3 b3).mpr h3⟩⟩
  let tr:CoverContract y→CoverContract y₀:=fun u =>
    ⟨if u.1=x then x₀ else neg u.1,by
      by_cases hu:u.1=x
      · rw[if_pos hu];intro h;have:=mT (fun z:nD=>z.1.1) h;change 0=1 at this;omega
      · rw[if_neg hu];intro h
        have:=mT neg h;rw[hneg_inv] at this;exact hu this⟩
  let trInv:CoverContract y₀→CoverContract y:=fun v =>
    ⟨if v.1=x₀ then x else neg v.1,by
      by_cases hv:v.1=x₀
      · rw[if_pos hv];intro h;have:=mT (fun z:nD=>z.1.1) h;change 0=1 at this;omega
      · rw[if_neg hv];intro h
        have:=mT neg h;rw[hneg_inv] at this;exact hv this⟩
  have htr_left : ∀ u,trInv (tr u)=u:=by
    rintro⟨u,hu⟩;apply mQ
    by_cases hux:u=x
    · subst hux;rfl
    · have hne0:neg u≠x₀:=fun h=>hu (by
        have:=mT neg h;rwa[hneg_inv] at this)
      change (if (if u=x then x₀ else neg u)=x₀ then x else neg (if u=x then x₀ else neg u)) =u
      rw[if_neg hux,if_neg hne0,hneg_inv]
  have htr_right : ∀ v,tr (trInv v)=v:=by
    rintro⟨v,hv⟩;apply mQ
    by_cases hvx:v=x₀
    · subst hvx;rfl
    · have hnex:neg v≠x:=fun h=>hv (by
        have:=mT neg h;rwa[hneg_inv] at this)
      change (if (if v=x₀ then x else neg v)=x then x₀ else neg (if v=x₀ then x else neg v)) =v
      rw[if_neg hvx,if_neg hnex,hneg_inv]
  have htr_anti : ∀ u v:CoverContract y,
      CoverContractLE x₀ y₀ (tr v) (tr u)↔CoverContractLE x y u v:=by
    intro u v
    by_cases hu:u.1=x <;> by_cases hv:v.1=x
    · have heq:u=v:=mQ (hu.trans hv.symm);rw[heq];exact⟨fun _=>Or.inl le_rfl,fun _=>Or.inl le_rfl⟩
    · have htu:(tr u).1=x₀:=if_pos hu;have htv:(tr v).1=neg v.1:=if_neg hv
      change (tr v).1≤(tr u).1∨((tr v).1≤y₀∧x₀≤(tr u).1) ↔u.1≤v.1∨(u.1≤y∧x≤v.1);rw[htu,htv,hu]
      have hxle:x₀≤x₀:=le_rfl;have hyle:v.1≤y:=⟨mW _,mW _,mW _⟩;constructor
      · rintro (h | ⟨h,_⟩)
        · have:neg v.1≤neg y:=h
          exact absurd (mS hyle ((hneg_anti v.1 y).mp this)) v.2
        · have:neg v.1≤neg x:=h
          exact Or.inl ((hneg_anti v.1 x).mp this)
      · rintro (h | ⟨_,h⟩) <;>
        exact Or.inr ⟨(hneg_anti v.1 x).mpr h,hxle⟩
    · have htv:(tr v).1=x₀:=if_pos hv;have htu:(tr u).1=neg u.1:=if_neg hu
      change (tr v).1≤(tr u).1∨((tr v).1≤y₀∧x₀≤(tr u).1) ↔u.1≤v.1∨(u.1≤y∧x≤v.1);rw[htv,htu,hv]
      exact⟨fun _=>Or.inr ⟨⟨mW _,mW _,mW _⟩,le_rfl⟩,fun _=>Or.inl ⟨mV _,mV _,mV _⟩⟩
    · have htu:(tr u).1=neg u.1:=if_neg hu;have htv:(tr v).1=neg v.1:=if_neg hv
      change (tr v).1≤(tr u).1∨((tr v).1≤y₀∧x₀≤(tr u).1) ↔u.1≤v.1∨(u.1≤y∧x≤v.1)
      rw[htu,htv,hneg_anti];constructor
      · rintro (h | ⟨h,_⟩)
        · exact Or.inl h
        · have hxv:x≤v.1:=by
            have:neg v.1≤neg x:=h
            exact(hneg_anti v.1 x).mp this
          exact Or.inr ⟨⟨mW _,mW _,mW _⟩,hxv⟩
      · rintro (h | ⟨_,h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨(hneg_anti v.1 x).mpr h,⟨mV _,mV _,mV _⟩⟩
  have hle0 : ∀ a b:CoverContract y₀,@LE.le _ lat₀.toLE a b↔CoverContractLE x₀ y₀ a b:=by
    intro a b;rw[show lat₀.toLE=(coverContractPartialOrder hxy₀).toLE from
      mT (fun q:mf _=>q.toLE) hlat₀];rfl
  let lat:Lattice (CoverContract y) :=
    { coverContractPartialOrder hxy with
      sup:=fun a b=>trInv (@Min.min _ lat₀.toMin (tr a) (tr b))
      le_sup_left:=fun a b=>(htr_anti _ _).mp (by
        rw[htr_right];exact(hle0 _ _).mp (@inf_le_left _ lat₀.toSemilatticeInf _ _))
      le_sup_right:=fun a b=>(htr_anti _ _).mp (by
        rw[htr_right];exact(hle0 _ _).mp (@inf_le_right _ lat₀.toSemilatticeInf _ _))
      sup_le:=fun a b c ha hb=>(htr_anti _ _).mp (by
        rw[htr_right];exact(hle0 _ _).mp (@le_inf _ lat₀.toSemilatticeInf _ _ _
          ((hle0 _ _).mpr ((htr_anti _ _).mpr ha)) ((hle0 _ _).mpr ((htr_anti _ _).mpr hb))))
      inf:=fun a b=>trInv (@Max.max _ lat₀.toMax (tr a) (tr b))
      inf_le_left:=fun a b=>(htr_anti _ _).mp (by
        rw[htr_right];exact(hle0 _ _).mp (@le_sup_left _ lat₀.toSemilatticeSup _ _))
      inf_le_right:=fun a b=>(htr_anti _ _).mp (by
        rw[htr_right];exact(hle0 _ _).mp (@le_sup_right _ lat₀.toSemilatticeSup _ _))
      le_inf:=fun c a b ha hb=>(htr_anti _ _).mp (by
        rw[htr_right];exact(hle0 _ _).mp (@sup_le _ lat₀.toSemilatticeSup _ _ _
          ((hle0 _ _).mpr ((htr_anti _ _).mpr ha)) ((hle0 _ _).mpr ((htr_anti _ _).mpr hb))))}
  classical
  let dualLin:mg (CoverContract y₀)→mg (CoverContract y):=fun M =>
    qO
      { le := fun a b => @LE.le _ M.toLE (tr b) (tr a)
        lt:=fun a b=>@LT.lt _ M.toLT (tr b) (tr a)
        le_refl:=fun a=>@le_refl _ M.toPreorder (tr a)
        le_trans:=fun _ _ _ h1 h2=>@le_trans _ M.toPreorder _ _ _ h2 h1
        lt_iff_le_not_ge:=fun _ _=>@lt_iff_le_not_ge _ M.toPreorder _ _
        le_antisymm:=fun a b h1 h2=>by
          have:=@le_antisymm _ M.toPartialOrder _ _ h2 h1
          rw[←htr_left a,←htr_left b,this]}
      (fun a b=>@le_total _ M (tr b) (tr a))
  exact⟨⟨lat,PartialOrder.ext fun _ _=>Iff.rfl⟩,dualLin L₁,dualLin L₂,
    fun u v=>(htr_anti u v).symm.trans (hiff₀ (tr v) (tr u))⟩
private lemma xo {L M : Type} [mf L] [mf M] {x y : L} {x' y' : M} {hxy : x ⋖ y} {hxy' : x' ⋖ y'}
    (ψ : @OrderIso (CoverContract y) (CoverContract y')
      (coverContractPartialOrder hxy).toLE (coverContractPartialOrder hxy').toLE) :
  ((∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy) ↔
   (∃ lat':Lattice (CoverContract y'),lat'.toPartialOrder=coverContractPartialOrder hxy')) ∧
  (@IsOrderDimLeTwo _ (coverContractPartialOrder hxy) ↔
   @IsOrderDimLeTwo _ (coverContractPartialOrder hxy')):=by
 have hlat_fwd : ∀{A B:Type} (pA:mf A) (pB:mf B),@OrderIso A B pA.toLE pB.toLE →
    (∃ lB:Lattice B,lB.toPartialOrder=pB) →
    (∃ lA:Lattice A,lA.toPartialOrder=pA):=by
  intro A B pA pB φ ⟨lB,hlB⟩
  have hle : ∀ u v:B,@LE.le B lB.toLE u v↔@LE.le B pB.toLE u v:=by
    intro u v;rw[show lB.toLE=pB.toLE from mT (fun q:mf B=>q.toLE) hlB]
  have hr : ∀ z:B, φ (φ.toEquiv.symm z)=z := φ.toEquiv.right_inv
  exact⟨{ pA with
    sup:=fun a b => φ.toEquiv.symm (@Max.max B lB.toMax (φ a) (φ b))
    le_sup_left:=fun a b => φ.map_rel_iff.mp (by
     rw[hr];exact(hle _ _).mp (@le_sup_left B lB.toSemilatticeSup _ _))
    le_sup_right:=fun a b => φ.map_rel_iff.mp (by
     rw[hr];exact(hle _ _).mp (@le_sup_right B lB.toSemilatticeSup _ _))
    sup_le:=fun a b c ha hb => φ.map_rel_iff.mp (by
     rw[hr];exact(hle _ _).mp (@sup_le B lB.toSemilatticeSup _ _ _
      ((hle _ _).mpr (φ.map_rel_iff.mpr ha)) ((hle _ _).mpr (φ.map_rel_iff.mpr hb))))
    inf:=fun a b => φ.toEquiv.symm (@Min.min B lB.toMin (φ a) (φ b))
    inf_le_left:=fun a b => φ.map_rel_iff.mp (by
     rw[hr];exact(hle _ _).mp (@inf_le_left B lB.toSemilatticeInf _ _))
    inf_le_right:=fun a b => φ.map_rel_iff.mp (by
     rw[hr];exact(hle _ _).mp (@inf_le_right B lB.toSemilatticeInf _ _))
    le_inf:=fun c a b ha hb => φ.map_rel_iff.mp (by
     rw[hr];exact(hle _ _).mp (@le_inf B lB.toSemilatticeInf _ _ _
      ((hle _ _).mpr (φ.map_rel_iff.mpr ha)) ((hle _ _).mpr (φ.map_rel_iff.mpr hb))))},
    PartialOrder.ext fun _ _=>Iff.rfl⟩
 let ψs:@OrderIso (CoverContract y') (CoverContract y)
    (coverContractPartialOrder hxy').toLE (coverContractPartialOrder hxy).toLE :=
  RelIso.symm ψ
 refine⟨⟨hlat_fwd _ _ ψs,hlat_fwd _ _ ψ⟩,
  ⟨@qd _ _ (coverContractPartialOrder hxy')
     (coverContractPartialOrder hxy) (RelIso.toRelEmbedding ψs),
   @qd _ _ (coverContractPartialOrder hxy)
     (coverContractPartialOrder hxy') (RelIso.toRelEmbedding ψ)⟩⟩
private def zx (z : nD) : ℕ :=z.1.1+z.2.1.1+z.2.2.1
private lemma xx (x y : nD) : x ⋖ y↔x≤y∧zx y=zx x+1:=by
 constructor
 · intro h;have hle:=mo h.1;have h1:x.1.1≤y.1.1:=hle.1;have h2:x.2.1.1≤y.2.1.1:=hle.2.1
   have h3:x.2.2.1≤y.2.2.1:=hle.2.2
   have hgt:zx x<zx y:=by
     dsimp only[zx]
     by_contra heq
     exact h.1.2 (by
      refine⟨by change y.1.1≤x.1.1;omega,
       by change y.2.1.1≤x.2.1.1;omega,
       by change y.2.2.1≤x.2.2.1;omega⟩)
   refine⟨hle, ?_⟩
   by_contra hne
   have hge2:zx x+2≤zx y:=by omega
   rcases x with ⟨x1,x2,x3⟩
   rcases y with ⟨y1,y2,y3⟩
   change x1.1≤y1.1 at h1;change x2.1≤y2.1 at h2;change x3.1≤y3.1 at h3
   change x1.1+x2.1+x3.1+2≤y1.1+y2.1+y3.1 at hge2
   by_cases d1:x1.1<y1.1
   · have hx1:x1=0:=me (by omega)
     have hy1:y1=1:=me (by omega)
     exact h.2 (c:=(1,x2,x3)) (ml ⟨mW x1,le_rfl,le_rfl⟩ (fun he=>by
       have:=mT (fun z:nD=>z.1.1) he
       rw[hx1] at this;change 0=1 at this;omega))
      (ml ⟨by rw[hy1],h2,h3⟩ (fun he=>by
       have h2':x2.1=y2.1:=mT (fun z:nD=>z.2.1.1) he
       have h3':x3.1=y3.1:=mT (fun z:nD=>z.2.2.1) he
       omega))
   · have hx2:x2=0:=me (by omega)
     have hy2:y2=1:=me (by omega)
     exact h.2 (c:=(x1,1,x3)) (ml ⟨le_rfl,mW x2,le_rfl⟩ (fun he=>by
       have:=mT (fun z:nD=>z.2.1.1) he
       rw[hx2] at this;change 0=1 at this;omega))
      (ml ⟨h1,by rw[hy2],h3⟩ (fun he=>by
       have h3':x3.1=y3.1:=mT (fun z:nD=>z.2.2.1) he
       omega))
 · rintro⟨hle,hw⟩;have h1:x.1.1≤y.1.1:=hle.1;have h2:x.2.1.1≤y.2.1.1:=hle.2.1
   have h3:x.2.2.1≤y.2.2.1:=hle.2.2
   refine⟨ml hle (fun he=>by rw[he] at hw;omega),fun z hxz hzy => ?_⟩
   have hw1:zx x<zx z:=by
     have a1:x.1.1≤z.1.1:=hxz.1.1;have a2:x.2.1.1≤z.2.1.1:=hxz.1.2.1
     have a3:x.2.2.1≤z.2.2.1:=hxz.1.2.2;dsimp only[zx]
     by_contra he
     exact hxz.2 ⟨by change z.1.1≤x.1.1;omega,
      by change z.2.1.1≤x.2.1.1;omega,by change z.2.2.1≤x.2.2.1;omega⟩
   have hw2:zx z<zx y:=by
     have a1:z.1.1≤y.1.1:=hzy.1.1;have a2:z.2.1.1≤y.2.1.1:=hzy.1.2.1
     have a3:z.2.2.1≤y.2.2.1:=hzy.1.2.2;dsimp only[zx]
     by_contra he
     exact hzy.2 ⟨by change y.1.1≤z.1.1;omega,
      by change y.2.1.1≤z.2.1.1;omega,by change y.2.2.1≤z.2.2.1;omega⟩
   omega

/-- Sharp dimension-`3` dichotomy for Pillar C on the `8`-element Boolean cube `BoolCube3`:
`BoolCube3` fails `IsOrderDimLeTwo`, has exactly `12` covering pairs (`6` boundary covers with
`x = bot \/ y = top` and `6` interior covers with `x != bot /\ y != top`), and a cover
contraction `BoolCube3 / (x = y)` admits a lattice structure if and only if `x = bot \/ y = top`
(in which case it is a `7`-element lattice of Dushnik-Miller order dimension at most `2`). -/
theorem boolCube3_coverContraction_dichotomy :
    ¬ IsOrderDimLeTwo BoolCube3 ∧
    Nat.card { pq : BoolCube3 × BoolCube3 // pq.1 ⋖ pq.2 } = 12 ∧
    Nat.card { pq : BoolCube3 × BoolCube3 // pq.1 ⋖ pq.2 ∧ (pq.1 = ⊥ ∨ pq.2 = ⊤) } = 6 ∧
    (∀ (x y : BoolCube3) (hxy : x ⋖ y),
      ((∃ lat : Lattice (CoverContract y),
          lat.toPartialOrder = coverContractPartialOrder hxy) ↔ (x = ⊥ ∨ y = ⊤)) ∧
      ((x = ⊥ ∨ y = ⊤) →
        @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy))) := by
  have h12:Nat.card {pq:nD×nD // pq.1 ⋖ pq.2}=12:=by
    let covList:Fin 12→nD×nD
      | 0=>((0,0,0),(1,0,0))
      | 1=>((0,0,0),(0,1,0))
      | 2=>((0,0,0),(0,0,1))
      | 3=>((1,0,0),(1,1,0))
      | 4=>((1,0,0),(1,0,1))
      | 5=>((0,1,0),(1,1,0))
      | 6=>((0,1,0),(0,1,1))
      | 7=>((0,0,1),(1,0,1))
      | 8=>((0,0,1),(0,1,1))
      | 9=>((0,1,1),(1,1,1))
      | 10=>((1,0,1),(1,1,1))
      | 11=>((1,1,0),(1,1,1))
    have hcov : ∀ i:Fin 12,(covList i).1 ⋖ (covList i).2:=fun i =>
      (xx _ _).mpr (by
        fin_cases i <;> exact⟨⟨Fin.le_def.mpr (by dsimp[covList];omega),
          Fin.le_def.mpr (by dsimp[covList];omega),
          Fin.le_def.mpr (by dsimp[covList];omega)⟩,rfl⟩)
    symm;rw[←Nat.card_fin 12];refine mN (mP (fun i=>⟨covList i,hcov i⟩) ⟨?_, ?_⟩)
    · intro i j h;have hv:=mT Subtype.val h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; cases hv)
    · rintro⟨⟨⟨x1,x2,x3⟩,⟨y1,y2,y3⟩⟩,hmem⟩
      rcases (xx _ _).mp hmem with ⟨⟨h1,h2,h3⟩,hw⟩
      change x1.1≤y1.1 at h1;change x2.1≤y2.1 at h2;change x3.1≤y3.1 at h3;dsimp only[zx] at hw
      fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
        fin_cases y1 <;> fin_cases y2 <;> fin_cases y3 <;>
        first
        | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | exact⟨3,rfl⟩
        | exact⟨4,rfl⟩ | exact⟨5,rfl⟩ | exact⟨6,rfl⟩ | exact⟨7,rfl⟩
        | exact⟨8,rfl⟩ | exact⟨9,rfl⟩ | exact⟨10,rfl⟩ | exact⟨11,rfl⟩
        | (exfalso;dsimp at h1 h2 h3 hw;omega)
  have h6:Nat.card {pq:nD×nD // pq.1 ⋖ pq.2∧(pq.1 = ⊥ ∨ pq.2 = ⊤)} =6:=by
    let bndList:Fin 6→nD×nD
      | 0=>((0,0,0),(1,0,0))
      | 1=>((0,0,0),(0,1,0))
      | 2=>((0,0,0),(0,0,1))
      | 3=>((0,1,1),(1,1,1))
      | 4=>((1,0,1),(1,1,1))
      | 5=>((1,1,0),(1,1,1))
    have hbnd : ∀ i:Fin 6,(bndList i).1 ⋖ (bndList i).2 ∧
        ((bndList i).1 = ⊥ ∨ (bndList i).2 = ⊤):=fun i =>
      ⟨(xx _ _).mpr (by
        fin_cases i <;> exact⟨⟨Fin.le_def.mpr (by dsimp[bndList];omega),
          Fin.le_def.mpr (by dsimp[bndList];omega),
          Fin.le_def.mpr (by dsimp[bndList];omega)⟩,rfl⟩),
       by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl⟩
    symm;rw[←Nat.card_fin 6];refine mN (mP (fun i=>⟨bndList i,hbnd i⟩) ⟨?_, ?_⟩)
    · intro i j h;have hv:=mT Subtype.val h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; cases hv)
    · rintro⟨⟨⟨x1,x2,x3⟩,⟨y1,y2,y3⟩⟩,⟨hc,hb⟩⟩;obtain⟨⟨h1,h2,h3⟩,hw⟩:=(xx _ _).mp hc
      change x1.1≤y1.1 at h1;change x2.1≤y2.1 at h2;change x3.1≤y3.1 at h3;dsimp only[zx] at hw
      have hb':(x1.1=0∧x2.1=0∧x3.1=0)∨(y1.1=1∧y2.1=1∧y3.1=1) :=
        hb.imp (fun h=>⟨mT (fun z:nD=>z.1.1) h,mT (fun z:nD=>z.2.1.1) h,mT (fun z:nD=>z.2.2.1) h⟩)
          (fun h=>⟨mT (fun z:nD=>z.1.1) h,mT (fun z:nD=>z.2.1.1) h,mT (fun z:nD=>z.2.2.1) h⟩)
      fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
        fin_cases y1 <;> fin_cases y2 <;> fin_cases y3 <;>
        first
        | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩
        | exact⟨3,rfl⟩ | exact⟨4,rfl⟩ | exact⟨5,rfl⟩
        | (exfalso;dsimp at h1 h2 h3 hw hb';
            rcases hb' with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> omega)
  refine⟨xM,h12,h6, ?_⟩
  intro x y hxy
  have hpos:(x = ⊥ ∨ y = ⊤) →
      (∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy) ∧
      @IsOrderDimLeTwo _ (coverContractPartialOrder hxy):=by
    have htr : ∀(φ : nD≃onD),((φ x=(0,0,0) ∧ φ y=(1,0,0))∨(φ x=(0,1,1) ∧ φ y=(1,1,1))) →
        (∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy) ∧
        @IsOrderDimLeTwo _ (coverContractPartialOrder hxy):=by
      intro φ hcase;obtain⟨hφ,⟨ψ⟩⟩:=xc φ hxy;obtain⟨hl,hd⟩:=xo ψ
      rcases hcase with ⟨hx0,hy0⟩ | ⟨hx1,hy1⟩
      · revert hφ ψ hl hd
        rw[hx0,hy0];intro hφ _ hl hd;obtain⟨r1,r2⟩:=xn hφ;exact⟨hl.mpr r1,hd.mpr r2⟩
      · revert hφ ψ hl hd
        rw[hx1,hy1];intro hφ _ hl hd;obtain⟨r1,r2⟩:=qaH hφ;exact⟨hl.mpr r1,hd.mpr r2⟩
    obtain⟨⟨h1,h2,h3⟩,hw⟩:=(xx x y).mp hxy;intro hb
    rcases x with ⟨x1,x2,x3⟩
    rcases y with ⟨y1,y2,y3⟩
    change x1.1≤y1.1 at h1;change x2.1≤y2.1 at h2;change x3.1≤y3.1 at h3;dsimp only[zx] at hw
    rcases hb with hx | hy
    · have:x1=0∧x2=0∧x3=0 :=⟨mT Prod.fst hx,mT (fun z:nD=>z.2.1) hx,mT (fun z:nD=>z.2.2) hx⟩
      rcases this with ⟨rfl,rfl,rfl⟩
      fin_cases y1 <;> fin_cases y2 <;> fin_cases y3 <;>
        first
        | exact htr (OrderIso.refl _) (Or.inl ⟨rfl,rfl⟩)
        | exact htr qaN (Or.inl ⟨rfl,rfl⟩)
        | exact htr qaO (Or.inl ⟨rfl,rfl⟩)
        | (exfalso;dsimp at hw;omega)
    · have:y1=1∧y2=1∧y3=1 :=⟨mT Prod.fst hy,mT (fun z:nD=>z.2.1) hy,mT (fun z:nD=>z.2.2) hy⟩
      rcases this with ⟨rfl,rfl,rfl⟩
      fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
        first
        | exact htr (OrderIso.refl _) (Or.inr ⟨rfl,rfl⟩)
        | exact htr qaN (Or.inr ⟨rfl,rfl⟩)
        | exact htr qaO (Or.inr ⟨rfl,rfl⟩)
        | (exfalso;dsimp at hw;omega)
  have hneg : ¬(x = ⊥ ∨ y = ⊤) →
      ¬ ∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy:=by
    have htr : ∀(φ : nD≃onD), φ x=(1,0,0) → φ y=(1,1,0) →
        ¬ ∃ lat:Lattice (CoverContract y),lat.toPartialOrder=coverContractPartialOrder hxy:=by
      intro φ hx0 hy0;obtain⟨hφ,⟨ψ⟩⟩:=xc φ hxy
      revert hφ ψ
      rw[hx0,hy0];intro hφ ψ hex;exact qae hφ ((xo ψ).1.mp hex)
    obtain⟨⟨h1,h2,h3⟩,hw⟩:=(xx x y).mp hxy;intro hnb;push Not at hnb
    rcases x with ⟨x1,x2,x3⟩
    rcases y with ⟨y1,y2,y3⟩
    change x1.1≤y1.1 at h1;change x2.1≤y2.1 at h2;change x3.1≤y3.1 at h3;dsimp only[zx] at hw
    fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
      fin_cases y1 <;> fin_cases y2 <;> fin_cases y3 <;>
      first
      | exact absurd rfl hnb.1
      | exact absurd rfl hnb.2
      | exact htr (OrderIso.refl _) rfl rfl
      | exact htr qaX rfl rfl
      | exact htr qaN rfl rfl
      | exact htr (qaN.trans qaX) rfl rfl
      | exact htr (qaO.trans qaX) rfl rfl
      | exact htr qaO rfl rfl
      | (exfalso;dsimp at h1 h2 h3 hw;omega)
  exact⟨⟨fun hl=>by_contra fun hnb=>hneg hnb hl,fun hb=>(hpos hb).1⟩,fun hb=>(hpos hb).2⟩
private noncomputable def zC {P : Type*} [Lattice P] [mi P] [mh P]
    (hdim : mx P) (f : P →o P) : mu :=
  let ft:mi (EventualCore f):=qj f
  haveI:mh (EventualCore f):=qm f
  let latK:Lattice (EventualCore f):=qz f
  have hdimK:mx (EventualCore f) :=qd (OrderEmbedding.subtype _) hdim
  let rank:=@Fintype.card _ ft-1
  have hcard:@Fintype.card _ ft=card (Fin (rank+1)):=by
    have hpos:0<@Fintype.card _ ft:=@Fintype.card_pos _ ft inferInstance;rw[mL];omega
  let e:EventualCore f≃Fin (rank+1):=@Fintype.equivOfCardEq _ _ ft _ hcard
  let latF:Lattice (Fin (rank+1)):=@zw _ _ latK e
  let φ : EventualCore f≃oqf (Fin (rank+1)) latF:=@zY _ _ latK e
  have hdimF:@IsOrderDimLeTwo (Fin (rank+1)) latF.toPartialOrder :=
    (q1 latF).mpr (qd φ.symm.toOrderEmbedding hdimK)
  let σB:qf (Fin (rank+1)) latF≃oqf (Fin (rank+1)) latF :=(φ.symm.trans (zi f)).trans φ
  { rank := rank
    lat:=latF
    dim:=hdimF
    aut :=
      { toFun := fun a => (σB ⟨a⟩).val
        invFun:=fun a=>(σB.symm ⟨a⟩).val
        left_inv:=fun a=>mT qf.val (σB.symm_apply_apply ⟨a⟩)
        right_inv:=fun a=>mT qf.val (σB.apply_symm_apply ⟨a⟩)
        map_rel_iff' := σB.map_rel_iff}}
private lemma qe {P : Type*} [Lattice P] [mi P] [mh P] (hdim : mx P) (f : P →o P) :
    CoreRepresents f (Quot.mk mv (zC hdim f)):=by
  let X:=zC hdim f;let ft:mi (EventualCore f):=qj f;have hne:mh (EventualCore f):=qm f
  let latK:Lattice (EventualCore f):=qz f
  have hcard:@Fintype.card _ ft=card (Fin (X.rank+1)):=by
    have hpos:0<@Fintype.card _ ft:=@Fintype.card_pos _ ft hne
    rw[mL];change @Fintype.card _ ft=@Fintype.card _ ft-1+1;omega
  let e:EventualCore f≃Fin (X.rank+1):=@Fintype.equivOfCardEq _ _ ft _ hcard
  let φ : EventualCore f≃oqf (Fin (X.rank+1)) X.lat:=@zY _ _ latK e
  refine⟨X,rfl,
    { toFun := fun x => (φ x).val
      invFun:=fun a => φ.symm ⟨a⟩
      left_inv := φ.left_inv
      right_inv:=fun a=>mT qf.val (φ.apply_symm_apply ⟨a⟩)
      map_rel_iff' := φ.map_rel_iff},
    fun x => ?_⟩
  change (φ (eventualCoreMap f x)).val=(φ (zi f (φ.symm (φ x)))).val;rw[φ.symm_apply_apply];rfl
private lemma zt {P : Type*} [mf P] {f : P →o P}
    {c₁ c₂ : mw} (h₁ : CoreRepresents f c₁) (h₂ : CoreRepresents f c₂) :
  c₁=c₂:=by
 rcases h₁ with ⟨X₁,rfl, φ₁,hφ₁⟩
 rcases h₂ with ⟨X₂,rfl, φ₂,hφ₂⟩
 apply mt
 have hr1 : ∀ z, φ₁ (φ₁.toEquiv.symm z)=z := φ₁.toEquiv.right_inv
 have hl1 : ∀ z, φ₁.toEquiv.symm (φ₁ z)=z := φ₁.toEquiv.left_inv
 refine⟨RelIso.mk (φ₁.toEquiv.symm.trans φ₂.toEquiv)
  (fun{a b} => φ₂.map_rel_iff.trans (by
   have h := φ₁.map_rel_iff (a := φ₁.toEquiv.symm a) (b := φ₁.toEquiv.symm b);rw[hr1,hr1] at h
   exact h.symm)),fun a => ?_⟩
 change φ₂ (φ₁.toEquiv.symm (X₁.aut a))=X₂.aut (φ₂ (φ₁.toEquiv.symm a))
 have h1:=hφ₁ (φ₁.toEquiv.symm a);rw[hr1] at h1;rw[←h1,hl1,hφ₂]
private lemma qE {P Q : Type*} [mf P] [mf Q] {f : P →o P} {g : Q →o Q} {c₁ c₂ : mw}
    (hf : CoreRepresents f c₁) (hg : CoreRepresents g c₂) :
   c₁=c₂↔CoreAutEquiv f g:=by
 rcases hf with ⟨X,rfl, φf,hφf⟩
 rcases hg with ⟨Y,rfl, φg,hφg⟩
 have hrf : ∀ z, φf (φf.toEquiv.symm z)=z := φf.toEquiv.right_inv
 have hlf : ∀ z, φf.toEquiv.symm (φf z)=z := φf.toEquiv.left_inv
 have hrg : ∀ z, φg (φg.toEquiv.symm z)=z := φg.toEquiv.right_inv;refine(qq X Y).trans ?_
 constructor
 · rintro⟨ψ, hψ⟩
   refine⟨RelIso.mk ((φf.toEquiv.trans ψ.toEquiv).trans φg.toEquiv.symm) (fun{a b}=>by
     have hg' := φg.map_rel_iff
      (a := φg.toEquiv.symm (ψ (φf a))) (b := φg.toEquiv.symm (ψ (φf b)))
     rw[hrg,hrg] at hg'
     exact hg'.symm.trans (ψ.map_rel_iff.trans φf.map_rel_iff)),
    fun x => φg.toEquiv.injective ?_⟩
   change φg (φg.toEquiv.symm (ψ (φf (eventualCoreMap f x)))) =
    φg (eventualCoreMap g (φg.toEquiv.symm (ψ (φf x))))
   rw[hrg,hφf,hψ, hφg,hrg]
 · rintro⟨θ, hθ⟩
   refine⟨RelIso.mk ((φf.toEquiv.symm.trans θ.toEquiv).trans φg.toEquiv)
    (fun{a b} => φg.map_rel_iff.trans (θ.map_rel_iff.trans (by
     have hf' := φf.map_rel_iff (a := φf.toEquiv.symm a) (b := φf.toEquiv.symm b)
     rw[hrf,hrf] at hf'
     exact hf'.symm))),fun a => ?_⟩
   change φg (θ (φf.toEquiv.symm (X.aut a)))=Y.aut (φg (θ (φf.toEquiv.symm a)))
   have h1:=hφf (φf.toEquiv.symm a);rw[hrf] at h1;rw[←h1,hlf,hθ, hφg]
private def zJ (X : mu) : nA nC :=traceMap nC
 ⟨⟨X.rank,X.lat,X.dim⟩,qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut⟩
private lemma zF (X Y : mu) (h : mv X Y) : zJ X=zJ Y:=by
 rcases h with ⟨φ, hφ⟩
 have hrf : ∀ z, φ (φ.toEquiv.symm z)=z := φ.toEquiv.right_inv
 have hlf : ∀ z, φ.toEquiv.symm (φ z)=z := φ.toEquiv.left_inv;let A:nC:=⟨X.rank,X.lat,X.dim⟩
 let B:nC:=⟨Y.rank,Y.lat,Y.dim⟩
 let u:A⟶B :=
  @OrderHom.mk _ _ X.lat.toPreorder Y.lat.toPreorder
   (fun a => φ (X.aut a)) (fun _ _ hab => φ.map_rel_iff.mpr (X.aut.map_rel_iff.mpr hab))
 let v:B⟶A :=
  @OrderHom.mk _ _ Y.lat.toPreorder X.lat.toPreorder
   (fun b => φ.toEquiv.symm b) (fun b₁ b₂ hab=>by
    have h1:=hab;rw[←hrf b₁,←hrf b₂] at h1;exact φ.map_rel_iff.mp h1)
 have huv:(u≫v:A⟶A) =qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut :=
  @OrderHom.ext _ _ X.lat.toPreorder X.lat.toPreorder _ _ (funext fun a=>hlf (X.aut a))
 have hvu:(v≫u:B⟶B) =qH Y.lat.toPartialOrder Y.lat.toPartialOrder Y.aut :=
  @OrderHom.ext _ _ Y.lat.toPreorder Y.lat.toPreorder _ _
   (funext fun b=>(hφ (φ.toEquiv.symm b)).trans (mT Y.aut (hrf b)))
 change traceMap nC ⟨A,_⟩=traceMap nC ⟨B,_⟩;rw[←huv,←hvu];exact mt (TraceRel.swap u v)
private lemma xG {L : Type*} [mf L] [Finite L]
    (f : L →o L) (hnsm : ¬ StrictMono f) : ∃ x y:L,x ⋖ y∧f x=f y:=by
 classical
 cases nonempty_fintype L
 have hex : ∃ a b:L,a<b∧f a=f b:=by
  by_contra hno
  apply hnsm
  intro a b hab;exact ml (f.monotone (mo hab)) fun h=>hno ⟨a,b,hab,h⟩
 rcases hex with ⟨a,b,hab,hfab⟩
 let S:Finset L:=univ.filter (fun z=>a<z∧z≤b)
 obtain⟨y,hy,hmin⟩:=Finset.exists_min_image S zo ⟨b,Finset.mem_filter.mpr ⟨mI _,hab,le_rfl⟩⟩
 obtain⟨hay,hyb⟩:=(Finset.mem_filter.mp hy).2
 refine⟨a,y,⟨hay,fun c hac hcy => ?_⟩,le_antisymm (f.monotone (mo hay)) (hfab▸f.monotone hyb)⟩
 exact not_lt_of_ge (hmin c (Finset.mem_filter.mpr ⟨mI _,hac,mj (mo hcy) hyb⟩)) (xg hcy)
private lemma xX : ∀(n : ℕ) (A:nC),A.rank=n → ∀ f:A⟶A,
        traceMap nC ⟨A,f⟩ =zJ (zC ((q1 A.lat).mp A.dim) (qX A.lat A.lat f)):=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA f
    classical
    let LB:=qf (Fin (A.rank+1)) A.lat;have hdimB:mx LB:=(q1 A.lat).mp A.dim
    let fB:LB→oLB:=qX A.lat A.lat f
    have hfactor_smaller :
        ∀(Q:Type) (latQ:Lattice Q) (ftQ:mi Q),@Fintype.card Q ftQ<A.rank+1 →
          @IsOrderDimLeTwo Q latQ.toPartialOrder →
          (u:@OrderHom LB Q _ latQ.toPreorder) →
          (v:@OrderHom Q LB latQ.toPreorder _) →
          (∀ z:LB,v (u z)=fB z) →
          traceMap nC ⟨A,f⟩=zJ (zC hdimB fB):=by
      intro Q latQ ftQ hlt hdimQ u v huv;have hneQ:mh Q:=⟨u ⟨0⟩⟩
      have hpos:0<@Fintype.card Q ftQ:=@Fintype.card_pos Q ftQ hneQ;let m:=@Fintype.card Q ftQ-1
      have hcardQ:@Fintype.card Q ftQ=card (Fin (m+1)):=by rw[mL];omega
      let eQ:Q≃Fin (m+1):=@Fintype.equivOfCardEq Q _ ftQ _ hcardQ
      let latM:Lattice (Fin (m+1)):=@zw Q (Fin (m+1)) latQ eQ
      let φQ:@OrderIso Q (qf (Fin (m+1)) latM) latQ.toLE _ :=@zY Q (Fin (m+1)) latQ eQ
      have hdimM:@IsOrderDimLeTwo (Fin (m+1)) latM.toPartialOrder :=
        (q1 latM).mpr
          (@qd _ Q _ latQ.toPartialOrder (RelIso.toRelEmbedding (RelIso.symm φQ)) hdimQ)
      let B:nC:=⟨m,latM,hdimM⟩
      let uC:A⟶B :=
        @OrderHom.mk _ _ A.lat.toPreorder latM.toPreorder (fun a=>(φQ (u ⟨a⟩)).val)
          (fun _ _ h => φQ.map_rel_iff.mpr (u.monotone h))
      have hrQ : ∀ z, φQ (φQ.toEquiv.symm z)=z := φQ.toEquiv.right_inv
      have hlQ : ∀ z, φQ.toEquiv.symm (φQ z)=z := φQ.toEquiv.left_inv
      let vC:B⟶A :=
        @OrderHom.mk _ _ latM.toPreorder A.lat.toPreorder (fun b=>(v (φQ.toEquiv.symm ⟨b⟩)).val)
          (fun b₁ b₂ h=>v.monotone (by
            have hm := φQ.map_rel_iff (a := φQ.toEquiv.symm ⟨b₁⟩) (b := φQ.toEquiv.symm ⟨b₂⟩)
            rw[hrQ,hrQ] at hm
            exact hm.mp h))
      have huvC:(uC≫vC:A⟶A)=f :=
        @OrderHom.ext _ _ A.lat.toPreorder A.lat.toPreorder _ _ (funext fun a=>by
          change (v (φQ.toEquiv.symm (φQ (u ⟨a⟩)))).val=(fB ⟨a⟩).val
          rw[hlQ,huv])
      have hsw:traceMap nC ⟨A,f⟩=traceMap nC ⟨B,vC≫uC⟩:=by rw[←huvC];exact mt (TraceRel.swap uC vC)
      rw[hsw,ih m (by omega) B rfl (vC≫uC)]
      apply zF
      apply (qq _ _).mp
      refine(qE (qe ((q1 latM).mp hdimM) (qX latM latM (vC≫uC))) (qe hdimB fB)).mpr ?_
      have hcsw:=q4 (qX A.lat latM uC) (qX latM A.lat vC)
      have heq1:(qX latM A.lat vC).comp (qX A.lat latM uC)=fB :=
        mX _ _ (funext fun z=>mT qf.mk
          (mT (fun k:@OrderHom _ _ A.lat.toPreorder A.lat.toPreorder=>k z.val) huvC))
      rw[heq1] at hcsw;exact xI hcsw
    by_cases hbij:mC fB
    · let σB:=qD fB hbij
      let σ : @OrderIso _ _ A.lat.toLE A.lat.toLE :=
        { toFun := fun a => (σB ⟨a⟩).val
          invFun:=fun a=>(σB.symm ⟨a⟩).val
          left_inv:=fun a=>mT qf.val (σB.symm_apply_apply ⟨a⟩)
          right_inv:=fun a=>mT qf.val (σB.apply_symm_apply ⟨a⟩)
          map_rel_iff' := σB.map_rel_iff}
      let X₀:mu:=⟨A.rank,A.lat,A.dim, σ⟩
      have hrep₀:CoreRepresents fB (Quot.mk mv X₀) :=
        ⟨X₀,rfl,
          { toFun := fun z => z.1.val
            invFun:=fun a=>⟨⟨a⟩,fun k=>Function.Surjective.iterate hbij.2 k ⟨a⟩⟩
            left_inv:=fun _=>rfl
            right_inv:=fun _=>rfl
            map_rel_iff':=Iff.rfl},
          fun _=>rfl⟩
      have heq:=zt hrep₀ (qe hdimB fB);exact zF X₀ (zC hdimB fB) ((qq _ _).mp heq)
    · by_cases hJ : ∀ j:LB,IsJoinIrred j→j∈Set.range fB
      · have hnsm : ¬StrictMono fB :=fun hsm=>hbij (z8 fB hsm hJ);obtain⟨x,y,hxy,hfxy⟩:=xG fB hnsm
        obtain⟨hcard,⟨latQ,hlatQ⟩,hdimQ,hfac⟩ :=
          planar_coverContraction_lattice_and_dim LB hdimB hxy
        obtain⟨p,h,hph⟩:=hfac fB hfxy;let ftCC:mi (CoverContract y):=inferInstance
        have hlt:@Fintype.card (CoverContract y) ftCC<A.rank+1:=by
          rw[←@Nat.card_eq_fintype_card (CoverContract y) ftCC];have hcB:card LB=A.rank+1:=xK A.lat
          omega
        have hdimQ':@IsOrderDimLeTwo (CoverContract y) latQ.toPartialOrder:=by rwa[hlatQ]
        have hleQ : ∀ u v:CoverContract y,@LE.le _ latQ.toLE u v↔CoverContractLE x y u v:=by
          intro u v
          rw[show latQ.toLE=(coverContractPartialOrder hxy).toLE from
            mT (fun q:mf _=>q.toLE) hlatQ];rfl
        let pFn:LB→CoverContract y :=
          @OrderHom.toFun LB (CoverContract y) _ (coverContractPartialOrder hxy).toPreorder p
        let hFn:CoverContract y→LB :=
          @OrderHom.toFun (CoverContract y) LB (coverContractPartialOrder hxy).toPreorder _ h
        let hp':@OrderHom LB (CoverContract y) _ latQ.toPreorder :=
          @OrderHom.mk LB (CoverContract y) _ latQ.toPreorder pFn
            (fun a b hab=>(hleQ _ _).mpr
              (@OrderHom.monotone' LB (CoverContract y) _
                (coverContractPartialOrder hxy).toPreorder p a b hab))
        let hh':@OrderHom (CoverContract y) LB latQ.toPreorder _ :=
          @OrderHom.mk (CoverContract y) LB latQ.toPreorder _ hFn
            (fun a b hab=>@OrderHom.monotone' (CoverContract y) LB
              (coverContractPartialOrder hxy).toPreorder _ h a b ((hleQ _ _).mp hab))
        exact hfactor_smaller (CoverContract y) latQ ftCC hlt hdimQ' hp' hh' hph
      · push Not at hJ
        obtain⟨_,_,_,hdimJC,⟨u,v,huv⟩,hstrict⟩:=joinClosure_strict_factorization LB fB
        obtain⟨z₀,hz₀⟩:=hstrict.mpr hJ;let ftJC:mi (JoinClosureSub (Set.range fB)):=inferInstance
        have hlt:@Fintype.card _ ftJC<A.rank+1 :=
          lt_of_lt_of_eq (@Fintype.card_lt_of_injective_not_surjective _ _ ftJC _
            Subtype.val Subtype.val_injective fun hs =>
              let⟨w,hw⟩:=hs z₀;hz₀ (hw▸w.2)) (xK A.lat)
        exact hfactor_smaller (JoinClosureSub (Set.range fB))
          (qag (Set.range fB)) ftJC hlt (hdimJC hdimB) u v
          (fun z=>mT (fun k:LB→oLB=>k z) huv)
private noncomputable def zD (e : nB m8) : mw :=Quot.mk mv
 (zC (qb _ _) (e.2:m6 e.1.dims→om6 e.1.dims))
private lemma xk (e₁ e₂ : nB m8) (h : TraceRel m8 e₁ e₂) : zD e₁=zD e₂:=by
 cases h with
 | @swap A B u v =>
  let u':m6 A.dims→om6 B.dims:=u;let v':m6 B.dims→om6 A.dims:=v
  exact(qE (qe (qb _ _) (v'.comp u')) (qe (qb _ _) (u'.comp v'))).mpr (q4 u' v')
private lemma z5 (A : nC) (f : A ⟶ A) : Quot.lift zD xk (qC (traceMap nC ⟨A,f⟩)) =
  Quot.mk mv (zC (qb _ _) (zj f)) :=
 rfl
private noncomputable def qa : nA m8≃mw where
  toFun:=Quot.lift zD xk
  invFun c:=qC (Quot.lift zJ zF c)
  left_inv z:=by
    obtain⟨⟨A,f⟩,he⟩:=ms (qC.symm z)
    have hz:qC (traceMap nC ⟨A,f⟩)=z:=by
      change qC (Quot.mk _ ⟨A,f⟩)=z;rw[he,qC.apply_symm_apply]
    rw[←hz,z5];apply mT qC;change zJ _=traceMap nC ⟨A,f⟩;rw[xX A.rank A rfl f];apply zF
    apply (qq _ _).mp
    exact(qE (qe (qb _ _) (zj f)) (qe ((q1 A.lat).mp A.dim) (qX A.lat A.lat f))).mpr (zN f)
  right_inv:=by
    intro c;obtain⟨X,rfl⟩:=ms c;let A:nC:=⟨X.rank,X.lat,X.dim⟩
    let fX:A⟶A:=qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut
    change Quot.lift zD xk (qC (traceMap nC ⟨A,fX⟩)) =Quot.mk mv X;rw[z5];let fB:=qX X.lat X.lat fX
    have hrepX:CoreRepresents fB (Quot.mk mv X) :=
      ⟨X,rfl,
        RelIso.mk
          { toFun := fun z => z.1.val
            invFun:=fun a=>⟨⟨a⟩,fun k =>
              Function.Surjective.iterate (zn X.lat X.aut).surjective k ⟨a⟩⟩
            left_inv:=fun _=>rfl
            right_inv:=fun _=>rfl}
          Iff.rfl,
        fun _=>rfl⟩
    exact(qE (qe (qb _ _) (zj fX)) hrepX).mpr (zN fX)
private noncomputable def zc :
  nA m7≃mw where
 toFun z:=qa (traceFunctor retractDelta2Prime z)
 invFun c:=traceFunctor inclDelta2 (qa.symm c)
 left_inv z:=by
  obtain⟨_,hr⟩:=(catTrace_equivalence_and_karoubi m8).1 m7 delta2EquivDelta2Prime;dsimp only
  rw[qa.symm_apply_apply];exact hr z
 right_inv c:=by
  obtain⟨hl,_⟩:=(catTrace_equivalence_and_karoubi m8).1 m7 delta2EquivDelta2Prime;dsimp only
  have hlc:traceFunctor retractDelta2Prime (traceFunctor inclDelta2 (qa.symm c)) =
   qa.symm c:=hl (qa.symm c)
  rw[hlc,qa.apply_symm_apply]
private lemma zO (e' : nB m7) :
  CoreRepresents (e'.2:Delta2PrimeCarrier e'.1.shape→oDelta2PrimeCarrier e'.1.shape)
   (zc (traceMap m7 e')):=by
 rcases e' with ⟨A,f⟩
 let f':Delta2PrimeCarrier A.shape→oDelta2PrimeCarrier A.shape:=f;let ψ := shapeToGrid A.shape
 let g:m6 (shapeToDims A.shape)→om6 (shapeToDims A.shape) :=
  ψ.toOrderEmbedding.toOrderHom.comp (f'.comp ψ.symm.toOrderEmbedding.toOrderHom)
 have hrep_g:CoreRepresents g (zc (traceMap m7 ⟨A,f⟩)):=by
  change CoreRepresents g (zD ⟨⟨shapeToDims A.shape⟩,g⟩);exact qe (qb _ _) g
 rcases hrep_g with ⟨X,hXc, φ, hφ⟩
 have hsw:CoreAutEquiv f' g:=by
  let u:Delta2PrimeCarrier A.shape→om6 (shapeToDims A.shape) :=
   ψ.toOrderEmbedding.toOrderHom.comp f'
  let v:m6 (shapeToDims A.shape)→oDelta2PrimeCarrier A.shape :=
   ψ.symm.toOrderEmbedding.toOrderHom
  have hvu:v.comp u=f':=mX _ _ (funext fun x => ψ.symm_apply_apply (f' x))
  have huv:u.comp v=g:=rfl;have hc:=q4 u v;rwa[hvu,huv] at hc
 rcases hsw with ⟨θ, hθ⟩
 exact⟨X,hXc,RelIso.mk (θ.toEquiv.trans φ.toEquiv)
  (fun{a b} => φ.map_rel_iff.trans θ.map_rel_iff),
  fun x=>by
   change φ (θ (eventualCoreMap f' x))=X.aut (φ (θ x))
   rw[hθ, hφ]⟩

/-- Complete resolution of MathOverflow 485521: the categorical traces of both `Delta2` and
`Delta2Prime` are canonically in bijection with `PlanarLatticeAutClass` (equivariant
order-isomorphism classes of finite nonempty lattices of Dushnik-Miller order dimension at most
`2` equipped with an order-automorphism), both canonical trace maps send every endomorphism to
the class of its eventual image and restricted automorphism, the inclusion `Delta2 -> Delta2Prime`
induces a compatible bijection on traces, and every endomorphism in `Delta2` is trace-equivalent
to its composition with its unique idempotent positive power. -/
theorem mathoverflow_485521 :
    ∃ (Φ₂ : CatTrace Delta2 ≃ PlanarLatticeAutClass)
      (Φ₂' : CatTrace Delta2Prime ≃ PlanarLatticeAutClass),
      (∀ e : CatEndo Delta2,
        CoreRepresents (e.2 : SimplexGrid e.1.dims →o SimplexGrid e.1.dims)
          (Φ₂ (traceMap Delta2 e))) ∧
      (∀ e₁ e₂ : CatEndo Delta2,
        traceMap Delta2 e₁ = traceMap Delta2 e₂ ↔
          CoreAutEquiv (e₁.2 : SimplexGrid e₁.1.dims →o SimplexGrid e₁.1.dims)
            (e₂.2 : SimplexGrid e₂.1.dims →o SimplexGrid e₂.1.dims)) ∧
      (∀ e' : CatEndo Delta2Prime,
        CoreRepresents (e'.2 : Delta2PrimeCarrier e'.1.shape →o Delta2PrimeCarrier e'.1.shape)
          (Φ₂' (traceMap Delta2Prime e'))) ∧
      (∀ e₁' e₂' : CatEndo Delta2Prime,
        traceMap Delta2Prime e₁' = traceMap Delta2Prime e₂' ↔
          CoreAutEquiv (e₁'.2 : Delta2PrimeCarrier e₁'.1.shape →o Delta2PrimeCarrier e₁'.1.shape)
            (e₂'.2 : Delta2PrimeCarrier e₂'.1.shape →o Delta2PrimeCarrier e₂'.1.shape)) ∧
      Function.Bijective (traceFunctor inclDelta2) ∧
      (∀ z : CatTrace Delta2, Φ₂' (traceFunctor inclDelta2 z) = Φ₂ z) ∧
      (∀ (A : Delta2) (f : A ⟶ A),
        ∃ r : ℕ, 1 ≤ r ∧
          (iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r).comp
            (iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r) =
            iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r ∧
          traceMap Delta2 ⟨A, f⟩ =
            traceMap Delta2 ⟨A, ((f : SimplexGrid A.dims →o SimplexGrid A.dims).comp
              (iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r) : A ⟶ A)⟩) := by
  have hrep₂ : ∀ e:nB m8,CoreRepresents (e.2:m6 e.1.dims→om6 e.1.dims) (qa (traceMap m8 e)) :=
    fun e=>qe (qb _ _) _
  have hiff₂ : ∀ e₁ e₂:nB m8,
      traceMap m8 e₁=traceMap m8 e₂ ↔
        CoreAutEquiv (e₁.2:m6 e₁.1.dims→om6 e₁.1.dims)
          (e₂.2:m6 e₂.1.dims→om6 e₂.1.dims):=fun e₁ e₂ =>
    (qa.apply_eq_iff_eq.symm).trans (qE (hrep₂ e₁) (hrep₂ e₂))
  have hiff₂' : ∀ e₁' e₂':nB m7,
      traceMap m7 e₁'=traceMap m7 e₂' ↔
        CoreAutEquiv (e₁'.2:Delta2PrimeCarrier e₁'.1.shape→oDelta2PrimeCarrier e₁'.1.shape)
          (e₂'.2:Delta2PrimeCarrier e₂'.1.shape→oDelta2PrimeCarrier e₂'.1.shape) :=
    fun e₁' e₂'=>(zc.apply_eq_iff_eq.symm).trans (qE (zO e₁') (zO e₂'))
  have hcomp : ∀ z:nA m8,zc (traceFunctor inclDelta2 z)=qa z:=by
    obtain⟨hl,_⟩:=(catTrace_equivalence_and_karoubi m8).1 m7 delta2EquivDelta2Prime;intro z
    have hlz:traceFunctor retractDelta2Prime (traceFunctor inclDelta2 z)=z:=hl z;exact mT qa hlz
  refine⟨qa,zc,hrep₂,hiff₂,zO,hiff₂',xV delta2EquivDelta2Prime,hcomp, ?_⟩
  intro A f;let fh:m6 A.dims→om6 A.dims:=f;obtain⟨e,⟨r,hr,rfl⟩,hee,_,hfix,_⟩:=zf fh
  refine⟨r,hr,hee,(hiff₂ ⟨A,f⟩ ⟨A,fh.comp (iterOrderHom fh r)⟩).mpr ?_⟩
  have hfe_iter : ∀(k : ℕ) (x:m6 A.dims),
      (((fh.comp (iterOrderHom fh r)):_→_)^[k+1]) x=(fh^[k+1]) (iterOrderHom fh r x):=by
    intro k
    induction k with
    | zero=>intro _;rfl
    | succ m ih =>
      intro x;rw[mA _ (m+1) x,ih,mA fh (m+1) (iterOrderHom fh r x)]
      have hmem : ∀ t, ∃ y,(fh^[t]) y=(fh^[m+1]) (iterOrderHom fh r x):=by
        intro t;have he_mem:=(hfix (iterOrderHom fh r x)).mp (mT (fun q:m6 A.dims→o_=>q x) hee)
        rcases he_mem t with ⟨y,hy⟩
        exact⟨(fh^[m+1]) y,by
          rw[←md,Nat.add_comm t (m+1),md,hy]⟩
      change fh (iterOrderHom fh r ((fh^[m+1]) (iterOrderHom fh r x))) =
        fh ((fh^[m+1]) (iterOrderHom fh r x))
      rw[(hfix _).mpr hmem]
  have hsame : ∀ x:m6 A.dims,
      (∀ k, ∃ y,(fh^[k]) y=x) ↔(∀ k, ∃ y,(((fh.comp (iterOrderHom fh r)):_→_)^[k]) y=x):=by
    intro x;constructor
    · intro hx k
      cases k with
      | zero=>exact⟨x,rfl⟩
      | succ m =>
        rcases hx (m+1+r) with ⟨w,hw⟩
        refine⟨w, ?_⟩
        rw[hfe_iter,qy,←md];exact hw
    · intro hx k
      rcases hx (k+1) with ⟨y,hy⟩
      rw[hfe_iter,mB fh k] at hy;exact⟨fh (iterOrderHom fh r y),hy⟩
  exact ⟨{ toFun := fun x => ⟨x.1, (hsame x.1).mp x.2⟩
           invFun:=fun x=>⟨x.1,(hsame x.1).mpr x.2⟩
           left_inv:=fun _=>rfl
           right_inv:=fun _=>rfl
           map_rel_iff':=Iff.rfl},
    fun x=>mQ (by
      change fh x.1=fh (iterOrderHom fh r x.1)
      rw[(hfix x.1).mpr x.2])⟩
private noncomputable abbrev z9 {L : Type*} [Lattice L] [Finite L] [mh L]
    (f : L →o L) : Lattice {x:L // f x=x} :=
 let ft:mi L:=Fintype.ofFinite L
 let topL:L:=@Finset.sup' L L _ (@Finset.univ L ft) (@Finset.univ_nonempty L ft _) id
 have htopL : ∀ z:L,z≤topL:=fun z=>@Finset.le_sup' L L _ (@Finset.univ L ft) id z
  (@Finset.mem_univ L ft z)
 let infSet:Set L→L:=fun P =>
  let S:=@Finset.filter L P (fun _=>Classical.dec _) (@Finset.univ L ft)
  if hS:S.Nonempty then S.inf' hS id else topL
 have hinf_le : ∀(P:Set L) (u:L),P u→infSet P≤u:=fun P u hu=>by
  let d:DecidablePred P:=fun _=>Classical.dec _;let S:=@Finset.filter L P d (@Finset.univ L ft)
  have hmem:u∈S:=(@Finset.mem_filter L P d _ _).mpr ⟨@Finset.mem_univ L ft u,hu⟩
  change (if hS:S.Nonempty then S.inf' hS id else topL)≤u;rw[dif_pos ⟨u,hmem⟩]
  exact inf'_le id hmem
 have hle_inf : ∀(P:Set L) (w:L),(∀ u:L,P u→w≤u)→w ≤ infSet P :=fun P w hw=>by
   let d:DecidablePred P:=fun _=>Classical.dec _;let S:=@Finset.filter L P d (@Finset.univ L ft)
   change w≤(if hS:S.Nonempty then S.inf' hS id else topL)
   by_cases hS:S.Nonempty
   · rw[dif_pos hS];exact le_inf' hS id fun u hu=>hw u ((@Finset.mem_filter L P d _ _).mp hu).2
   · rw[dif_neg hS];exact htopL w
 have hsup_ex : ∀ a b:{x:L // f x=x},
   ∃ s:{x:L // f x=x},a≤s∧b≤s ∧ ∀ w:{x:L // f x=x},a≤w→b≤w→s≤w:=fun a b=>by
  let P:Set L:=fun u=>a.1≤u∧b.1≤u∧f u≤u;have ha:a.1 ≤ infSet P:=hle_inf P a.1 fun _ h=>h.1
  have hb:b.1 ≤ infSet P:=hle_inf P b.1 fun _ h=>h.2.1
  have hfs:f (infSet P) ≤ infSet P :=
   hle_inf P _ fun u hu=>mj (f.monotone (hinf_le P u hu)) hu.2.2
  have hPf:P (f (infSet P)) :=⟨a.2▸f.monotone ha,b.2▸f.monotone hb,f.monotone hfs⟩
  exact⟨⟨infSet P,mS hfs (hinf_le P _ hPf)⟩,ha,hb,
   fun w haw hbw=>hinf_le P w.1 ⟨haw,hbw,le_of_eq w.2⟩⟩
 have hbot_ex : ∃ b₀:{x:L // f x=x}, ∀ w:{x:L // f x=x},b₀≤w:=by
  let P:Set L:=fun u=>f u≤u
  have hfs:f (infSet P) ≤ infSet P :=hle_inf P _ fun u hu=>mj (f.monotone (hinf_le P u hu)) hu
  exact⟨⟨infSet P,mS hfs (hinf_le P _ (f.monotone hfs))⟩,fun w=>hinf_le P w.1 (le_of_eq w.2)⟩
 let ftF:mi {x:L // f x=x} :=@Subtype.fintype L (fun x=>f x=x) (fun _=>Classical.dec _) ft
 @zs {x:L // f x=x} inferInstance ftF
  (Classical.choose hbot_ex) (Classical.choose_spec hbot_ex) hsup_ex
private lemma xr {L : Type*} [Lattice L] [Finite L] [mh L] (f : L →o L) : mh {x:L // f x=x}:=by
 cases nonempty_fintype L
 let topL:L:=univ.sup' Finset.univ_nonempty id
 have htop : ∀ z:L,z≤topL:=fun z=>le_sup' (f:=id) (mI z)
 classical
 let S:Finset L:=univ.filter (fun u=>f u≤u)
 have hS:S.Nonempty:=⟨topL,Finset.mem_filter.mpr ⟨mI _,htop _⟩⟩;let s:L:=S.inf' hS id
 have hfs:f s≤s:=le_inf' hS id fun u hu =>
  le_trans (f.monotone (inf'_le id hu)) (Finset.mem_filter.mp hu).2
 have hfs_mem:f s∈S:=Finset.mem_filter.mpr ⟨mI _,f.monotone hfs⟩
 have hsf:s ≤ f s:=inf'_le id hfs_mem;exact⟨⟨s,mS hfs hsf⟩⟩
private def qaP {P : Type*} [mf P] (f : P →o P) :
  {x:EventualCore f // eventualCoreMap f x=x}≃o{x:P // f x=x} where
 toFun u:=⟨u.1.1,mT Subtype.val u.2⟩
 invFun v:=⟨⟨v.1,fun k=>⟨v.1,by
  induction k with
  | zero=>rfl
  | succ m ih=>rw[mA,ih];exact v.2⟩⟩,
  mQ v.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_rel_iff':=Iff.rfl
private noncomputable def qR (X : mu) : mu:=by
 classical
 let LB:=qf (Fin (X.rank+1)) X.lat;let fB:LB→oLB:=(zn X.lat X.aut).toOrderEmbedding.toOrderHom
 let FixT:={z:LB // fB z=z};have hne:mh FixT:=xr fB;let latF:Lattice FixT:=z9 fB
 have hdimF:@IsOrderDimLeTwo FixT latF.toPartialOrder :=
  qd (OrderEmbedding.subtype _) ((q1 X.lat).mp X.dim)
 let ftF:mi FixT:=inferInstance;let r:=@Fintype.card FixT ftF-1
 have hpos:1≤@Fintype.card FixT ftF:=@Fintype.card_pos FixT ftF hne
 have hcard:@Fintype.card FixT ftF=card (Fin (r+1)):=by rw[mL];omega
 let e:FixT≃Fin (r+1):=@Fintype.equivOfCardEq FixT _ ftF _ hcard
 let latR:Lattice (Fin (r+1)):=@zw FixT (Fin (r+1)) latF e
 let φR:@OrderIso FixT (qf (Fin (r+1)) latR) latF.toLE _ :=@zY FixT (Fin (r+1)) latF e
 have hdimR:@IsOrderDimLeTwo (Fin (r+1)) latR.toPartialOrder :=
  (q1 latR).mpr (@qd _ FixT _ latF.toPartialOrder (RelIso.toRelEmbedding (RelIso.symm φR)) hdimF)
 exact⟨r,latR,hdimR,@OrderIso.refl (Fin (r+1)) latR.toLE⟩
private lemma zP (X : mu) : mh (@OrderIso {z:qf (Fin (X.rank+1)) X.lat // zn X.lat X.aut z=z}
  (qf (Fin ((qR X).rank+1)) (qR X).lat)
  _ _):=by
 classical
 let LB:=qf (Fin (X.rank+1)) X.lat;let fB:LB→oLB:=(zn X.lat X.aut).toOrderEmbedding.toOrderHom
 let FixT:={z:LB // fB z=z};have hne:mh FixT:=xr fB;let latF:Lattice FixT:=z9 fB
 let ftF:mi FixT:=inferInstance;let r:=@Fintype.card FixT ftF-1
 have hpos:1≤@Fintype.card FixT ftF:=@Fintype.card_pos FixT ftF hne
 have hcard:@Fintype.card FixT ftF=card (Fin (r+1)):=by rw[mL];omega
 let e:FixT≃Fin (r+1):=@Fintype.equivOfCardEq FixT _ ftF _ hcard
 exact⟨@zY FixT (Fin (r+1)) latF e⟩
private lemma xY (X Y : mu) (h : mv X Y) : mv (qR X) (qR Y):=by
  rcases h with ⟨φ, hφ⟩
  obtain⟨ψX⟩:=zP X;obtain⟨ψY⟩:=zP Y;have hrf : ∀ z, φ (φ.toEquiv.symm z)=z := φ.toEquiv.right_inv
  have hlf : ∀ z, φ.toEquiv.symm (φ z)=z := φ.toEquiv.left_inv
  let θ : {z:qf (Fin (X.rank+1)) X.lat // zn X.lat X.aut z=z} ≃o
      {z:qf (Fin (Y.rank+1)) Y.lat // zn Y.lat Y.aut z=z} :=
    { toFun := fun u => ⟨⟨φ u.1.val⟩, mT qf.mk (by
        have hu:X.aut u.1.val=u.1.val:=mT qf.val u.2
        exact(hφ u.1.val).symm.trans (mT φ hu))⟩
      invFun:=fun v=>⟨⟨φ.toEquiv.symm v.1.val⟩,mT qf.mk (φ.toEquiv.injective (by
        have hv:Y.aut v.1.val=v.1.val:=mT qf.val v.2
        change φ (X.aut (φ.toEquiv.symm v.1.val)) = φ (φ.toEquiv.symm v.1.val)
        rw[hφ, hrf,hv]))⟩
      left_inv:=fun u=>mQ (mT qf.mk (hlf u.1.val))
      right_inv:=fun v=>mQ (mT qf.mk (hrf v.1.val))
      map_rel_iff' := φ.map_rel_iff}
  let ω := (ψX.symm.trans θ).trans ψY
  exact⟨RelIso.mk
    { toFun := fun a => (ω ⟨a⟩).val
      invFun:=fun b=>(ω.symm ⟨b⟩).val
      left_inv:=fun a=>mT qf.val (ω.symm_apply_apply ⟨a⟩)
      right_inv:=fun b=>mT qf.val (ω.apply_symm_apply ⟨b⟩)}
    ω.map_rel_iff,fun _=>rfl⟩
private noncomputable def qaY : mw→mw :=Quot.lift (fun X=>Quot.mk mv (qR X))
 (fun X Y h=>mt (xY X Y h))
private lemma zG (X : mu) : (qR X).rank+1 =Nat.card {a:Fin (X.rank+1) // X.aut a=a}:=by
  obtain⟨ψX⟩:=zP X;have hc1:=mN ψX.toEquiv;rw[mM (α := qf _ _),xK] at hc1;rw[←hc1]
  exact mN
    { toFun := fun u => ⟨u.1.val, mT qf.val u.2⟩
      invFun:=fun v=>⟨⟨v.1⟩,mT qf.mk v.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
private noncomputable def qY (z : nA m8) : nA m8 :=qa.symm (qaY (qa z))
private noncomputable def qA (z : nA m8) : ℕ+ :=Quot.lift
 (fun X:mu=>⟨(qR X).rank+1,Nat.succ_pos _⟩)
 (fun X Y h=>mQ (by
  obtain⟨φ, _⟩:=xY X Y h;have hc:=mK φ.toEquiv
  simpa only[mL] using hc))
 (qa z)
private lemma q8 (n m : ℕ) (f : m6 (n, m) →o m6 (n, m)) :
    (qA (traceMap m8 ⟨⟨(n,m)⟩,f⟩) : ℕ) =Nat.card {x:m6 (n,m) // f x=x}:=by
  obtain⟨X,hX, φ, hφ⟩ :=qe (qb _ _) f;have hd:qa (traceMap m8 ⟨⟨(n,m)⟩,f⟩) =Quot.mk mv X:=hX.symm
  unfold qA;rw[hd];change (qR X).rank+1=_;rw[zG X,←mN (qaP f).toEquiv]
  have hrf : ∀ z, φ (φ.toEquiv.symm z)=z := φ.toEquiv.right_inv
  have hlf : ∀ z, φ.toEquiv.symm (φ z)=z := φ.toEquiv.left_inv
  refine mN
    { toFun := fun a => ⟨φ.toEquiv.symm a.1, φ.toEquiv.injective (by
        change φ (eventualCoreMap f (φ.toEquiv.symm a.1)) = φ (φ.toEquiv.symm a.1)
        rw[hφ, hrf,a.2])⟩
      invFun:=fun u=>⟨φ u.1,by rw[←hφ, u.2]⟩
      left_inv:=fun a=>mQ (hrf a.1)
      right_inv:=fun u=>mQ (hlf u.1)}

/-- Tarski fixed-point lattice retraction and split injection `Tr(SimplexCat) -> Tr(Delta2)`:
every endomorphism of a finite nonempty planar lattice has a nonempty planar fixed-point lattice;
passing to `(Fix(f), id)` induces an idempotent retraction on `CatTrace Delta2` fixing precisely
the identity-automorphism classes; and positive fixed-point cardinality defines a non-injective
surjection `CatTrace Delta2 -> PNat` splitting `traceFunctor simplexToDelta2` (hence proving
injectivity of both `SimplexCat -> Delta2` and `SimplexCat -> Delta2Prime` on traces). -/
theorem tarski_fixedLattice_and_simplex_split_injection :
    (∀ (L : Type) [Lattice L] [Finite L] [Nonempty L] (f : L →o L),
      Nonempty { x : L // f x = x } ∧
      (∃ lat : Lattice { x : L // f x = x },
        ∀ u v : { x : L // f x = x }, @LE.le _ lat.toLE u v ↔ u ≤ v) ∧
      (IsOrderDimLeTwo L → IsOrderDimLeTwo { x : L // f x = x })) ∧
    (∃ (τ : CatTrace Delta2 → CatTrace Delta2) (fc : CatTrace Delta2 → ℕ+),
      (∀ z : CatTrace Delta2, τ (τ z) = τ z) ∧
      (∀ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
        (fc (traceMap Delta2 ⟨⟨(n, m)⟩, f⟩) : ℕ) =
          Nat.card { x : SimplexGrid (n, m) // f x = x } ∧
        (τ (traceMap Delta2 ⟨⟨(n, m)⟩, f⟩) = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ↔
          eventualCoreMap f = OrderHom.id)) ∧
      (∀ e : CatEndo SimplexCat,
        (fc (traceFunctor simplexToDelta2 (traceMap SimplexCat e)) : ℕ) = simplexFixCard e.2) ∧
      Function.Surjective fc ∧
      ¬ Function.Injective fc) ∧
    Function.Injective (traceFunctor simplexToDelta2) ∧
    Function.Injective (traceFunctor simplexToDelta2Prime) := by
  have hpart1 : ∀(L:Type) [Lattice L] [Finite L] [mh L] (f:L→oL),mh {x:L // f x=x} ∧
      (∃ lat:Lattice {x:L // f x=x}, ∀ u v:{x:L // f x=x},@LE.le _ lat.toLE u v↔u≤v) ∧
      (mx L→mx {x:L // f x=x}) :=
    fun L _ _ _ f=>⟨xr f,⟨z9 f,fun _ _=>Iff.rfl⟩,qd (OrderEmbedding.subtype _)⟩
  have hτ_idem : ∀ z:nA m8,qY (qY z)=qY z:=by
    intro z;unfold qY;rw[qa.apply_symm_apply];apply mT qa.symm;obtain⟨X,hX⟩:=ms (qa z);rw[←hX]
    let Y:=qR X;change Quot.mk mv (qR Y)=Quot.mk mv Y;apply mt;obtain⟨ψY⟩:=zP Y
    let allFix:qf (Fin (Y.rank+1)) Y.lat ≃o {z:qf (Fin (Y.rank+1)) Y.lat // zn Y.lat Y.aut z=z} :=
      { toFun := fun u => ⟨u, rfl⟩
        invFun:=fun u=>u.1
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
        map_rel_iff':=Iff.rfl}
    let ω := ψY.symm.trans allFix.symm
    exact⟨RelIso.mk
      { toFun := fun a => (ω ⟨a⟩).val
        invFun:=fun b=>(ω.symm ⟨b⟩).val
        left_inv:=fun a=>mT qf.val (ω.symm_apply_apply ⟨a⟩)
        right_inv:=fun b=>mT qf.val (ω.apply_symm_apply ⟨b⟩)}
      ω.map_rel_iff,fun _=>rfl⟩
  have hτ_fix : ∀(n m : ℕ) (f:m6 (n,m)→om6 (n,m)),
      qY (traceMap m8 ⟨⟨(n,m)⟩,f⟩) =traceMap m8 ⟨⟨(n,m)⟩,f⟩↔eventualCoreMap f=OrderHom.id:=by
    intro n m f;unfold qY;rw[qa.symm_apply_eq];obtain⟨X,hX, φ, hφ⟩ :=qe (qb _ _) f
    have hd:qa (traceMap m8 ⟨⟨(n,m)⟩,f⟩) =Quot.mk mv X:=hX.symm;rw[hd]
    change Quot.mk mv (qR X)=Quot.mk mv X↔_;rw[qq];constructor
    · rintro⟨ψ, hψ⟩;apply mX;funext u;apply φ.toEquiv.injective
      change φ (eventualCoreMap f u) = φ u;rw[hφ];obtain⟨a,ha⟩ := ψ.toEquiv.surjective (φ u)
      have ha' : ψ a = φ u:=ha;rw[←ha',←hψ a];rfl
    · intro hid;obtain⟨ψX⟩:=zP X;have hrf : ∀ z, φ (φ.toEquiv.symm z)=z := φ.toEquiv.right_inv
      have hXid : ∀ a:Fin (X.rank+1),X.aut a=a:=by
        intro a;have h1:=hφ (φ.toEquiv.symm a);rw[hrf,hid] at h1;exact h1.symm.trans (hrf a)
      let allFix:qf (Fin (X.rank+1)) X.lat ≃o
          {z:qf (Fin (X.rank+1)) X.lat // zn X.lat X.aut z=z} :=
        { toFun := fun u => ⟨u, mT qf.mk (hXid u.val)⟩
          invFun:=fun u=>u.1
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl
          map_rel_iff':=Iff.rfl}
      let ω := ψX.symm.trans allFix.symm
      exact⟨RelIso.mk
        { toFun := fun a => (ω ⟨a⟩).val
          invFun:=fun b=>(ω.symm ⟨b⟩).val
          left_inv:=fun a=>mT qf.val (ω.symm_apply_apply ⟨a⟩)
          right_inv:=fun b=>mT qf.val (ω.apply_symm_apply ⟨b⟩)}
        ω.map_rel_iff,fun a=>(hXid (ω ⟨a⟩).val).symm⟩
  have hsplit : ∀ e:nB m5,(qA (traceFunctor nF (traceMap m5 e)) : ℕ) =simplexFixCard e.2:=by
    rintro⟨A,f⟩;let fh:Fin (A.len+1)→oFin (A.len+1):=f
    let fg:m6 (A.len,0)→om6 (A.len,0):=simplexToDelta2.map f
    change (qA (traceMap m8 ⟨⟨(A.len,0)⟩,fg⟩) : ℕ)=simplexFixCard fh;rw[q8 A.len 0 fg]
    classical
    unfold simplexFixCard;rw[←Fintype.card_coe,←mM]
    refine mN
      { toFun := fun u => ⟨u.1.1, Finset.mem_filter.mpr
          ⟨mI _,mT Prod.fst u.2⟩⟩
        invFun:=fun v=>⟨(v.1,0),mm (Finset.mem_filter.mp v.2).2 rfl⟩
        left_inv:=fun u=>mQ (mm rfl (Fin.eq_zero u.1.2).symm)
        right_inv:=fun _=>rfl}
  have hsurj:mE qA:=fun k=>by
    let e0:nB m5:=⟨⟨k.1-1⟩, 𝟙 _⟩;refine⟨traceFunctor nF (traceMap m5 e0),mQ ?_⟩
    refine(hsplit e0).trans ?_
    classical
    change (univ.filter fun x:Fin (k.1-1+1)=>x=x).card=k.1
    rw[filter_true_of_mem fun _ _=>rfl,Finset.card_fin];exact Nat.sub_add_cancel k.2
  have hnot_inj : ¬mD qA:=by
    intro hinj;let sw:m6 (1,1)→om6 (1,1) :=⟨fun p=>(p.2,p.1),fun _ _ h=>⟨h.2,h.1⟩⟩
    let z₁:=traceMap m8 ⟨⟨(1,1)⟩,sw⟩;let z₂:=traceFunctor nF (traceMap m5 ⟨⟨1⟩, 𝟙 _⟩)
    have hfc₁:(qA z₁ : ℕ)=2:=by
      rw[q8];symm;rw[←Nat.card_fin 2]
      refine mN
        { toFun := fun i => ⟨(i, i), rfl⟩
          invFun:=fun u=>u.1.1
          left_inv:=fun _=>rfl
          right_inv:=fun u=>mQ (mm rfl (mT Prod.fst u.2).symm)}
    have hfc₂:(qA z₂ : ℕ)=2:=by
      rw[hsplit ⟨⟨1⟩, 𝟙 _⟩]
      classical
      unfold simplexFixCard;change (univ.filter fun x:Fin 2=>x=x).card=2
      rw[filter_true_of_mem fun _ _=>rfl,Finset.card_fin]
    have heq:z₁=z₂:=hinj (mQ (hfc₁.trans hfc₂.symm));obtain⟨_,_,_,hiff,_⟩:=mathoverflow_485521
    obtain⟨θ, hθ⟩:=(hiff _ _).mp heq
    have h01 : ∀ k, ∃ y,(sw^[k]) y=((0,1):m6 (1,1)):=fun k =>
      ⟨if k%2=0 then (0,1) else (1,0),by
        induction k with
        | zero=>rfl
        | succ t iht =>
          rw[mA]
          by_cases ht:t%2=0
          · have hs:(t+1)%2≠0:=by omega
            rw[if_neg hs]
            have:(sw^[t]) (1,0)=(1,0):=by
              obtain⟨q,hq⟩ : ∃ q,t=2*q:=⟨t/2,by omega⟩
              subst hq;clear iht ht hs
              induction q with
              | zero=>rfl
              | succ q' ihq =>
                rw[Nat.mul_succ,md,show (sw^[2]) (1,0)=(1,0) from rfl];exact ihq
            rw[this];rfl
          · have hs:(t+1)%2=0:=by omega
            rw[if_pos hs];rw[if_neg ht] at iht
            have:(sw^[t]) (0,1)=(1,0):=by
              obtain⟨q,hq⟩ : ∃ q,t=2*q+1:=⟨t/2,by omega⟩
              subst hq;clear iht ht hs
              induction q with
              | zero=>rfl
              | succ q' ihq =>
                rw[show 2*(q'+1)+1=2*q'+1+2 by omega,
                  md,show (sw^[2]) (0,1)=(0,1) from rfl];exact ihq
            rw[this];rfl⟩
    have hfix_rhs:=hθ ⟨(0,1),h01⟩
    have hid_rhs:eventualCoreMap (simplexToDelta2.map (𝟙 (⟨1⟩:m5)):m6 (1,0)→om6 (1,0))
        (θ ⟨(0,1),h01⟩) = θ ⟨(0,1),h01⟩ :=
      mQ (mm rfl (Fin.eq_zero _).symm)
    have hmove : θ (eventualCoreMap sw ⟨(0,1),h01⟩) = θ ⟨(0,1),h01⟩ :=hfix_rhs.trans hid_rhs
    have heq01:=mT (fun u:EventualCore sw=>u.1.1.1) (θ.injective hmove)
    change (1 : ℕ)=0 at heq01;omega
  have hinj_d2:mD (traceFunctor nF):=by
    intro w₁ w₂ hw;obtain⟨e₁,rfl⟩:=ms w₁;obtain⟨e₂,rfl⟩:=ms w₂;change traceMap m5 e₁=traceMap m5 e₂
    rw[(simplexCat_trace_equiv_pnat).2.2.1]
    have hc:(qA (traceFunctor nF (traceMap m5 e₁)) : ℕ) =
        (qA (traceFunctor nF (traceMap m5 e₂)) : ℕ) :=
      mT (fun z=>(qA z : ℕ)) hw
    rwa[hsplit e₁,hsplit e₂] at hc
  have hinj_d2':mD (traceFunctor simplexToDelta2Prime):=by
    intro w₁ w₂ hw;apply hinj_d2
    have hfac : ∀ w:nA m5,
        traceFunctor retractDelta2Prime (traceFunctor simplexToDelta2Prime w) =
          traceFunctor nF w:=by
      intro w;obtain⟨⟨A,f⟩,rfl⟩:=ms w;rfl
    rw[←hfac w₁,←hfac w₂,hw]
  exact⟨hpart1,⟨qY,qA,hτ_idem,fun n m f=>⟨q8 n m f,hτ_fix n m f⟩,
    hsplit,hsurj,hnot_inj⟩,hinj_d2,hinj_d2'⟩

/-- Coordinate-transpose order-automorphism `(i, j) |-> (j, i)` on a square grid `[n] x [n]`. -/
def gridSwap (n : ℕ) : SimplexGrid (n, n) ≃o SimplexGrid (n, n) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm

private lemma qM {n m : ℕ} (p : m6 (n, m)) : IsJoinIrred p↔(1≤p.1.1∧p.2=0)∨(p.1=0∧1≤p.2.1):=by
 constructor
 · rintro⟨hnb,hirr⟩
   by_cases h1:p.1=0
   · by_cases h2:p.2=0
     · rcases hnb with ⟨q,hq⟩
       exact absurd (show p≤q by
        rw[show p=(0,0) from mm h1 h2];exact⟨mV _,mV _⟩) hq.2
     · exact Or.inr ⟨h1,mq fun h=>h2 (me h)⟩
   · by_cases h2:p.2=0
     · exact Or.inl ⟨mq fun h=>h1 (me h),h2⟩
     · have hsup:((p.1,0):m6 (n,m))⊔(0,p.2)=p :=
        mm (sup_eq_left.mpr (mV _)) (sup_eq_right.mpr (mV _))
       rcases hirr _ _ hsup with h | h
       · exact absurd (mT Prod.snd h).symm h2
       · exact absurd (mT Prod.fst h).symm h1
 · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
   · refine⟨⟨(0,0),ml ⟨mV _,mV _⟩ fun h=>by
        have:0=p.1.1:=mT (fun q:m6 (n,m)=>q.1.1) h;omega⟩,
       fun a b hab => ?_⟩
     have ha2:a.2=0:=mS
       (by have:a.2≤(a⊔b).2:=le_sup_left;rwa[hab,h2] at this) (mV _)
     have hb2:b.2=0:=mS
       (by have:b.2≤(a⊔b).2:=le_sup_right;rwa[hab,h2] at this) (mV _)
     rcases le_total a.1 b.1 with hle | hle
     · have hm:a.1⊔b.1=b.1:=sup_eq_right.mpr hle
       have h0:b.2=a.2⊔b.2:=by rw[ha2,hb2];rfl
       exact Or.inr (mm (hm.symm.trans (mT Prod.fst hab)) (h0.trans (mT Prod.snd hab)))
     · have hm:a.1⊔b.1=a.1:=sup_eq_left.mpr hle
       have h0:a.2=a.2⊔b.2:=by rw[ha2,hb2];rfl
       exact Or.inl (mm (hm.symm.trans (mT Prod.fst hab)) (h0.trans (mT Prod.snd hab)))
   · refine⟨⟨(0,0),ml ⟨mV _,mV _⟩ fun h=>by
        have:0=p.2.1:=mT (fun q:m6 (n,m)=>q.2.1) h;omega⟩,
       fun a b hab => ?_⟩
     have ha1:a.1=0:=mS
       (by have:a.1≤(a⊔b).1:=le_sup_left;rwa[hab,h1] at this) (mV _)
     have hb1:b.1=0:=mS
       (by have:b.1≤(a⊔b).1:=le_sup_right;rwa[hab,h1] at this) (mV _)
     rcases le_total a.2 b.2 with hle | hle
     · have hm:a.2⊔b.2=b.2:=sup_eq_right.mpr hle
       have h0:b.1=a.1⊔b.1:=by rw[ha1,hb1];rfl
       exact Or.inr (mm (h0.trans (mT Prod.fst hab)) (hm.symm.trans (mT Prod.snd hab)))
     · have hm:a.2⊔b.2=a.2:=sup_eq_left.mpr hle
       have h0:a.1=a.1⊔b.1:=by rw[ha1,hb1];rfl
       exact Or.inl (mm (h0.trans (mT Prod.fst hab)) (hm.symm.trans (mT Prod.snd hab)))
private lemma zl {L M : Type*} [Lattice L] [Lattice M]
    (σ : L ≃o M) {x : L} (hx : IsJoinIrred x) : IsJoinIrred (σ x):=by
 rcases hx with ⟨⟨y,hy⟩,hirr⟩
 refine⟨⟨σ y, σ.lt_iff_lt.mpr hy⟩,fun a b hab => ?_⟩
 have hsup : σ (σ.symm a ⊔ σ.symm b)=a⊔b:=by
  apply mS
  · have h3 : σ.symm a ⊔ σ.symm b ≤ σ.symm (a⊔b) :=
      sup_le (σ.symm.monotone (le_sup_left:a≤a⊔b)) (σ.symm.monotone (le_sup_right:b≤a⊔b))
    have h4 := σ.monotone h3;rwa[σ.apply_symm_apply] at h4
  · refine sup_le ?_ ?_
    · have h1 := σ.monotone (le_sup_left : σ.symm a ≤ σ.symm a ⊔ σ.symm b)
      rwa[σ.apply_symm_apply] at h1
    · have h2 := σ.monotone (le_sup_right : σ.symm b ≤ σ.symm a ⊔ σ.symm b)
      rwa[σ.apply_symm_apply] at h2
 rcases hirr _ _ (σ.injective (hsup.trans hab)) with h | h
 · exact Or.inl (by rw[←h, σ.apply_symm_apply])
 · exact Or.inr (by rw[←h, σ.apply_symm_apply])
private lemma xz {n m n' m' : ℕ} (σ : m6 (n, m) ≃o m6 (n', m')) :
    (∃(h1:n=n') (h2:m=m'), ∀ i:Fin (n+1), ∀ j:Fin (m+1),
      σ (i,j)=(Fin.cast (mT Nat.succ h1) i,Fin.cast (mT Nat.succ h2) j)) ∨
    (∃(h1:n=m') (h2:m=n'), ∀ i:Fin (n+1), ∀ j:Fin (m+1),
      σ (i,j)=(Fin.cast (mT Nat.succ h2) j,Fin.cast (mT Nat.succ h1) i)):=by
  have hbot : σ (0,0)=(0,0):=by
    apply mS _ (show ((0,0):m6 (n',m')) ≤ σ (0,0) from ⟨mV _,mV _⟩)
    have h0:((0,0):m6 (n,m)) ≤ σ.symm (0,0):=⟨mV _,mV _⟩
    simpa only[σ.apply_symm_apply] using σ.monotone h0
  let swapG : ∀ a b : ℕ, m6 (a,b)≃om6 (b,a):=fun a b =>
    { toFun := fun p => (p.2, p.1)
      invFun:=fun p=>(p.2,p.1)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_rel_iff':=and_comm}
  have hdirect : ∀{a b a' b' : ℕ} (τ : m6 (a,b)≃om6 (a',b')),(∀ i:Fin (a+1),(τ (i,0)).2=0) →
      (∀ j:Fin (b+1),(τ (0,j)).1=0) →
      ∃(h1:a=a') (h2:b=b'), ∀ i:Fin (a+1), ∀ j:Fin (b+1),
        τ (i,j)=(Fin.cast (mT Nat.succ h1) i,Fin.cast (mT Nat.succ h2) j):=by
    intro a b a' b' τ hax1 hax2
    have hcd:(a+1)*(b+1)=(a'+1)*(b'+1):=by
      have hc:=mK τ.toEquiv;simpa only[mr,mL] using hc
    have hinj1:mD (fun i:Fin (a+1)=>(τ (i,0)).1) :=
      fun u v h=>mT Prod.fst (τ.injective (mm h ((hax1 u).trans (hax1 v).symm)))
    have hinj2:mD (fun j:Fin (b+1)=>(τ (0,j)).2) :=
      fun u v h=>mT Prod.snd (τ.injective (mm ((hax2 u).trans (hax2 v).symm) h))
    have haa:a≤a':=by
      have h:=Fintype.card_le_of_injective _ hinj1;rw[mL,mL] at h;omega
    have hbb:b≤b':=by
      have h:=Fintype.card_le_of_injective _ hinj2;rw[mL,mL] at h;omega
    have heqa:a=a':=by
      by_contra hne
      exact absurd hcd (ne_of_lt
        (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos b')))
    subst heqa;have heqb:b=b' :=Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) hcd)
    subst heqb
    let e1:Fin (a+1)≃oFin (a+1):=qD
      ⟨fun i=>(τ (i,0)).1,fun u v h =>(τ.monotone (show ((u,0):m6 (a,b))≤(v,0) from ⟨h,le_rfl⟩)).1⟩
      (Finite.injective_iff_bijective.mp hinj1)
    let e2:Fin (b+1)≃oFin (b+1):=qD
      ⟨fun j=>(τ (0,j)).2,fun u v h =>(τ.monotone (show ((0,u):m6 (a,b))≤(0,v) from ⟨le_rfl,h⟩)).2⟩
      (Finite.injective_iff_bijective.mp hinj2)
    have hsi : ∀ i, τ (i,0)=(i,0):=fun i =>mm (mT (fun q:_≃o_=>q i) (qW e1)) (hax1 i)
    have hsj : ∀ j, τ (0,j)=(0,j):=fun j =>mm (hax2 j) (mT (fun q:_≃o_=>q j) (qW e2))
    refine⟨rfl,rfl,fun i j=>mS ?_ ?_⟩
    · have h1:((i,0):m6 (a,b)) ≤ τ.symm (i,j):=by
        rw[← τ.map_rel_iff,hsi, τ.apply_symm_apply];exact⟨le_rfl,mV _⟩
      have h2:((0,j):m6 (a,b)) ≤ τ.symm (i,j):=by
        rw[← τ.map_rel_iff,hsj, τ.apply_symm_apply];exact⟨mV _,le_rfl⟩
      have h3 := τ.monotone (show ((i,j):m6 (a,b)) ≤ τ.symm (i,j) from ⟨h1.1,h2.2⟩)
      rwa[τ.apply_symm_apply] at h3
    · have h1:=(τ.monotone (show ((i,0):m6 (a,b))≤(i,j) from ⟨le_rfl,mV _⟩)).1
      have h2:=(τ.monotone (show ((0,j):m6 (a,b))≤(i,j) from ⟨mV _,le_rfl⟩)).2
      rw[hsi] at h1;rw[hsj] at h2;exact⟨h1,h2⟩
  have hswap_from:(∀ i:Fin (n+1),(σ (i,0)).1=0) → (∀ j:Fin (m+1),(σ (0,j)).2=0) →
      ∃(h1:n=m') (h2:m=n'), ∀ i:Fin (n+1), ∀ j:Fin (m+1),
        σ (i,j)=(Fin.cast (mT Nat.succ h2) j,Fin.cast (mT Nat.succ h1) i):=by
    intro h1 h2;obtain⟨hn,hm,hfn⟩:=hdirect (σ.trans (swapG n' m')) h1 h2
    exact⟨hn,hm,fun i j=>mm (mT Prod.snd (hfn i j)) (mT Prod.fst (hfn i j))⟩
  have hchain:(n=0∨m=0)→n'=0∨m'=0:=by
    intro hnm
    by_contra hboth;push Not at hboth
    let p:m6 (n',m'):=(⟨1,by omega⟩,0)
    let q:m6 (n',m'):=(0,⟨1,by omega⟩)
    have hcomp : σ.symm p ≤ σ.symm q ∨ σ.symm q ≤ σ.symm p:=by
      rcases hnm with rfl | rfl
      · exact(le_total (σ.symm p).2 (σ.symm q).2).imp
          (fun h=>⟨by rw[Fin.eq_zero (σ.symm p).1,Fin.eq_zero (σ.symm q).1],h⟩)
          (fun h=>⟨by rw[Fin.eq_zero (σ.symm q).1,Fin.eq_zero (σ.symm p).1],h⟩)
      · exact(le_total (σ.symm p).1 (σ.symm q).1).imp
          (fun h=>⟨h,by rw[Fin.eq_zero (σ.symm p).2,Fin.eq_zero (σ.symm q).2]⟩)
          (fun h=>⟨h,by rw[Fin.eq_zero (σ.symm q).2,Fin.eq_zero (σ.symm p).2]⟩)
    rcases hcomp with h | h
    · have:=(σ.monotone h).1
      rw[σ.apply_symm_apply, σ.apply_symm_apply] at this;change (1 : ℕ)≤0 at this;omega
    · have:=(σ.monotone h).2
      rw[σ.apply_symm_apply, σ.apply_symm_apply] at this;change (1 : ℕ)≤0 at this;omega
  by_cases hn:n=0
  · subst hn
    rcases hchain (Or.inl rfl) with rfl | rfl
    · exact Or.inl (hdirect σ (fun i=>by rw[Fin.eq_zero i,hbot]) (fun _=>Fin.eq_zero _))
    · exact Or.inr (hswap_from (fun i=>by rw[Fin.eq_zero i,hbot]) (fun _=>Fin.eq_zero _))
  · by_cases hm:m=0
    · subst hm
      rcases hchain (Or.inr rfl) with rfl | rfl
      · exact Or.inr (hswap_from (fun _=>Fin.eq_zero _) (fun j=>by rw[Fin.eq_zero j,hbot]))
      · exact Or.inl (hdirect σ (fun _=>Fin.eq_zero _) (fun j=>by rw[Fin.eq_zero j,hbot]))
    · let a1:m6 (n,m):=(⟨1,by omega⟩,0)
      let a2:m6 (n,m):=(0,⟨1,by omega⟩)
      have ha1:IsJoinIrred (σ a1) :=zl σ ((qM a1).mpr (Or.inl ⟨le_rfl,rfl⟩))
      rcases (qM (σ a1)).mp ha1 with ⟨hs1,hs2⟩ | ⟨hs1,hs2⟩
      · refine Or.inl (hdirect σ (fun i => ?_) (fun j => ?_))
        · by_cases hi:i=0
          · rw[hi,hbot]
          · have hge:a1≤(i,0) :=⟨Fin.le_def.mpr (mq fun h=>hi (me h)),le_rfl⟩
            have hji:=(qM (σ (i,0))).mp (zl σ ((qM (i,0)).mpr (Or.inl ⟨mq fun h=>hi (me h),rfl⟩)))
            rcases hji with ⟨_,h0⟩ | ⟨h0,_⟩
            · exact h0
            · have:=(σ.monotone hge).1;rw[h0] at this;change (σ a1).1.1≤0 at this;omega
        · by_cases hj:j=0
          · rw[hj,hbot]
          · have hji:=(qM (σ (0,j))).mp (zl σ ((qM (0,j)).mpr (Or.inr ⟨rfl,mq fun h=>hj (me h)⟩)))
            rcases hji with ⟨_,h0⟩ | ⟨h0,_⟩
            · exfalso
              rcases le_total (σ a1).1 (σ (0,j)).1 with h | h
              · have hle:a1≤(0,j) := σ.map_rel_iff.mp ⟨h,by rw[hs2,h0]⟩
                have h10:(1 : ℕ)≤0:=hle.1;omega
              · have hle:(0,j)≤a1 := σ.map_rel_iff.mp ⟨h,by rw[h0,hs2]⟩
                have hj0:j.1≤0:=hle.2;exact hj (me (show j.1=0 by omega))
            · exact h0
      · refine Or.inr (hswap_from (fun i => ?_) (fun j => ?_))
        · by_cases hi:i=0
          · rw[hi,hbot]
          · have hge:a1≤(i,0) :=⟨Fin.le_def.mpr (mq fun h=>hi (me h)),le_rfl⟩
            have hji:=(qM (σ (i,0))).mp (zl σ ((qM (i,0)).mpr (Or.inl ⟨mq fun h=>hi (me h),rfl⟩)))
            rcases hji with ⟨_,h0⟩ | ⟨h0,_⟩
            · have:=(σ.monotone hge).2;rw[h0] at this
              change (σ a1).2.1≤0 at this;omega
            · exact h0
        · by_cases hj:j=0
          · rw[hj,hbot]
          · have hji:=(qM (σ (0,j))).mp (zl σ ((qM (0,j)).mpr (Or.inr ⟨rfl,mq fun h=>hj (me h)⟩)))
            rcases hji with ⟨_,h0⟩ | ⟨h0,_⟩
            · exact h0
            · exfalso
              rcases le_total (σ a1).2 (σ (0,j)).2 with h | h
              · have hle:a1≤(0,j) := σ.map_rel_iff.mp ⟨by rw[hs1,h0],h⟩
                have:(1 : ℕ)≤0:=hle.1;omega
              · have hle:(0,j)≤a1 := σ.map_rel_iff.mp ⟨by rw[h0,hs1],h⟩
                have hj0:j.1≤0:=hle.2;exact hj (me (show j.1=0 by omega))

/-- Exact grid automorphism groups (including the degenerate singleton guard at `(0, 0)`),
unordered-pair classification of grid isomorphisms, and exact symmetric-square factorization of
`traceFunctor prodSimplexToDelta2 : CatTrace (SimplexCat x SimplexCat) -> CatTrace Delta2`. -/
theorem grid_aut_card_and_prodSimplex_sym2 :
    (∀ n m : ℕ,
      Nat.card (SimplexGrid (n, m) ≃o SimplexGrid (n, m)) =
        if n = m ∧ 1 ≤ n then 2 else 1) ∧
    (∀ (n : ℕ) (σ : SimplexGrid (n, n) ≃o SimplexGrid (n, n)),
      σ = OrderIso.refl (SimplexGrid (n, n)) ∨ σ = gridSwap n) ∧
    (∀ n m n' m' : ℕ,
      Nonempty (SimplexGrid (n, m) ≃o SimplexGrid (n', m')) ↔
        s(n, m) = s(n', m')) ∧
    (∃ (Ψ : CatTrace (SimplexCat × SimplexCat) ≃ ℕ+ × ℕ+)
       (ι : Sym2 ℕ+ → CatTrace Delta2),
      (∀ e : CatEndo (SimplexCat × SimplexCat),
        ((Ψ (traceMap (SimplexCat × SimplexCat) e)).1 : ℕ) = simplexFixCard e.2.1 ∧
        ((Ψ (traceMap (SimplexCat × SimplexCat) e)).2 : ℕ) = simplexFixCard e.2.2) ∧
      Function.Injective ι ∧
      ¬ Function.Surjective ι ∧
      (∀ w : CatTrace (SimplexCat × SimplexCat),
        traceFunctor prodSimplexToDelta2 w = ι s((Ψ w).1, (Ψ w).2))) := by
  have hsq : ∀(n : ℕ) (σ : m6 (n,n)≃om6 (n,n)), σ = OrderIso.refl (m6 (n,n)) ∨ σ = gridSwap n:=by
    intro n σ
    rcases xz σ with ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact Or.inl (OrderIso.ext (funext fun⟨i,j⟩=>h i j))
    · exact Or.inr (OrderIso.ext (funext fun⟨i,j⟩=>h i j))
  have hcard : ∀ n m : ℕ,Nat.card (m6 (n,m)≃om6 (n,m)) =if n=m∧1≤n then 2 else 1:=by
    intro n m
    by_cases hcond:n=m∧1≤n
    · rcases hcond with ⟨rfl,hn⟩
      rw[if_pos ⟨rfl,hn⟩]
      have hne:OrderIso.refl (m6 (n,n))≠gridSwap n:=fun h=>by
        have:=mT (fun σ : m6 (n,n)≃o_=>(σ (⟨1,by omega⟩,0)).1.1) h
        change (1 : ℕ)=0 at this;omega
      symm
      refine(Nat.card_fin 2).symm.trans (mN (mP
        (fun i:Fin 2=>if i.1=0 then OrderIso.refl _ else gridSwap n) ⟨?_, ?_⟩))
      · intro i j h;fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd h hne | exact absurd h.symm hne
      · intro σ; exact(hsq n σ).elim (fun h=>⟨0,h.symm⟩) (fun h=>⟨1,h.symm⟩)
    · rw[if_neg hcond]
      have huniq : ∀ σ : m6 (n,m)≃om6 (n,m), σ = OrderIso.refl _:=by
        intro σ
        rcases xz σ with ⟨_,_,h⟩ | ⟨hnm,_,h⟩
        · exact OrderIso.ext (funext fun⟨i,j⟩=>h i j)
        · subst hnm;have hn0:n=0:=by omega
          subst hn0
          exact OrderIso.ext (funext fun⟨i,j⟩ =>
            mm ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
              ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
      symm
      exact(Nat.card_fin 1).symm.trans (mN
        (mP (fun _:Fin 1=>OrderIso.refl _)
          ⟨fun i j _=>Subsingleton.elim i j,fun σ =>⟨0,(huniq σ).symm⟩⟩))
  have hiso : ∀ n m n' m' : ℕ,mh (m6 (n,m)≃om6 (n',m')) ↔s(n,m)=s(n',m'):=by
    intro n m n' m';rw[Sym2.eq_iff];constructor
    · rintro⟨σ⟩
      rcases xz σ with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact⟨OrderIso.refl _⟩
      · exact ⟨{ toFun := fun p => (p.2, p.1)
                 invFun:=fun p=>(p.2,p.1)
                 left_inv:=fun _=>rfl
                 right_inv:=fun _=>rfl
                 map_rel_iff':=and_comm}⟩
  let toProd:nA (m5×m5) → ℕ+ × ℕ+ :=
    Quot.lift (fun e=>(qV (traceMap m5 ⟨e.1.1,e.2.1⟩),qV (traceMap m5 ⟨e.1.2,e.2.2⟩)))
      (fun e₁ e₂ h=>by
        cases h with
        | swap u v =>
          exact mm (mT qV (mt (TraceRel.swap u.1 v.1))) (mT qV (mt (TraceRel.swap u.2 v.2))))
  let fromProd : ℕ+ × ℕ+ → nA (m5×m5):=fun ab =>
    traceMap (m5×m5) ⟨(⟨ab.1.1-1⟩,⟨ab.2.1-1⟩),(𝟙 _, 𝟙 _)⟩
  have hrightP:Function.RightInverse fromProd toProd:=fun⟨a,b⟩ =>
    mm (qV.right_inv a) (qV.right_inv b)
  let liftL : ∀(B:m5) (g:B⟶B),nA m5→nA (m5×m5):=fun B g =>
    Quot.lift (fun e:nB m5 =>traceMap (m5×m5) ⟨(e.1,B),(e.2,g)⟩) (fun e₁ e₂ h=>by
        cases h with
        | @swap X Y u v =>
          let uP:(X,B)⟶(Y,B):=(u,g);let vP:(Y,B)⟶(X,B):=(v, 𝟙 B)
          have h1:(uP≫vP)=((u≫v,g):(X,B)⟶(X,B)) :=mm rfl (CategoryTheory.Category.comp_id g)
          have h2:(vP≫uP)=((v≫u,g):(Y,B)⟶(Y,B)) :=mm rfl (CategoryTheory.Category.id_comp g)
          change traceMap (m5×m5) ⟨(X,B),(u≫v,g)⟩ =traceMap (m5×m5) ⟨(Y,B),(v≫u,g)⟩
          rw[←h1,←h2];exact mt (TraceRel.swap uP vP))
  let liftR : ∀(A:m5) (f:A⟶A),nA m5→nA (m5×m5):=fun A f =>
    Quot.lift (fun e:nB m5 =>traceMap (m5×m5) ⟨(A,e.1),(f,e.2)⟩) (fun e₁ e₂ h=>by
        cases h with
        | @swap X Y u v =>
          let uP:(A,X)⟶(A,Y):=(f,u);let vP:(A,Y)⟶(A,X):=(𝟙 A,v)
          have h1:(uP≫vP)=((f,u≫v):(A,X)⟶(A,X)) :=mm (CategoryTheory.Category.comp_id f) rfl
          have h2:(vP≫uP)=((f,v≫u):(A,Y)⟶(A,Y)) :=mm (CategoryTheory.Category.id_comp f) rfl
          change traceMap (m5×m5) ⟨(A,X),(f,u≫v)⟩ =traceMap (m5×m5) ⟨(A,Y),(f,v≫u)⟩
          rw[←h1,←h2];exact mt (TraceRel.swap uP vP))
  have hleftP:Function.LeftInverse fromProd toProd:=by
    intro w;obtain⟨⟨⟨A,B⟩,⟨f,g⟩⟩,rfl⟩:=ms w;have hs1:=mT (liftL B g) (zu A.len f)
    have hs2:=mT (liftR ⟨simplexFixCard f-1⟩ (𝟙 _)) (zu B.len g);exact(hs1.trans hs2).symm
  let Ψ : nA (m5×m5) ≃ ℕ+ × ℕ+ :=⟨toProd,fromProd,hleftP,hrightP⟩
  let gridIdTrace : ℕ+ × ℕ+ → nA m8:=fun ab =>traceMap m8 ⟨⟨(ab.1.1-1,ab.2.1-1)⟩, 𝟙 _⟩
  let ι : Sym2 ℕ+ → nA m8 :=Sym2.lift ⟨fun a b=>gridIdTrace (a,b),fun a b=>by
      let A:m8:=⟨(a.1-1,b.1-1)⟩;let B:m8:=⟨(b.1-1,a.1-1)⟩
      let u:A⟶B:=⟨fun p=>(p.2,p.1),fun _ _ h=>⟨h.2,h.1⟩⟩
      let v:B⟶A:=⟨fun p=>(p.2,p.1),fun _ _ h=>⟨h.2,h.1⟩⟩
      exact mt (TraceRel.swap u v)⟩
  have hι_inj:mD ι := by
    intro s₁ s₂ h
    induction s₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.ind with
      | _ a₂ b₂ =>
        obtain⟨_,_,_,hmo_iff,_⟩:=mathoverflow_485521;obtain⟨θ, _⟩:=(hmo_iff _ _).mp h
        let eG : ∀ n m : ℕ,EventualCore (OrderHom.id:m6 (n,m)→om6 (n,m)) ≃o m6 (n,m):=fun n m =>
          { toFun := fun u => u.1
            invFun:=fun p=>⟨p,fun _=>⟨p,Function.iterate_id _▸rfl⟩⟩
            left_inv:=fun _=>rfl
            right_inv:=fun _=>rfl
            map_rel_iff':=Iff.rfl}
        have hsym:=(hiso (a₁.1-1) (b₁.1-1) (a₂.1-1) (b₂.1-1)).mp
          ⟨((eG _ _).symm.trans θ).trans (eG _ _)⟩
        rw[Sym2.eq_iff] at hsym ⊢;have ha1:=a₁.2;have hb1:=b₁.2;have ha2:=a₂.2;have hb2:=b₂.2
        rcases hsym with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl ⟨mQ (by omega),mQ (by omega)⟩
        · exact Or.inr ⟨mQ (by omega),mQ (by omega)⟩
  have hι_not_surj : ¬mE ι := by
    intro hs;let sw:m6 (1,1)→om6 (1,1):=(gridSwap 1).toOrderEmbedding.toOrderHom
    obtain⟨s,heq⟩:=hs (traceMap m8 ⟨⟨(1,1)⟩,sw⟩)
    induction s using Sym2.ind with
    | _ a b =>
      obtain⟨_,_,_,hmo_iff,_⟩:=mathoverflow_485521;obtain⟨θ, hθ⟩:=(hmo_iff _ _).mp heq
      have hmem : ∀ p:m6 (1,1), ∀ k, ∃ y,(sw^[k]) y=p:=fun p k =>
        ⟨((gridSwap 1).symm^[k]) p,by
          induction k generalizing p with
          | zero=>rfl
          | succ _ iht =>
            rw[mA,mB]
            exact mT sw (iht _)⟩
      have h1 : θ (θ.symm ⟨(1,0),hmem (1,0)⟩) =
          eventualCoreMap sw (θ (θ.symm ⟨(1,0),hmem (1,0)⟩)) :=
        hθ (θ.symm ⟨(1,0),hmem (1,0)⟩)
      rw[θ.apply_symm_apply] at h1;have h10:=mT (fun u:EventualCore sw=>u.1.1.1) h1
      change (1 : ℕ)=0 at h10;omega
  have hfac : ∀ w:nA (m5×m5),traceFunctor prodSimplexToDelta2 w = ι s((Ψ w).1,(Ψ w).2):=by
    intro w
    conv_lhs=>rw[← Ψ.left_inv w]
    rfl
  exact⟨hcard,hsq,hiso,⟨Ψ, ι, fun _=>⟨rfl,rfl⟩,hι_inj,hι_not_surj,hfac⟩⟩

/-- Canonical bijection from `Fin (n + 1) x Fin (m + 1)` to `Fin (n * m + n + m + 1)`. -/
def gridFinEquiv (n m : ℕ) :
    SimplexGrid (n, m) ≃ Fin (n * m + n + m + 1) :=
  finProdFinEquiv.trans (finCongr (Nat.succ_mul_succ n m))

/-- The full forgetful functor from `Delta2` to `FinPosCat`. -/
def delta2ToFinPos : CategoryTheory.Functor Delta2 FinPosCat where
  obj A :=
    { rank := A.dims.1 * A.dims.2 + A.dims.1 + A.dims.2
      ord := PartialOrder.lift (gridFinEquiv A.dims.1 A.dims.2).symm
        (gridFinEquiv A.dims.1 A.dims.2).symm.injective }
  map {A B} f :=
    let eA := gridFinEquiv A.dims.1 A.dims.2
    let eB := gridFinEquiv B.dims.1 B.dims.2
    let pA : PartialOrder _ := PartialOrder.lift eA.symm eA.symm.injective
    let pB : PartialOrder _ := PartialOrder.lift eB.symm eB.symm.injective
    @OrderHom.mk _ _ pA.toPreorder pB.toPreorder
      (fun k => eB ((show SimplexGrid A.dims →o SimplexGrid B.dims from f) (eA.symm k)))
      (fun _ _ hab =>
        show eB.symm (eB _) ≤ eB.symm (eB _) from
          le_trans (le_of_eq (eB.symm_apply_apply _))
            (le_trans ((show SimplexGrid A.dims →o SimplexGrid B.dims from f).monotone hab)
              (le_of_eq (eB.symm_apply_apply _).symm)))
  map_id A :=
    let eA := gridFinEquiv A.dims.1 A.dims.2
    let pA : PartialOrder _ := PartialOrder.lift eA.symm eA.symm.injective
    @OrderHom.ext _ _ pA.toPreorder pA.toPreorder _ _ (funext fun k => eA.apply_symm_apply k)
  map_comp {A B C} _ g :=
    let eA := gridFinEquiv A.dims.1 A.dims.2
    let eB := gridFinEquiv B.dims.1 B.dims.2
    let eC := gridFinEquiv C.dims.1 C.dims.2
    let pA : PartialOrder _ := PartialOrder.lift eA.symm eA.symm.injective
    let pC : PartialOrder _ := PartialOrder.lift eC.symm eC.symm.injective
    @OrderHom.ext _ _ pA.toPreorder pC.toPreorder _ _ (funext fun _ =>
      congrArg eC (congrArg (show SimplexGrid B.dims →o SimplexGrid C.dims from g)
        (eB.symm_apply_apply _).symm))

/-- Coordinate embedding of the `6`-element bounded `2`-crown into `[2] x [2]`:
`0 = bot`, atoms `1, 2`, coatoms `3, 4` above both `1` and `2`, and `5 = top`. -/
def boundedCrown6Coord : Fin 6 → SimplexGrid (2, 2)
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (2, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)

private lemma qaw : mD boundedCrown6Coord:=fun a b h=>by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; cases h)

/-- Explicit relation of the `6`-element bounded planar `2`-crown on `Fin 6`. -/
def boundedCrown6LE (a b : Fin 6) : Prop :=
  boundedCrown6Coord a ≤ boundedCrown6Coord b

/-- Canonical partial order on `Fin 6` realizing the `6`-element bounded `2`-crown. -/
abbrev boundedCrown6Order : PartialOrder (Fin 6) where
  le := boundedCrown6LE
  lt a b := boundedCrown6LE a b ∧ ¬ boundedCrown6LE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := le_refl (boundedCrown6Coord a)
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ :=
    have heq : boundedCrown6Coord a = boundedCrown6Coord b := le_antisymm h₁ h₂
    Fin.ext (
      match a, b, heq with
      | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl | ⟨2, _⟩, ⟨2, _⟩, _ => rfl
      | ⟨3, _⟩, ⟨3, _⟩, _ => rfl | ⟨4, _⟩, ⟨4, _⟩, _ => rfl | ⟨5, _⟩, ⟨5, _⟩, _ => rfl
      | ⟨0, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨1, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨1, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨1, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.zero_ne_one)
      | ⟨1, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨1, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨2, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.one_ne_zero)
      | ⟨2, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨2, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨2, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨2, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨3, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.one_ne_zero)
      | ⟨3, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.one_ne_zero)
      | ⟨3, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1)
      | ⟨3, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.2.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨3, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.2.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨4, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨4, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1)
      | ⟨4, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨4, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.1.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨4, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.1.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨5, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1)
      | ⟨5, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1)
      | ⟨5, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1)
      | ⟨5, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.2.1) h)
          (fun hh => Nat.one_ne_zero (Nat.succ.inj hh))
      | ⟨5, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.1.1) h)
          (fun hh => Nat.one_ne_zero (Nat.succ.inj hh)))

/-- Injectivity and exact image of `traceFunctor delta2ToFinPos : CatTrace Delta2 -> CatTrace
FinPosCat`, together with the two sharp independent non-surjectivity obstructions: the `6`-element
bounded planar `2`-crown `boundedCrown6Order` (minimum cardinality among all bounded non-lattice
posets) and the `8`-element three-dimensional Boolean cube `BoolCube3`. -/
theorem delta2_to_finPos_trace_injective_and_obstructions :
    Function.Injective (traceFunctor delta2ToFinPos) ∧
    (∀ w : CatTrace FinPosCat,
      w ∈ Set.range (traceFunctor delta2ToFinPos) ↔
        ∃ (X : PlanarLatticeAut),
          w = traceMap FinPosCat ⟨⟨X.rank, X.lat.toPartialOrder⟩,
            @OrderHom.mk _ _ X.lat.toPreorder X.lat.toPreorder X.aut
              (fun _ _ h => X.aut.map_rel_iff.mpr h)⟩) ∧
    ((∃ bot top : Fin 6, ∀ u : Fin 6,
        boundedCrown6LE bot u ∧ boundedCrown6LE u top) ∧
      @IsOrderDimLeTwo (Fin 6) boundedCrown6Order ∧
      ¬ (∃ lat : Lattice (Fin 6), lat.toPartialOrder = boundedCrown6Order) ∧
      traceMap FinPosCat ⟨⟨5, boundedCrown6Order⟩, 𝟙 _⟩ ∉
        Set.range (traceFunctor delta2ToFinPos) ∧
      (∀ (Q : Type) [Fintype Q] (po : PartialOrder Q),
        Fintype.card Q ≤ 5 →
        (∃ bot top : Q, ∀ u : Q, @LE.le Q po.toLE bot u ∧ @LE.le Q po.toLE u top) →
        ∃ lat : Lattice Q, lat.toPartialOrder = po)) ∧
    (∃ A : FinPosCat, A.rank = 7 ∧
      Nonempty (@OrderIso (Fin (A.rank + 1)) BoolCube3 A.ord.toLE _) ∧
      (∃ lat : Lattice (Fin (A.rank + 1)), lat.toPartialOrder = A.ord) ∧
      ¬ @IsOrderDimLeTwo (Fin (A.rank + 1)) A.ord ∧
      traceMap FinPosCat ⟨A, 𝟙 A⟩ ∉ Set.range (traceFunctor delta2ToFinPos)) := by
  have hgrid_iso : ∀(A:m8) (f:A⟶A),
      @CoreAutEquiv (Fin ((delta2ToFinPos.obj A).rank+1)) (m6 A.dims) (delta2ToFinPos.obj A).ord _
        (delta2ToFinPos.map f) (f:m6 A.dims→om6 A.dims):=by
    intro A f;let eA:=gridFinEquiv A.dims.1 A.dims.2;let fh:m6 A.dims→om6 A.dims:=f
    let pA:mf (Fin ((delta2ToFinPos.obj A).rank+1)):=(delta2ToFinPos.obj A).ord
    let fP:qr _ pA→oqr _ pA:=q2 pA pA (delta2ToFinPos.map f)
    let u:qr _ pA→om6 A.dims :=
      ⟨fun x=>fh (eA.symm x.val),fun _ _ h=>fh.monotone (show eA.symm _≤eA.symm _ from h)⟩
    let v:m6 A.dims→oqr _ pA :=
      ⟨fun p=>⟨eA p⟩,fun p₁ p₂ h =>show eA.symm (eA p₁)≤eA.symm (eA p₂) from by
          rwa[eA.symm_apply_apply,eA.symm_apply_apply]⟩
    have hvu:u.comp v=fh :=mX _ _ (funext fun p=>mT fh (eA.symm_apply_apply p))
    have huv:v.comp u=fP :=mX _ _ (funext fun _=>rfl);have hsw:=q4 u v;rw[hvu,huv] at hsw
    rcases hsw with ⟨θ, hθ⟩
    let fhP:@OrderHom _ _ pA.toPreorder pA.toPreorder:=delta2ToFinPos.map f
    have hi : ∀(t : ℕ) (w:Fin ((delta2ToFinPos.obj A).rank+1)),
        ((fP^[t]) ⟨w⟩).val=(fhP^[t]) w:=fun t=>by
      induction t with
      | zero=>exact fun _=>rfl
      | succ _ ih =>
        intro w;rw[mA,mA,←ih];rfl
    have hm1 : ∀ x:@EventualCore _ pA fhP, ∀ k, ∃ z:qr _ pA,(fP^[k]) z=⟨x.1⟩:=fun x k=>by
      obtain⟨y,hy⟩:=x.2 k;exact⟨⟨y⟩,mT qr.mk ((hi k y).trans hy)⟩
    have hm2 : ∀ u:EventualCore fP, ∀ k, ∃ y,(fhP^[k]) y=u.1.val:=fun u k=>by
      obtain⟨y,hy⟩:=u.2 k;exact⟨y.val,(hi k y.val).symm.trans (mT qr.val hy)⟩
    exact⟨RelIso.mk
      { toFun := fun x => θ ⟨⟨x.1⟩, hm1 x⟩
        invFun:=fun y=>⟨(θ.symm y).1.val,hm2 (θ.symm y)⟩
        left_inv:=fun x=>mQ (mT qr.val (mT Subtype.val (θ.symm_apply_apply ⟨⟨x.1⟩,hm1 x⟩)))
        right_inv:=fun y => θ.apply_symm_apply y}
      (fun{_ _} => θ.map_rel_iff),fun x=>hθ ⟨⟨x.1⟩,hm1 x⟩⟩
  obtain⟨_,_,_,hfp_iff⟩:=finPosCat_trace_equiv;obtain⟨_,_,_,hmo_iff,_⟩:=mathoverflow_485521
  have hinj:mD (traceFunctor delta2ToFinPos):=by
    intro z₁ z₂ hz;obtain⟨⟨A₁,f₁⟩,rfl⟩:=ms z₁;obtain⟨⟨A₂,f₂⟩,rfl⟩:=ms z₂
    have hcore:=(hfp_iff ⟨delta2ToFinPos.obj A₁,delta2ToFinPos.map f₁⟩
      ⟨delta2ToFinPos.obj A₂,delta2ToFinPos.map f₂⟩).mp hz
    have hc1:=hgrid_iso A₁ f₁;have hc2:=hgrid_iso A₂ f₂
    exact(hmo_iff _ _).mpr
      (@xe _ _ _ _ (delta2ToFinPos.obj A₁).ord _ _ _ _
        (@xI _ _ (delta2ToFinPos.obj A₁).ord _ _ _ hc1)
        (@xe _ _ _ (delta2ToFinPos.obj A₁).ord (delta2ToFinPos.obj A₂).ord _ _ _ _ hcore hc2))
  have himg : ∀ w:nA nE,
      w∈Set.range (traceFunctor delta2ToFinPos) ↔
        ∃(X:mu),
          w=traceMap nE ⟨⟨X.rank,X.lat.toPartialOrder⟩,
            qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut⟩:=by
    intro w;constructor
    · rintro⟨z,rfl⟩;obtain⟨⟨A,f⟩,rfl⟩:=ms z
      obtain⟨X,_, φ, hφ⟩ :=qe (qb _ _) (f:m6 A.dims→om6 A.dims)
      let eX_end:nB nE:=⟨⟨X.rank,X.lat.toPartialOrder⟩,
        qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut⟩
      refine⟨X,(hfp_iff ⟨delta2ToFinPos.obj A,delta2ToFinPos.map f⟩ eX_end).mpr ?_⟩
      refine @xe _ _ _ (delta2ToFinPos.obj A).ord _ X.lat.toPartialOrder
        (delta2ToFinPos.map f) (f:m6 A.dims→om6 A.dims) eX_end.2
        (hgrid_iso A f) ?_
      have hmemX : ∀ a:Fin (X.rank+1), ∀ k : ℕ,
          ∃ b,((show @OrderHom _ _ X.lat.toPreorder X.lat.toPreorder from eX_end.2)^[k]) b=a :=
        fun a k=>Function.Surjective.iterate X.aut.toEquiv.surjective k a
      exact⟨RelIso.mk
        { toFun := fun u => ⟨φ u, hmemX (φ u)⟩
          invFun:=fun v => φ.toEquiv.symm v.1
          left_inv:=fun u => φ.toEquiv.left_inv u
          right_inv:=fun v=>mQ (φ.toEquiv.right_inv v.1)}
        φ.map_rel_iff,
        fun u=>mQ (hφ u)⟩
    · rintro⟨X,rfl⟩;obtain⟨z,hz⟩:=qa.surjective (Quot.mk mv X);refine⟨z, ?_⟩
      obtain⟨⟨A,f⟩,rfl⟩:=ms z;have hrep:=qe (qb _ _) (f:m6 A.dims→om6 A.dims)
      change Quot.mk mv _=Quot.mk mv X at hz;rw[hz] at hrep
      rcases hrep with ⟨X',hX', φ, hφ⟩
      obtain⟨ψ, hψ⟩:=(qq X' X).mp hX'
      let eX_end:nB nE:=⟨⟨X.rank,X.lat.toPartialOrder⟩,
        qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut⟩
      refine(hfp_iff ⟨delta2ToFinPos.obj A,delta2ToFinPos.map f⟩ eX_end).mpr ?_
      refine @xe _ _ _ (delta2ToFinPos.obj A).ord _ X.lat.toPartialOrder
        (delta2ToFinPos.map f) (f:m6 A.dims→om6 A.dims) eX_end.2
        (hgrid_iso A f) ?_
      have hmemX : ∀ a:Fin (X.rank+1), ∀ k : ℕ,
          ∃ b,((show @OrderHom _ _ X.lat.toPreorder X.lat.toPreorder from eX_end.2)^[k]) b=a :=
        fun a k=>Function.Surjective.iterate X.aut.toEquiv.surjective k a
      exact⟨RelIso.mk
        { toFun := fun u => ⟨ψ (φ u), hmemX (ψ (φ u))⟩
          invFun:=fun v => φ.toEquiv.symm (ψ.toEquiv.symm v.1)
          left_inv:=fun u=>(mT φ.toEquiv.symm (ψ.toEquiv.left_inv _)).trans (φ.toEquiv.left_inv u)
          right_inv:=fun v=>mQ ((mT ψ (φ.toEquiv.right_inv _)).trans (ψ.toEquiv.right_inv v.1))}
        (ψ.map_rel_iff.trans φ.map_rel_iff),
        fun u=>mQ (by change ψ (φ _)=X.aut (ψ (φ u));rw[hφ, hψ])⟩
  have hid_not_mem : ∀(A:nE),
      (¬(∃ lat:Lattice (Fin (A.rank+1)),lat.toPartialOrder=A.ord) ∨
        ¬@IsOrderDimLeTwo (Fin (A.rank+1)) A.ord) →
      traceMap nE ⟨A, 𝟙 A⟩ ∉ Set.range (traceFunctor delta2ToFinPos):=by
    intro A hbad hmem;obtain⟨X,hX⟩:=(himg _).mp hmem;let eA_end:nB nE:=⟨A, 𝟙 A⟩
    let eX_end:nB nE:=⟨⟨X.rank,X.lat.toPartialOrder⟩,
      qH X.lat.toPartialOrder X.lat.toPartialOrder X.aut⟩
    obtain⟨θ, _⟩:=(hfp_iff eA_end eX_end).mp hX
    have hmemA : ∀ a:Fin (A.rank+1), ∀ k : ℕ,
        ∃ b,((show @OrderHom _ _ A.ord.toPreorder A.ord.toPreorder from eA_end.2)^[k]) b=a :=
      fun a k=>⟨a,by change (id^[k]) a=a;rw[Function.iterate_id];rfl⟩
    let ω : qr _ A.ord≃oqr _ X.lat.toPartialOrder :=
      { toFun := fun a => ⟨(θ ⟨a.val, hmemA a.val⟩).1⟩
        invFun:=fun b=>⟨(θ.toEquiv.symm ⟨b.val,
          fun k=>Function.Surjective.iterate X.aut.toEquiv.surjective k b.val⟩).1⟩
        left_inv:=fun a=>mT qr.mk (mT Subtype.val (θ.toEquiv.left_inv ⟨a.val,hmemA a.val⟩))
        right_inv:=fun b=>mT qr.mk (mT Subtype.val (θ.toEquiv.right_inv _))
        map_rel_iff' := θ.map_rel_iff}
    have hrl : ∀ z, ω (ω.symm z)=z := ω.apply_symm_apply
    rcases hbad with hnlat | hndim
    · refine hnlat ⟨{ A.ord with
        sup:=fun a b=>(ω.symm ⟨@Max.max _ X.lat.toMax (ω ⟨a⟩).val (ω ⟨b⟩).val⟩).val
        le_sup_left:=fun a b => ω.map_rel_iff.mp (by
          rw[hrl];exact @le_sup_left _ X.lat.toSemilatticeSup _ _)
        le_sup_right:=fun a b => ω.map_rel_iff.mp (by
          rw[hrl];exact @le_sup_right _ X.lat.toSemilatticeSup _ _)
        sup_le:=fun a b c ha hb => ω.map_rel_iff.mp (by
          rw[hrl];exact @sup_le _ X.lat.toSemilatticeSup _ _ _
            (ω.map_rel_iff.mpr ha) (ω.map_rel_iff.mpr hb))
        inf:=fun a b=>(ω.symm ⟨@Min.min _ X.lat.toMin (ω ⟨a⟩).val (ω ⟨b⟩).val⟩).val
        inf_le_left:=fun a b => ω.map_rel_iff.mp (by
          rw[hrl];exact @inf_le_left _ X.lat.toSemilatticeInf _ _)
        inf_le_right:=fun a b => ω.map_rel_iff.mp (by
          rw[hrl];exact @inf_le_right _ X.lat.toSemilatticeInf _ _)
        le_inf:=fun c a b ha hb => ω.map_rel_iff.mp (by
          rw[hrl];exact @le_inf _ X.lat.toSemilatticeInf _ _ _
            (ω.map_rel_iff.mpr ha) (ω.map_rel_iff.mpr hb))},
        PartialOrder.ext fun _ _=>Iff.rfl⟩
    · refine hndim (@qd _ _ A.ord X.lat.toPartialOrder
        (RelIso.mk
          { toFun := fun a => (ω ⟨a⟩).val
            invFun:=fun b=>(ω.symm ⟨b⟩).val
            left_inv:=fun a=>mT qr.val (ω.symm_apply_apply ⟨a⟩)
            right_inv:=fun b=>mT qr.val (ω.apply_symm_apply ⟨b⟩)}
          ω.map_rel_iff).toRelEmbedding X.dim)
  have hcrown_bnd : ∃ bot top:Fin 6, ∀ u:Fin 6,boundedCrown6LE bot u∧boundedCrown6LE u top :=
    ⟨0,5,fun u=>⟨⟨mV _,mV _⟩,⟨mW _,mW _⟩⟩⟩
  have hcrown_dim:@IsOrderDimLeTwo (Fin 6) boundedCrown6Order :=
    @qd (Fin 6) (m6 (2,2)) boundedCrown6Order _
      {toFun:=boundedCrown6Coord,inj':=qaw,map_rel_iff':=Iff.rfl}
      (qb _ _)
  have hcrown_nlat : ¬ ∃ lat:Lattice (Fin 6),lat.toPartialOrder=boundedCrown6Order:=by
    rintro⟨lat,hlat⟩
    have hle : ∀ a b:Fin 6,@LE.le _ lat.toLE a b↔boundedCrown6LE a b:=fun a b=>by
      rw[show lat.toLE=boundedCrown6Order.toLE from mT (fun q:mf _=>q.toLE) hlat];rfl
    let s:Fin 6:=@Max.max _ lat.toMax 1 2
    have h1s:boundedCrown6LE 1 s:=(hle 1 s).mp (@le_sup_left _ lat.toSemilatticeSup 1 2)
    have h2s:boundedCrown6LE 2 s:=(hle 2 s).mp (@le_sup_right _ lat.toSemilatticeSup 1 2)
    have hs3:boundedCrown6LE s 3:=(hle s 3).mp (@sup_le _ lat.toSemilatticeSup 1 2 3
      ((hle 1 3).mpr ⟨Fin.le_def.mpr (show (1 : ℕ)≤2 by omega),mV _⟩)
      ((hle 2 3).mpr ⟨mV _,le_rfl⟩))
    have hs4:boundedCrown6LE s 4:=(hle s 4).mp (@sup_le _ lat.toSemilatticeSup 1 2 4
      ((hle 1 4).mpr ⟨le_rfl,mV _⟩)
      ((hle 2 4).mpr ⟨mV _,Fin.le_def.mpr (show (1 : ℕ)≤2 by omega)⟩))
    have h11:(boundedCrown6Coord s).1=1 :=
      me (mS (show (boundedCrown6Coord s).1.1≤1 from hs4.1)
        (show 1≤(boundedCrown6Coord s).1.1 from h1s.1))
    have h22:(boundedCrown6Coord s).2=1 :=
      me (mS (show (boundedCrown6Coord s).2.1≤1 from hs3.2)
        (show 1≤(boundedCrown6Coord s).2.1 from h2s.2))
    have hpair : ∀ t:Fin 6,boundedCrown6Coord t≠(1,1):=by
      intro t;fin_cases t <;> (intro h;cases h)
    exact hpair s (mm h11 h22)
  have hmin5 : ∀(Q:Type) [mi Q] (po:mf Q),card Q≤5 →
      (∃ bot top:Q, ∀ u:Q,@LE.le Q po.toLE bot u∧@LE.le Q po.toLE u top) →
      ∃ lat:Lattice Q,lat.toPartialOrder=po:=by
    intro Q _ po hcard ⟨bot,top,hbt⟩
    classical
    refine⟨zs po bot (fun u=>(hbt u).1) (fun a b => ?_),PartialOrder.ext fun _ _=>Iff.rfl⟩
    by_cases hab:@LE.le Q po.toLE a b
    · exact⟨b,hab,@le_refl Q po.toPreorder b,fun _ _ h=>h⟩
    · by_cases hba:@LE.le Q po.toLE b a
      · exact⟨a,@le_refl Q po.toPreorder a,hba,fun _ h _=>h⟩
      · by_cases hex : ∃ c:Q,c≠top∧@LE.le Q po.toLE a c∧@LE.le Q po.toLE b c
        · rcases hex with ⟨c,hct,hac,hbc⟩
          refine⟨c,hac,hbc,fun w haw hbw => ?_⟩
          by_cases hwt:w=top
          · exact hwt▸(hbt c).2
          · by_cases hwc:w=c
            · exact hwc▸@le_refl Q po.toPreorder c
            · exfalso;let S:Finset Q:={bot,a,b,c,w,top};have hle6:S.card≤5:=mj (mU S) hcard
              have hne_ba:bot≠a:=fun h=>hab (by rw[←h];exact(hbt b).1)
              have hne_bb:bot≠b:=fun h=>hba (by rw[←h];exact(hbt a).1)
              have hne_ab:a≠b:=fun h=>hab (h▸@le_refl Q po.toPreorder a)
              have hne_bc:bot≠c:=fun h=>hne_ba (@le_antisymm Q po _ _ (hbt a).1 (h▸hac))
              have hne_bw:bot≠w:=fun h=>hne_ba (@le_antisymm Q po _ _ (hbt a).1 (h▸haw))
              have hne_bt:bot≠top:=fun h =>hne_ba (@le_antisymm Q po _ _ (hbt a).1 (h▸(hbt a).2))
              have hne_ac:a≠c:=fun h=>hba (h▸hbc);have hne_bc':b≠c:=fun h=>hab (h▸hac)
              have hne_aw:a≠w:=fun h=>hba (h▸hbw);have hne_bw':b≠w:=fun h=>hab (h▸haw)
              have hne_at:a≠top:=fun h=>hba (h▸(hbt b).2)
              have hne_bt':b≠top:=fun h=>hab (h▸(hbt a).2)
              have hc6:S.card=6:=by
                simp only[S,mJ,mG,mH,hne_ba,hne_bb,hne_bc,hne_bw,hne_bt,hne_ab,
                  hne_ac,hne_aw,hne_at,hne_bc',hne_bw',hne_bt',Ne.symm hwc,hct,hwt,
                  or_self,not_false_eq_true,card_singleton]
              omega
        · exact⟨top,(hbt a).2,(hbt b).2,fun w haw hbw=>by
            by_cases hwt:w=top
            · exact hwt▸@le_refl Q po.toPreorder top
            · exact absurd ⟨w,hwt,haw,hbw⟩ hex⟩
  have hcube : ∃ A:nE,A.rank=7 ∧mh (@OrderIso (Fin (A.rank+1)) nD A.ord.toLE _) ∧
      (∃ lat:Lattice (Fin (A.rank+1)),lat.toPartialOrder=A.ord) ∧
      ¬@IsOrderDimLeTwo (Fin (A.rank+1)) A.ord ∧
      traceMap nE ⟨A, 𝟙 A⟩ ∉ Set.range (traceFunctor delta2ToFinPos):=by
    let e8:nD≃Fin 8 :=
      ((Equiv.prodCongrRight fun _=>finProdFinEquiv).trans finProdFinEquiv).trans (finCongr rfl)
    let lat8:Lattice (Fin 8):=zw e8;let A:nE:=⟨7,lat8.toPartialOrder⟩
    let φ8:@OrderIso (Fin 8) nD lat8.toLE _ :=RelIso.mk e8.symm Iff.rfl
    have hnd : ¬@IsOrderDimLeTwo (Fin 8) A.ord:=fun hd =>
      xM (@qd nD (Fin 8) _ A.ord (RelIso.toRelEmbedding (RelIso.symm φ8)) hd)
    exact⟨A,rfl,⟨φ8⟩,⟨lat8,rfl⟩,hnd,hid_not_mem A (Or.inr hnd)⟩
  exact⟨hinj,himg,
    ⟨hcrown_bnd,hcrown_dim,hcrown_nlat,hid_not_mem ⟨5,boundedCrown6Order⟩ (Or.inl hcrown_nlat),
      hmin5⟩,
    hcube⟩

/-- Height-`2` modular diamond lattice `M_k` with `bot`, `k` pairwise incomparable atoms, and
`top` (of cardinality `k + 2`, reducing to the `2`-chain at `k = 0` and `3`-chain at `k = 1`). -/
inductive DiamondLattice (k : ℕ) : Type
  | bot : DiamondLattice k
  | atom : Fin k → DiamondLattice k
  | top : DiamondLattice k
private abbrev m4 := DiamondLattice

/-- Partial-order relation on the diamond lattice `DiamondLattice k`. -/
def diamondLE {k : ℕ} : DiamondLattice k → DiamondLattice k → Prop
  | .bot, _ => True
  | _, .top => True
  | .atom i, .atom j => i = j
  | .atom _, .bot => False
  | .top, .bot => False
  | .top, .atom _ => False

/-- Explicit join operation on `DiamondLattice k`. -/
def diamondSup {k : ℕ} : DiamondLattice k → DiamondLattice k → DiamondLattice k
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .atom i, .atom j => if i = j then .atom i else .top

/-- Explicit meet operation on `DiamondLattice k`. -/
def diamondInf {k : ℕ} : DiamondLattice k → DiamondLattice k → DiamondLattice k
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .atom i, .atom j => if i = j then .atom i else .bot

instance (k : ℕ) : Lattice (DiamondLattice k) where
  le := diamondLE
  lt a b := diamondLE a b ∧ ¬ diamondLE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := match a with | .bot => trivial | .atom _ => rfl | .top => trivial
  le_trans a b c h₁ h₂ :=
    match a, b, c, h₁, h₂ with
    | .bot, _, _, _, _ => trivial
    | .atom _, _, .top, _, _ => trivial
    | .top, _, .top, _, _ => trivial
    | .atom _, .atom _, .atom _, h₁, h₂ => h₁.trans h₂
    | .atom _, .bot, _, h₁, _ => False.elim h₁
    | .atom _, .top, .bot, _, h₂ => False.elim h₂
    | .atom _, .top, .atom _, _, h₂ => False.elim h₂
    | .top, .bot, _, h₁, _ => False.elim h₁
    | .top, .atom _, _, h₁, _ => False.elim h₁
  le_antisymm a b h₁ h₂ :=
    match a, b, h₁, h₂ with
    | .bot, .bot, _, _ => rfl
    | .top, .top, _, _ => rfl
    | .atom _, .atom _, h₁, _ => congrArg DiamondLattice.atom h₁
    | .bot, .atom _, _, h₂ => False.elim h₂
    | .bot, .top, _, h₂ => False.elim h₂
    | .atom _, .bot, h₁, _ => False.elim h₁
    | .atom _, .top, _, h₂ => False.elim h₂
    | .top, .bot, h₁, _ => False.elim h₁
    | .top, .atom _, h₁, _ => False.elim h₁
  sup := diamondSup
  le_sup_left a b :=
    match a, b with
    | .bot, _ => trivial
    | .top, .bot => trivial | .top, .atom _ => trivial | .top, .top => trivial
    | .atom _, .bot => rfl | .atom _, .top => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom i) z) _ _ (if_pos h) rfl)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom i) z) _ _ (if_neg h) trivial)
  le_sup_right a b :=
    match a, b with
    | .bot, .bot => trivial | .bot, .atom _ => rfl | .bot, .top => trivial
    | .atom _, .bot => trivial | .top, .bot => trivial
    | .top, .atom _ => trivial | .top, .top => trivial | .atom _, .top => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom j) z) _ _ (if_pos h) h.symm)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom j) z) _ _ (if_neg h) trivial)
  sup_le a b c ha hb :=
    match a, b, c, ha, hb with
    | .bot, _, _, _, hb => hb
    | .atom _, .bot, _, ha, _ => ha
    | .top, .bot, _, ha, _ => ha
    | .top, .atom _, _, ha, _ => ha
    | .top, .top, _, ha, _ => ha
    | .atom _, .top, _, _, hb => hb
    | .atom i, .atom j, .top, _, _ =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE z .top) _ _ (if_pos h) trivial)
          (fun h => @Eq.substr _ (fun z => diamondLE z .top) _ _ (if_neg h) trivial)
    | .atom _, .atom _, .bot, ha, _ => False.elim ha
    | .atom _, .atom _, .atom l, ha, hb =>
        @Eq.substr _ (fun z => diamondLE z (.atom l)) _ _ (if_pos (Eq.trans ha hb.symm)) ha
  inf := diamondInf
  inf_le_left a b :=
    match a, b with
    | .bot, .top => trivial | .atom _, .top => rfl | .top, .top => trivial
    | .top, .bot => trivial | .top, .atom _ => trivial
    | .bot, .bot => trivial | .bot, .atom _ => trivial
    | .atom _, .bot => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom i)) _ _ (if_pos h) rfl)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom i)) _ _ (if_neg h) trivial)
  inf_le_right a b :=
    match a, b with
    | .bot, .top => trivial | .atom _, .top => trivial | .top, .top => trivial
    | .top, .bot => trivial | .top, .atom _ => rfl
    | .bot, .bot => trivial | .bot, .atom _ => trivial
    | .atom _, .bot => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom j)) _ _ (if_pos h) h)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom j)) _ _ (if_neg h) trivial)
  le_inf c a b ha hb :=
    match c, a, b, ha, hb with
    | _, .top, _, _, hb => hb
    | _, .bot, .top, ha, _ => ha
    | _, .atom _, .top, ha, _ => ha
    | _, .bot, .bot, ha, _ => ha
    | _, .bot, .atom _, ha, _ => ha
    | _, .atom _, .bot, _, hb => hb
    | .bot, .atom _, .atom _, _, _ => trivial
    | .top, .atom _, .atom _, ha, _ => False.elim ha
    | .atom l, .atom _, .atom _, ha, hb =>
        @Eq.substr _ (fun z => diamondLE (.atom l) z) _ _ (if_pos (Eq.trans ha.symm hb)) ha

/-- Predicate asserting that a trace class in `CatTrace Delta2` has underlying eventual-image
lattice order-isomorphic to `DiamondLattice k`. -/
def HasDiamondCore (k : ℕ) (z : CatTrace Delta2) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧
    Nonempty (EventualCore f ≃o DiamondLattice k)
private abbrev m3 := HasDiamondCore

private def zh (k : ℕ) : m4 k≃Fin (k+2) where
 toFun
  | .bot=>0
  | .atom i=>⟨i.1+1,by omega⟩
  | .top=>⟨k+1,by omega⟩
 invFun j :=if h0:j.1=0 then .bot
  else if hk:j.1≤k then .atom ⟨j.1-1,by omega⟩
  else .top
 left_inv x:=by
  cases x with
  | bot=>rfl
  | atom i =>
    have hi:=i.2;dsimp only
    rw[dif_neg (by omega),dif_pos (by omega)]
    exact mT DiamondLattice.atom (me (Nat.add_sub_cancel i.1 1))
  | top =>
    dsimp only
    rw[dif_neg (by omega),dif_neg (by omega)]
 right_inv j:=by
  have hj:=j.2;dsimp only
  by_cases h0:j.1=0
  · rw[dif_pos h0];exact me h0.symm
  · by_cases hk:j.1≤k
    · rw[dif_neg h0,dif_pos hk];exact me (by dsimp;omega)
    · rw[dif_neg h0,dif_neg hk];exact me (by dsimp;omega)
private lemma xa (k : ℕ) : mx (m4 k):=by
  let emb:m4 k→m6 (k+1,k+1)
    | .bot=>(0,0)
    | .atom i=>(⟨i.1+1,by omega⟩,⟨k-i.1,by omega⟩)
    | .top=>(⟨k+1,by omega⟩,⟨k+1,by omega⟩)
  have hiff : ∀ a b:m4 k,emb a≤emb b↔a≤b:=by
    intro a b
    cases a with
    | bot=>exact⟨fun _=>trivial,fun _=>⟨mV _,mV _⟩⟩
    | top=>cases b with
      | bot=>exact⟨fun⟨h1,_⟩=>by change k+1≤0 at h1;omega,mR⟩
      | atom j=>exact⟨fun⟨h1,_⟩=>by
          have:=j.2;change k+1≤j.1+1 at h1;omega,mR⟩
      | top=>exact⟨fun _=>trivial,fun _=>le_rfl⟩
    | atom i=>cases b with
      | bot=>exact⟨fun⟨h1,_⟩=>by change i.1+1≤0 at h1;omega,mR⟩
      | top=>exact⟨fun _=>trivial,fun _=>⟨mW _,mW _⟩⟩
      | atom j=>exact⟨fun⟨h1,h2⟩=>me (by
          have:=i.2;have:=j.2
          change i.1+1≤j.1+1 at h1;change k-i.1≤k-j.1 at h2;omega),
          fun h=>by rw[show i=j from h]⟩
  exact qd
    { toFun := emb
      inj':=fun a b h=>mS ((hiff a b).mp (le_of_eq h)) ((hiff b a).mp (le_of_eq h.symm))
      map_rel_iff':=hiff _ _}
    (qb _ _)
private def qI {k : ℕ} (π : mb (Fin k)) :
    m4 k≃om4 k where
  toFun
    | .bot => .bot
    | .atom i => .atom (π i)
    | .top => .top
  invFun
    | .bot => .bot
    | .atom i => .atom (π.symm i)
    | .top => .top
  left_inv x:=by cases x with | bot=>rfl | top=>rfl | atom i=>simp
  right_inv x:=by cases x with | bot=>rfl | top=>rfl | atom i=>simp
  map_rel_iff' {a b}:=by
    cases a <;> cases b <;>
      first | exact Iff.rfl | exact π.injective.eq_iff
private lemma zy {k : ℕ} (π₁ π₂ : mb (Fin k)) (x : m4 k) : qI (π₁ * π₂) x=qI π₁ (qI π₂ x):=by
 cases x <;> rfl
private lemma xZ {k : ℕ} (π : mb (Fin k)) : qI π⁻¹ = (qI π).symm:=by
 ext x;cases x <;> rfl
private lemma zQ {k : ℕ} (x : m4 k) : x ≤ .top:=by
 cases x <;> trivial
private lemma qS {k : ℕ} (τ : m4 k ≃o m4 k) (i : Fin k) : ∃ j:Fin k, τ (.atom i) = .atom j:=by
  have hb : τ .bot = .bot:=mS
    (by have h := τ.monotone (show (.bot : m4 k) ≤ τ.symm .bot from trivial)
        rwa[τ.apply_symm_apply] at h) trivial
  have ht : τ .top = .top:=mS (zQ _)
    (by have h := τ.monotone (zQ (τ.symm .top));rwa[τ.apply_symm_apply] at h)
  cases h : τ (.atom i) with
  | atom j=>exact⟨j,rfl⟩
  | bot=>cases τ.injective (h.trans hb.symm)
  | top=>cases τ.injective (h.trans ht.symm)
private noncomputable def ql (k : ℕ) :
    mb (Fin k)≃(m4 k≃om4 k) where
  toFun:=qI
  invFun σ :=
    { toFun := fun i => Classical.choose (qS σ i)
      invFun:=fun i=>Classical.choose (qS σ.symm i)
      left_inv:=fun i=>DiamondLattice.atom.inj (by
        rw[←Classical.choose_spec (qS σ.symm _),
          ← Classical.choose_spec (qS σ i), σ.symm_apply_apply])
      right_inv:=fun i=>DiamondLattice.atom.inj (by
        rw[←Classical.choose_spec (qS σ _),
          ← Classical.choose_spec (qS σ.symm i), σ.apply_symm_apply])}
  left_inv π := Equiv.ext fun i=>DiamondLattice.atom.inj (Classical.choose_spec (qS (qI π) i)).symm
  right_inv σ := OrderIso.ext (funext fun x=>by
    cases x with
    | bot=>exact(mS
        (by have h := σ.monotone (show (.bot : m4 k) ≤ σ.symm .bot from trivial)
            rwa[σ.apply_symm_apply] at h) trivial).symm
    | top=>exact(mS (zQ _)
        (by have h := σ.monotone (zQ (σ.symm .top))
            rwa[σ.apply_symm_apply] at h)).symm
    | atom i=>exact(Classical.choose_spec (qS σ i)).symm)
private noncomputable def zm {k : ℕ} (π : mb (Fin k)) :
  mc k where
 parts := π.cycleType+Multiset.replicate (k - π.cycleType.sum) 1
 parts_pos {s} hs:=by
  rcases Multiset.mem_add.mp hs with h | h
  · exact lt_trans Nat.zero_lt_one (Equiv.Perm.two_le_of_mem_cycleType h)
  · rw[Multiset.eq_of_mem_replicate h];exact Nat.zero_lt_one
 parts_sum:=by
  rw[Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one]
  have hle : π.cycleType.sum≤k:=by
   rw[Equiv.Perm.sum_cycleType];exact mj (mU _) (le_of_eq (mL k))
  omega
private lemma qap {k : ℕ} (π₁ π₂ : mb (Fin k)) : zm π₁=zm π₂↔IsConj π₁ π₂:=by
 rw[Equiv.Perm.isConj_iff_cycleType_eq];constructor
 · intro h
   have hp : π₁.cycleType+Multiset.replicate (k - π₁.cycleType.sum) 1 =
     π₂.cycleType+Multiset.replicate (k - π₂.cycleType.sum) 1 :=
    mT Nat.Partition.parts h
   have hfilt:=mT (Multiset.filter (fun m : ℕ => 2≤m)) hp
   have hclean : ∀ c:Multiset ℕ, (∀ m∈c,2≤m) → ∀ r : ℕ,
     Multiset.filter (fun m : ℕ => 2≤m) (c+Multiset.replicate r 1)=c:=by
    intro c hc r
    rw[Multiset.filter_add,Multiset.filter_eq_self.mpr hc,
     Multiset.filter_eq_nil.mpr (fun m hm=>by
      rw[Multiset.eq_of_mem_replicate hm];omega),add_zero]
   rwa[hclean _ (fun _=>Equiv.Perm.two_le_of_mem_cycleType),
    hclean _ (fun _=>Equiv.Perm.two_le_of_mem_cycleType)] at hfilt
 · intro h
   exact Nat.Partition.ext (by simp only[zm,h])
private lemma x8 (k : ℕ) : mE (@zm k):=by
  intro P;let L:List ℕ := (P.parts.filter (fun m=>2≤m)).toList
  have hL_ge2 : ∀ m∈L,2≤m:=fun m hm =>(Multiset.mem_filter.mp (Multiset.mem_toList.mp hm)).2
  have hL_sum:L.sum≤k:=by
    have hcoe:(L:Multiset ℕ)=P.parts.filter (fun m=>2≤m):=Multiset.coe_toList _
    have hsp:=mT Multiset.sum (Multiset.filter_add_not (fun m=>2≤m) P.parts)
    rw[Multiset.sum_add,P.parts_sum,←hcoe,Multiset.sum_coe] at hsp;omega
  have hbuild : ∀(xs:List ℕ) (offset : ℕ),(∀ m∈xs,2≤m) → offset+xs.sum≤k →
      ∃ π : mb (Fin k),(∀ i:Fin k,i.1<offset∨offset+xs.sum ≤ i.1 → π i=i) ∧
        π.cycleType=(xs:Multiset ℕ):=by
    intro xs
    induction xs with
    | nil =>
      intro offset _ _;exact⟨1,fun _ _=>rfl,Equiv.Perm.cycleType_one⟩
    | cons m rest ih =>
      intro offset hge hsum;rw[List.sum_cons] at hsum;have hm2:2≤m:=hge m List.mem_cons_self
      have hok:offset+m≤k:=by omega
      obtain⟨π₂,hsupp₂,hct₂⟩:=ih (offset+m)
        (fun x hx=>hge x (List.mem_cons_of_mem _ hx)) (by omega)
      let cycFun:Fin k→Fin k:=fun i =>
        if h:offset ≤ i.1∧i.1<offset+m then
          if h1:i.1+1<offset+m then ⟨i.1+1,by omega⟩ else ⟨offset,by omega⟩
        else i
      let cycInv:Fin k→Fin k:=fun i =>
        if h:offset ≤ i.1∧i.1<offset+m then
          if h1:offset < i.1 then ⟨i.1-1,by omega⟩ else ⟨offset+m-1,by omega⟩
        else i
      let π₁:mb (Fin k) :=
        { toFun := cycFun
          invFun:=cycInv
          left_inv:=fun i=>by
            dsimp only[cycFun,cycInv]
            by_cases h:offset ≤ i.1∧i.1<offset+m
            · rw[dif_pos h]
              by_cases h1:i.1+1<offset+m
              · rw[dif_pos h1,dif_pos (show offset ≤ i.1+1∧i.1+1<offset+m by omega),
                  dif_pos (show offset < i.1+1 by omega)]
                exact me (Nat.add_sub_cancel i.1 1)
              · rw[dif_neg h1,dif_pos (show offset≤offset∧offset<offset+m by omega),
                  dif_neg (show ¬offset<offset by omega)]
                exact me (by dsimp;omega)
            · rw[dif_neg h,dif_neg h]
          right_inv:=fun i=>by
            dsimp only[cycFun,cycInv]
            by_cases h:offset ≤ i.1∧i.1<offset+m
            · rw[dif_pos h]
              by_cases h1:offset < i.1
              · rw[dif_pos h1,dif_pos (show offset ≤ i.1-1∧i.1-1<offset+m by omega),
                  dif_pos (show i.1-1+1<offset+m by omega)]
                exact me (by dsimp;omega)
              · rw[dif_neg h1,
                  dif_pos (show offset≤offset+m-1∧offset+m-1<offset+m by omega),
                  dif_neg (show ¬offset+m-1+1<offset+m by omega)]
                exact me (by dsimp;omega)
            · rw[dif_neg h,dif_neg h]}
      have hsupp₁ : ∀ i:Fin k, π₁ i≠i↔offset ≤ i.1∧i.1<offset+m:=by
        intro i;dsimp only[π₁,cycFun,Equiv.coe_fn_mk]
        by_cases h:offset ≤ i.1∧i.1<offset+m
        · rw[dif_pos h];refine⟨fun _=>h,fun _ => ?_⟩
          split_ifs with h1 <;> (intro he;have hv:=mT Fin.val he;dsimp at hv;omega)
        · rw[dif_neg h];exact⟨fun hn=>absurd rfl hn,fun hh=>absurd hh h⟩
      have hdisj:Equiv.Perm.Disjoint π₁ π₂:=by
        intro i
        by_cases h:offset ≤ i.1∧i.1<offset+m
        · exact Or.inr (hsupp₂ i (Or.inl h.2))
        · exact Or.inl (not_not.mp fun hn=>h ((hsupp₁ i).mp hn))
      have hofs:offset<k:=lt_of_lt_of_le (by omega:offset<offset+m) hok
      have hiter₁ : ∀(t : ℕ) (ht:t<m),
          (π₁^t) ⟨offset,hofs⟩ =⟨offset+t,lt_of_lt_of_le (Nat.add_lt_add_left ht offset) hok⟩:=by
        intro t ht
        induction t with
        | zero=>exact me (Nat.add_zero offset).symm
        | succ s ihs =>
          rw[pow_succ',Equiv.Perm.mul_apply,ihs (Nat.lt_of_succ_lt ht)]
          have hos:offset+s<k :=
            lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_succ_lt ht) offset) hok
          change cycFun ⟨offset+s,hos⟩=_;dsimp only[cycFun]
          rw[dif_pos ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.lt_of_succ_lt ht) offset⟩,
            dif_pos (by omega)]
          exact me (by dsimp;omega)
      have hcyc₁ : π₁.IsCycle:=by
        refine⟨⟨offset,hofs⟩,(hsupp₁ _).mpr ⟨le_rfl,Nat.lt_add_of_pos_right (by omega)⟩,
          fun y hy => ?_⟩
        obtain⟨h1,h2⟩:=(hsupp₁ y).mp hy;refine⟨(y.1-offset : ℕ), ?_⟩
        rw[zpow_natCast,hiter₁ (y.1-offset) (by omega)]
        exact me (by dsimp;omega)
      have hcard₁ : π₁.support.card=m:=by
        rw[←mL m];symm
        refine Finset.card_bij
          (fun(t:Fin m) _=>(⟨offset+t.1,by have:=t.2;omega⟩:Fin k))
          (fun t _=>Equiv.Perm.mem_support.mpr
            ((hsupp₁ _).mpr ⟨by dsimp;omega,by have:=t.2;dsimp;omega⟩))
          (fun t₁ _ t₂ _ h=>me (by have hv:=mT Fin.val h;dsimp at hv;omega))
          (fun i hi=>by
            obtain⟨h1,h2⟩:=(hsupp₁ i).mp (Equiv.Perm.mem_support.mp hi)
            exact⟨⟨i.1-offset,by omega⟩,mI _,me (by dsimp;omega)⟩)
      refine⟨π₁ * π₂,fun i hi => ?_, ?_⟩
      · rw[List.sum_cons] at hi
        rw[Equiv.Perm.mul_apply,hsupp₂ i (by omega)]
        exact not_not.mp fun hn=>(by have:=(hsupp₁ i).mp hn;omega:False)
      · rw[hdisj.cycleType_mul,hcyc₁.cycleType,hcard₁,hct₂]
        exact Multiset.singleton_add m (rest:Multiset ℕ)
  obtain⟨π, _,hct⟩:=hbuild L 0 hL_ge2 (by omega)
  refine⟨π, Nat.Partition.ext ?_⟩
  change π.cycleType+Multiset.replicate (k - π.cycleType.sum) 1=P.parts
  have hcoe:(L:Multiset ℕ)=P.parts.filter (fun m=>2≤m):=Multiset.coe_toList _;rw[hct,hcoe]
  have hsplit:P.parts=P.parts.filter (fun m=>2≤m) +
      P.parts.filter (fun m => ¬2≤m):=(Multiset.filter_add_not _ P.parts).symm
  have hones : ∀ m∈P.parts.filter (fun m => ¬2≤m),m=1:=fun m hm=>by
    obtain⟨hmem,hlt⟩:=Multiset.mem_filter.mp hm;have hpos:=P.parts_pos hmem;omega
  have hrep:P.parts.filter (fun m => ¬2≤m) =
      Multiset.replicate (Multiset.card (P.parts.filter (fun m => ¬2≤m))) 1 :=
    Multiset.eq_replicate.mpr ⟨rfl,hones⟩
  have hsum1:(P.parts.filter (fun m => ¬2≤m)).sum =
      Multiset.card (P.parts.filter (fun m => ¬2≤m)):=by
    conv_lhs=>rw[hrep]
    rw[Multiset.sum_replicate,smul_eq_mul,mul_one]
  have hcnt:Multiset.card (P.parts.filter (fun m => ¬2≤m)) =k-(P.parts.filter (fun m=>2≤m)).sum:=by
    have hs:=mT Multiset.sum hsplit;rw[P.parts_sum,Multiset.sum_add,hsum1] at hs;omega
  rw[←hcnt,←hrep,←hsplit]

/-- Modular diamond family `DiamondLattice k`, symmetric-group automorphism isomorphism, Cayley
embedding of every finite group into `Aut(DiamondLattice |G|)` (hence realization in `CatTrace
Delta2`), and exact integer-partition classification `Nat.Partition k` of the `CatTrace Delta2`
fiber over `DiamondLattice k` for every `k : Nat`. -/
theorem diamond_cayley_and_partition_fiber :
    (∀ k : ℕ,
      Nat.card (DiamondLattice k) = k + 2 ∧
      IsOrderDimLeTwo (DiamondLattice k) ∧
      (∃ φ : Equiv.Perm (Fin k) ≃ (DiamondLattice k ≃o DiamondLattice k),
        ∀ (π₁ π₂ : Equiv.Perm (Fin k)) (x : DiamondLattice k),
          φ (π₁ * π₂) x = φ π₁ (φ π₂ x)) ∧
      Nat.card (DiamondLattice k ≃o DiamondLattice k) = Nat.factorial k) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      ∃ ρ : G → (DiamondLattice (Fintype.card G) ≃o DiamondLattice (Fintype.card G)),
        Function.Injective ρ ∧ ρ 1 = OrderIso.refl _ ∧
        ∀ (g h : G) (x : DiamondLattice (Fintype.card G)), ρ (g * h) x = ρ g (ρ h x)) ∧
    (∀ k : ℕ, Nonempty ({ z : CatTrace Delta2 // HasDiamondCore k z } ≃ Nat.Partition k)) := by
  refine⟨fun k => ?_,fun G _ _ => ?_,fun k => ?_⟩
  · have hcd:Nat.card (m4 k)=k+2 :=(mN (zh k)).trans (Nat.card_fin (k+2))
    have hca:Nat.card (m4 k≃om4 k)=Nat.factorial k:=by rw[←mN (ql k),mM,Fintype.card_perm,mL]
    exact⟨hcd,xa k,⟨ql k,fun π₁ π₂ x=>zy π₁ π₂ x⟩,hca⟩
  · let eG:G≃Fin (card G):=Fintype.equivFin G
    let leftMul:G →* mb (Fin (card G)) :=
      { toFun := fun g =>
          { toFun := fun i => eG (g * eG.symm i)
            invFun:=fun i=>eG (g⁻¹ * eG.symm i)
            left_inv:=fun i=>by simp
            right_inv:=fun i=>by simp}
        map_one':=by ext i;simp
        map_mul':=fun g₁ g₂=>by ext i;simp[mul_assoc]}
    refine⟨fun g=>ql (card G) (leftMul g),(ql (card G)).injective.comp (fun g₁ g₂ h=>by
        have h1:=mT (fun π : mb _=>eG.symm (π (eG 1))) h
        simpa only[leftMul,MonoidHom.coe_mk,OneHom.coe_mk,Equiv.coe_fn_mk,
          Equiv.symm_apply_apply,mul_one] using h1),
      by dsimp only;rw[map_one];exact OrderIso.ext (funext fun x=>by cases x <;> rfl),
      fun g h x=>by dsimp only;rw[map_mul];exact zy _ _ x⟩
  · let eF:=zh k;let latD:Lattice (Fin (k+2)):=zw eF
    let φD:@OrderIso (m4 k) (qf (Fin (k+2)) latD) _ _:=zY eF
    have hdimD:@IsOrderDimLeTwo (Fin (k+2)) latD.toPartialOrder :=
      (q1 latD).mpr (qd (RelIso.toRelEmbedding (RelIso.symm φD)) (xa k))
    let mkAut:mb (Fin k)→mu:=fun π =>
      let σ := ql k π
      { rank := k + 1
        lat:=latD
        dim:=hdimD
        aut:=RelIso.mk
          { toFun := fun a => (φD (σ (φD.toEquiv.symm ⟨a⟩))).val
            invFun:=fun a=>(φD (σ.symm (φD.toEquiv.symm ⟨a⟩))).val
            left_inv:=fun a=>by
              change eF (σ.symm (eF.symm (eF (σ (eF.symm a)))))=a
              rw[eF.symm_apply_apply, σ.symm_apply_apply,eF.apply_symm_apply]
            right_inv:=fun a=>by
              change eF (σ (eF.symm (eF (σ.symm (eF.symm a)))))=a
              rw[eF.symm_apply_apply, σ.apply_symm_apply,eF.apply_symm_apply]}
          (fun{a b}=>by
            change eF.symm (eF _)≤eF.symm (eF _)↔_
            rw[eF.symm_apply_apply,eF.symm_apply_apply];exact σ.map_rel_iff)}
    have hmk_rel : ∀ π₁ π₂:mb (Fin k),mv (mkAut π₁) (mkAut π₂)↔IsConj π₁ π₂:=by
      intro π₁ π₂;rw[isConj_iff];constructor
      · rintro⟨ψ, hψ⟩
        let τ : m4 k≃om4 k :=
          { toFun := fun x => eF.symm (ψ (eF x))
            invFun:=fun x=>eF.symm (ψ.toEquiv.symm (eF x))
            left_inv:=fun x=>(mT eF.symm ((mT ψ.toEquiv.symm
                (eF.apply_symm_apply _)).trans (ψ.toEquiv.left_inv _))).trans
              (eF.symm_apply_apply x)
            right_inv:=fun x=>(mT eF.symm ((mT ψ
                (eF.apply_symm_apply _)).trans (ψ.toEquiv.right_inv _))).trans
              (eF.symm_apply_apply x)
            map_rel_iff':=fun{a b}=>by
              change eF.symm (ψ (eF a))≤eF.symm (ψ (eF b))↔a≤b
              exact(show @LE.le _ latD.toLE (ψ (eF a)) (ψ (eF b)) ↔
                @LE.le _ latD.toLE (eF a) (eF b) from ψ.map_rel_iff).trans
                (by change eF.symm (eF a) ≤ eF.symm (eF b) ↔ a ≤ b
                    rw[eF.symm_apply_apply,eF.symm_apply_apply])}
        refine⟨(ql k).symm τ,(ql k).injective ?_⟩
        ext x
        change qI (_ * π₁*_) x=ql k π₂ x;rw[zy,zy,xZ]
        have hτe:qI ((ql k).symm τ) = τ :=(ql k).apply_symm_apply τ;rw[hτe]
        have h1:=hψ (eF (τ.symm x))
        have h2:eF.symm (ψ (eF (ql k π₁ (eF.symm (eF (τ.symm x)))))) =
            eF.symm (eF (ql k π₂ (eF.symm (ψ (eF (τ.symm x)))))) :=
          mT eF.symm h1
        simp only[eF.symm_apply_apply] at h2
        have hτ : eF.symm (ψ (eF (τ.symm x)))=x := τ.apply_symm_apply x;rwa[hτ] at h2
      · rintro⟨γ, rfl⟩;let τ := ql k γ
        refine⟨RelIso.mk
          { toFun := fun a => eF (τ (eF.symm a))
            invFun:=fun a=>eF (τ.symm (eF.symm a))
            left_inv:=fun a=>by
              dsimp only;rw[eF.symm_apply_apply, τ.symm_apply_apply,eF.apply_symm_apply]
            right_inv:=fun a=>by
              dsimp only;rw[eF.symm_apply_apply, τ.apply_symm_apply,eF.apply_symm_apply]}
          (fun{a b}=>by
            change eF.symm (eF (τ (eF.symm a)))≤eF.symm (eF (τ (eF.symm b))) ↔eF.symm a≤eF.symm b
            rw[eF.symm_apply_apply,eF.symm_apply_apply];exact τ.map_rel_iff),fun a => ?_⟩
        have hpa : ∀ ρ, ql k ρ = qI ρ := fun _=>rfl
        change eF (τ (eF.symm (eF (ql k π₁ (eF.symm a))))) =
          eF (ql k (γ * π₁ * γ⁻¹) (eF.symm (eF (τ (eF.symm a)))))
        simp only[hpa];simp only[eF.symm_apply_apply,zy,xZ]
        change eF (τ (qI π₁ (eF.symm a))) =eF (τ (qI π₁ (τ.symm (τ (eF.symm a)))))
        rw[τ.symm_apply_apply]
    let fromPerm:mb (Fin k)→{z:nA m8 // m3 k z} :=
      fun π =>
        let z:=qa.symm (Quot.mk mv (mkAut π))
        ⟨z,by
          obtain⟨⟨A,f⟩,hz⟩:=ms z;refine⟨A.dims.1,A.dims.2,f,hz.symm, ?_⟩
          have hd:zD ⟨A,f⟩=Quot.mk mv (mkAut π):=by
            change qa (Quot.mk _ ⟨A,f⟩)=_;rw[hz];exact qa.apply_symm_apply _
          obtain⟨X,hX, φ, _⟩ :=qe (qb _ _) (f:m6 A.dims→om6 A.dims)
          obtain⟨ψ, _⟩:=(qq X (mkAut π)).mp (hX.trans hd)
          exact⟨RelIso.mk
            { toFun := fun u => eF.symm (ψ (φ u))
              invFun:=fun x => φ.toEquiv.symm (ψ.toEquiv.symm (eF x))
              left_inv:=fun u=>(mT φ.toEquiv.symm ((mT ψ.toEquiv.symm
                  (eF.apply_symm_apply _)).trans (ψ.toEquiv.left_inv _))).trans
                (φ.toEquiv.left_inv u)
              right_inv:=fun x=>(mT eF.symm ((mT ψ (φ.toEquiv.right_inv _)).trans
                (ψ.toEquiv.right_inv _))).trans (eF.symm_apply_apply x)}
            (fun{_ _} => ψ.map_rel_iff.trans φ.map_rel_iff)⟩⟩
    have hfrom_surj:mE fromPerm:=by
      rintro⟨z,n,m,f,rfl,⟨ω⟩⟩
      let σ : m4 k≃om4 k :=
        { toFun := fun x => ω (eventualCoreMap f (ω.symm x))
          invFun:=fun x => ω ((qD (eventualCoreMap f) (qJ f)).symm (ω.symm x))
          left_inv:=fun x=>by
            let cf:=qD (eventualCoreMap f) (qJ f)
            exact(mT ω (mT cf.symm (ω.symm_apply_apply _))).trans
              ((mT ω (cf.symm_apply_apply (ω.symm x))).trans (ω.apply_symm_apply x))
          right_inv:=fun x=>by
            let cf:=qD (eventualCoreMap f) (qJ f)
            exact(mT ω (mT cf (ω.symm_apply_apply _))).trans
              ((mT ω (cf.apply_symm_apply (ω.symm x))).trans (ω.apply_symm_apply x))
          map_rel_iff' := ω.map_rel_iff.trans ((qD (eventualCoreMap f)
              (qJ f)).map_rel_iff.trans ω.symm.map_rel_iff)}
      let π := (ql k).symm σ;refine⟨π, mQ (qa.injective ?_)⟩;refine(qa.apply_symm_apply _).trans ?_
      symm;apply zt (qe (qb _ _) f)
      refine⟨mkAut π, rfl,RelIso.mk
        { toFun := fun u => eF (ω u)
          invFun:=fun a => ω.symm (eF.symm a)
          left_inv:=fun u=>by dsimp only;rw[eF.symm_apply_apply, ω.symm_apply_apply]
          right_inv:=fun a=>by dsimp only;rw[ω.apply_symm_apply,eF.apply_symm_apply]}
        (fun{u v}=>by
          change eF.symm (eF (ω u))≤eF.symm (eF (ω v))↔u≤v
          rw[eF.symm_apply_apply,eF.symm_apply_apply];exact ω.map_rel_iff),fun u => ?_⟩
      change eF (ω (eventualCoreMap f u)) =eF (ql k π (eF.symm (eF (ω u))))
      rw[(ql k).apply_symm_apply,eF.symm_apply_apply]
      change eF (ω (eventualCoreMap f u))=eF (ω (eventualCoreMap f (ω.symm (ω u))))
      rw[ω.symm_apply_apply]
    have hfrom_iff : ∀ π₁ π₂:mb (Fin k),fromPerm π₁=fromPerm π₂↔zm π₁=zm π₂:=by
      intro π₁ π₂;rw[Subtype.ext_iff]
      exact qa.symm.injective.eq_iff.trans
        ((qq (mkAut π₁) (mkAut π₂)).trans ((hmk_rel π₁ π₂).trans (qap π₁ π₂).symm))
    let invMap:{z:nA m8 // m3 k z}→mc k :=fun u=>zm (Classical.choose (hfrom_surj u))
    have hinv_bij:mC invMap:=by
      refine⟨fun u₁ u₂ h => ?_,fun P => ?_⟩
      · have h1:=Classical.choose_spec (hfrom_surj u₁)
        have h2:=Classical.choose_spec (hfrom_surj u₂);rw[←h1,←h2];exact(hfrom_iff _ _).mpr h
      · obtain⟨π, rfl⟩:=x8 k P;refine⟨fromPerm π, ?_⟩
        exact(hfrom_iff _ _).mp (Classical.choose_spec (hfrom_surj (fromPerm π)))
    exact⟨mP invMap hinv_bij⟩

/-- The planar period threshold `Phi(k) = sum_{p in k.primeFactors} (p ^ (v_p k) - 1)`, equal to
`0` at `k = 1` and to `sum_i (p_i ^ a_i - 1)` for `k = prod_i p_i ^ a_i`. -/
def planarPeriodBound (k : ℕ) : ℕ :=
  k.primeFactors.sum (fun p => p ^ k.factorization p - 1)

/-- Predicate asserting that `k` occurs as the order of the restricted eventual-core automorphism
of some monotone endomorphism of the grid `[n] x [m]`. -/
def IsRealizableGridPeriod (n m k : ℕ) : Prop :=
  ∃ (f : SimplexGrid (n, m) →o SimplexGrid (n, m))
    (σ : EventualCore f ≃o EventualCore f),
    (∀ x : EventualCore f, σ x = eventualCoreMap f x) ∧ orderOf σ.toEquiv = k

private lemma xR : planarPeriodBound 1=0:=by
 simp only[planarPeriodBound,Nat.primeFactors_one,sum_empty]
private lemma xt {M s : ℕ} (hM : 1 ≤ M) (hs : 1 ≤ s) :
  planarPeriodBound (Nat.lcm M s)≤planarPeriodBound M+(s-Nat.gcd M s):=by
 classical
 have hM0:M≠0:=by omega
 have hs0:s≠0:=by omega
 have hL0:Nat.lcm M s≠0:=Nat.lcm_ne_zero hM0 hs0;let L:=Nat.lcm M s;let D:=Nat.gcd M s
 have hD_pos:1≤D:=Nat.gcd_pos_of_pos_left s (by omega)
 have hD_le_s:D≤s:=Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right M s)
 let S:Finset ℕ := L.primeFactors.filter (fun p=>M.factorization p<s.factorization p)
 have hL_fact : ∀ p : ℕ, L.factorization p=max (M.factorization p) (s.factorization p) :=fun p=>by
    change (Nat.lcm M s).factorization p=_;rw[Nat.factorization_lcm hM0 hs0,Finsupp.sup_apply]
 have hD_fact : ∀ p : ℕ, D.factorization p=min (M.factorization p) (s.factorization p) :=fun p=>by
    change (Nat.gcd M s).factorization p=_;rw[Nat.factorization_gcd hM0 hs0,Finsupp.inf_apply]
 have hsub_pf:M.primeFactors⊆L.primeFactors :=Nat.primeFactors_mono (Nat.dvd_lcm_left M s) hL0
 have hsum_diff:planarPeriodBound L ≤
    planarPeriodBound M+S.sum (fun p=>p^s.factorization p-p^M.factorization p):=by
  unfold planarPeriodBound
  have hM_ext:M.primeFactors.sum (fun p=>p^M.factorization p-1) =
     L.primeFactors.sum (fun p=>p^M.factorization p-1) :=
    Finset.sum_subset hsub_pf fun p _ hpM=>by
     rw[Finsupp.notMem_support_iff.mp (by rwa[Nat.support_factorization]),pow_zero];rfl
  change L.primeFactors.sum (fun p=>p^L.factorization p-1)≤_;rw[hM_ext]
  have hS_ext:S.sum (fun p=>p^s.factorization p-p^M.factorization p) =
     L.primeFactors.sum (fun p =>
      if M.factorization p<s.factorization p then
       p^s.factorization p-p^M.factorization p else 0):=by
    dsimp only[S];rw[Finset.sum_filter]
  rw[hS_ext,←sum_add_distrib];refine Finset.sum_le_sum fun p hpL => ?_
  have hp_pos:1≤p:=(Nat.prime_of_mem_primeFactors hpL).one_lt.le;rw[hL_fact p]
  by_cases hlt:M.factorization p<s.factorization p
  · rw[if_pos hlt,max_eq_right (mo hlt)]
    have hpm:1≤p^M.factorization p:=Nat.one_le_pow _ _ hp_pos
    have hps:p^M.factorization p≤p^s.factorization p :=Nat.pow_le_pow_right hp_pos (mo hlt);omega
  · rw[if_neg hlt,max_eq_left (by omega),add_zero]
 let gF:Finset ℕ → ℕ := fun F =>D*F.prod (fun p=>p^(s.factorization p-M.factorization p))
 have htel : ∀ F:Finset ℕ, F⊆S → F.sum (fun p=>p^s.factorization p-p^M.factorization p)+D≤gF F:=by
  intro F
  refine Finset.induction_on F (fun _=>by simp only[gF,sum_empty,prod_empty,
    zero_add,mul_one,le_rfl]) ?_
  intro p G hpG ih hsub;have hpS:p∈S:=hsub (Finset.mem_insert_self p G)
  have hGS:G⊆S:=fun x hx=>hsub (Finset.mem_insert_of_mem hx)
  obtain⟨hpL,hlt⟩:=Finset.mem_filter.mp hpS;have hp_pr:p.Prime:=Nat.prime_of_mem_primeFactors hpL
  have hpow_dvd_D:p^M.factorization p∣D:=by
    have hle_d:M.factorization p≤D.factorization p:=by rw[hD_fact p];omega
    exact dvd_trans (Nat.pow_dvd_pow p hle_d) (Nat.ordProj_dvd D p)
  have hpow_le_gG:p^M.factorization p≤gF G:=by
    have hprod_pos : ∀ H:Finset ℕ, H⊆S →
      0<H.prod (fun q=>q^(s.factorization q-M.factorization q)):=fun H =>
     Finset.induction_on H (fun _=>Nat.zero_lt_one) fun q H' hqH ihH hHS=>by
      rw[prod_insert hqH]
      exact Nat.mul_pos (Nat.pow_pos (Nat.prime_of_mem_primeFactors
       (Finset.mem_filter.mp (hHS (Finset.mem_insert_self q H'))).1).pos)
       (ihH fun z hz=>hHS (Finset.mem_insert_of_mem hz))
    have hgG_pos:0<gF G:=Nat.mul_pos hD_pos (hprod_pos G hGS)
    exact Nat.le_of_dvd hgG_pos (dvd_mul_of_dvd_left hpow_dvd_D _)
  have hg_ins:gF (insert p G)=gF G*p^(s.factorization p-M.factorization p):=by
    simp only[gF,prod_insert hpG,mul_left_comm,mul_comm]
  have hdiff_le:p^s.factorization p-p^M.factorization p ≤
     gF G*(p^(s.factorization p-M.factorization p)-1):=by
    have hmul:p^M.factorization p*(p^(s.factorization p-M.factorization p)-1) =
      p^s.factorization p-p^M.factorization p:=by
     rw[Nat.mul_sub_one,←pow_add,show M.factorization p +
      (s.factorization p-M.factorization p)=s.factorization p by omega]
    rw[←hmul];exact Nat.mul_le_mul_right _ hpow_le_gG
  have hpe_pos:1≤p^(s.factorization p-M.factorization p) :=Nat.one_le_pow _ _ hp_pr.pos
  have hexp:gF G+gF G*(p^(s.factorization p-M.factorization p)-1) =
     gF G*p^(s.factorization p-M.factorization p):=by
    rw[Nat.mul_sub_one,Nat.add_sub_cancel' (Nat.le_mul_of_pos_right _ hpe_pos)]
  rw[sum_insert hpG,hg_ins];have hih:=ih hGS;omega
 have hgS_dvd:gF S∣s:=by
  have hprod_ne:S.prod (fun p=>p^(s.factorization p-M.factorization p))≠0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq=>ne_of_gt (Nat.pow_pos
     (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
  have hgS_ne:gF S≠0:=mul_ne_zero (by omega) hprod_ne
  rw[←Nat.factorization_le_iff_dvd hgS_ne hs0];intro q
  change (D*S.prod (fun p=>p^(s.factorization p-M.factorization p))).factorization q ≤
    s.factorization q
  rw[Nat.factorization_mul (by omega) hprod_ne,Finsupp.add_apply,hD_fact q,
    Nat.factorization_prod fun p hp=>ne_of_gt (Nat.pow_pos
     (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)]
  rw[Finset.sum_apply']
  by_cases hqS:q∈S
  · rw[Finset.sum_eq_single q
     (fun p hp hpq=>by
      have hp_pr:=Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw[hp_pr.factorization_pow,Finsupp.single_eq_of_ne (Ne.symm hpq)])
     (fun h=>absurd hqS h)]
    have hq_pr:=Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
    have hlt:=(Finset.mem_filter.mp hqS).2;rw[hq_pr.factorization_pow,Finsupp.single_eq_same]
    omega
  · have hz:S.sum (fun p =>(p^(s.factorization p-M.factorization p)).factorization q)=0 :=
     Finset.sum_eq_zero fun p hp=>by
      have hp_pr:=Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpq:q≠p:=fun h=>hqS (h▸hp);rw[hp_pr.factorization_pow,Finsupp.single_eq_of_ne hpq]
    rw[hz,add_zero];exact min_le_right _ _
 have hgS_le:gF S≤s:=Nat.le_of_dvd (by omega) hgS_dvd
 have hSt:=htel S (Finset.Subset.refl S)
 exact mj hsum_diff (by omega)
private lemma qaS {a s t : ℕ} (hs : 1 ≤ s) (hdvd : Nat.gcd a s ∣ t) :
  ∃ μ : ℕ, s ∣ μ * a+(s-t%s):=by
 let g:=Nat.gcd a s
 rcases hdvd with ⟨q,hqt⟩
 have hbez:(g : ℤ)=(a : ℤ)*Nat.gcdA a s+(s : ℤ)*Nat.gcdB a s :=Nat.gcd_eq_gcd_ab a s
 let m0 : ℤ := ((q : ℤ)*Nat.gcdA a s)%(s : ℤ)
 have hsZ:(0 : ℤ)<(s : ℤ):=by omega
 have hm0_nn:0≤m0:=Int.emod_nonneg _ (ne_of_gt hsZ);let μ : ℕ := m0.toNat
 have hμZ:(μ : ℤ)=m0:=Int.toNat_of_nonneg hm0_nn;refine⟨μ, ?_⟩;rw[←Int.natCast_dvd_natCast]
 have hmod_lt:t%s<s:=Nat.mod_lt t (by omega)
 have hcast:((μ * a+(s-t%s) : ℕ) : ℤ) =
   (μ : ℤ)*(a : ℤ)+((s : ℤ)-((t%s : ℕ) : ℤ)):=by omega
 rw[hcast,hμZ]
 have h1:(s : ℤ)∣(m0-(q : ℤ)*Nat.gcdA a s)*(a : ℤ) :=
  dvd_mul_of_dvd_left ⟨-((q : ℤ)*Nat.gcdA a s/(s : ℤ)),by
   have hdm:(s : ℤ)*(((q : ℤ)*Nat.gcdA a s)/(s : ℤ))+m0 =
     (q : ℤ)*Nat.gcdA a s:=Int.mul_ediv_add_emod _ _
   let dv : ℤ := (q : ℤ)*Nat.gcdA a s/(s : ℤ);change m0-(q : ℤ)*Nat.gcdA a s=(s : ℤ) * -dv
   have hmul:(s : ℤ) * -dv = -((s : ℤ)*dv):=mul_neg (s : ℤ) dv
   change (s : ℤ)*dv+m0=(q : ℤ)*Nat.gcdA a s at hdm
   rw[hmul];omega⟩ _
 have h2:(q : ℤ)*Nat.gcdA a s*(a : ℤ)=(t : ℤ)-(s : ℤ)*((q : ℤ)*Nat.gcdB a s):=by
  have hmul:=mT (fun z : ℤ => (q : ℤ)*z) hbez
  have htZ:(t : ℤ)=(q : ℤ)*(g : ℤ):=by rw[mul_comm];exact_mod_cast hqt
  rw[htZ,hmul,mul_add]
  have ha1:(q : ℤ)*((a : ℤ)*Nat.gcdA a s)=(q : ℤ)*Nat.gcdA a s*(a : ℤ):=by
   rw[mul_assoc,mul_comm (a : ℤ),←mul_assoc]
  have hb1:(q : ℤ)*((s : ℤ)*Nat.gcdB a s)=(s : ℤ)*((q : ℤ)*Nat.gcdB a s):=by
   rw[←mul_assoc,mul_comm (q : ℤ) (s : ℤ),mul_assoc]
  rw[ha1,hb1,add_sub_cancel_right]
 have h3:(s : ℤ)∣(t : ℤ)-((t%s : ℕ) : ℤ) :=
  ⟨(t/s : ℕ),by
   have:=Nat.div_add_mod t s
   have hZ:(s : ℤ)*(t/s : ℕ)+(t%s : ℕ)=(t : ℤ):=by exact_mod_cast this
   omega⟩
 have h4:(s : ℤ)∣(q : ℤ)*Nat.gcdA a s*(a : ℤ)+((s : ℤ)-((t%s : ℕ) : ℤ)):=by
  rw[h2]
  have heq:(t : ℤ)-(s : ℤ)*((q : ℤ)*Nat.gcdB a s)+((s : ℤ)-((t%s : ℕ) : ℤ)) =
    ((t : ℤ)-((t%s : ℕ) : ℤ))+((s : ℤ)-(s : ℤ)*((q : ℤ)*Nat.gcdB a s)):=by
   omega
  rw[heq];exact dvd_add h3 (dvd_sub (dvd_refl _) (dvd_mul_right _ _))
 have htot:=dvd_add h1 h4
 have hsimp:(m0-(q : ℤ)*Nat.gcdA a s)*(a : ℤ) +
   ((q : ℤ)*Nat.gcdA a s*(a : ℤ)+((s : ℤ)-((t%s : ℕ) : ℤ))) =
   m0*(a : ℤ)+((s : ℤ)-((t%s : ℕ) : ℤ)):=by
  rw[sub_mul,←add_assoc,sub_add_cancel]
 rwa[hsimp] at htot
private lemma qac {K : Type*} [mf K] (σ : K ≃o K) : ∀ t : ℕ, StrictMono (σ.toEquiv^t)
 | 0=>fun _ _ h=>h
 | t+1=>fun _ _ h=>by
  rw[pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply];exact σ.strictMono (qac σ t h)
private lemma xE {K : Type*} [mf K] (σ : K ≃o K) : ∀ t : ℕ, StrictMono ((σ.toEquiv^t).symm)
 | 0=>fun _ _ h=>h
 | t+1=>fun _ _ h=>by
  have heq : ∀ x,(σ.toEquiv^(t+1)).symm x=(σ.toEquiv^t).symm (σ.symm x) :=fun x=>by
   apply (σ.toEquiv^(t+1)).injective
   rw[Equiv.apply_symm_apply,pow_succ',Equiv.Perm.mul_apply,
    Equiv.apply_symm_apply];exact(σ.apply_symm_apply x).symm
  rw[heq,heq];exact xE σ t (σ.symm.strictMono h)
private lemma zR {K : Type*} [mf K] [Finite K] [mh K] (σ : K ≃o K) {n m : ℕ} (ι : K ↪o m6 (n, m)) :
  1≤orderOf σ.toEquiv∧planarPeriodBound (orderOf σ.toEquiv)≤n:=by
 classical
 cases nonempty_fintype K
 let π : mb K := σ.toEquiv;have hπ_sm : ∀ t : ℕ, StrictMono (π ^ t):=qac σ
 have hπ_ism : ∀ t : ℕ, StrictMono (π ^ t).symm:=xE σ
 have hk_pos:0<orderOf π := IsOfFinOrder.orderOf_pos (isOfFinOrder_of_finite π);refine⟨hk_pos, ?_⟩
 let perEx : ∀ x:K, ∃ s : ℕ, 1≤s∧(π ^ s) x=x :=
  fun x=>⟨orderOf π, hk_pos,by rw[pow_orderOf_eq_one];rfl⟩
 let per:K → ℕ := fun x=>Nat.find (perEx x)
 have hper_pos : ∀ x:K,1≤per x:=fun x=>(Nat.find_spec (perEx x)).1
 have hper_fix : ∀ x:K,(π ^ per x) x=x:=fun x=>(Nat.find_spec (perEx x)).2
 have hper_dvd : ∀(x:K) (t : ℕ),(π ^ t) x=x↔per x∣t:=by
  intro x t;constructor
  · intro ht
    have hrem:(π ^ (t%per x)) x=x:=by
      have hdiv:t=per x*(t/per x)+t%per x:=(Nat.div_add_mod t (per x)).symm
      have hfix_mul : ∀ c : ℕ, (π ^ (per x*c)) x=x:=fun c=>by
        induction c with
        | zero=>rfl
        | succ c' ih =>
          rw[Nat.mul_succ,pow_add];change (π ^ (per x*c')) ((π ^ per x) x)=x;rw[hper_fix,ih]
      conv_lhs at ht=>rw[hdiv,add_comm,pow_add]
      change (π ^ (t%per x)) ((π ^ (per x*(t/per x))) x)=x at ht;rwa[hfix_mul] at ht
    by_cases h0:t%per x=0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact absurd ⟨mq h0,hrem⟩ (Nat.find_min (perEx x) (Nat.mod_lt t (hper_pos x)))
  · rintro⟨c,rfl⟩
    induction c with
    | zero=>rfl
    | succ c' ih =>
      rw[Nat.mul_succ,pow_add];change (π ^ (per x*c')) ((π ^ per x) x)=x;rw[hper_fix,ih]
 have hpow_mod : ∀(x:K) (t : ℕ),(π ^ t) x=(π ^ (t%per x)) x:=by
  intro x t
  conv_lhs=>rw[(Nat.div_add_mod t (per x)).symm,add_comm,pow_add]
  change (π ^ (t%per x)) ((π ^ (per x*(t/per x))) x)=_;rw[(hper_dvd x _).mpr (dvd_mul_right _ _)]
 have hpow_eq_iff : ∀(x:K) (t₁ t₂ : ℕ),(π ^ t₁) x=(π ^ t₂) x↔t₁%per x=t₂%per x:=by
  intro x t₁ t₂;rw[hpow_mod x t₁,hpow_mod x t₂];constructor
  · intro heq
    have hord_case : ∀ a b : ℕ, a<per x→b<per x→a≤b →
        (π ^ a) x=(π ^ b) x→a=b:=fun a b _ hb hle hab=>by
      have hsub:(π ^ (b-a)) x=x:=(π ^ a).injective (by
        rw[←Equiv.Perm.mul_apply,←pow_add,Nat.add_sub_cancel' hle];exact hab.symm)
      have h0:=Nat.eq_zero_of_dvd_of_lt ((hper_dvd x _).mp hsub) (by omega)
      omega
    rcases le_total (t₁%per x) (t₂%per x) with hle | hle
    · exact hord_case _ _ (Nat.mod_lt _ (hper_pos x)) (Nat.mod_lt _ (hper_pos x)) hle heq
    · exact(hord_case _ _ (Nat.mod_lt _ (hper_pos x)) (Nat.mod_lt _ (hper_pos x))
        hle heq.symm).symm
  · intro h;rw[h]
 let sameOrb:K→K→Prop:=fun x y => ∃ t : ℕ, (π ^ t) x=y
 have horb_refl : ∀ x,sameOrb x x:=fun x=>⟨0,rfl⟩
 have horb_symm : ∀{x y},sameOrb x y→sameOrb y x:=by
  rintro x y ⟨t,rfl⟩;refine⟨per x-t%per x, ?_⟩
  rw[hpow_mod x t,←Equiv.Perm.mul_apply,←pow_add,
    Nat.sub_add_cancel (mo (Nat.mod_lt t (hper_pos x))),hper_fix]
 have horb_trans : ∀{x y z},sameOrb x y→sameOrb y z→sameOrb x z:=by
  rintro x y z ⟨t₁,rfl⟩ ⟨t₂,rfl⟩
  exact⟨t₂+t₁,by rw[pow_add,Equiv.Perm.mul_apply]⟩
 have hper_orb : ∀{x y},sameOrb x y→per x=per y:=by
  rintro x y ⟨t,rfl⟩;apply Nat.dvd_antisymm
  · rw[←hper_dvd];apply (π ^ t).injective
    rw[←Equiv.Perm.mul_apply,←pow_add,add_comm,pow_add,Equiv.Perm.mul_apply,hper_fix]
  · rw[←hper_dvd,←Equiv.Perm.mul_apply,←pow_add,add_comm,pow_add,Equiv.Perm.mul_apply,hper_fix]
 have horb_anti : ∀{x y:K},sameOrb x y→x≤y→x=y:=by
  rintro x y ⟨t,rfl⟩ hle
  by_contra hne
  have hlt:x<(π ^ t) x:=ml hle hne
  have hheight_eq : ∀(m : ℕ) (z:K),zo ((π ^ m) z)=zo z:=by
    intro m z;apply mS
    · have:=zB (hπ_ism m) ((π ^ m) z)
      rwa[(π ^ m).symm_apply_apply] at this
    · exact zB (hπ_sm m) z
  exact ne_of_lt (xg hlt) (hheight_eq t x).symm
 let OrbQ:=Quot sameOrb
 let orbLt:OrbQ→OrbQ→Prop:=fun A B => ∃ x y:K,Quot.mk sameOrb x=A∧Quot.mk sameOrb y=B∧x<y
 have horb_eq : ∀ x y:K,Quot.mk sameOrb x=Quot.mk sameOrb y↔sameOrb x y:=by
  refine fun x y=>⟨?_,mt⟩
  let s:Setoid K:=⟨sameOrb,horb_refl,horb_symm,horb_trans⟩;exact @Quotient.exact K s x y
 have horbLt_irrefl : ∀ A:OrbQ, ¬orbLt A A:=by
  rintro A ⟨x,y,rfl,hy,hxy⟩;exact ne_of_lt hxy (horb_anti ((horb_eq x y).mp hy.symm) (mo hxy))
 have horbLt_trans : ∀{A B C:OrbQ},orbLt A B → orbLt B C → orbLt A C:=by
  rintro _ _ _ ⟨x,y,rfl,hB,hxy⟩ ⟨y',z,hB',rfl,hy'z⟩
  obtain⟨t,rfl⟩:=(horb_eq y y').mp (hB.trans hB'.symm)
  exact⟨(π ^ t) x,z,(mt ⟨t,rfl⟩).symm,rfl,lt_trans (hπ_sm t hxy) hy'z⟩
 let ftQ:mi OrbQ:=@Fintype.ofSurjective K OrbQ _ _ (Quot.mk sameOrb) ms
 have htopo : ∀(S:Finset OrbQ),
    ∃ L:List OrbQ,L.Nodup∧(∀ A,A∈L↔A∈S) ∧
      ∀(i j:Fin L.length),orbLt (L.get i) (L.get j)→i.1<j.1:=by
  intro S
  induction hn:S.card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    by_cases hne:S.Nonempty
    · have hmin_ex : ∃ A∈S, ∀ B∈S, ¬orbLt B A:=by
        by_contra hno;push Not at hno
        obtain⟨A₀,hA₀⟩:=hne
        let next:{A:OrbQ // A∈S}→{A:OrbQ // A∈S}:=fun u =>
          ⟨Classical.choose (hno u.1 u.2),(Classical.choose_spec (hno u.1 u.2)).1⟩
        have hnext : ∀ u,orbLt (next u).1 u.1 :=fun u=>(Classical.choose_spec (hno u.1 u.2)).2
        let seq:Fin (c+1)→{A:OrbQ // A∈S} :=fun i=>(next^[i.1]) ⟨A₀,hA₀⟩
        have hni : ¬mD seq:=fun hi =>
          absurd (Fintype.card_le_of_injective seq hi)
           (by rw[Fintype.card_coe,mL,hn];omega)
        have hpair : ∃ i j:Fin (c+1),i.1<j.1∧seq i=seq j:=by
          by_contra hp;apply hni;intro i j hij
          rcases lt_trichotomy i.1 j.1 with h | h | h
          · exact absurd ⟨i,j,h,hij⟩ hp
          · exact me h
          · exact absurd ⟨j,i,h,hij.symm⟩ hp
        rcases hpair with ⟨i,j,hij,heq⟩
        have hchain : ∀ d : ℕ, 1≤d → ∀ u,orbLt ((next^[d]) u).1 u.1:=by
          intro d hd
          induction d with
          | zero=>omega
          | succ d' ihd =>
           intro u
           cases d' with
           | zero=>exact hnext u
           | succ d'' =>
             rw[mA next (d''+1) u];exact horbLt_trans (hnext _) (ihd (Nat.succ_pos _) u)
        have hlt_loop:orbLt (seq j).1 (seq i).1:=by
          change orbLt ((next^[j.1]) ⟨A₀,hA₀⟩).1 ((next^[i.1]) ⟨A₀,hA₀⟩).1
          rw[show j.1=(j.1-i.1)+i.1 by omega,md]
          exact hchain (j.1-i.1) (by omega) _
        rw[←heq] at hlt_loop;exact horbLt_irrefl _ hlt_loop
      rcases hmin_ex with ⟨A,hAS,hAmin⟩
      have hcd:(S.erase A).card=c-1:=by rw[card_erase_of_mem hAS,hn]
      obtain⟨L',hnd',hmem',hord'⟩:=ih (c-1)
        (by have:=Finset.card_pos.mpr hne;omega) (S.erase A) hcd
      have hAnot:A ∉ L':=fun h=>(mem_erase.mp ((hmem' A).mp h)).1 rfl
      refine⟨A :: L',List.nodup_cons.mpr ⟨hAnot,hnd'⟩,fun B => ?_,fun i j hij => ?_⟩
      · rw[List.mem_cons,hmem',mem_erase]
        exact⟨fun h=>h.elim (fun h=>h▸hAS) And.right,
          fun h=>if hBA:B=A then Or.inl hBA else Or.inr ⟨hBA,h⟩⟩
      · rcases i with ⟨_ | i',hi⟩ <;> rcases j with ⟨_ | j',hj⟩
        · exact absurd hij (horbLt_irrefl _)
        · exact Nat.zero_lt_succ j'
        · exact absurd hij (hAmin _ (Finset.erase_subset A S
           ((hmem' _).mp (List.get_mem L' ⟨i',Nat.lt_of_succ_lt_succ hi⟩))))
        · exact Nat.succ_lt_succ (hord' ⟨i',Nat.lt_of_succ_lt_succ hi⟩
           ⟨j',Nat.lt_of_succ_lt_succ hj⟩ hij)
    · rw[Finset.not_nonempty_iff_eq_empty] at hne;subst hne
      exact⟨[],List.nodup_nil,fun _=>Iff.rfl,fun i=>Fin.elim0 i⟩
 obtain⟨L,hL_nd,hL_mem,hL_ord⟩:=htopo (@Finset.univ OrbQ ftQ)
 have hL_pos:1≤L.length:=by
  obtain⟨x₀⟩ := ‹mh K›;have hm:Quot.mk sameOrb x₀∈L:=(hL_mem _).mpr (@Finset.mem_univ OrbQ ftQ _)
  exact List.length_pos_of_mem hm
 let rep:Fin L.length→K:=fun i=>Classical.choose (ms (L.get i))
 have hrep : ∀ i:Fin L.length,Quot.mk sameOrb (rep i)=L.get i :=
  fun i=>Classical.choose_spec (ms (L.get i))
 let prefProj : ℕ → Finset (Fin (n+1)):=fun ℓ =>
  (univ.filter (fun x:K => ∃ i:Fin L.length,i.1 < ℓ ∧ sameOrb (rep i) x)).image (fun x=>(ι x).1)
 let prefLcm : ℕ → ℕ := fun ℓ =>
  (univ.filter (fun i:Fin L.length=>i.1 < ℓ)).lcm (fun i=>per (rep i))
 have hprefLcm_pos : ∀ ℓ : ℕ, 1≤prefLcm ℓ := fun ℓ => by
  by_contra h0
  have hz:prefLcm ℓ = 0:=by omega
  rw[Finset.lcm_eq_zero_iff] at hz
  rcases hz with ⟨i,_,hi⟩
  have:=hper_pos (rep i);omega
 have hind : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L.length → 1+planarPeriodBound (prefLcm ℓ)≤(prefProj ℓ).card:=by
  intro ℓ h1 hle
  induction ℓ with
  | zero=>omega
  | succ t iht =>
    let idx:Fin L.length:=⟨t,hle⟩;let xℓ : K:=rep idx;let s : ℕ := per xℓ
    have hs_pos:1≤s:=hper_pos xℓ
    have hlcm_succ:prefLcm (t+1)=Nat.lcm (prefLcm t) s:=by
      have hfilt:univ.filter (fun i:Fin L.length=>i.1<t+1) =
          insert idx (univ.filter (fun i:Fin L.length=>i.1<t)):=by
        ext i;simp only[mF,mI,true_and,mG]
        exact⟨fun h=>if he:i.1=t then Or.inl (me he) else Or.inr (by omega),
          fun h=>h.elim (fun he=>by rw[he];exact Nat.lt_succ_self t) (fun h=>by omega)⟩
      change (univ.filter (fun i:Fin L.length=>i.1<t+1)).lcm _=_;rw[hfilt,Finset.lcm_insert]
      exact Nat.lcm_comm s (prefLcm t)
    have horb_proj_inj : ∀ a b:Fin s,(ι ((π ^ a.1) xℓ)).1=(ι ((π ^ b.1) xℓ)).1→a=b:=by
      intro a b heq
      have hcomp:(π ^ a.1) xℓ ≤ (π ^ b.1) xℓ ∨ (π ^ b.1) xℓ ≤ (π ^ a.1) xℓ :=
        (le_total (ι ((π ^ a.1) xℓ)).2 (ι ((π ^ b.1) xℓ)).2).imp
          (fun h => ι.map_rel_iff.mp ⟨le_of_eq heq,h⟩)
          (fun h => ι.map_rel_iff.mp ⟨le_of_eq heq.symm,h⟩)
      have hsame:(π ^ a.1) xℓ = (π ^ b.1) xℓ := hcomp.elim
        (fun h=>horb_anti (horb_trans (horb_symm ⟨a.1,rfl⟩) ⟨b.1,rfl⟩) h)
        (fun h=>(horb_anti (horb_trans (horb_symm ⟨b.1,rfl⟩) ⟨a.1,rfl⟩) h).symm)
      have hmod:=(hpow_eq_iff xℓ a.1 b.1).mp hsame
      rw[Nat.mod_eq_of_lt a.2,Nat.mod_eq_of_lt b.2] at hmod;exact me hmod
    cases t with
    | zero =>
      have hlcm0:prefLcm 0=1:=by
        have hem:univ.filter (fun i:Fin L.length=>i.1<0) = ∅ :=
          filter_false_of_mem fun _ _=>by omega
        change (univ.filter (fun i:Fin L.length=>i.1<0)).lcm _=1;rw[hem,Finset.lcm_empty]
      rw[hlcm_succ,hlcm0,Nat.lcm_one_left];have hstep:=xt (le_rfl:1≤1) hs_pos
      rw[Nat.lcm_one_left,Nat.gcd_one_left,xR,zero_add] at hstep
      have hsub:(univ.image (fun a:Fin s=>(ι ((π ^ a.1) xℓ)).1)) ⊆
          prefProj 1:=fun c hc=>by
        rcases Finset.mem_image.mp hc with ⟨a,_,rfl⟩
        exact Finset.mem_image.mpr ⟨(π ^ a.1) xℓ,
          Finset.mem_filter.mpr ⟨mI _,idx,Nat.zero_lt_one,⟨a.1,rfl⟩⟩,rfl⟩
      have hcard_im:(univ.image (fun a:Fin s=>(ι ((π ^ a.1) xℓ)).1)).card=s:=by
        rw[card_image_of_injective _ horb_proj_inj,Finset.card_fin]
      have hle_c:=Finset.card_le_card hsub;rw[hcard_im] at hle_c
      refine mj (Nat.add_le_add_left hstep 1) ?_
      rw[Nat.add_sub_cancel' hs_pos];exact hle_c
    | succ t' =>
      let M:=prefLcm (t'+1);have hM_pos:1≤M:=hprefLcm_pos (t'+1);let D:=Nat.gcd M s
      have hD_pos:1≤D:=Nat.gcd_pos_of_pos_left s (by omega)
      have hD_dvd_s:D∣s:=Nat.gcd_dvd_right M s
      let hit:Finset (Fin s) :=univ.filter (fun a:Fin s=>(ι ((π ^ a.1) xℓ)).1∈prefProj (t'+1))
      have hcoset_inj:mD (fun a:{a:Fin s // a∈hit} =>(⟨a.1.1%D,Nat.mod_lt _ hD_pos⟩:Fin D)):=by
        rintro⟨a₁,ha₁⟩ ⟨a₂,ha₂⟩ hrem;apply mQ
        by_contra hne
        have hrem':a₁.1%D=a₂.1%D:=mT Fin.val hrem
        have h12_ne:(ι ((π ^ a₁.1) xℓ)).1≠(ι ((π ^ a₂.1) xℓ)).1 :=
          fun h=>hne (horb_proj_inj a₁ a₂ h)
        have hkill : ∀ b₁ b₂:Fin s,b₁∈hit→b₂∈hit → b₁.1%D=b₂.1%D →
           (ι ((π ^ b₁.1) xℓ)).1<(ι ((π ^ b₂.1) xℓ)).1→False:=by
          intro b₁ b₂ _ hb₂ hrm hlt1;have hmem2:=(Finset.mem_filter.mp hb₂).2
          rcases Finset.mem_image.mp hmem2 with ⟨u,huF,hu1⟩
          obtain⟨i,hi_lt,hiu⟩:=(Finset.mem_filter.mp huF).2
          have hne_orb : ¬sameOrb u ((π ^ b₂.1) xℓ):=fun hso=>by
           have hq:L.get i=L.get idx:=by
             rw[←hrep i,←hrep idx,horb_eq]
             exact horb_trans hiu (horb_trans hso (horb_symm ⟨b₂.1,rfl⟩))
           have hij:i=idx:=(List.nodup_iff_injective_get.mp hL_nd) hq
           have:i.1=t'+1:=mT Fin.val hij
           omega
          have hu_lt:u<(π ^ b₂.1) xℓ := by
           rcases le_total (ι u).2 (ι ((π ^ b₂.1) xℓ)).2 with h2 | h2
           · have hle_uv:u≤(π ^ b₂.1) xℓ := ι.map_rel_iff.mp ⟨le_of_eq hu1,h2⟩
             exact ml hle_uv fun he=>hne_orb (he▸horb_refl u)
           · have hle_vu:(π ^ b₂.1) xℓ ≤ u := ι.map_rel_iff.mp ⟨le_of_eq hu1.symm,h2⟩
             have hlt_vu:=ml hle_vu fun he=>hne_orb (he▸horb_refl u)
             have hord:=hL_ord idx i ⟨(π ^ b₂.1) xℓ, u,(hrep idx)▸(mt ⟨b₂.1,rfl⟩).symm,
               (hrep i)▸(mt hiu).symm,hlt_vu⟩
             change t'+1 < i.1 at hord;omega
          let sh : ℕ := b₁.1+s-b₂.1
          have hD_sh:D∣sh:=by
           obtain⟨q,hqs⟩:=hD_dvd_s
           have hd1:b₁.1=D*(b₁.1/D)+b₁.1%D:=(Nat.div_add_mod b₁.1 D).symm
           have hd2:b₂.1=D*(b₂.1/D)+b₂.1%D:=(Nat.div_add_mod b₂.1 D).symm
           have hb2_lt:b₂.1<s:=b₂.2
           have hq_ge:b₂.1/D≤b₁.1/D+q:=by
             by_contra hgt
             have:D*(b₁.1/D+q+1)≤D*(b₂.1/D) :=
               Nat.mul_le_mul_left D (by omega)
             have hmul:D*(b₁.1/D+q+1)=D*(b₁.1/D)+s+D:=by
               rw[Nat.mul_add,Nat.mul_add,mul_one,←hqs]
             omega
           refine⟨b₁.1/D+q-b₂.1/D, ?_⟩
           dsimp only[sh];rw[Nat.mul_sub_left_distrib,Nat.mul_add,←hqs];omega
          have hperu_dvd_M:per u∣M:=by
           rw[←hper_orb hiu];exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨mI _,hi_lt⟩)
          have hgcd_dvd:Nat.gcd (per u) s∣sh :=
           dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hperu_dvd_M)
             (Nat.gcd_dvd_right _ _)) hD_sh
          obtain⟨μ, hμ⟩:=qaS hs_pos hgcd_dvd
          have hfix_u:(π ^ (μ * per u)) u=u:=(hper_dvd u _).mpr (dvd_mul_left _ _)
          have hmap_v:(π ^ (μ * per u)) ((π ^ b₂.1) xℓ)=(π ^ b₁.1) xℓ := by
           rw[←Equiv.Perm.mul_apply,←pow_add];rw[hpow_eq_iff]
           rcases hμ with ⟨c,hc⟩
           have hmod_sh:(μ * per u+(s-sh%s))%s=0:=by rw[hc,Nat.mul_mod_right]
           have hlt_sh:sh%s<s:=Nat.mod_lt sh hs_pos
           have hmu_eq:(μ * per u)%s=sh%s:=by
             have hm0:=Nat.add_mod (μ * per u) (s-sh%s) s;rw[hmod_sh] at hm0
             by_cases hz:sh%s=0
             · rw[hz,Nat.sub_zero,Nat.mod_self,add_zero,Nat.mod_mod] at hm0
               exact hm0.symm.trans hz.symm
             · have hpos_sh:0<sh%s:=mq hz
               rw[Nat.mod_eq_of_lt (show s-sh%s<s by omega)] at hm0
               have hlt_m:(μ * per u)%s<s:=Nat.mod_lt _ hs_pos
               have hsum_pos:0<(μ * per u)%s+(s-sh%s):=by omega
               have hsum_lt:(μ * per u)%s+(s-sh%s)<2*s:=by omega
               have hsum_eq:(μ * per u)%s+(s-sh%s)=s:=by
                obtain⟨k,hk⟩:=Nat.dvd_of_mod_eq_zero hm0.symm
                have hk1:k=1:=by
                 rcases k with _ | _ | k'
                 · rw[mul_zero] at hk;omega
                 · rfl
                 · have:2*s≤s*(k'+2):=by
                    rw[mul_comm 2 s];exact Nat.mul_le_mul_left s (by omega)
                   rw[←hk] at this;omega
                rw[hk1,mul_one] at hk;exact hk
               exact Nat.add_right_cancel (hsum_eq.trans (Nat.add_sub_of_le (mo hlt_sh)).symm)
           rw[Nat.add_mod,hmu_eq,←Nat.add_mod]
           have hsh_add:sh+b₂.1=b₁.1+s :=
             @Nat.sub_add_cancel (b₁.1+s) b₂.1 (mj (mo b₂.2) (Nat.le_add_left s b₁.1))
           rw[hsh_add,Nat.add_mod_right,Nat.mod_eq_of_lt b₁.2]
          have hu_lt1:u<(π ^ b₁.1) xℓ := by
           have:=hπ_sm (μ * per u) hu_lt
           rwa[hfix_u,hmap_v] at this
          have hle1:(ι u).1≤(ι ((π ^ b₁.1) xℓ)).1:=(ι.monotone (mo hu_lt1)).1;rw[hu1] at hle1
          exact not_le_of_gt hlt1 hle1
        rcases lt_or_gt_of_ne h12_ne with hlt | hgt
        · exact hkill a₁ a₂ ha₁ ha₂ hrem' hlt
        · exact hkill a₂ a₁ ha₂ ha₁ hrem'.symm hgt
      have hhit_le:hit.card≤D:=by
        have:=Fintype.card_le_of_injective _ hcoset_inj
        rwa[Fintype.card_coe,mL] at this
      let fresh:Finset (Fin (n+1)) :=(univ \ hit).image (fun a:Fin s=>(ι ((π ^ a.1) xℓ)).1)
      have hfresh_card:fresh.card=s-hit.card:=by
        rw[card_image_of_injective _ horb_proj_inj,
          Finset.card_sdiff_of_subset (Finset.subset_univ hit),
          card_univ,mL]
      have hdisj:Disjoint (prefProj (t'+1)) fresh:=by
        rw[Finset.disjoint_left];intro c hc hfr
        rcases Finset.mem_image.mp hfr with ⟨a,ha,rfl⟩
        exact(Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨mI _,hc⟩)
      have hsub_u:prefProj (t'+1) ∪ fresh⊆prefProj (t'+1+1):=by
        intro c hc
        rcases Finset.mem_union.mp hc with h1' | h2'
        · rcases Finset.mem_image.mp h1' with ⟨u,hu,rfl⟩
          obtain⟨i,hi,hiu⟩:=(Finset.mem_filter.mp hu).2
          exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
           ⟨mI _,i,by omega,hiu⟩,rfl⟩
        · rcases Finset.mem_image.mp h2' with ⟨a,_,rfl⟩
          exact Finset.mem_image.mpr ⟨(π ^ a.1) xℓ, Finset.mem_filter.mpr
           ⟨mI _,idx,Nat.lt_succ_self _,⟨a.1,rfl⟩⟩,rfl⟩
      have hcu:=Finset.card_le_card hsub_u
      rw[Finset.card_union_of_disjoint hdisj,hfresh_card] at hcu
      have hprev:=iht (Nat.succ_pos t') (by omega)
      have hstep:=xt hM_pos hs_pos;have hD_le_s:D≤s:=Nat.le_of_dvd hs_pos hD_dvd_s;rw[hlcm_succ]
      refine mj (Nat.add_le_add_left hstep 1) ?_
      have h1:1+(planarPeriodBound M+(s-D)) =
          (1+planarPeriodBound M)+(s-D):=by rw[add_assoc]
      rw[h1];exact mj (Nat.add_le_add hprev (Nat.sub_le_sub_left hhit_le s)) hcu
 have hfull_lcm:prefLcm L.length=orderOf π := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ => ?_
    rw[←hper_dvd,pow_orderOf_eq_one];rfl
  · refine orderOf_dvd_of_pow_eq_one ?_
    ext x
    change (π ^ prefLcm L.length) x=x;rw[hper_dvd]
    have hm:Quot.mk sameOrb x∈L:=(hL_mem _).mpr (@Finset.mem_univ OrbQ ftQ _)
    obtain⟨i,hi⟩:=List.mem_iff_get.mp hm
    have hso:sameOrb (rep i) x:=(horb_eq _ _).mp ((hrep i).trans hi);rw[←hper_orb hso]
    exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨mI _,i.2⟩)
 have htop:=hind L.length hL_pos le_rfl;rw[hfull_lcm] at htop
 have hcard_le:(prefProj L.length).card≤n+1 :=le_trans (mU _) (le_of_eq (mL (n+1)))
 have htot:1+planarPeriodBound (orderOf π)≤1+n:=by rw[Nat.add_comm 1 n];exact mj htop hcard_le
 exact Nat.le_of_add_le_add_left htot
private lemma xH {n m k : ℕ} (hk : 1 ≤ k)
    (hbound : planarPeriodBound k ≤ min n m) : IsRealizableGridPeriod n m k:=by
  classical
  have hn:planarPeriodBound k≤n:=mj hbound (min_le_left n m)
  have hm:planarPeriodBound k≤m:=mj hbound (min_le_right n m)
  let ps:List ℕ := k.primeFactors.toList;have hps_nd:ps.Nodup:=Finset.nodup_toList _
  have hps_mem : ∀ p,p∈ps↔p∈k.primeFactors:=fun _=>Finset.mem_toList
  let q:Fin ps.length → ℕ := fun i=>(ps.get i)^k.factorization (ps.get i)
  have hq_ge2 : ∀ i:Fin ps.length,2≤q i:=fun i=>by
    obtain⟨hp,hdvd,hk0⟩:=Nat.mem_primeFactors.mp ((hps_mem _).mp (List.get_mem ps i))
    have hfp:1≤k.factorization (ps.get i):=Nat.Prime.factorization_pos_of_dvd hp hk0 hdvd
    exact mj hp.two_le (Nat.le_self_pow (by omega) _)
  let pref : ℕ → ℕ := fun r =>(univ.filter (fun i:Fin ps.length=>i.1<r)).sum (fun i=>q i-1)
  have hpref_step : ∀ i:Fin ps.length,pref (i.1+1)=pref i.1+(q i-1):=fun i=>by
    have hf:univ.filter (fun j:Fin ps.length=>j.1 < i.1+1) =
        insert i (univ.filter (fun j:Fin ps.length=>j.1 < i.1)):=by
      ext j;simp only[mF,mI,true_and,mG]
      exact⟨fun h=>if he:j.1=i.1 then Or.inl (me he) else Or.inr (by omega),
        fun h=>h.elim (fun he=>by rw[he];exact Nat.lt_succ_self _) (fun h=>by omega)⟩
    have hni:i ∉ univ.filter (fun j:Fin ps.length=>j.1 < i.1):=by
      simp only[mF,mI,true_and,lt_irrefl,not_false_eq_true]
    dsimp only[pref];rw[hf,sum_insert hni,add_comm]
  have hpref_mono : ∀{a b : ℕ},a≤b→b≤ps.length→pref a≤pref b:=by
    intro a b hab hbl
    induction b with
    | zero =>
      have ha:a=0:=by omega
      subst ha;exact le_rfl
    | succ b' ih =>
      by_cases he:a=b'+1
      · subst he;exact le_rfl
      · rw[hpref_step ⟨b',hbl⟩]
        exact mj (ih (by omega) (by omega)) (Nat.le_add_right _ _)
  have hpref_strict : ∀{a b : ℕ},a<b→b≤ps.length→pref a<pref b:=by
    intro a b hab hbl;have ha_lt:a<ps.length:=lt_of_lt_of_le hab hbl
    have h1:pref (a+1)≤pref b:=hpref_mono (Nat.succ_le_of_lt hab) hbl
    have hst:pref (a+1)=pref a+(q ⟨a,ha_lt⟩-1):=hpref_step ⟨a,ha_lt⟩
    have h2:2≤q ⟨a,ha_lt⟩:=hq_ge2 ⟨a,ha_lt⟩;omega
  have hpref_top:pref ps.length=planarPeriodBound k:=by
    have hf:univ.filter (fun i:Fin ps.length=>i.1<ps.length)=univ :=filter_true_of_mem fun i _=>i.2
    change (univ.filter (fun i:Fin ps.length=>i.1<ps.length)).sum _=_;rw[hf]
    unfold planarPeriodBound
    refine Finset.sum_bij (fun(i:Fin ps.length) _=>ps.get i)
      (fun i _=>(hps_mem _).mp (List.get_mem ps i))
      (fun i _ j _ h=>(List.nodup_iff_injective_get.mp hps_nd) h)
      (fun p hp=>let⟨i,hi⟩:=List.mem_iff_get.mp ((hps_mem p).mpr hp)
        ⟨i,mI _,hi⟩)
      (fun _ _=>rfl)
  let K:=Fin (ps.length+1)⊕(Σ i:Fin ps.length,Fin (q i))
  have hcoord_lt : ∀ i:Fin ps.length, ∀ t:Fin (q i),
      pref i.1+t.1<n+1∧pref (i.1+1)-t.1<m+1:=fun i t=>by
    have htop_le:pref (i.1+1)≤planarPeriodBound k :=
      hpref_top▸hpref_mono (Nat.succ_le_of_lt i.2) le_rfl
    have hst:=hpref_step i;have ht_lt:=t.2
    exact⟨by omega,by omega⟩
  have hjoint_lt : ∀ j:Fin (ps.length+1),pref j.1<n+1∧pref j.1<m+1:=fun j=>by
    have hle:pref j.1≤planarPeriodBound k :=hpref_top▸hpref_mono (Nat.le_of_lt_succ j.2) le_rfl
    exact⟨by omega,by omega⟩
  let emb:K→m6 (n,m)
    | Sum.inl j=>(⟨pref j.1,(hjoint_lt j).1⟩,⟨pref j.1,(hjoint_lt j).2⟩)
    | Sum.inr ⟨i,t⟩ =>
        (⟨pref i.1+t.1,(hcoord_lt i t).1⟩,⟨pref (i.1+1)-t.1,(hcoord_lt i t).2⟩)
  let kLE:K→K→Prop
    | Sum.inl j₁,Sum.inl j₂=>j₁.1≤j₂.1
    | Sum.inl j,Sum.inr ⟨i,_⟩=>j.1 ≤ i.1
    | Sum.inr ⟨i,_⟩,Sum.inl j=>i.1+1≤j.1
    | Sum.inr ⟨i₁,t₁⟩,Sum.inr ⟨i₂,t₂⟩=>(i₁=i₂∧t₁.1=t₂.1)∨i₁.1+1 ≤ i₂.1
  have hemb_iff : ∀ u v:K,emb u≤emb v↔kLE u v:=by
    intro u v
    cases u with
    | inl j₁ =>
      cases v with
      | inl j₂ =>
        change (pref j₁.1≤pref j₂.1∧pref j₁.1≤pref j₂.1)↔j₁.1≤j₂.1
        refine⟨fun⟨h,_⟩ => ?_,fun h =>
          let hm':=hpref_mono h (Nat.le_of_lt_succ j₂.2);⟨hm',hm'⟩⟩
        by_contra hgt
        exact not_lt_of_ge h (hpref_strict (by omega) (Nat.le_of_lt_succ j₁.2))
      | inr it =>
        rcases it with ⟨i,t⟩
        change (pref j₁.1≤pref i.1+t.1∧pref j₁.1≤pref (i.1+1)-t.1)↔j₁.1 ≤ i.1
        have hst:=hpref_step i;have hq2:=hq_ge2 i;have ht:=t.2;constructor
        · rintro⟨h1,h2⟩
          by_contra hgt
          have hge:pref (i.1+1)≤pref j₁.1 :=
            hpref_mono (by omega) (Nat.le_of_lt_succ j₁.2)
          omega
        · intro hle;have hge:pref j₁.1≤pref i.1:=hpref_mono hle (mo i.2)
          exact⟨by omega,by omega⟩
    | inr it₁ =>
      rcases it₁ with ⟨i₁,t₁⟩
      cases v with
      | inl j₂ =>
        change (pref i₁.1+t₁.1≤pref j₂.1∧pref (i₁.1+1)-t₁.1≤pref j₂.1) ↔i₁.1+1≤j₂.1
        have hst:=hpref_step i₁;have hq2:=hq_ge2 i₁;have ht:=t₁.2;constructor
        · rintro⟨h1,h2⟩
          by_contra hgt
          have hle:pref j₂.1≤pref i₁.1:=hpref_mono (by omega) (mo i₁.2)
          omega
        · intro hle;have hge:pref (i₁.1+1)≤pref j₂.1:=hpref_mono hle (Nat.le_of_lt_succ j₂.2)
          exact⟨by omega,by omega⟩
      | inr it₂ =>
        rcases it₂ with ⟨i₂,t₂⟩
        change (pref i₁.1+t₁.1≤pref i₂.1+t₂.1 ∧pref (i₁.1+1)-t₁.1≤pref (i₂.1+1)-t₂.1) ↔
          (i₁=i₂∧t₁.1=t₂.1)∨i₁.1+1 ≤ i₂.1
        have hst1:=hpref_step i₁;have hst2:=hpref_step i₂;have hq1:=hq_ge2 i₁;have hq2:=hq_ge2 i₂
        have ht1:=t₁.2;have ht2:=t₂.2;constructor
        · rintro⟨h1,h2⟩
          rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
          · exact Or.inr hlt
          · have hi:i₁=i₂:=me heq;subst hi
            exact Or.inl ⟨rfl,by omega⟩
          · exfalso;have hge:pref (i₂.1+1)≤pref i₁.1:=hpref_mono hgt (mo i₁.2);omega
        · rintro (⟨rfl,ht⟩ | hlt)
          · rw[show t₁=t₂ from me ht];exact⟨le_rfl,le_rfl⟩
          · have hge:pref (i₁.1+1)≤pref i₂.1:=hpref_mono hlt (mo i₂.2)
            exact⟨by omega,by omega⟩
  have hemb_inj:mD emb:=by
    intro u v h;have h1:=(hemb_iff u v).mp (le_of_eq h)
    have h2:=(hemb_iff v u).mp (le_of_eq h.symm)
    cases u with
    | inl j₁=>cases v with
      | inl j₂=>exact mT Sum.inl (me (by dsimp only[kLE] at h1 h2;omega))
      | inr it=>dsimp only[kLE] at h1 h2;omega
    | inr it₁=>cases v with
      | inl j₂=>dsimp only[kLE] at h1 h2;omega
      | inr it₂ =>
        rcases it₁ with ⟨i₁,t₁⟩;rcases it₂ with ⟨i₂,t₂⟩
        rcases h1 with ⟨rfl,ht⟩ | h1'
        · rw[show t₁=t₂ from me ht]
        · rcases h2 with ⟨rfl,_⟩ | h2' <;> omega
  let poK:mf K:=PartialOrder.lift emb hemb_inj
  have hsupK : ∀ u v:K, ∃ s:K,@LE.le K poK.toLE u s∧@LE.le K poK.toLE v s ∧
      ∀ w:K,@LE.le K poK.toLE u w→@LE.le K poK.toLE v w→@LE.le K poK.toLE s w:=by
    intro u v
    by_cases huv:kLE u v
    · exact⟨v,(hemb_iff u v).mpr huv,le_rfl,fun _ _ h=>h⟩
    · by_cases hvu:kLE v u
      · exact⟨u,le_rfl,(hemb_iff v u).mpr hvu,fun _ h _=>h⟩
      · cases u with
        | inl j₁ =>
          cases v with
          | inl j₂=>exfalso;dsimp only[kLE] at huv hvu;omega
          | inr it=>exfalso;dsimp only[kLE] at huv hvu;omega
        | inr it₁ =>
          rcases it₁ with ⟨i₁,t₁⟩
          cases v with
          | inl j₂=>exfalso;dsimp only[kLE] at huv hvu;omega
          | inr it₂ =>
            rcases it₂ with ⟨i₂,t₂⟩
            have hi:i₁=i₂:=me (by
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · exact huv (Or.inr h)
              · exact hvu (Or.inr h))
            subst hi;have ht_ne:t₁.1≠t₂.1:=fun h=>huv (Or.inl ⟨rfl,h⟩)
            let s:K:=Sum.inl ⟨i₁.1+1,Nat.succ_lt_succ i₁.2⟩
            refine⟨s,(hemb_iff (Sum.inr ⟨i₁,t₁⟩) s).mpr (le_refl (i₁.1+1)),
              (hemb_iff (Sum.inr ⟨i₁,t₂⟩) s).mpr (le_refl (i₁.1+1)),
              fun w huw hvw=>(hemb_iff s w).mpr ?_⟩
            have h1:=(hemb_iff (Sum.inr ⟨i₁,t₁⟩) w).mp huw
            have h2:=(hemb_iff (Sum.inr ⟨i₁,t₂⟩) w).mp hvw
            cases w with
            | inl j=>exact h1
            | inr it₃ =>
              rcases it₃ with ⟨i₃,t₃⟩
              rcases h1 with ⟨rfl,ht1⟩ | hlt
              · rcases h2 with ⟨_,ht2⟩ | hlt
                · exact absurd (ht1.trans ht2.symm) ht_ne
                · omega
              · exact hlt
  have hbotK : ∀ u:K,@LE.le K poK.toLE (Sum.inl 0) u:=fun u =>
    (hemb_iff (Sum.inl 0) u).mpr (by cases u <;> exact Nat.zero_le _)
  let latK:Lattice K:=zs poK (Sum.inl 0) hbotK hsupK
  let embO:@OrderEmbedding K (m6 (n,m)) latK.toLE _ :=
    {toFun:=emb,inj':=hemb_inj,map_rel_iff':=Iff.rfl}
  have hneK:mh K:=⟨Sum.inl 0⟩;let rHom:=@zM K (m6 (n,m)) latK _ _ _ embO
  have hri : ∀ u:K,rHom (emb u)=u:=@zv K _ latK _ _ _ embO
  let cyc : ∀ i:Fin ps.length,Fin (q i)≃Fin (q i):=fun i =>
    have hq_pos:0<q i:=lt_trans Nat.zero_lt_one (hq_ge2 i)
    { toFun := fun t => ⟨(t.1 + 1) % q i, Nat.mod_lt _ hq_pos⟩
      invFun:=fun t=>⟨(t.1+q i-1)%q i,Nat.mod_lt _ hq_pos⟩
      left_inv:=fun t=>me (by
        have ht:=t.2;have hq2:=hq_ge2 i;change ((t.1+1)%q i+q i-1)%q i=t.1
        by_cases hlast:t.1+1=q i
        · rw[hlast,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)];omega
        · have h1:(t.1+1)%q i=t.1+1:=Nat.mod_eq_of_lt (by omega)
          rw[h1,show t.1+1+q i-1=t.1+q i by omega,
            Nat.add_mod_right,Nat.mod_eq_of_lt ht])
      right_inv:=fun t=>me (by
        have ht:=t.2;have hq2:=hq_ge2 i;change ((t.1+q i-1)%q i+1)%q i=t.1
        by_cases h0:t.1=0
        · rw[h0,zero_add]
          have h1:(q i-1)%q i=q i-1:=Nat.mod_eq_of_lt (by omega)
          rw[h1,Nat.sub_add_cancel (by omega),Nat.mod_self]
        · rw[show t.1+q i-1=(t.1-1)+q i by omega,Nat.add_mod_right]
          have h1:(t.1-1)%q i=t.1-1:=Nat.mod_eq_of_lt (by omega)
          rw[h1,Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt ht])}
  let τ : @OrderIso K K latK.toLE latK.toLE :=
    RelIso.mk
      { toFun := fun u => match u with
          | Sum.inl j=>Sum.inl j
          | Sum.inr ⟨i,t⟩=>Sum.inr ⟨i,cyc i t⟩
        invFun:=fun u=>match u with
          | Sum.inl j=>Sum.inl j
          | Sum.inr ⟨i,t⟩=>Sum.inr ⟨i,(cyc i).symm t⟩
        left_inv:=fun u=>by cases u with
          | inl _=>rfl
          | inr it=>rcases it with ⟨i,t⟩;simp only[(cyc i).symm_apply_apply]
        right_inv:=fun u=>by cases u with
          | inl _=>rfl
          | inr it=>rcases it with ⟨i,t⟩;simp only[(cyc i).apply_symm_apply]}
      (fun{u v}=>by
        change emb _≤emb _↔emb u≤emb v;rw[hemb_iff,hemb_iff]
        cases u with
        | inl _=>cases v <;> exact Iff.rfl
        | inr it₁ =>
          rcases it₁ with ⟨i₁,t₁⟩
          cases v with
          | inl _=>exact Iff.rfl
          | inr it₂ =>
            rcases it₂ with ⟨i₂,t₂⟩
            dsimp only[kLE];constructor
            · rintro (⟨rfl,ht⟩ | hlt)
              · exact Or.inl ⟨rfl,mT Fin.val ((cyc i₁).injective (me ht))⟩
              · exact Or.inr hlt
            · rintro (⟨rfl,ht⟩ | hlt)
              · rw[show t₁=t₂ from me ht];exact Or.inl ⟨rfl,rfl⟩
              · exact Or.inr hlt)
  have hcyc_iter : ∀(i:Fin ps.length) (d : ℕ) (t:Fin (q i)),(((cyc i)^[d]) t).1=(t.1+d)%q i:=by
    intro i d
    induction d with
    | zero=>intro t;simp only[Function.iterate_zero,id_eq,add_zero,Nat.mod_eq_of_lt t.2]
    | succ d' ih =>
      intro t;rw[mA];change ((((cyc i)^[d']) t).1+1)%q i=(t.1+(d'+1))%q i
      rw[ih,Nat.mod_add_mod,add_assoc]
  let τP:mb K := τ.toEquiv
  have hτ_pow_inr : ∀(d : ℕ) (i:Fin ps.length) (t:Fin (q i)),
      (τP^d) (Sum.inr ⟨i,t⟩)=Sum.inr ⟨i,((cyc i)^[d]) t⟩:=by
    intro d i t
    induction d with
    | zero=>rfl
    | succ d' ih =>
      rw[pow_succ',mA];change τ ((τP^d') (Sum.inr ⟨i,t⟩))=_;rw[ih];rfl
  have hτ_pow_one_iff : ∀ d : ℕ, τP^d=1↔k∣d:=by
    intro d
    have hall_iff : τP^d=1 ↔ ∀ i:Fin ps.length,q i∣d:=by
      constructor
      · intro hd i;have hq_pos:0<q i:=lt_trans Nat.zero_lt_one (hq_ge2 i)
        have h0:=mT (fun ρ : mb K => ρ (Sum.inr ⟨i,⟨0,hq_pos⟩⟩)) hd;rw[hτ_pow_inr] at h0
        have heq:((cyc i)^[d]) ⟨0,hq_pos⟩=⟨0,hq_pos⟩:=by
          injection h0 with hsig
          exact eq_of_heq (Sigma.mk.inj hsig).2
        have hv:=mT Fin.val heq;rw[hcyc_iter,zero_add] at hv;exact Nat.dvd_of_mod_eq_zero hv
      · intro hd;ext u
        cases u with
        | inl j =>
          clear hd
          induction d with
          | zero=>rfl
          | succ d' ih =>
            rw[pow_succ'];change τ ((τP^d') (Sum.inl j))=Sum.inl j;rw[ih];rfl
        | inr it =>
          rcases it with ⟨i,t⟩
          rw[hτ_pow_inr]
          congr 1;congr 1
          apply me
          rw[hcyc_iter]
          rcases hd i with ⟨c,rfl⟩
          rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.2]
    rw[hall_iff];constructor
    · intro hd
      by_cases hd0:d=0
      · subst hd0;exact dvd_zero k
      · rw[←Nat.factorization_le_iff_dvd (by omega) hd0]
        intro p
        by_cases hpk:p∈k.primeFactors
        · obtain⟨i,rfl⟩:=List.mem_iff_get.mp ((hps_mem p).mpr hpk)
          have hp_pr:=(Nat.mem_primeFactors.mp hpk).1
          exact(hp_pr.pow_dvd_iff_le_factorization hd0).mp (hd i)
        · have hz:k.factorization p=0:=Finsupp.notMem_support_iff.mp hpk;rw[hz];exact Nat.zero_le _
    · intro hkd i;exact dvd_trans (Nat.ordProj_dvd k (ps.get i)) hkd
  let f:m6 (n,m)→om6 (n,m) :=
    ⟨fun p=>emb (τ (rHom p)),
      fun _ _ h => τ.map_rel_iff.mpr (@OrderHom.monotone' _ _ _ latK.toPreorder rHom _ _ h)⟩
  have hf_iter_emb : ∀(d : ℕ) (u:K),(f^[d]) (emb u)=emb ((τP^d) u):=by
    intro d
    induction d with
    | zero=>intro _;rfl
    | succ d' ih =>
      intro u;rw[mA,ih,pow_succ'];change emb (τ (rHom (emb ((τP^d') u))))=emb (τ ((τP^d') u))
      rw[hri]
  let φ : @OrderIso K (EventualCore f) latK.toLE _ :=
    RelIso.mk
      { toFun := fun u => ⟨emb u, fun d => ⟨emb ((τP ^ d).symm u), by
          rw[hf_iter_emb];exact mT emb ((τP^d).apply_symm_apply u)⟩⟩
        invFun:=fun z=>rHom z.1
        left_inv:=fun u=>hri u
        right_inv:=fun z=>mQ (by
          rcases z.2 1 with ⟨y,hy⟩
          change emb (rHom z.1)=z.1;rw[←hy];change emb (rHom (emb (τ (rHom y))))=emb (τ (rHom y))
          rw[hri])}
      Iff.rfl
  let σ : EventualCore f≃oEventualCore f :=qD (eventualCoreMap f) (qJ f)
  have hσ_pow : ∀ d : ℕ, σ.toEquiv^d=1 ↔ τP^d=1:=by
    intro d
    have hconj : ∀ u:K,(σ.toEquiv^d) (φ u) = φ ((τP^d) u):=by
      intro u
      induction d with
      | zero=>rfl
      | succ d' ih =>
        rw[pow_succ',pow_succ'];change σ ((σ.toEquiv^d') (φ u)) = φ (τ ((τP^d') u));rw[ih];apply mQ
        change emb (τ (rHom (emb ((τP^d') u))))=emb (τ ((τP^d') u));rw[hri]
    constructor
    · intro hs;ext u;apply φ.toEquiv.injective;change φ ((τP^d) u) = φ u;rw[←hconj u,hs];rfl
    · intro ht;apply Equiv.ext;intro z;obtain⟨u,hu⟩ := φ.toEquiv.surjective z;have hu' : φ u=z:=hu
      rw[←hu',hconj u,ht];rfl
  have hord:orderOf σ.toEquiv=k :=
    Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one ((hσ_pow k).mpr ((hτ_pow_one_iff k).mpr (dvd_refl k))))
      ((hτ_pow_one_iff _).mp ((hσ_pow _).mp (pow_orderOf_eq_one σ.toEquiv)))
  exact⟨f, σ, fun _=>rfl,hord⟩
private lemma q5 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) : planarPeriodBound (p^a)=p^a-1:=by
 unfold planarPeriodBound
 rw[Nat.primeFactors_prime_pow (by omega) hp,sum_singleton,
  hp.factorization_pow,Finsupp.single_eq_same]
private lemma zg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
  planarPeriodBound (a*b)=planarPeriodBound a+planarPeriodBound b:=by
 unfold planarPeriodBound;rw[hcop.primeFactors_mul,Finset.sum_union hcop.disjoint_primeFactors]
 have h1:a.primeFactors.sum (fun p=>p^(a*b).factorization p-1) =
   a.primeFactors.sum (fun p=>p^a.factorization p-1) :=
  Finset.sum_congr rfl fun p hp=>by
   rw[Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
   have h0:b.factorization p=0 :=
    Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hcop.disjoint_primeFactors hp)
   rw[h0,add_zero]
 have h2:b.primeFactors.sum (fun p=>p^(a*b).factorization p-1) =
   b.primeFactors.sum (fun p=>p^b.factorization p-1) :=
  Finset.sum_congr rfl fun p hp=>by
   rw[Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
   have h0:a.factorization p=0 :=
    Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hcop.disjoint_primeFactors hp)
   rw[h0,zero_add]
 rw[h1,h2]
private lemma zr {p : ℕ} (hp2 : 2 ≤ p) (hno : ∀ d : ℕ, 2 ≤ d → d < p → ¬ d ∣ p) : p.Prime :=
 Nat.prime_def_lt'.mpr ⟨hp2,hno⟩
private lemma x9 : planarPeriodBound 1=0∧planarPeriodBound 2=1∧planarPeriodBound 3=2 ∧
  planarPeriodBound 4=3∧planarPeriodBound 5=4∧planarPeriodBound 6=3 ∧
  planarPeriodBound 7=6∧planarPeriodBound 8=7∧planarPeriodBound 9=8 ∧
  planarPeriodBound 10=5∧planarPeriodBound 11=10∧planarPeriodBound 12=5:=by
 have hp2:Nat.Prime 2:=Nat.prime_two;have hp3:Nat.Prime 3:=Nat.prime_three
 have hp5:Nat.Prime 5:=zr (by omega) fun d h1 h2 ⟨c,hc⟩=>by
  have:d=2∨d=3∨d=4:=by omega
  rcases this with rfl | rfl | rfl <;> omega
 have hp7:Nat.Prime 7:=zr (by omega) fun d h1 h2 ⟨c,hc⟩=>by
  have:d=2∨d=3∨d=4∨d=5∨d=6:=by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
 have hp11:Nat.Prime 11:=zr (by omega) fun d h1 h2 ⟨c,hc⟩=>by
  have:d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
 have hpr : ∀{p : ℕ},p.Prime→planarPeriodBound p=p-1:=fun{p} hp=>by
  have h:=q5 (a:=1) hp le_rfl;rwa[pow_one] at h
 have h2:planarPeriodBound 2=1:=hpr hp2;have h3:planarPeriodBound 3=2:=hpr hp3
 have h4:planarPeriodBound 4=3:=by
  have h:=q5 (a:=2) hp2 (Nat.le_succ 1);have he:(2 : ℕ)^2=4:=rfl;rw[he] at h;exact h
 have h5:planarPeriodBound 5=4:=hpr hp5
 have h6:planarPeriodBound 6=3:=by
  have h:=zg (a:=2) (b:=3) (by omega) (by omega)
   (hp2.coprime_iff_not_dvd.mpr fun⟨c,hc⟩=>by omega)
  have he:2*3=6:=rfl;rw[he,h2,h3] at h;exact h
 have h7:planarPeriodBound 7=6:=hpr hp7
 have h8:planarPeriodBound 8=7:=by
  have h:=q5 (a:=3) hp2 (Nat.le_add_left 1 2);have he:(2 : ℕ)^3=8:=rfl;rw[he] at h;exact h
 have h9:planarPeriodBound 9=8:=by
  have h:=q5 (a:=2) hp3 (Nat.le_succ 1);have he:(3 : ℕ)^2=9:=rfl;rw[he] at h;exact h
 have h10:planarPeriodBound 10=5:=by
  have h:=zg (a:=2) (b:=5) (by omega) (by omega)
   (hp2.coprime_iff_not_dvd.mpr fun⟨c,hc⟩=>by omega)
  have he:2*5=10:=rfl;rw[he,h2,h5] at h;exact h
 have h11:planarPeriodBound 11=10:=hpr hp11
 have h12:planarPeriodBound 12=5:=by
  have h:=zg (a:=4) (b:=3) (by omega) (by omega)
   (hp3.coprime_iff_not_dvd.mpr fun⟨c,hc⟩=>by omega).symm
  have he:4*3=12:=rfl;rw[he,h4,h3] at h;exact h
 exact⟨xR,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
private lemma zz {k : ℕ} (hk : 1 ≤ k) (h : planarPeriodBound k ≤ 5) : k≤12:=by
 have hp5:Nat.Prime 5:=zr (by omega) fun d _ _ ⟨c,hc⟩=>by
   have:d=2∨d=3∨d=4:=by omega
   rcases this with rfl | rfl | rfl <;> omega
 have hpp_le : ∀ p∈k.primeFactors,p^k.factorization p≤6:=fun p hp=>by
   have hle:p^k.factorization p-1≤planarPeriodBound k :=
     Finset.single_le_sum (f:=fun q=>q^k.factorization q-1) (fun _ _=>Nat.zero_le _) hp
   omega
 have hsub:k.primeFactors⊆({2,3,5}:Finset ℕ):=fun p hp=>by
   have hpr:=(Nat.mem_primeFactors.mp hp).1;have hdvd:=(Nat.mem_primeFactors.mp hp).2.1
   have hfp:1≤k.factorization p :=
     Nat.Prime.factorization_pos_of_dvd hpr (by omega) hdvd
   have hp6:p≤6:=mj (Nat.le_self_pow (by omega) p) (hpp_le p hp)
   have hp2:=hpr.two_le
   have hnot4:p≠4:=fun he=>by
     subst he;exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨2,rfl⟩) (by omega)
   have hnot6:p≠6:=fun he=>by
     subst he;exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨3,rfl⟩) (by omega)
   simp only[mG,mH];omega
 have hv2:2^k.factorization 2≤4:=by
   by_cases h2:2∈k.primeFactors
   · have hb:=hpp_le 2 h2
     rcases he:k.factorization 2 with _ | _ | _ | c
     · omega
     · omega
     · omega
     · rw[he] at hb
       have:2^3≤2^(c+3):=Nat.pow_le_pow_right (by omega) (by omega)
       change 8≤_ at this;omega
   · rw[Finsupp.notMem_support_iff.mp h2];omega
 have hv3:3^k.factorization 3≤3:=by
   by_cases h3:3∈k.primeFactors
   · have hb:=hpp_le 3 h3
     rcases he:k.factorization 3 with _ | _ | c
     · omega
     · omega
     · rw[he] at hb
       have:3^2≤3^(c+2):=Nat.pow_le_pow_right (by omega) (by omega)
       change 9≤_ at this;omega
   · rw[Finsupp.notMem_support_iff.mp h3];omega
 have hv5:5^k.factorization 5≤5:=by
   by_cases h5:5∈k.primeFactors
   · have hb:=hpp_le 5 h5
     rcases he:k.factorization 5 with _ | _ | c
     · omega
     · omega
     · rw[he] at hb
       have:5^2≤5^(c+2):=Nat.pow_le_pow_right (by omega) (by omega)
       change 25≤_ at this;omega
   · rw[Finsupp.notMem_support_iff.mp h5];omega
 have hprod:k=2^k.factorization 2*3^k.factorization 3*5^k.factorization 5:=by
   have hfk:=Nat.prod_factorization_pow_eq_self (n:=k) (by omega)
   conv_lhs=>rw[←hfk]
   change k.primeFactors.prod (fun p=>p^k.factorization p)=_
   rw[Finset.prod_subset hsub (fun p _ hp=>by
     rw[Finsupp.notMem_support_iff.mp hp,pow_zero])]
   have h23:(2 : ℕ) ∉ ({3,5}:Finset ℕ):=by simp only[mG,mH];omega
   have h35:(3 : ℕ) ∉ ({5}:Finset ℕ):=by simp only[mH];omega
   rw[prod_insert h23,prod_insert h35,Finset.prod_singleton,mul_assoc]
 by_cases h5:5∈k.primeFactors
 · have h5s:4≤5^k.factorization 5-1:=by
     have:1≤k.factorization 5:=Nat.Prime.factorization_pos_of_dvd
       hp5 (by omega) (Nat.mem_primeFactors.mp h5).2.1
     have:5≤5^k.factorization 5:=Nat.le_self_pow (by omega) 5
     omega
   have hno3:3 ∉ k.primeFactors:=fun h3=>by
     have hpair:({3,5}:Finset ℕ)⊆k.primeFactors:=fun x hx=>by
       simp only[mG,mH] at hx;exact hx.elim (fun hx=>hx▸h3) (fun hx=>hx▸h5)
     have hsum:=Finset.sum_le_sum_of_subset (f:=fun p=>p^k.factorization p-1) hpair
     rw[Finset.sum_pair (by omega:(3 : ℕ)≠5)] at hsum
     have h3s:2≤3^k.factorization 3-1:=by
       have:1≤k.factorization 3:=Nat.Prime.factorization_pos_of_dvd
        Nat.prime_three (by omega) (Nat.mem_primeFactors.mp h3).2.1
       have:3≤3^k.factorization 3:=Nat.le_self_pow (by omega) 3
       omega
     change _≤planarPeriodBound k at hsum;omega
   have hv3_1:3^k.factorization 3=1:=by rw[Finsupp.notMem_support_iff.mp hno3,pow_zero]
   have hv2_2:2^k.factorization 2≤2:=by
     by_cases h2:2∈k.primeFactors
     · have hpair:({2,5}:Finset ℕ)⊆k.primeFactors:=fun x hx=>by
        simp only[mG,mH] at hx;exact hx.elim (fun hx=>hx▸h2) (fun hx=>hx▸h5)
       have hsum:=Finset.sum_le_sum_of_subset (f:=fun p=>p^k.factorization p-1) hpair
       rw[Finset.sum_pair (by omega:(2 : ℕ)≠5)] at hsum
       change _≤planarPeriodBound k at hsum;omega
     · rw[Finsupp.notMem_support_iff.mp h2];omega
   rw[hprod,hv3_1,mul_one]
   exact mj (Nat.mul_le_mul hv2_2 hv5) (by omega)
 · have hv5_1:5^k.factorization 5=1:=by
     rw[Finsupp.notMem_support_iff.mp h5,pow_zero]
   rw[hprod,hv5_1,mul_one];exact Nat.mul_le_mul hv2 hv3

/-- Sharp Landau-planar period spectrum theorem on every finite grid `[n] x [m]`: a positive
integer `k` occurs as the order of the eventual-core automorphism of an endomorphism in
`End_{Delta2}([n] x [m])` if and only if `planarPeriodBound k <= min n m`, together with the exact
non-monotone period spectra `{1, 2, 3, 4, 6}` on `[3] x [3]` and `{1, 2, 3, 4, 5, 6, 10, 12}` on
`[5] x [5]`. -/
theorem grid_trace_period_spectrum_iff :
    (∀ n m k : ℕ,
      IsRealizableGridPeriod n m k ↔ 1 ≤ k ∧ planarPeriodBound k ≤ min n m) ∧
    (∀ {p a : ℕ}, p.Prime → 1 ≤ a → planarPeriodBound (p ^ a) = p ^ a - 1) ∧
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      planarPeriodBound (a * b) = planarPeriodBound a + planarPeriodBound b) ∧
    (∀ k : ℕ, IsRealizableGridPeriod 3 3 k ↔ k ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) ∧
    (∀ k : ℕ, IsRealizableGridPeriod 5 5 k ↔ k ∈ ({1, 2, 3, 4, 5, 6, 10, 12} : Finset ℕ)) := by
  have hmain : ∀ n m k : ℕ,IsRealizableGridPeriod n m k↔1≤k∧planarPeriodBound k≤min n m:=by
    intro n m k;constructor
    · rintro⟨f, σ, _,rfl⟩;let ft:mi (EventualCore f):=qj f;have hne:mh (EventualCore f):=qm f
      let ι₁:EventualCore f ↪o m6 (n,m):=OrderEmbedding.subtype _
      let ι₂:EventualCore f ↪o m6 (m,n) :=
        { toFun := fun u => (u.1.2, u.1.1)
          inj':=fun u v h=>mQ (mm (mT Prod.snd h) (mT Prod.fst h))
          map_rel_iff':=and_comm}
      have hfin:Finite (EventualCore f):=@Finite.of_fintype _ ft
      obtain⟨hk,hn⟩:=@zR _ _ hfin hne σ n m ι₁;obtain⟨_,hm⟩:=@zR _ _ hfin hne σ m n ι₂
      exact⟨hk,le_min hn hm⟩
    · rintro⟨hk,hb⟩;exact xH hk hb
  obtain⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12⟩:=x9
  have hcases12 : ∀ k : ℕ, 1≤k→k≤12 → k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
      k=7∨k=8∨k=9∨k=10∨k=11∨k=12:=fun _ _ _=>by omega
  have h33 : ∀ k : ℕ, IsRealizableGridPeriod 3 3 k↔k∈({1,2,3,4,6}:Finset ℕ):=by
    intro k;rw[hmain,min_self];simp only[mG,mH];constructor
    · rintro⟨hk,hb⟩
      rcases hcases12 k hk (zz hk (by omega)) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega
  have h55 : ∀ k : ℕ,IsRealizableGridPeriod 5 5 k↔k∈({1,2,3,4,5,6,10,12}:Finset ℕ):=by
    intro k;rw[hmain,min_self];simp only[mG,mH];constructor
    · rintro⟨hk,hb⟩
      rcases hcases12 k hk (zz hk hb) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  exact⟨hmain,fun hp ha=>q5 hp ha,fun ha hb hc=>zg ha hb hc,h33,h55⟩

/-! ## Section 5: Duality Involution, Free Noncommutative Monoid, and Exact Enumeration -/

/-- The double-reversal functor on `Delta2`, conjugating every grid morphism by componentwise
order reversal `(i, j) |-> (i.rev, j.rev)`. -/
def gridDualFunctor : CategoryTheory.Functor Delta2 Delta2 where
  obj A := A
  map {A B} f :=
    let fh : SimplexGrid A.dims →o SimplexGrid B.dims := f
    { toFun := fun p =>
        let q := fh (p.1.rev, p.2.rev)
        (q.1.rev, q.2.rev)
      monotone' := fun _ _ h =>
        let hq := fh.monotone ⟨Fin.rev_le_rev.mpr h.1, Fin.rev_le_rev.mpr h.2⟩
        ⟨Fin.rev_le_rev.mpr hq.1, Fin.rev_le_rev.mpr hq.2⟩ }
  map_id _ :=
    OrderHom.ext _ _ (funext fun p => Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
  map_comp {A B C} f g :=
    let fh : SimplexGrid A.dims →o SimplexGrid B.dims := f
    let gh : SimplexGrid B.dims →o SimplexGrid C.dims := g
    OrderHom.ext _ _ (funext fun p =>
      let q := fh (p.1.rev, p.2.rev)
      let hq : (q.1.rev.rev, q.2.rev.rev) = q := Prod.ext (Fin.rev_rev q.1) (Fin.rev_rev q.2)
      congrArg (fun r : SimplexGrid C.dims => (r.1.rev, r.2.rev)) (congrArg gh hq.symm))

/-- Order-duality involution on `CatTrace Delta2`, induced by `gridDualFunctor`. -/
def traceDual : CatTrace Delta2 → CatTrace Delta2 :=
  traceFunctor gridDualFunctor

/-- Predicate asserting that the eventual-image core of `z : CatTrace Delta2` has cardinality
`N`. -/
def HasCoreCard (z : CatTrace Delta2) (N : ℕ) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧ Nat.card (EventualCore f) = N
private abbrev mz := HasCoreCard

/-- Predicate asserting that the restricted eventual-core automorphism of `z : CatTrace Delta2`
has finite group order `k`. -/
def HasCorePeriod (z : CatTrace Delta2) (k : ℕ) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m))
    (σ : EventualCore f ≃o EventualCore f),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧
      (∀ x : EventualCore f, σ x = eventualCoreMap f x) ∧
      orderOf σ.toEquiv = k
private abbrev m1 := HasCorePeriod

/-- Predicate asserting that the restricted eventual-core automorphism of `z : CatTrace Delta2`
is the identity (so `z` corresponds to an unmarked finite nonempty planar lattice). -/
def HasTrivialCoreAut (z : CatTrace Delta2) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧ eventualCoreMap f = OrderHom.id
private abbrev m2 := HasTrivialCoreAut

private noncomputable def ze {P : Type*} [mf P] [Finite P] (f : P →o P) :
  EventualCore f≃oEventualCore f :=
 qD (eventualCoreMap f) (qJ f)
private lemma qai {α β : Type*} (e : α ≃ β) (π : mb α) (ρ : mb β)
    (h : ∀ x : α, e (π x) = ρ (e x)) : orderOf π = orderOf ρ := by
 have hpow : ∀(t : ℕ) (x : α),e ((π ^ t) x)=(ρ ^ t) (e x):=by
  intro t
  induction t with
  | zero=>exact fun _=>rfl
  | succ s ih =>
   intro x;rw[pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h,ih]
 have hiff : ∀ t : ℕ, π ^ t=1 ↔ ρ ^ t=1:=fun t =>⟨fun ht=>Equiv.ext fun y=>by
    obtain⟨x,rfl⟩:=e.surjective y
    rw[←hpow t x,ht];rfl,
   fun ht=>Equiv.ext fun x=>e.injective (by rw[hpow t x,ht];rfl)⟩
 exact orderOf_eq_orderOf_iff.mpr hiff
private lemma zq {X Y : mu} (h : mv X Y) :
  X.rank=Y.rank∧orderOf X.aut.toEquiv=orderOf Y.aut.toEquiv ∧
   ((∀ a,X.aut a=a)↔(∀ b,Y.aut b=b)):=by
 rcases h with ⟨φ, hφ⟩
 have hcard:=mK φ.toEquiv;rw[mL,mL] at hcard
 refine⟨by omega,qai φ.toEquiv X.aut.toEquiv Y.aut.toEquiv hφ,
  ⟨fun hX b => ?_,fun hY a => φ.toEquiv.injective (by change φ _ = φ a;rw[hφ, hY])⟩⟩
 obtain⟨a,ha⟩ := φ.toEquiv.surjective b;have ha' : φ a=b:=ha;rw[←ha',←hφ, hX]
private noncomputable def qc (z : nA m8) : ℕ :=Quot.lift (fun X:mu=>X.rank+1)
 (fun _ _ h=>mT (· + 1) (zq h).1)
 (qa z)
private noncomputable def qL (z : nA m8) : ℕ :=Quot.lift (fun X:mu=>orderOf X.aut.toEquiv)
 (fun _ _ h=>(zq h).2.1)
 (qa z)
private def xj (z : nA m8) : Prop :=Quot.lift (fun X:mu => ∀ a:Fin (X.rank+1),X.aut a=a)
 (fun _ _ h=>propext (zq h).2.2)
 (qa z)
private lemma qN (z : nA m8) : 1≤qc z:=by
 obtain⟨X,hX⟩:=ms (qa z);unfold qc;rw[←hX];exact Nat.succ_pos X.rank
private lemma qF {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) :
  qc (traceMap m8 ⟨⟨(n,m)⟩,f⟩)=Nat.card (EventualCore f):=by
 obtain⟨X,hX, φ, _⟩:=qe (qb _ _) f;have hdc:qa (traceMap m8 ⟨⟨(n,m)⟩,f⟩) =Quot.mk mv X:=hX.symm
 unfold qc;rw[hdc];change X.rank+1=Nat.card (EventualCore f);rw[mN φ.toEquiv,mM,mL]
private lemma xu {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) :
  qL (traceMap m8 ⟨⟨(n,m)⟩,f⟩)=orderOf (ze f).toEquiv:=by
 obtain⟨X,hX, φ, hφ⟩:=qe (qb _ _) f;have hdc:qa (traceMap m8 ⟨⟨(n,m)⟩,f⟩) =Quot.mk mv X:=hX.symm
 unfold qL;rw[hdc];exact(qai φ.toEquiv (ze f).toEquiv X.aut.toEquiv hφ).symm
private lemma xN {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) :
  xj (traceMap m8 ⟨⟨(n,m)⟩,f⟩)↔eventualCoreMap f=OrderHom.id:=by
 obtain⟨X,hX, φ, hφ⟩:=qe (qb _ _) f;have hdc:qa (traceMap m8 ⟨⟨(n,m)⟩,f⟩) =Quot.mk mv X:=hX.symm
 unfold xj;rw[hdc];change (∀ a:Fin (X.rank+1),X.aut a=a)↔_
 refine⟨fun h=>mX _ _ (funext fun u => φ.toEquiv.injective
   (by change φ (eventualCoreMap f u) = φ u;rw[hφ, h])),
  fun h a => ?_⟩
 obtain⟨u,hu⟩ := φ.toEquiv.surjective a;have hu' : φ u=a:=hu;rw[←hu',←hφ, h];rfl
private lemma qi (z : nA m8) (N : ℕ) : mz z N↔qc z=N:=by
 refine⟨fun⟨n,m,f,hz,hc⟩=>by rw[hz,qF,hc],fun h => ?_⟩
 obtain⟨⟨A,f⟩,rfl⟩:=ms z;exact⟨A.dims.1,A.dims.2,f,rfl,(qF f).symm.trans h⟩
private lemma xp (z : nA m8) (k : ℕ) : m1 z k↔qL z=k:=by
 constructor
 · rintro⟨n,m,f, σ, rfl,hσ, hk⟩;have heq : σ.toEquiv=(ze f).toEquiv:=Equiv.ext hσ;rw[xu,←heq,hk]
 · intro h;obtain⟨⟨A,f⟩,rfl⟩:=ms z
   exact⟨A.dims.1,A.dims.2,f,ze f,rfl,fun _=>rfl,(xu f).symm.trans h⟩
private lemma zT (z : nA m8) : m2 z↔xj z:=by
 refine⟨fun⟨n,m,f,hz,hid⟩=>by rw[hz];exact(xN f).mpr hid,fun h => ?_⟩
 obtain⟨⟨A,f⟩,rfl⟩:=ms z;exact⟨A.dims.1,A.dims.2,f,rfl,(xN f).mp h⟩
private lemma zZ (z : nA m8) : xj z↔qL z=1:=by
 obtain⟨X,hX⟩:=ms (qa z);unfold xj qL;rw[←hX]
 change (∀ a:Fin (X.rank+1),X.aut a=a)↔orderOf X.aut.toEquiv=1
 rw[orderOf_eq_one_iff,Equiv.ext_iff];rfl
private abbrev qa1 (α : Type*) (lat : Lattice α) : Lattice α where
 le a b:=@LE.le α lat.toLE b a
 lt a b:=@LT.lt α lat.toLT b a
 lt_iff_le_not_ge a b:=@lt_iff_le_not_ge α lat.toPreorder b a
 le_refl a:=@le_refl α lat.toPreorder a
 le_trans _ _ _ h1 h2:=@le_trans α lat.toPreorder _ _ _ h2 h1
 le_antisymm _ _ h1 h2:=@le_antisymm α lat.toPartialOrder _ _ h2 h1
 sup a b:=@Min.min α lat.toMin a b
 le_sup_left a b:=@inf_le_left α lat.toSemilatticeInf a b
 le_sup_right a b:=@inf_le_right α lat.toSemilatticeInf a b
 sup_le _ _ _ h1 h2:=@le_inf α lat.toSemilatticeInf _ _ _ h1 h2
 inf a b:=@Max.max α lat.toMax a b
 inf_le_left a b:=@le_sup_left α lat.toSemilatticeSup a b
 inf_le_right a b:=@le_sup_right α lat.toSemilatticeSup a b
 le_inf _ _ _ h1 h2:=@sup_le α lat.toSemilatticeSup _ _ _ h1 h2
private lemma qaE {α : Type*} (po : mf α) (h : @IsOrderDimLeTwo α po) : @IsOrderDimLeTwo α
      { le := fun a b => @LE.le α po.toLE b a
        lt:=fun a b=>@LT.lt α po.toLT b a
        lt_iff_le_not_ge:=fun a b=>@lt_iff_le_not_ge α po.toPreorder b a
        le_refl:=fun a=>@le_refl α po.toPreorder a
        le_trans:=fun _ _ _ h1 h2=>@le_trans α po.toPreorder _ _ _ h2 h1
        le_antisymm:=fun _ _ h1 h2=>@le_antisymm α po _ _ h2 h1}:=by
  rcases h with ⟨L₁,L₂,hiff⟩
  let dualLin:mg α → mg α := fun L =>
    qO
      { le := fun a b => @LE.le α L.toLE b a
        lt:=fun a b=>@LT.lt α L.toLT b a
        lt_iff_le_not_ge:=fun a b=>@lt_iff_le_not_ge α L.toPreorder b a
        le_refl:=fun a=>@le_refl α L.toPreorder a
        le_trans:=fun _ _ _ h1 h2=>@le_trans α L.toPreorder _ _ _ h2 h1
        le_antisymm:=fun _ _ h1 h2=>@le_antisymm α L.toPartialOrder _ _ h2 h1}
      (fun a b=>(@le_total α L a b).symm)
  exact⟨dualLin L₁,dualLin L₂,fun x y=>hiff y x⟩
private def zH (X : mu) : mu where
 rank:=X.rank
 lat:=qa1 (Fin (X.rank+1)) X.lat
 dim:=qaE X.lat.toPartialOrder X.dim
 aut:=RelIso.mk X.aut.toEquiv (fun{a b}=>@RelIso.map_rel_iff _ _ _ _ X.aut b a)
private def xF {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) : m6 (n,m)→om6 (n,m) :=
 gridDualFunctor.map (X:=⟨(n,m)⟩) (Y:=⟨(n,m)⟩) f
private lemma qau {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) (k : ℕ) (p : m6 (n, m)) :
  ((xF f)^[k]) p =(((f^[k]) (p.1.rev,p.2.rev)).1.rev,((f^[k]) (p.1.rev,p.2.rev)).2.rev):=by
 induction k generalizing p with
 | zero=>exact(mm (Fin.rev_rev p.1) (Fin.rev_rev p.2)).symm
 | succ t ih =>
  rw[mB,mB];refine(ih (xF f p)).trans ?_
  have hrr:((xF f p).1.rev,(xF f p).2.rev)=f (p.1.rev,p.2.rev) :=
   mm (Fin.rev_rev _) (Fin.rev_rev _)
  rw[hrr]
private def zU {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) : (EventualCore f)ᵒᵈ ≃o
  EventualCore (xF f) where
 toFun u :=⟨((OrderDual.ofDual u).1.1.rev,(OrderDual.ofDual u).1.2.rev),fun k=>by
  obtain⟨y,hy⟩:=(OrderDual.ofDual u).2 k;refine⟨(y.1.rev,y.2.rev), ?_⟩;rw[qau]
  have hrr:(y.1.rev.rev,y.2.rev.rev)=y:=mm (Fin.rev_rev _) (Fin.rev_rev _)
  rw[hrr,hy]⟩
 invFun v :=OrderDual.toDual ⟨(v.1.1.rev,v.1.2.rev),fun k=>by
  obtain⟨y,hy⟩:=v.2 k;refine⟨(y.1.rev,y.2.rev), ?_⟩;rw[qau] at hy
  exact mm (Fin.rev_inj.mp (by rw[Fin.rev_rev];exact mT Prod.fst hy))
   (Fin.rev_inj.mp (by rw[Fin.rev_rev];exact mT Prod.snd hy))⟩
 left_inv u:=OrderDual.toDual_inj.mpr (mQ (mm (Fin.rev_rev _) (Fin.rev_rev _)))
 right_inv v:=mQ (mm (Fin.rev_rev _) (Fin.rev_rev _))
 map_rel_iff':=and_congr Fin.rev_le_rev Fin.rev_le_rev
private lemma x0 {n m : ℕ} (f : m6 (n, m) →o m6 (n, m)) (u : (EventualCore f)ᵒᵈ) :
  zU f ((eventualCoreMap f).dual u) =
   eventualCoreMap (xF f) (zU f u):=by
 apply mQ
 change ((f (OrderDual.ofDual u).1).1.rev,(f (OrderDual.ofDual u).1).2.rev)=_
 have hrr:(((OrderDual.ofDual u).1.1.rev.rev,(OrderDual.ofDual u).1.2.rev.rev)) =
   (OrderDual.ofDual u).1:=mm (Fin.rev_rev _) (Fin.rev_rev _)
 exact mT (fun q:m6 (n,m)=>(q.1.rev,q.2.rev)) (mT f hrr.symm)
private lemma q6 (e₁ e₂ : nB m8) : traceMap m8 e₁=traceMap m8 e₂ ↔
  ∃ φ : EventualCore e₁.2≃oEventualCore e₂.2,
   ∀ u, φ (eventualCoreMap e₁.2 u)=eventualCoreMap e₂.2 (φ u):=by
 obtain⟨_,_,_,h,_⟩:=mathoverflow_485521;exact h e₁ e₂
private lemma za (z : nA m8) : qa (traceDual z) =Quot.lift (fun X=>Quot.mk mv (zH X))
        (fun _ _ ⟨φ, hφ⟩=>mt
          ⟨RelIso.mk φ.toEquiv (fun{a b}=>@RelIso.map_rel_iff _ _ _ _ φ b a),hφ⟩)
        (qa z):=by
  obtain⟨⟨A,f⟩,rfl⟩:=ms z;let fh:m6 A.dims→om6 A.dims:=f
  let fd:m6 A.dims→om6 A.dims:=gridDualFunctor.map f;obtain⟨X,hX, φ, hφ⟩:=qe (qb _ _) fh
  have hdc:qa (Quot.mk (TraceRel m8) ⟨A,f⟩) =Quot.mk mv X:=hX.symm;rw[hdc]
  apply zt (qe (qb _ _) fd)
  let gd:=zU fh
  refine⟨zH X,rfl,RelIso.mk
    { toFun := fun v => φ (OrderDual.ofDual (gd.symm v))
      invFun:=fun a=>gd (OrderDual.toDual (φ.toEquiv.symm a))
      left_inv:=fun v=>(mT gd (mT OrderDual.toDual
        (φ.toEquiv.left_inv _))).trans (gd.apply_symm_apply v)
      right_inv:=fun a=>(mT φ (mT OrderDual.ofDual
        (gd.symm_apply_apply _))).trans (φ.toEquiv.right_inv a)}
    (fun{v₁ v₂} => φ.map_rel_iff.trans (@RelIso.map_rel_iff _ _ _ _ gd.symm v₁ v₂)),
    fun v => ?_⟩
  obtain⟨u,rfl⟩:=gd.surjective v
  have hcj:eventualCoreMap fd (gd u)=gd ((eventualCoreMap fh).dual u) :=(x0 fh u).symm
  change φ (OrderDual.ofDual (gd.symm (eventualCoreMap fd (gd u)))) =
    X.aut (φ (OrderDual.ofDual (gd.symm (gd u))))
  rw[hcj,gd.symm_apply_apply,gd.symm_apply_apply];exact hφ (OrderDual.ofDual u)
private lemma zb (K : Type*) [Lattice K] [Finite K] [mh K] : ∃ bot top:K,(∀ x:K,bot≤x∧x≤top):=by
 classical
 cases nonempty_fintype K
 have hne:(univ:Finset K).Nonempty:=Finset.univ_nonempty
 exact⟨univ.inf' hne id,univ.sup' hne id,fun x =>⟨inf'_le id (mI x),le_sup' id (mI x)⟩⟩
private lemma z0 {α : Type*} [mg α] [Finite α] (σ : α ≃o α) : ∀ x : α, σ x=x:=by
 classical
 cases nonempty_fintype α
 have hcard : ∀ x : α, (univ.filter (fun y=>y < σ x)).card =
    (univ.filter (fun y=>y<x)).card:=fun x=>by
   symm
   refine Finset.card_bij (fun y _ => σ y)
    (fun y hy=>Finset.mem_filter.mpr ⟨mI _, σ.lt_iff_lt.mpr (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h => σ.injective h)
    (fun z hz=>⟨σ.symm z,Finset.mem_filter.mpr ⟨mI _,by
     have:=(Finset.mem_filter.mp hz).2
     rwa[← σ.lt_iff_lt, σ.apply_symm_apply]⟩, σ.apply_symm_apply z⟩)
 intro x
 rcases lt_trichotomy (σ x) x with hlt | heq | hgt
 · have hss:univ.filter (fun y=>y < σ x) ⊂ univ.filter (fun y=>y<x) :=
    Finset.ssubset_iff_subset_ne.mpr
     ⟨fun y hy=>Finset.mem_filter.mpr ⟨mI _,lt_trans (Finset.mem_filter.mp hy).2 hlt⟩,fun he=>by
      have : σ x∈univ.filter (fun y=>y < σ x):=by
       rw[he];exact Finset.mem_filter.mpr ⟨mI _,hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
   exact absurd (Finset.card_lt_card hss) (by rw[hcard x];exact lt_irrefl _)
 · exact heq
 · have hss:univ.filter (fun y=>y<x) ⊂ univ.filter (fun y=>y < σ x) :=
    Finset.ssubset_iff_subset_ne.mpr
     ⟨fun y hy=>Finset.mem_filter.mpr ⟨mI _,lt_trans (Finset.mem_filter.mp hy).2 hgt⟩,fun he=>by
      have:x∈univ.filter (fun y=>y<x):=by rw[he];exact Finset.mem_filter.mpr ⟨mI _,hgt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
   exact absurd (Finset.card_lt_card hss) (by rw[hcard x];exact lt_irrefl _)
private lemma qax (X : mu) (htot : ∀ a b : Fin (X.rank + 1),
      @LE.le _ X.lat.toLE a b ∨ @LE.le _ X.lat.toLE b a) :
    mv (zH X) X:=by
  let lin:mg (Fin (X.rank+1)):=qO X.lat.toPartialOrder htot
  have hid : ∀ a:Fin (X.rank+1),X.aut a=a :=@z0 (Fin (X.rank+1)) lin _ X.aut
  let B:=qr (Fin (X.rank+1)) lin.toPartialOrder
  let linB:mg B:=qO inferInstance (fun a b=>htot a.val b.val)
  let ftB:mi B:=Fintype.ofEquiv _ ⟨qr.mk,qr.val,fun _=>rfl,fun _=>rfl⟩
  let e1:@OrderIso B (Fin (X.rank+1)) linB.toLE _ :=
    (@Fintype.orderIsoFinOfCardEq B linB ftB (X.rank+1) (by
      exact(@Fintype.card_congr B (Fin (X.rank+1)) ftB _
        ⟨qr.val,qr.mk,fun _=>rfl,fun _=>rfl⟩).trans (mL _))).symm
  refine⟨RelIso.mk
    { toFun := fun a => (e1.symm (e1 ⟨a⟩).rev).val
      invFun:=fun a=>(e1.symm (e1 ⟨a⟩).rev).val
      left_inv:=fun a=>mT qr.val ((mT e1.symm ((mT Fin.rev
        (e1.apply_symm_apply _)).trans (Fin.rev_rev _))).trans (e1.symm_apply_apply ⟨a⟩))
      right_inv:=fun a=>mT qr.val ((mT e1.symm ((mT Fin.rev
        (e1.apply_symm_apply _)).trans (Fin.rev_rev _))).trans (e1.symm_apply_apply ⟨a⟩))}
    (fun{a b}=>e1.symm.map_rel_iff.trans (Fin.rev_le_rev.trans
      (@RelIso.map_rel_iff _ _ _ _ e1 ⟨b⟩ ⟨a⟩))),
    fun a=>by
      change (e1.symm (e1 ⟨X.aut a⟩).rev).val=X.aut (e1.symm (e1 ⟨a⟩).rev).val
      rw[hid a,hid _]⟩
private lemma qP {K : Type*} [Lattice K] [mi K] [mh K] (hcard : card K ≤ 4) :
   (∀ x y:K,x≤y∨y≤x)∨mh (K≃om4 2):=by
 classical
 by_cases htot : ∀ x y:K,x≤y∨y≤x
 · exact Or.inl htot
 · right
   push Not at htot
   rcases htot with ⟨a,b,hab,hba⟩
   obtain⟨bot,top,hbt⟩:=zb K;have hne_ab:a≠b:=fun h=>hab (h▸le_rfl)
   have hne_ba:bot≠a:=fun h=>hab (by rw[←h];exact(hbt b).1)
   have hne_bb:bot≠b:=fun h=>hba (by rw[←h];exact(hbt a).1)
   have hne_at:a≠top:=fun h=>hba (h▸(hbt b).2);have hne_bt':b≠top:=fun h=>hab (h▸(hbt a).2)
   have hne_bt:bot≠top:=fun h=>hne_ba (mS (hbt a).1 (h▸(hbt a).2));let S:Finset K:={bot,a,b,top}
   have hSc:S.card=4:=by
    dsimp only[S]
    rw[mJ (by simp[hne_ba,hne_bb,hne_bt]),
     mJ (by simp[hne_ab,hne_at]),
     Finset.card_pair hne_bt']
   have huniv:S=univ:=Finset.eq_univ_of_card S
    (mS (by have:=mU S;omega) (by omega))
   have hmem : ∀ x:K,x=bot∨x=a∨x=b∨x=top:=fun x=>by
    have hx:x∈S:=huniv▸mI x;simpa[S] using hx
   let invF:m4 2→K
    | .bot=>bot
    | .atom 0=>a
    | .atom 1=>b
    | .top=>top
   have hinv_iff : ∀ u v:m4 2,invF u ≤ invF v↔u≤v:=by
    intro u v
    cases u with
    | bot=>exact⟨fun _=>trivial,fun _=>(hbt _).1⟩
    | top=>cases v with
     | top=>exact⟨fun _=>trivial,fun _=>le_rfl⟩
     | bot=>exact⟨fun h=>hne_bt (mS (hbt top).1 h),mR⟩
     | atom j =>
      fin_cases j
      · exact⟨fun h=>hne_at (mS (hbt a).2 h),mR⟩
      · exact⟨fun h=>hne_bt' (mS (hbt b).2 h),mR⟩
    | atom i=>fin_cases i <;> cases v with
     | bot =>
      first
      | exact⟨fun h=>hne_ba (mS (hbt a).1 h),mR⟩
      | exact⟨fun h=>hne_bb (mS (hbt b).1 h),mR⟩
     | top=>exact⟨fun _=>trivial,fun _=>(hbt _).2⟩
     | atom j=>fin_cases j <;>
      first
      | exact⟨fun _=>rfl,fun _=>le_rfl⟩
      | exact⟨fun h=>absurd h hab,fun h=>by cases h⟩
      | exact⟨fun h=>absurd h hba,fun h=>by cases h⟩
   have hbij:mC invF :=
    ⟨fun u v h=>mS ((hinv_iff u v).mp (le_of_eq h)) ((hinv_iff v u).mp (le_of_eq h.symm)),
     fun x=>by
      rcases hmem x with rfl | rfl | rfl | rfl
      · exact⟨.bot,rfl⟩
      · exact⟨.atom 0,rfl⟩
      · exact⟨.atom 1,rfl⟩
      · exact⟨.top,rfl⟩⟩
   exact⟨(RelIso.mk (mP invF hbij) (hinv_iff _ _)).symm⟩

/-- Order-duality involution on `CatTrace Delta2` and its sharp self-duality threshold at core
cardinality `5`: `traceDual` is an involution reversing eventual-image cores and preserving core
cardinality, core period, and fixed-point cardinality; every trace class of core cardinality at
most `4` is fixed by `traceDual`; and at core cardinality `5` there exist non-self-dual classes
of both period `1` and period `2`. -/
theorem trace_duality_involution_and_threshold :
    Function.Involutive traceDual ∧
    (∀ (A : Delta2) (f : A ⟶ A),
      ∃ φ : (EventualCore (f : SimplexGrid A.dims →o SimplexGrid A.dims))ᵒᵈ ≃o
          EventualCore (gridDualFunctor.map f : SimplexGrid A.dims →o SimplexGrid A.dims),
        ∀ u : (EventualCore (f : SimplexGrid A.dims →o SimplexGrid A.dims))ᵒᵈ,
          φ ((eventualCoreMap (f : SimplexGrid A.dims →o SimplexGrid A.dims)).dual u) =
            eventualCoreMap (gridDualFunctor.map f : SimplexGrid A.dims →o SimplexGrid A.dims)
              (φ u)) ∧
    (∀ (z : CatTrace Delta2) (N k : ℕ),
      (HasCoreCard (traceDual z) N ↔ HasCoreCard z N) ∧
      (HasCorePeriod (traceDual z) k ↔ HasCorePeriod z k)) ∧
    (∀ (A : Delta2) (f : A ⟶ A),
      Nat.card { p : SimplexGrid A.dims //
          (show SimplexGrid A.dims →o SimplexGrid A.dims from gridDualFunctor.map f) p = p } =
        Nat.card { p : SimplexGrid A.dims //
          (show SimplexGrid A.dims →o SimplexGrid A.dims from f) p = p }) ∧
    (∀ (z : CatTrace Delta2) (N : ℕ), HasCoreCard z N → N ≤ 4 → traceDual z = z) ∧
    (∃ z₁ z₂ : CatTrace Delta2,
      HasCoreCard z₁ 5 ∧ HasCorePeriod z₁ 1 ∧ traceDual z₁ ≠ z₁ ∧
      HasCoreCard z₂ 5 ∧ HasCorePeriod z₂ 2 ∧ traceDual z₂ ≠ z₂) := by
  have hinv:Function.Involutive traceDual:=fun z=>by
    obtain⟨⟨A,f⟩,rfl⟩:=ms z
    have hdd:gridDualFunctor.map (gridDualFunctor.map f)=f:=by
      let fh:m6 A.dims→om6 A.dims:=f;apply mX;funext p
      change ((fh (p.1.rev.rev,p.2.rev.rev)).1.rev.rev,
        (fh (p.1.rev.rev,p.2.rev.rev)).2.rev.rev)=fh p
      have hrr:(p.1.rev.rev,p.2.rev.rev)=p:=mm (Fin.rev_rev p.1) (Fin.rev_rev p.2)
      exact(mT (fun q:m6 A.dims=>(q.1.rev.rev,q.2.rev.rev))
        (mT fh hrr)).trans (mm (Fin.rev_rev _) (Fin.rev_rev _))
    exact mT (fun g=>traceMap m8 ⟨A,g⟩) hdd
  have hpres : ∀(z:nA m8) (N k : ℕ),(mz (traceDual z) N↔mz z N) ∧
      (m1 (traceDual z) k↔m1 z k):=fun z N k=>by
    simp only[qi,xp];obtain⟨X,hX⟩:=ms (qa z);have hd:=za z;unfold qc qL
    rw[hd,←hX];exact⟨Iff.rfl,Iff.rfl⟩
  have hfix : ∀(A:m8) (f:A⟶A),
      Nat.card { p:m6 A.dims // (show m6 A.dims→om6 A.dims from gridDualFunctor.map f) p=p} =
        Nat.card { p:m6 A.dims // (show m6 A.dims→om6 A.dims from f) p=p}:=fun A f=>by
    let fh:m6 A.dims→om6 A.dims:=f
    refine mN
      { toFun := fun u => ⟨(u.1.1.rev, u.1.2.rev), by
          have hu:((fh (u.1.1.rev,u.1.2.rev)).1.rev,(fh (u.1.1.rev,u.1.2.rev)).2.rev)=u.1:=u.2
          exact mm (Fin.rev_inj.mp (by rw[Fin.rev_rev];exact mT Prod.fst hu))
            (Fin.rev_inj.mp (by rw[Fin.rev_rev];exact mT Prod.snd hu))⟩
        invFun:=fun v=>⟨(v.1.1.rev,v.1.2.rev),by
          change ((fh (v.1.1.rev.rev,v.1.2.rev.rev)).1.rev,
            (fh (v.1.1.rev.rev,v.1.2.rev.rev)).2.rev)=(v.1.1.rev,v.1.2.rev)
          have hrr:(v.1.1.rev.rev,v.1.2.rev.rev)=v.1 :=mm (Fin.rev_rev _) (Fin.rev_rev _)
          rw[hrr,v.2]⟩
        left_inv:=fun _=>mQ (mm (Fin.rev_rev _) (Fin.rev_rev _))
        right_inv:=fun _=>mQ (mm (Fin.rev_rev _) (Fin.rev_rev _))}
  have hle4 : ∀(z:nA m8) (N : ℕ),mz z N→N≤4→traceDual z=z:=by
    intro z N hN h4;rw[qi] at hN;apply qa.injective;rw[za];obtain⟨X,hX⟩:=ms (qa z)
    have hrank:X.rank+1≤4:=by unfold qc at hN;rw[←hX] at hN;change X.rank+1=N at hN;omega
    rw[←hX];apply mt
    let ftB:mi (qf (Fin (X.rank+1)) X.lat) :=Fintype.ofEquiv _ ⟨qf.mk,qf.val,fun _=>rfl,fun _=>rfl⟩
    have hcases:(∀ x y:qf (Fin (X.rank+1)) X.lat,x≤y∨y≤x) ∨mh (qf (Fin (X.rank+1)) X.lat≃om4 2) :=
      @qP (qf (Fin (X.rank+1)) X.lat) inferInstance ftB ⟨⟨0⟩⟩ (by
        rw[@Fintype.card_congr _ (Fin (X.rank+1)) ftB _ ⟨qf.val,qf.mk,fun _=>rfl,fun _=>rfl⟩,mL]
        exact hrank)
    cases hcases with
    | inl htot=>exact qax X (fun a b=>htot ⟨a⟩ ⟨b⟩)
    | inr hφ =>
      rcases hφ with ⟨φ⟩
      let revD:m4 2→m4 2
        | .bot => .top
        | .atom i => .atom i
        | .top => .bot
      have hrev_inv : ∀ u,revD (revD u)=u:=fun u=>by cases u <;> rfl
      have hrev_rel : ∀ u v,revD u≤revD v↔v≤u:=fun u v=>by
        cases u <;> cases v <;> first | exact Iff.rfl | exact eq_comm
      let σD:m4 2≃om4 2 :=
        { toFun := fun u => φ (zn X.lat X.aut (φ.symm u))
          invFun:=fun u => φ ((zn X.lat X.aut).symm (φ.symm u))
          left_inv:=fun u=>by dsimp only;simp
          right_inv:=fun u=>by dsimp only;simp
          map_rel_iff' := φ.map_rel_iff.trans
            ((zn X.lat X.aut).map_rel_iff.trans φ.symm.map_rel_iff)}
      have hrev_comm : ∀ u,revD (σD u) = σD (revD u):=by
        obtain⟨π, hπ⟩:=(ql 2).surjective σD;intro u;rw[←hπ];change revD (qI π u)=qI π (revD u)
        cases u <;> rfl
      refine⟨RelIso.mk
        { toFun := fun a => (φ.symm (revD (φ ⟨a⟩))).val
          invFun:=fun a=>(φ.symm (revD (φ ⟨a⟩))).val
          left_inv:=fun a=>mT qf.val
            ((mT φ.symm ((mT revD (φ.apply_symm_apply _)).trans (hrev_inv _))).trans
              (φ.symm_apply_apply ⟨a⟩))
          right_inv:=fun a=>mT qf.val
            ((mT φ.symm ((mT revD (φ.apply_symm_apply _)).trans (hrev_inv _))).trans
              (φ.symm_apply_apply ⟨a⟩))}
        (fun{a b} => φ.symm.map_rel_iff.trans
          ((hrev_rel _ _).trans (@RelIso.map_rel_iff _ _ _ _ φ ⟨b⟩ ⟨a⟩))),
        fun a=>by
          have h1:revD (φ ⟨X.aut a⟩)=revD (σD (φ ⟨a⟩)) :=
            mT revD (mT φ (mT (zn X.lat X.aut) (φ.symm_apply_apply ⟨a⟩).symm))
          change (φ.symm (revD (φ ⟨X.aut a⟩))).val=X.aut (φ.symm (revD (φ ⟨a⟩))).val
          rw[h1,hrev_comm]
          exact mT qf.val (φ.symm_apply_apply _)⟩
  have hwit : ∃ z₁ z₂:nA m8,mz z₁ 5∧m1 z₁ 1∧traceDual z₁≠z₁ ∧mz z₂ 5∧m1 z₂ 2∧traceDual z₂≠z₂:=by
    let rFun:m6 (2,2)→m6 (2,2):=fun p =>if p=(0,0) then (0,0)
      else (⟨max 1 p.1.1,by have:=p.1.2;omega⟩,⟨max 1 p.2.1,by have:=p.2.2;omega⟩)
    have hr_mono:Monotone rFun:=fun p q hpq=>by
      dsimp only[rFun]
      by_cases hp:p=(0,0)
      · rw[if_pos hp];exact⟨mV _,mV _⟩
      · have hq:q≠(0,0):=fun h=>hp (mS (h▸hpq) (show ((0,0):m6 (2,2))≤p from ⟨mV _,mV _⟩))
        rw[if_neg hp,if_neg hq];have h1:p.1.1≤q.1.1:=hpq.1;have h2:p.2.1≤q.2.1:=hpq.2
        exact⟨Fin.le_def.mpr (by dsimp;omega),Fin.le_def.mpr (by dsimp;omega)⟩
    let f₁:m6 (2,2)→om6 (2,2):=⟨rFun,hr_mono⟩
    let f₂:m6 (2,2)→om6 (2,2) :=(gridSwap 2).toOrderEmbedding.toOrderHom.comp f₁
    let S5:m6 (2,2)→Prop:=fun p =>p=(0,0)∨(1≤p.1.1∧1≤p.2.1)
    have hr_fix : ∀ p,rFun p=p↔S5 p:=fun p=>by
      dsimp only[rFun,S5]
      by_cases hp:p=(0,0)
      · rw[if_pos hp];exact⟨fun _=>Or.inl hp,fun _=>hp.symm⟩
      · rw[if_neg hp]
        refine⟨fun h=>Or.inr
            ⟨by have:=mT (fun q:m6 (2,2)=>q.1.1) h;dsimp at this;omega,
              by have:=mT (fun q:m6 (2,2)=>q.2.1) h;dsimp at this;omega⟩,
          fun h=>h.elim (fun h0=>absurd h0 hp) fun⟨h1,h2⟩ =>
            mm (me (by dsimp;omega)) (me (by dsimp;omega))⟩
    have hr_im : ∀ p,S5 (rFun p):=fun p=>by
      dsimp only[rFun,S5]
      split_ifs with hp
      · exact Or.inl rfl
      · exact Or.inr ⟨le_max_left _ _,le_max_left _ _⟩
    have hcore₁ : ∀ p,(∀ k, ∃ y,(f₁^[k]) y=p)↔S5 p:=fun p =>
      ⟨fun h=>by obtain⟨y,rfl⟩:=h 1;exact hr_im y,
        fun hp k=>⟨p,by
          have hf:f₁ p=p:=(hr_fix p).mpr hp
          induction k with
          | zero=>rfl
          | succ t ih=>rw[mA,ih,hf]⟩⟩
    have hf₂_swap : ∀ p,S5 p→f₂ p=(p.2,p.1):=fun p hp =>mT (gridSwap 2) ((hr_fix p).mpr hp)
    have hS5_sw : ∀ p,S5 p→S5 (p.2,p.1):=fun p hp =>
      hp.elim (fun h=>Or.inl (mm (mT Prod.snd h) (mT Prod.fst h))) (fun⟨h1,h2⟩=>Or.inr ⟨h2,h1⟩)
    have hback₂ : ∀ k p,S5 p → ∃ y,(f₂^[k]) y=p:=fun k=>by
      induction k with
      | zero=>exact fun p _=>⟨p,rfl⟩
      | succ _ ih =>
        intro p hp;obtain⟨y,hy⟩:=ih (p.2,p.1) (hS5_sw p hp)
        exact⟨y,by rw[mA,hy,hf₂_swap _ (hS5_sw p hp)]⟩
    have hcore₂ : ∀ p,(∀ k, ∃ y,(f₂^[k]) y=p)↔S5 p:=fun p =>
      ⟨fun h=>by obtain⟨y,rfl⟩:=h 1;exact hS5_sw _ (hr_im y),fun hp k=>hback₂ k p hp⟩
    let emb5:Fin 5→m6 (2,2)
      | 0=>(0,0)
      | 1=>(1,1)
      | 2=>(2,1)
      | 3=>(1,2)
      | 4=>(2,2)
    have hemb5_mem : ∀ i:Fin 5,S5 (emb5 i):=fun i=>by
      fin_cases i <;>
        first | exact Or.inl rfl | exact Or.inr ⟨by dsimp [emb5]; omega, by dsimp [emb5]; omega⟩
    have hemb5_bij:mC (fun i:Fin 5=>(⟨emb5 i,hemb5_mem i⟩:{p // S5 p})):=by
      exact⟨fun i j h=>by
          have hv:=mT Subtype.val h
          fin_cases i <;> fin_cases j <;> (first | rfl | cases hv),
        fun⟨⟨a,b⟩,hs⟩=>by
          fin_cases a <;> fin_cases b
          · exact⟨0,rfl⟩
          · rcases hs with h | ⟨h1,_⟩
            · cases h
            · exact mR (mO 0 h1)
          · rcases hs with h | ⟨h1,_⟩
            · cases h
            · exact mR (mO 0 h1)
          · rcases hs with h | ⟨_,h2⟩
            · cases h
            · exact mR (mO 0 h2)
          · exact⟨1,rfl⟩
          · exact⟨3,rfl⟩
          · rcases hs with h | ⟨_,h2⟩
            · cases h
            · exact mR (mO 0 h2)
          · exact⟨2,rfl⟩
          · exact⟨4,rfl⟩⟩
    have hcardS5:Nat.card {p // S5 p}=5:=by rw[←mN (mP _ hemb5_bij),Nat.card_fin]
    have hcard₁:Nat.card (EventualCore f₁)=5:=by
      refine(mN
        { toFun := fun u => ⟨u.1, (hcore₁ u.1).mp u.2⟩
          invFun:=fun v=>⟨v.1,(hcore₁ v.1).mpr v.2⟩
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl}).trans hcardS5
    have hcard₂:Nat.card (EventualCore f₂)=5:=by
      refine(mN
        { toFun := fun u => ⟨u.1, (hcore₂ u.1).mp u.2⟩
          invFun:=fun v=>⟨v.1,(hcore₂ v.1).mpr v.2⟩
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl}).trans hcardS5
    have hper₁:m1 (traceMap m8 ⟨⟨(2,2)⟩,f₁⟩) 1:=by
      rw[xp,←zZ,xN];exact mX _ _ (funext fun u=>mQ ((hr_fix u.1).mpr ((hcore₁ u.1).mp u.2)))
    have hper₂:m1 (traceMap m8 ⟨⟨(2,2)⟩,f₂⟩) 2:=by
      rw[xp,xu];apply orderOf_eq_prime
      · apply Equiv.ext;intro u;apply mQ
        have hs:=(hcore₂ u.1).mp u.2;change f₂ (f₂ u.1)=u.1
        rw[hf₂_swap u.1 hs,hf₂_swap _ (hS5_sw u.1 hs)]
      · intro h1
        have h21:S5 (2,1):=Or.inr ⟨show 1≤2 by omega,le_rfl⟩
        have hu:=mT (fun π : mb (EventualCore f₂) =>(π ⟨(2,1),(hcore₂ (2,1)).mpr h21⟩).1.1.1) h1
        change (1 : ℕ)=2 at hu;omega
    have hnot_sd : ∀(g:m6 (2,2)→om6 (2,2)),(∀ p,(∀ k, ∃ y,(g^[k]) y=p)↔S5 p) →
        traceDual (traceMap m8 ⟨⟨(2,2)⟩,g⟩)≠traceMap m8 ⟨⟨(2,2)⟩,g⟩:=by
      intro g hcg heq;obtain⟨_,_,_,hmo_iff,_⟩:=mathoverflow_485521
      obtain⟨θ, _⟩:=(hmo_iff _ _).mp heq
      let ψ : (EventualCore g)ᵒᵈ ≃o EventualCore g:=(zU g).trans θ
      let u11:EventualCore g:=⟨(1,1),(hcg (1,1)).mpr (Or.inr ⟨le_rfl,le_rfl⟩)⟩
      let u22:EventualCore g :=
        ⟨(2,2),(hcg (2,2)).mpr (Or.inr ⟨show 1≤2 by omega,show 1≤2 by omega⟩)⟩
      have hcut11 : ∀ w:EventualCore g,w=⟨(0,0),(hcg _).mpr (Or.inl rfl)⟩∨u11≤w:=by
        intro w
        rcases (hcg w.1).mp w.2 with h0 | ⟨h1,h2⟩
        · exact Or.inl (mQ h0)
        · exact Or.inr ⟨h1,h2⟩
      let w0 := ψ.symm u11
      have hw0_ne_top:OrderDual.ofDual w0≠u22:=fun h=>by
        have htop : ∀ v:(EventualCore g)ᵒᵈ, w0≤v:=fun v=>by
          change OrderDual.ofDual v≤OrderDual.ofDual w0;rw[h];exact⟨mW _,mW _⟩
        have h1 := ψ.monotone (htop (ψ.symm ⟨(0,0),(hcg _).mpr (Or.inl rfl)⟩))
        rw[ψ.apply_symm_apply, ψ.apply_symm_apply] at h1
        have:(1 : ℕ)≤0:=h1.1;omega
      have h21_or_12 : ∀ v:EventualCore g,v=u22∨v≤OrderDual.ofDual w0:=fun v=>by
        rcases hcut11 (ψ (OrderDual.toDual v)) with h0 | hle
        · left
          have hv:OrderDual.toDual v = ψ.symm ⟨(0,0),(hcg _).mpr (Or.inl rfl)⟩ :=
            ψ.injective (h0.trans (ψ.apply_symm_apply _).symm)
          have hge:u22≤v:=by
            change OrderDual.toDual v≤OrderDual.toDual u22
            rw[hv, ← ψ.map_rel_iff, ψ.apply_symm_apply];exact⟨mV _,mV _⟩
          exact mQ (mS (show v.1≤u22.1 from ⟨mW _,mW _⟩) hge)
        · right
          change w0≤OrderDual.toDual v;rw[← ψ.map_rel_iff, ψ.apply_symm_apply];exact hle
      let u21:EventualCore g:=⟨(2,1),(hcg _).mpr (Or.inr ⟨show 1≤2 by omega,le_rfl⟩)⟩
      let u12:EventualCore g:=⟨(1,2),(hcg _).mpr (Or.inr ⟨le_rfl,show 1≤2 by omega⟩)⟩
      have hl21:u21≤OrderDual.ofDual w0:=(h21_or_12 u21).resolve_left (fun h=>by
          have:=mT (fun t:EventualCore g=>t.1.2.1) h;change 1=2 at this;omega)
      have hl12:u12≤OrderDual.ofDual w0:=(h21_or_12 u12).resolve_left (fun h=>by
          have:=mT (fun t:EventualCore g=>t.1.1.1) h;change 1=2 at this;omega)
      exact hw0_ne_top (mQ (mS (show (OrderDual.ofDual w0).1≤u22.1 from ⟨mW _,mW _⟩)
        (show u22.1≤(OrderDual.ofDual w0).1 from ⟨hl21.1,hl12.2⟩)))
    exact⟨traceMap m8 ⟨⟨(2,2)⟩,f₁⟩,traceMap m8 ⟨⟨(2,2)⟩,f₂⟩,
      ⟨2,2,f₁,rfl,hcard₁⟩,hper₁,hnot_sd f₁ hcore₁,
      ⟨2,2,f₂,rfl,hcard₂⟩,hper₂,hnot_sd f₂ hcore₂⟩
  exact⟨hinv,fun A f=>⟨zU _,x0 _⟩,hpres,hfix,hle4,hwit⟩

/-- Block-diagonal coalesced vertical sum of two grid endomorphisms `f_1` on `[n_1] x [m_1]` and
`f_2` on `[n_2] x [m_2]`, acting on `[n_1 + n_2] x [m_1 + m_2]` by placing `f_2` on the upper box
`[n_1, n_1 + n_2] x [m_1, m_1 + m_2]` and clamping its complement onto `[0, n_1] x [0, m_1]`
before applying `f_1`. -/
def gridCoalesce {n₁ m₁ n₂ m₂ : ℕ}
    (f₁ : SimplexGrid (n₁, m₁) →o SimplexGrid (n₁, m₁))
    (f₂ : SimplexGrid (n₂, m₂) →o SimplexGrid (n₂, m₂)) :
    SimplexGrid (n₁ + n₂, m₁ + m₂) →o SimplexGrid (n₁ + n₂, m₁ + m₂) where
  toFun p :=
    if h : n₁ ≤ p.1.1 ∧ m₁ ≤ p.2.1 then
      let q := f₂ (⟨p.1.1 - n₁, Nat.sub_lt_left_of_lt_add h.1
          (Nat.lt_of_lt_of_eq p.1.2 (Nat.add_assoc n₁ n₂ 1))⟩,
        ⟨p.2.1 - m₁, Nat.sub_lt_left_of_lt_add h.2
          (Nat.lt_of_lt_of_eq p.2.2 (Nat.add_assoc m₁ m₂ 1))⟩)
      (⟨n₁ + q.1.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.1.2 n₁)
          (Nat.add_assoc n₁ n₂ 1).symm⟩,
        ⟨m₁ + q.2.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2.2 m₁)
          (Nat.add_assoc m₁ m₂ 1).symm⟩)
    else
      let q := f₁ (⟨min p.1.1 n₁, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
        ⟨min p.2.1 m₁, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (⟨q.1.1, Nat.lt_of_lt_of_le q.1.2 (Nat.succ_le_succ (Nat.le_add_right n₁ n₂))⟩,
        ⟨q.2.1, Nat.lt_of_lt_of_le q.2.2 (Nat.succ_le_succ (Nat.le_add_right m₁ m₂))⟩)
  monotone' a b hab :=
    let ha1 : a.1.1 ≤ b.1.1 := hab.1
    let ha2 : a.2.1 ≤ b.2.1 := hab.2
    dite (n₁ ≤ a.1.1 ∧ m₁ ≤ a.2.1)
      (fun ha =>
        have hb : n₁ ≤ b.1.1 ∧ m₁ ≤ b.2.1 := ⟨Nat.le_trans ha.1 ha1, Nat.le_trans ha.2 ha2⟩
        have hq := f₂.monotone (show
          (⟨a.1.1 - n₁, _⟩, ⟨a.2.1 - m₁, _⟩) ≤ (⟨b.1.1 - n₁, _⟩, ⟨b.2.1 - m₁, _⟩) from
          ⟨Fin.le_def.mpr (Nat.sub_le_sub_right ha1 n₁),
            Fin.le_def.mpr (Nat.sub_le_sub_right ha2 m₁)⟩)
        @Eq.substr _ (fun x => x ≤ _) _ _ (dif_pos ha)
          (@Eq.substr _ (fun y => _ ≤ y) _ _ (dif_pos hb)
            ⟨Fin.le_def.mpr (Nat.add_le_add_left hq.1 n₁),
              Fin.le_def.mpr (Nat.add_le_add_left hq.2 m₁)⟩))
      (fun ha =>
        dite (n₁ ≤ b.1.1 ∧ m₁ ≤ b.2.1)
          (fun hb =>
            @Eq.substr _ (fun x => x ≤ _) _ _ (dif_neg ha)
              (@Eq.substr _ (fun y => _ ≤ y) _ _ (dif_pos hb)
                ⟨Fin.le_def.mpr (Nat.le_trans (Nat.le_of_lt_succ (f₁ _).1.2)
                    (Nat.le_add_right n₁ _)),
                  Fin.le_def.mpr (Nat.le_trans (Nat.le_of_lt_succ (f₁ _).2.2)
                    (Nat.le_add_right m₁ _))⟩))
          (fun hb =>
            have hq := f₁.monotone (show
              (⟨min a.1.1 n₁, _⟩, ⟨min a.2.1 m₁, _⟩) ≤ (⟨min b.1.1 n₁, _⟩, ⟨min b.2.1 m₁, _⟩) from
              ⟨Fin.le_def.mpr (min_le_min_right n₁ ha1),
                Fin.le_def.mpr (min_le_min_right m₁ ha2)⟩)
            @Eq.substr _ (fun x => x ≤ _) _ _ (dif_neg ha)
              (@Eq.substr _ (fun y => _ ≤ y) _ _ (dif_neg hb) ⟨hq.1, hq.2⟩)))

/-- Monoid irreducibility: a non-identity element with no nontrivial binary factorization. -/
def IsMonoidAtom {M : Type*} [Monoid M] (u : M) : Prop :=
  u ≠ 1 ∧ ∀ a b : M, u = a * b → a = 1 ∨ b = 1

/-- Vertical indecomposability of a finite poset: cardinality at least `2` and no interior
cut-point (every element comparable to all of `K` is either minimum or maximum). -/
def IsVerticallyIndecompPoset (K : Type*) [PartialOrder K] : Prop :=
  2 ≤ Nat.card K ∧
    ∀ c : K, (∀ x : K, x ≤ c ∨ c ≤ x) → (∀ x : K, c ≤ x) ∨ (∀ x : K, x ≤ c)
private abbrev my := IsVerticallyIndecompPoset

private lemma zS {K : Type*} [mf K] [Finite K]
    (σ : K ≃o K) {c : K} (hc : ∀ x : K, x ≤ c ∨ c ≤ x) : σ c=c:=by
 classical
 let C:={u:K // ∀ x:K,x≤u∨u≤x};let linC:mg C:=qO inferInstance (fun u v=>(u.2 v.1).symm)
 have hm : ∀(τ : K≃oK) (u:C) (x:K),x ≤ τ u.1 ∨ τ u.1≤x:=fun τ u x =>
  (u.2 (τ.symm x)).imp (fun h=>by simpa using τ.monotone h)
   (fun h=>by simpa using τ.monotone h)
 let σC:@OrderIso C C linC.toLE linC.toLE:=RelIso.mk
  ⟨fun u=>⟨σ u.1,hm σ u⟩,fun u=>⟨σ.symm u.1,hm σ.symm u⟩,fun u=>mQ (σ.symm_apply_apply u.1),
   fun u=>mQ (σ.apply_symm_apply u.1)⟩ σ.map_rel_iff
 exact mT Subtype.val (@z0 C linC inferInstance σC ⟨c,hc⟩)
private def qal {Z : Type*} [mf Z] (σZ : Z ≃o Z) {K₁ : Type*} [mf K₁] (σ₁ : K₁ ≃o K₁)
    {K₂ : Type*} [mf K₂] (σ₂ : K₂ ≃o K₂) (c : Z) : Prop :=
 (∀ z:Z,z≤c∨c≤z) ∧
 (∃ φ₁:K₁≃o{z:Z // z≤c}, ∀ x,(φ₁ (σ₁ x)).1 = σZ (φ₁ x).1) ∧
 (∃ φ₂:K₂≃o{z:Z // c≤z}, ∀ y,(φ₂ (σ₂ y)).1 = σZ (φ₂ y).1)
private lemma qaj {Z W : Type*} [mf Z] [mf W] [Finite Z] [Finite W] (σZ : Z ≃o Z) (σW : W ≃o W)
    {K₁ L₁ K₂ L₂ : Type*} [mf K₁] [mf L₁]
    [mf K₂] [mf L₂]
    (σ₁ : K₁ ≃o K₁) (τ₁ : L₁ ≃o L₁) (σ₂ : K₂ ≃o K₂) (τ₂ : L₂ ≃o L₂)
    {c : Z} {d : W}
    (hZ : qal σZ σ₁ σ₂ c) (hW : qal σW τ₁ τ₂ d)
    (α₁ : K₁ ≃o L₁) (hα₁ : ∀ x, α₁ (σ₁ x) = τ₁ (α₁ x))
    (α₂ : K₂ ≃o L₂) (hα₂ : ∀ y, α₂ (σ₂ y) = τ₂ (α₂ y)) :
    ∃ ψ : Z≃oW, ψ c=d ∧ ∀ z, ψ (σZ z) = σW (ψ z):=by
  classical
  rcases hZ with ⟨hc,⟨φ₁,hφ₁⟩,⟨φ₂,hφ₂⟩⟩
  rcases hW with ⟨hd,⟨ξ₁,hξ₁⟩,⟨ξ₂,hξ₂⟩⟩
  let β₁:{z:Z // z≤c}≃o{w:W // w≤d}:=(φ₁.symm.trans α₁).trans ξ₁
  let β₂:{z:Z // c≤z}≃o{w:W // d≤w}:=(φ₂.symm.trans α₂).trans ξ₂
  have hβ₁_top : β₁ ⟨c,le_rfl⟩=⟨d,le_rfl⟩:=mS (β₁ _).2
    (by have h := β₁.monotone (show β₁.symm ⟨d, le_rfl⟩ ≤ ⟨c, le_rfl⟩ from (β₁.symm _).2)
        rwa[β₁.apply_symm_apply] at h)
  have hβ₂_bot : β₂ ⟨c,le_rfl⟩=⟨d,le_rfl⟩:=mS
    (by have h := β₂.monotone (show ⟨c, le_rfl⟩ ≤ β₂.symm ⟨d, le_rfl⟩ from (β₂.symm _).2)
        rwa[β₂.apply_symm_apply] at h) (β₂ _).2
  have hcf:=zS σZ hc
  have hle1 : ∀ u:{z:Z // z≤c}, σZ u.1≤c:=fun u=>by have := σZ.monotone u.2;rwa[hcf] at this
  have hle2 : ∀ v:{z:Z // c≤z},c ≤ σZ v.1:=fun v=>by have := σZ.monotone v.2;rwa[hcf] at this
  have hβ₁_c : ∀ u:{z:Z // z≤c},(β₁ ⟨σZ u.1,hle1 u⟩).1 = σW (β₁ u).1:=fun u=>by
    obtain⟨x,rfl⟩ := φ₁.surjective u
    have hs:(⟨σZ (φ₁ x).1,hle1 (φ₁ x)⟩:{z // z≤c}) = φ₁ (σ₁ x) :=mQ (hφ₁ x).symm
    change (ξ₁ (α₁ (φ₁.symm ⟨σZ (φ₁ x).1,hle1 (φ₁ x)⟩))).1 = σW (ξ₁ (α₁ (φ₁.symm (φ₁ x)))).1
    rw[hs, φ₁.symm_apply_apply, φ₁.symm_apply_apply,hα₁,hξ₁]
  have hβ₂_c : ∀ v:{z:Z // c≤z},(β₂ ⟨σZ v.1,hle2 v⟩).1 = σW (β₂ v).1:=fun v=>by
    obtain⟨y,rfl⟩ := φ₂.surjective v
    have hs:(⟨σZ (φ₂ y).1,hle2 (φ₂ y)⟩:{z // c≤z}) = φ₂ (σ₂ y) :=mQ (hφ₂ y).symm
    change (ξ₂ (α₂ (φ₂.symm ⟨σZ (φ₂ y).1,hle2 (φ₂ y)⟩))).1 = σW (ξ₂ (α₂ (φ₂.symm (φ₂ y)))).1
    rw[hs, φ₂.symm_apply_apply, φ₂.symm_apply_apply,hα₂,hξ₂]
  let toF:Z→W:=fun z=>if h:z≤c then (β₁ ⟨z,h⟩).1 else (β₂ ⟨z,(hc z).resolve_left h⟩).1
  let frF:W→Z:=fun w=>if h:w≤d then (β₁.symm ⟨w,h⟩).1 else (β₂.symm ⟨w,(hd w).resolve_left h⟩).1
  have hli:Function.LeftInverse frF toF:=fun z=>by
    dsimp only[toF]
    by_cases h:z≤c
    · rw[dif_pos h];dsimp only[frF];rw[dif_pos (β₁ ⟨z,h⟩).2, β₁.symm_apply_apply]
    · rw[dif_neg h];dsimp only[frF]
      have hnd : ¬(β₂ ⟨z,(hc z).resolve_left h⟩).1≤d:=fun hle=>h (by
        have:(β₂ ⟨z,(hc z).resolve_left h⟩) ≤ β₂ ⟨c,le_rfl⟩:=by rw[hβ₂_bot];exact hle
        exact β₂.map_rel_iff.mp this)
      rw[dif_neg hnd, β₂.symm_apply_apply]
  have hri:Function.RightInverse frF toF:=fun w=>by
    dsimp only[frF]
    by_cases h:w≤d
    · rw[dif_pos h];dsimp only[toF];rw[dif_pos (β₁.symm ⟨w,h⟩).2, β₁.apply_symm_apply]
    · rw[dif_neg h];dsimp only[toF]
      have hnc : ¬(β₂.symm ⟨w,(hd w).resolve_left h⟩).1≤c:=fun hle=>h (by
        have := β₂.monotone (show β₂.symm ⟨w,(hd w).resolve_left h⟩≤⟨c,le_rfl⟩ from hle)
        rw[β₂.apply_symm_apply,hβ₂_bot] at this;exact this)
      rw[dif_neg hnc, β₂.apply_symm_apply]
  refine⟨RelIso.mk ⟨toF,frF,hli,hri⟩ (fun{a b}=>by
      change toF a≤toF b↔a≤b;dsimp only[toF]
      by_cases ha:a≤c <;> by_cases hb:b≤c
      · rw[dif_pos ha,dif_pos hb];exact β₁.map_rel_iff
      · rw[dif_pos ha,dif_neg hb];exact⟨fun _=>mj ha ((hc b).resolve_left hb),
          fun _=>mj (β₁ ⟨a,ha⟩).2 (β₂ ⟨b,_⟩).2⟩
      · rw[dif_neg ha,dif_pos hb];refine⟨fun h=>mR (ha ?_),fun h=>mR (ha (mj h hb))⟩
        have hdle : β₂ ⟨a,(hc a).resolve_left ha⟩ ≤ β₂ ⟨c,le_rfl⟩ :=
          Subtype.mk_le_mk.mpr (mj h (mj (β₁ ⟨b,hb⟩).2 (le_of_eq (mT Subtype.val hβ₂_bot).symm)))
        exact β₂.map_rel_iff.mp hdle
      · rw[dif_neg ha,dif_neg hb];exact β₂.map_rel_iff),
    by change toF c=d;dsimp only[toF];rw[dif_pos le_rfl,hβ₁_top],
    fun z=>by
      have hiff : σZ z≤c↔z≤c :=⟨fun h => σZ.map_rel_iff.mp (hcf.symm▸h),fun h=>hcf ▸ σZ.monotone h⟩
      change toF (σZ z) = σW (toF z);dsimp only[toF];by_cases h:z≤c
      · rw[dif_pos (hiff.mpr h),dif_pos h];exact hβ₁_c ⟨z,h⟩
      · rw[dif_neg (h∘hiff.mp),dif_neg h];exact hβ₂_c ⟨z,(hc z).resolve_left h⟩⟩
private abbrev qn (X : mu) := qf (Fin (X.rank+1)) X.lat
private def qaZ (X : mu) : qn X≃Fin (X.rank+1) :=⟨qf.val,qf.mk,fun _=>rfl,fun _=>rfl⟩
private instance (X : mu) : mi (qn X) :=Fintype.ofEquiv (Fin (X.rank+1)) (qaZ X).symm
private lemma xB (X : mu) : card (qn X)=X.rank+1:=by
 rw[mK (qaZ X),mL]
private lemma zE (X : mu) : mv X X :=⟨RelIso.refl _,fun _=>rfl⟩
private lemma qa3 {X Y : mu} (h : mv X Y) : mv Y X:=by
 rcases h with ⟨φ, hφ⟩
 refine⟨@RelIso.symm _ _ X.lat.toLE.le Y.lat.toLE.le φ, fun b => φ.toEquiv.injective ?_⟩
 exact(φ.toEquiv.right_inv (Y.aut b)).trans
  ((mT Y.aut (φ.toEquiv.right_inv b).symm).trans (hφ (φ.toEquiv.symm b)).symm)
private def qv (X : mu) : qn X≃oqn X:=zn X.lat X.aut
private def qaf (Z X Y : mu) (c : qn Z) : Prop :=qal (qv Z) (qv X) (qv Y) c
private lemma xO {X Y : mu} (ψ : qn X ≃o qn Y)
    (hψ : ∀ a : qn X, ψ (qv X a) = qv Y (ψ a)) : mv X Y :=
 ⟨RelIso.mk ⟨fun a=>(ψ ⟨a⟩).val,fun b=>(ψ.symm ⟨b⟩).val,fun a=>mT qf.val (ψ.symm_apply_apply ⟨a⟩),
   fun b=>mT qf.val (ψ.apply_symm_apply ⟨b⟩)⟩ (fun{_ _} => ψ.map_rel_iff),
  fun a=>mT qf.val (hψ ⟨a⟩)⟩
private lemma xd {Z W X₁ X₂ Y₁ Y₂ : mu} {c : qn Z} {d : qn W}
    (hZ : qaf Z X₁ Y₁ c) (hW : qaf W X₂ Y₂ d)
    (hX : mv X₁ X₂) (hY : mv Y₁ Y₂) :
  mv Z W:=by
 rcases hX with ⟨φ, hφ⟩;rcases hY with ⟨ξ, hξ⟩
 let toB : ∀{A B:mu},@OrderIso (Fin (A.rank+1)) (Fin (B.rank+1)) A.lat.toLE B.lat.toLE →
   (qn A≃oqn B):=fun α =>
  RelIso.mk ⟨fun a=>⟨α a.val⟩,fun b=>⟨α.toEquiv.symm b.val⟩,
   fun a=>mT qf.mk (α.toEquiv.left_inv a.val),
   fun b=>mT qf.mk (α.toEquiv.right_inv b.val)⟩ (fun{_ _} => α.map_rel_iff)
 obtain⟨ψ, _,hψ⟩:=qaj (qv Z) (qv W) (qv X₁) (qv X₂) (qv Y₁) (qv Y₂) hZ hW
  (toB φ) (fun a=>mT qf.mk (hφ a.val))
  (toB ξ) (fun b=>mT qf.mk (hξ b.val))
 exact xO ψ hψ
private noncomputable def qa4 (X : mu) (P : qn X → Prop) (hne : mh { u : qn X // P u })
    (hsup : ∀ a b : qn X, P a → P b → P (a ⊔ b))
    (hinf : ∀ a b : qn X, P a → P b → P (a ⊓ b))
    (haut : ∀ a : qn X, P a ↔ P (qv X a)) :
    Σ' (Y:mu), ∃ φ : qn Y≃o{u:qn X // P u}, ∀ y:qn Y,(φ (qv Y y)).1=qv X (φ y).1:=by
  classical
  let S:={u:qn X // P u}
  let latS:Lattice S :=
    { (inferInstance:mf S) with
      sup:=fun a b=>⟨a.1⊔b.1,hsup a.1 b.1 a.2 b.2⟩
      le_sup_left:=fun a b=>@le_sup_left (qn X) _ a.1 b.1
      le_sup_right:=fun a b=>@le_sup_right (qn X) _ a.1 b.1
      sup_le:=fun a b c=>@sup_le (qn X) _ a.1 b.1 c.1
      inf:=fun a b=>⟨a.1⊓b.1,hinf a.1 b.1 a.2 b.2⟩
      inf_le_left:=fun a b=>@inf_le_left (qn X) _ a.1 b.1
      inf_le_right:=fun a b=>@inf_le_right (qn X) _ a.1 b.1
      le_inf:=fun a b c=>@le_inf (qn X) _ a.1 b.1 c.1}
  let r:=card S-1
  have hc:card S=card (Fin (r+1)):=by rw[mL];have:=@Fintype.card_pos S _ hne;omega
  let e:S≃Fin (r+1):=Fintype.equivOfCardEq hc;let latF:Lattice (Fin (r+1)):=@zw S _ latS e
  let Y:mu :=
    { rank := r, lat := latF,
      dim:=@qd _ _ latF.toPartialOrder X.lat.toPartialOrder
        ⟨⟨fun a=>(e.symm a).1.val,fun _ _ h=>e.symm.injective (mQ (mT qf.mk h))⟩,Iff.rfl⟩ X.dim,
      aut:=RelIso.mk
        ⟨fun a=>e ⟨qv X (e.symm a).1,(haut _).mp (e.symm a).2⟩,
          fun a=>e ⟨(qv X).symm (e.symm a).1,(haut _).mpr (by simpa using (e.symm a).2)⟩,
          fun a=>by dsimp only;simp,fun a=>by dsimp only;simp⟩
        (fun{a b}=>by
          change (e.symm (e _)).1≤(e.symm (e _)).1↔(e.symm a).1≤(e.symm b).1
          rw[e.symm_apply_apply,e.symm_apply_apply];exact(qv X).map_rel_iff)}
  exact⟨Y,RelIso.mk ⟨fun y=>e.symm y.val,fun u=>⟨e u⟩,
      fun y=>mT qf.mk (e.apply_symm_apply y.val),e.symm_apply_apply⟩ Iff.rfl,
    fun y=>mT Subtype.val
      (e.symm_apply_apply ⟨qv X (e.symm y.val).1,(haut _).mp (e.symm y.val).2⟩)⟩
private lemma qaF (Z : mu) (c : qn Z) (hc : ∀ z : qn Z, z ≤ c ∨ c ≤ z) : ∃ X Y:mu,qaf Z X Y c:=by
 have hcf:qv Z c=c:=zS (qv Z) hc
 obtain⟨X, φ₁,h₁⟩:=qa4 Z (· ≤ c) ⟨⟨c,le_rfl⟩⟩ (fun _ _=>sup_le) (fun _ _ h1 _=>mj inf_le_left h1)
  (fun _=>⟨fun h=>hcf▸(qv Z).monotone h,fun h=>(qv Z).map_rel_iff.mp (hcf.symm▸h)⟩)
 obtain⟨Y, φ₂,h₂⟩:=qa4 Z (c ≤ ·) ⟨⟨c,le_rfl⟩⟩ (fun _ _ h1 _=>mj h1 le_sup_left) (fun _ _=>le_inf)
  (fun _=>⟨fun h=>hcf▸(qv Z).monotone h,fun h=>(qv Z).map_rel_iff.mp (hcf.symm▸h)⟩)
 exact⟨X,Y,hc,⟨φ₁,h₁⟩,⟨φ₂,h₂⟩⟩
private lemma qaQ (X Y : mu) : ∃(Z:mu) (c:qn Z),Z.rank=X.rank+Y.rank∧qaf Z X Y c:=by
  classical
  have _:mh (qn Y):=⟨⟨0⟩⟩;have _:mh (qn X):=⟨⟨0⟩⟩;obtain⟨botY,_,hbY⟩:=zb (qn Y)
  obtain⟨botX,topX,hbX⟩:=zb (qn X);have hby_f:qv Y botY=botY:=zS (qv Y) (fun u=>Or.inr (hbY u).1)
  have htx_f:qv X topX=topX:=zS (qv X) (fun u=>Or.inl (hbX u).2);let V:=qn X⊕{y:qn Y // y≠botY}
  let vLE:V→V→Prop
    | Sum.inl a,Sum.inl b=>a≤b
    | Sum.inl _,Sum.inr _=>True
    | Sum.inr _,Sum.inl _=>False
    | Sum.inr u,Sum.inr v=>u.1≤v.1
  let poV:mf V :=
    { le := vLE, lt := fun a b => vLE a b ∧ ¬ vLE b a, lt_iff_le_not_ge := fun _ _ => Iff.rfl,
      le_refl:=fun a=>by cases a <;> exact le_rfl,
      le_trans:=fun a b c h1 h2=>by
        cases a <;> cases b <;> cases c
        · exact @le_trans (qn X) _ _ _ _ h1 h2
        · exact trivial
        · exact mR h2
        · exact trivial
        · exact mR h1
        · exact mR h1
        · exact mR h2
        · exact @le_trans (qn Y) _ _ _ _ h1 h2,
      le_antisymm:=fun a b h1 h2=>by
        cases a <;> cases b
        · exact mT Sum.inl (@le_antisymm (qn X) _ _ _ h1 h2)
        · exact mR h2
        · exact mR h1
        · exact mT Sum.inr (mQ (@le_antisymm (qn Y) _ _ _ h1 h2))}
  let latV:Lattice V:=zs poV (Sum.inl botX)
    (fun w=>by cases w with | inl a=>exact(hbX a).1 | inr _=>exact trivial)
    (fun a b=>by
      cases a with
      | inl x=>cases b with
        | inl y=>exact⟨Sum.inl (x⊔y),@le_sup_left (qn X) _ x y,
            @le_sup_right (qn X) _ x y,fun c h1 h2=>by
              cases c with | inl z=>exact @sup_le (qn X) _ x y z h1 h2 | inr _=>trivial⟩
        | inr v=>exact⟨Sum.inr v,trivial,@le_refl (qn Y) _ v.1,fun c _ h2=>by
            cases c with | inl _=>exact mR h2 | inr _=>exact h2⟩
      | inr u=>cases b with
        | inl _=>exact⟨Sum.inr u,@le_refl (qn Y) _ u.1,trivial,fun c h1 _=>by
            cases c with | inl _=>exact mR h1 | inr _=>exact h1⟩
        | inr v =>
          have hne:u.1⊔v.1≠botY:=fun h=>u.2 (@le_antisymm (qn Y) _ _ _
            (mj (@le_sup_left (qn Y) _ u.1 v.1) (le_of_eq h)) (hbY u.1).1)
          exact⟨Sum.inr ⟨u.1⊔v.1,hne⟩,@le_sup_left (qn Y) _ u.1 v.1,
            @le_sup_right (qn Y) _ u.1 v.1,fun c h1 h2=>by
              cases c with
              | inl _=>exact mR h1
              | inr z=>exact @sup_le (qn Y) _ u.1 v.1 z.1 h1 h2⟩)
  have hdimV:@IsOrderDimLeTwo V poV:=by
    rcases X.dim with ⟨L₁,L₂,h₁⟩;rcases Y.dim with ⟨M₁,M₂,h₂⟩
    let mkR:mg (Fin (X.rank+1))→mg (Fin (Y.rank+1))→V→V→Prop :=
      fun L M a b=>match a,b with
        | Sum.inl x,Sum.inl y=>@LE.le _ L.toLE x.val y.val
        | Sum.inl _,Sum.inr _=>True
        | Sum.inr _,Sum.inl _=>False
        | Sum.inr u,Sum.inr v=>@LE.le _ M.toLE u.1.val v.1.val
    let mkL:mg (Fin (X.rank+1))→mg (Fin (Y.rank+1))→mg V :=
      fun L M=>qO
        { le := mkR L M, lt := fun a b => mkR L M a b ∧ ¬ mkR L M b a,
          lt_iff_le_not_ge:=fun _ _=>Iff.rfl,
          le_refl:=fun a=>by cases a <;>
            first | exact @le_refl _ L.toPreorder _ | exact @le_refl _ M.toPreorder _,
          le_trans:=fun a b c r1 r2=>by
            cases a <;> cases b <;> cases c
            · exact @le_trans _ L.toPreorder _ _ _ r1 r2
            · exact trivial
            · exact mR r2
            · exact trivial
            · exact mR r1
            · exact mR r1
            · exact mR r2
            · exact @le_trans _ M.toPreorder _ _ _ r1 r2,
          le_antisymm:=fun a b r1 r2=>by
            cases a <;> cases b
            · exact mT Sum.inl (mT qf.mk (@le_antisymm _ L.toPartialOrder _ _ r1 r2))
            · exact mR r2
            · exact mR r1
            · exact mT Sum.inr (mQ (mT qf.mk (@le_antisymm _ M.toPartialOrder _ _ r1 r2)))}
        (fun a b=>by
          cases a <;> cases b
          · exact @le_total _ L _ _
          · exact Or.inl trivial
          · exact Or.inr trivial
          · exact @le_total _ M _ _)
    exact⟨mkL L₁ M₁,mkL L₂ M₂,fun a b=>by
      cases a <;> cases b
      · exact h₁ _ _
      · exact⟨fun _=>⟨trivial,trivial⟩,fun _=>trivial⟩
      · exact⟨mR,And.left⟩
      · exact h₂ _ _⟩
  have hcardV:card V=card (Fin (X.rank+Y.rank+1)):=by
    rw[Fintype.card_sum,mL,Fintype.card_subtype_compl,Fintype.card_subtype_eq botY,xB X,xB Y];omega
  let e:V≃Fin (X.rank+Y.rank+1):=Fintype.equivOfCardEq hcardV
  let σV:V≃V :=
    ⟨Sum.map (qv X) (fun u=>⟨qv Y u.1,fun h=>u.2 ((qv Y).injective (h.trans hby_f.symm))⟩),
      Sum.map (qv X).symm (fun u=>⟨(qv Y).symm u.1,fun h=>u.2
        (((qv Y).apply_symm_apply u.1).symm.trans ((mT (qv Y) h).trans hby_f))⟩),
      fun w=>by cases w <;> simp,fun w=>by cases w <;> simp⟩
  let Z:mu :=
    { rank := X.rank + Y.rank, lat := @zw V _ latV e,
      dim:=@qd _ _ (@zw V _ latV e).toPartialOrder poV ⟨e.symm.toEmbedding,Iff.rfl⟩ hdimV,
      aut:=RelIso.mk (e.symm.trans (σV.trans e)) (fun{a b}=>by
        change vLE (e.symm (e (σV (e.symm a)))) (e.symm (e (σV (e.symm b)))) ↔
          vLE (e.symm a) (e.symm b)
        rw[e.symm_apply_apply,e.symm_apply_apply]
        cases e.symm a <;> cases e.symm b <;>
          first | exact Iff.rfl | exact (qv X).map_rel_iff | exact (qv Y).map_rel_iff) }
  let c:qn Z:=⟨e (Sum.inl topX)⟩
  have hc : ∀ z:qn Z,z≤c∨c≤z:=fun z=>by
    change vLE (e.symm z.val) (e.symm (e _))∨vLE (e.symm (e _)) (e.symm z.val)
    rw[e.symm_apply_apply]
    cases e.symm z.val with | inl a=>exact Or.inl (hbX a).2 | inr _=>exact Or.inr trivial
  have hleL : ∀ x:qn X,(⟨e (Sum.inl x)⟩:qn Z)≤c:=fun x=>by
    change vLE (e.symm (e _)) (e.symm (e _));simp[vLE,(hbX x).2]
  have hleR : ∀ u:{y:qn Y // y≠botY},c≤(⟨e (Sum.inr u)⟩:qn Z):=fun _=>by
    change vLE (e.symm (e _)) (e.symm (e _));simp[vLE]
  have h1 : ∃ φ₁:qn X≃o{z:qn Z // z≤c}, ∀ x,(φ₁ (qv X x)).1=qv Z (φ₁ x).1 :=
    ⟨RelIso.mk (mP (fun x=>(⟨⟨e (Sum.inl x)⟩,hleL x⟩:{z:qn Z // z≤c}))
        ⟨fun _ _ h=>Sum.inl.inj (e.injective (mT (fun t=>t.1.val) h)),fun u=>by
            cases hw:e.symm u.1.val with
            | inl x=>exact⟨x,mQ (mT qf.mk
                ((mT e hw.symm).trans (e.apply_symm_apply _)))⟩
            | inr _ =>
              exfalso;have:vLE (e.symm u.1.val) (e.symm (e (Sum.inl topX))):=u.2
              rw[hw,e.symm_apply_apply] at this;exact this⟩)
        (fun{_ _}=>by change vLE (e.symm (e _)) (e.symm (e _))↔_;simp[vLE]),
      fun x=>mT qf.mk (by
        change e (Sum.inl (qv X x))=e (σV (e.symm (e (Sum.inl x))));simp[σV])⟩
  let toR:qn Y→{z:qn Z // c≤z}:=fun y =>
    if hy:y=botY then ⟨c,le_rfl⟩ else ⟨⟨e (Sum.inr ⟨y,hy⟩)⟩,hleR ⟨y,hy⟩⟩
  have h2 : ∃ φ₂:qn Y≃o{z:qn Z // c≤z}, ∀ y,(φ₂ (qv Y y)).1=qv Z (φ₂ y).1 :=
    ⟨{ toEquiv := ⟨toR,
        fun u=>match e.symm u.1.val with | Sum.inl _=>botY | Sum.inr v=>v.1,
        fun y=>by
          dsimp only[toR];by_cases hy:y=botY
          · rw[dif_pos hy];change (match e.symm (e (Sum.inl topX)) with
              | Sum.inl _=>botY | Sum.inr v=>v.1)=y
            rw[e.symm_apply_apply];exact hy.symm
          · rw[dif_neg hy];change (match e.symm (e (Sum.inr ⟨y,hy⟩)) with
              | Sum.inl _=>botY | Sum.inr v=>v.1)=y
            rw[e.symm_apply_apply],
        fun u=>mQ (mT qf.mk (by
          let fy:qn Y→{z:qn Z // c≤z}:=fun y =>
            if hy:y=botY then ⟨c,le_rfl⟩ else ⟨⟨e (Sum.inr ⟨y,hy⟩)⟩,hleR ⟨y,hy⟩⟩
          change (fy (match e.symm u.1.val with | Sum.inl _=>botY | Sum.inr v=>v.1)).1.val =
            u.1.val
          cases hw:e.symm u.1.val with
          | inr v =>
            change (fy v.1).1.val=u.1.val;dsimp only[fy]
            rw[dif_neg v.2];exact(mT e hw.symm).trans (e.apply_symm_apply _)
          | inl x =>
            change (fy botY).1.val=u.1.val;dsimp only[fy];rw[dif_pos rfl]
            have htx:topX≤x:=by
              have:vLE (e.symm (e (Sum.inl topX))) (e.symm u.1.val):=u.2
              rwa[e.symm_apply_apply,hw] at this
            change e (Sum.inl topX)=u.1.val
            rw[mS htx (hbX x).2,←hw,e.apply_symm_apply]))⟩,
       map_rel_iff':=by
          intro a b;change (toR a).1≤(toR b).1↔a≤b;dsimp only[toR]
          by_cases ha:a=botY <;> by_cases hb:b=botY
          · rw[dif_pos ha,dif_pos hb,ha,hb];exact⟨fun _=>le_rfl,fun _=>le_rfl⟩
          · rw[dif_pos ha,dif_neg hb,ha];exact⟨fun _=>(hbY b).1,fun _=>hleR ⟨b,hb⟩⟩
          · rw[dif_neg ha,dif_pos hb,hb];refine⟨fun h=>mR ?_,fun h=>mR (ha (mS h (hbY a).1))⟩
            change vLE (e.symm (e _)) (e.symm (e _)) at h;simp[vLE] at h
          · rw[dif_neg ha,dif_neg hb]
            change vLE (e.symm (e _)) (e.symm (e _))↔_;simp[vLE]},
      fun y=>mT qf.mk (by
        change (toR (qv Y y)).1.val=(qv Z (toR y).1).val;dsimp only[toR]
        by_cases hy:y=botY
        · subst hy;rw[dif_pos hby_f,dif_pos rfl]
          change e (Sum.inl topX)=e (σV (e.symm (e (Sum.inl topX))));simp[σV,htx_f]
        · have hy':qv Y y≠botY:=fun h=>hy ((qv Y).injective (h.trans hby_f.symm))
          rw[dif_neg hy',dif_neg hy]
          change e (Sum.inr _)=e (σV (e.symm (e (Sum.inr _))));simp[σV])⟩
  exact⟨Z,c,rfl,hc,h1,h2⟩
private noncomputable def xb (X Y : mu) : mu :=Classical.choose (qaQ X Y)
private lemma qZ (X Y : mu) : ∃ c:qn (xb X Y),(xb X Y).rank=X.rank+Y.rank∧qaf (xb X Y) X Y c :=
 Classical.choose_spec (qaQ X Y)
private def qaU : mu :=⟨0,inferInstance,xl _,OrderIso.refl (Fin 1)⟩
private lemma qa2 (X Y W : mu) : mv (xb (xb X Y) W) (xb X (xb Y W)):=by
 obtain⟨cXY,_,hXY⟩:=qZ X Y;obtain⟨c₂,_,hL⟩:=qZ (xb X Y) W;obtain⟨cYW,_,hYW⟩:=qZ Y W
 obtain⟨d₁,_,hR⟩:=qZ X (xb Y W)
 rcases hL with ⟨hc₂,⟨φXY,hφXY⟩,⟨φW,hφW⟩⟩
 rcases hXY with ⟨hcXY,⟨φX,hφX⟩,⟨φY,hφY⟩⟩
 let Z:=xb (xb X Y) W;let c₁:qn Z:=(φXY cXY).1;have hc₁_le:c₁≤c₂:=(φXY cXY).2
 have hc₁_cut : ∀ z:qn Z,z≤c₁∨c₁≤z:=fun z =>
  (hc₂ z).elim (fun hz=>(hcXY (φXY.symm ⟨z,hz⟩)).imp
    (fun h=>by have : φXY _ ≤ φXY cXY := φXY.monotone h;rwa[φXY.apply_symm_apply] at this)
    (fun h=>by have : φXY cXY ≤ φXY _ := φXY.monotone h;rwa[φXY.apply_symm_apply] at this))
   (fun hz=>Or.inr (mj hc₁_le hz))
 obtain⟨X',U,hZ₁⟩:=qaF Z c₁ hc₁_cut
 have hXX':mv X X':=by
  rcases hZ₁ with ⟨_,⟨ξX,hξX⟩,_⟩
  let α : qn X≃o{z:qn Z // z≤c₁} :=
   RelIso.mk
    ⟨fun x=>⟨(φXY (φX x).1).1, φXY.monotone (φX x).2⟩,
     fun u => φX.symm ⟨φXY.symm ⟨u.1,mj u.2 hc₁_le⟩,
      φXY.map_rel_iff.mp (by rw[φXY.apply_symm_apply];exact u.2)⟩,
     fun x=>by dsimp only;simp,
     fun u=>mQ (by dsimp only;simp)⟩
    (fun{_ _} => φXY.map_rel_iff.trans φX.map_rel_iff)
  exact xO (α.trans ξX.symm) fun x => ξX.injective (mQ (by
   rw[hξX, α.trans_apply, ξX.apply_symm_apply, α.trans_apply, ξX.apply_symm_apply]
   change (φXY (φX (qv X x)).1).1=qv Z (φXY (φX x).1).1
   rw[hφX,hφXY]))
 have hUYW:mv U (xb Y W):=by
  rcases hZ₁ with ⟨_,_,⟨ξU,hξU⟩⟩
  let dU:qn U := ξU.symm ⟨c₂,hc₁_le⟩
  have hdU:qaf U Y W dU :=
   ⟨fun u=>(hc₂ (ξU u).1).imp
     (fun h => ξU.map_rel_iff.mp (by rw[ξU.apply_symm_apply];exact h))
     (fun h => ξU.map_rel_iff.mp (by rw[ξU.apply_symm_apply];exact h)),
    ⟨RelIso.mk
     ⟨fun y=>⟨ξU.symm ⟨(φXY (φY y).1).1, φXY.monotone (φY y).2⟩,
       ξU.symm.monotone (Subtype.mk_le_mk.mpr (φXY (φY y).1).2)⟩,
      fun v => φY.symm ⟨φXY.symm ⟨(ξU v.1).1,by
        have := ξU.monotone v.2;rwa[ξU.apply_symm_apply] at this⟩,
       φXY.map_rel_iff.mp (by rw[φXY.apply_symm_apply];exact(ξU v.1).2)⟩,
      fun y=>by dsimp only;simp,
      fun v=>mQ (by dsimp only;simp)⟩
     (fun{_ _} => ξU.symm.map_rel_iff.trans (φXY.map_rel_iff.trans φY.map_rel_iff)),
     fun y=>by
      have he : ∀ t:{z:qn Z // c₁≤z},(ξU (qv U (ξU.symm t))).1=qv Z t.1:=fun t=>by
       rw[hξU, ξU.apply_symm_apply]
      exact ξU.injective (mQ ((ξU.apply_symm_apply _▸rfl :
       (ξU (ξU.symm _)).1=(φXY (φY (qv Y y)).1).1).trans
       (((mT (fun q=>(φXY q).1) (hφY y)).trans (hφXY (φY y).1)).trans
        (he ⟨(φXY (φY y).1).1, φXY.monotone (φY y).2⟩).symm)))⟩,
    ⟨RelIso.mk
     ⟨fun w=>⟨ξU.symm ⟨(φW w).1,mj hc₁_le (φW w).2⟩,
       ξU.symm.monotone (Subtype.mk_le_mk.mpr (φW w).2)⟩,
      fun v => φW.symm ⟨(ξU v.1).1,by
       have := ξU.monotone v.2;rwa[ξU.apply_symm_apply] at this⟩,
      fun w=>by dsimp only;simp,
      fun v=>mQ (by dsimp only;simp)⟩
     (fun{_ _} => ξU.symm.map_rel_iff.trans φW.map_rel_iff),
     fun w=>by
      have he : ∀ t:{z:qn Z // c₁≤z},(ξU (qv U (ξU.symm t))).1=qv Z t.1:=fun t=>by
       rw[hξU, ξU.apply_symm_apply]
      exact ξU.injective (mQ ((mT Subtype.val (ξU.apply_symm_apply _)).trans
       ((hφW w).trans (he ⟨(φW w).1,mj hc₁_le (φW w).2⟩).symm)))⟩⟩
  exact xd hdU hYW (zE Y) (zE W)
 exact xd hZ₁ hR (qa3 hXX') hUYW
private lemma xS (X : mu) : mv (xb qaU X) X∧mv (xb X qaU) X:=by
 classical
 obtain⟨bot,top,hbt⟩:=@zb (qn X) _ _ ⟨⟨0⟩⟩
 have hbf:qv X bot=bot :=zS (qv X) (fun u=>Or.inr (hbt u).1)
 have htf:qv X top=top :=zS (qv X) (fun u=>Or.inl (hbt u).2)
 have hspL:qaf X qaU X bot :=
  ⟨fun z=>Or.inr (hbt z).1,
   ⟨RelIso.mk ⟨fun _=>⟨bot,le_refl _⟩,fun _=>⟨0⟩,fun a=>mT qf.mk (Fin.eq_zero a.val).symm,
     fun u=>mQ (mS (hbt u.1).1 u.2)⟩
    (fun{a b}=>⟨fun _=>le_of_eq (mT qf.mk
      ((Fin.eq_zero a.val).trans (Fin.eq_zero b.val).symm)),
     fun _=>le_refl _⟩),fun _=>hbf.symm⟩,
   ⟨RelIso.mk ⟨fun x=>⟨x,(hbt x).1⟩,Subtype.val,fun _=>rfl,fun _=>rfl⟩ Iff.rfl,fun _=>rfl⟩⟩
 have hspR:qaf X X qaU top :=
  ⟨fun z=>Or.inl (hbt z).2,
   ⟨RelIso.mk ⟨fun x=>⟨x,(hbt x).2⟩,Subtype.val,fun _=>rfl,fun _=>rfl⟩ Iff.rfl,fun _=>rfl⟩,
   ⟨RelIso.mk ⟨fun _=>⟨top,le_refl _⟩,fun _=>⟨0⟩,fun a=>mT qf.mk (Fin.eq_zero a.val).symm,
     fun u=>mQ (mS u.2 (hbt u.1).2)⟩
    (fun{a b}=>⟨fun _=>le_of_eq (mT qf.mk
      ((Fin.eq_zero a.val).trans (Fin.eq_zero b.val).symm)),
     fun _=>le_refl _⟩),fun _=>htf.symm⟩⟩
 obtain⟨cL,_,hL⟩:=qZ qaU X;obtain⟨cR,_,hR⟩:=qZ X qaU
 exact⟨xd hL hspL (zE _) (zE _),xd hR hspR (zE _) (zE _)⟩
private noncomputable def qk (z₁ z₂ : nA m8) : nA m8 :=qa.symm (Quot.lift₂
 (fun X Y=>Quot.mk mv (xb X Y))
 (fun X Y₁ Y₂ h=>mt (by
  obtain⟨_,_,h₁⟩:=qZ X Y₁;obtain⟨_,_,h₂⟩:=qZ X Y₂
  exact xd h₁ h₂ (zE X) h))
 (fun X₁ X₂ Y h=>mt (by
  obtain⟨_,_,h₁⟩:=qZ X₁ Y;obtain⟨_,_,h₂⟩:=qZ X₂ Y
  exact xd h₁ h₂ h (zE Y)))
 (qa z₁) (qa z₂))
private def q7 : nA m8:=traceMap m8 ⟨⟨(0,0)⟩, 𝟙 _⟩
private lemma zW : qa q7=Quot.mk mv qaU :=zt (qe (qb _ _) OrderHom.id) ⟨qaU,rfl,
 ⟨⟨fun _=>0,fun _=>⟨(0,0),fun _=>⟨(0,0),Function.iterate_id _▸rfl⟩⟩,
  fun u=>mQ (mm (Fin.eq_zero u.1.1).symm (Fin.eq_zero u.1.2).symm),
  fun a=>(Fin.eq_zero a).symm⟩,
  (fun{a b}=>⟨fun _=>⟨le_of_eq ((Fin.eq_zero a.1.1).trans (Fin.eq_zero b.1.1).symm),
   le_of_eq ((Fin.eq_zero a.1.2).trans (Fin.eq_zero b.1.2).symm)⟩,fun _=>le_rfl⟩)⟩,
 fun _=>rfl⟩
private noncomputable abbrev qG : Monoid (nA m8) where
 mul:=qk
 one:=q7
 mul_assoc a b c:=qa.injective (by
  change qa (qk (qk a b) c) =qa (qk a (qk b c));unfold qk;simp only[qa.apply_symm_apply]
  obtain⟨X,hX⟩:=ms (qa a);obtain⟨Y,hY⟩:=ms (qa b);obtain⟨W,hW⟩:=ms (qa c)
  rw[←hX,←hY,←hW];exact mt (qa2 X Y W))
 one_mul a:=qa.injective (by
  change qa (qk q7 a)=qa a;unfold qk;rw[qa.apply_symm_apply,zW];obtain⟨X,hX⟩:=ms (qa a)
  rw[←hX];exact mt (xS X).1)
 mul_one a:=qa.injective (by
  change qa (qk a q7)=qa a;unfold qk;rw[qa.apply_symm_apply,zW];obtain⟨X,hX⟩:=ms (qa a)
  rw[←hX];exact mt (xS X).2)
private lemma z4 (z₁ z₂ : nA m8) : qc (qk z₁ z₂) =qc z₁+qc z₂-1:=by
 obtain⟨X,hX⟩:=ms (qa z₁);obtain⟨Y,hY⟩:=ms (qa z₂);obtain⟨_,hr,_⟩:=qZ X Y;unfold qk qc
 rw[qa.apply_symm_apply,←hX,←hY];change (xb X Y).rank+1=(X.rank+1)+(Y.rank+1)-1;rw[hr];omega
private lemma qt (z : nA m8) : z=q7↔qc z=1:=by
 refine⟨fun h=>by rw[h];unfold qc;rw[zW];rfl,
  fun h => ?_⟩
 apply qa.injective;rw[zW]
 obtain⟨X,hX⟩:=ms (qa z)
 have hr:X.rank=0:=by unfold qc at h;rw[←hX] at h;change X.rank+1=1 at h;omega
 rw[←hX];exact mt ⟨RelIso.mk (finCongr (mT (· + 1) hr)) (fun{a b}=>by
   have ha:a.1<X.rank+1:=a.2;have hb:b.1<X.rank+1:=b.2
   have:a=b:=me (show a.1=b.1 by omega);subst this
   exact⟨fun _=>@le_refl _ X.lat.toPreorder a,fun _=>le_rfl⟩),
  fun a=>by
   have ha:a.1<X.rank+1:=a.2;have hb:(X.aut a).1<X.rank+1:=(X.aut a).2
   exact me (show (X.aut a).1=a.1 by omega)⟩
private lemma zA (z₁ z₂ : nA m8) : qL (qk z₁ z₂) =Nat.lcm (qL z₁) (qL z₂) ∧
    (qA (qk z₁ z₂) : ℕ) =(qA z₁ : ℕ)+(qA z₂ : ℕ)-1:=by
  classical
  obtain⟨X,hX⟩:=ms (qa z₁);obtain⟨Y,hY⟩:=ms (qa z₂);obtain⟨c,_,hc,⟨φ₁,hφ₁⟩,⟨φ₂,hφ₂⟩⟩:=qZ X Y
  let Z:=xb X Y;have hcf:qv Z c=c:=zS (qv Z) hc
  have hpow₁ : ∀ t x,(φ₁ (((qv X).toEquiv^t) x)).1=((qv Z).toEquiv^t) (φ₁ x).1:=fun t=>by
    induction t with
    | zero=>exact fun _=>rfl
    | succ _ ih =>
      intro x;rw[pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      exact(hφ₁ _).trans (mT (qv Z) (ih x))
  have hpow₂ : ∀ t y,(φ₂ (((qv Y).toEquiv^t) y)).1=((qv Z).toEquiv^t) (φ₂ y).1:=fun t=>by
    induction t with
    | zero=>exact fun _=>rfl
    | succ _ ih =>
      intro y;rw[pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      exact(hφ₂ _).trans (mT (qv Z) (ih y))
  have hpowZ : ∀ t,Z.aut.toEquiv^t=1↔X.aut.toEquiv^t=1∧Y.aut.toEquiv^t=1:=by
    have heq_p : ∀(A:mu) (t : ℕ),A.aut.toEquiv^t=1↔(qv A).toEquiv^t=1:=fun A t=>by
      have hp : ∀ a:Fin (A.rank+1),((qv A).toEquiv^t) ⟨a⟩=⟨(A.aut.toEquiv^t) a⟩:=by
        induction t with
        | zero=>exact fun _=>rfl
        | succ _ ih=>intro a;simp only[pow_succ',Equiv.Perm.mul_apply,ih];rfl
      exact⟨fun h=>Equiv.ext fun u=>by rw[hp,h];rfl,
        fun h=>Equiv.ext fun a=>mT qf.val (by
          have:=mT (fun π : mb _ => π ⟨a⟩) h;rwa[hp] at this)⟩
    intro t;rw[heq_p,heq_p,heq_p]
    refine⟨fun ht=>⟨Equiv.ext fun x => φ₁.injective (mQ (by rw[hpow₁,ht];rfl)),
        Equiv.ext fun y => φ₂.injective (mQ (by rw[hpow₂,ht];rfl))⟩,
      fun⟨h1,h2⟩=>Equiv.ext fun z=>(hc z).elim
        (fun hz=>by
          obtain⟨x,hx⟩ := φ₁.surjective ⟨z,hz⟩;have hv:(φ₁ x).1=z:=mT Subtype.val hx
          change ((qv Z).toEquiv^t) z=z;rw[←hv,←hpow₁,h1];rfl)
        (fun hz=>by
          obtain⟨y,hy⟩ := φ₂.surjective ⟨z,hz⟩
          have hv:(φ₂ y).1=z:=mT Subtype.val hy
          change ((qv Z).toEquiv^t) z=z;rw[←hv,←hpow₂,h2];rfl)⟩
  have hper:orderOf Z.aut.toEquiv=Nat.lcm (orderOf X.aut.toEquiv) (orderOf Y.aut.toEquiv) :=
    Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one ((hpowZ _).mpr
        ⟨orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
          orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)⟩))
      (by obtain ⟨h1, h2⟩ := (hpowZ _).mp (pow_orderOf_eq_one _)
          exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2))
  have hfix:Nat.card {a:Fin (Z.rank+1) // Z.aut a=a} =Nat.card {a:Fin (X.rank+1) // X.aut a=a} +
      Nat.card {b:Fin (Y.rank+1) // Y.aut b=b}-1:=by
    let FZ:=univ.filter (fun z:qn Z=>qv Z z=z);let FL:=univ.filter (fun z:qn Z=>qv Z z=z∧z≤c)
    let FR:=univ.filter (fun z:qn Z=>qv Z z=z∧c≤z);have hcu:=Finset.card_union_add_card_inter FL FR
    have hu:FL ∪ FR=FZ:=Finset.ext fun z=>by
      simp only[FZ,FL,FR,Finset.mem_union,mF,mI,true_and]
      exact⟨fun h=>h.elim And.left And.left,fun h=>(hc z).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    have hi:FL ∩ FR={c}:=Finset.ext fun z=>by
      simp only[FL,FR,Finset.mem_inter,mF,mI,true_and,mH]
      exact⟨fun⟨⟨_,h1⟩,_,h2⟩=>mS h1 h2,
        fun h=>by rw[h];exact⟨⟨hcf,le_refl c⟩,hcf,le_refl c⟩⟩
    rw[hu,hi,card_singleton] at hcu
    have hcZ:Nat.card {a:Fin (Z.rank+1) // Z.aut a=a}=FZ.card:=by
      rw[mM,←Fintype.card_coe]
      exact mK ⟨fun u=>⟨⟨u.1⟩,Finset.mem_filter.mpr ⟨mI _,mT qf.mk u.2⟩⟩,
        fun v=>⟨v.1.val,mT qf.val (Finset.mem_filter.mp v.2).2⟩,
        fun _=>rfl,fun _=>rfl⟩
    have hcL:Nat.card {a:Fin (X.rank+1) // X.aut a=a}=FL.card:=by
      rw[mM,←Fintype.card_coe]
      exact mK
        ⟨fun u=>⟨(φ₁ ⟨u.1⟩).1,Finset.mem_filter.mpr ⟨mI _,
            by rw[←hφ₁];exact mT (fun t=>(φ₁ t).1) (mT qf.mk u.2),
            (φ₁ ⟨u.1⟩).2⟩⟩,
          fun v=>⟨(φ₁.symm ⟨v.1,(Finset.mem_filter.mp v.2).2.2⟩).1,mT qf.val
            (φ₁.injective (mQ (by
              have hs:(φ₁ (φ₁.symm ⟨v.1,(Finset.mem_filter.mp v.2).2.2⟩)).1=v.1 :=
                mT Subtype.val (φ₁.apply_symm_apply _)
              exact((hφ₁ _).trans ((mT (qv Z) hs).trans
                (Finset.mem_filter.mp v.2).2.1)).trans hs.symm)))⟩,
          fun u=>mQ (mT qf.val (φ₁.symm_apply_apply ⟨u.1⟩)),
          fun v=>mQ (show (φ₁ (φ₁.symm ⟨v.1,_⟩)).1=v.1 from
            mT Subtype.val (φ₁.apply_symm_apply _))⟩
    have hcR:Nat.card {b:Fin (Y.rank+1) // Y.aut b=b}=FR.card:=by
      rw[mM,←Fintype.card_coe]
      exact mK
        ⟨fun u=>⟨(φ₂ ⟨u.1⟩).1,Finset.mem_filter.mpr ⟨mI _,
            by rw[←hφ₂];exact mT (fun t=>(φ₂ t).1) (mT qf.mk u.2),
            (φ₂ ⟨u.1⟩).2⟩⟩,
          fun v=>⟨(φ₂.symm ⟨v.1,(Finset.mem_filter.mp v.2).2.2⟩).1,mT qf.val
            (φ₂.injective (mQ (by
              have hs:(φ₂ (φ₂.symm ⟨v.1,(Finset.mem_filter.mp v.2).2.2⟩)).1=v.1 :=
                mT Subtype.val (φ₂.apply_symm_apply _)
              exact((hφ₂ _).trans ((mT (qv Z) hs).trans
                (Finset.mem_filter.mp v.2).2.1)).trans hs.symm)))⟩,
          fun u=>mQ (mT qf.val (φ₂.symm_apply_apply ⟨u.1⟩)),
          fun v=>mQ (show (φ₂ (φ₂.symm ⟨v.1,_⟩)).1=v.1 from
            mT Subtype.val (φ₂.apply_symm_apply _))⟩
    rw[hcZ,hcL,hcR];omega
  refine⟨?_, ?_⟩
  · unfold qk qL;rw[qa.apply_symm_apply,←hX,←hY];exact hper
  · unfold qk qA;rw[qa.apply_symm_apply,←hX,←hY]
    change (qR Z).rank+1 =((qR X).rank+1)+((qR Y).rank+1)-1;rw[zG,zG,zG];exact hfix
private lemma qaI (z₁ z₂ : nA m8) : traceDual (qk z₁ z₂)=qk (traceDual z₂) (traceDual z₁):=by
 apply qa.injective
 unfold qk;rw[za,qa.apply_symm_apply,qa.apply_symm_apply,za,za];obtain⟨X,hX⟩:=ms (qa z₁)
 obtain⟨Y,hY⟩:=ms (qa z₂);rw[←hX,←hY];apply mt;obtain⟨c,_,hc,⟨φ₁,hφ₁⟩,⟨φ₂,hφ₂⟩⟩:=qZ X Y
 obtain⟨d,_,hd⟩:=qZ (zH Y) (zH X)
 have hspD:qaf (zH (xb X Y)) (zH Y) (zH X) ⟨c.val⟩ :=
  ⟨fun z=>(hc ⟨z.val⟩).symm,
   ⟨RelIso.mk ⟨fun y=>⟨⟨(φ₂ ⟨y.val⟩).1.val⟩,(φ₂ ⟨y.val⟩).2⟩,
     fun u=>⟨(φ₂.symm ⟨⟨u.1.val⟩,u.2⟩).val⟩,
     fun y=>mT qf.mk (mT qf.val (φ₂.symm_apply_apply ⟨y.val⟩)),
     fun u=>mQ (mT qf.mk (mT qf.val (mT Subtype.val (φ₂.apply_symm_apply _))))⟩
    (fun{a b}=>@RelIso.map_rel_iff _ _ _ _ φ₂ ⟨b.val⟩ ⟨a.val⟩),
    fun y=>mT qf.mk (mT qf.val (hφ₂ ⟨y.val⟩))⟩,
   ⟨RelIso.mk ⟨fun x=>⟨⟨(φ₁ ⟨x.val⟩).1.val⟩,(φ₁ ⟨x.val⟩).2⟩,
     fun u=>⟨(φ₁.symm ⟨⟨u.1.val⟩,u.2⟩).val⟩,
     fun x=>mT qf.mk (mT qf.val (φ₁.symm_apply_apply ⟨x.val⟩)),
     fun u=>mQ (mT qf.mk (mT qf.val (mT Subtype.val (φ₁.apply_symm_apply _))))⟩
    (fun{a b}=>@RelIso.map_rel_iff _ _ _ _ φ₁ ⟨b.val⟩ ⟨a.val⟩),
    fun x=>mT qf.mk (mT qf.val (hφ₁ ⟨x.val⟩))⟩⟩
 exact xd hspD hd (zE _) (zE _)
private lemma q3 {n₁ m₁ n₂ m₂ : ℕ} (f₁ : m6 (n₁, m₁) →o m6 (n₁, m₁))
    (f₂ : m6 (n₂, m₂) →o m6 (n₂, m₂))
    (hf₁ : f₁ (Fin.last n₁, Fin.last m₁) = (Fin.last n₁, Fin.last m₁))
    (hf₂ : f₂ (0, 0) = (0, 0)) :
  qk (traceMap m8 ⟨⟨(n₁,m₁)⟩,f₁⟩) (traceMap m8 ⟨⟨(n₂,m₂)⟩,f₂⟩) =
    traceMap m8 ⟨⟨(n₁+n₂,m₁+m₂)⟩,gridCoalesce f₁ f₂⟩:=by
 let g:=gridCoalesce f₁ f₂
 let embL:m6 (n₁,m₁)→m6 (n₁+n₂,m₁+m₂):=fun p =>
  (⟨p.1.1,by have:=p.1.2;omega⟩,⟨p.2.1,by have:=p.2.2;omega⟩)
 let embU:m6 (n₂,m₂)→m6 (n₁+n₂,m₁+m₂):=fun q =>
  (⟨n₁+q.1.1,by have:=q.1.2;dsimp;omega⟩,⟨m₁+q.2.1,by have:=q.2.2;dsimp;omega⟩)
 have hgU : ∀ q,g (embU q)=embU (f₂ q):=fun q=>by
  change dite _ _ _=_;rw[dif_pos ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩]
  exact mT embU (mT f₂ (mm (me (Nat.add_sub_cancel_left _ _))
    (me (Nat.add_sub_cancel_left _ _))))
 have hgL : ∀ p,g (embL p)=embL (f₁ p):=fun p=>by
  by_cases ht:p=(Fin.last n₁,Fin.last m₁)
  · have hlu:embL (Fin.last n₁,Fin.last m₁)=embU (0,0) :=
      mm (me (Nat.add_zero n₁).symm) (me (Nat.add_zero m₁).symm)
    rw[ht,hf₁,hlu,hgU,hf₂]
  · have hn : ¬(n₁≤p.1.1∧m₁≤p.2.1):=fun⟨h1,h2⟩=>ht (mm
      (me (show p.1.1=n₁ by have:=p.1.2;omega))
      (me (show p.2.1=m₁ by have:=p.2.2;omega)))
    change dite _ _ _=_;rw[dif_neg hn]
    exact mT embL (mT f₁ (mm (me (Nat.min_eq_left (Nat.le_of_lt_succ p.1.2)))
      (me (Nat.min_eq_left (Nat.le_of_lt_succ p.2.2)))))
 have hiU : ∀ k q,(g^[k]) (embU q)=embU ((f₂^[k]) q):=fun k=>by
  induction k with
  | zero=>exact fun _=>rfl
  | succ _ ih=>intro q;rw[mA,ih,hgU,mA]
 have hiL : ∀ k p,(g^[k]) (embL p)=embL ((f₁^[k]) p):=fun k=>by
  induction k with
  | zero=>exact fun _=>rfl
  | succ _ ih=>intro p;rw[mA,ih,hgL,mA]
 let mid:EventualCore g:=⟨embU (0,0),fun k=>⟨embU (0,0),by
  rw[hiU];congr 1;induction k with
    | zero=>rfl | succ _ ih=>rw[mA,ih,hf₂]⟩⟩
 have hcut : ∀ r:EventualCore g,r≤mid∨mid≤r:=fun r=>by
  by_cases hU:n₁≤r.1.1.1∧m₁≤r.1.2.1
  · exact Or.inr ⟨Fin.le_def.mpr (by dsimp[mid,embU];omega),
      Fin.le_def.mpr (by dsimp[mid,embU];omega)⟩
  · left;obtain⟨w,hw⟩:=r.2 1;change g w=r.1 at hw
    by_cases hwU:n₁≤w.1.1∧m₁≤w.2.1
    · exfalso;apply hU;change dite _ _ _=r.1 at hw;rw[dif_pos hwU] at hw
      have e1:=mT (fun t:m6 _=>t.1.1) hw;have e2:=mT (fun t:m6 _=>t.2.1) hw;dsimp at e1 e2;omega
    · change dite _ _ _=r.1 at hw;rw[dif_neg hwU] at hw;have e1:=mT (fun t:m6 _=>t.1.1) hw
      have e2:=mT (fun t:m6 _=>t.2.1) hw;dsimp at e1 e2
      exact⟨Fin.le_def.mpr (show r.1.1.1≤n₁+0 by
          rw[←e1];exact Nat.le_of_lt_succ (f₁ _).1.2),
        Fin.le_def.mpr (show r.1.2.1≤m₁+0 by
          rw[←e2];exact Nat.le_of_lt_succ (f₁ _).2.2)⟩
 let eL:EventualCore f₁≃o{r:EventualCore g // r≤mid} :=
  ⟨⟨fun u=>⟨⟨embL u.1,fun k=>by obtain⟨y,hy⟩:=u.2 k;exact⟨embL y,by rw[hiL,hy]⟩⟩,
      ⟨Fin.le_def.mpr (by dsimp[mid,embL,embU];have:=u.1.1.2;omega),
        Fin.le_def.mpr (by dsimp[mid,embL,embU];have:=u.1.2.2;omega)⟩⟩,
    fun r=>⟨(⟨r.1.1.1.1,by have:r.1.1.1.1≤n₁+0:=r.2.1;omega⟩,
        ⟨r.1.1.2.1,by have:r.1.1.2.1≤m₁+0:=r.2.2;omega⟩),fun k=>by
      by_cases hm:r.1=mid
      · exact⟨(Fin.last n₁,Fin.last m₁),by
          have hf:(f₁^[k]) (Fin.last n₁,Fin.last m₁)=(Fin.last n₁,Fin.last m₁):=by
           induction k with
           | zero=>rfl | succ _ ih=>rw[mA,ih,hf₁]
          rw[hf];have hm1:=mT (fun t:EventualCore g=>t.1.1.1) hm
          have hm2:=mT (fun t:EventualCore g=>t.1.2.1) hm;dsimp[mid,embU] at hm1 hm2
          exact mm (me (by dsimp;omega)) (me (by dsimp;omega))⟩
      · obtain⟨w,hw⟩:=r.1.2 (k+1)
        by_cases hwU:n₁≤w.1.1∧m₁≤w.2.1
        · exfalso;apply hm;apply mQ
          have hwe:w=embU (⟨w.1.1-n₁,by have:=w.1.2;omega⟩,
           ⟨w.2.1-m₁,by have:=w.2.2;omega⟩) :=
           mm (me (by dsimp[embU];omega)) (me (by dsimp[embU];omega))
          rw[hwe,hiU] at hw;have h1:r.1.1.1.1≤n₁+0:=r.2.1;have h2:r.1.1.2.1≤m₁+0:=r.2.2
          have e1:=mT (fun t:m6 _=>t.1.1) hw;have e2:=mT (fun t:m6 _=>t.2.1) hw
          dsimp[embU] at e1 e2
          exact mm (me (by dsimp[mid,embU];omega))
           (me (by dsimp[mid,embU];omega))
        · let pw:=f₁ (⟨min w.1.1 n₁,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
           ⟨min w.2.1 m₁,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          have hgw:g w=embL pw:=by change dite _ _ _=_;rw[dif_neg hwU]
          rw[mB,hgw,hiL] at hw
          exact⟨pw,mm (me (show ((f₁^[k]) pw).1.1=r.1.1.1.1 from mT (fun t:m6 _=>t.1.1) hw))
           (me (show ((f₁^[k]) pw).2.1=r.1.1.2.1 from mT (fun t:m6 _=>t.2.1) hw))⟩⟩,
    fun _=>rfl,fun _=>rfl⟩,Iff.rfl⟩
 let eU:EventualCore f₂≃o{r:EventualCore g // mid≤r} :=
  ⟨⟨fun v=>⟨⟨embU v.1,fun k=>by obtain⟨y,hy⟩:=v.2 k;exact⟨embU y,by rw[hiU,hy]⟩⟩,
      ⟨Fin.le_def.mpr (Nat.le_add_right n₁ _),Fin.le_def.mpr (Nat.le_add_right m₁ _)⟩⟩,
    fun r=>⟨(⟨r.1.1.1.1-n₁,by have:=r.1.1.1.2;omega⟩,
        ⟨r.1.1.2.1-m₁,by have:=r.1.1.2.2;omega⟩),fun k=>by
      by_cases hm:r.1=mid
      · exact⟨(0,0),by
          have hf:(f₂^[k]) (0,0)=(0,0):=by
           induction k with
           | zero=>rfl | succ _ ih=>rw[mA,ih,hf₂]
          rw[hf];have hm1:=mT (fun t:EventualCore g=>t.1.1.1) hm
          have hm2:=mT (fun t:EventualCore g=>t.1.2.1) hm;dsimp[mid,embU] at hm1 hm2
          exact mm (me (by dsimp;omega)) (me (by dsimp;omega))⟩
      · obtain⟨w,hw⟩:=r.1.2 (k+1)
        by_cases hwU:n₁≤w.1.1∧m₁≤w.2.1
        · let qw:m6 (n₂,m₂):=(⟨w.1.1-n₁,by have:=w.1.2;omega⟩,
           ⟨w.2.1-m₁,by have:=w.2.2;omega⟩)
          have hwe:w=embU qw:=mm (me (by dsimp[embU,qw];omega))
           (me (by dsimp[embU,qw];omega))
          rw[hwe,hiU,mB] at hw
          have e1:n₁+((f₂^[k]) (f₂ qw)).1.1=r.1.1.1.1 :=mT (fun t:m6 _=>t.1.1) hw
          have e2:m₁+((f₂^[k]) (f₂ qw)).2.1=r.1.1.2.1 :=mT (fun t:m6 _=>t.2.1) hw
          exact⟨f₂ qw,mm (me (show ((f₂^[k]) (f₂ qw)).1.1=r.1.1.1.1-n₁ by omega))
           (me (show ((f₂^[k]) (f₂ qw)).2.1=r.1.1.2.1-m₁ by omega))⟩
        · exfalso;apply hm;apply mQ
          let pw:=f₁ (⟨min w.1.1 n₁,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
           ⟨min w.2.1 m₁,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          have hgw:g w=embL pw:=by change dite _ _ _=_;rw[dif_neg hwU]
          rw[mB,hgw,hiL] at hw;have h1:n₁+0≤r.1.1.1.1:=r.2.1;have h2:m₁+0≤r.1.1.2.1:=r.2.2
          have e1:=mT (fun t:m6 _=>t.1.1) hw;have e2:=mT (fun t:m6 _=>t.2.1) hw
          dsimp[embL] at e1 e2
          have:=((f₁^[k]) pw).1.2;have:=((f₁^[k]) pw).2.2
          exact mm (me (by dsimp[mid,embU];omega))
           (me (by dsimp[mid,embU];omega))⟩,
    fun v=>mQ (mm (me (Nat.add_sub_cancel_left _ _)) (me (Nat.add_sub_cancel_left _ _))),
    fun r=>mQ (mQ (mm
      (me (by have:n₁+0≤r.1.1.1.1:=r.2.1;dsimp[embU];omega))
      (me (by have:m₁+0≤r.1.1.2.1:=r.2.2;dsimp[embU];omega))))⟩,
    fun{a b}=>⟨fun⟨h1,h2⟩=>⟨Fin.le_def.mpr (by change n₁+_≤n₁+_ at h1;omega),
        Fin.le_def.mpr (by change m₁+_≤m₁+_ at h2;omega)⟩,
      fun⟨h1,h2⟩=>⟨Fin.le_def.mpr (Nat.add_le_add_left h1 n₁),
        Fin.le_def.mpr (Nat.add_le_add_left h2 m₁)⟩⟩⟩
 have hspG:qal (ze g) (ze f₁) (ze f₂) mid :=
  ⟨hcut,⟨eL,fun u=>mQ (hgL u.1).symm⟩,⟨eU,fun v=>mQ (hgU v.1).symm⟩⟩
 obtain⟨X₁,hX₁, φ₁,hφ₁⟩:=qe (qb _ _) f₁;obtain⟨X₂,hX₂, φ₂,hφ₂⟩:=qe (qb _ _) f₂
 obtain⟨Z,hZ, φZ,hφZ⟩:=qe (qb _ _) g;apply qa.injective;unfold qk;rw[qa.apply_symm_apply]
 have d1:qa (traceMap m8 ⟨⟨(n₁,m₁)⟩,f₁⟩)=Quot.mk _ X₁:=hX₁.symm
 have d2:qa (traceMap m8 ⟨⟨(n₂,m₂)⟩,f₂⟩)=Quot.mk _ X₂:=hX₂.symm
 have dg:qa (traceMap m8 ⟨⟨(n₁+n₂,m₁+m₂)⟩,g⟩) =Quot.mk _ Z:=hZ.symm;rw[d1,d2,dg];apply mt
 obtain⟨c,_,hM⟩:=qZ X₁ X₂
 let toB : ∀{P:Type} [mf P] {A:mu}
    (α : @OrderIso P (Fin (A.rank+1)) _ A.lat.toLE),(P≃oqn A):=fun α =>
  RelIso.mk ⟨fun x=>⟨α x⟩,fun a => α.toEquiv.symm a.val,
    fun x => α.toEquiv.left_inv x,fun a=>mT qf.mk (α.toEquiv.right_inv a.val)⟩
    (fun{_ _} => α.map_rel_iff)
 obtain⟨ψ, _,hψ⟩:=qaj (qv (xb X₁ X₂)) (ze g) (qv X₁) (ze f₁) (qv X₂) (ze f₂) hM hspG
  (toB φ₁).symm (fun a => φ₁.toEquiv.injective
    ((φ₁.toEquiv.right_inv (X₁.aut a.val)).trans
      ((mT X₁.aut (φ₁.toEquiv.right_inv a.val).symm).trans (hφ₁ (φ₁.toEquiv.symm a.val)).symm)))
  (toB φ₂).symm (fun b => φ₂.toEquiv.injective
    ((φ₂.toEquiv.right_inv (X₂.aut b.val)).trans
      ((mT X₂.aut (φ₂.toEquiv.right_inv b.val).symm).trans (hφ₂ (φ₂.toEquiv.symm b.val)).symm)))
 exact xO (ψ.trans (toB φZ)) fun a=>mT qf.mk (by
  change φZ (ψ (qv _ a))=Z.aut (φZ (ψ a));rw[hψ];exact hφZ (ψ a))
private lemma xy (X : mu) : @IsMonoidAtom (nA m8) qG (qa.symm (Quot.mk mv X)) ↔my (qn X):=by
 classical
 let zX:=qa.symm (Quot.mk mv X);have heq_symm : ∀ Y,qa (qa.symm Y)=Y :=qa.apply_symm_apply
 have hcz:qc zX=X.rank+1:=by unfold qc;rw[heq_symm (Quot.mk mv X)]
 have hcK:Nat.card (qn X)=X.rank+1:=by rw[mM,xB]
 constructor
 · rintro⟨hne,hirr⟩
   have h2:2≤X.rank+1:=by have:=(qt zX).not.mp hne;omega
   refine⟨by omega,fun c hc => ?_⟩
   by_contra hnb;push Not at hnb
   rcases hnb with ⟨⟨x,hnx⟩,⟨y,hny⟩⟩
   obtain⟨A',B',hsp'⟩:=qaF X c hc;let a:=qa.symm (Quot.mk mv A');let b:=qa.symm (Quot.mk mv B')
   have hfac:zX=qk a b:=qa.injective (by
     unfold qk
     rw[heq_symm (Quot.mk mv X),heq_symm _,heq_symm (Quot.mk mv A'),heq_symm (Quot.mk mv B')]
     obtain⟨_,_,hd⟩:=qZ A' B'
     exact mt (xd hsp' hd (zE _) (zE _)))
   rcases hsp' with ⟨_,⟨ξ₁,_⟩,⟨ξ₂,_⟩⟩
   rcases hirr a b hfac with ha | hb
   · have h1:card (qn A')=1:=by
      have:=(qt a).mp ha
      unfold qc at this;rw[heq_symm (Quot.mk mv A')] at this;rw[xB];exact this
     have heq := ξ₁.symm.injective (@Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp
      (le_of_eq h1)) (ξ₁.symm ⟨x,(hc x).resolve_right hnx⟩)
      (ξ₁.symm ⟨c,le_refl c⟩))
     exact hnx (by have hv:x=c:=mT Subtype.val heq;rw[hv])
   · have h1:card (qn B')=1:=by
      have:=(qt b).mp hb
      unfold qc at this;rw[heq_symm (Quot.mk mv B')] at this;rw[xB];exact this
     have heq := ξ₂.symm.injective (@Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp
      (le_of_eq h1)) (ξ₂.symm ⟨c,le_refl c⟩)
      (ξ₂.symm ⟨y,(hc y).resolve_left hny⟩))
     exact hny (by have hv:c=y:=mT Subtype.val heq;rw[←hv])
 · rintro⟨hge,hnc⟩;rw[hcK] at hge
   refine⟨fun h1=>by have:=(qt zX).mp h1;omega,fun a b hab => ?_⟩
   by_contra hnb;push Not at hnb;rcases hnb with ⟨ha,hb⟩
   obtain⟨A,hA⟩:=ms (qa a);obtain⟨B,hB⟩:=ms (qa b)
   have hA2:2≤A.rank+1:=by
     have:=(qt a).not.mp ha;have:=qN a
     unfold qc at *; rw[←hA] at *; change A.rank+1≠1 at *; omega
   have hB2:2≤B.rank+1:=by
     have:=(qt b).not.mp hb;have:=qN b
     unfold qc at *; rw[←hB] at *; change B.rank+1≠1 at *; omega
   have heq:=mT qa hab;change qa zX=qa (qk a b) at heq;unfold qk at heq
   rw[heq_symm (Quot.mk mv X),heq_symm _,←hA,←hB] at heq;obtain⟨ψ, _⟩:=(qq X (xb A B)).mp heq
   obtain⟨c,_,hc,⟨φ₁,_⟩,⟨φ₂,_⟩⟩:=qZ A B;let cX:qn X:=⟨ψ.toEquiv.symm c.val⟩
   have hri : ∀ t, ψ (ψ.toEquiv.symm t)=t := ψ.toEquiv.right_inv
   have hcX : ∀ u:qn X,u≤cX∨cX≤u:=fun u =>
     (hc ⟨ψ u.val⟩).imp (fun h => ψ.map_rel_iff.mp (show @LE.le _ (xb A B).lat.toLE _ _ by
       change @LE.le _ (xb A B).lat.toLE (ψ u.val) (ψ (ψ.toEquiv.symm c.val))
       rw[hri c.val];exact h))
      (fun h => ψ.map_rel_iff.mp (show @LE.le _ (xb A B).lat.toLE _ _ by
       change @LE.le _ (xb A B).lat.toLE (ψ (ψ.toEquiv.symm c.val)) (ψ u.val)
       rw[hri c.val];exact h))
   rcases hnc cX hcX with hbot | htop
   · have hpeq : ∀ p:qn A,(φ₁ p).1=c:=fun p=>mS (φ₁ p).2 (by
      have hle := ψ.map_rel_iff.mpr (hbot ⟨ψ.toEquiv.symm (φ₁ p).1.val⟩)
      change @LE.le _ (xb A B).lat.toLE (ψ (ψ.toEquiv.symm c.val))
       (ψ (ψ.toEquiv.symm (φ₁ p).1.val)) at hle
      rw[hri,hri] at hle;exact hle)
     have h1:card (qn A)≤1:=Fintype.card_le_one_iff.mpr fun p q =>
      φ₁.injective (mQ ((hpeq p).trans (hpeq q).symm))
     rw[xB] at h1;omega
   · have hpeq : ∀ p:qn B,(φ₂ p).1=c:=fun p=>mS (by
      have hle := ψ.map_rel_iff.mpr (htop ⟨ψ.toEquiv.symm (φ₂ p).1.val⟩)
      change @LE.le _ (xb A B).lat.toLE (ψ (ψ.toEquiv.symm (φ₂ p).1.val))
       (ψ (ψ.toEquiv.symm c.val)) at hle
      rw[hri,hri] at hle;exact hle) (φ₂ p).2
     have h1:card (qn B)≤1:=Fintype.card_le_one_iff.mpr fun p q =>
      φ₂.injective (mQ ((hpeq p).trans (hpeq q).symm))
     rw[xB] at h1;omega
private lemma xi {P Q : Type*} [mf P] [mf Q] (φ : P ≃o Q) : my P↔my Q:=by
 unfold my IsVerticallyIndecompPoset;rw[mN φ.toEquiv]
 exact and_congr_right fun _ =>
  ⟨fun h c hc=>(h (φ.symm c) fun x=>(hc (φ x)).imp
    (fun r => φ.map_rel_iff.mp (by simpa using r))
    (fun r => φ.map_rel_iff.mp (by simpa using r))).imp
   (fun hb y=>by simpa using φ.monotone (hb (φ.symm y)))
   (fun ht y=>by simpa using φ.monotone (ht (φ.symm y))),
  fun h c hc=>(h (φ c) fun y=>(hc (φ.symm y)).imp
    (fun r=>by simpa using φ.monotone r) (fun r=>by simpa using φ.monotone r)).imp
   (fun hb x => φ.map_rel_iff.mp (hb (φ x))) (fun ht x => φ.map_rel_iff.mp (ht (φ x)))⟩
private lemma qB (z : nA m8) : @IsMonoidAtom (nA m8) qG z ↔
    ∀(n m : ℕ) (f:m6 (n,m)→om6 (n,m)),z=traceMap m8 ⟨⟨(n,m)⟩,f⟩→my (EventualCore f):=by
 refine⟨fun hat n m f hz => ?_,fun hall => ?_⟩
 · obtain⟨X,hX, φ, _⟩:=qe (qb _ _) f
   have hzX:z=qa.symm (Quot.mk mv X) :=
    qa.injective (by
     rw[hz];exact hX.symm.trans (qa.apply_symm_apply _).symm)
   let φB:EventualCore f≃oqn X :=
    RelIso.mk ⟨fun u=>⟨φ u⟩,fun a => φ.toEquiv.symm a.val, φ.toEquiv.left_inv,
     fun a=>mT qf.mk (φ.toEquiv.right_inv a.val)⟩ (fun{_ _} => φ.map_rel_iff)
   exact(xi φB).mpr ((xy X).mp (hzX▸hat))
 · obtain⟨⟨A,f⟩,rfl⟩:=ms z;obtain⟨X,hX, φ, _⟩:=qe (qb _ _) (f:m6 A.dims→om6 A.dims)
   have hzX:traceMap m8 ⟨A,f⟩ =qa.symm (Quot.mk mv X) :=
    qa.injective (hX.symm.trans (qa.apply_symm_apply _).symm)
   let φB:EventualCore (f:m6 A.dims→om6 A.dims)≃oqn X :=
    RelIso.mk ⟨fun u=>⟨φ u⟩,fun a => φ.toEquiv.symm a.val, φ.toEquiv.left_inv,
     fun a=>mT qf.mk (φ.toEquiv.right_inv a.val)⟩ (fun{_ _} => φ.map_rel_iff)
   change @IsMonoidAtom _ qG (traceMap m8 ⟨A,f⟩)
   rw[hzX];exact(xy X).mpr ((xi φB).mp (hall A.dims.1 A.dims.2 f rfl))
private noncomputable def qo : letI:Monoid (nA m8):=qG
  FreeMonoid {u:nA m8 // IsMonoidAtom u} ≃* nA m8:=by
 classical
 letI:Monoid (nA m8):=qG
 let Atom:={u:nA m8 // IsMonoidAtom u}
 let liftF:FreeMonoid Atom →* nA m8:=FreeMonoid.lift Subtype.val
 have hcancel : ∀(u₁ u₂:Atom) (w₁ w₂:nA m8),qk u₁.1 w₁=qk u₂.1 w₂→u₁=u₂∧w₁=w₂:=by
  intro u₁ u₂ w₁ w₂ heq;obtain⟨U₁,hU₁⟩:=ms (qa u₁.1);obtain⟨U₂,hU₂⟩:=ms (qa u₂.1)
  obtain⟨W₁,hW₁⟩:=ms (qa w₁);obtain⟨W₂,hW₂⟩:=ms (qa w₂)
  have hv₁:my (qn U₁) :=
   (xy U₁).mp (by rw[hU₁,qa.symm_apply_apply];exact u₁.2)
  have hv₂:my (qn U₂) :=
   (xy U₂).mp (by rw[hU₂,qa.symm_apply_apply];exact u₂.2)
  have heq':=mT qa heq;unfold qk at heq'
  rw[qa.apply_symm_apply,qa.apply_symm_apply, ← hU₁,←hU₂,←hW₁,←hW₂] at heq'
  obtain⟨ψ, hψ⟩:=(qq _ _).mp heq';obtain⟨c₁,_,hc₁,⟨φ₁,hφ₁⟩,⟨ξ₁,hξ₁⟩⟩:=qZ U₁ W₁
  obtain⟨c₂,_,hc₂,⟨φ₂,hφ₂⟩,⟨ξ₂,hξ₂⟩⟩:=qZ U₂ W₂;let Z₂:=xb U₂ W₂;let d₁:qn Z₂:=⟨ψ c₁.val⟩
  have hri : ∀ t, ψ (ψ.toEquiv.symm t)=t := ψ.toEquiv.right_inv
  have hd₁_cut : ∀ z:qn Z₂,z≤d₁∨d₁≤z :=fun z=>(hc₁ ⟨ψ.toEquiv.symm z.val⟩).imp (fun h=>by
       have hle := ψ.map_rel_iff.mpr h
       change @LE.le _ Z₂.lat.toLE (ψ (ψ.toEquiv.symm z.val)) d₁.val at hle
       rwa[hri] at hle)
     (fun h=>by
       have hle := ψ.map_rel_iff.mpr h
       change @LE.le _ Z₂.lat.toLE d₁.val (ψ (ψ.toEquiv.symm z.val)) at hle
       rwa[hri] at hle)
  have hnot_lt : ∀{A B:mu} (hv:my (qn B)) {p q:qn Z₂} (hp : ∀ z:qn Z₂,z≤p∨p≤z)
     (α : qn A≃o{z:qn Z₂ // z≤p}) (β : qn B≃o{z:qn Z₂ // z≤q}),
     2≤Nat.card (qn A)→p≤q→p=q:=by
   intro A B hv p q hp α β hA2 hpq;let b0:qn B := β.symm ⟨p,hpq⟩
   have hb0 : ∀ b:qn B,b≤b0∨b0≤b:=fun b =>
     (hp (β b).1).imp (fun h => β.map_rel_iff.mp (show (β b).1≤(β b0).1 by
        rwa[show (β b0).1=p from mT Subtype.val (β.apply_symm_apply _)]))
       (fun h => β.map_rel_iff.mp (show (β b0).1≤(β b).1 by
        rwa[show (β b0).1=p from mT Subtype.val (β.apply_symm_apply _)]))
   rcases hv.2 b0 hb0 with hbot | htop
   · exfalso
     have h1:Nat.card (qn A)≤1:=by
       have hpeq : ∀ x:qn A,(α x).1=p:=fun x=>mS (α x).2 (by
        have:(β b0).1≤(β (β.symm ⟨(α x).1,mj (α x).2 hpq⟩)).1 := β.monotone (hbot _)
        rwa[β.apply_symm_apply, β.apply_symm_apply] at this)
       rw[mM];exact Fintype.card_le_one_iff.mpr fun x y =>
        α.injective (mQ ((hpeq x).trans (hpeq y).symm))
     omega
   · refine mS hpq ?_
     have:(β (β.symm ⟨q,le_rfl⟩)).1≤(β b0).1 := β.monotone (htop _)
     rwa[β.apply_symm_apply, β.apply_symm_apply] at this
  let α₁:qn U₁≃o{z:qn Z₂ // z≤d₁} :=
   RelIso.mk ⟨fun x=>⟨⟨ψ (φ₁ x).1.val⟩, ψ.map_rel_iff.mpr (φ₁ x).2⟩,
     fun u => φ₁.symm ⟨⟨ψ.toEquiv.symm u.1.val⟩, ψ.map_rel_iff.mp (by
       change @LE.le _ Z₂.lat.toLE (ψ (ψ.toEquiv.symm u.1.val)) d₁.val
       rw[hri];exact u.2)⟩,
     fun x => φ₁.injective (mQ (by
       rw[φ₁.apply_symm_apply];exact mT qf.mk (ψ.toEquiv.left_inv _))),
     fun u=>mQ (mT qf.mk (by
       dsimp only;rw[OrderIso.apply_symm_apply];exact ψ.toEquiv.right_inv u.1.val))⟩
     (fun{_ _} => ψ.map_rel_iff.trans φ₁.map_rel_iff)
  let γ₁:qn W₁≃o{z:qn Z₂ // d₁≤z} :=
   RelIso.mk ⟨fun y=>⟨⟨ψ (ξ₁ y).1.val⟩, ψ.map_rel_iff.mpr (ξ₁ y).2⟩,
     fun u => ξ₁.symm ⟨⟨ψ.toEquiv.symm u.1.val⟩, ψ.map_rel_iff.mp (by
       change @LE.le _ Z₂.lat.toLE d₁.val (ψ (ψ.toEquiv.symm u.1.val))
       rw[hri];exact u.2)⟩,
     fun y => ξ₁.injective (mQ (mT qf.mk (by
       dsimp only;rw[ξ₁.apply_symm_apply];exact ψ.toEquiv.left_inv _))),
     fun u=>mQ (mT qf.mk (by
       dsimp only;rw[OrderIso.apply_symm_apply];exact ψ.toEquiv.right_inv u.1.val))⟩
     (fun{_ _} => ψ.map_rel_iff.trans ξ₁.map_rel_iff)
  have hdc:d₁=c₂:=(hc₂ d₁).elim (hnot_lt hv₂ hd₁_cut α₁ φ₂ hv₁.1)
   (fun h=>(hnot_lt hv₁ hc₂ φ₂ α₁ hv₂.1 h).symm)
  have hrelU:mv U₁ U₂:=xO
   (RelIso.mk ⟨fun x => φ₂.symm ⟨(α₁ x).1,hdc▸(α₁ x).2⟩,
     fun y => α₁.symm ⟨(φ₂ y).1,hdc.symm▸(φ₂ y).2⟩,
     fun x=>by dsimp only;simp,fun y=>by dsimp only;simp⟩
     (fun{_ _} => φ₂.symm.map_rel_iff.trans α₁.map_rel_iff))
   (fun x => φ₂.injective (mQ (by
     have h1:(φ₂ (φ₂.symm ⟨(α₁ (qv U₁ x)).1,hdc▸(α₁ (qv U₁ x)).2⟩)).1 =
        (α₁ (qv U₁ x)).1:=mT Subtype.val (φ₂.apply_symm_apply _)
     have h2:(φ₂ (φ₂.symm ⟨(α₁ x).1,hdc▸(α₁ x).2⟩)).1=(α₁ x).1 :=
       mT Subtype.val (φ₂.apply_symm_apply _)
     exact h1.trans ((mT qf.mk ((mT ψ (mT qf.val (hφ₁ x))).trans
       (hψ (φ₁ x).1.val))).trans ((mT (qv Z₂) h2.symm).trans (hφ₂ _).symm)))))
  have hrelW:mv W₁ W₂:=xO
   (RelIso.mk ⟨fun x => ξ₂.symm ⟨(γ₁ x).1,hdc▸(γ₁ x).2⟩,
     fun y => γ₁.symm ⟨(ξ₂ y).1,hdc.symm▸(ξ₂ y).2⟩,
     fun x=>by dsimp only;simp,fun y=>by dsimp only;simp⟩
     (fun{_ _} => ξ₂.symm.map_rel_iff.trans γ₁.map_rel_iff))
   (fun x => ξ₂.injective (mQ (by
     have h1:(ξ₂ (ξ₂.symm ⟨(γ₁ (qv W₁ x)).1,hdc▸(γ₁ (qv W₁ x)).2⟩)).1 =
        (γ₁ (qv W₁ x)).1:=mT Subtype.val (ξ₂.apply_symm_apply _)
     have h2:(ξ₂ (ξ₂.symm ⟨(γ₁ x).1,hdc▸(γ₁ x).2⟩)).1=(γ₁ x).1 :=
       mT Subtype.val (ξ₂.apply_symm_apply _)
     exact h1.trans ((mT qf.mk ((mT ψ (mT qf.val (hξ₁ x))).trans
       (hψ (ξ₁ x).1.val))).trans ((mT (qv Z₂) h2.symm).trans (hξ₂ _).symm)))))
  exact⟨mQ (qa.injective
     (by rw[←hU₁,←hU₂];exact mt hrelU)),
   qa.injective (by rw[←hW₁,←hW₂];exact mt hrelW)⟩
 have hne_one : ∀(u:Atom) (r:FreeMonoid Atom),qk u.1 (liftF r)≠q7:=fun u r h=>by
  have hc:=mT qc h;rw[z4,(qt _).mp rfl] at hc
  have:=qN u.1;have:=(qt u.1).not.mp u.2.1
  have:=qN (liftF r);omega
 have hinj : ∀ l₁ l₂,liftF l₁=liftF l₂ → l₁=l₂:=fun l₁=>by
  induction l₁ using FreeMonoid.recOn with
  | one =>
   intro l₂ h;induction l₂ using FreeMonoid.recOn with
   | one=>rfl
   | of_mul u₂ r₂ _ =>
     rw[map_one,map_mul,FreeMonoid.lift_eval_of] at h;exact absurd h.symm (hne_one u₂ r₂)
  | of_mul u₁ r₁ ih =>
   intro l₂ h;induction l₂ using FreeMonoid.recOn with
   | one=>rw[map_one,map_mul,FreeMonoid.lift_eval_of] at h;exact absurd h (hne_one u₁ r₁)
   | of_mul u₂ r₂ _ =>
     simp only[map_mul] at h;obtain⟨hu,hr⟩:=hcancel u₁ u₂ _ _ h;rw[hu,ih _ hr]
 have hsurj:mE liftF:=fun z=>by
  induction hn:qc z using Nat.strong_induction_on generalizing z with
  | _ N ih =>
   by_cases h1:z=1
   · exact⟨1,h1.symm⟩
   · by_cases hat:IsMonoidAtom z
     · exact⟨FreeMonoid.of ⟨z,hat⟩,rfl⟩
     · unfold IsMonoidAtom at hat;push Not at hat;obtain⟨a,b,rfl,ha,hb⟩:=hat h1
       have:=qN a;have:=(qt a).not.mp ha
       have:=qN b;have:=(qt b).not.mp hb
       have:=(z4 a b).symm.trans hn
       obtain⟨wa,rfl⟩:=ih (qc a) (by omega) a rfl
       obtain⟨wb,rfl⟩:=ih (qc b) (by omega) b rfl
       exact⟨wa*wb,map_mul liftF wa wb⟩
 exact MulEquiv.ofBijective liftF ⟨hinj,hsurj⟩

/-- Free noncommutative monoid structure on `CatTrace Delta2` under coalesced vertical sum:
`CatTrace Delta2` carries a noncommutative monoid structure with unit `[([0] x [0], id)]` realized
on boundary-preserving grid endomorphisms by `gridCoalesce`, satisfying reduced-size additivity on
core and fixed-point cardinalities, least-common-multiple composition of core periods,
order-duality anti-automorphism, equivalence of monoid irreducibility with vertical
indecomposability of the eventual-image lattice (independent of the automorphism), and canonical
multiplicative isomorphism with `FreeMonoid { u : CatTrace Delta2 // IsMonoidAtom u }`. -/
theorem coalescedSum_free_noncomm_monoid :
    ∃ inst : Monoid (CatTrace Delta2),
      letI : Monoid (CatTrace Delta2) := inst
      (1 : CatTrace Delta2) = traceMap Delta2 ⟨⟨(0, 0)⟩, 𝟙 _⟩ ∧
      (∀ {n₁ m₁ n₂ m₂ : ℕ}
          (f₁ : SimplexGrid (n₁, m₁) →o SimplexGrid (n₁, m₁))
          (f₂ : SimplexGrid (n₂, m₂) →o SimplexGrid (n₂, m₂)),
        f₁ (Fin.last n₁, Fin.last m₁) = (Fin.last n₁, Fin.last m₁) →
        f₂ (0, 0) = (0, 0) →
        traceMap Delta2 ⟨⟨(n₁, m₁)⟩, f₁⟩ * traceMap Delta2 ⟨⟨(n₂, m₂)⟩, f₂⟩ =
          traceMap Delta2 ⟨⟨(n₁ + n₂, m₁ + m₂)⟩, gridCoalesce f₁ f₂⟩) ∧
      (∃ z₁ z₂ : CatTrace Delta2, z₁ * z₂ ≠ z₂ * z₁) ∧
      (∀ (z₁ z₂ : CatTrace Delta2) (N₁ N₂ : ℕ),
        HasCoreCard z₁ N₁ → HasCoreCard z₂ N₂ → HasCoreCard (z₁ * z₂) (N₁ + N₂ - 1)) ∧
      (∀ (z₁ z₂ : CatTrace Delta2) (k₁ k₂ : ℕ),
        HasCorePeriod z₁ k₁ → HasCorePeriod z₂ k₂ →
          HasCorePeriod (z₁ * z₂) (Nat.lcm k₁ k₂)) ∧
      (∀ (n₁ m₁ n₂ m₂ : ℕ)
          (f₁ : SimplexGrid (n₁, m₁) →o SimplexGrid (n₁, m₁))
          (f₂ : SimplexGrid (n₂, m₂) →o SimplexGrid (n₂, m₂)),
        f₁ (Fin.last n₁, Fin.last m₁) = (Fin.last n₁, Fin.last m₁) →
        f₂ (0, 0) = (0, 0) →
        Nat.card { p // gridCoalesce f₁ f₂ p = p } =
          Nat.card { p // f₁ p = p } + Nat.card { q // f₂ q = q } - 1) ∧
      (∀ z₁ z₂ : CatTrace Delta2,
        HasTrivialCoreAut (z₁ * z₂) ↔ HasTrivialCoreAut z₁ ∧ HasTrivialCoreAut z₂) ∧
      (traceDual 1 = 1 ∧
        ∀ z₁ z₂ : CatTrace Delta2, traceDual (z₁ * z₂) = traceDual z₂ * traceDual z₁) ∧
      (∀ z : CatTrace Delta2,
        IsMonoidAtom z ↔
          ∀ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
            z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ → IsVerticallyIndecompPoset (EventualCore f)) ∧
      Nonempty (FreeMonoid { u : CatTrace Delta2 // IsMonoidAtom u } ≃* CatTrace Delta2) := by
  let _:Monoid (nA m8):=qG
  have hnc : ∃ z₁ z₂:nA m8,z₁*z₂≠z₂*z₁:=by
    let c2:nA m8:=traceMap m8 ⟨⟨(1,0)⟩, 𝟙 _⟩;let b2:nA m8:=traceMap m8 ⟨⟨(1,1)⟩, 𝟙 _⟩
    refine⟨c2,b2,fun heq => ?_⟩
    have hmul:=q3 (OrderHom.id:m6 (1,0)→o_) (OrderHom.id:m6 (1,1)→o_) rfl rfl
    have h4:=(trace_duality_involution_and_threshold).2.2.2.2.1
    have hc2:qc c2=2:=(qF OrderHom.id).trans
      ((mN ⟨Subtype.val,fun p=>⟨p,fun _=>⟨p,Function.iterate_id _▸rfl⟩⟩,
        fun _=>rfl,fun _=>rfl⟩).trans (by
          rw[mM,mr];simp only[mL]))
    have hb2:qc b2=4:=(qF OrderHom.id).trans
      ((mN ⟨Subtype.val,fun p=>⟨p,fun _=>⟨p,Function.iterate_id _▸rfl⟩⟩,
        fun _=>rfl,fun _=>rfl⟩).trans (by
          rw[mM,mr];simp only[mL]))
    have hsd:traceDual (qk c2 b2)=qk c2 b2:=by
      rw[qaI,h4 b2 4 ((qi _ _).mpr hb2) le_rfl,
        h4 c2 2 ((qi _ _).mpr hc2) (by omega)];exact heq.symm
    let g:=gridCoalesce (OrderHom.id:m6 (1,0)→o_) (OrderHom.id:m6 (1,1)→o_)
    have hcb:qk c2 b2=traceMap m8 ⟨⟨(2,1)⟩,g⟩:=hmul;rw[hcb] at hsd;obtain⟨θ, _⟩:=(q6 _ _).mp hsd
    let ψ : (EventualCore g)ᵒᵈ ≃o EventualCore g:=(zU g).trans θ
    have hmem : ∀ p:m6 (2,1),p≠(0,1) → ∀ k, ∃ y,(g^[k]) y=p:=fun p hp k =>
      ⟨p,by
        have hf:g p=p:=by
          rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hp | rfl
        induction k with | zero=>rfl | succ _ ih=>rw[mA,ih,hf]⟩
    let mkG : ∀ p:m6 (2,1),p≠(0,1)→EventualCore g:=fun p h=>⟨p,hmem p h⟩
    have h10 : ∀ w:EventualCore g,w=mkG (0,0) (by intro h;cases h) ∨
        mkG (1,0) (by intro h;cases h)≤w:=fun⟨⟨a,b⟩,hw⟩=>by
      fin_cases a <;> fin_cases b
      · exact Or.inl rfl
      · exfalso;obtain⟨⟨x,y⟩,h⟩:=hw 1;fin_cases x <;> fin_cases y <;> cases h
      · exact Or.inr ⟨le_rfl,mV _⟩
      · exact Or.inr ⟨le_rfl,mV _⟩
      · exact Or.inr ⟨Fin.le_def.mpr (show 1≤2 by omega),mV _⟩
      · exact Or.inr ⟨Fin.le_def.mpr (show 1≤2 by omega),mV _⟩
    let w0:=OrderDual.ofDual (ψ.symm (mkG (1,0) (by intro h;cases h)))
    have htopG : ∀ u:EventualCore g,u≤mkG (2,1) (by intro h;cases h) :=
      fun u=>⟨mW u.1.1,mW u.1.2⟩
    have hup : ∀ v:EventualCore g,v=mkG (2,1) (by intro h;cases h)∨v≤w0:=fun v =>
      (h10 (ψ (OrderDual.toDual v))).imp
        (fun h0=>mQ (mS (htopG v) (by
          change OrderDual.toDual v≤OrderDual.toDual (mkG (2,1) (by intro h;cases h))
          rw[← ψ.map_rel_iff,h0]
          exact⟨mV _,mV _⟩)))
        (fun h=>by
          change ψ.symm _≤OrderDual.toDual v;rwa[← ψ.map_rel_iff, ψ.apply_symm_apply])
    have h20:=(hup (mkG (2,0) (by intro h;cases h))).resolve_left (fun h=>by cases h)
    have h11:=(hup (mkG (1,1) (by intro h;cases h))).resolve_left (fun h=>by cases h)
    have hw0:w0=mkG (2,1) (by intro h;cases h) :=
      mQ (mS (htopG w0) ⟨h20.1,h11.2⟩)
    have hbad:mkG (1,0) (by intro h;cases h)≤mkG (0,0) (by intro h;cases h):=by
      let h10':=mkG (1,0) (by intro h;cases h)
      let h00':=mkG (0,0) (by intro h;cases h)
      exact(ψ.symm.map_rel_iff (a:=h10') (b:=h00')).mp (show OrderDual.ofDual (ψ.symm h00')≤w0 by
          rw[hw0];exact⟨mW _,mW _⟩)
    have:(1 : ℕ)≤0:=hbad.1;omega
  refine⟨qG,rfl,fun f₁ f₂ h1 h2=>q3 f₁ f₂ h1 h2,hnc,fun z₁ z₂ N₁ N₂ h1 h2=>by
      exact(qi _ _).mpr ((qi _ _).mp h1▸(qi _ _).mp h2▸z4 z₁ z₂),
    fun z₁ z₂ k₁ k₂ h1 h2=>by exact(xp _ _).mpr ((xp _ _).mp h1▸(xp _ _).mp h2▸(zA z₁ z₂).1),
    fun n₁ m₁ n₂ m₂ f₁ f₂ h1 h2=>by rw[←q8,←q3 f₁ f₂ h1 h2,(zA _ _).2,q8,q8],
    fun z₁ z₂=>by
      simp only[zT,zZ];change qL (qk z₁ z₂)=1↔_;rw[(zA z₁ z₂).1]
      exact⟨fun h=>⟨Nat.dvd_one.mp (h▸Nat.dvd_lcm_left _ _),
          Nat.dvd_one.mp (h▸Nat.dvd_lcm_right _ _)⟩,
        fun⟨h1,h2⟩=>by rw[h1,h2];rfl⟩,
    ⟨(trace_duality_involution_and_threshold).2.2.2.2.1 q7 1
        ((qi _ _).mpr ((qt _).mp rfl)) (by omega),qaI⟩,
    qB,⟨qo⟩⟩

/-- Number of trace classes in `CatTrace Delta2` of core cardinality `N`, and number of unmarked
finite nonempty planar lattice isomorphism classes of cardinality `N`. -/
noncomputable def traceCardCount (N : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 // HasCoreCard z N }

/-- Number of unmarked finite nonempty planar lattice classes (identity-automorphism trace classes
in `CatTrace Delta2`) of core cardinality `N`. -/
noncomputable def planarLatCardCount (N : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 // HasCoreCard z N ∧ HasTrivialCoreAut z }

/-- Number of vertically indecomposable trace classes in `CatTrace Delta2` of reduced size `m`
(core cardinality `m + 1`). -/
noncomputable def indecompTraceCount (m : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 //
    HasCoreCard z (m + 1) ∧
      ∀ (n k : ℕ) (f : SimplexGrid (n, k) →o SimplexGrid (n, k)),
        z = traceMap Delta2 ⟨⟨(n, k)⟩, f⟩ → IsVerticallyIndecompPoset (EventualCore f) }

/-- Number of vertically indecomposable unmarked finite planar lattice classes of reduced size `m`
(core cardinality `m + 1`). -/
noncomputable def indecompLatCount (m : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 //
    HasCoreCard z (m + 1) ∧ HasTrivialCoreAut z ∧
      ∀ (n k : ℕ) (f : SimplexGrid (n, k) →o SimplexGrid (n, k)),
        z = traceMap Delta2 ⟨⟨(n, k)⟩, f⟩ → IsVerticallyIndecompPoset (EventualCore f) }

/-- Cardinality of the trace image `tr_{Delta2}(End([n] x [m]))` inside `CatTrace Delta2`. -/
noncomputable def gridTraceImageCard (n m : ℕ) : ℕ :=
  Nat.card (Set.range fun f : SimplexGrid (n, m) →o SimplexGrid (n, m) =>
    traceMap Delta2 ⟨⟨(n, m)⟩, f⟩)

private lemma zK (N : ℕ) : Finite {z:nA m8 // mz z N}:=by
  classical
  cases N with
  | zero=>exact @Finite.of_subsingleton _ ⟨fun a _=>mR (by
      have:=(qi _ _).mp a.2;have:=qN a.1;omega)⟩
  | succ r =>
    let RelS:=Fin (r+1)→Fin (r+1)→Prop;let PairS:=RelS×mb (Fin (r+1))
    let enc:{z:nA m8 // mz z (r+1)}→Set PairS:=fun u p =>
      ∃ X:mu,Quot.mk mv X=qa u.1 ∧
        ∃ h:X.rank=r,
          (∀ a b:Fin (r+1),p.1 a b ↔
            @LE.le _ X.lat.toLE (Fin.cast (mT (· + 1) h.symm) a)
              (Fin.cast (mT (· + 1) h.symm) b)) ∧
          (∀ a:Fin (r+1),p.2 a=Fin.cast (mT (· + 1) h) (X.aut (Fin.cast (mT (· + 1) h.symm) a)))
    refine Finite.of_injective enc fun u₁ u₂ heq=>mQ ?_
    obtain⟨X,hX⟩:=ms (qa u₁.1)
    have hr:X.rank=r:=by
      have hc:=(qi _ _).mp u₁.2;unfold qc at hc;rw[←hX] at hc;change X.rank+1=r+1 at hc;omega
    let p₀:PairS :=
      (fun a b=>@LE.le _ X.lat.toLE (Fin.cast (mT (· + 1) hr.symm) a)
          (Fin.cast (mT (· + 1) hr.symm) b),
        (finCongr (mT (· + 1) hr.symm)).trans (X.aut.toEquiv.trans (finCongr (mT (· + 1) hr))))
    have hm1:enc u₁ p₀:=⟨X,hX,hr,fun _ _=>Iff.rfl,fun _=>rfl⟩;have hm2:enc u₂ p₀:=heq▸hm1
    rcases hm2 with ⟨Y,hY,hrY,hleY,hautY⟩
    apply qa.injective;rw[←hX,←hY];apply mt
    let cX:=finCongr (mT (· + 1) hr);let cY:=finCongr (mT (· + 1) hrY.symm)
    refine⟨RelIso.mk (cX.trans cY) (fun{a b}=>(hleY (cX a) (cX b)).symm.trans
        (by change @LE.le _ X.lat.toLE (cX.symm (cX a)) (cX.symm (cX b)) ↔ _
            rw[cX.symm_apply_apply,cX.symm_apply_apply])),
      fun a=>by
        have ha:=hautY (cX a);change cX (X.aut (cX.symm (cX a)))=cY.symm (Y.aut (cY (cX a))) at ha
        rw[cX.symm_apply_apply] at ha
        exact(mT cY ha).trans (cY.apply_symm_apply _)⟩
private lemma qad (P : nA m8 → Prop) (h1 : P q7)
    (hmul : ∀ a b, P (qk a b) ↔ P a ∧ P b) (m : ℕ) (hm : 1 ≤ m) :
  Nat.card {z:nA m8 // mz z (m+1)∧P z} =
    (Icc 1 m).sum (fun j =>
     Nat.card { z:nA m8 // mz z (j+1)∧P z ∧@IsMonoidAtom _ qG z} *
      Nat.card {z:nA m8 // mz z (m+1-j)∧P z}):=by
 classical
 let _:Monoid (nA m8):=qG;let _ : ∀ N,Finite {z:nA m8 // mz z N}:=zK
 let _ : ∀ N,Finite {z:nA m8 // mz z N∧P z}:=fun N =>
  Finite.of_injective (fun u=>(⟨u.1,u.2.1⟩:{z // mz z N}))
    (fun _ _ h=>mQ (mT (fun t:{z // mz z _}=>t.1) h))
 let _ : ∀ j,Finite {z:nA m8 // mz z (j+1)∧P z∧IsMonoidAtom z} :=
  fun j=>Finite.of_injective (fun u=>(⟨u.1,u.2.1⟩:{z // mz z (j+1)}))
    (fun _ _ h=>mQ (mT (fun t:{z // mz z _}=>t.1) h))
 let Rhs := Σ j:{j : ℕ // j∈Icc 1 m},
  {z:nA m8 // mz z (j.1+1)∧P z∧IsMonoidAtom z} × {z:nA m8 // mz z (m+1-j.1)∧P z}
 let toZ:Rhs→{z:nA m8 // mz z (m+1)∧P z}:=fun⟨j,u,w⟩ =>
  ⟨qk u.1 w.1,
    (qi _ _).mpr (by
     have hj:=Finset.mem_Icc.mp j.2
     rw[z4,(qi _ _).mp u.2.1,(qi _ _).mp w.2.1];omega),
    (hmul u.1 w.1).mpr ⟨u.2.2.1,w.2.2⟩⟩
 have hbij:mC toZ:=by
  refine⟨fun⟨j₁,u₁,w₁⟩ ⟨j₂,u₂,w₂⟩ h => ?_,fun⟨z,hz,hp⟩ => ?_⟩
  · have heq:qo (FreeMonoid.of ⟨u₁.1,u₁.2.2.2⟩ *qo.symm w₁.1) =
     qo (FreeMonoid.of ⟨u₂.1,u₂.2.2.2⟩ *qo.symm w₂.1):=by
     rw[map_mul,map_mul,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
     have ho : ∀ a:{u // IsMonoidAtom u},qo (FreeMonoid.of a)=a.1 :=
      fun a=>@FreeMonoid.lift_eval_of _ _ qG Subtype.val a
     rw[ho,ho];exact mT Subtype.val h
    have hlist:=qo.injective heq;have hu:u₁.1=u₂.1:=mT Subtype.val (List.cons.inj hlist).1
    have hw:w₁.1=w₂.1:=by exact qo.symm.injective (List.cons.inj hlist).2
    have hj:j₁=j₂:=mQ (by
     have c1:=(qi _ _).mp u₁.2.1;have c2:=(qi _ _).mp u₂.2.1
     rw[hu] at c1;omega)
    subst hj;exact mT (Sigma.mk j₁) (mm (mQ hu) (mQ hw))
  · obtain⟨l,rfl⟩:=qo.surjective z
    induction l using FreeMonoid.recOn with
    | one =>
     have hc:=(qi _ _).mp hz;rw[map_one] at hc;change qc q7=m+1 at hc
     rw[(qt _).mp rfl] at hc;omega
    | of_mul u r _ =>
     let w:=qo r
     have hmul_eq:qo (FreeMonoid.of u*r)=qk u.1 w:=by
      rw[map_mul];have ho:qo (FreeMonoid.of u)=u.1 :=
       @FreeMonoid.lift_eval_of _ _ qG Subtype.val u
      rw[ho];rfl
     have hcu:2≤qc u.1:=by have:=qN u.1;have:=(qt _).not.mp u.2.1;omega
     have hcw:=qN w
     have htot:qc u.1+qc w-1=m+1:=by have:=(qi _ _).mp hz;rwa[hmul_eq,z4] at this
     have ⟨hpu,hpw⟩:=(hmul u.1 w).mp (hmul_eq▸hp);let j : ℕ := qc u.1-1
     exact⟨⟨⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,
      ⟨u.1,(qi _ _).mpr (show qc u.1=j+1 by omega),hpu,u.2⟩,
      ⟨w,(qi _ _).mpr (show qc w=m+1-j by omega),hpw⟩⟩,
      mQ hmul_eq.symm⟩
 let _:=h1;rw[←mN (mP toZ hbij)]
 cases nonempty_fintype Rhs
 simp only[Rhs,Nat.card_sigma,Nat.card_prod]
 exact Finset.sum_attach (Icc 1 m) (fun j =>
  Nat.card {z // mz z (j+1)∧P z∧@IsMonoidAtom _ qG z} *Nat.card {z // mz z (m+1-j)∧P z})
private def qs : Fin 5→m6 (2,1)
 | 0=>(0,0) | 1=>(1,0) | 2=>(2,0) | 3=>(0,1) | 4=>(2,1)
private lemma qaT : ∃ r:m6 (2,1)→om6 (2,1),(∀ i:Fin 5,r (qs i)=qs i) ∧
   (∀ p:m6 (2,1), ∃ i:Fin 5,r p=qs i):=by
 let rF:m6 (2,1)→m6 (2,1):=fun p=>if p=(1,1) then (2,1) else p
 refine⟨⟨rF,fun⟨a1,a2⟩ ⟨b1,b2⟩ h=>by
   dsimp only[rF]
   by_cases ha:(a1,a2)=(1,1) <;> by_cases hb:(b1,b2)=(1,1)
   · rw[if_pos ha,if_pos hb]
   · rw[if_pos ha,if_neg hb];have ha1:a1=1:=(Prod.mk.inj ha).1;have ha2:a2=1:=(Prod.mk.inj ha).2
     subst ha1;subst ha2;have h1:1≤b1.1:=h.1;have h2:1≤b2.1:=h.2
     have hb1lt:b1.1<3:=b1.2;have hb2lt:b2.1<2:=b2.2
     have hb2:b2=1:=me (show b2.1=1 by omega)
     have hb1:b1=2:=me (show b1.1=2 by
      by_contra hc;exact hb (mm (me (show b1.1=1 by omega)) hb2))
     rw[hb1,hb2]
   · rw[if_neg ha,if_pos hb];exact⟨mW _,mW _⟩
   · rw[if_neg ha,if_neg hb];exact h⟩,
  fun i=>by fin_cases i <;> rfl,
  fun⟨a,b⟩=>by
   fin_cases a <;> fin_cases b
   · exact⟨0,rfl⟩
   · exact⟨3,rfl⟩
   · exact⟨1,rfl⟩
   · exact⟨4,rfl⟩
   · exact⟨2,rfl⟩
   · exact⟨4,rfl⟩⟩
private lemma qaq {K : Type*} [Lattice K] [mi K] [mh K] (hc : card K = 5) (hv : my K) :
    mh (K≃om4 3) ∨(∃ φ : Fin 5≃K, ∀ i j:Fin 5, φ i ≤ φ j↔qs i≤qs j):=by
  classical
  obtain⟨bot,top,hbt⟩:=zb K
  have hbt_ne:bot≠top:=fun h=>by
    have:card K≤1:=Fintype.card_le_one_iff.mpr fun a b =>
      le_antisymm (mj (hbt a).2 (mj (le_of_eq h.symm) (hbt b).1))
        (mj (hbt b).2 (mj (le_of_eq h.symm) (hbt a).1))
    omega
  let I:Finset K:=univ.filter (fun x=>x≠bot∧x≠top)
  have hIc:I.card=3:=by
    have hun:I ∪ {bot,top}=univ:=Finset.ext fun x=>by
      simp only[I,Finset.mem_union,mF,mI,true_and,mG,mH];tauto
    have hdj:Disjoint I {bot,top}:=Finset.disjoint_left.mpr fun x hx h2=>by
      have ⟨h1,h2'⟩:=(Finset.mem_filter.mp hx).2;simp only[mG,mH] at h2;exact h2.elim h1 h2'
    have:=Finset.card_union_of_disjoint hdj
    rw[hun,card_univ,hc,Finset.card_pair hbt_ne] at this;omega
  have hnc : ∀ x∈I, ∃ y∈I, ¬x≤y ∧ ¬y≤x:=fun x hx=>by
    obtain⟨hxb,hxt⟩:=(Finset.mem_filter.mp hx).2
    by_contra hall;push Not at hall
    have hcut : ∀ z:K,z≤x∨x≤z:=fun z=>by
      by_cases hzb:z=bot
      · exact Or.inl (hzb▸(hbt x).1)
      · by_cases hzt:z=top
        · exact Or.inr (hzt▸(hbt x).2)
        · exact(em (x≤z)).elim Or.inr fun hn =>
            Or.inl (hall z (Finset.mem_filter.mpr ⟨mI _,hzb,hzt⟩) hn)
    rcases hv.2 x hcut with hb | ht
    · exact hxb (mS (hb bot) (hbt x).1)
    · exact hxt (mS (hbt x).2 (ht top))
  obtain⟨a,b,c,hab,hac,hbc,hIeq⟩:=Finset.card_eq_three.mp hIc
  have hmemK : ∀ x:K,x=bot∨x=a∨x=b∨x=c∨x=top:=fun x=>by
    by_cases hxb:x=bot
    · exact Or.inl hxb
    · by_cases hxt:x=top
      · exact Or.inr (Or.inr (Or.inr (Or.inr hxt)))
      · have hxI:x∈I:=Finset.mem_filter.mpr ⟨mI _,hxb,hxt⟩;rw[hIeq] at hxI;simp only[mG,mH] at hxI
        rcases hxI with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have haI:a∈I:=hIeq▸by simp
  have hbI:b∈I:=hIeq▸by simp
  have hcI:c∈I:=hIeq▸by simp
  have ⟨hab0,hat0⟩:=(Finset.mem_filter.mp haI).2;have ⟨hbb0,hbt0⟩:=(Finset.mem_filter.mp hbI).2
  have ⟨hcb0,hct0⟩:=(Finset.mem_filter.mp hcI).2
  by_cases hanti : ∀ x∈I, ∀ y∈I,x≤y→x=y
  · left
    let f:m4 3→K
      | .bot=>bot | .atom 0=>a | .atom 1=>b | .atom 2=>c | .top=>top
    have hrel : ∀ u v,f u ≤ f v↔u≤v:=fun u v=>by
      cases u with
      | bot=>exact⟨fun _=>trivial,fun _=>(hbt _).1⟩
      | top=>cases v with
        | top=>exact⟨fun _=>trivial,fun _=>le_rfl⟩
        | bot=>exact⟨fun h=>hbt_ne (mS (hbt top).1 h),mR⟩
        | atom j =>
          fin_cases j
          · exact⟨fun h=>hat0 (mS (hbt _).2 h),mR⟩
          · exact⟨fun h=>hbt0 (mS (hbt _).2 h),mR⟩
          · exact⟨fun h=>hct0 (mS (hbt _).2 h),mR⟩
      | atom i =>
        have hfi:f (.atom i)∈I:=by fin_cases i <;> assumption
        have hfb:f (.atom i)≠bot:=(Finset.mem_filter.mp hfi).2.1
        cases v with
        | bot=>exact⟨fun h=>hfb (mS h (hbt _).1),mR⟩
        | top=>exact⟨fun _=>trivial,fun _=>(hbt _).2⟩
        | atom j =>
          have hfj:f (.atom j)∈I:=by fin_cases j <;> assumption
          refine⟨fun h => ?_,fun h=>h▸le_rfl⟩
          have he:=hanti _ hfi _ hfj h
          fin_cases i <;> fin_cases j
          · rfl
          · exact mR (hab he)
          · exact mR (hac he)
          · exact mR (hab he.symm)
          · rfl
          · exact mR (hbc he)
          · exact mR (hac he.symm)
          · exact mR (hbc he.symm)
          · rfl
    refine⟨(RelIso.mk (mP f ⟨fun u v h =>
        le_antisymm ((hrel u v).mp (le_of_eq h)) ((hrel v u).mp (le_of_eq h.symm)),
      fun x=>by
        rcases hmemK x with rfl | rfl | rfl | rfl | rfl
        · exact⟨.bot,rfl⟩
        · exact⟨.atom 0,rfl⟩
        · exact⟨.atom 1,rfl⟩
        · exact⟨.atom 2,rfl⟩
        · exact⟨.top,rfl⟩⟩) (hrel _ _)).symm⟩
  · right;push Not at hanti
    rcases hanti with ⟨u,huI,v,hvI,huv,hne_uv⟩
    obtain⟨w,hwI,huw,hwu⟩:=hnc u huI;have hwu_ne:w≠u:=fun h=>huw (h▸le_rfl)
    have hwv_ne:w≠v:=fun h=>huw (h▸huv);obtain⟨w',hw'I,hvw',hw'v⟩:=hnc v hvI
    have hww':w'=w:=by
      have : ∀ z∈I,z=u∨z=v∨z=w:=fun z hz=>by
        by_contra hn;push Not at hn
        have h4:({u,v,w,z}:Finset K).card=4:=by
          rw[mJ (by simp[hne_uv,hwu_ne.symm,hn.1.symm]),
            mJ (by simp[hwv_ne.symm,hn.2.1.symm]),
            Finset.card_pair hn.2.2.symm]
        have hle:=Finset.card_le_card (show {u,v,w,z}⊆I from fun t ht=>by
          simp only[mG,mH] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> assumption)
        omega
      rcases this w' hw'I with rfl | rfl | rfl
      · exact absurd huv hw'v
      · exact absurd le_rfl hvw'
      · rfl
    subst hww';have ⟨hub,hut⟩:=(Finset.mem_filter.mp huI).2
    have ⟨hvb,hvt⟩:=(Finset.mem_filter.mp hvI).2;have ⟨hwb,hwt⟩:=(Finset.mem_filter.mp hwI).2
    have hvu : ¬v≤u:=fun h=>hne_uv (mS huv h);let f:Fin 5→K | 0=>bot | 1=>u | 2=>v | 3=>w' | 4=>top
    have hrel : ∀ i j:Fin 5,f i ≤ f j↔qs i≤qs j:=fun i j=>by
      fin_cases i <;> fin_cases j <;> dsimp only[f,qs] <;> (
        first
        | exact⟨fun _=>le_rfl,fun _=>le_rfl⟩
        | exact⟨fun _=>⟨mV _,mV _⟩,fun _=>(hbt _).1⟩
        | exact⟨fun _=>⟨mW _,mW _⟩,fun _=>(hbt _).2⟩
        | exact⟨fun _=>⟨Fin.le_def.mpr (show 1≤2 by omega),le_rfl⟩,fun _=>huv⟩
        | exact⟨fun h=>mR (by
            first
            | exact hvu h
            | exact huw h
            | exact hwu h
            | exact hvw' h
            | exact hw'v h
            | exact hub (mS h (hbt _).1)
            | exact hvb (mS h (hbt _).1)
            | exact hwb (mS h (hbt _).1)
            | exact hut (mS (hbt _).2 h)
            | exact hvt (mS (hbt _).2 h)
            | exact hwt (mS (hbt _).2 h)
            | exact hbt_ne (mS (hbt _).2 h)),
          fun⟨h1,h2⟩=>mR (by
            first
            | exact mO _ h1
            | exact mO _ h2
            | exact Nat.not_succ_le_self 1 h1)⟩)
    have hinj:mD f:=fun i j h=>by
      have h1:=(hrel i j).mp (le_of_eq h);have h2:=(hrel j i).mp (le_of_eq h.symm)
      have he:=mS h1 h2
      fin_cases i <;> fin_cases j <;> first | rfl | cases he
    exact⟨mP f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj,by rw[mL,hc]⟩),hrel⟩
private lemma qaD : Nat.card (mc 0)=1∧Nat.card (mc 2)=2 ∧Nat.card (mc 3)=3:=by
  let mkP : ∀(k : ℕ) (l:List ℕ),(∀ m∈l,0<m) → l.sum=k→mc k :=
    fun k l hp hs=>⟨(l:Multiset ℕ),fun hm=>hp _ (Multiset.mem_coe.mp hm),
      by rwa[Multiset.sum_coe]⟩
  have hpart_le : ∀{k : ℕ} (P:mc k) (m : ℕ),m∈P.parts→1≤m∧m≤k :=
    fun P _ hm=>⟨P.parts_pos hm,by rw[←P.parts_sum];exact Multiset.le_sum_of_mem hm⟩
  have h0:Nat.card (mc 0)=1 :=
    (mN (mP (fun _:Fin 1=>mkP 0 [] (by simp) rfl)
      ⟨fun a b _=>Subsingleton.elim a b,fun P=>⟨0,Nat.Partition.ext
        (show (0:Multiset ℕ)=P.parts from (Multiset.eq_zero_of_forall_notMem fun m hm =>
          by have:=hpart_le P m hm;omega).symm)⟩⟩)).symm.trans (Nat.card_fin 1)
  have hlist_rep : ∀(M:Multiset ℕ) (r : ℕ),(∀ m∈M,m=1)→M.sum=r →
      M=Multiset.replicate r 1:=fun M r h1 hs=>by
    have heq:M=Multiset.replicate M.card 1:=Multiset.eq_replicate_card.mpr h1
    have hsr:M.card=r:=by
      rw[←hs];conv_rhs=>rw[heq]
      rw[Multiset.sum_replicate,smul_eq_mul,mul_one]
    rwa[hsr] at heq
  have h2:Nat.card (mc 2)=2:=by
    let f:Fin 2→mc 2
      | 0=>mkP 2 [1,1] (by simp) rfl
      | 1=>mkP 2 [2] (by simp) rfl
    conv_rhs=>rw[←Nat.card_fin 2]
    symm;refine mN (mP (α := Fin 2) f ⟨fun i j h=>by
        have hc:=mT (fun P:mc 2=>P.parts.card) h
        fin_cases i <;> fin_cases j
        · rfl
        · dsimp[f,mkP] at hc;simp at hc
        · dsimp[f,mkP] at hc;simp at hc
        · rfl,
      fun P=>by
        by_cases h2m:(2 : ℕ)∈P.parts
        · obtain⟨Q,hQ⟩:=Multiset.exists_cons_of_mem h2m
          have hQs:Q.sum=0:=by have:=P.parts_sum;rw[hQ,Multiset.sum_cons] at this;omega
          have hQ0:Q=0:=Multiset.eq_zero_of_forall_notMem fun m hm=>by
            have h1:0<m:=P.parts_pos (hQ▸Multiset.mem_cons_of_mem hm)
            have h2:m≤Q.sum:=Multiset.le_sum_of_mem hm;omega
          exact⟨1,Nat.Partition.ext (by dsimp[f,mkP];rw[hQ,hQ0];rfl)⟩
        · refine⟨0,Nat.Partition.ext ?_⟩
          dsimp[f,mkP];refine((hlist_rep P.parts 2 (fun m hm => ?_) P.parts_sum).trans rfl).symm
          have:=hpart_le P m hm;have:m≠2:=fun he=>h2m (he▸hm);omega⟩)
  have h3:Nat.card (mc 3)=3:=by
    let f:Fin 3→mc 3
      | 0=>mkP 3 [1,1,1] (by simp) rfl
      | 1=>mkP 3 [2,1] (by simp) rfl
      | 2=>mkP 3 [3] (by simp) rfl
    conv_rhs=>rw[←Nat.card_fin 3]
    symm
    refine mN (mP (α := Fin 3) f ⟨fun i j h=>by
        have hc:=mT (fun P:mc 3=>P.parts.card) h
        fin_cases i <;> fin_cases j <;> (first | rfl | (dsimp [f, mkP] at hc; simp at hc)),
      fun P=>by
        by_cases h3m:(3 : ℕ)∈P.parts
        · obtain⟨Q,hQ⟩:=Multiset.exists_cons_of_mem h3m
          have hQs:Q.sum=0:=by have:=P.parts_sum;rw[hQ,Multiset.sum_cons] at this;omega
          have hQ0:Q=0:=Multiset.eq_zero_of_forall_notMem fun m hm=>by
            have h1:0<m:=P.parts_pos (hQ▸Multiset.mem_cons_of_mem hm)
            have h2:m≤Q.sum:=Multiset.le_sum_of_mem hm;omega
          exact⟨2,Nat.Partition.ext (by dsimp[f,mkP];rw[hQ,hQ0];rfl)⟩
        · by_cases h2m:(2 : ℕ)∈P.parts
          · obtain⟨Q,hQ⟩:=Multiset.exists_cons_of_mem h2m
            have hQs:Q.sum=1:=by have:=P.parts_sum;rw[hQ,Multiset.sum_cons] at this;omega
            have hQ1:Q=Multiset.replicate 1 1:=hlist_rep Q 1 (fun m hm=>by
              have h1:0<m:=P.parts_pos (hQ▸Multiset.mem_cons_of_mem hm)
              have h2:m≤Q.sum:=Multiset.le_sum_of_mem hm;omega) hQs
            exact⟨1,Nat.Partition.ext (by dsimp[f,mkP];rw[hQ,hQ1];rfl)⟩
          · refine⟨0,Nat.Partition.ext ?_⟩
            dsimp[f,mkP];refine((hlist_rep P.parts 3 (fun m hm => ?_) P.parts_sum).trans rfl).symm
            have:=hpart_le P m hm
            have:m≠3:=fun he=>h3m (he▸hm)
            have:m≠2:=fun he=>h2m (he▸hm);omega⟩)
  exact⟨h0,h2,h3⟩
private lemma qa0
      (hc1 : traceCardCount 1 = 1) (c2 : traceCardCount 2 = 1) (c3 : traceCardCount 3 = 1)
      (c4 : traceCardCount 4 = 3) (c5 : traceCardCount 5 = 9)
      (hv2 : indecompTraceCount 2 = 0)
      (hp2 : Nat.card (mc 2) = 2) (hp3 : Nat.card (mc 3) = 3)
      (hdiam_card : ∀ k : ℕ, Nat.card { z // m3 k z } = Nat.card (mc k))
      (hd_iff : ∀ k : ℕ, k = 0 ∨ k = 2 → ∀ z : nA m8,
        (mz z (k + 2) ∧ ∀ (n r : ℕ) (f : m6 (n, r) →o m6 (n, r)),
          z = traceMap m8 ⟨⟨(n, r)⟩, f⟩ → my (EventualCore f)) ↔
        m3 k z)
      (zN5 : nA m8) (hd4_iff : ∀ z : nA m8,
        (mz z 5 ∧ ∀ (n r : ℕ) (f : m6 (n, r) →o m6 (n, r)),
          z = traceMap m8 ⟨⟨(n, r)⟩, f⟩ → my (EventualCore f)) ↔
        m3 3 z ∨ z = zN5)
      (hzN5 : zN5 ∈ Set.range
        (fun f : m6 (2, 1) →o m6 (2, 1) => traceMap m8 ⟨⟨(2, 1)⟩, f⟩)) :
    (∀ n : ℕ, gridTraceImageCard n 0=n+1) ∧gridTraceImageCard 1 1=5∧gridTraceImageCard 2 1=12:=by
 let _ : ∀ N,Finite {z:nA m8 // mz z N}:=zK
 have hsum4 : ∀ a : ℕ → ℕ, (Icc 1 4).sum a=a 1+a 2+a 3+a 4:=fun a=>by
  have hI : ∀ k,Icc 1 (k+1)=insert (k+1) (Icc 1 k):=fun k =>
    Finset.ext fun x=>by simp only[Finset.mem_Icc,mG];omega
  have h0:Icc 1 0 = ∅ := Finset.ext fun x=>by simp
  rw[hI 3,sum_insert (by simp),hI 2,sum_insert (by simp),
    hI 1,sum_insert (by simp),hI 0,h0,sum_insert (by simp),sum_empty]
  change a 4+(a 3+(a 2+(a 1+0)))=a 1+a 2+a 3+a 4;omega
 have hch_mem : ∀(n m k : ℕ),1≤k→k≤n+m+1 →
    traceMap m8 ⟨⟨(k-1,0)⟩, 𝟙 _⟩∈Set.range
      (fun f:m6 (n,m)→om6 (n,m)=>traceMap m8 ⟨⟨(n,m)⟩,f⟩):=by
  intro n m k hk1 hkle
  let emb:m6 (k-1,0)→om6 (n,m) :=
    ⟨fun p=>if hp:p.1.1≤n then (⟨p.1.1,by omega⟩,0)
      else (Fin.last n,⟨p.1.1-n,by have:=p.1.2;omega⟩),
      fun a b hab=>by
        have h:a.1.1≤b.1.1:=hab.1
        dsimp only;split_ifs with ha hb hb
        · exact⟨Fin.le_def.mpr h,le_rfl⟩
        · exact⟨mW _,mV _⟩
        · omega
        · exact⟨le_rfl,Fin.le_def.mpr (by dsimp;omega)⟩⟩
  let ret:m6 (n,m)→om6 (k-1,0) :=
    ⟨fun q=>(⟨min (k-1) (q.1.1+q.2.1),by omega⟩,0),
      fun a b hab=>⟨Fin.le_def.mpr (min_le_min_left _ (Nat.add_le_add hab.1 hab.2)),le_rfl⟩⟩
  have hre:ret.comp emb=OrderHom.id:=mX _ _ (funext fun p=>by
    refine mm (me ?_) (Fin.eq_zero p.2).symm
    have:=p.1.2;by_cases hp:p.1.1≤n
    · have he:emb p=(⟨p.1.1,by omega⟩,0):=dif_pos hp
      change min (k-1) ((emb p).1.1+(emb p).2.1)=p.1.1;rw[he];dsimp;omega
    · have he:emb p=(Fin.last n,⟨p.1.1-n,by omega⟩):=dif_neg hp
      change min (k-1) ((emb p).1.1+(emb p).2.1)=p.1.1;rw[he];dsimp[Fin.last];omega)
  refine⟨emb.comp ret, ?_⟩
  have hs:traceMap m8 ⟨⟨(n,m)⟩,emb.comp ret⟩ =traceMap m8 ⟨⟨(k-1,0)⟩,ret.comp emb⟩ :=
    mt (TraceRel.swap (C:=m8) (A:=⟨(n,m)⟩) (B:=⟨(k-1,0)⟩) ret emb)
  exact hs.trans (mT (fun h=>traceMap m8 ⟨⟨(k-1,0)⟩,h⟩) hre)
 have hgn0 : ∀ n : ℕ, gridTraceImageCard n 0=n+1:=fun n=>by
  let g:Fin (n+1)→Set.range (fun f:m6 (n,0)→om6 (n,0) =>traceMap m8 ⟨⟨(n,0)⟩,f⟩):=fun i =>
    ⟨traceMap m8 ⟨⟨(i.1,0)⟩, 𝟙 _⟩,by
      simpa using hch_mem n 0 (i.1+1) (Nat.succ_pos _) (by have:=i.2;omega)⟩
  have hbij:mC g :=
    ⟨fun i j h=>me (by
        have hc:=mT qc (mT Subtype.val h)
        have hci : ∀ t : ℕ, qc (traceMap m8 ⟨⟨(t,0)⟩, 𝟙 _⟩)=t+1 :=
         fun t=>(qF OrderHom.id).trans ((mN
           ⟨Subtype.val,fun p=>⟨p,fun _=>⟨p,Function.iterate_id _▸rfl⟩⟩,
             fun _=>rfl,fun _=>rfl⟩).trans (by
               rw[mM,mr];simp only[mL]
               omega))
        rw[hci,hci] at hc;omega),
      fun⟨_,f,rfl⟩=>by
        let fS:Fin (n+1)→oFin (n+1) :=
         ⟨fun i=>(f (i,0)).1,fun a b h=>(f.monotone (show (a,(0:Fin 1))≤(b,0)
           from ⟨h,le_rfl⟩)).1⟩
        have hf_eq:simplexToDelta2.map fS=f:=mX _ _ (funext fun p =>
         mm (mT (fun q=>(f q).1) (mm rfl (Fin.eq_zero p.2).symm)) (Fin.eq_zero (f p).2).symm)
        have hpos:=zL fS
        have hle:simplexFixCard fS≤n+1:=by
         classical
         unfold simplexFixCard;exact mj (mU _) (le_of_eq (mL _))
        refine⟨⟨simplexFixCard fS-1,by omega⟩,mQ ?_⟩
        have hs:traceMap m8 ⟨⟨(n,0)⟩,simplexToDelta2.map fS⟩ =
           traceMap m8 ⟨⟨(simplexFixCard fS-1,0)⟩, 𝟙 _⟩ :=
         (mT (traceFunctor nF) (zu n fS)).trans
           (mT (fun h=>traceMap m8 ⟨⟨(simplexFixCard fS-1,0)⟩,h⟩)
             (mX _ _ (funext fun q=>mm rfl (Fin.eq_zero q.2).symm)))
        exact((mT (fun h=>traceMap m8 ⟨⟨(n,0)⟩,h⟩) hf_eq.symm).trans hs).symm⟩
  rw[gridTraceImageCard,←mN (mP g hbij),Nat.card_fin]
 have hchain_unique : ∀(k : ℕ) (hk:1≤k) (z:nA m8),mz z k →
    (∀(n m : ℕ) (f:m6 (n,m)→om6 (n,m)),
      z=traceMap m8 ⟨⟨(n,m)⟩,f⟩ → ∀ a b:EventualCore f,a≤b∨b≤a) →
    z=traceMap m8 ⟨⟨(k-1,0)⟩, 𝟙 _⟩:=fun k hk z hzk htot=>by
  rcases hzk with ⟨n,m,f,rfl,hcf⟩
  let _:mi (EventualCore f):=qj f;rw[mM] at hcf
  let lin:=qO (inferInstance:mf (EventualCore f)) (htot n m f rfl)
  let ek:@OrderIso (EventualCore f) (Fin k) lin.toLE _ :=
    (@Fintype.orderIsoFinOfCardEq (EventualCore f) lin _ k hcf).symm
  have hid:=@z0 (EventualCore f) lin _ (ze f);apply (q6 _ _).mpr
  have hk':k=k-1+1:=by omega
  exact⟨RelIso.mk ⟨fun u=>⟨(Fin.cast hk' (ek u),0),
        fun t=>⟨(Fin.cast hk' (ek u),0),
         congrFun (Function.iterate_id t) (Fin.cast hk' (ek u),0)⟩⟩,
      fun v=>ek.symm (Fin.cast hk'.symm v.1.1),
      fun u=>by dsimp only;simp,
      fun v=>mQ (mm (by dsimp only;simp) (Fin.eq_zero v.1.2).symm)⟩
    (fun{a b}=>⟨fun h=>ek.map_rel_iff.mp (Fin.le_def.mpr h.1),
      fun h=>⟨Fin.le_def.mpr (ek.map_rel_iff.mpr h),le_rfl⟩⟩),
    fun u=>by rw[show eventualCoreMap f u=u from hid u];rfl⟩
 have hsum_range : ∀(n m : ℕ),gridTraceImageCard n m =
    (Icc 1 ((n+1)*(m+1))).sum (fun N =>
      Nat.card { z:nA m8 // mz z N ∧
        z∈Set.range (fun f:m6 (n,m)→om6 (n,m) =>traceMap m8 ⟨⟨(n,m)⟩,f⟩)}):=fun n m=>by
  classical
  let R:=Set.range (fun f:m6 (n,m)→om6 (n,m) =>traceMap m8 ⟨⟨(n,m)⟩,f⟩)
  let S := Σ N:{N // N∈Icc 1 ((n+1)*(m+1))},{z:nA m8 // mz z N∧z∈R}
  have hb : ∀ z∈R,qc z∈Icc 1 ((n+1)*(m+1)):=by
    rintro _ ⟨f,rfl⟩;refine Finset.mem_Icc.mpr ⟨qN _, ?_⟩;rw[qF,mM];let _:=qj f
    exact mj (Fintype.card_subtype_le _)
      (by rw[mr,mL,mL])
  have _ : ∀ N,Finite {z:nA m8 // mz z N∧z∈R}:=fun N =>
    Finite.of_injective (fun u=>(⟨u.1,u.2.1⟩:{z // mz z N}))
      (fun _ _ h=>mQ (mT (fun t:{z // mz z N}=>t.1) h))
  have hRS:Nat.card R=Nat.card S:=mN
    ⟨fun u:R=>⟨⟨qc u.1,hb u.1 u.2⟩,u.1,(qi _ _).mpr rfl,u.2⟩,fun s:S=>⟨s.2.1,s.2.2.2⟩,fun _=>rfl,
      fun⟨N,z,hz,hr⟩=>by
        have hN:(⟨qc z,hb z hr⟩:{N // _})=N :=mQ ((qi _ _).mp hz)
        cases hN;rfl⟩
  rw[gridTraceImageCard,hRS]
  cases nonempty_fintype S
  simp only[S,Nat.card_sigma]
  exact Finset.sum_attach (Icc 1 ((n+1)*(m+1))) (fun N =>Nat.card {z // mz z N∧z∈R})
 have hno_chain : ∀(n m : ℕ) (f:m6 (n,m)→om6 (n,m)),
    (∀ a b:EventualCore f,a≤b∨b≤a)→Nat.card (EventualCore f)≤n+m+1:=by
  intro n m f htot;let _:=qj f;rw[mM];let lin:=qO (inferInstance:mf (EventualCore f)) htot
  let k:=card (EventualCore f)
  let ek:@OrderIso (EventualCore f) (Fin k) lin.toLE _ :=
    (@Fintype.orderIsoFinOfCardEq (EventualCore f) lin _ k rfl).symm
  have hstep : ∀ t : ℕ, (ht:t<k) → t≤(ek.symm ⟨t,ht⟩).1.1.1+(ek.symm ⟨t,ht⟩).1.2.1:=by
    intro t;induction t with
    | zero=>exact fun _=>Nat.zero_le _
    | succ s ih =>
      intro hs
      have hlt:(ek.symm ⟨s,by omega⟩).1<(ek.symm ⟨s+1,hs⟩).1 :=
        ek.symm.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self s))
      have hle:=hlt.1;have hne:=ne_of_lt hlt
      have h1:(ek.symm ⟨s,by omega⟩).1.1.1≤(ek.symm ⟨s+1,hs⟩).1.1.1:=hle.1
      have h2:(ek.symm ⟨s,by omega⟩).1.2.1≤(ek.symm ⟨s+1,hs⟩).1.2.1:=hle.2
      have hne':(ek.symm ⟨s,by omega⟩).1.1.1≠(ek.symm ⟨s+1,hs⟩).1.1.1 ∨
         (ek.symm ⟨s,by omega⟩).1.2.1≠(ek.symm ⟨s+1,hs⟩).1.2.1:=by
        by_contra hn;push Not at hn
        exact hne (mm (me hn.1) (me hn.2))
      have:=ih (by omega);rcases hne' with _ | _ <;> omega
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · omega
  · have:=hstep (k-1) (by omega)
    have:=(ek.symm ⟨k-1,by omega⟩).1.1.2
    have:=(ek.symm ⟨k-1,by omega⟩).1.2.2;omega
 have hall_le3 : ∀(n m N : ℕ),1≤N→N≤3→N≤n+m+1 →
    Nat.card { z // mz z N∧z∈Set.range (fun f:m6 (n,m)→om6 (n,m)=>traceMap m8 ⟨⟨(n,m)⟩,f⟩)} =
    traceCardCount N:=fun n m N h1 h3 hnm=>by
  refine mN (Equiv.subtypeEquivRight fun z=>⟨And.left,fun hz=>⟨hz, ?_⟩⟩)
  have hzc:z=traceMap m8 ⟨⟨(N-1,0)⟩, 𝟙 _⟩ :=hchain_unique N h1 z hz fun a b f hzf=>by
    let _:=qj f
    have hc:card (EventualCore f)=N:=by rw[←mM,←qF,←hzf,(qi _ _).mp hz]
    cases @qP (EventualCore f) (qz f) _
      (qm f) (by omega) with
    | inl ht=>exact ht
    | inr hω =>
      rcases hω with ⟨ω⟩
      have:=mK (ω.toEquiv.trans (zh 2))
      rw[hc,mL] at this;omega
  rw[hzc];exact hch_mem n m N h1 hnm
 have hb2_in : ∀(n m : ℕ),1≤n→1≤m → ∀ z,m3 2 z →
    z∈Set.range (fun f:m6 (n,m)→om6 (n,m) =>
      traceMap m8 ⟨⟨(n,m)⟩,f⟩):=fun n m hn hm z ⟨a,b,f,hz,⟨ω⟩⟩=>by
  have h11:z∈Set.range (fun g:m6 (1,1)→om6 (1,1) =>traceMap m8 ⟨⟨(1,1)⟩,g⟩):=by
    let σ : m4 2≃om4 2:=(ω.symm.trans (ze f)).trans ω;obtain⟨π, hπ⟩:=(ql 2).surjective σ
    let embD:m4 2→m6 (1,1)
      | .bot=>(0,0) | .atom 0=>(1,0) | .atom 1=>(0,1) | .top=>(1,1)
    have heD : ∀ u v,embD u≤embD v↔u≤v:=fun u v=>by
      cases u with
      | bot=>exact⟨fun _=>trivial,fun _=>⟨mV _,mV _⟩⟩
      | top=>cases v with
        | top=>exact⟨fun _=>trivial,fun _=>le_rfl⟩
        | bot=>exact⟨fun h=>mO 0 h.1,mR⟩
        | atom j =>
         fin_cases j
         · exact⟨fun h=>mO 0 h.2,mR⟩
         · exact⟨fun h=>mO 0 h.1,mR⟩
      | atom i=>cases v with
        | top=>exact⟨fun _=>trivial,fun _=>⟨mW _,mW _⟩⟩
        | bot =>
         fin_cases i
         · exact⟨fun h=>mO 0 h.1,mR⟩
         · exact⟨fun h=>mO 0 h.2,mR⟩
        | atom j =>
         fin_cases i <;> fin_cases j
         · exact⟨fun _=>rfl,fun _=>le_rfl⟩
         · exact⟨fun h=>mR (mO 0 h.1),fun h=>by cases h⟩
         · exact⟨fun h=>mR (mO 0 h.2),fun h=>by cases h⟩
         · exact⟨fun _=>rfl,fun _=>le_rfl⟩
    have hbijD:mC embD :=
      ⟨fun u v h=>mS ((heD u v).mp (le_of_eq h)) ((heD v u).mp (le_of_eq h.symm)),fun⟨x,y⟩=>by
         fin_cases x <;> fin_cases y
         · exact⟨.bot,rfl⟩
         · exact⟨.atom 1,rfl⟩
         · exact⟨.atom 0,rfl⟩
         · exact⟨.top,rfl⟩⟩
    let isoD:m4 2≃om6 (1,1) :=RelIso.mk (mP embD hbijD) (heD _ _)
    let g:m6 (1,1)→om6 (1,1) :=((isoD.symm.trans σ).trans isoD).toOrderEmbedding.toOrderHom
    refine⟨g,(hz.trans ((q6 _ _).mpr ?_)).symm⟩
    let _:=hπ
    exact⟨RelIso.mk (ω.toEquiv.trans (isoD.toEquiv.trans
        ⟨fun p=>⟨p,fun k=>Function.Surjective.iterate
           ((isoD.symm.trans σ).trans isoD).surjective k p⟩,
         Subtype.val,fun _=>rfl,fun _=>rfl⟩))
      (fun{_ _}=>isoD.map_rel_iff.trans ω.map_rel_iff),
      fun u=>mQ (by
        change isoD (ω (ze f u))=isoD (σ (isoD.symm (isoD (ω u))))
        rw[isoD.symm_apply_apply];dsimp only[σ, OrderIso.trans_apply]
        rw[ω.symm_apply_apply])⟩
  rcases h11 with ⟨g,rfl⟩
  let emb:m6 (1,1)→om6 (n,m) :=
    ⟨fun p=>(⟨p.1.1,by have:=p.1.2;omega⟩,⟨p.2.1,by have:=p.2.2;omega⟩),
      fun _ _ h=>h⟩
  let ret:m6 (n,m)→om6 (1,1) :=
    ⟨fun q=>(⟨min 1 q.1.1,by omega⟩,⟨min 1 q.2.1,by omega⟩),
      fun _ _ h=>⟨Fin.le_def.mpr (min_le_min_left 1 h.1),Fin.le_def.mpr (min_le_min_left 1 h.2)⟩⟩
  have hre:ret.comp emb=OrderHom.id:=mX _ _ (funext fun p =>
    mm (me (by have:=p.1.2;change min 1 p.1.1=p.1.1;omega))
      (me (by have:=p.2.2;change min 1 p.2.1=p.2.1;omega)))
  refine⟨emb.comp (g.comp ret), ?_⟩
  have hs:traceMap m8 ⟨⟨(n,m)⟩,emb.comp (g.comp ret)⟩ =
      traceMap m8 ⟨⟨(1,1)⟩,g.comp (ret.comp emb)⟩ :=
    mt (TraceRel.swap (C:=m8) (A:=⟨(n,m)⟩) (B:=⟨(1,1)⟩) (g.comp ret) emb)
  exact hs.trans (mT (fun h=>traceMap m8 ⟨⟨(1,1)⟩,g.comp h⟩) hre)
 have hg11:gridTraceImageCard 1 1=5:=by
  rw[hsum_range 1 1,show (1+1)*(1+1)=4 from rfl,hsum4 _,
    hall_le3 1 1 1 le_rfl (by omega) (by omega),hall_le3 1 1 2 (by omega) (by omega) (by omega),
    hall_le3 1 1 3 (by omega) le_rfl le_rfl,hc1,c2,c3]
  have h4_11:Nat.card { z // mz z 4∧z∈Set.range
      (fun f:m6 (1,1)→om6 (1,1)=>traceMap m8 ⟨⟨(1,1)⟩,f⟩)} =
      Nat.card {z // m3 2 z}:=mN (Equiv.subtypeEquivRight fun z =>
    ⟨fun⟨hz4,f,hzf⟩=>by
        subst hzf;let _:mi (EventualCore f):=qj f
        have hc:card (EventualCore f)=4:=by
         rw[←mM,←qF];exact(qi _ 4).mp hz4
        rcases @qP _ (qz f) _ (qm f)
         (le_of_eq hc) with ht | hω
        · have:=hno_chain 1 1 f ht;rw[mM,hc] at this;omega
        · exact⟨1,1,f,rfl,hω⟩,
      fun hd=>⟨((hd_iff 2 (Or.inr rfl) z).mpr hd).1,hb2_in 1 1 le_rfl le_rfl z hd⟩⟩)
  rw[h4_11,hdiam_card 2,hp2]
 have hg21:gridTraceImageCard 2 1=12:=by
  let R21:=Set.range (fun f:m6 (2,1)→om6 (2,1) =>traceMap m8 ⟨⟨(2,1)⟩,f⟩)
  have h4_21:Nat.card {z // mz z 4∧z∈R21}=traceCardCount 4 :=
    mN (Equiv.subtypeEquivRight fun z=>⟨And.left,fun hz=>⟨hz,by
      rcases hz with ⟨n,m,f,rfl,hcf⟩
      let _:=qj f
      have hc:card (EventualCore f)=4:=by rwa[←mM]
      rcases @qP _ (qz f) _ (qm f)
        (le_of_eq hc) with ht | hω
      · have heq:=hchain_unique 4 (by omega) _ ⟨n,m,f,rfl,hcf⟩ fun a b g hg=>by
         obtain⟨θ, _⟩:=(q6 _ _).mp hg
         exact fun x y=>(ht (θ.symm x) (θ.symm y)).imp
           (fun h=>by simpa using θ.monotone h) (fun h=>by simpa using θ.monotone h)
        rw[heq];exact hch_mem 2 1 4 (by omega) le_rfl
      · exact hb2_in 2 1 (by omega) le_rfl _ ⟨n,m,f,rfl,hω⟩⟩⟩)
  have h5_21:Nat.card {z // mz z 5∧z∈R21}=5:=by
    classical
    let c5z:=traceMap m8 ⟨⟨(4,0)⟩, 𝟙 _⟩;let Bad:nA m8→Prop:=fun z=>m3 3 z∨z=c5z
    have hbad_not : ∀ z,Bad z→z ∉ R21:=by
      rintro z (⟨a,b,g,rfl,⟨ω⟩⟩ | rfl) ⟨f,hf⟩
      · obtain⟨θ, _⟩:=(q6 _ _).mp hf
        let emb3:Fin 3→m6 (2,1):=fun i=>(θ.symm (ω.symm (.atom i))).1
        have hinc : ∀ i j:Fin 3,emb3 i≤emb3 j→i=j:=fun i j h=>by
         have:(DiamondLattice.atom i:m4 3) ≤ .atom j :=
           ω.symm.map_rel_iff.mp (θ.symm.map_rel_iff.mp h)
         exact this
        have hpig : ∃ i j:Fin 3,i≠j∧(emb3 i).2=(emb3 j).2:=by
         by_cases h01:(emb3 0).2=(emb3 1).2
         · exact⟨0,1,by omega,h01⟩
         · by_cases h02:(emb3 0).2=(emb3 2).2
           · exact⟨0,2,by omega,h02⟩
           · refine⟨1,2,by omega, ?_⟩
             have:=(emb3 0).2.2;have:=(emb3 1).2.2;have:=(emb3 2).2.2
             have n1:(emb3 0).2.1≠(emb3 1).2.1:=fun h=>h01 (me h)
             have n2:(emb3 0).2.1≠(emb3 2).2.1:=fun h=>h02 (me h)
             exact me (by omega)
        rcases hpig with ⟨i,j,hij,h2⟩
        rcases le_total (emb3 i).1 (emb3 j).1 with h1 | h1
        · exact hij (hinc i j ⟨h1,le_of_eq h2⟩)
        · exact hij.symm (hinc j i ⟨h1,le_of_eq h2.symm⟩)
      · obtain⟨θ, _⟩:=(q6 _ _).mp hf
        have ht : ∀ x y:EventualCore f,x≤y∨y≤x:=fun x y =>
         (le_total (θ x).1.1 (θ y).1.1).imp
           (fun h => θ.map_rel_iff.mp ⟨h,le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩)
           (fun h => θ.map_rel_iff.mp ⟨h,le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩)
        have hle:=hno_chain 2 1 f ht
        have hc5:Nat.card (EventualCore f)=5:=(mN θ.toEquiv).trans (by
         rw[mM];refine(mK
           ⟨Subtype.val,fun p=>⟨p,fun _=>⟨p,Function.iterate_id _▸rfl⟩⟩,
             fun _=>rfl,fun _=>rfl⟩).trans (by simp))
        omega
    have hgood_in : ∀ z,mz z 5 → ¬Bad z→z∈R21:=by
      let _:Monoid (nA m8):=qG;intro z hz5 hnb
      by_cases hat:IsMonoidAtom z
      · have:=(hd4_iff z).mp ⟨hz5,(qB z).mp hat⟩
        rcases this with hd | hzeq
        · exact absurd (Or.inl hd) hnb
        · rwa[hzeq]
      · obtain⟨l,rfl⟩:=qo.surjective z
        have h2in : ∀ u:nA m8,qc u=2 → u=traceMap m8 ⟨⟨(1,0)⟩, 𝟙 _⟩:=fun u hu =>
         hchain_unique 2 (by omega) u ((qi _ _).mpr hu) fun a b f hf=>by
           let _:=qj f
           have hc:card (EventualCore f)=2:=by rw[←mM,←qF,←hf,hu]
           exact(@qP _ (qz f) _ (qm f) (by omega)).resolve_right fun⟨ω⟩=>by
               have:=mK (ω.toEquiv.trans (zh 2))
               rw[hc,mL] at this;omega
        have hb2_coal : ∀ w:nA m8,m3 2 w → qk (traceMap m8 ⟨⟨(1,0)⟩, 𝟙 _⟩) w∈R21 ∧
           qk w (traceMap m8 ⟨⟨(1,0)⟩, 𝟙 _⟩)∈R21:=fun w hw=>by
         obtain⟨g,rfl⟩:=hb2_in 1 1 le_rfl le_rfl w hw
         have hgb:g (0,0)=(0,0)∧g (1,1)=(1,1):=by
           have hsurj:mE g:=by
                have hc:=((hd_iff 2 (Or.inr rfl) _).mpr hw).1
                have hcg:Nat.card (EventualCore g)=4 :=(qF g).symm.trans ((qi _ _).mp hc)
                let _:mi (EventualCore g):=qj g;rw[mM] at hcg;intro p
                let Fg:=univ.filter fun q:m6 (1,1) => ∀ k, ∃ y,(g^[k]) y=q
                have hfc:Fg.card=card (m6 (1,1)) :=
                 ((Fintype.card_coe Fg).symm.trans (mK
                  ⟨fun u=>⟨u.1,(Finset.mem_filter.mp u.2).2⟩,
                   fun u=>⟨u.1,Finset.mem_filter.mpr ⟨mI _,u.2⟩⟩,
                   fun _=>rfl,fun _=>rfl⟩)).trans hcg
                have hpm:p∈Fg:=(Finset.eq_univ_of_card Fg hfc).symm▸mI p
                exact(Finset.mem_filter.mp hpm).2 1
           have hbij:mC g:=⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩
           obtain⟨p,hp⟩:=hbij.2 (0,0);obtain⟨q,hq⟩:=hbij.2 (1,1)
           have h00:g (0,0)≤(0,0) :=(g.monotone (show (0,0)≤p from ⟨mV _,mV _⟩)).trans_eq hp
           have h11':(1,1)≤g (1,1) :=
             le_of_eq_of_le hq.symm (g.monotone (show q≤(1,1) from ⟨mW _,mW _⟩))
           exact⟨mm (mS h00.1 (mV _)) (mS h00.2 (mV _)),
             mm (mS (mW _) h11'.1) (mS (mW _) h11'.2)⟩
         exact⟨⟨gridCoalesce (OrderHom.id:m6 (1,0)→o_) g,
             (q3 (OrderHom.id:m6 (1,0)→o_) g rfl hgb.1).symm⟩,
           ⟨gridCoalesce g (OrderHom.id:m6 (1,0)→o_),
             (q3 g (OrderHom.id:m6 (1,0)→o_) hgb.2 rfl).symm⟩⟩
        induction l using FreeMonoid.recOn with
        | one =>
         have h1c:=(qi _ _).mp hz5;rw[map_one] at h1c;change qc q7=5 at h1c
         rw[(qt _).mp rfl] at h1c;omega
        | of_mul u r _ =>
         have hou:qo (FreeMonoid.of u)=u.1 :=@FreeMonoid.lift_eval_of _ _ qG Subtype.val u
         by_cases hr1:r=1
         · subst hr1;rw[mul_one,hou] at hat;exact absurd u.2 hat
         · let w:=qo r
           have hmur:qo (FreeMonoid.of u*r)=qk u.1 w:=by rw[map_mul,hou];rfl
           have hcu:2≤qc u.1:=by have:=qN u.1;have:=(qt _).not.mp u.2.1;omega
           have hcw:2≤qc w:=by
             have:=qN w
             have hn1:w≠1:=fun h=>hr1 (qo.injective (h.trans (map_one _).symm))
             have:=(qt _).not.mp hn1;omega
           have htot:qc u.1+qc w-1=5:=by
             have:=(qi _ _).mp hz5
             rw[hmur] at this;rwa[z4] at this
           have hca:(qc u.1=4∧qc w=2) ∨(qc u.1=3∧qc w=3) ∨
               (qc u.1=2∧qc w=4):=by omega
           rcases hca with ⟨h4u,h2w⟩ | ⟨h3u,_⟩ | ⟨h2u,h4w⟩
           · have hd:m3 2 u.1:=(hd_iff 2 (Or.inr rfl) u.1).mp ⟨(qi _ _).mpr h4u,(qB u.1).mp u.2⟩
             rw[hmur];rw[h2in w h2w];exact(hb2_coal u.1 hd).2
           · have:indecompTraceCount 2≠0:=fun h0=>by
               have hne:mh { z:nA m8 // mz z 3 ∧
                 ∀(n k : ℕ) (f:m6 (n,k)→om6 (n,k)),
                  z=traceMap m8 ⟨⟨(n,k)⟩,f⟩ →
                   my (EventualCore f)} :=
                ⟨⟨u.1,(qi _ _).mpr h3u,(qB u.1).mp u.2⟩⟩
               have _:=zK 3
               have _:Finite { z // mz z 3 ∧
                 ∀(n k : ℕ) (f:m6 (n,k)→om6 (n,k)),
                  z=traceMap m8 ⟨⟨(n,k)⟩,f⟩ →
                   my (EventualCore f)} :=
                Finite.of_injective (fun x=>(⟨x.1,x.2.1⟩:{z // mz z 3}))
                 (fun _ _ h=>mQ (mT (fun t:{z // mz z 3}=>t.1) h))
               exact Nat.ne_of_gt Nat.card_pos h0
             exact absurd hv2 this
           · by_cases hwa:IsMonoidAtom w
             · have hd:m3 2 w:=(hd_iff 2 (Or.inr rfl) w).mp ⟨(qi _ _).mpr h4w,(qB w).mp hwa⟩
               rw[hmur];rw[h2in u.1 h2u];exact(hb2_coal w hd).1
             · exfalso;apply hnb;right
               have hwc4:w=traceMap m8 ⟨⟨(3,0)⟩, 𝟙 _⟩ :=
                hchain_unique 4 (by omega) w ((qi _ _).mpr h4w) fun a b f hf=>by
                 let _:=qj f
                 have hc:card (EventualCore f)=4:=by rw[←mM,←qF,←hf,h4w]
                 exact(@qP _ (qz f) _ (qm f) (le_of_eq hc)).resolve_right fun⟨ω⟩=>hwa
                  ((qB w).mpr ((hd_iff 2 (Or.inr rfl) w).mpr ⟨a,b,f,hf,⟨ω⟩⟩).2)
               rw[hmur];rw[h2in u.1 h2u,hwc4,q3 _ _ rfl rfl]
               exact hchain_unique 5 (by omega) _
                ((qi _ _).mpr (by
                 rw[←q3 _ _ rfl rfl,z4, ← h2in u.1 h2u,h2u,←hwc4,h4w]))
                fun a b f hf=>by
                 obtain⟨θ, _⟩:=(q6 _ _).mp hf
                 exact fun x y=>(le_total (θ.symm x).1.1 (θ.symm y).1.1).imp
                  (fun h => θ.symm.map_rel_iff.mp ⟨h,le_of_eq ((Fin.eq_zero _).trans
                   (Fin.eq_zero _).symm)⟩)
                  (fun h => θ.symm.map_rel_iff.mp ⟨h,le_of_eq ((Fin.eq_zero _).trans
                   (Fin.eq_zero _).symm)⟩)
    have hc5_not_M3 : ¬m3 3 c5z:=by
      rintro⟨a,b,f,heq,⟨ω⟩⟩;obtain⟨θ, _⟩:=(q6 _ _).mp heq;let ψ := ω.symm.trans θ.symm
      rcases le_total (ψ (.atom 0)).1.1 (ψ (.atom 1)).1.1 with h | h
      · have:(DiamondLattice.atom 0:m4 3) ≤ .atom 1 :=
         ψ.map_rel_iff.mp ⟨h,le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩
        cases this
      · have:(DiamondLattice.atom 1:m4 3) ≤ .atom 0 :=
         ψ.map_rel_iff.mp ⟨h,le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩
        cases this
    have hc5_card:mz c5z 5:=(qi _ _).mpr
      ((qF OrderHom.id).trans ((mN
        ⟨Subtype.val,fun p=>⟨p,fun t=>⟨p,congrFun (Function.iterate_id t) p⟩⟩,
         fun _=>rfl,fun _=>rfl⟩).trans (by
           rw[mM,mr];simp only[mL])))
    have hsplit5:traceCardCount 5=Nat.card ({z // mz z 5∧z∈R21} ⊕ ({z // m3 3 z}⊕Fin 1)):=mN
      ⟨fun u=>if h:u.1∈R21 then Sum.inl ⟨u.1,u.2,h⟩
         else if hd:m3 3 u.1 then Sum.inr (Sum.inl ⟨u.1,hd⟩)
         else Sum.inr (Sum.inr 0),
        fun s=>s.elim (fun v=>⟨v.1,v.2.1⟩) (fun t=>t.elim
         (fun v=>⟨v.1,((hd4_iff v.1).mpr (Or.inl v.2)).1⟩) (fun _=>⟨c5z,hc5_card⟩)),
        fun u=>by
         dsimp only;by_cases h:u.1∈R21
         · rw[dif_pos h];rfl
         · rw[dif_neg h];by_cases hd:m3 3 u.1
           · rw[dif_pos hd];rfl
           · rw[dif_neg hd];have hb:Bad u.1:=not_not.mp fun hn=>h (hgood_in u.1 u.2 hn)
             exact mQ (hb.resolve_left hd).symm,
        fun s=>by
         cases s with
         | inl v=>dsimp only[Sum.elim];rw[dif_pos v.2.2]
         | inr t =>
           cases t with
           | inl v =>
             dsimp only[Sum.elim];rw[dif_neg (hbad_not v.1 (Or.inl v.2)),dif_pos v.2]
           | inr i =>
             dsimp only[Sum.elim];rw[dif_neg (hbad_not c5z (Or.inr rfl)),dif_neg hc5_not_M3]
             exact mT (Sum.inr∘Sum.inr) (Subsingleton.elim 0 i)⟩
    have _:=zK 5
    have _:Finite {z // mz z 5∧z∈R21}:=Finite.of_injective (fun u=>(⟨u.1,u.2.1⟩:{z // mz z 5}))
      (fun _ _ h=>mQ (mT (fun t:{z // mz z 5}=>t.1) h))
    have _:Finite {z // m3 3 z}:=Finite.of_injective
      (fun u=>(⟨u.1,((hd4_iff u.1).mpr (Or.inl u.2)).1⟩:{z // mz z 5}))
      (fun _ _ h=>mQ (mT (fun t:{z // mz z 5}=>t.1) h))
    rw[Nat.card_sum,Nat.card_sum,hdiam_card 3,hp3,Nat.card_fin,c5] at hsplit5;omega
  have h6_21:Nat.card {z // mz z 6∧z∈R21}=1:=by
    let z21:=traceMap m8 ⟨⟨(2,1)⟩, 𝟙 _⟩
    have hz21:mz z21 6∧z21∈R21 :=
      ⟨⟨2,1,OrderHom.id,rfl,(mN
        ⟨Subtype.val,fun p=>⟨p,fun t=>⟨p,congrFun (Function.iterate_id t) p⟩⟩,
         fun _=>rfl,fun _=>rfl⟩).trans (by
           rw[mM,mr];simp only[mL])⟩,
        OrderHom.id,rfl⟩
    conv_rhs=>rw[←Nat.card_fin 1]
    symm
    refine mN (mP (fun _:Fin 1=>(⟨z21,hz21⟩:{z // mz z 6∧z∈R21}))
      ⟨fun a b _=>Subsingleton.elim a b,fun⟨_,hc6,f,hfz⟩=>⟨0,mQ ?_⟩⟩)
    subst hfz;let _:mi (EventualCore f):=qj f
    have hcf:card (EventualCore f)=6:=by rw[←mM,←qF,(qi _ _).mp hc6]
    have hmem : ∀ p:m6 (2,1), ∀ k, ∃ y,(f^[k]) y=p:=fun p=>by
      classical
      let _:=qj f;let Ff:=univ.filter fun q:m6 (2,1) => ∀ k, ∃ y,(f^[k]) y=q
      have hfc:Ff.card=card (m6 (2,1)) :=
        ((Fintype.card_coe Ff).symm.trans (mK
         ⟨fun u=>⟨u.1,(Finset.mem_filter.mp u.2).2⟩,
           fun u=>⟨u.1,Finset.mem_filter.mpr ⟨mI _,u.2⟩⟩,
           fun _=>rfl,fun _=>rfl⟩)).trans hcf
      exact(Finset.mem_filter.mp ((Finset.eq_univ_of_card Ff hfc).symm▸mI p)).2
    let σ : m6 (2,1)≃om6 (2,1) :=
      (RelIso.mk ⟨fun p=>(⟨p,hmem p⟩:EventualCore f),Subtype.val,
        fun _=>rfl,fun _=>rfl⟩ Iff.rfl).trans
        ((ze f).trans (RelIso.mk ⟨Subtype.val,fun p=>⟨p,hmem p⟩,fun _=>rfl,fun _=>rfl⟩ Iff.rfl))
    have hσ1 : σ = OrderIso.refl _:=by
      have hc1':=(grid_aut_card_and_prodSimplex_sym2).1 2 1
      rw[if_neg (by omega)] at hc1'
      let _:Finite (m6 (2,1)≃om6 (2,1)) :=
        Finite.of_injective (fun τ : m6 (2,1)≃o_=>(τ : _→_)) DFunLike.coe_injective
      exact @Subsingleton.elim _ (Finite.card_le_one_iff_subsingleton.mp (le_of_eq hc1')) σ _
    symm;exact(q6 _ _).mpr
      ⟨RelIso.mk ⟨fun u=>⟨u.1,fun t=>⟨u.1,congrFun (Function.iterate_id t) u.1⟩⟩,
         fun v=>⟨v.1,hmem v.1⟩,fun _=>rfl,fun _=>rfl⟩ Iff.rfl,
        fun u=>mQ (mT (fun τ : m6 (2,1)≃o_ => τ u.1) hσ1)⟩
  have hI6 : ∀ a : ℕ → ℕ, (Icc 1 6).sum a=a 1+a 2+a 3+a 4+a 5+a 6 :=fun a=>by
      have hI : ∀ k,Icc 1 (k+1)=insert (k+1) (Icc 1 k):=fun k =>
        Finset.ext fun x=>by simp only[Finset.mem_Icc,mG];omega
      rw[hI 5,sum_insert (by simp),hI 4,sum_insert (by simp),hsum4 a]
      change a 6+(a 5+(a 1+a 2+a 3+a 4))=_;omega
  rw[hsum_range 2 1,show (2+1)*(1+1)=6 from rfl,hI6,
    hall_le3 2 1 1 le_rfl (by omega) (by omega),hall_le3 2 1 2 (by omega) (by omega) (by omega),
    hall_le3 2 1 3 (by omega) le_rfl (by omega),h4_21,h5_21,h6_21,hc1,c2,c3,c4]
 exact⟨hgn0,hg11,hg21⟩

/-- Universal free-monoid convolution recurrences and exact low-cardinality and small-grid trace
enumerations for `CatTrace Delta2`: for every `m >= 1`, `traceCardCount (m + 1)` and
`planarLatCardCount (m + 1)` satisfy the free-monoid convolution recurrences against
`indecompTraceCount` and `indecompLatCount`; for reduced sizes `m = 1, 2, 3, 4`,
`indecompLatCount m = 1, 0, 1, 2` and `indecompTraceCount m = 1, 0, 2, 4`, yielding global counts
`planarLatCardCount N = 1, 1, 1, 2, 5` and `traceCardCount N = 1, 1, 1, 3, 9` for
`N = 1, 2, 3, 4, 5`; and on small grids, `gridTraceImageCard n 0 = n + 1` for all `n`,
`gridTraceImageCard 1 1 = 5`, and `gridTraceImageCard 2 1 = 12`. -/
theorem freeMonoid_convolution_and_lowCard_counts :
    (∀ m : ℕ, 1 ≤ m →
      traceCardCount (m + 1) =
        (Finset.Icc 1 m).sum (fun j => indecompTraceCount j * traceCardCount (m + 1 - j)) ∧
      planarLatCardCount (m + 1) =
        (Finset.Icc 1 m).sum (fun j => indecompLatCount j * planarLatCardCount (m + 1 - j))) ∧
    ((indecompLatCount 1 = 1 ∧ indecompLatCount 2 = 0 ∧
        indecompLatCount 3 = 1 ∧ indecompLatCount 4 = 2) ∧
      (indecompTraceCount 1 = 1 ∧ indecompTraceCount 2 = 0 ∧
        indecompTraceCount 3 = 2 ∧ indecompTraceCount 4 = 4) ∧
      (planarLatCardCount 1 = 1 ∧ planarLatCardCount 2 = 1 ∧ planarLatCardCount 3 = 1 ∧
        planarLatCardCount 4 = 2 ∧ planarLatCardCount 5 = 5) ∧
      (traceCardCount 1 = 1 ∧ traceCardCount 2 = 1 ∧ traceCardCount 3 = 1 ∧
        traceCardCount 4 = 3 ∧ traceCardCount 5 = 9)) ∧
    ((∀ n : ℕ, gridTraceImageCard n 0 = n + 1) ∧
      gridTraceImageCard 1 1 = 5 ∧
      gridTraceImageCard 2 1 = 12) := by
  have hconv : ∀ m : ℕ, 1≤m →
      traceCardCount (m+1) =(Icc 1 m).sum (fun j=>indecompTraceCount j*traceCardCount (m+1-j)) ∧
      planarLatCardCount (m+1) =
        (Icc 1 m).sum (fun j=>indecompLatCount j*planarLatCardCount (m+1-j)):=by
    intro m hm
    have hT:=qad (fun _=>True) trivial (fun _ _=>by simp) m hm
    have hL:=qad m2 ⟨0,0,OrderHom.id,rfl,mX _ _ (funext fun _=>rfl)⟩ (fun a b=>by
        simp only[zT,zZ,(zA a b).1]
        exact⟨fun h=>⟨Nat.dvd_one.mp (h▸Nat.dvd_lcm_left _ _),
            Nat.dvd_one.mp (h▸Nat.dvd_lcm_right _ _)⟩,fun⟨h1,h2⟩=>by rw[h1,h2];rfl⟩)
      m hm
    have eqT : ∀ N,Nat.card {z // mz z N∧True}=traceCardCount N:=fun N =>
      mN ⟨fun u=>⟨u.1,u.2.1⟩,fun v=>⟨v.1,v.2,trivial⟩,fun _=>rfl,fun _=>rfl⟩
    have eqIT : ∀ j,Nat.card { z // mz z (j+1)∧True ∧
        @IsMonoidAtom _ qG z}=indecompTraceCount j:=fun j =>
      mN ⟨fun u=>⟨u.1,u.2.1,(qB u.1).mp u.2.2.2⟩,fun v=>⟨v.1,v.2.1,trivial,(qB v.1).mpr v.2.2⟩,
        fun _=>rfl,fun _=>rfl⟩
    have eqIL : ∀ j,Nat.card { z // mz z (j+1)∧m2 z ∧
        @IsMonoidAtom _ qG z}=indecompLatCount j:=fun j =>
      mN ⟨fun u=>⟨u.1,u.2.1,u.2.2.1,(qB u.1).mp u.2.2.2⟩,
        fun v=>⟨v.1,v.2.1,v.2.2.1,(qB v.1).mpr v.2.2.2⟩,
        fun _=>rfl,fun _=>rfl⟩
    simp only[eqT,eqIT] at hT;simp only[eqIL] at hL;exact⟨hT,hL⟩
  have hdiam_vi : ∀ k : ℕ, k≠1→my (m4 k):=fun k hk=>by
    have hc:Nat.card (m4 k)=k+2 :=(mN (zh k)).trans (Nat.card_fin _)
    refine⟨by omega,fun c hc' => ?_⟩
    cases c with
    | bot=>exact Or.inl fun _=>trivial
    | top=>exact Or.inr zQ
    | atom i =>
      exfalso;apply hk;have hi:=i.2
      by_contra hne
      let j:Fin k:=if i.1=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have hij:j≠i:=fun h=>by
        by_cases h0:i.1=0
        · have:(1 : ℕ)=i.1:=by
            have:=mT Fin.val h;dsimp[j] at this;rwa[if_pos h0] at this
          omega
        · have:(0 : ℕ)=i.1:=by
            have:=mT Fin.val h;dsimp[j] at this;rwa[if_neg h0] at this
          omega
      rcases hc' (.atom j) with h | h
      · exact hij h
      · exact hij h.symm
  have hdiam_card : ∀ k : ℕ, Nat.card {z // m3 k z}=Nat.card (mc k) :=
    fun k=>by obtain⟨e⟩:=(diamond_cayley_and_partition_fiber).2.2 k;exact mN e
  have hdiam_id : ∀ k : ℕ, Nat.card {z // m3 k z∧m2 z}=1 :=fun k=>by
      let eF:=zh k;let latF:Lattice (Fin (k+2)):=zw eF
      let X0:mu:=⟨k+1,latF,@qd _ _ latF.toPartialOrder _ ⟨eF.symm.toEmbedding,Iff.rfl⟩ (xa k),
        RelIso.mk (Equiv.refl _) Iff.rfl⟩
      let zI:=qa.symm (Quot.mk mv X0)
      have hzI:m3 k zI∧m2 zI:=by
        obtain⟨⟨A,f⟩,hf⟩:=ms zI;obtain⟨X,hX, φ, hφ⟩:=qe (qb _ _) (f:m6 A.dims→om6 A.dims)
        have hrel:Quot.mk mv X=Quot.mk mv X0 :=
          hX.trans (by
            change qa (Quot.mk _ ⟨A,f⟩)=_
            rw[hf];exact qa.apply_symm_apply _)
        obtain⟨ψ, hψ⟩:=(qq X X0).mp hrel
        refine⟨⟨A.dims.1,A.dims.2,f,hf.symm,⟨RelIso.mk (φ.toEquiv.trans
            (ψ.toEquiv.trans eF.symm)) (fun{_ _} => ψ.map_rel_iff.trans φ.map_rel_iff)⟩⟩,
          (zT zI).mpr ?_⟩
        unfold xj;rw[qa.apply_symm_apply (Quot.mk mv X0)];exact fun _=>rfl
      conv_rhs=>rw[←Nat.card_fin 1]
      symm
      refine mN (mP (fun _:Fin 1=>(⟨zI,hzI⟩:{z // _∧_}))
        ⟨fun a b _=>Subsingleton.elim a b,fun⟨_,⟨n,m,f,rfl,⟨ω⟩⟩,hid⟩=>⟨0,
          mQ (qa.injective (by
            change qa zI=qa (traceMap m8 ⟨⟨(n,m)⟩,f⟩);rw[qa.apply_symm_apply (Quot.mk mv X0)]
            have hfI:eventualCoreMap f=OrderHom.id :=(xN f).mp ((zT _).mp hid)
            symm;exact zt (qe (qb _ _) f)
              ⟨X0,rfl,RelIso.mk (ω.toEquiv.trans eF)
                (fun{_ _}=>by change eF.symm (eF _)≤eF.symm (eF _)↔_;simp),
                fun u=>by rw[hfI];rfl⟩))⟩⟩)
  let _ : ∀ N,Finite {z:nA m8 // mz z N}:=zK;have ⟨hp0,hp2,hp3⟩:=qaD
  have hc1:traceCardCount 1=1∧planarLatCardCount 1=1:=by
    have huniq : ∀ z,mz z 1↔z=q7:=fun z =>(qi z 1).trans (qt z).symm
    have hid1:m2 q7 :=⟨0,0,OrderHom.id,rfl,mX _ _ (funext fun _=>rfl)⟩;refine⟨?_, ?_⟩
    · rw[traceCardCount];conv_rhs=>rw[←Nat.card_fin 1]
      symm;exact mN (mP (fun _:Fin 1=>(⟨q7,(huniq _).mpr rfl⟩:{z // mz z 1}))
        ⟨fun a b _=>Subsingleton.elim a b,fun u=>⟨0,mQ ((huniq u.1).mp u.2).symm⟩⟩)
    · rw[planarLatCardCount];conv_rhs=>rw[←Nat.card_fin 1]
      symm;exact mN (mP (fun _:Fin 1=>(⟨q7,(huniq _).mpr rfl,hid1⟩ : {z // mz z 1∧m2 z}))
        ⟨fun a b _=>Subsingleton.elim a b,fun u=>⟨0,mQ ((huniq u.1).mp u.2.1).symm⟩⟩)
  have hd_iff : ∀ k : ℕ, k=0∨k=2 → ∀ z:nA m8,
      (mz z (k+2) ∧ ∀(n r : ℕ) (f:m6 (n,r)→om6 (n,r)),
        z=traceMap m8 ⟨⟨(n,r)⟩,f⟩→my (EventualCore f)) ↔
      m3 k z:=fun k hk z=>by
    constructor
    · rintro⟨⟨n,r,f,rfl,hcard⟩,hvi⟩;have hfv:=hvi n r f rfl;let _:mi (EventualCore f):=qj f
      let _:Lattice (EventualCore f):=qz f;have _:mh (EventualCore f):=qm f;rw[mM] at hcard
      rcases hk with rfl | rfl
      · obtain⟨bot,top,hbt⟩:=zb (EventualCore f)
        have hne:bot≠top:=fun h=>by
          have:card (EventualCore f)≤1:=Fintype.card_le_one_iff.mpr fun a b =>
            le_antisymm (mj (hbt a).2 (mj (le_of_eq h.symm) (hbt b).1))
              (mj (hbt b).2 (mj (le_of_eq h.symm) (hbt a).1))
          omega
        have hall : ∀ u:EventualCore f,u=bot∨u=top:=fun u=>by
          by_contra hn;push Not at hn
          have h3:({bot,top,u}:Finset (EventualCore f)).card=3:=by
            rw[mJ (by simp[hne,hn.1.symm]),
              Finset.card_pair hn.2.symm]
          have:=mU ({bot,top,u}:Finset (EventualCore f));omega
        let g:m4 0→EventualCore f
          | .bot=>bot | .top=>top | .atom i=>Fin.elim0 i
        have hr : ∀ a b,g a≤g b↔a≤b:=fun a b=>by
          cases a <;> cases b <;> try exact Fin.elim0 ‹Fin 0›
          · exact⟨fun _=>trivial,fun _=>le_rfl⟩
          · exact⟨fun _=>trivial,fun _=>(hbt top).1⟩
          · exact⟨fun h=>hne (mS (hbt top).1 h),mR⟩
          · exact⟨fun _=>trivial,fun _=>le_rfl⟩
        exact⟨n,r,f,rfl,⟨(RelIso.mk (mP g
          ⟨fun a b h=>mS ((hr a b).mp (le_of_eq h)) ((hr b a).mp (le_of_eq h.symm)),
            fun u=>(hall u).elim (fun h=>⟨.bot,h.symm⟩) (fun h=>⟨.top,h.symm⟩)⟩)
          (hr _ _)).symm⟩⟩
      · cases @qP _ (qz f) _ (qm f)
          (le_of_eq hcard) with
        | inl htot =>
        · exfalso;let lin:mg (EventualCore f):=qO inferInstance htot
          let e4:@OrderIso (EventualCore f) (Fin 4) lin.toLE _ :=
            (@Fintype.orderIsoFinOfCardEq (EventualCore f) lin _ 4 hcard).symm
          rcases hfv.2 (e4.symm (1:Fin 4)) (fun x=>htot x _) with hb | ht
          · have h0:=e4.map_rel_iff.mpr (hb (e4.symm (0:Fin 4)))
            rw[e4.apply_symm_apply,e4.apply_symm_apply] at h0;change (1 : ℕ)≤0 at h0;omega
          · have h2:=e4.map_rel_iff.mpr (ht (e4.symm (2:Fin 4)))
            rw[e4.apply_symm_apply,e4.apply_symm_apply] at h2;change (2 : ℕ)≤1 at h2;omega
        | inr hω => exact⟨n,r,f,rfl,hω⟩
    · rintro⟨n,r,f,rfl,⟨ω⟩⟩
      refine⟨⟨n,r,f,rfl,(mN ω.toEquiv).trans ((mN (zh k)).trans (Nat.card_fin _))⟩,
        fun n' r' f' heq => ?_⟩
      obtain⟨θ, _⟩:=(q6 _ _).mp heq
      exact(xi (θ.symm.trans ω)).mpr (hdiam_vi k (by omega))
  have hv1:indecompTraceCount 1=1∧indecompLatCount 1=1 :=
    ⟨(mN (Equiv.subtypeEquivRight (hd_iff 0 (Or.inl rfl)))).trans ((hdiam_card 0).trans hp0),
      (mN (Equiv.subtypeEquivRight fun z =>
        ⟨fun⟨h1,h2,h3⟩=>⟨(hd_iff 0 (Or.inl rfl) z).mp ⟨h1,h3⟩,h2⟩,
          fun⟨hd,h2⟩=>⟨((hd_iff 0 (Or.inl rfl) z).mpr hd).1,h2,
            ((hd_iff 0 (Or.inl rfl) z).mpr hd).2⟩⟩)).trans (hdiam_id 0)⟩
  have hv2:indecompTraceCount 2=0∧indecompLatCount 2=0:=by
    have hno : ∀ z:nA m8, ¬(mz z 3 ∧
        ∀(n r : ℕ) (f:m6 (n,r)→om6 (n,r)),z=traceMap m8 ⟨⟨(n,r)⟩,f⟩→my (EventualCore f)):=by
      rintro z ⟨⟨n,r,f,rfl,hc⟩,hvi⟩;let _:mi (EventualCore f):=qj f
      let _:Lattice (EventualCore f):=qz f;have _:mh (EventualCore f):=qm f;rw[mM] at hc
      cases @qP _ (qz f) _ (qm f)
        (show card (EventualCore f)≤4 by omega) with
      | inl htot =>
        let lin:=qO (inferInstance:mf (EventualCore f)) htot
        let e3:@OrderIso (EventualCore f) (Fin 3) lin.toLE _ :=
          (@Fintype.orderIsoFinOfCardEq (EventualCore f) lin _ 3 hc).symm
        rcases (hvi n r f rfl).2 (e3.symm (1:Fin 3)) (fun x=>htot x _) with hb | ht
        · have h0:=e3.map_rel_iff.mpr (hb (e3.symm (0:Fin 3)))
          rw[e3.apply_symm_apply,e3.apply_symm_apply] at h0;change (1 : ℕ)≤0 at h0;omega
        · have h2:=e3.map_rel_iff.mpr (ht (e3.symm (2:Fin 3)))
          rw[e3.apply_symm_apply,e3.apply_symm_apply] at h2;change (2 : ℕ)≤1 at h2;omega
      | inr hω =>
        rcases hω with ⟨ω⟩
        have:=mK (ω.toEquiv.trans (zh 2))
        rw[hc,mL] at this;omega
    exact⟨@Nat.card_of_isEmpty _ ⟨fun u=>hno u.1 u.2⟩,
      @Nat.card_of_isEmpty _ ⟨fun u=>hno u.1 ⟨u.2.1,u.2.2.2⟩⟩⟩
  have hv3:indecompTraceCount 3=2∧indecompLatCount 3=1 :=
    ⟨(mN (Equiv.subtypeEquivRight (hd_iff 2 (Or.inr rfl)))).trans ((hdiam_card 2).trans hp2),
      (mN (Equiv.subtypeEquivRight fun z =>
        ⟨fun⟨h1,h2,h3⟩=>⟨(hd_iff 2 (Or.inr rfl) z).mp ⟨h1,h3⟩,h2⟩,
          fun⟨hd,h2⟩=>⟨((hd_iff 2 (Or.inr rfl) z).mpr hd).1,h2,
            ((hd_iff 2 (Or.inr rfl) z).mpr hd).2⟩⟩)).trans (hdiam_id 2)⟩
  obtain⟨rN5,hrN5_fix,hrN5_im⟩:=qaT;let zN5:nA m8:=traceMap m8 ⟨⟨(2,1)⟩,rN5⟩
  have heN5 : ∃ φ : Fin 5≃EventualCore rN5,(∀ i j, φ i ≤ φ j↔qs i≤qs j) ∧
      eventualCoreMap rN5=OrderHom.id:=by
    have hmem : ∀ i:Fin 5, ∀ k, ∃ y,(rN5^[k]) y=qs i:=fun i k =>
      ⟨qs i,by induction k with
        | zero=>rfl | succ _ ih=>rw[mA,ih,hrN5_fix]⟩
    refine⟨mP (fun i=>⟨qs i,hmem i⟩) ⟨fun i j h=>by
            have hv:=mT Subtype.val h
            fin_cases i <;> fin_cases j <;> (first | rfl | cases hv),
          fun u=>by
            obtain⟨y,hy⟩:=u.2 1;obtain⟨i,hi⟩:=hrN5_im y
            exact⟨i,mQ (hi.symm.trans hy)⟩⟩,
      fun _ _=>Iff.rfl,
      mX _ _ (funext fun u=>mQ (by
        obtain⟨y,hy⟩:=u.2 1;obtain⟨i,hi⟩:=hrN5_im y
        change rN5 u.1=u.1;rw[←hy];change rN5 (rN5 y)=rN5 y;rw[hi,hrN5_fix]))⟩
  rcases heN5 with ⟨φN5,hφN5,hidN5⟩
  have hN5_aut : ∀ σ : EventualCore rN5≃oEventualCore rN5, σ = OrderIso.refl _:=fun σ => by
    let π : mb (Fin 5) := φN5.trans (σ.toEquiv.trans φN5.symm)
    have hπ : ∀ i j,qs (π i)≤qs (π j) ↔qs i≤qs j:=fun i j=>by
      rw[←hφN5,←hφN5];simp only[π, Equiv.trans_apply,Equiv.apply_symm_apply];exact σ.map_rel_iff
    have hlt_c : ∀ i j,(qs (π i)<qs (π j)) ↔qs i<qs j:=fun i j=>by simp only[mn,hπ]
    have h0 : π 0=0:=by
      have : ∀ j,qs (π 0)≤qs j:=fun j=>by simpa using (hπ 0 (π.symm j)).mpr ⟨mV _,mV _⟩
      have h00:=this 0;generalize π 0=t at h00
      fin_cases t
      · rfl
      · exact mR (mO 0 h00.1)
      · exact mR (mO 1 h00.1)
      · exact mR (mO 0 h00.2)
      · exact mR (mO 1 h00.1)
    have h4 : π 4=4:=by
      have : ∀ j,qs j≤qs (π 4):=fun j=>by simpa using (hπ (π.symm j) 4).mpr ⟨mW _,mW _⟩
      have h44:=this 4;generalize π 4=t at h44
      fin_cases t
      · exact mR (mO 0 h44.2)
      · exact mR (mO 0 h44.2)
      · exact mR (mO 0 h44.2)
      · exact mR (by have:(2 : ℕ)≤0:=h44.1;omega)
      · rfl
    have h12:qs (π 1)<qs (π 2):=(hlt_c 1 2).mpr
      (ml ⟨Fin.le_def.mpr (show 1≤2 by omega),le_rfl⟩ (fun h=>by cases h))
    have h1_ne : π 1≠0 ∧ π 1≠4 :=
      ⟨fun h=>by have e:=mT Fin.val (π.injective (h.trans h0.symm));simp at e,
        fun h=>by have e:=mT Fin.val (π.injective (h.trans h4.symm));simp at e⟩
    have h2_ne : π 2≠0 ∧ π 2≠4 :=
      ⟨fun h=>by have e:=mT Fin.val (π.injective (h.trans h0.symm));simp at e,
        fun h=>by have e:=mT Fin.val (π.injective (h.trans h4.symm));simp at e⟩
    have h12_eq : π 1=1 ∧ π 2=2:=by
      rcases h1_ne with ⟨a0,a4⟩;rcases h2_ne with ⟨b0,b4⟩
      generalize π 1=s at a0 a4 h12;generalize π 2=t at b0 b4 h12
      fin_cases s <;> fin_cases t <;> (
        first
        | exact⟨rfl,rfl⟩
        | exact absurd rfl a0
        | exact absurd rfl a4
        | exact absurd rfl b0
        | exact absurd rfl b4
        | exact absurd h12 (lt_irrefl _)
        | exact mR (mO _ h12.1.1)
        | exact mR (mO _ h12.1.2)
        | exact mR (Nat.not_succ_le_self 1 h12.1.1))
    have h3 : π 3=3:=by
      have n0 : π 3≠0:=fun h=>by cases π.injective (h.trans h0.symm)
      have n1 : π 3≠1:=fun h=>by cases π.injective (h.trans h12_eq.1.symm)
      have n2 : π 3≠2:=fun h=>by cases π.injective (h.trans h12_eq.2.symm)
      have n4 : π 3≠4:=fun h=>by cases π.injective (h.trans h4.symm)
      generalize π 3=t at n0 n1 n2 n4
      fin_cases t
      · exact mR (n0 rfl)
      · exact mR (n1 rfl)
      · exact mR (n2 rfl)
      · rfl
      · exact mR (n4 rfl)
    have hπ_id : ∀ i, π i=i:=fun i=>by
      fin_cases i
      · exact h0
      · exact h12_eq.1
      · exact h12_eq.2
      · exact h3
      · exact h4
    exact OrderIso.ext (funext fun u=>by
      obtain⟨i,rfl⟩ := φN5.surjective u
      exact φN5.symm.injective ((hπ_id i).trans (φN5.symm_apply_apply i).symm))
  have hN5_vi:my (EventualCore rN5):=by
    refine⟨by rw[←mN φN5,Nat.card_fin];omega,fun c hc => ?_⟩
    obtain⟨i,rfl⟩ := φN5.surjective c
    fin_cases i
    · left;intro u;obtain⟨j,rfl⟩ := φN5.surjective u
      exact(hφN5 0 j).mpr ⟨mV _,mV _⟩
    · exfalso;rcases hc (φN5 3) with h | h <;>
        (rw[hφN5] at h
         first
         | exact mO _ h.1
         | exact mO _ h.2)
    · exfalso;rcases hc (φN5 3) with h | h <;>
        (rw[hφN5] at h
         first
         | exact mO _ h.1
         | exact mO _ h.2)
    · exfalso;rcases hc (φN5 1) with h | h <;>
        (rw[hφN5] at h
         first
         | exact mO _ h.1
         | exact mO _ h.2)
    · right;intro u;obtain⟨j,rfl⟩ := φN5.surjective u
      exact(hφN5 j 4).mpr ⟨mW _,mW _⟩
  have hN5_not_M3 : ¬m3 3 zN5:=by
    rintro⟨n,m,f,heq,⟨ω⟩⟩;obtain⟨θ, _⟩:=(q6 _ _).mp heq;let ψ := θ.trans ω
    have hlt : ψ (φN5 1) < ψ (φN5 2) := ψ.lt_iff_lt.mpr (ml
      ((hφN5 1 2).mpr ⟨Fin.le_def.mpr (show 1≤2 by omega),le_rfl⟩)
      (fun h=>by cases φN5.injective h))
    have h01 : ψ (φN5 0) < ψ (φN5 1) := ψ.lt_iff_lt.mpr (ml
      ((hφN5 0 1).mpr ⟨mV _,le_rfl⟩) (fun h=>by cases φN5.injective h))
    have h24 : ψ (φN5 2) < ψ (φN5 4) := ψ.lt_iff_lt.mpr (ml
      ((hφN5 2 4).mpr ⟨le_rfl,mV _⟩) (fun h=>by cases φN5.injective h))
    cases h1 : ψ (φN5 1) with
    | bot=>rw[h1] at h01;exact not_le_of_gt h01 trivial
    | top=>rw[h1] at hlt;exact not_le_of_gt hlt (zQ _)
    | atom i=>cases h2 : ψ (φN5 2) with
      | bot=>rw[h2] at hlt;exact not_le_of_gt hlt trivial
      | top=>rw[h2] at h24;exact not_le_of_gt h24 (zQ _)
      | atom j=>rw[h1,h2] at hlt;have he:i=j:=hlt.1;exact hlt.2 he.symm
  have hd4_iff : ∀ z:nA m8,
      (mz z 5 ∧ ∀(n r : ℕ) (f:m6 (n,r)→om6 (n,r)),z=traceMap m8 ⟨⟨(n,r)⟩,f⟩→my (EventualCore f)) ↔
      m3 3 z∨z=zN5:=fun z=>by
    constructor
    · rintro⟨⟨n,r,f,rfl,hc⟩,hvi⟩;let _:mi (EventualCore f):=qj f
      let _:Lattice (EventualCore f):=qz f;have _:mh (EventualCore f):=qm f;rw[mM] at hc
      rcases qaq hc (hvi n r f rfl) with hω | ⟨ξ, hξ⟩
      · exact Or.inl ⟨n,r,f,rfl,hω⟩
      · right;apply (q6 _ _).mpr
        let θ : EventualCore f≃oEventualCore rN5 :=
          RelIso.mk (ξ.symm.trans φN5) (fun{a b}=>(hφN5 _ _).trans
            ((hξ _ _).symm.trans (by simp only[Equiv.apply_symm_apply])))
        have hσ := hN5_aut ((θ.symm.trans (ze f)).trans θ);refine⟨θ, fun u => ?_⟩
        have h1:=mT (fun τ : EventualCore rN5≃o_ => τ (θ u)) hσ
        change θ (ze f (θ.symm (θ u))) = θ u at h1;rw[θ.symm_apply_apply] at h1;rw[hidN5];exact h1
    · rintro (⟨n,r,f,rfl,⟨ω⟩⟩ | rfl)
      · refine⟨⟨n,r,f,rfl,(mN ω.toEquiv).trans ((mN (zh 3)).trans (Nat.card_fin _))⟩,
          fun n' r' f' heq => ?_⟩
        obtain⟨θ, _⟩:=(q6 _ _).mp heq
        exact(xi (θ.symm.trans ω)).mpr (hdiam_vi 3 (by omega))
      · refine⟨⟨2,1,rN5,rfl,(mN φN5.symm).trans (Nat.card_fin _)⟩,fun n' r' f' heq => ?_⟩
        obtain⟨θ, _⟩:=(q6 _ _).mp heq;exact(xi θ.symm).mpr hN5_vi
  have hv4:indecompTraceCount 4=4∧indecompLatCount 4=2:=by
    classical
    have ht:indecompTraceCount 4=Nat.card ({z // m3 3 z}⊕Fin 1) :=
      mN ⟨fun u=>if h:m3 3 u.1 then Sum.inl ⟨u.1,h⟩ else Sum.inr 0,
        fun s=>s.elim (fun v=>⟨v.1,(hd4_iff v.1).mpr (Or.inl v.2)⟩)
          (fun _=>⟨zN5,(hd4_iff zN5).mpr (Or.inr rfl)⟩),
        fun u=>by
          dsimp only;by_cases h:m3 3 u.1
          · rw[dif_pos h];rfl
          · rw[dif_neg h];exact mQ (((hd4_iff u.1).mp u.2).resolve_left h).symm,
        fun s=>by
          cases s with
          | inl v=>dsimp only[Sum.elim];rw[dif_pos v.2]
          | inr i=>
            dsimp only[Sum.elim];rw[dif_neg hN5_not_M3];exact mT Sum.inr (Subsingleton.elim 0 i)⟩
    have hl:indecompLatCount 4 =Nat.card ({z // m3 3 z∧m2 z}⊕Fin 1) :=
      mN ⟨fun u=>if h:m3 3 u.1 then Sum.inl ⟨u.1,h,u.2.2.1⟩ else Sum.inr 0,
        fun s=>s.elim (fun v=>⟨v.1,((hd4_iff v.1).mpr (Or.inl v.2.1)).1,v.2.2,
            ((hd4_iff v.1).mpr (Or.inl v.2.1)).2⟩)
          (fun _=>⟨zN5,((hd4_iff zN5).mpr (Or.inr rfl)).1,⟨2,1,rN5,rfl,hidN5⟩,
            ((hd4_iff zN5).mpr (Or.inr rfl)).2⟩),
        fun u=>by
          dsimp only;by_cases h:m3 3 u.1
          · rw[dif_pos h];rfl
          · rw[dif_neg h];exact mQ (((hd4_iff u.1).mp ⟨u.2.1,u.2.2.2⟩).resolve_left h).symm,
        fun s=>by
          cases s with
          | inl v=>dsimp only[Sum.elim];rw[dif_pos v.2.1]
          | inr i=>
            dsimp only[Sum.elim];rw[dif_neg hN5_not_M3];exact mT Sum.inr (Subsingleton.elim 0 i)⟩
    let _:Finite {z // mz z 5}:=zK 5
    let _:Finite {z // m3 3 z}:=Finite.of_injective
      (fun u=>(⟨u.1,((hd4_iff u.1).mpr (Or.inl u.2)).1⟩:{z // mz z 5}))
      (fun _ _ h=>mQ (mT (fun t:{z // mz z 5}=>t.1) h))
    let _:Finite {z // m3 3 z∧m2 z}:=Finite.of_injective (fun u=>(⟨u.1,u.2.1⟩:{z // m3 3 z}))
      (fun _ _ h=>mQ (mT (fun t:{z // m3 3 z}=>t.1) h))
    rw[ht,Nat.card_sum,hdiam_card 3,hp3,Nat.card_fin,hl,Nat.card_sum,hdiam_id 3,Nat.card_fin]
    exact⟨rfl,rfl⟩
  have hsum_step : ∀(a : ℕ → ℕ),(Icc 1 1).sum a=a 1∧(Icc 1 2).sum a=a 1+a 2 ∧
      (Icc 1 3).sum a=a 1+a 2+a 3 ∧
      (Icc 1 4).sum a=a 1+a 2+a 3+a 4:=fun a=>by
    have hI : ∀ k,Icc 1 (k+1)=insert (k+1) (Icc 1 k):=fun k =>
      Finset.ext fun x=>by simp only[Finset.mem_Icc,mG];omega
    have h0:Icc 1 0 = ∅ := Finset.ext fun x=>by simp
    have s1:(Icc 1 1).sum a=a 1:=by
      rw[hI 0,h0,sum_insert (by simp),sum_empty,add_zero]
    have s2:(Icc 1 2).sum a=a 1+a 2:=by
      rw[hI 1,sum_insert (by simp),s1,add_comm]
    have s3:(Icc 1 3).sum a=a 1+a 2+a 3:=by
      rw[hI 2,sum_insert (by simp),s2,add_comm]
    have s4:(Icc 1 4).sum a=a 1+a 2+a 3+a 4:=by
      rw[hI 3,sum_insert (by simp),s3,add_comm]
    exact⟨s1,s2,s3,s4⟩
  have c2:traceCardCount 2=1:=by rw[(hconv 1 le_rfl).1,(hsum_step _).1,hv1.1,hc1.1]
  have c3:traceCardCount 3=1:=by
    rw[(hconv 2 (by omega)).1,(hsum_step _).2.1,hv1.1,hv2.1,c2,hc1.1]
  have c4:traceCardCount 4=3:=by
    rw[(hconv 3 (by omega)).1,(hsum_step _).2.2.1,hv1.1,hv2.1,hv3.1,c3,c2,hc1.1]
  have c5:traceCardCount 5=9:=by
    rw[(hconv 4 (by omega)).1,(hsum_step _).2.2.2,hv1.1,hv2.1,hv3.1,hv4.1,c4,c3,c2,hc1.1]
  have l2:planarLatCardCount 2=1:=by rw[(hconv 1 le_rfl).2,(hsum_step _).1,hv1.2,hc1.2]
  have l3:planarLatCardCount 3=1:=by
    rw[(hconv 2 (by omega)).2,(hsum_step _).2.1,hv1.2,hv2.2,l2,hc1.2]
  have l4:planarLatCardCount 4=2:=by
    rw[(hconv 3 (by omega)).2,(hsum_step _).2.2.1,hv1.2,hv2.2,hv3.2,l3,l2,hc1.2]
  have l5:planarLatCardCount 5=5:=by
    rw[(hconv 4 (by omega)).2,(hsum_step _).2.2.2,hv1.2,hv2.2,hv3.2,hv4.2,l4,l3,l2,hc1.2]
  have ⟨hgn0,hg11,hg21⟩:(∀ n : ℕ, gridTraceImageCard n 0=n+1) ∧
      gridTraceImageCard 1 1=5∧gridTraceImageCard 2 1=12 :=
    qa0 hc1.1 c2 c3 c4 c5 hv2.1 hp2 hp3 hdiam_card hd_iff zN5 hd4_iff ⟨rN5,rfl⟩
  exact⟨hconv,⟨⟨hv1.2,hv2.2,hv3.2,hv4.2⟩,⟨hv1.1,hv2.1,hv3.1,hv4.1⟩,
    ⟨hc1.2,l2,l3,l4,l5⟩,⟨hc1.1,c2,c3,c4,c5⟩⟩,⟨hgn0,hg11,hg21⟩⟩

end Mathoverflow485521

open OMA.S_mo_485521 in
theorem OMA.solution : type_of% @OMA.S_mo_485521.main := by
  obtain⟨Φ₂, Φ₂',hrep₂,hiff₂,hrep₂',hiff₂',hbij,hcomp,_⟩ :=
    _root_.Mathoverflow485521.mathoverflow_485521
  let toD:Delta2→_root_.Mathoverflow485521.Delta2:=fun A=>⟨A.dims⟩
  let frD:_root_.Mathoverflow485521.Delta2→Delta2:=fun A=>⟨A.dims⟩
  let eT₂:CatTrace Delta2 ≃_root_.Mathoverflow485521.CatTrace _root_.Mathoverflow485521.Delta2 :=
    { toFun := Quot.lift (fun e => _root_.Mathoverflow485521.traceMap _ ⟨toD e.1, e.2⟩)
        (fun _ _ h=>by
          cases h with
          | @swap A B f g =>
            exact Quot.sound (_root_.Mathoverflow485521.TraceRel.swap (A:=toD A) (B:=toD B) f g))
      invFun:=Quot.lift (fun e=>traceMap _ ⟨frD e.1,e.2⟩) (fun _ _ h=>by
          cases h with
          | @swap A B f g =>
            exact Quot.sound (TraceRel.swap (A:=frD A) (B:=frD B) f g))
      left_inv:=fun z=>by obtain⟨⟨⟨_⟩,_⟩,rfl⟩:=Quot.exists_rep z;rfl
      right_inv:=fun z=>by obtain⟨⟨⟨_⟩,_⟩,rfl⟩:=Quot.exists_rep z;rfl}
  let cEq : ∀ s : ℕ ⊕ (ℕ × ℕ),Delta2PrimeCarrier s≃o_root_.Mathoverflow485521.Delta2PrimeCarrier s
    | Sum.inl _=>OrderIso.refl _
    | Sum.inr _=>OrderIso.refl _
  let mapP : ∀{s t},(Delta2PrimeCarrier s→oDelta2PrimeCarrier t) →
      (_root_.Mathoverflow485521.Delta2PrimeCarrier s →o
        _root_.Mathoverflow485521.Delta2PrimeCarrier t):=fun{s t} f =>
    match s,t with
    | Sum.inl _,Sum.inl _=>f | Sum.inl _,Sum.inr _=>f
    | Sum.inr _,Sum.inl _=>f | Sum.inr _,Sum.inr _=>f
  let unmapP : ∀{s t},
      (_root_.Mathoverflow485521.Delta2PrimeCarrier s →o
        _root_.Mathoverflow485521.Delta2PrimeCarrier t) →
      (Delta2PrimeCarrier s→oDelta2PrimeCarrier t):=fun{s t} f =>
    match s,t with
    | Sum.inl _,Sum.inl _=>f | Sum.inl _,Sum.inr _=>f
    | Sum.inr _,Sum.inl _=>f | Sum.inr _,Sum.inr _=>f
  let eT₂':CatTrace Delta2Prime ≃
      _root_.Mathoverflow485521.CatTrace _root_.Mathoverflow485521.Delta2Prime :=
    { toFun := Quot.lift
        (fun e=>_root_.Mathoverflow485521.traceMap _ ⟨⟨e.1.shape⟩,mapP e.2⟩)
        (fun _ _ h=>by
          cases h with
          | @swap A B f g =>
            rcases A with ⟨a | a⟩ <;> rcases B with ⟨b | b⟩
            · exact Quot.sound (@_root_.Mathoverflow485521.TraceRel.swap
                _root_.Mathoverflow485521.Delta2Prime _ ⟨Sum.inl a⟩ ⟨Sum.inl b⟩ (mapP f) (mapP g))
            · exact Quot.sound (@_root_.Mathoverflow485521.TraceRel.swap
                _root_.Mathoverflow485521.Delta2Prime _ ⟨Sum.inl a⟩ ⟨Sum.inr b⟩ (mapP f) (mapP g))
            · exact Quot.sound (@_root_.Mathoverflow485521.TraceRel.swap
                _root_.Mathoverflow485521.Delta2Prime _ ⟨Sum.inr a⟩ ⟨Sum.inl b⟩ (mapP f) (mapP g))
            · exact Quot.sound (@_root_.Mathoverflow485521.TraceRel.swap
                _root_.Mathoverflow485521.Delta2Prime _ ⟨Sum.inr a⟩ ⟨Sum.inr b⟩ (mapP f) (mapP g)))
      invFun:=Quot.lift (fun e=>traceMap _ ⟨⟨e.1.shape⟩,unmapP e.2⟩) (fun _ _ h=>by
          cases h with
          | @swap A B f g =>
            rcases A with ⟨a | a⟩ <;> rcases B with ⟨b | b⟩
            · exact Quot.sound (@TraceRel.swap Delta2Prime _
                ⟨Sum.inl a⟩ ⟨Sum.inl b⟩ (unmapP f) (unmapP g))
            · exact Quot.sound (@TraceRel.swap Delta2Prime _
                ⟨Sum.inl a⟩ ⟨Sum.inr b⟩ (unmapP f) (unmapP g))
            · exact Quot.sound (@TraceRel.swap Delta2Prime _
                ⟨Sum.inr a⟩ ⟨Sum.inl b⟩ (unmapP f) (unmapP g))
            · exact Quot.sound (@TraceRel.swap Delta2Prime _
                ⟨Sum.inr a⟩ ⟨Sum.inr b⟩ (unmapP f) (unmapP g)))
      left_inv:=fun z=>by obtain⟨⟨⟨_ | _⟩,_⟩,rfl⟩:=Quot.exists_rep z <;> rfl
      right_inv:=fun z=>by obtain⟨⟨⟨_ | _⟩,_⟩,rfl⟩:=Quot.exists_rep z <;> rfl}
  let toPA:_root_.Mathoverflow485521.PlanarLatticeAut→PlanarLatticeAut:=fun X =>
    ⟨X.rank,X.lat,X.dim,X.aut⟩
  let frPA:PlanarLatticeAut→_root_.Mathoverflow485521.PlanarLatticeAut:=fun X =>
    ⟨X.rank,X.lat,X.dim,X.aut⟩
  let eC:_root_.Mathoverflow485521.PlanarLatticeAutClass≃PlanarLatticeAutClass :=
    { toFun := Quot.lift (fun X => Quot.mk PlanarLatticeAutRel (toPA X))
        (fun _ _ ⟨φ, hφ⟩=>Quot.sound ⟨φ, hφ⟩)
      invFun:=Quot.lift (fun X=>Quot.mk _ (frPA X)) (fun _ _ ⟨φ, hφ⟩=>Quot.sound ⟨φ, hφ⟩)
      left_inv:=fun c=>by obtain⟨⟨_,_,_,_⟩,rfl⟩:=Quot.exists_rep c;rfl
      right_inv:=fun c=>by obtain⟨⟨_,_,_,_⟩,rfl⟩:=Quot.exists_rep c;rfl}
  let _:=cEq;let Ψ₂:=eT₂.trans (Φ₂.trans eC);let Ψ₂':=eT₂'.trans (Φ₂'.trans eC)
  have hfac : ∀ z:CatTrace Delta2,
      eT₂' (traceFunctor inclDelta2 z) =
        _root_.Mathoverflow485521.traceFunctor _root_.Mathoverflow485521.inclDelta2 (eT₂ z) :=
    fun z=>by obtain⟨⟨⟨_⟩,_⟩,rfl⟩:=Quot.exists_rep z;rfl
  refine⟨Ψ₂, Ψ₂', ?_, ?_, ?_, ?_, ?_,fun z=>by
      change eC (Φ₂' (eT₂' (traceFunctor inclDelta2 z)))=eC (Φ₂ (eT₂ z))
      rw[hfac,hcomp]⟩
  · rintro⟨⟨d⟩,f⟩;obtain⟨X,hX, φ, hφ⟩:=hrep₂ ⟨⟨d⟩,f⟩;exact⟨toPA X,congrArg eC hX, φ, hφ⟩
  · rintro⟨⟨d₁⟩,f₁⟩ ⟨⟨d₂⟩,f₂⟩
    refine(eT₂.apply_eq_iff_eq.symm.trans (hiff₂ ⟨⟨d₁⟩,f₁⟩ ⟨⟨d₂⟩,f₂⟩)).trans ?_
    exact⟨fun⟨φ, hφ⟩=>⟨φ, hφ⟩,fun⟨φ, hφ⟩=>⟨φ, hφ⟩⟩
  · rintro⟨⟨s | s⟩,f⟩
    · obtain⟨X,hX, φ, hφ⟩:=hrep₂' ⟨⟨Sum.inl s⟩,f⟩;exact⟨toPA X,congrArg eC hX, φ, hφ⟩
    · obtain⟨X,hX, φ, hφ⟩:=hrep₂' ⟨⟨Sum.inr s⟩,f⟩;exact⟨toPA X,congrArg eC hX, φ, hφ⟩
  · rintro⟨⟨s₁ | s₁⟩,f₁⟩ ⟨⟨s₂ | s₂⟩,f₂⟩
    · exact(eT₂'.apply_eq_iff_eq.symm.trans (hiff₂' ⟨⟨Sum.inl s₁⟩,f₁⟩ ⟨⟨Sum.inl s₂⟩,f₂⟩)).trans
        ⟨fun⟨φ, hφ⟩=>⟨φ, hφ⟩,fun⟨φ, hφ⟩=>⟨φ, hφ⟩⟩
    · exact(eT₂'.apply_eq_iff_eq.symm.trans (hiff₂' ⟨⟨Sum.inl s₁⟩,f₁⟩ ⟨⟨Sum.inr s₂⟩,f₂⟩)).trans
        ⟨fun⟨φ, hφ⟩=>⟨φ, hφ⟩,fun⟨φ, hφ⟩=>⟨φ, hφ⟩⟩
    · exact(eT₂'.apply_eq_iff_eq.symm.trans (hiff₂' ⟨⟨Sum.inr s₁⟩,f₁⟩ ⟨⟨Sum.inl s₂⟩,f₂⟩)).trans
        ⟨fun⟨φ, hφ⟩=>⟨φ, hφ⟩,fun⟨φ, hφ⟩=>⟨φ, hφ⟩⟩
    · exact(eT₂'.apply_eq_iff_eq.symm.trans (hiff₂' ⟨⟨Sum.inr s₁⟩,f₁⟩ ⟨⟨Sum.inr s₂⟩,f₂⟩)).trans
        ⟨fun⟨φ, hφ⟩=>⟨φ, hφ⟩,fun⟨φ, hφ⟩=>⟨φ, hφ⟩⟩
  · refine⟨fun z₁ z₂ h=>eT₂.injective (hbij.1 (by rw[←hfac,←hfac,h])),
      fun w=>by
        obtain⟨z,hz⟩:=hbij.2 (eT₂' w)
        exact⟨eT₂.symm z,eT₂'.injective (by rw[hfac,eT₂.apply_symm_apply,hz])⟩⟩
