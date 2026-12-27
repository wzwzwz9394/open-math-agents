import Mathlib

/-!
# Lurie's construction of the `Tor` spectral sequence

Source: https://mathoverflow.net/questions/508687
Credit: @Omar3xf

`R` is an `E_∞`-ring spectrum, `S = {R[n] : n ∈ ℤ}`, and `P` is an `S`-free `S`-hypercovering of an `R`-module `N`.
The two questions are
1. why the normalized chain complex of `π_*(P)` is a free resolution of `π_*(N)`;
2. why `π_*(M ⊗_R |P|) = π_*(M ⊗_R N)`, that is, whether `|P| ≃ N` is always true.
`main` states that both hold for all `R`, `M`, `N` and `P`.

HA is Lurie's *Higher Algebra*, HTT his *Higher Topos Theory*. The definitions follow HA, section 7.2.1.

**The `∞`-category `Mod_R`.** `∞`-categories are quasicategories. By HA 7.1.2.7 the symmetric monoidal `∞`-categories
`Mod_R`, `R` an `E_∞`-ring, are exactly the presentable stable symmetric monoidal `∞`-categories whose tensor product
preserves small colimits in each variable and whose unit (which is `R`) is a compact generator. So `main` quantifies over
the symmetric monoidal `∞`-categories `p : C^⊗ ⟶ N(Fin_*)` with these properties. By HA 1.4.4.2, for a stable `∞`-category with
a compact generator, presentable means that it has small coproducts and a locally small homotopy category. Objects of
`Mod_R` form a large set, so its simplices are in `Type 1`; index categories of small colimits are in `Type`.

**Diagrams and (co)limits.** A diagram is a map from the nerve of a category. A cone or cocone is a diagram on the category with
the cone point adjoined. The universal property is the lifting property which defines initial and final objects of the
`∞`-categories of cocones and cones.

**Simplicial objects over `N`** are augmented simplicial objects with `X_{-1} = N`. The matching object of such an object
is taken over `N`, so the face `[-1]` occurs in the matching diagram, and `M_0(X) = N`.

**Homotopy groups.** `π_q(Y)` is the group of homotopy classes of maps `R[q] ⟶ Y`. Its addition comes from the preadditive
structure of the homotopy category; a category with finite products has at most one preadditive structure, so the existential
quantifier over it in `main` does not involve a choice. `π_q(Y)` is a graded module over `π_*(R)` by composition of maps
`R[q] ⟶ R[d] ⟶ Y`. The normalized chain complex is that of HA 1.2.3.9.

**The answers.** In `main` the conclusions are, in this order: the augmented normalized chain complex of `π_*(P)` is exact; its
terms are free graded `π_*(R)`-modules; `P` is a colimit diagram, that is, `|P| ≃ N`; and for every colimit `|P|` of the
simplicial object the comparison map `|P| ⟶ N` is an equivalence and induces isomorphisms
`π_q(M ⊗_R |P|) ⟶ π_q(M ⊗_R N)` for all `M` and `q`.
-/

namespace OMA.S_mo_508687

open CategoryTheory Simplicial Opposite
open scoped Join

noncomputable section

/-! ## Diagrams in a simplicial set, and the homotopy category -/

/-- The nerve of a small category, as a simplicial set in the universe of large categories. -/
abbrev N (P : Type) [Category.{0} P] : SSet.{1} := nerve (AsSmall.{1} P)

/-- The map of nerves given by a functor. -/
abbrev Nmap {P Q : Type} [Category.{0} P] [Category.{0} Q] (F : P ⥤ Q) : N P ⟶ N Q :=
  nerveMap (AsSmall.down ⋙ F ⋙ AsSmall.up)

/-- The vertex of the nerve given by an object. -/
def vtxN {P : Type} [Category.{0} P] (p : P) : (N P) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj p)

/-- The edge of the nerve given by a morphism. -/
def edgeN {P : Type} [Category.{0} P] {p q : P} (f : p ⟶ q) : (N P).Edge (vtxN p) (vtxN q) :=
  nerve.edgeMk (AsSmall.up.map f)

/-- The value of a diagram at an object. -/
def vtx {P : Type} [Category.{0} P] {C : SSet.{1}} (D : N P ⟶ C) (p : P) : C _⦋0⦌ :=
  D.app _ (vtxN p)

/-- The value of a diagram at a morphism. -/
def edge {P : Type} [Category.{0} P] {C : SSet.{1}} (D : N P ⟶ C) {p q : P} (f : p ⟶ q) :
    C.Edge (vtx D p) (vtx D q) :=
  (edgeN f).map D

/-- The homotopy category `hC`. -/
abbrev Ho (C : SSet.{1}) : Type 1 := ((SSet.truncation 2).obj C).HomotopyCategory

/-- An object of `C`, seen in `hC`. -/
abbrev ho {C : SSet.{1}} (x : C _⦋0⦌) : Ho C :=
  SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj C) x

/-- The homotopy class of the value of a diagram at a morphism. -/
def arr {P : Type} [Category.{0} P] {C : SSet.{1}} (D : N P ⟶ C) {p q : P} (f : p ⟶ q) :
    ho (vtx D p) ⟶ ho (vtx D q) :=
  SSet.Truncated.HomotopyCategory.homMk (edge D f).toTruncated

/-! ## Limits and colimits -/

/-- The simplices of the nerve none of whose vertices is `p`. -/
def omits {P : Type} [Category.{0} P] (p : P) : (N P).Subcomplex where
  obj _ := {s | ∀ j, AsSmall.down.obj (s.obj j) ≠ p}
  map f _ hs j := hs ((SimplexCategory.toCat.map f.unop).toFunctor.obj j)

/-- `K ⋆ ∂Δ[m + 1]` inside `K ⋆ Δ[m + 1]`, where `P` is `K` with a cone point `t` added on the
right and `t` is the vertex `0` of `Δ[m + 1]`. -/
def coconeBoundary {P : Type} [Category.{0} P] (t : P) (m : ℕ) :
    (N (P ⋆ Fin (m + 1))).Subcomplex :=
  omits (Join.left t) ⊔ ⨆ j, omits (Join.right j)

/-- `∂Δ[m + 1] ⋆ K` inside `Δ[m + 1] ⋆ K`, where `P` is `K` with a cone point `s` added on the
left and `s` is the last vertex of `Δ[m + 1]`. -/
def coneBoundary {P : Type} [Category.{0} P] (s : P) (m : ℕ) :
    (N (Fin (m + 1) ⋆ P)).Subcomplex :=
  omits (Join.right s) ⊔ ⨆ j, omits (Join.left j)

/-- `D : K^▷ ⟶ C`, with cone point `t`, is a colimit diagram: it is an initial object of the
`∞`-category of cocones under its restriction to `K` (HTT 1.2.12.4, 1.2.13.4). -/
def IsColimCone {P : Type} [Category.{0} P] {C : SSet.{1}} (D : N P ⟶ C) (t : P) : Prop :=
  ∀ (m : ℕ) (g : (coconeBoundary t m).toSSet ⟶ C),
    (∀ k s h, g.app k ⟨(Nmap (Join.inclLeft P (Fin (m + 1)))).app k s, h⟩ = D.app k s) →
    ∃ e : N (P ⋆ Fin (m + 1)) ⟶ C, (coconeBoundary t m).ι ≫ e = g

/-- `D : K^◁ ⟶ C`, with cone point `s`, is a limit diagram. -/
def IsLimCone {P : Type} [Category.{0} P] {C : SSet.{1}} (D : N P ⟶ C) (s : P) : Prop :=
  ∀ (m : ℕ) (g : (coneBoundary s m).toSSet ⟶ C),
    (∀ k x h, g.app k ⟨(Nmap (Join.inclRight (Fin (m + 1)) P)).app k x, h⟩ = D.app k x) →
    ∃ e : N (Fin (m + 1) ⋆ P) ⟶ C, (coneBoundary s m).ι ≫ e = g

/-- `D : K^◁ ⟶ X`, with cone point `s`, is a `p`-limit diagram (HTT 4.3.1.1). -/
def IsRelLimCone {P : Type} [Category.{0} P] {X S : SSet.{1}} (p : X ⟶ S) (D : N P ⟶ X)
    (s : P) : Prop :=
  ∀ (m : ℕ) (g : (coneBoundary s m).toSSet ⟶ X) (h : N (Fin (m + 1) ⋆ P) ⟶ S),
    (∀ k x hx, g.app k ⟨(Nmap (Join.inclRight (Fin (m + 1)) P)).app k x, hx⟩ = D.app k x) →
    g ≫ p = (coneBoundary s m).ι ≫ h →
    ∃ e : N (Fin (m + 1) ⋆ P) ⟶ X, (coneBoundary s m).ι ≫ e = g ∧ e ≫ p = h

/-! ## Stable `∞`-categories -/

/-- A zero object: an object which is both initial and final. -/
def IsZeroObj {C : SSet.{1}} (z : C _⦋0⦌) : Prop :=
  IsColimCone (SSet.const z : N (Fin 1) ⟶ C) 0 ∧ IsLimCone (SSet.const z : N (Fin 1) ⟶ C) 0

/-- The shape of a commutative square. -/
abbrev Square : Type := Fin 2 × Fin 2

/-- The top row `(0, 0) ⟶ (0, 1)` of a square. -/
def topRow : Fin 2 ⥤ Square := Prod.sectR (0 : Fin 2) (Fin 2)

/-- The right column `(0, 1) ⟶ (1, 1)` of a square. -/
def rightColumn : Fin 2 ⥤ Square := Prod.sectL (Fin 2) (1 : Fin 2)

/-- Stable `∞`-categories, HA 1.1.1.9: there is a zero object, every morphism has a cofiber and a
fiber, and a triangle is a fiber sequence if and only if it is a cofiber sequence. A triangle
`x ⟶ y ⟶ z` is a square with top row `x ⟶ y`, right column `y ⟶ z` and a zero object at
`(1, 0)`. -/
def IsStable (C : SSet.{1}) : Prop :=
  (∃ z : C _⦋0⦌, IsZeroObj z) ∧
  (∀ f : N (Fin 2) ⟶ C, ∃ D : N Square ⟶ C,
    Nmap topRow ≫ D = f ∧ IsZeroObj (vtx D (1, 0)) ∧ IsColimCone D (1, 1)) ∧
  (∀ f : N (Fin 2) ⟶ C, ∃ D : N Square ⟶ C,
    Nmap rightColumn ≫ D = f ∧ IsZeroObj (vtx D (1, 0)) ∧ IsLimCone D (0, 0)) ∧
  ∀ D : N Square ⟶ C, IsZeroObj (vtx D (1, 0)) → (IsColimCone D (1, 1) ↔ IsLimCone D (0, 0))

/-- A choice of all the shifts `x[n]`, `n : ℤ`, of an object `x`: consecutive ones are related by
suspension squares, that is, pushout squares with zero objects off the diagonal. -/
structure Shifts {C : SSet.{1}} (x : C _⦋0⦌) where
  obj : ℤ → C _⦋0⦌
  obj_zero : obj 0 = x
  square : ℤ → (N Square ⟶ C)
  source : ∀ n, vtx (square n) (0, 0) = obj n
  target : ∀ n, vtx (square n) (1, 1) = obj (n + 1)
  zero₁ : ∀ n, IsZeroObj (vtx (square n) (0, 1))
  zero₂ : ∀ n, IsZeroObj (vtx (square n) (1, 0))
  pushout : ∀ n, IsColimCone (square n) (1, 1)

/-- Small coproducts exist. -/
def HasSmallCoproducts (C : SSet.{1}) : Prop :=
  ∀ (I : Type) (x : I → C _⦋0⦌), ∃ D : N (WithTerminal (Discrete I)) ⟶ C,
    (∀ i, vtx D (.of ⟨i⟩) = x i) ∧ IsColimCone D .star

/-- The homotopy category is locally small. -/
def IsLocallySmall (C : SSet.{1}) : Prop := ∀ x y : Ho C, Small.{0} (x ⟶ y)

/-- Compact objects: homotopy classes of maps out of `x` commute with small filtered colimits. (In
a stable `∞`-category this gives the same for all homotopy groups of the mapping spaces.) -/
def IsCompactObj {C : SSet.{1}} (x : C _⦋0⦌) : Prop :=
  ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : N (WithTerminal J) ⟶ C),
    IsColimCone D .star →
    (∀ f : ho x ⟶ ho (vtx D .star), ∃ (j : J) (g : ho x ⟶ ho (vtx D (.of j))),
      g ≫ arr D (WithTerminal.homFrom j) = f) ∧
    ∀ (j : J) (g h : ho x ⟶ ho (vtx D (.of j))),
      g ≫ arr D (WithTerminal.homFrom j) = h ≫ arr D (WithTerminal.homFrom j) →
      ∃ (k : J) (u : j ⟶ k),
        g ≫ arr D (WithTerminal.incl.map u) = h ≫ arr D (WithTerminal.incl.map u)

/-- `x` generates `C`: an object with no nonzero map from any shift `x[n]` is zero. -/
def Generates {C : SSet.{1}} {x : C _⦋0⦌} (R : Shifts x) : Prop :=
  ∀ y : C _⦋0⦌, (∀ n, Subsingleton (ho (R.obj n) ⟶ ho y)) → IsZeroObj y

/-! ## Symmetric monoidal `∞`-categories -/

/-- The category `Fin_*` of the finite pointed sets `⟨n⟩ = {*, 1, …, n}`; here `*` is `none`. -/
structure FinPt where
  card : ℕ

instance : Category.{0} FinPt where
  Hom a b := {f : Option (Fin a.card) → Option (Fin b.card) // f none = none}
  id _ := ⟨id, rfl⟩
  comp f g := ⟨g.1 ∘ f.1, by rw [Function.comp_apply, f.2, g.2]⟩

/-- The inert morphism `ρ^i : ⟨n⟩ ⟶ ⟨1⟩`, sending `i` to `1` and everything else to `*`. -/
def inert (n : ℕ) (i : Fin n) : FinPt.mk n ⟶ FinPt.mk 1 :=
  ⟨fun x => if x = some i then some 0 else none, by simp⟩

/-- The active morphism `⟨n⟩ ⟶ ⟨1⟩`, sending `1, …, n` to `1`. -/
def active (n : ℕ) : FinPt.mk n ⟶ FinPt.mk 1 :=
  ⟨Option.map fun _ => 0, rfl⟩

/-- The cone on the inert morphisms `ρ^1, …, ρ^n : ⟨n⟩ ⟶ ⟨1⟩`. -/
def inertCone (n : ℕ) : WithInitial (Discrete (Fin n)) ⥤ FinPt :=
  WithInitial.lift (Z := FinPt.mk n) (Discrete.functor fun _ => FinPt.mk 1)
    (fun i => inert n i.as) (by
      rintro ⟨i⟩ ⟨j⟩ ⟨⟨h⟩⟩
      obtain rfl : i = j := h
      rfl)

/-- `e` is a `p`-coCartesian edge (HTT 2.4.1.4, dualized). -/
def IsCoCart {X S : SSet.{1}} (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (g : (Λ[n + 2, 0] : SSet.{1}) ⟶ X) (h : Δ[n + 2] ⟶ S),
    g ≫ p = Λ[n + 2, 0].ι ≫ h →
    g.app _ (SSet.horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = e →
    ∃ s : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ s = g ∧ s ≫ p = h

/-- Symmetric monoidal `∞`-categories, HA 2.0.0.7: coCartesian fibrations `p : C^⊗ ⟶ N(Fin_*)`
such that `ρ^1, …, ρ^n` induce an equivalence of the fiber over `⟨n⟩` with the `n`-th power of the
fiber over `⟨1⟩`. By HA 2.1.2.12 the last condition is the one in the definition 2.1.1.10 of an
`∞`-operad: families of objects over `⟨1⟩` lift to an object over `⟨n⟩`, and objects over `⟨n⟩`
are `p`-products of their components. -/
def IsSymmetricMonoidal {X : SSet.{1}} (p : X ⟶ N FinPt) : Prop :=
  SSet.InnerFibration p ∧
  (∀ (a b : FinPt) (f : a ⟶ b) (x : X _⦋0⦌), p.app _ x = vtxN a →
    ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = (edgeN f).edge ∧ IsCoCart p e) ∧
  (∀ (n : ℕ) (x : Fin n → X _⦋0⦌), (∀ i, p.app _ (x i) = vtxN (FinPt.mk 1)) →
    ∃ D : N (WithInitial (Discrete (Fin n))) ⟶ X, D ≫ p = Nmap (inertCone n) ∧
      (∀ i, vtx D (.of ⟨i⟩) = x i) ∧
      ∀ i : Fin n, IsCoCart p (edge D (WithInitial.homTo (Discrete.mk i))).edge) ∧
  ∀ (n : ℕ) (D : N (WithInitial (Discrete (Fin n))) ⟶ X), D ≫ p = Nmap (inertCone n) →
    (∀ i : Fin n, IsCoCart p (edge D (WithInitial.homTo (Discrete.mk i))).edge) →
    IsRelLimCone p D .star

/-- The underlying `∞`-category `C` of `C^⊗`: the fiber over `⟨1⟩`, as a subcomplex. -/
def fiberOne {X : SSet.{1}} (p : X ⟶ N FinPt) : X.Subcomplex :=
  (SSet.Subcomplex.ofSimplex (vtxN (FinPt.mk 1))).preimage p

/-- The underlying `∞`-category `C` of `C^⊗`. -/
abbrev Underlying {X : SSet.{1}} (p : X ⟶ N FinPt) : SSet.{1} := (fiberOne p).toSSet

/-- `u` is a unit object: it receives a coCartesian edge over `⟨0⟩ ⟶ ⟨1⟩`. -/
def IsUnitObj {X : SSet.{1}} (p : X ⟶ N FinPt) (u : (Underlying p) _⦋0⦌) : Prop :=
  ∃ e : X _⦋1⦌, p.app _ e = (edgeN (active 0)).edge ∧ IsCoCart p e ∧ X.δ 0 e = u.1

/-- The shape `⟨1⟩ ⟵ ⟨2⟩ ⟶ ⟨1⟩`, `⟨2⟩ ⟶ ⟨1⟩` in `Fin_*` given by `ρ^1`, `ρ^2` and the active
morphism. -/
def tensorShape : WithInitial (Discrete (Fin 3)) ⥤ FinPt :=
  WithInitial.lift (Z := FinPt.mk 2) (Discrete.functor fun _ => FinPt.mk 1)
    (fun i => ![inert 2 0, inert 2 1, active 2] i.as) (by
      rintro ⟨i⟩ ⟨j⟩ ⟨⟨h⟩⟩
      obtain rfl : i = j := h
      rfl)

/-- `T` is the tensor product of the diagrams `A` and `B`, all of shape `P`: there is a diagram of
objects of `C^⊗` over `⟨2⟩` with components `A` and `B`, whose coCartesian pushforward along the
active morphism `⟨2⟩ ⟶ ⟨1⟩` is `T`. -/
def IsTensor {X : SSet.{1}} (p : X ⟶ N FinPt) {P : Type} [Category.{0} P]
    (A B T : N P ⟶ Underlying p) : Prop :=
  ∃ E : N (P × WithInitial (Discrete (Fin 3))) ⟶ X,
    E ≫ p = Nmap (CategoryTheory.Prod.snd P (WithInitial (Discrete (Fin 3))) ⋙ tensorShape) ∧
    (∀ (x : P) (i : Fin 3), IsCoCart p (edge E (p := (x, .star)) (q := (x, .of ⟨i⟩))
      (Prod.mkHom (𝟙 x) (WithInitial.homTo (Discrete.mk i)))).edge) ∧
    Nmap (Prod.sectL P (.of ⟨0⟩)) ≫ E = A ≫ (fiberOne p).ι ∧
    Nmap (Prod.sectL P (.of ⟨1⟩)) ≫ E = B ≫ (fiberOne p).ι ∧
    Nmap (Prod.sectL P (.of ⟨2⟩)) ≫ E = T ≫ (fiberOne p).ι

/-- The tensor product preserves small colimits separately in each variable. -/
def TensorPreservesColimits {X : SSet.{1}} (p : X ⟶ N FinPt) : Prop :=
  ∀ (M : (Underlying p) _⦋0⦌) (J : Type) [SmallCategory J]
    (D T : N (WithTerminal J) ⟶ Underlying p), IsColimCone D .star →
    IsTensor p (SSet.const M) D T ∨ IsTensor p D (SSet.const M) T → IsColimCone T .star

/-! ## `S`-free simplicial objects and `S`-hypercoverings -/

/-- The index category `Δ_+^op` of augmented simplicial objects: `Δ^op` with a final object. -/
abbrev AugOp : Type := WithTerminal SimplexCategoryᵒᵖ

/-- The index category of the `n`-th latching object: the surjections `[n] ⟶ [m]`, `m < n`. (The
monomorphisms of `Δ^op` are the surjections of `Δ`.) -/
abbrev Latch (n : ℕ) : Type :=
  ObjectProperty.FullSubcategory fun f : Over (op ⦋n⦌) => Mono f.hom ∧ ¬ IsIso f.hom

/-- The diagram `X_m`, indexed by the surjections `[n] ⟶ [m]`, `m < n`, with its maps to `X_n`. -/
def latchCocone (n : ℕ) : WithTerminal (Latch n) ⥤ SimplexCategoryᵒᵖ :=
  WithTerminal.lift (Z := op ⦋n⦌) (ObjectProperty.ι _ ⋙ Over.forget _) (fun f => f.obj.hom)
    (fun _ _ f => Over.w f.hom)

/-- The index category of the `n`-th matching object of an augmented simplicial object: the
injections `[m] ⟶ [n]`, `-1 ≤ m < n`. (The epimorphisms of `Δ_+^op` are the injections of
`Δ_+`.) -/
abbrev Match (n : ℕ) : Type :=
  ObjectProperty.FullSubcategory
    fun f : Under (WithTerminal.of (op ⦋n⦌) : AugOp) => Epi f.hom ∧ ¬ IsIso f.hom

/-- The diagram `X_m`, indexed by the injections `[m] ⟶ [n]`, `m < n`, with the maps from
`X_n`. -/
def matchCone (n : ℕ) : WithInitial (Match n) ⥤ AugOp :=
  WithInitial.lift (Z := WithTerminal.of (op ⦋n⦌)) (ObjectProperty.ι _ ⋙ Under.forget _)
    (fun f => f.obj.hom) (fun _ _ f => Under.w f.hom)

/-- `S`-free simplicial objects, HA 7.2.1.2: for each `n` there is a coproduct `F` of objects
`s_i` of `S` and a map `F ⟶ X_n` such that `L_n(X) ⨿ F ⟶ X_n` is an equivalence. As `L_n(X)` is
the colimit of the latching diagram, this says that `X_n` is the colimit of the latching diagram
together with the discrete diagram `(s_i)`. -/
def IsFreeOn {C : SSet.{1}} (S : Set (C _⦋0⦌)) (X : N SimplexCategoryᵒᵖ ⟶ C) : Prop :=
  ∀ n : ℕ, ∃ (I : Type) (G : N (WithTerminal (Latch n ⊕ Discrete I)) ⟶ C),
    Nmap (WithTerminal.map (CategoryTheory.Sum.inl_ (Latch n) (Discrete I))) ≫ G = Nmap (latchCocone n) ≫ X ∧
    (∀ i : I, vtx G (.of (.inr ⟨i⟩)) ∈ S) ∧ IsColimCone G .star

/-- `S`-hypercoverings, HA 7.2.1.2 and HTT 6.5.3.2: for each `n ≥ 0` and each `y` in `S`, the map
`Map(y, X_n) ⟶ Map(y, M_n(X))` is surjective on connected components. Here `X` is a simplicial
object over `X_{-1}`, seen as an augmented simplicial object, and `M_n(X)` is its matching object
over `X_{-1}`. The diagram `K` consists of the matching diagram, a limit cone `M_n(X)` on it, and
the comparison map `X_n ⟶ M_n(X)`. -/
def IsHypercover {C : SSet.{1}} (S : Set (C _⦋0⦌)) (X : N AugOp ⟶ C) : Prop :=
  ∀ n : ℕ, ∃ K : N (WithInitial (WithInitial (Match n))) ⟶ C,
    Nmap (WithInitial.map WithInitial.incl) ≫ K = Nmap (matchCone n) ≫ X ∧
    IsLimCone (Nmap WithInitial.incl ≫ K) .star ∧
    ∀ y ∈ S, ∀ f : ho y ⟶ ho (vtx K (.of .star)), ∃ g : ho y ⟶ ho (vtx K .star),
      g ≫ arr K (WithInitial.homTo WithInitial.star) = f

/-! ## Homotopy groups and free resolutions -/

section Resolution

variable {C : SSet.{1}} {x : C _⦋0⦌} (R : Shifts x) (X : N AugOp ⟶ C)

/-- `X_n`, for `n ≥ 0`. -/
abbrev level (n : ℕ) : C _⦋0⦌ := vtx X (.of (op ⦋n⦌))

/-- The face map `d_i : X_{n + 1} ⟶ X_n`. -/
abbrev face (n : ℕ) (i : Fin (n + 2)) : ho (level X (n + 1)) ⟶ ho (level X n) :=
  arr X (WithTerminal.incl.map (SimplexCategory.δ i).op)

/-- The augmentation `X_0 ⟶ X_{-1}`. -/
abbrev augmentation : ho (level X 0) ⟶ ho (vtx X .star) :=
  arr X (WithTerminal.homFrom (op ⦋0⦌))

/-- The homotopy group `π_q(y)`: the homotopy classes of maps `R[q] ⟶ y`. -/
abbrev Pi (q : ℤ) (y : C _⦋0⦌) : Type 1 := ho (R.obj q) ⟶ ho y

variable [Preadditive (Ho C)]

/-- The degree `n` part of the normalized chain complex of the simplicial abelian group `π_q(X)`:
the intersection of the kernels of the faces `d_1, …, d_n`. The differential is `d_0`. -/
def normalized (q : ℤ) (n : ℕ) : AddSubgroup (Pi R q (level X n)) :=
  Nat.casesOn (motive := fun n => AddSubgroup (Pi R q (level X n))) n ⊤ fun k =>
    ⨅ i : Fin (k + 1), (Preadditive.rightComp (ho (R.obj q)) (face X k i.succ)).ker

/-- The normalized chain complex of `π_*(X)`, augmented to `π_*(X_{-1})`, is exact. -/
def IsResolution : Prop :=
  ∀ q : ℤ,
    (∀ c : Pi R q (vtx X .star), ∃ a : Pi R q (level X 0), a ≫ augmentation X = c) ∧
    (∀ a : Pi R q (level X 0), a ≫ augmentation X = 0 →
      ∃ b ∈ normalized R X q 1, b ≫ face X 0 0 = a) ∧
    ∀ n : ℕ, ∀ a ∈ normalized R X q (n + 1), a ≫ face X n 0 = 0 →
      ∃ b ∈ normalized R X q (n + 2), b ≫ face X (n + 1) 0 = a

open Classical in
/-- Each term of the normalized chain complex of `π_*(X)` is a free graded module over `π_*(R)`:
there are homogeneous elements `e_i`, of degrees `d_i`, such that every element of degree `q` is
`∑ a_i e_i` for a unique finitely supported family of `a_i` in `π_{q - d_i}(R)`, the group of
homotopy classes of maps `R[q] ⟶ R[d_i]`. -/
def IsDegreewiseFree : Prop :=
  ∀ n : ℕ, ∃ (I : Type) (d : I → ℤ) (e : ∀ i, Pi R (d i) (level X n)),
    (∀ i, e i ∈ normalized R X (d i) n) ∧
    ∀ (q : ℤ), ∀ a ∈ normalized R X q n,
      ∃! c : DirectSum I fun i => (ho (R.obj q) ⟶ ho (R.obj (d i))),
        DirectSum.toAddMonoid (fun i => Preadditive.rightComp (ho (R.obj q)) (e i)) c = a

end Resolution

/-- Let `C^⊗` be `Mod_R` with its tensor product, `one` its unit `R`, and `P` an `S`-free `S`-hypercovering of the object
`N = vtx P .star`, for `S = {R[n]}`. Then the normalized chain complex of `π_*(P)` is a resolution of `π_*(N)` by free graded
`π_*(R)`-modules, `|P| ≃ N`, and `π_*(M ⊗_R |P|) ⟶ π_*(M ⊗_R N)` is an isomorphism for every `M`. In the last part `K` is the
diagram `P` with a colimit `|P|` of its simplicial part (the object `.of .star`) inserted before `N`. -/
theorem main :
    ∀ (X : SSet.{1}) (p : X ⟶ N FinPt), IsSymmetricMonoidal p →
    IsStable (Underlying p) → HasSmallCoproducts (Underlying p) →
    IsLocallySmall (Underlying p) → TensorPreservesColimits p →
    ∀ (one : (Underlying p) _⦋0⦌), IsUnitObj p one → IsCompactObj one →
    ∀ R : Shifts one, Generates R →
    ∀ P : N AugOp ⟶ Underlying p,
      IsFreeOn (Set.range R.obj) (Nmap WithTerminal.incl ≫ P) →
      IsHypercover (Set.range R.obj) P →
      (∃ _ : Preadditive (Ho (Underlying p)), IsResolution R P ∧ IsDegreewiseFree R P) ∧
      IsColimCone P .star ∧
      ∀ K : N (WithTerminal AugOp) ⟶ Underlying p,
        IsColimCone (Nmap WithTerminal.incl ≫ K) .star →
        Nmap (WithTerminal.map WithTerminal.incl) ≫ K = P →
        IsIso (arr K (WithTerminal.homFrom WithTerminal.star)) ∧
        ∀ (M : (Underlying p) _⦋0⦌) (T : N (WithTerminal AugOp) ⟶ Underlying p),
          IsTensor p (SSet.const M) K T → ∀ q : ℤ,
          Function.Bijective fun a : Pi R q (vtx T (.of .star)) =>
            a ≫ arr T (WithTerminal.homFrom WithTerminal.star) := by
  sorry

end

end OMA.S_mo_508687
