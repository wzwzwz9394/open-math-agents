import OMAStatements.S_mo_224509

/-!
普通紧化部分改编自 OpenAI 的 math 项目，依 Apache License 2.0 使用。
Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
Modifications: combined modules, removed unused developments, adapted to Mathlib and
specialized the compactification argument. The equivariant construction follows below.
-/

/- Geo.Scheme.Stalk -/
section
/-!
# Pointwise regular functions on a scheme

We use Mathlib's scheme and structure sheaf unchanged. For faster elaboration,
`X.Os x` is a short synonym for the stalk of the structure sheaf at `x`.
We also work pointwise: a raw function (`X.Raw`) assigns each point an arbitrary
element of its stalk. There is a local predicate `X.RegAt` of regularity at a point.
-/

noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology

variable (X : Scheme.{u})

/-- Stalk of the structure sheaf. Synonym to help performance. -/
def Os (x : X) : Type u := X.presheaf.stalk x

instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)

instance (x : X) : IsLocalRing (X.Os x) := by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)

/-- Germ of a regular function. -/
def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom

/-- Raw functions take values in the stalk. -/
abbrev Raw : Type u := (x : X) → X.Os x

/-- Regularity of a raw function at a point. -/
def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t

def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s

open Classical in
/-- Raw function associated to a section; zero outside its domain. -/
def rawOf (U : X.Opens) (t : Γ(X, U)) : X.Raw :=
  fun x ↦ if h : x ∈ U then X.germOs U x h t else 0

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Stalk map. -/
def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom

/-- Variant with specified target point (easier to rewrite). -/
def Hom.mapOs' (x : X) (y : Y) (h : f x = y) : Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x

/-- Pullback of raw functions. -/
def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

namespace Hom

instance (x : X) : IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom

instance (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)

lemma mapOs'_rfl (x : X) : f.mapOs' x _ rfl = f.mapOs x := rfl

lemma mapOs_germOs (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s

lemma mapOs'_germOs (U : Y.Opens) (x : X) (y : Y) (h : f x = y) (hy : y ∈ U) (s : Γ(Y, U)) :
    f.mapOs' x y h (Y.germOs U y hy s) =
      X.germOs (f ⁻¹ᵁ U) x (show f x ∈ U by exact h.symm ▸ hy) (f.app U s) := by
  subst y; exact f.mapOs_germOs U x hy s

lemma rawMap_apply (s : Y.Raw) (x : X) :
    f.rawMap s x = f.mapOs x (s (f x)) := rfl

lemma rawMap_apply' (s : Y.Raw) (x : X) (y : Y) (h : f x = y) :
    f.rawMap s x = f.mapOs' x y h (s y) := by
  subst y; rfl

lemma id_mapOs (x : X) : (𝟙 X : X ⟶ X).mapOs x = RingHom.id (X.Os x) :=
  CommRingCat.hom_ext_iff.mp (stalkMap_id X x)

lemma comp_mapOs (x : X) :
    (f ≫ g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)

@[simp] lemma id_rawMap (X : Scheme.{u}) : (𝟙 X : X ⟶ X).rawMap = RingHom.id X.Raw := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _

@[simp] lemma comp_rawMap : (f ≫ g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _

lemma id_mapOs' (x : X) : (𝟙 X : X ⟶ X).mapOs' x x rfl = RingHom.id (X.Os x) :=
  id_mapOs x

lemma comp_mapOs' (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (f ≫ g).mapOs' x z ((congrArg g h).trans i) =
      (f.mapOs' x y h).comp (g.mapOs' y z i) := by
  subst y z; exact f.comp_mapOs g x

end Hom

variable (X)

lemma germOs_res {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s

lemma exists_germOs_eq {x : X} (a : X.Os x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)), X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a

lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t := dif_pos hx

lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ X.rawOf_apply t hy⟩

lemma germOs_ext {U : X.Opens} {s t : Γ(X, U)}
    (h : ∀ y hy, X.germOs U y hy s = X.germOs U y hy t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h

lemma exists_regAt {x : X} (a : X.Os x) : ∃ s : X.Raw, X.RegAt x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.exists_germOs_eq a
  exact ⟨_, X.regOn_rawOf U t x hx, X.rawOf_apply t hx⟩

variable {X} {x : X} {s t : X.Raw}

lemma RegAt.eventually (h : X.RegAt x s) : ∀ᶠ y in 𝓝 x, X.RegAt y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩

lemma RegAt.exists_mem (h : X.RegAt x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.germOs U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, op⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, op⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩

lemma RegAt.congr (h : X.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) : X.RegAt x t := by
  obtain ⟨U, hx, hU, a, ha⟩ := h.exists_mem e
  exact ⟨U, hx, a, fun y hy ↦ (hU y hy).symm.trans (ha y hy)⟩

lemma RegAt.eventuallyEq (hs : X.RegAt x s) (ht : X.RegAt x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.germOs_res i y hy, ← X.germOs_res j y hy, h']

lemma RegOn.exists_section {U : X.Opens} (h : X.RegOn U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.germOs U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦
    le_iSup V (⟨y,hy⟩ : U) (hx ⟨y,hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let x : U := ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm

def RegOn.sectionOf {U : X.Opens} (h : X.RegOn U s) : Γ(X, U) :=
  h.exists_section.choose

@[simp]
lemma RegOn.germOs_sectionOf {U : X.Opens} (h : X.RegOn U s) (y : X) (hy : y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy

lemma RegAt.map (x : X) {s : Y.Raw} (h : Y.RegAt (f x) s) : X.RegAt x (f.rawMap s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [f.rawMap_apply, ha (f y) hy]
    erw [f.mapOs_germOs]⟩

lemma RegOn.map {U : Set Y} {s : Y.Raw} (h : Y.RegOn U s) :
    X.RegOn (f ⁻¹' U) (f.rawMap s) :=
  fun x hx ↦ (h (f x) hx).map f x

lemma RegOn.mono {U V : Set X} (h : X.RegOn U s) (le : V ⊆ U) : X.RegOn V s :=
  fun y hy ↦ h y (le hy)

lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩

lemma RegAt.exists₂ (hs : X.RegAt x s) (ht : X.RegAt x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.germOs U y hy a) ∧ ∀ y hy, t y = X.germOs U y hy b := by
  obtain ⟨U, hx, h, a, ha⟩ := hs.exists_mem ht.eventually
  have h : X.RegOn U t := h
  exact ⟨U, hx, a, h.sectionOf, ha, fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩

variable {U : Set X}

lemma RegAt.neg (hs : X.RegAt x s) : X.RegAt x (-s) := by
  obtain ⟨U, hx, a, ha⟩ := hs
  exact ⟨U, hx, -a, fun y hy ↦ by rw [Pi.neg_apply, ha y hy, map_neg]⟩

lemma RegOn.neg (hs : X.RegOn U s) : X.RegOn U (-s) := fun y hy ↦ (hs y hy).neg

lemma RegAt.add (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s + t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a + b, fun y hy ↦ by rw [Pi.add_apply, ha y hy, hb y hy, map_add]⟩

lemma RegOn.add (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s + t) :=
  fun y hy ↦ (hs y hy).add (ht y hy)

lemma RegAt.sub (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s - t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a - b, fun y hy ↦ by rw [Pi.sub_apply, ha y hy, hb y hy, map_sub]⟩

lemma RegOn.sub (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s - t) :=
  fun y hy ↦ (hs y hy).sub (ht y hy)

lemma RegAt.mul (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a * b, fun y hy ↦ by rw [Pi.mul_apply, ha y hy, hb y hy, map_mul]⟩

lemma RegOn.mul (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s * t) :=
  fun y hy ↦ (hs y hy).mul (ht y hy)

variable (X)

@[simp] lemma regAt_zero (x : X) : X.RegAt x 0 :=
  ⟨⊤, trivial, 0, fun _ _ ↦ (map_zero _).symm⟩

@[simp] lemma regAt_one (x : X) : X.RegAt x 1 :=
  ⟨⊤, trivial, 1, fun _ _ ↦ (map_one _).symm⟩

@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y

@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y

def regAtSubring (x : X) : Subring X.Raw where
  carrier := {s | X.RegAt x s}
  zero_mem' := X.regAt_zero x
  one_mem' := X.regAt_one x
  add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  neg_mem' := RegAt.neg

def regOnSubring (U : Set X) : Subring X.Raw where
  carrier := {s | X.RegOn U s}
  zero_mem' := X.regOn_zero U
  one_mem' := X.regOn_one U
  add_mem' := RegOn.add
  mul_mem' := RegOn.mul
  neg_mem' := RegOn.neg

variable {X}

lemma mem_regAtSubring : s ∈ X.regAtSubring x ↔ X.RegAt x s := .rfl
lemma mem_regOnSubring : s ∈ X.regOnSubring U ↔ X.RegOn U s := .rfl

lemma RegAt.exists_inv (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∃ t, X.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨t, ht, rfl⟩ := X.exists_regAt a
  exact ⟨t, ht, (h.mul ht).eventuallyEq (X.regAt_one x) ha⟩

lemma RegAt.eventually_isUnit (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨t, _, ht⟩ := h.exists_inv u
  exact ht.mono fun _ e ↦ isUnit_iff_exists_inv.mpr ⟨_, e⟩

lemma RegAt.of_mul (h : X.RegAt x (s * t)) (hs : X.RegAt x s) (u : IsUnit (s x)) :
    X.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv u
  refine (ha.mul h).congr (e.mono fun y hy ↦ ?_)
  change a y * (s y * t y) = _
  rw [← mul_assoc, mul_comm _ (s y), hy, one_mul]

lemma RegAt.units_inv {s : X.Rawˣ} (h : X.RegAt x ↑s) : X.RegAt x ↑(s⁻¹) :=
  RegAt.of_mul (by rw [Units.mul_inv]; apply regAt_one) h
    (s.isUnit.map (Pi.evalRingHom X.Os x))

lemma RegOn.units_inv {s : X.Rawˣ} (h : X.RegOn U ↑s) : X.RegOn U ↑(s⁻¹) :=
  fun y hy ↦ (h y hy).units_inv

end AlgebraicGeometry.Scheme
end
end

/- Geo.Ideal.Defs -/
section
/-! # Ideal sheaves, stalks and effective Cartier divisors
Definitions complementing Mathlib's `IdealSheafData`.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme

open scoped nonZeroDivisors

universe u

namespace IdealSheafData

variable {X : Scheme.{u}}

/-- The stalk of a quasi-coherent ideal. -/
def stalk (I : X.IdealSheafData) (x : X) : Ideal (X.Os x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.germOs U x hx)

/-- Ideal of finite type. -/
def FG (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

/-- Condition that this ideal defines an effective Cartier divisor. -/
structure IsCartier (I : X.IdealSheafData) : Prop where
  fg : I.FG
  exists_stalk (x : X) : ∃ a ∈ (X.Os x)⁰, I.stalk x = Ideal.span {a}

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end

/- Geo.Ideal.Basic -/
section
/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

namespace IdealSheafData

lemma exists_affine_nhds {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, p y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, h⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp h
  exact ⟨⟨U, hU⟩, hx, fun _ hy ↦ h hy⟩

lemma exists_mem_affine (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hx, -⟩ := exists_affine_nhds (x := x) (eventually_true _)
  exact ⟨U, hx⟩

section affineAux

lemma map_germOs_res {U V : X.Opens} (i : V ⟶ U) (J : Ideal Γ(X, U))
    (x : X) (hx : x ∈ V) :
    (J.map (X.presheaf.map i.op).hom).map (X.germOs V x hx) =
      J.map (X.germOs U x (i.le hx)) := by
  rw [Ideal.map_map, RingHom.ext (f := RingHom.comp _ _) (X.germOs_res i x hx)]

lemma ideal_ext {U : X.Opens} (hU : IsAffineOpen U) {J K : Ideal Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      J.map (X.germOs U x hx) = K.map (X.germOs U x hx)) : J = K :=
  hU.ideal_ext_iff.mpr h

lemma mem_ideal_of_germs {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    {s : Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      X.germOs U x hx s ∈ J.map (X.germOs U x hx)) : s ∈ J :=
  hU.mem_ideal_iff.mpr h

private lemma isLocalization_germ {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI := (X.germOs U x hx).toAlgebra
    IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.Os x) :=
  hU.isLocalization_stalk ⟨x,hx⟩

end affineAux

section stalk

variable (I J : X.IdealSheafData) {U : X.affineOpens} {x : X}

@[simp]
lemma map_germOs_ideal (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    (I.ideal U).map (X.germOs U x hx) = I.stalk x := by
  unfold stalk
  refine le_antisymm (le_iSup₂_of_le U hx le_rfl)
    (iSup₂_le fun V hx' ↦ ?_)
  obtain ⟨W, hx'', h⟩ := exists_affine_nhds
    ((U.1.isOpen.eventually_mem hx).and (V.1.isOpen.eventually_mem hx'))
  have i : W ≤ U := fun y hy ↦ (h y hy).1
  have j : W ≤ V := fun y hy ↦ (h y hy).2
  rw [← map_germOs_res (homOfLE i) _ x hx'', ← map_germOs_res (homOfLE j) _ x hx'']
  erw [I.map_ideal i, I.map_ideal j]

lemma mem_ideal_iff {s : Γ(X, U)} :
    s ∈ I.ideal U ↔ ∀ (x : X) (hx : x ∈ U.1), X.germOs U x hx s ∈ I.stalk x := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ mem_ideal_of_germs U.2 fun x hx ↦ ?_⟩
  · rw [← I.map_germOs_ideal U x hx]
    exact Ideal.mem_map_of_mem _ hs
  · rw [I.map_germOs_ideal]
    exact h x hx

lemma germOs_mem_stalk {s : Γ(X, U)} (hs : s ∈ I.ideal U) (x : X) (hx : x ∈ U.1) :
    X.germOs U x hx s ∈ I.stalk x :=
  I.mem_ideal_iff.mp hs x hx

lemma ideal_le_iff :
    I.ideal U ≤ J.ideal U ↔ ∀ x ∈ U.1, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y hy
    rw [← I.map_germOs_ideal U y hy, ← J.map_germOs_ideal U y hy]
    exact Ideal.map_mono h
  · intro h s hs
    exact J.mem_ideal_iff.mpr fun y hy ↦ h y hy (I.germOs_mem_stalk hs y hy)

lemma ideal_eq_iff :
    I.ideal U = J.ideal U ↔ ∀ x ∈ U.1, I.stalk x = J.stalk x := by
  simp only [le_antisymm_iff, ideal_le_iff, forall_and]

lemma le_iff_stalk : I ≤ J ↔ ∀ x, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y
    obtain ⟨V, hy⟩ := exists_mem_affine y
    exact (I.ideal_le_iff J).mp (h V) y hy
  · intro h V
    exact (I.ideal_le_iff J).mpr fun y _ ↦ h y

lemma stalk_mono : Monotone (stalk (X := X)) := fun _ _ h ↦ (le_iff_stalk _ _).mp h

lemma ext_stalk {I J : X.IdealSheafData} (h : ∀ x, I.stalk x = J.stalk x) : I = J :=
  le_antisymm ((le_iff_stalk _ _).mpr fun x ↦ (h x).le)
    ((le_iff_stalk _ _).mpr fun x ↦ (h x).ge)

lemma mem_support_iff_stalk_le :
    x ∈ I.support ↔ I.stalk x ≤ IsLocalRing.maximalIdeal _ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  rw [mem_support_iff_of_mem hx, mem_zeroLocus_iff,
    ← I.map_germOs_ideal V x hx, Ideal.map_le_iff_le_comap]
  exact ⟨fun h s hs ↦ mt (X.mem_basicOpen s x hx).mpr (h s hs),
    fun h s hs ↦ mt (X.mem_basicOpen s x hx).mp (h hs)⟩

lemma mem_support_iff_stalk_ne_top :
    x ∈ I.support ↔ I.stalk x ≠ ⊤ :=
  I.mem_support_iff_stalk_le.trans ⟨fun h ↦ ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top h, IsLocalRing.le_maximalIdeal⟩

variable (x)

@[simp] lemma stalk_top : stalk ⊤ x = ⊤ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_top _

@[simp] lemma stalk_bot : stalk ⊥ x = ⊥ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_bot

@[simp] lemma stalk_sup : stalk (I ⊔ J) x = I.stalk x ⊔ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_sup ..

@[simp] lemma stalk_mul : stalk (I * J) x = I.stalk x * J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_mul ..

@[simp] lemma stalk_pow (n : ℕ) : stalk (I ^ n) x = I.stalk x ^ n := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_pow ..

@[simp] lemma stalk_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) :
    stalk (∏ i ∈ s, I i) x = ∏ i ∈ s, (I i).stalk x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.prod_insert h, stalk_mul, ih]

@[simp] lemma stalk_iSup {ι : Sort*} (I : ι → X.IdealSheafData) :
    stalk (⨆ i, I i) x = ⨆ i, (I i).stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx, IdealSheafData.gci.gc.l_iSup,
    iSup_apply, Ideal.map_iSup]

@[simp] lemma stalk_inf :
    (I ⊓ J).stalk x = I.stalk x ⊓ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_inf (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V) (J.ideal V)

@[simp] lemma stalk_radical :
    I.radical.stalk x = (I.stalk x).radical := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_radical (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V)

end stalk

/-- An arbitrary family of ideals of stalks. -/
abbrev IdealFamily (X : Scheme.{u}) := (x : X) → Ideal (X.Os x)

section QC

variable {x : X} {I I' : IdealFamily X} {U V : X.Opens}

/-- A family of ideals is generated on `U` by sections of `J`. -/
def Represents (I : IdealFamily X) {U : X.Opens} (J : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), J.map (X.germOs U x hx) = I x

/-- A family of ideals is quasi-coherent at `x`. -/
def QCAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (J : Ideal Γ(X, U)), Represents I J

lemma represents_ideal (K : X.IdealSheafData) (U : X.affineOpens) :
    Represents K.stalk (K.ideal U) :=
  K.map_germOs_ideal U

lemma qcAt_stalk (K : X.IdealSheafData) (x : X) : QCAt x K.stalk := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  exact ⟨V, hx, _, K.represents_ideal V⟩

lemma Represents.res {J : Ideal Γ(X, U)} (h : Represents I J)
    (i : V ⟶ U) :
    Represents I (J.map (X.presheaf.map i.op).hom) :=
  fun y hy ↦ (map_germOs_res i J y hy).trans (h y (i.le hy))

lemma QCAt.eventually (h : QCAt x I) : ∀ᶠ y in 𝓝 x, QCAt y I := by
  obtain ⟨W,hx,J,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,J,h⟩

lemma QCAt.exists_affine_nhds (h : QCAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (J : Ideal Γ(X, U)), Represents I J := by
  obtain ⟨W,hx,J,h⟩ := h
  obtain ⟨U,hx,hU⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨U,hx,fun y hy ↦ (hU y hy).2,_, h.res (homOfLE fun y hy ↦ (hU y hy).1)⟩

lemma QCAt.congr (h : QCAt x I) (e : ∀ᶠ y in 𝓝 x, I y = I' y) : QCAt x I' := by
  obtain ⟨W,hx,e,J,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,J, fun y hy ↦ (h y hy).trans (e y hy)⟩

private def persist (I : IdealFamily X) (x : X) : Ideal (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, s y ∈ I y}
  zero_mem' := ⟨_, X.regAt_zero x, rfl, .of_forall fun y ↦ (I y).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl,h₁⟩ ⟨t,ht,rfl,h₂⟩
    exact ⟨_, hs.add ht, rfl, (h₁.and h₂).mono fun y hy ↦ (I y).add_mem hy.1 hy.2⟩
  smul_mem' := by
    rintro b _ ⟨t,ht,rfl,h₂⟩
    obtain ⟨s,hs,rfl⟩ := X.exists_regAt b
    exact ⟨_, hs.mul ht, rfl, h₂.mono fun y hy ↦ (I y).mul_mem_left (s y) hy⟩

private lemma le_persist (h : QCAt x I) : I x ≤ persist I x := by
  obtain ⟨W,hx,J,h⟩ := h
  rw [← h x hx, Ideal.map_le_iff_le_comap]
  intro t ht
  refine ⟨_, X.regOn_rawOf W t x hx, X.rawOf_apply t hx, ?_⟩
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [X.rawOf_apply t hy, ← h y hy]
  exact Ideal.mem_map_of_mem _ ht

lemma QCAt.eventually_mem (h : QCAt x I) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I x) : ∀ᶠ y in 𝓝 x, s y ∈ I y := by
  obtain ⟨t,ht,e,h⟩ := le_persist h hx
  filter_upwards [ht.eventuallyEq hs e, h] with y e hy
  rwa [← e]

lemma eventually_mem_stalk (I : X.IdealSheafData) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I.stalk x) : ∀ᶠ y in 𝓝 x, s y ∈ I.stalk y :=
  (I.qcAt_stalk x).eventually_mem hs hx

lemma QCAt.eventually_top (h : QCAt x I) (hx : I x = ⊤) :
    ∀ᶠ y in 𝓝 x, I y = ⊤ :=
  (h.eventually_mem (X.regAt_one x) (hx.ge Submodule.mem_top)).mono
    fun _ hy ↦ (Ideal.eq_top_iff_one _).mpr hy

lemma Represents.comap {J : Ideal Γ(X, U)} (h : Represents I J) (f : Y ⟶ X) :
    Represents (fun y ↦ (I (f y)).map (f.mapOs y)) (J.map (f.app U).hom) := by
  intro y hy
  dsimp only
  rw [← h (f y) hy, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : Γ(X, U) →+* Y.Os y ↦ J.map φ) (RingHom.ext fun t ↦ ?_)
  exact (f.mapOs_germOs U y hy t).symm

lemma QCAt.comap (f : Y ⟶ X) (y : Y) (h : QCAt (f y) I) :
    QCAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,J,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,h.comap f⟩

lemma compact_directed {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {ι : Type*} [Nonempty ι] (p : ι → Z → Prop)
    (hd : Directed (· ≤ ·) p) (cov : ∀ z ∈ s, ∃ i, ∀ᶠ y in 𝓝 z, p i y) :
    ∃ i, ∀ z ∈ s, p i z := by
  obtain ⟨i,hi⟩ := hs.elim_directed_cover (fun i ↦ interior {z | p i z})
    (fun _ ↦ isOpen_interior) (by
      intro z hz
      obtain ⟨i,h⟩ := cov z hz
      exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr h⟩)
    (fun i j ↦ by
      obtain ⟨k,h₁,h₂⟩ := hd i j
      exact ⟨k,interior_mono (fun z ↦ h₁ z), interior_mono (fun z ↦ h₂ z)⟩)
  exact ⟨i,fun _ hz ↦ interior_subset (hi hz)⟩

/-- Ideal defined by requiring membership in a family of ideals at every stalk in an open. -/
def sections (I : IdealFamily X) (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ (x : X) (hx : x ∈ U), (I x).comap (X.germOs U x hx)

lemma mem_sections {s : Γ(X, U)} :
    s ∈ sections I U ↔ ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ I x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

lemma Represents.sections_eq (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) : sections I U = J := by
  refine le_antisymm (fun s hs ↦ mem_ideal_of_germs hU fun y hy ↦ ?_)
    (fun s hs ↦ mem_sections.mpr fun y hy ↦ ?_)
  · rw [h y hy]
    exact mem_sections.mp hs y hy
  · rw [← h y hy]
    exact Ideal.mem_map_of_mem _ hs

private lemma Represents.exists_power (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let i := homOfLE (X.basicOpen_le f)
  have hm : X.presheaf.map i.op s ∈ J.map (X.presheaf.map i.op).hom := by
    rw [← (h.res i).sections_eq (hU.basicOpen f)]
    refine mem_sections.mpr fun y hy ↦ ?_
    rw [X.germOs_res i y hy]
    exact hs y _ ((X.mem_basicOpen f y _).mp hy)
  have := hU.isLocalization_basicOpen f
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (.powers f) Γ(X, X.basicOpen f) J s).mp hm
  rw [h.sections_eq hU]
  exact ⟨n,hn⟩

lemma exists_power_mem_sections (hc : IsCompact (U : Set X)) (h : ∀ x ∈ U, QCAt x I)
    (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let p (n : ℕ) (x : X) := ∀ hx : x ∈ U, X.germOs U x hx (f ^ n * s) ∈ I x
  suffices ∃ n, ∀ x ∈ U, p n x by
    obtain ⟨n,hn⟩ := this
    exact ⟨n, mem_sections.mpr fun x hx ↦ hn x hx hx⟩
  refine compact_directed hc p (Monotone.directed_le ?_) ?_
  · intro m n hm y hy hy'
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, map_mul]
    exact (I y).mul_mem_left _ (hy hy')
  · intro y hy
    obtain ⟨W,hy,r,J,hJ⟩ := (h y hy).exists_affine_nhds (U.isOpen.eventually_mem hy)
    let i : W.1 ⟶ U := homOfLE fun z ↦ r z
    obtain ⟨n,hn⟩ := hJ.exists_power W.2 (X.presheaf.map i.op s) (X.presheaf.map i.op f)
      (fun z hz ↦ by
        rw [X.germOs_res i z hz, X.germOs_res i z hz]
        exact hs z _)
    refine ⟨n, (W.1.isOpen.eventually_mem hy).mono fun z hz _ ↦ ?_⟩
    rw [← X.germOs_res i z hz, map_mul, map_pow]
    exact mem_sections.mp hn z hz

lemma germ_fraction (hU : IsAffineOpen U) (hx : x ∈ U) (a : X.Os x) :
    ∃ (b : X.Os x) (s : Γ(X, U)), IsUnit b ∧ b * a = X.germOs U x hx s := by
  let := (X.germOs U x hx).toAlgebra
  have := isLocalization_germ hU x hx
  obtain ⟨⟨s,t⟩,h⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl a
  exact ⟨_, s, IsLocalization.map_units _ t, (mul_comm ..).trans h⟩

lemma represents_sections (hU : IsAffineOpen U) (h : ∀ x ∈ U, QCAt x I) :
    Represents I (sections I U) := by
  intro x hx
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hs ↦ mem_sections.mp hs x hx) ?_
  intro a ha
  obtain ⟨b,s,hb,e⟩ := germ_fraction hU hx a
  rw [← Ideal.unit_mul_mem_iff_mem _ hb, e] at ha ⊢
  have he := (h x hx).eventually_mem (X.regOn_rawOf U s x hx)
    (by rwa [X.rawOf_apply s hx])
  obtain ⟨W,hx',hW⟩ := exists_affine_nhds he
  obtain ⟨f,hf,hxf⟩ := hU.exists_basicOpen_le (V := W.1) ⟨x,hx'⟩ hx
  obtain ⟨n,hn⟩ := exists_power_mem_sections hU.isCompact h s f
    (fun y hy hu ↦ by
      rw [← X.rawOf_apply s hy]
      exact hW y (hf ((X.mem_basicOpen f y hy).mpr hu)))
  have hu : IsUnit (X.germOs U x hx f) := (X.mem_basicOpen f x hx).mp hxf
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow n), ← map_pow, ← map_mul]
  exact Ideal.mem_map_of_mem _ hn

/-- Construct a quasi-coherent ideal from stalks that are locally generated by sections. -/
def ofStalk (I : IdealFamily X) (h : ∀ x, QCAt x I) : X.IdealSheafData where
  ideal W := sections I W
  map_ideal_basicOpen W f :=
    (((represents_sections W.2 (fun y _ ↦ h y)).res
      (homOfLE (X.basicOpen_le f))).sections_eq (W.2.basicOpen f)).symm

lemma ofStalk_ideal (h : ∀ x, QCAt x I) (W : X.affineOpens) :
    (ofStalk I h).ideal W = sections I W := rfl

@[simp] lemma stalk_ofStalk (h : ∀ x, QCAt x I) : (ofStalk I h).stalk = I := by
  funext y
  obtain ⟨W, hy⟩ := exists_mem_affine y
  rw [← map_germOs_ideal _ W y hy, ofStalk_ideal]
  exact represents_sections W.2 (fun z _ ↦ h z) y hy

@[simp] lemma sections_stalk (I : X.IdealSheafData) (W : X.affineOpens) :
    sections I.stalk W = I.ideal W :=
  (I.represents_ideal W).sections_eq W.2

end QC

end IdealSheafData

open IdealSheafData

namespace Hom

variable (f : X ⟶ Y)

private lemma mem_ker_app_iff (U : Y.Opens) (t : Γ(Y, U)) :
    t ∈ RingHom.ker (f.app U).hom ↔
      ∀ (x : X) (hx : f x ∈ U), Y.germOs U (f x) hx t ∈ RingHom.ker (f.mapOs x) := by
  constructor
  · intro h x hx
    have h : f.app U t = 0 := RingHom.mem_ker.mp h
    rw [RingHom.mem_ker, f.mapOs_germOs, h, map_zero]
  · intro h
    apply RingHom.mem_ker.mpr
    change f.app U t = 0
    refine X.germOs_ext fun x hx ↦ ?_
    rw [map_zero, ← f.mapOs_germOs U x hx]
    exact RingHom.mem_ker.mp (h x hx)

lemma stalk_ker_le (x : X) : f.ker.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  obtain ⟨U,hx⟩ := exists_mem_affine (f x)
  rw [← f.ker.map_germOs_ideal U _ hx, Ideal.map_le_iff_le_comap]
  intro t ht
  exact (f.mem_ker_app_iff U t).mp (f.ideal_ker_le U ht) x hx

lemma le_ker_iff_stalk (I : Y.IdealSheafData) :
    I ≤ f.ker ↔ ∀ x, I.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  refine ⟨fun h x ↦ (stalk_mono h _).trans (f.stalk_ker_le x), fun h ↦ ?_⟩
  exact le_ofIdeals_iff.mpr fun U t ht ↦ (f.mem_ker_app_iff U t).mpr fun x hx ↦
    h x (I.germOs_mem_stalk ht _ hx)

lemma mem_stalk_ker_iff [QuasiCompact f] {y : Y} {s : Y.Raw}
    (hs : Y.RegAt y s) :
    s y ∈ f.ker.stalk y ↔ ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x = 0 := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ f.ker.stalk z}, f.ker.eventually_mem_stalk hs h,
      fun x hx ↦ RingHom.mem_ker.mp (f.stalk_ker_le x hx)⟩
  · rintro ⟨V,hV,h⟩
    obtain ⟨U,hy,hU⟩ := exists_affine_nhds ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hs.eventually)
    have hreg : Y.RegOn U s := fun z hz ↦ (hU z hz).2
    obtain ⟨t,ht⟩ := hreg.exists_section
    rw [← ht y hy]
    refine f.ker.germOs_mem_stalk (U := U) ?_ y hy
    rw [ker_apply, f.mem_ker_app_iff]
    intro x hx
    rw [ht _ hx]
    exact RingHom.mem_ker.mpr (@h x (hU _ hx).1)

lemma stalk_ker_of_isInducing [QuasiCompact f] (hf : IsInducing f) (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) := by
  refine le_antisymm (f.stalk_ker_le x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [f.mem_stalk_ker_iff hs, ← hf.nhds_eq_comap]
  exact (hs.map f x).eventuallyEq (X.regAt_zero x) (RingHom.mem_ker.mp ha)

lemma stalk_ker [IsClosedImmersion f] (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) :=
  f.stalk_ker_of_isInducing f.isClosedEmbedding.isInducing x

lemma stalk_ker' [IsClosedImmersion f] (x : X) (y : Y) (h : f x = y) :
    f.ker.stalk y = RingHom.ker (f.mapOs' x y h) := by
  subst y; exact f.stalk_ker x

end Hom

namespace IdealSheafData

lemma ker_mapOs_subschemeι (I : X.IdealSheafData) (x : I.subscheme) :
    RingHom.ker (I.subschemeι.mapOs x) = I.stalk (I.subschemeι x) := by
  rw [← I.subschemeι.stalk_ker, ker_subschemeι]

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_le_iff_stalk (J : X.IdealSheafData) :
    I.comap f ≤ J ↔ ∀ x, (I.stalk (f x)).map (f.mapOs x) ≤ J.stalk x := by
  rw [← le_map_iff_comap_le, map, Hom.le_ker_iff_stalk]
  have e (y : J.subscheme) :
      I.stalk ((J.subschemeι ≫ f) y) ≤ RingHom.ker ((J.subschemeι ≫ f).mapOs y) ↔
      (I.stalk (f (J.subschemeι y))).map (f.mapOs (J.subschemeι y)) ≤
        J.stalk (J.subschemeι y) := by
    rw [Ideal.map_le_iff_le_comap, ← ker_mapOs_subschemeι, RingHom.comap_ker, Hom.comp_mapOs]
    rfl
  refine ⟨fun h x ↦ ?_, fun h y ↦ (e y).mpr (h _)⟩
  by_cases hx : J.stalk x = ⊤
  · exact le_top.trans hx.ge
  obtain ⟨y,rfl⟩ := J.range_subschemeι.ge (J.mem_support_iff_stalk_ne_top.mpr hx)
  exact (e y).mp (h y)

@[simp] lemma stalk_comap (x : X) :
    (I.comap f).stalk x = (I.stalk (f x)).map (f.mapOs x) := by
  refine le_antisymm ?_ ((I.comap_le_iff_stalk f _).mp le_rfl x)
  have h y := (I.qcAt_stalk _).comap f y
  have hle : I.comap f ≤ ofStalk _ h :=
    (I.comap_le_iff_stalk f _).mpr fun y ↦ by rw [stalk_ofStalk]
  have := stalk_mono hle x
  rw [stalk_ofStalk] at this
  exact this

lemma stalk_comap' (x : X) (y : Y) (h : f x = y) :
    (I.comap f).stalk x = (I.stalk y).map (f.mapOs' x y h) := by
  subst y; exact I.stalk_comap f x

lemma comap_eq_bot_iff : I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot]

@[simp] lemma comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f :=
  ext_stalk fun _ ↦ by simp [Ideal.map_mul]

@[simp] lemma comap_pow (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n :=
  ext_stalk fun _ ↦ by simp [Ideal.map_pow]

@[simp] lemma comap_prod {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comap_top]
  | @insert i s h ih => simp only [Finset.prod_insert h, comap_mul, ih]

lemma ideal_comap (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ((I.represents_ideal U).comap f).res (homOfLE e)
  rw [Ideal.map_map] at h
  refine ideal_ext V.2 fun x hx ↦ ?_
  rw [map_germOs_ideal, stalk_comap]
  exact (h x hx).symm

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end

/- Geo.Ideal.FG -/
section
/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

/-- A family of ideals is quasi-coherent of finite type at `x`. -/
def FGAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (K : Ideal Γ(X, U)), K.FG ∧ Represents I K

lemma FGAt.qcAt (h : FGAt x I) : QCAt x I := by
  obtain ⟨W,hx,K,-,h⟩ := h
  exact ⟨W,hx,K,h⟩

lemma FGAt.fg (h : FGAt x I) : (I x).FG := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  rw [← h x hx]
  exact Ideal.FG.map hK _

lemma FGAt.eventually (h : FGAt x I) : ∀ᶠ y in 𝓝 x, FGAt y I := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,K,hK,h⟩

lemma FGAt.exists_affine_nhds (h : FGAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (K : Ideal Γ(X, U)), K.FG ∧ Represents I K := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨V,hx,fun y hy ↦ (hV y hy).2, _, Ideal.FG.map hK _,
    h.res (homOfLE fun y hy ↦ (hV y hy).1)⟩

lemma FGAt.congr (h : FGAt x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : FGAt x J := by
  obtain ⟨W,hx,e,K,hK,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,K,hK, fun y hy ↦ (h y hy).trans (e y hy)⟩

lemma FGAt.exists_span (h : FGAt x I) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, X.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, I y = Ideal.span (Set.range fun i ↦ s i y) := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨n,t,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  refine ⟨n,fun i ↦ X.rawOf W (t i),fun i ↦ X.regOn_rawOf W (t i) x hx,?_⟩
  change Ideal.span _ = K at e
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  simp only [X.rawOf_apply _ hy, ← h y hy, ← e, Ideal.map_span, ← Set.range_comp,
    Function.comp_def]

lemma fgAt_span {ι : Sort*} [Finite ι] {s : ι → X.Raw} (h : ∀ i, X.RegAt x (s i)) :
    FGAt x (fun y ↦ Ideal.span (Set.range fun i ↦ s i y)) := by
  obtain ⟨W,hx,hW⟩ := exists_affine_nhds (eventually_all.mpr fun i ↦ (h i).eventually)
  have hreg i : X.RegOn W (s i) := fun y hy ↦ hW y hy i
  refine ⟨W,hx, Ideal.span (Set.range fun i ↦ (hreg i).sectionOf),
    Submodule.fg_span (Set.finite_range _), fun y hy ↦ ?_⟩
  simp only [Ideal.map_span, ← Set.range_comp, Function.comp_def, RegOn.germOs_sectionOf]

lemma fgAt_span_singleton {s : X.Raw} (h : X.RegAt x s) :
    FGAt x (fun y ↦ Ideal.span {s y}) := by
  simpa only [Set.range_const] using
    (fgAt_span (s := fun _ : Unit ↦ s) fun _ ↦ h)

lemma FGAt.eventually_le (h : FGAt x I) (h' : QCAt x J) (hle : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y := by
  obtain ⟨n,s,hs,e⟩ := h.exists_span
  rw [e.self_of_nhds, Ideal.span_le] at hle
  filter_upwards [e, eventually_all.mpr fun i ↦ h'.eventually_mem (hs i) (hle ⟨i,rfl⟩)]
    with y he hy
  rw [he, Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hy i

lemma FGAt.eventually_eq (h : FGAt x I) (h' : FGAt x J) (he : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  ((h.eventually_le h'.qcAt he.le).and (h'.eventually_le h.qcAt he.ge)).mono
    fun _ hy ↦ le_antisymm hy.1 hy.2

lemma FGAt.comap (f : Y ⟶ X) (y : Y) (h : FGAt (f y) I) :
    FGAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,K,hK,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,Ideal.FG.map hK _,h.comap f⟩

lemma QCAt.fgAt [IsLocallyNoetherian X] (h : QCAt x I) : FGAt x I := by
  obtain ⟨W,hx,-,K,h⟩ := h.exists_affine_nhds (eventually_true _)
  have := IsLocallyNoetherian.component_noetherian W
  exact ⟨W,hx,K, IsNoetherian.noetherian _, h⟩

lemma FGAt.exists₂ (h : FGAt x I) (h' : FGAt x J) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (K L : Ideal Γ(X, U)),
      K.FG ∧ Represents I K ∧ L.FG ∧ Represents J L := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV,L,hL,h'⟩ := h'.exists_affine_nhds (W.isOpen.eventually_mem hx)
  exact ⟨V,hx,_,L, Ideal.FG.map hK _, h.res (homOfLE fun y ↦ hV y), hL,h'⟩

lemma fgAt_top (x : X) : FGAt x (fun _ ↦ ⊤) :=
  ⟨⊤, trivial, ⊤, Ideal.fg_top _, fun _ _ ↦ Ideal.map_top _⟩

lemma fgAt_bot (x : X) : FGAt x (fun _ ↦ ⊥) :=
  ⟨⊤, trivial, ⊥, Submodule.fg_bot, fun _ _ ↦ Ideal.map_bot⟩

lemma FGAt.sup (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y ⊔ J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K ⊔ L,Submodule.FG.sup hK hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_sup, h y hy, h' y hy]

lemma FGAt.mul (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y * J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K * L,hK.mul hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_mul, h y hy, h' y hy]

lemma FGAt.pow (h : FGAt x I) (n : ℕ) : FGAt x (fun y ↦ I y ^ n) := by
  induction n with
  | zero => simpa using fgAt_top x
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end FGAt

lemma exists_fg_subideal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (K : Ideal R) (h : (K.map φ).FG) :
    ∃ L : Ideal R, L ≤ K ∧ L.FG ∧ K.map φ ≤ L.map φ := by
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S)
    (φ '' (K : Set R))).mp h
  change K.map φ = Ideal.span (s : Set S) at e
  choose a ha hφ using fun i : s => hs i.2
  refine ⟨Ideal.span (Set.range a), Ideal.span_le.mpr ?_,
    Submodule.fg_span (Set.finite_range _), ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ha i
  · rw [e, Ideal.map_span]
    exact Ideal.span_mono fun x hx ↦ ⟨_, ⟨⟨x,hx⟩,rfl⟩, hφ ⟨x,hx⟩⟩

lemma Represents.fg {I : IdealFamily X} (hU : IsAffineOpen U) {K : Ideal Γ(X, U)}
    (h : Represents I K) (hfg : ∀ x ∈ U, FGAt x I) :
    K.FG := by
  classical
  let T := {L : Ideal Γ(X, U) // L ≤ K ∧ L.FG}
  have : Nonempty T := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  let p (L : T) (x : X) := ∀ hx : x ∈ U, I x ≤ L.1.map (X.germOs U x hx)
  have hd : Directed (· ≤ ·) p := by
    have hm (L M : T) (hle : L.1 ≤ M.1) : p L ≤ p M :=
      fun _ h hx ↦ (h hx).trans (Ideal.map_mono hle)
    intro L M
    exact ⟨⟨_,sup_le L.2.1 M.2.1, Submodule.FG.sup L.2.2 M.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩
  have cov (x : X) (hx : x ∈ U) : ∃ L, ∀ᶠ y in 𝓝 x, p L y := by
    obtain ⟨L,hL,hf,e⟩ := exists_fg_subideal (X.germOs U x hx) K
      (by rw [h x hx]; exact (hfg x hx).fg)
    let J y := if hy : y ∈ U then L.map (X.germOs U y hy) else ⊥
    have hJ : QCAt x J := ⟨U,hx,L,fun y hy ↦ by simp [J,hy]⟩
    rw [h x hx] at e
    refine ⟨⟨L,hL,hf⟩, ((hfg x hx).eventually_le hJ (by simpa [J,hx])).mono fun y hy hys ↦ ?_⟩
    simpa [J,hys] using hy
  obtain ⟨L,hL⟩ := compact_directed hU.isCompact p hd cov
  have e : K = L.1 :=
    ideal_ext hU fun x hx ↦ le_antisymm
      ((h x hx).le.trans (hL x hx hx)) (Ideal.map_mono L.2.1)
  rw [e]
  exact L.2.2

section FG

variable {I J : X.IdealSheafData}

lemma FG.fgAt (h : I.FG) (x : X) : FGAt x I.stalk := by
  obtain ⟨W,hx⟩ := exists_mem_affine x
  exact ⟨W,hx,_,h W,I.represents_ideal W⟩

lemma fg_iff : I.FG ↔ ∀ x, FGAt x I.stalk :=
  ⟨FG.fgAt, fun h W ↦ (I.represents_ideal W).fg W.2 fun x _ ↦ h x⟩

lemma fg (I : X.IdealSheafData) [IsLocallyNoetherian X] : I.FG :=
  fg_iff.mpr fun x ↦ (I.qcAt_stalk x).fgAt

lemma FG.fg_stalk (h : I.FG) (x : X) : (I.stalk x).FG :=
  (h.fgAt x).fg

lemma FG.eventually_stalk_le (h : I.FG) (hle : I.stalk x ≤ J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y ≤ J.stalk y :=
  (h.fgAt x).eventually_le (J.qcAt_stalk x) hle

lemma FG.eventually_stalk_eq (h : I.FG) (h' : J.FG) (e : I.stalk x = J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y = J.stalk y :=
  (h.fgAt x).eventually_eq (h'.fgAt x) e

lemma FG.comap (h : I.FG) (f : Y ⟶ X) : (I.comap f).FG :=
  fg_iff.mpr fun y ↦ ((h.fgAt _).comap f y).congr (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)

lemma fg_top : (⊤ : X.IdealSheafData).FG := fun _ ↦ Ideal.fg_top _

lemma fg_bot : (⊥ : X.IdealSheafData).FG := fun _ ↦ Submodule.fg_bot

lemma FG.sup (h : I.FG) (h' : J.FG) : (I ⊔ J).FG :=
  fun U ↦ Submodule.FG.sup (h U) (h' U)

lemma FG.mul (h : I.FG) (h' : J.FG) : (I * J).FG :=
  fun U ↦ (h U).mul (h' U)

lemma FG.pow (h : I.FG) (n : ℕ) : (I ^ n).FG := by
  induction n with
  | zero => rw [pow_zero]; exact fg_top
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma fg_ideal_iff (W : X.affineOpens) :
    (I.ideal W).FG ↔ ∀ x ∈ W.1, FGAt x I.stalk :=
  ⟨fun h _ hx ↦ ⟨W,hx,_,h,I.represents_ideal W⟩,
    (I.represents_ideal W).fg W.2⟩

lemma fg_iff_of_isAffine [IsAffine X] :
    I.FG ↔ (I.ideal ⟨⊤, isAffineOpen_top _⟩).FG :=
  ⟨fun h ↦ h _, fun h ↦ fg_iff.mpr fun x ↦ (fg_ideal_iff _).mp h x trivial⟩

lemma fgAt_comap_iff (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    FGAt y (I.comap f).stalk ↔ FGAt (f y) I.stalk := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comap f y).congr
    (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)⟩
  obtain ⟨W,hy,hW⟩ := exists_affine_nhds h.eventually
  let V : X.affineOpens := ⟨f ''ᵁ W.1, W.2.image_of_isOpenImmersion f⟩
  refine (fg_ideal_iff V).mp ?_ (f y) ⟨y,hy,rfl⟩
  have h' := (fg_ideal_iff W).mpr hW
  rw [ideal_comap_of_isOpenImmersion] at h'
  rw [← Ideal.map_comap_of_surjective (f.appIso W).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso W).inv).2 (I.ideal V)]
  exact Ideal.FG.map h' _

end FG

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A principal ideal defined by a nonzerodivisor. -/
def PrincipalCartier (I : Ideal R) : Prop :=
  ∃ a ∈ R⁰, I = Ideal.span {a}

namespace PrincipalCartier
variable {I J : Ideal R}

lemma of_le_span (h : PrincipalCartier I) {a : R} (hle : I ≤ Ideal.span {a}) : a ∈ R⁰ := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  exact (mul_mem_nonZeroDivisors.mp hb).1

lemma top : PrincipalCartier (⊤ : Ideal R) :=
  ⟨1, one_mem _, Ideal.span_singleton_one.symm⟩

lemma mul (h : PrincipalCartier I) (h' : PrincipalCartier J) : PrincipalCartier (I * J) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_, mul_mem ha hb, Ideal.span_singleton_mul_span_singleton _ _⟩

lemma pow (h : PrincipalCartier I) (n : ℕ) : PrincipalCartier (I ^ n) := by
  induction n with
  | zero => simpa using top (R := R)
  | succ n ih => rw [pow_succ]; exact ih.mul h

end PrincipalCartier

lemma nonZeroDivisors_flat (φ : R →+* S) (hφ : φ.Flat) {a : R}
    (ha : a ∈ R⁰) : φ a ∈ S⁰ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h : IsSMulRegular R a := fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).mp
  have h' : IsSMulRegular S (φ a) := IsSMulRegular.of_flat (S := S) h
  rw [mem_nonZeroDivisors_iff_left]
  exact fun _ e ↦ h' (e.trans (mul_zero _).symm)

lemma PrincipalCartier.map {I : Ideal R} (h : PrincipalCartier I) (φ : R →+* S)
    (hφ : φ.Flat) : PrincipalCartier (I.map φ) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨φ a, nonZeroDivisors_flat φ hφ ha, by rw [Ideal.map_span, Set.image_singleton]⟩

lemma PrincipalCartier.of_map {I : Ideal R} (φ : R →+* S) (hφ : Function.Bijective φ)
    (h : PrincipalCartier (I.map φ)) : PrincipalCartier I := by
  let e := RingEquiv.ofBijective φ hφ
  have h' := h.map e.symm.toRingHom (RingHom.Flat.of_bijective e.symm.bijective)
  have he : e.symm.toRingHom.comp φ = RingHom.id _ :=
    RingHom.ext fun x ↦ e.symm_apply_apply x
  rwa [Ideal.map_map, he, Ideal.map_id] at h'

end principal

lemma nonZeroDivisors_of_germOs (s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ (X.Os x)⁰) :
    s ∈ (Γ(X, U))⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  refine X.germOs_ext fun y hy ↦ (mul_cancel_left_mem_nonZeroDivisors (h y hy)).mp ?_
  rw [← map_mul, ← map_mul, ha, mul_zero]

lemma flat_germOs (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.germOs U x hx).Flat := by
  let := (X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.flat _ p.primeCompl

section Cartier

variable {I J : X.IdealSheafData}

lemma IsCartier.principal (h : I.IsCartier) (x : X) : PrincipalCartier (I.stalk x) :=
  h.exists_stalk x

lemma IsCartier.exists_span (h : I.IsCartier) (x : X) :
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰ := by
  obtain ⟨a,-,e⟩ := h.exists_stalk x
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  exact ⟨s,hs, ((h.fg.fgAt x).eventually_eq (fgAt_span_singleton hs) e).mono fun y hy ↦
    ⟨hy,(h.principal y).of_le_span hy.le⟩⟩

lemma isCartier_of_exists_span (h : ∀ x : X,
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰) :
    I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨s,hs,e⟩ := h x
    exact (fgAt_span_singleton hs).congr (e.mono fun _ hy ↦ hy.1.symm)
  · obtain ⟨s,-,e⟩ := h x
    exact ⟨s x,e.self_of_nhds.2,e.self_of_nhds.1⟩

lemma IsCartier.exists_affine_nhds (h : I.IsCartier)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  obtain ⟨s,hs,e⟩ := h.exists_span x
  obtain ⟨W,hx,hW⟩ := IdealSheafData.exists_affine_nhds ((hp.and hs.eventually).and e)
  have hr : X.RegOn W s := fun y hy ↦ (hW y hy).1.2
  obtain ⟨a,ha⟩ := hr.exists_section
  refine ⟨W,hx,fun y hy ↦ (hW y hy).1.1,a, nonZeroDivisors_of_germOs a (fun y hy ↦ ?_),
    ideal_ext W.2 fun y hy ↦ ?_⟩
  · rw [ha]; exact (hW y hy).2.2
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, ha]
    exact (hW y hy).2.1

lemma isCartier_iff : I.IsCartier ↔
    ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  constructor
  · intro h x
    obtain ⟨W,hx,-,a,ha⟩ := h.exists_affine_nhds (x := x) (eventually_true _)
    exact ⟨W,hx,a,ha⟩
  · intro h
    refine isCartier_of_exists_span fun x ↦ ?_
    obtain ⟨W,hx,a,ha,e⟩ := h x
    refine ⟨_, X.regOn_rawOf W a x hx, (W.1.isOpen.eventually_mem hx).mono fun y hy ↦ ?_⟩
    rw [X.rawOf_apply a hy, ← map_germOs_ideal I W y hy, e,
      Ideal.map_span, Set.image_singleton]
    exact ⟨rfl, nonZeroDivisors_flat _ (flat_germOs W.2 y hy) ha⟩

lemma isCartier_top : (⊤ : X.IdealSheafData).IsCartier := by
  refine ⟨fg_top, fun x ↦ ?_⟩
  rw [stalk_top]
  exact PrincipalCartier.top

lemma IsCartier.mul (h : I.IsCartier) (h' : J.IsCartier) : (I * J).IsCartier := by
  refine ⟨h.fg.mul h'.fg, fun x ↦ ?_⟩
  rw [stalk_mul]
  exact (h.principal x).mul (h'.principal x)

lemma IsCartier.pow (h : I.IsCartier) (n : ℕ) : (I ^ n).IsCartier := by
  refine ⟨h.fg.pow n, fun x ↦ ?_⟩
  rw [stalk_pow]
  exact (h.principal x).pow n

lemma IsCartier.comap (h : I.IsCartier) (f : Y ⟶ X) [Flat f] :
    (I.comap f).IsCartier := by
  refine ⟨h.fg.comap f, fun y ↦ ?_⟩
  rw [stalk_comap]
  exact (h.principal _).map (f.mapOs y) (Flat.stalkMap f y)

lemma isCartier_of_openImmersion (h : ∀ x : X,
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsOpenImmersion f),
      x ∈ Set.range f ∧ (I.comap f).IsCartier) : I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    exact (fgAt_comap_iff I f y).mp (h.fg.fgAt y)
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    have h' := h.principal y
    rw [stalk_comap] at h'
    exact PrincipalCartier.of_map (f.mapOs y)
      (ConcreteCategory.bijective_of_isIso (f.stalkMap y)) h'

lemma isCartier_iff_openCover (𝒰 : X.OpenCover) :
    I.IsCartier ↔ ∀ i, (I.comap (𝒰.f i)).IsCartier := by
  refine ⟨fun h i ↦ h.comap _, fun h ↦ isCartier_of_openImmersion fun x ↦ ?_⟩
  obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
  exact ⟨_,𝒰.f i,inferInstance,⟨y,rfl⟩,h i⟩

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

/- Geo.Blowup.Atlas -/
section
/-! # Building a terminal object from charts

Consider a property of test maps `Y → X` that is local on the source,
e.g. making a particular ideal Cartier. We want a terminal object among
tests. Sometimes it's easier to construct terminal objects on an atlas,
i.e., on each of a family of open conditions on tests.

We'll glue using Mathlib's colimit for locally directed systems of opens,
indexed by finite conjunctions of the conditions.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TerminalAtlas
universe u

structure Problem (X : Scheme.{u}) where
  good {Y : Scheme.{u}} : (Y ⟶ X) → Prop
  comp_open {Y Z : Scheme.{u}} (g : Z ⟶ Y) [IsOpenImmersion g] {f : Y ⟶ X} :
    good f → good (g ≫ f)
  of_local {Y : Scheme.{u}} (f : Y ⟶ X) :
    (∀ y : Y, ∃ (Z : Scheme.{u}) (g : Z ⟶ Y) (_ : IsOpenImmersion g),
      y ∈ Set.range g ∧ good (g ≫ f)) → good f

variable {X Y Z W : Scheme.{u}}

/-- A natural open condition on tests. -/
structure Condition (P : Problem X) where
  atPoint {Y : Scheme.{u}} : (Y ⟶ X) → Y → Prop
  isOpen {Y : Scheme.{u}} {f : Y ⟶ X} : P.good f → IsOpen {y | atPoint f y}
  natural {Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X} :
    P.good f → P.good g → ∀ (i : Z ⟶ Y), i ≫ f = g →
    ∀ z, atPoint f (i z) ↔ atPoint g z

variable {P : Problem X}

instance : LE (Condition P) where
  le C D := ∀ ⦃Y : Scheme.{u}⦄ ⦃f : Y ⟶ X⦄, P.good f → ∀ y, C.atPoint f y → D.atPoint f y

instance : Preorder (Condition P) where
  le_refl _ := fun _ _ _ _ h ↦ h
  le_trans _ _ _ h k := fun _ _ hf y hy ↦ k hf y (h hf y hy)

instance : OrderTop (Condition P) where
  top := { atPoint := fun _ _ ↦ True
           isOpen := fun _ ↦ isOpen_univ
           natural := fun _ _ _ _ _ ↦ Iff.rfl }
  le_top _ := fun _ _ _ _ _ ↦ trivial

def Condition.locus (C : Condition P) {f : Y ⟶ X} (hf : P.good f) : Y.Opens :=
  ⟨_, C.isOpen hf⟩

/-- Terminal object for tests satisfying the condition at all points. -/
structure Final (C : Condition P) (p : Y ⟶ X) : Prop where
  good : P.good p
  holds (y : Y) : C.atPoint p y
  lift {Z : Scheme.{u}} (f : Z ⟶ X) :
    P.good f → (∀ z, C.atPoint f z) → ∃! g, g ≫ p = f

lemma Condition.atPoint_locus {C : Condition P} {p : Y ⟶ X} (h : P.good p)
    (U : Y.Opens) (hU : ∀ y ∈ U, C.atPoint p y) (z : U.toScheme) :
    C.atPoint (U.ι ≫ p) z :=
  (C.natural h (P.comp_open U.ι h) _ rfl z).mp (hU z.1 z.2)

namespace Final

variable {C D : Condition P} {p : Y ⟶ X} {q : Z ⟶ X}

lemma unique (hp : Final D p) (h : P.good q) {g g' : Z ⟶ Y}
    (hg : g ≫ p = q) (hg' : g' ≫ p = q) : g = g' :=
  (hp.lift _ h (fun z ↦ (D.natural hp.good h g hg z).mp (hp.holds _))).unique hg hg'

lemma isIso (hp : Final C p) (hq : Final C q) (g : Z ⟶ Y)
    (hg : g ≫ p = q) : IsIso g := by
  obtain ⟨k,hk,-⟩ := hq.lift _ hp.good hp.holds
  exact ⟨k, hq.unique hq.good (by rw [Category.assoc, hk, hg]) (Category.id_comp _),
    hp.unique hp.good (by rw [Category.assoc, hg, hk]) (Category.id_comp _)⟩

lemma restrict (hp : Final D p) (e : C ≤ D) :
    Final C ((C.locus hp.good).ι ≫ p) := by
  let U := C.locus hp.good
  refine ⟨P.comp_open U.ι hp.good, Condition.atPoint_locus hp.good U (fun _ ↦ id), ?_⟩
  intro T f hf hc
  obtain ⟨g,hg,-⟩ := hp.lift f hf fun t ↦ e hf t (hc t)
  have hr : Set.range g ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    exact (C.natural hp.good hf g hg t).mpr (hc t)
  refine ⟨IsOpenImmersion.lift U.ι g hr, ?_, ?_⟩
  · exact (IsOpenImmersion.lift_fac_assoc _ _ hr _).trans hg
  · intro k hk
    rw [← cancel_mono U.ι, IsOpenImmersion.lift_fac]
    exact hp.unique hf (by rw [Category.assoc]; exact hk) hg

lemma inclusion (hp : Final D p) (hq : Final C q) (e : C ≤ D)
    (g : Z ⟶ Y) (hg : g ≫ p = q) :
    IsOpenImmersion g ∧ ∀ y : Y, y ∈ Set.range g ↔ C.atPoint p y := by
  let U := C.locus hp.good
  have hu : Final C (U.ι ≫ p) := hp.restrict e
  obtain ⟨s,hs,-⟩ := hq.lift _ hu.good hu.holds
  have := hq.isIso hu s hs
  have h : s ≫ g = U.ι :=
    hp.unique hu.good (by rw [Category.assoc, hg]; exact hs) rfl
  refine ⟨?_, fun y ↦ ⟨?_,?_⟩⟩
  · rw [← show inv s ≫ U.ι = g by nth_rw 1 [← h]; rw [IsIso.inv_hom_id_assoc]]
    infer_instance
  · rintro ⟨z,rfl⟩
    exact (C.natural hp.good hq.good g hg z).mpr (hq.holds z)
  · intro hy
    refine ⟨s ⟨y,hy⟩, ?_⟩
    erw [← Scheme.Hom.comp_apply, h]
    rfl

end Final

lemma lift_through_chart {C : Condition P} (p : Y ⟶ X) (hp : P.good p)
    (i : W ⟶ Y) [IsOpenImmersion i] (hi : Final C (i ≫ p))
    (hr : ∀ y, C.atPoint p y → y ∈ Set.range i)
    (f : Z ⟶ X) (hf : P.good f) (hc : ∀ z, C.atPoint f z) : ∃! g, g ≫ p = f := by
  obtain ⟨k,hk,-⟩ := hi.lift f hf hc
  refine ⟨k ≫ i, (Category.assoc _ _ _).trans hk, fun g hg ↦ ?_⟩
  have sub : Set.range g ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    exact hr _ ((C.natural hp hf g hg z).mpr (hc z))
  have h := hi.unique hf hk ((IsOpenImmersion.lift_fac_assoc i g sub p).trans hg)
  rw [h, IsOpenImmersion.lift_fac]

variable {ι : Type u} (C : ι → Condition P)

def Covers : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (p : Y ⟶ X), P.good p → ∀ y, ∃ i, (C i).atPoint p y

def cover (cov : Covers C) {p : Y ⟶ X} (hp : P.good p) : Y.OpenCover :=
  Y.openCoverOfIsOpenCover (fun i ↦ (C i).locus hp) (by
    apply top_le_iff.mp
    intro y _
    obtain ⟨i,h⟩ := cov p hp y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,h⟩)

lemma final_of_local (cov : Covers C) {p : Y ⟶ X} (hp : P.good p)
    (h : ∀ i ⦃Z : Scheme.{u}⦄ (f : Z ⟶ X), P.good f →
      (∀ z, (C i).atPoint f z) → ∃! g, g ≫ p = f) :
    Final (P := P) ⊤ p := by
  have aux {Z : Scheme.{u}} (f : Z ⟶ X) (hf : P.good f) (i : (cover C cov hf).I₀) :=
    h i _ (P.comp_open ((cover C cov hf).f i) hf)
      (Condition.atPoint_locus hf ((C i).locus hf) fun _ ↦ id)
  have uniq {Z : Scheme.{u}} {f : Z ⟶ X} (hf : P.good f) {g g' : Z ⟶ Y}
      (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
    (cover C cov hf).hom_ext _ _ fun i ↦ (aux f hf i).unique
      (by rw [Category.assoc, hg]) (by rw [Category.assoc, hg'])
  refine ⟨hp, fun _ ↦ trivial, ?_⟩
  intro Z f hf _
  suffices ∃ g, g ≫ p = f by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,hg,fun _ h ↦ uniq hf h hg⟩
  let 𝒰 := cover C cov hf
  have hex (i : 𝒰.I₀) : ∃ g : 𝒰.X i ⟶ Y, g ≫ p = 𝒰.f i ≫ f := (aux f hf i).exists
  choose g hg using hex
  have he (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd _ _ ≫ g j :=
    uniq (P.comp_open (pullback.fst _ _) (P.comp_open (𝒰.f i) hf))
      (by rw [Category.assoc, hg])
      (by rw [Category.assoc, hg, pullback.condition_assoc])
  exact ⟨𝒰.glueMorphisms g he, 𝒰.hom_ext _ _ fun i ↦
    (𝒰.ι_glueMorphisms_assoc _ _ _ _).trans (hg i)⟩

/-- The condition admits a terminal test. -/
def HasFinal (D : Condition P) : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ X), Final D p

lemma HasFinal.mono {C D : Condition P} (h : HasFinal D) (e : C ≤ D) : HasFinal C := by
  obtain ⟨_,_,hp⟩ := h
  exact ⟨_,_,hp.restrict e⟩

section gluing
variable [Preorder ι]

private lemma exists_diagram (mon : Monotone C) (final : ∀ i, HasFinal (C i)) :
    ∃ (F : ι ⥤ Scheme.{u}) (p : ∀ i, F.obj i ⟶ X),
      (∀ i, Final (C i) (p i)) ∧ ∀ {i j} (e : i ⟶ j), F.map e ≫ p j = p i := by
  choose U p hp using final
  choose g hg using fun (i j : ι) (e : i ⟶ j) ↦
    ((hp j).lift _ (hp i).good (fun x ↦ mon e.le (hp i).good x ((hp i).holds x))).exists
  exact ⟨{ obj := U
           map := g _ _
           map_id := fun i ↦ (hp i).unique (hp i).good (hg _ _ _) (Category.id_comp _)
           map_comp := fun {i _ k} _ _ ↦ (hp k).unique (hp i).good
             (hg _ _ _) (by rw [Category.assoc, hg, hg]) },
    p,hp,fun e ↦ hg _ _ e⟩

private lemma isLocallyDirected (F : ι ⥤ Scheme.{u})
    [∀ {i j} (e : i ⟶ j), IsOpenImmersion (F.map e)]
    (h : ∀ {i j k} (ei : i ⟶ k) (ej : j ⟶ k) (x : F.obj i) (y : F.obj j),
      F.map ei x = F.map ej y →
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a)) :
    (F ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k ei ej (x : F.obj i) (y : F.obj j) (he : F.map ei x = F.map ej y)
    obtain ⟨l,a,b,z,hz⟩ := h ei ej x y he
    refine ⟨l,a,b,z,hz,(F.map ej).isOpenEmbedding.injective ?_⟩
    change F.map ej (F.map b z) = _
    rw [← Scheme.Hom.comp_apply, ← F.map_comp, Subsingleton.elim (b ≫ ej) (a ≫ ei),
      F.map_comp, Scheme.Hom.comp_apply, hz, he]

lemma hasFinal_of_locallyDirected (mon : Monotone C) (cov : Covers C)
    (final : ∀ i, HasFinal (C i))
    (refinePoint : ∀ i j ⦃Y : Scheme.{u}⦄ (p : Y ⟶ X), P.good p →
      ∀ y, (C i).atPoint p y → (C j).atPoint p y →
        ∃ l, l ≤ i ∧ l ≤ j ∧ (C l).atPoint p y) :
    HasFinal (P := P) ⊤ := by
  obtain ⟨F,p,hp,naturality⟩ := exists_diagram C mon final
  have incl {i j} (e : i ⟶ j) :=
    (hp j).inclusion (hp i) (mon e.le) _ (naturality e)
  have {i j} (e : i ⟶ j) := (incl e).1
  have refinement (i j : ι) (x : F.obj i) (hx : (C j).atPoint (p i) x) :
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a) := by
    obtain ⟨l,hi,hj,hl⟩ := refinePoint i j _ (hp i).good x ((hp i).holds x) hx
    exact ⟨l,homOfLE hi,homOfLE hj, ((incl _).2 x).mpr hl⟩
  have := isLocallyDirected F (fun {i j _} ei ej x y he ↦
    refinement i j x (((C j).natural (hp _).good (hp i).good _ (naturality ei) x).mp (by
      rw [he]
      exact ((incl ej).2 _).mp ⟨y,rfl⟩)))
  let cone : Cocone F :=
    ⟨X,⟨p,fun _ _ e ↦ (naturality e).trans (Category.comp_id _).symm⟩⟩
  let q : colimit F ⟶ X := colimit.desc F cone
  have w i : colimit.ι F i ≫ q = p i := colimit.ι_desc cone i
  have hq : P.good q := by
    refine P.of_local q fun y ↦ ?_
    obtain ⟨i,x,hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    exact ⟨_,colimit.ι F i,inferInstance,⟨x,hx⟩, (w i).symm ▸ (hp i).good⟩
  refine ⟨_,q,final_of_local C cov hq fun j _ f hf hc ↦
    lift_through_chart q hq (colimit.ι F j) ((w j).symm ▸ hp j) ?_ f hf hc⟩
  intro y hy
  obtain ⟨i,x,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
  obtain ⟨l,a,b,z,rfl⟩ := refinement i j x
    (((C j).natural hq (hp i).good _ (w i) x).mp hy)
  exact ⟨F.map b z, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    colimit.w, colimit.w]⟩

end gluing

private def conjunction (s : Finset ι) : Condition P where
  atPoint p y := ∀ i ∈ s, (C i).atPoint p y
  isOpen hp := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ ↦ (C i).isOpen hp
  natural hf hg k e z :=
    forall_congr' fun i ↦ forall_congr' fun _ ↦ (C i).natural hf hg k e z

/-- Gluing a terminal test from terminal charts. -/
theorem hasFinal (cov : Covers C) (final : ∀ i, HasFinal (C i)) :
    HasFinal (P := P) ⊤ := by
  classical
  let D (s : {s : Finset ι // s.Nonempty}ᵒᵈ) := conjunction C s.1
  apply hasFinal_of_locallyDirected D
  · intro s t h _ _ _ _ hy i hi
    exact hy i (h hi)
  · intro _ p hp y
    obtain ⟨i,h⟩ := cov p hp y
    exact ⟨⟨{i},Finset.singleton_nonempty _⟩, fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ h⟩
  · rintro ⟨s,i,hi⟩
    exact (final i).mono (fun _ _ _ _ h ↦ h i hi)
  · rintro ⟨s,hs⟩ ⟨t,_⟩ _ _ _ _ h k
    exact ⟨⟨s ∪ t, hs.mono Finset.subset_union_left⟩, Finset.subset_union_left,
      Finset.subset_union_right, fun i hi ↦ (Finset.mem_union.mp hi).elim (h i) (k i)⟩

end OAI.NumberTheory.Transcendence.TerminalAtlas
end
end

/- Geo.Blowup.Basic -/
section
/-! # Blowups

Universal-property predicate `Scheme.IdealSheafData.IsBlowup`.
Formal consequences like compatibility with flat base change,
and the chart criterion for maps from affine pieces to a blowup.
-/

noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

/-- A blowup of the ideal `I`: a terminal test making the ideal effective Cartier. -/
structure IsBlowup (I : X.IdealSheafData) (p : Y ⟶ X) : Prop where
  isCartier : (I.comap p).IsCartier
  universal {Z : Scheme.{u}} (f : Z ⟶ X) (hf : (I.comap f).IsCartier) :
    ∃! g, g ≫ p = f

/-- The problem to which we apply terminal atlas gluing. -/
def blowupProblem (I : X.IdealSheafData) : Problem X where
  good p := (I.comap p).IsCartier
  comp_open g _ _ h := by rw [comap_comp]; exact h.comap g
  of_local p h := isCartier_of_openImmersion fun y ↦ by
    obtain ⟨Z,g,hg,hy,h⟩ := h y
    rw [comap_comp] at h
    exact ⟨Z,g,hg,hy,h⟩

lemma isBlowup_iff (I : X.IdealSheafData) (p : Y ⟶ X) :
    I.IsBlowup p ↔ Final (P := I.blowupProblem) ⊤ p := by
  exact ⟨fun h ↦ ⟨h.isCartier, fun _ ↦ trivial, fun f hf _ ↦ h.universal f hf⟩,
    fun h ↦ ⟨h.good, fun f hf ↦ h.lift f hf (fun _ ↦ trivial)⟩⟩

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace IsBlowup

lemma final (h : I.IsBlowup p) : Final (P := I.blowupProblem) ⊤ p :=
  (isBlowup_iff ..).mp h

def lift (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier) : Z ⟶ Y :=
  (h.universal f hf).exists.choose

@[simp]
lemma lift_fac (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier) :
    h.lift f hf ≫ p = f :=
  (h.universal f hf).exists.choose_spec

lemma lift_fac_assoc (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier)
    {T : Scheme.{u}} (k : X ⟶ T) : h.lift f hf ≫ p ≫ k = f ≫ k := by
  rw [← Category.assoc,h.lift_fac]

lemma unique (h : I.IsBlowup p) {f : Z ⟶ X} (hf : (I.comap f).IsCartier)
    {g g' : Z ⟶ Y} (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
  (h.universal f hf).unique hg hg'

lemma isIso (h : I.IsBlowup p) {q : Z ⟶ X} (hq : I.IsBlowup q)
    (g : Z ⟶ Y) (hg : g ≫ p = q) : IsIso g :=
  h.final.isIso hq.final g hg

lemma comp_iso (h : I.IsBlowup p) (i : Z ⟶ Y) [IsIso i] :
    I.IsBlowup (i ≫ p) where
  isCartier := by rw [comap_comp]; exact h.isCartier.comap i
  universal f hf := by
    refine ⟨h.lift f hf ≫ inv i, ?_, fun g hg ↦ ?_⟩
    · simp
    · rw [← cancel_mono i, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact h.unique hf (by rw [Category.assoc]; exact hg) (h.lift_fac ..)

lemma id (h : I.IsCartier) : I.IsBlowup (𝟙 X) :=
  ⟨by rwa [comap_id], fun f _ ↦ ⟨f, Category.comp_id _, fun g hg ↦
    (Category.comp_id g).symm.trans hg⟩⟩

lemma isIso_of_isCartier (hp : I.IsBlowup p) (h : I.IsCartier) : IsIso p :=
  (id h).isIso hp p (Category.comp_id _)

lemma baseChange (h : I.IsBlowup p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) (he : ((I.comap g).comap q).IsCartier) :
    (I.comap g).IsBlowup q where
  isCartier := he
  universal f hf := by
    rw [← comap_comp] at hf
    refine ⟨sq.lift (h.lift _ hf) f (h.lift_fac ..), sq.lift_snd .., fun a ha ↦ ?_⟩
    change a ≫ q = f at ha
    refine sq.hom_ext ?_ (ha.trans (sq.lift_snd ..).symm)
    rw [sq.lift_fst]
    exact h.unique hf (by rw [Category.assoc, sq.w, ← Category.assoc, ha]) (h.lift_fac ..)

lemma baseChangeFlat (h : I.IsBlowup p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) [Flat g] : (I.comap g).IsBlowup q := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  apply h.baseChange sq
  rw [← comap_comp, ← sq.w, comap_comp]
  exact h.isCartier.comap i

lemma isPullback_of_snd {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (h : (I.comap g).IsBlowup (pullback.snd p g)) (h' : (I.comap g).IsBlowup q)
    (e : i ≫ p = q ≫ g) : IsPullback i q p g := by
  have := h.isIso h' _ (pullback.lift_snd i q e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift i q e))
    (pullback.lift_fst i q e) (pullback.lift_snd i q e)

lemma isPullback (h : I.IsBlowup p) {g : Z ⟶ X} [Flat g] {i : W ⟶ Y} {q : W ⟶ Z}
    (h' : (I.comap g).IsBlowup q) (e : i ≫ p = q ≫ g) :
    IsPullback i q p g :=
  isPullback_of_snd (h.baseChangeFlat (IsPullback.of_hasPullback p g)) h' e

lemma restrict (h : I.IsBlowup p) (U : X.Opens) :
    (I.comap U.ι).IsBlowup (p ∣_ U) :=
  h.baseChangeFlat (isPullback_morphismRestrict p U).flip

lemma isIso_restrict (h : I.IsBlowup p) (U : X.Opens)
    (hu : ∀ x ∈ U, x ∉ I.support) : IsIso (p ∣_ U) := by
  have he : I.comap U.ι = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, ← le_bot_iff]
    exact fun x hx ↦ False.elim (hu x.1 x.2 hx)
  apply (h.restrict U).isIso_of_isCartier
  rw [he]
  exact isCartier_top

end IsBlowup

namespace Blowup

variable (I)

/-- Test maps landing in an open subscheme. -/
def overOpen (i : Z ⟶ X) [IsOpenImmersion i] : Condition I.blowupProblem where
  atPoint p y := p y ∈ Set.range i
  isOpen {Y p} _ := i.isOpenEmbedding.isOpen_range.preimage p.continuous
  natural _ _ _ e _ := by cases e; rfl

lemma covers_openCover (𝒰 : OpenCover.{u} X) : Covers (fun i ↦ overOpen I (𝒰.f i)) :=
  fun _ p _ y ↦ 𝒰.exists_eq (p y)

variable {I}

/-- Terminal chart over an open by blowing up that open. -/
lemma final_overOpen (i : Z ⟶ X) [IsOpenImmersion i] {q : W ⟶ Z}
    (h : (I.comap i).IsBlowup q) : Final (overOpen I i) (q ≫ i) where
  good := show (I.comap (q ≫ i)).IsCartier from by rw [comap_comp]; exact h.isCartier
  holds w := ⟨q w,rfl⟩
  lift f hf hc := by
    let g := IsOpenImmersion.lift i f (Set.range_subset_iff.mpr hc)
    have hg : g ≫ i = f := IsOpenImmersion.lift_fac ..
    have he : ((I.comap i).comap g).IsCartier := by rw [← comap_comp, hg]; exact hf
    refine ⟨h.lift g he, (h.lift_fac_assoc _ _ _).trans hg, fun a ha ↦
      h.unique he ?_ (h.lift_fac ..)⟩
    rw [← cancel_mono i, Category.assoc, hg]
    exact ha

lemma hasFinal_of_openCover (𝒰 : OpenCover.{u} X)
    (h : ∀ i, HasFinal (P := (I.comap (𝒰.f i)).blowupProblem) ⊤) :
    HasFinal (P := I.blowupProblem) ⊤ := by
  refine hasFinal _ (covers_openCover I 𝒰) fun i ↦ ?_
  obtain ⟨Y,p,hp⟩ := h i
  exact ⟨Y,_,final_overOpen _ ((isBlowup_iff _ _).mpr hp)⟩

end Blowup

open Blowup

lemma isBlowup_iff_openCover (𝒰 : OpenCover.{u} X) :
    I.IsBlowup p ↔ ∀ i, (I.comap (𝒰.f i)).IsBlowup (pullback.snd p (𝒰.f i)) := by
  refine ⟨fun h i ↦ h.baseChangeFlat (.of_hasPullback ..), fun h ↦ ?_⟩
  have hf i : Final (overOpen I (𝒰.f i)) (pullback.fst p (𝒰.f i) ≫ p) := by
    rw [pullback.condition]
    exact final_overOpen _ (h i)
  have hr i y (hy : (overOpen I (𝒰.f i)).atPoint p y) :
      y ∈ Set.range (pullback.fst p (𝒰.f i)) := by
    obtain ⟨x,hx⟩ := hy
    obtain ⟨z,hz,-⟩ := exists_preimage_of_isPullback (.of_hasPullback ..) y x hx.symm
    exact ⟨z,hz⟩
  have hp : I.blowupProblem.good p := by
    apply I.blowupProblem.of_local
    intro y
    obtain ⟨i,x,hx⟩ := 𝒰.exists_eq (p y)
    exact ⟨_, pullback.fst p (𝒰.f i), inferInstance, hr i y ⟨x,hx⟩, (hf i).good⟩
  rw [isBlowup_iff]
  exact final_of_local _ (covers_openCover I 𝒰) hp fun i _ ↦
    lift_through_chart p hp _ (hf i) (hr i)

namespace PrincipalCartier
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {I K : Ideal R}

lemma not_le_maximal_mul (h : PrincipalCartier I) : ¬ I ≤ maximalIdeal R * I := by
  obtain ⟨a,ha,rfl⟩ := h
  intro hle
  obtain ⟨z,hz,e⟩ := Ideal.mem_mul_span_singleton.mp
    (hle (Ideal.subset_span (Set.mem_singleton a)))
  have : z = 1 := (mul_cancel_right_mem_nonZeroDivisors ha).mp (e.trans (one_mul a).symm)
  subst z
  exact hz isUnit_one

lemma le_maximal_mul (h : PrincipalCartier I) (hle : K ≤ I) (hne : ¬ I ≤ K) :
    K ≤ maximalIdeal R * I := by
  obtain ⟨a,-,rfl⟩ := h
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
  rw [mul_comm a b] at hx ⊢
  refine Ideal.mem_mul_span_singleton.mpr ⟨b, fun (hb : IsUnit b) ↦ hne ?_, rfl⟩
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (K.unit_mul_mem_iff_mem hb).mp hx

lemma le_iff_map (h : PrincipalCartier I) (hle : K ≤ I)
    (φ : R →+* S) [IsLocalHom φ] (h' : PrincipalCartier (I.map φ)) :
    I ≤ K ↔ I.map φ ≤ K.map φ := by
  refine ⟨fun e ↦ Ideal.map_mono e, fun e ↦ ?_⟩
  by_contra hn
  have := e.trans (Ideal.map_mono (h.le_maximal_mul hle hn))
  rw [Ideal.map_mul] at this
  exact h'.not_le_maximal_mul (this.trans (Ideal.mul_mono_left (map_maximalIdeal_le φ)))

lemma le_of_iSup (h : PrincipalCartier I) {ι : Sort*} (J : ι → Ideal R)
    (e : iSup J = I) : ∃ i, I ≤ J i := by
  by_contra! hn
  exact h.not_le_maximal_mul (e.ge.trans (iSup_le fun i ↦
    h.le_maximal_mul ((le_iSup J i).trans e.le) (hn i)))

end PrincipalCartier

variable {K : X.IdealSheafData}

/-- Open condition on tests for `I` where the pullback is generated by `K`. -/
def chartCondition (hle : K ≤ I) : Condition I.blowupProblem where
  atPoint f x := (I.comap f).stalk x ≤ (K.comap f).stalk x
  isOpen {Y f} h :=
    isOpen_iff_mem_nhds.mpr fun _ hx ↦
      (show (I.comap f).IsCartier from h).fg.eventually_stalk_le hx
  natural {Y Z f g} hf hg i e z := by
    have h₁ := (show (I.comap f).IsCartier from hf).principal (i z)
    have h₂ := (show (I.comap g).IsCartier from hg).principal z
    rw [← e, comap_comp, stalk_comap] at h₂
    rw [← e, comap_comp, comap_comp, stalk_comap _ i, stalk_comap _ i]
    exact h₁.le_iff_map (stalk_mono (comap_mono _ hle) _) _ h₂

lemma exists_le_stalk_comap (f : Y ⟶ X) (hf : (I.comap f).IsCartier)
    {ι : Sort*} (J : ι → X.IdealSheafData) (h : (⨆ i, J i) = I) (y : Y) :
    ∃ i, (I.comap f).stalk y ≤ ((J i).comap f).stalk y := by
  apply (hf.principal y).le_of_iSup (fun i ↦ ((J i).comap f).stalk y)
  have e : (⨆ i, (J i).comap f) = I.comap f := by
    rw [← h]; exact (map_gc f).l_iSup.symm
  exact (stalk_iSup y (fun i ↦ (J i).comap f)).symm.trans (congrArg (stalk · y) e)

lemma covers_chartCondition {ι : Type u} (J : ι → X.IdealSheafData)
    (h : iSup J = I) :
    Covers (fun i ↦ chartCondition ((le_iSup J i).trans h.le)) :=
  fun _ f hf y ↦ exists_le_stalk_comap f hf J h y

namespace IsBlowup

/-- Chart open where the pullback is generated by a subideal. -/
def chart (h : I.IsBlowup p) (hle : K ≤ I) : Y.Opens :=
  (chartCondition hle).locus h.final.good

lemma mem_chart (h : I.IsBlowup p) (hle : K ≤ I) (y : Y) :
    y ∈ h.chart hle ↔ (I.comap p).stalk y ≤ (K.comap p).stalk y :=
  Iff.rfl

lemma mem_chart_image (h : I.IsBlowup p) (hle : K ≤ I) (i : Z ⟶ Y)
    {f : Z ⟶ X} (e : i ≫ p = f) (hf : (I.comap f).IsCartier) (z : Z) :
    i z ∈ h.chart hle ↔ (I.comap f).stalk z ≤ (K.comap f).stalk z :=
  (chartCondition hle).natural h.final.good hf i e z

lemma preimage_chart (h : I.IsBlowup p) (hle : K ≤ I)
    {q : W ⟶ Z} {g : Z ⟶ X} (h' : (I.comap g).IsBlowup q)
    (i : W ⟶ Y) (e : i ≫ p = q ≫ g) :
    i ⁻¹ᵁ h.chart hle = h'.chart (comap_mono g hle) := by
  ext w
  change i w ∈ h.chart hle ↔ _
  rw [h.mem_chart_image _ _ e, comap_comp, comap_comp]
  · rfl
  rw [comap_comp]
  exact h'.isCartier

lemma chart_isOpenCover (h : I.IsBlowup p) {ι : Type*} (J : ι → X.IdealSheafData)
    (hJ : iSup J = I) :
    TopologicalSpace.IsOpenCover (fun i ↦ h.chart ((le_iSup J i).trans hJ.le)) :=
  top_le_iff.mp fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    (exists_le_stalk_comap p h.isCartier J hJ y)

end IsBlowup

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

/- Geo.Blowup.Ring -/
section
/-! # The ring of a blowup chart

An API for the affine blowup algebra `R[I/a]`, characterized by
`IsBlowupRing I a φ`. We use fractions rather than graded algebras.
-/


open scoped nonZeroDivisors

namespace AlgebraicGeometry

variable {R B S : Type*} [CommRing R] [CommRing B] [CommRing S]

structure IsBlowupRing (I : Ideal R) (a : R) (φ : R →+* B) : Prop where
  mem : a ∈ I
  regular : φ a ∈ B⁰
  dvd (b : R) (hb : b ∈ I) : φ a ∣ φ b
  kernel {b : R} (h : φ b = 0) : ∃ n : ℕ, a ^ n * b = 0
  generated (T : Subring B)
    (h : ∀ b ∈ I, ∀ x : B, φ a * x = φ b → x ∈ T) : T = ⊤

namespace IsBlowupRing

variable {I : Ideal R} {a : R} {φ : R →+* B}

section graphs

variable (φ) (ψ : R →+* S) (a)

private def graph : Subring (B × S) where
  carrier := {x | ∃ (n : ℕ) (b : R), φ a ^ n * x.1 = φ b ∧ ψ a ^ n * x.2 = ψ b}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro x y ⟨m,b,hx,hx'⟩ ⟨n,c,hy,hy'⟩
    refine ⟨m+n, a^n*b + a^m*c, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ← hx, ← hy, Prod.fst_add, mul_add, pow_add]
      rw [mul_assoc _ _ x.1, mul_left_comm _ _ x.1, mul_assoc]
    · simp only [map_add, map_mul, map_pow, ← hx', ← hy', Prod.snd_add, mul_add, pow_add]
      rw [mul_assoc _ _ x.2, mul_left_comm _ _ x.2, mul_assoc]
  mul_mem' := by
    rintro x y ⟨m,b,hx,hx'⟩ ⟨n,c,hy,hy'⟩
    refine ⟨m+n, b*c, ?_, ?_⟩
    · rw [map_mul, ← hx, ← hy, Prod.fst_mul, pow_add, mul_mul_mul_comm]
    · rw [map_mul, ← hx', ← hy', Prod.snd_mul, pow_add, mul_mul_mul_comm]
  neg_mem' := by
    rintro x ⟨m,b,hx,hx'⟩
    exact ⟨m,-b,by simp [hx,hx']⟩

end graphs

lemma exists_map (h : IsBlowupRing I a φ) (ψ : R →+* S) (hψ : ψ a ∈ S⁰)
    (hd : ∀ b ∈ I, ψ a ∣ ψ b) :
    ∃ f : B →+* S, f.comp φ = ψ := by
  let T := graph a φ ψ
  let g := (RingHom.fst B S).comp T.subtype
  let k := (RingHom.snd B S).comp T.subtype
  have surj : Function.Surjective g := by
    rw [← RingHom.range_eq_top]
    refine h.generated _ fun b hb x e ↦ ?_
    obtain ⟨y,ey⟩ := hd b hb
    exact ⟨⟨(x,y),1,b,by rw [pow_one]; exact e,
      by rw [pow_one]; exact ey.symm⟩,rfl⟩
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x,y⟩,n,b,hx,hy⟩ (e : x = 0)
    change φ a ^ n * x = φ b at hx
    change ψ a ^ n * y = ψ b at hy
    apply Subtype.ext
    refine Prod.ext e ?_
    change y = 0
    obtain ⟨m,hm⟩ := h.kernel (by rw [← hx, e, mul_zero])
    refine mem_nonZeroDivisors_iff_left.mp (pow_mem hψ (m+n)) y ?_
    rw [pow_add, mul_assoc, hy, ← map_pow, ← map_mul, hm, map_zero]
  let e := RingEquiv.ofBijective g ⟨inj,surj⟩
  refine ⟨k.comp e.symm.toRingHom, RingHom.ext fun b ↦ ?_⟩
  let t : T := ⟨(φ b, ψ b),0,b,by simp⟩
  change k (e.symm (e t)) = k t
  rw [RingEquiv.symm_apply_apply]

lemma unique (h : IsBlowupRing I a φ) {ψ : R →+* S} (hψ : ψ a ∈ S⁰)
    {f g : B →+* S} (hf : f.comp φ = ψ) (hg : g.comp φ = ψ) : f = g := by
  have hfg : f.eqLocus g = ⊤ := by
    refine h.generated _ fun b _ x hx ↦ ?_
    change f x = g x
    apply (mul_cancel_left_mem_nonZeroDivisors hψ).mp
    have hf' b : f (φ b) = ψ b := DFunLike.congr_fun hf _
    have hg' b : g (φ b) = ψ b := DFunLike.congr_fun hg _
    calc
      _ = ψ b := by rw [← hf', ← map_mul, hx, hf']
      _ = _ := by rw [← hg' a, ← map_mul, hx, hg']
  exact RingHom.ext fun _ ↦ hfg.ge trivial

lemma universal (h : IsBlowupRing I a φ) (ψ : R →+* S) (hψ : ψ a ∈ S⁰)
    (hd : ∀ b ∈ I, ψ a ∣ ψ b) :
    ∃! f : B →+* S, f.comp φ = ψ := by
  obtain ⟨f,hf⟩ := h.exists_map ψ hψ hd
  exact ⟨f,hf,fun _ hg ↦ h.unique hψ hg hf⟩

section construct

variable (I a) (ψ : R →+* S)

/-- The subring generated by fractions `b/a`. Intended when `a` maps to a unit
and `a ∈ I`. -/
def subring : Subring S :=
  Subring.closure {x | ∃ b ∈ I, ψ a * x = ψ b}

variable {I a}

def toSubring (ha : a ∈ I) : R →+* subring I a ψ :=
  ψ.codRestrict _ fun r ↦ Subring.subset_closure
    ⟨a*r,I.mul_mem_right r ha,(map_mul ψ a r).symm⟩

lemma isBlowupRing_toSubring (ha : a ∈ I) (hu : IsUnit (ψ a))
    (hk : ∀ b, ψ b = 0 → ∃ n : ℕ, a ^ n * b = 0) :
    IsBlowupRing I a (toSubring ψ ha) where
  mem := ha
  regular := mem_nonZeroDivisors_iff_left.mpr fun _ e ↦ Subtype.ext <|
    hu.mul_right_inj.mp ((congrArg Subtype.val e).trans (mul_zero _).symm)
  dvd b hb := by
    obtain ⟨x,hx⟩ := (hu.dvd : ψ a ∣ ψ b)
    exact ⟨⟨x,Subring.subset_closure ⟨b,hb,hx.symm⟩⟩, Subtype.ext hx⟩
  kernel h := hk _ (congrArg Subtype.val h)
  generated T h := by
    have hle : subring I a ψ ≤ T.map (subring I a ψ).subtype := by
      refine Subring.closure_le.mpr ?_
      rintro x hx
      have hx' : x ∈ subring I a ψ := Subring.subset_closure hx
      obtain ⟨b,hb,e⟩ := hx
      exact ⟨⟨x,hx'⟩, h b hb _ (Subtype.ext e), rfl⟩
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨y,hy,e⟩ := hle x.2
    exact (show y = x from Subtype.ext e) ▸ hy

end construct

universe u

lemma existence {R : Type u} [CommRing R] (I : Ideal R) (a : R) (ha : a ∈ I) :
    ∃ (B : Type u) (_ : CommRing B) (φ : R →+* B), IsBlowupRing I a φ := by
  refine ⟨_,_,_,isBlowupRing_toSubring (algebraMap R (Localization.Away a)) ha
    (IsLocalization.Away.algebraMap_isUnit a) fun b hb ↦ ?_⟩
  obtain ⟨⟨_,n,rfl⟩,e⟩ := (IsLocalization.map_eq_zero_iff (.powers a) _ _).mp hb
  exact ⟨n,e⟩

lemma map_ideal (h : IsBlowupRing I a φ) : I.map φ = Ideal.span {φ a} := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun b hb ↦ Ideal.mem_span_singleton.mpr (h.dvd b hb)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ h.mem))

lemma generates (h : IsBlowupRing I a φ) {ι : Type*}
    (s : ι → R) (hs : I = Ideal.span (Set.range s))
    (T : Subring B) (hr : ∀ r, φ r ∈ T)
    (ht : ∀ i, ∃ x ∈ T, φ a * x = φ (s i)) : T = ⊤ := by
  let f := φ.codRestrict T hr
  have hle : I ≤ (Ideal.span {f a}).comap f := by
    rw [hs, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx,e⟩ := ht i
    exact Ideal.mem_span_singleton.mpr ⟨⟨x,hx⟩,Subtype.ext e.symm⟩
  refine h.generated T fun b hb x hx ↦ ?_
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hle hb)
  have e : x = y := (mul_cancel_left_mem_nonZeroDivisors h.regular).mp
    (hx.trans (congrArg Subtype.val hy))
  exact e.symm ▸ y.2

end IsBlowupRing

end AlgebraicGeometry
end

/- Geo.Point.Basic -/
section
/-! # Points of a scheme

We use the syntax `X.pt A` for the type of A-valued points of X.
Working with the functor of points lets us do diagram chases with schemes
by elementwise reasoning over variable rings.
-/


noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

/-- Sp is shorthand for Spec of an unbundled commutative ring. -/
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

/-- Induced morphism of schemes between spectra of unbundled rings. -/
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

/-- The type of A-valued points of X; wraps a morphism from Spec A. -/
structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X

theorem Scheme.pt.ext {a b : X.pt A} (h : a.hom = b.hom) : a = b := by
  cases a; cases b; congr

/-- The map on points induced by a morphism of schemes. -/
def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩

/-- Action of ring maps on points of X. -/
def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨Sp.map f ≫ x.hom⟩

namespace Sp

@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _

theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = map g ≫ map f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Extract the ring homomorphism corresponding to a morphism
between unbundled affine schemes. -/
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom

@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))

@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.map_preimage f

end Sp

namespace Scheme.pt

lemma hom_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).hom = x.hom ≫ f := rfl

lemma hom_map (x : X.pt A) (g : A →+* B) :
    (x.map g).hom = Sp.map g ≫ x.hom := rfl

@[simp] lemma pt_id (x : X.pt A) : Scheme.Hom.pt (𝟙 X) x = x := by
  apply Scheme.pt.ext
  rw [hom_pt, Category.comp_id]

@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pt A) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm

@[simp] lemma pt_map (f : X ⟶ Y) (x : X.pt A) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)

@[simp] lemma map_id (x : X.pt A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [hom_map, Sp.map_id, Category.id_comp]

@[simp] lemma map_map (x : X.pt A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp, Category.assoc]

end Scheme.pt

def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩

def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom

namespace Sp

lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl

@[simp] lemma pt_toRingHom (x : (Sp R).pt A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)

@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _

@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm

@[simp] lemma map_pt (g : R →+* S) (x : (Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]

@[simp] lemma toRingHom_map (x : (Sp R).pt A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]

def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt

end Sp

end AlgebraicGeometry
end
end

/- Geo.Ideal.Sp -/
section
/-!
# Ideal sheaves on the spectrum of a ring

`Sp.ideal` passes from ideals to ideal sheaves.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Sp

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

open Scheme IdealSheafData

def idealEquivOfBijective (f : A →+* B) (h : Function.Bijective f) : Ideal A ≃+*o Ideal B where
  __ := (Ideal.relIsoOfBijective f h).symm
  map_mul' := Ideal.map_mul f
  map_add' x y := Ideal.map_sup f x y
  map_le_map_iff' := (Ideal.relIsoOfBijective f h).symm.le_iff_le

/-- On an affine scheme, ideal sheaves correspond to ideals of the ring.
Together with product and order compatibility. -/
def ideal : Ideal A ≃+*o (Sp A).IdealSheafData :=
  (idealEquivOfBijective (A := Γ(Sp A, ⊤)) (B := A) (ΓSpecIso (.of A)).hom.hom
    (ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.bijective).symm.trans
    equivOfIsAffine.symm

lemma ideal_eq (I : Ideal A) :
    Sp.ideal I = ofIdealTop (I.comap (ΓSpecIso (.of A)).hom.hom) := rfl

lemma ideal_le_ideal {I J : Ideal A} : Sp.ideal I ≤ Sp.ideal J ↔ I ≤ J :=
  Sp.ideal.map_le_map_iff'

lemma ideal_surjective : Function.Surjective (Sp.ideal (A := A)) := Sp.ideal.surjective

lemma ker_map (f : A →+* B) : (Sp.map f).ker = Sp.ideal (RingHom.ker f) := by
  rw [ideal_eq, ker_of_isAffine, RingHom.comap_ker]
  have e :
      f.comp (ΓSpecIso (.of A)).hom.hom =
      (ΓSpecIso (.of B)).hom.hom.comp (Sp.map f).appTop.hom :=
    congrArg CommRingCat.Hom.hom (ΓSpecIso_naturality (CommRingCat.ofHom f)).symm
  rw [e]
  exact congrArg ofIdealTop
    (RingHom.ker_equiv_comp _ (ΓSpecIso (.of B)).commRingCatIsoToRingEquiv).symm

lemma ker_mk (I : Ideal A) : (Sp.map (Ideal.Quotient.mk I)).ker = Sp.ideal I := by
  rw [ker_map, Ideal.mk_ker]

lemma map_ideal (f : A →+* B) (I : Ideal B) :
    (Sp.ideal I).map (Sp.map f) = Sp.ideal (I.comap f) := by
  rw [← ker_mk I, map_ker, ← Sp.map_comp, ker_map, ← RingHom.comap_ker, Ideal.mk_ker]

lemma comap_ideal (f : A →+* B) (I : Ideal A) :
    (Sp.ideal I).comap (Sp.map f) = Sp.ideal (I.map f) := by
  apply eq_of_forall_ge_iff
  intro K
  obtain ⟨J, rfl⟩ := ideal_surjective K
  rw [← le_map_iff_comap_le, map_ideal, ideal_le_ideal, ideal_le_ideal, Ideal.map_le_iff_le_comap]

lemma coe_support_ideal (I : Ideal A) :
    ((Sp.ideal I).support : Set (Sp A)) = PrimeSpectrum.zeroLocus I := by
  rw [ideal_eq, coe_support_ofIdealTop, Spec_zeroLocus]
  congr 1
  ext x
  change (ΓSpecIso (.of A)).hom ((ΓSpecIso (.of A)).inv x) ∈ I ↔ x ∈ I
  rw [Iso.inv_hom_id_apply]

lemma mem_support_ideal (I : Ideal A) (x : Sp A) :
    x ∈ (Sp.ideal I).support ↔ I ≤ x.asIdeal := by
  change x ∈ ((Sp.ideal I).support : Set (Sp A)) ↔ _
  rw [coe_support_ideal]
  rfl

end AlgebraicGeometry.Sp
end
end

/- Geo.Point.Local -/
section
/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)

/-- The tautological local point at y, valued in its stalk. -/
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩

instance (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))

lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this

lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- Support of a point valued in a local ring. -/
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl

@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint

lemma support_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f := CommRingCat.ofHom f))

lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous

lemma specializes_support_map (x : X.pt A) (f : A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _

/-- Evaluation on the stalk. -/
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

instance (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom


/-- Evaluation at a specified stalk, mitigating casts. -/
def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs

lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl

instance (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance

@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)

@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x

lemma eq_of_evalOs' (x x' : X.pt A) (y : X) (h : x.support = y) (h' : x'.support = y)
    (e : x.evalOs' y h = x'.evalOs' y h') : x = x' := by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))

@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)

@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)

lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _

lemma evalOs_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support) :=
  evalOs'_pt f x _ _ rfl rfl

lemma evalOs'_map (x : X.pt A) (f : A →+* B) (y : X)
    (h : x.support = y) (k : (x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h) := by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs', ← map_map, ptOs_map_evalOs']

/-- Evaluation of raw functions. -/
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

lemma eval_def (x : X.pt A) (s : X.Raw) : x.eval s = x.evalOs (s x.support) := rfl

lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl

lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl

lemma eval_map_of_support_eq (x : X.pt A) (f : A →+* B) (s : X.Raw)
    (k : (x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s) := by
  rw [eval_def' _ _ k, x.evalOs'_map f _ rfl]
  rfl

lemma eval_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] (s : X.Raw) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)

@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]

lemma eq_of_eval_reg (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, X.RegAt x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs

lemma eq_of_eval (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, x.eval s = x'.eval s) : x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)

/-- Lift along an open immersion. -/
def lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩

@[simp] lemma pt_lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)

lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩

def restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) : U.toScheme.pt A :=
  x.lift U.ι (by rwa [U.range_ι])

@[simp] lemma pt_restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) :
    U.ι.pt (x.restrict U h) = x :=
  x.pt_lift _ _

end pt

lemma Hom.ext_ptOs (f g : X ⟶ Y) (h : ∀ x : X, f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply, X.germOs_res]
  have h' : f x ∈ U := by rw [hb]; exact hx
  let t := Y.rawOf U s
  have H : (f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t := by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt, pt.eval_pt, pt.eval_ptOs, pt.eval_ptOs, Hom.rawMap_apply,
    Hom.rawMap_apply, Y.rawOf_apply s h', Y.rawOf_apply s hx,
    Hom.mapOs_germOs, Hom.mapOs_germOs] at H
  exact H

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = g.pt x) :
    f = g :=
  f.ext_ptOs g (fun _ => h _)

lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (x : X.pt A), f.pt x = g.pt x) : f = g :=
  f.ext_local_pt g h

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Sp

/-- Raw function on affine space defined by an element of its ring. -/
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom

lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl

/-- Global section defined by an element of R, via ΓSpecIso. -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl

lemma raw_injective : Function.Injective (raw : R → _) := by
  intro r s h
  apply global.injective
  apply (Sp R).germOs_ext
  intro x hx
  rw [← raw_eq_germ, ← raw_eq_germ, h]

lemma exists_raw (s : (Sp R).Raw) (hs : (Sp R).RegOn Set.univ s) : ∃ r, raw r = s := by
  obtain ⟨t, ht⟩ := Scheme.RegOn.exists_section (U := ⊤) hs
  obtain ⟨r, rfl⟩ := global.surjective t
  exact ⟨r, funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩

lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩

@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl

end Sp

namespace Scheme.Hom

/-- Pull back elements of the affine coordinate ring as raw functions. -/
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw

lemma spCoord_def (f : X ⟶ Sp R) (r : R) :
    f.spCoord r = f.rawMap (Sp.raw r) := rfl

lemma regAt_spCoord (f : X ⟶ Sp R) (r : R) (x : X) : X.RegAt x (f.spCoord r) :=
  (Sp.regAt_raw r (f x)).map f x

@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)

lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)

lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    (f ≫ g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl

lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (f ≫ Sp.map g).spCoord a = f.spCoord (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]

lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl

lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]

lemma exists_spCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, f.spCoord = r := by
  have h' (a : R) : ∃ s, X.toSpecΓ.spCoord s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective X.toSpecΓ.spCoord := by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, e]
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩

def ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose

@[simp] lemma spCoord_ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec

end Scheme.Hom

namespace Scheme.pt

lemma pt_hom (x : X.pt A) (f : A →+* B) : x.hom.pt (Sp.pt f) = x.map f := rfl

lemma pt_hom_id (x : X.pt A) : x.hom.pt (Sp.pt (RingHom.id A)) = x :=
  x.map_id

variable [IsLocalRing A] [IsLocalRing B]

lemma eval_map_of_reg (x : X.pt A) (f : A →+* B)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (x.map f).eval s = f (x.eval s) := by
  have hs' : (Sp A).RegOn Set.univ (x.hom.rawMap s) := by
    obtain ⟨U, hU, h⟩ := hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a, ha⟩ := Sp.exists_raw _ hs'
  have hx : x.eval s = a := calc
    _ = (x.hom.pt (Sp.pt (RingHom.id A))).eval s := by rw [pt_hom_id]
    _ = _ := by rw [eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]; rfl
  rw [hx, ← pt_hom, eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]

end Scheme.pt

end AlgebraicGeometry
end
end

/- Deep.ProjectiveLine.Global -/
section
/-! # Global sections and functor of points

Thin API to compute on global sections via unbundled points of schemes.
* `Sp.adj`: adjunction for affine schemes.
* `x.evalΓ`: evaluation of global sections at a point.
* `f.unitMap`: pullback of global units.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    (f ≫ g).appTop z = f.appTop (g.appTop z) := rfl

lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl

namespace Sp

@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r

@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x

/-- Γ-Sp adjunction with unbundled rings. -/
def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))

lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl

lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = X.toSpecΓ ≫ map f := rfl

@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl

@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]

@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]

lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj (f ≫ g) r = f.appTop (adj g r) := rfl

@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]

@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm

lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]

end Sp

namespace Scheme.pt

/-- Evaluation on global sections at a point. -/
def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom

lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl

lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _

@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)

lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl

@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl

@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]

@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]

variable [IsLocalRing A]

@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)

lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']

lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _

lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]

lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _

end Scheme.pt

lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]

lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]

lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]

namespace Scheme.Hom

/-- Pullback of global units. -/
def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom

@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl

@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl

@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    (f ≫ g).unitMap u = f.unitMap (g.unitMap u) := rfl

end Scheme.Hom

namespace Scheme.pt

/-- Evaluation of global units at a point. -/
def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom

@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl

@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)

lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl

end Scheme.pt

end AlgebraicGeometry
end
end

/- Geo.Blowup.Construction -/
section
/-! # Construction of blowups

Existence and affine chart description, by gluing terminal charts. No
separatedness, Noetherian, or even finite generation hypotheses.

* `IsBlowup.chartSpec`: spectrum of a blowup ring maps openly to blowup.
* `IsBlowup.isAffineOpen_stdChart`: standard affine opens.
* `IdealSheafData.blowup`: a chosen model.
-/

noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

universe u
variable {R B : Type u} [CommRing R] [CommRing B]
variable {X Y : Scheme.{u}}

namespace Scheme

lemma dvd_of_germOs {U : X.Opens} (a b : Γ(X, U))
    (ha : ∀ x hx, X.germOs U x hx a ∈ (X.Os x)⁰)
    (hd : ∀ x hx, X.germOs U x hx a ∣ X.germOs U x hx b) : a ∣ b := by
  classical
  have ex : ∀ x, ∃ c, ∀ hx, X.germOs U x hx b = X.germOs U x hx a * c := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨c,h⟩ := hd x hx
      exact ⟨c,fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ False.elim (hx h)⟩
  choose c hc using ex
  have hr : X.RegOn U c := by
    intro x hx
    obtain ⟨s,hs,h⟩ := X.exists_regAt (c x)
    have e (y) (hy : y ∈ U) : X.rawOf U b y = X.rawOf U a y * c y := by
      rw [X.rawOf_apply b hy, X.rawOf_apply a hy, hc y hy]
    refine hs.congr ?_
    have he := (X.regOn_rawOf U b x hx).eventuallyEq
      ((X.regOn_rawOf U a x hx).mul hs) (by rw [Pi.mul_apply,h,e x hx])
    filter_upwards [he, U.isOpen.mem_nhds hx] with y h' hy
    rw [e y hy, Pi.mul_apply, X.rawOf_apply a hy] at h'
    exact (mul_cancel_left_mem_nonZeroDivisors (ha y hy)).mp h'.symm
  exact ⟨hr.sectionOf, X.germOs_ext fun x hx ↦ by
    rw [map_mul, hr.germOs_sectionOf]; exact hc x hx⟩

end Scheme

open Scheme Scheme.IdealSheafData

namespace Sp

lemma ideal_top_global (I : Ideal R) :
    (ideal I).ideal ⟨⊤, isAffineOpen_top _⟩ = I.map Sp.global.toRingHom := by
  rw [ideal_eq]
  exact (equivOfIsAffine.apply_symm_apply (I.comap Sp.global.symm)).trans
    (Ideal.map_comap_of_equiv Sp.global).symm

lemma stalk_comap_ideal (I : Ideal R) (f : X ⟶ Sp R) (x : X) :
    ((ideal I).comap f).stalk x = I.map ((X.germOs ⊤ x trivial).comp (adj f)) := by
  rw [stalk_comap, ← (ideal I).map_germOs_ideal ⟨⊤, isAffineOpen_top _⟩ _ trivial,
    ideal_top_global, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : R →+* X.Os x ↦ I.map φ) (RingHom.ext fun r ↦ ?_)
  exact f.mapOs_germOs ⊤ x trivial (global r)

lemma isCartier_ideal (I : Ideal R) (h : PrincipalCartier I) : (ideal I).IsCartier := by
  rw [isCartier_iff]
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩,trivial,?_⟩
  rw [ideal_top_global]
  exact h.map _ (RingHom.Flat.of_bijective Sp.global.bijective)

lemma fg_ideal (I : Ideal R) : (ideal I).FG ↔ I.FG := by
  rw [fg_iff_of_isAffine, ideal_top_global]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  have := h.map Sp.global.symm.toRingHom
  have e : Sp.global.symm.toRingHom.comp Sp.global.toRingHom = RingHom.id R :=
    RingHom.ext fun x ↦ (Sp.global.symm_apply_apply x)
  rwa [Ideal.map_map, e, Ideal.map_id] at this

lemma ideal_span_le {I : Ideal R} {a : R} (ha : a ∈ I) :
    ideal (Ideal.span {a}) ≤ ideal I :=
  ideal_le_ideal.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))

end Sp

namespace IsBlowupRing
variable {I : Ideal R} {a : R} {φ : R →+* B}

lemma final (h : IsBlowupRing I a φ) :
    Final (chartCondition (Sp.ideal_span_le h.mem)) (Sp.map φ) where
  good := by
    change ((Sp.ideal I).comap (Sp.map φ)).IsCartier
    rw [Sp.comap_ideal]
    exact Sp.isCartier_ideal _ ⟨_,h.regular,h.map_ideal⟩
  holds y := by
    change ((Sp.ideal I).comap (Sp.map φ)).stalk y ≤
      ((Sp.ideal (Ideal.span {a})).comap (Sp.map φ)).stalk y
    rw [Sp.comap_ideal, Sp.comap_ideal, h.map_ideal, Ideal.map_span, Set.image_singleton]
  lift {X} f hf hc := by
    let ψ := Sp.adj f
    have he (x : X) : ((Sp.ideal I).comap f).stalk x ≤
        Ideal.span {X.germOs ⊤ x trivial (ψ a)} := by
      refine (show _ ≤ ((Sp.ideal (Ideal.span {a})).comap f).stalk x from hc x).trans ?_
      rw [Sp.stalk_comap_ideal, Ideal.map_span, Set.image_singleton]
      exact le_rfl
    have hr (x : X) (_ : x ∈ (⊤ : X.Opens)) : X.germOs ⊤ x trivial (ψ a) ∈ (X.Os x)⁰ :=
      ((show ((Sp.ideal I).comap f).IsCartier from hf).principal x).of_le_span (he x)
    have hd : ∀ b ∈ I, ψ a ∣ ψ b := by
      intro b hb
      refine dvd_of_germOs _ _ hr fun x _ ↦ Ideal.mem_span_singleton.mp (he x ?_)
      rw [Sp.stalk_comap_ideal]
      exact Ideal.mem_map_of_mem ((X.germOs ⊤ x trivial).comp ψ) hb
    have hreg := nonZeroDivisors_of_germOs (ψ a) hr
    obtain ⟨l,hl⟩ := h.exists_map ψ hreg hd
    obtain ⟨g,rfl⟩ := Sp.adj.surjective l
    have w (k : X ⟶ Sp B) : (Sp.adj k).comp φ = Sp.adj (k ≫ Sp.map φ) :=
      RingHom.ext fun r ↦ (Sp.adj_comp_map k φ r).symm
    exact ⟨g,Sp.adj.injective ((w g).symm.trans hl),fun k hk ↦
      Sp.adj.injective (h.unique hreg ((w k).trans (congrArg Sp.adj hk)) hl)⟩

end IsBlowupRing

namespace Scheme.IdealSheafData

namespace Blowup

lemma iSup_sp_ideal {ι : Type*} (s : ι → R) {I : Ideal R}
    (h : Ideal.span (Set.range s) = I) :
    (⨆ i, Sp.ideal (Ideal.span {s i})) = Sp.ideal I := by
  rw [← h, Ideal.span_range_eq_iSup]
  exact (Sp.ideal.toOrderIso.map_iSup (fun i ↦ Ideal.span {s i})).symm

lemma hasFinal_sp (K : (Sp R).IdealSheafData) :
    HasFinal (P := K.blowupProblem) ⊤ := by
  obtain ⟨I,rfl⟩ := Sp.ideal_surjective K
  have h : Ideal.span (Set.range fun i : I ↦ i.1) = I := by simp
  refine hasFinal _ (covers_chartCondition _ (iSup_sp_ideal _ h)) fun a ↦ ?_
  obtain ⟨B,_,φ,hφ⟩ := IsBlowupRing.existence I a.1 a.2
  exact ⟨_,_,hφ.final⟩

private lemma hasFinal_spec {R : CommRingCat.{u}} (K : (Spec R).IdealSheafData) :
    HasFinal (P := K.blowupProblem) ⊤ :=
  hasFinal_sp (R := R) K

end Blowup

theorem exists_isBlowup (I : X.IdealSheafData) : ∃ (Y : Scheme.{u}) (p : Y ⟶ X),
    I.IsBlowup p := by
  obtain ⟨Y,p,h⟩ := Blowup.hasFinal_of_openCover (I := I) X.affineCover
    (fun _ ↦ Blowup.hasFinal_spec _)
  exact ⟨Y,p,(isBlowup_iff ..).mpr h⟩

/-- A chosen model of the blowup. -/
def blowup (I : X.IdealSheafData) : Scheme.{u} :=
  I.exists_isBlowup.choose

/-- Projection map. -/
def π (I : X.IdealSheafData) : I.blowup ⟶ X :=
  I.exists_isBlowup.choose_spec.choose

lemma isBlowup_π (I : X.IdealSheafData) : I.IsBlowup I.π :=
  I.exists_isBlowup.choose_spec.choose_spec

namespace IsBlowup

section sp

variable {I : Ideal R} {p : Y ⟶ Sp R} (h : (Sp.ideal I).IsBlowup p)

/-- The `a` chart on the blowup. -/
def stdChart (a : R) (ha : a ∈ I) : Y.Opens :=
  h.chart (Sp.ideal_span_le ha)

lemma mem_stdChart (a : R) (ha : a ∈ I) (y : Y) :
    y ∈ h.stdChart a ha ↔ ((Sp.ideal I).comap p).stalk y ≤
      Ideal.span {Y.germOs ⊤ y trivial (Sp.adj p a)} := by
  rw [stdChart, mem_chart, Sp.stalk_comap_ideal (Ideal.span {a}),
    Ideal.map_span, Set.image_singleton]
  rfl

lemma stdChart_isOpenCover {ι : Type*} (s : ι → R)
    (hs : Ideal.span (Set.range s) = I) :
    TopologicalSpace.IsOpenCover
      (fun i ↦ h.stdChart (s i) (hs.le (Ideal.subset_span ⟨i,rfl⟩))) :=
  h.chart_isOpenCover _ (Blowup.iSup_sp_ideal s hs)

variable {a : R} {φ : R →+* B}

/-- Spectrum of the `a` blowup ring maps into the blowup. -/
def chartSpec (hφ : IsBlowupRing I a φ) : Sp B ⟶ Y :=
  h.lift (Sp.map φ) hφ.final.good

@[simp]
lemma chartSpec_fac (hφ : IsBlowupRing I a φ) :
    h.chartSpec hφ ≫ p = Sp.map φ :=
  h.lift_fac ..

instance (hφ : IsBlowupRing I a φ) : IsOpenImmersion (h.chartSpec hφ) :=
  (h.final.inclusion hφ.final le_top _ (h.chartSpec_fac hφ)).1

lemma range_chartSpec (hφ : IsBlowupRing I a φ) :
    Set.range (h.chartSpec hφ) = h.stdChart a hφ.mem :=
  Set.ext (h.final.inclusion hφ.final le_top _ (h.chartSpec_fac hφ)).2

lemma isAffineOpen_stdChart (a : R) (ha : a ∈ I) :
    IsAffineOpen (h.stdChart a ha) := by
  obtain ⟨S,_,ψ,hψ⟩ := IsBlowupRing.existence I a ha
  have e : h.stdChart a ha = h.chartSpec hψ ''ᵁ ⊤ :=
    TopologicalSpace.Opens.ext ((h.range_chartSpec hψ).symm.trans (Set.image_univ).symm)
  rw [e]
  exact (isAffineOpen_top _).image_of_isOpenImmersion _

end sp

end IsBlowup

section affine

variable [IsAffine X] (I : X.IdealSheafData)

lemma comap_toSpecΓ_ideal :
    (Sp.ideal (I.ideal ⟨⊤, isAffineOpen_top _⟩)).comap X.toSpecΓ = I := by
  apply ext_stalk
  intro x
  rw [Sp.stalk_comap_ideal, Sp.adj_toSpecΓ, RingHom.comp_id]
  exact map_germOs_ideal ..

variable {I} {p : Y ⟶ X}

lemma IsBlowup.comp_toSpecΓ (h : I.IsBlowup p) :
    (Sp.ideal (I.ideal ⟨⊤, isAffineOpen_top _⟩)).IsBlowup (p ≫ X.toSpecΓ) := by
  let i := inv X.toSpecΓ
  have sq : IsPullback (𝟙 Y) (p ≫ X.toSpecΓ) p i :=
    .of_horiz_isIso ⟨by simp [i]⟩
  have e : I.comap i = Sp.ideal (I.ideal ⟨⊤, isAffineOpen_top _⟩) :=
    (congrArg (comap · i) I.comap_toSpecΓ_ideal.symm).trans (by
      rw [← comap_comp, IsIso.inv_hom_id, comap_id])
  rw [← e]
  exact h.baseChangeFlat sq

lemma IsBlowup.exists_affine_chart (h : I.IsBlowup p) (a : Γ(X, ⊤))
    (ha : a ∈ I.ideal ⟨⊤, isAffineOpen_top _⟩) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ ∀ y : Y, y ∈ U ↔ (I.comap p).stalk y ≤
      Ideal.span {Y.germOs ⊤ y trivial (p.appTop a)} := by
  refine ⟨_, h.comp_toSpecΓ.isAffineOpen_stdChart a ha, fun y ↦ ?_⟩
  rw [mem_stdChart, Sp.adj_comp, Sp.adj_toSpecΓ, RingHom.id_apply,
    comap_comp, comap_toSpecΓ_ideal]

end affine

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end

/- Geo.Proj.Defs -/
section
/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/


open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

local instance (σ R : Type) [CommRing R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

/-- Absolute projective space with coordinates indexed by `ι`. -/
def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

theorem PSpace.eq_proj (ι : Type) :
    PSpace ι = Proj (MvPolynomial.homogeneousSubmodule ι ℤ) := by rfl

variable {X S : Scheme.{0}}

section
variable (ι : Type) [Finite ι]
variable (R : Type) [CommRing R]

private theorem proper_aux :
    IsProper (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule ι R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R ((MvPolynomial.homogeneousSubmodule ι R) 0)))) := by
  let : IsScalarTower R ((MvPolynomial.homogeneousSubmodule ι R) 0) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := (MvPolynomial.homogeneousSubmodule ι R) 0) (A := MvPolynomial ι R) (by ext; rfl)
  let : Algebra.FiniteType ((MvPolynomial.homogeneousSubmodule ι R) 0) (MvPolynomial ι R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R ((MvPolynomial.homogeneousSubmodule ι R) 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    change Function.Surjective (algebraMap R ((MvPolynomial.homogeneousSubmodule ι R) 0))
    rintro ⟨p, hp⟩
    rw [MvPolynomial.homogeneousSubmodule_zero] at hp
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp hp
    exact ⟨n, Subtype.ext hn⟩
  infer_instance

instance : IsProper (terminal.from (PSpace ι)) := by
  rw [PSpace.eq_proj]
  suffices ∀ (f : Proj (MvPolynomial.homogeneousSubmodule ι ℤ) ⟶ Spec (.of ℤ)),
      IsProper f → IsProper (terminal.from _) from this _ (proper_aux ι ℤ)
  intro f hf
  rw [Subsingleton.elim (terminal.from _) (f ≫
    (specZIsTerminal.uniqueUpToIso terminalIsTerminal).hom)]
  infer_instance

instance : IsProper (prod.fst : S ⨯ PSpace ι ⟶ S) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasBinaryProduct' _ _).flip (by infer_instance)
end

/-- Projectivity in the strong sense, with a global projective embedding
in a *trivial* projective space of finite dimension (over the target).
This is the usual notion for affine target. -/
class IsProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsClosedImmersion (prod.lift f g)

/-- Quasi-projectivity in the strong sense, using a trivial projective space
as in `IsProjective`. Includes a quasi-compactness condition. -/
class IsQuasiProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsImmersion (prod.lift f g)
  quasiCompact : QuasiCompact f

variable (f : X ⟶ S)

theorem IsProjective.isProper [IsProjective f] : IsProper f := by
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsProjective.isQuasiProjective [IsProjective f] : IsQuasiProjective f := by
  have := IsProjective.isProper f
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  exact ⟨⟨ι, ‹_›, g, inferInstance⟩, inferInstance⟩

theorem IsQuasiProjective.isSeparated [IsQuasiProjective f] : IsSeparated f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsQuasiProjective.locallyOfFiniteType [IsQuasiProjective f] : LocallyOfFiniteType f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem isProjective_iff :
    IsProjective f ↔ IsQuasiProjective f ∧ IsProper f := by
  constructor
  · intro h
    exact ⟨IsProjective.isQuasiProjective f, IsProjective.isProper f⟩
  · rintro ⟨h, _⟩
    obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
    have : IsProper (prod.lift f g) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    exact ⟨ι, ‹_›, g, ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩⟩

end AlgebraicGeometry
end
end

/- Geo.Proj.AppLE -/
section
/-!
# Universal property of affine opens

`IsAffineOpen.exists_appLE`, `IsAffineOpen.appLE_hom_ext`: if `U` is an
affine open of `Y`, a morphism `f : X ⟶ Y` landing in `U` is equivalent
to a morphism `Γ(Y, U) ⟶ Γ(X, ⊤)`, by `f.appLE`.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace Scheme.Hom

lemma appLE_top (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_rfl = f.appTop :=
  f.appLE_eq_app

lemma appLE_appTop (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ h ≫ f.appTop = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) := by
  erw [← appLE_top, appLE_comp_appLE]

lemma appLE_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appTop (g.appLE U ⊤ h s) = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) s :=
  ConcreteCategory.congr_hom (appLE_appTop f g U h) s

lemma appLE_congr_hom {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V (e ▸ hf) := by cases e; rfl

lemma appLE_congr_hom_apply {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    f.appLE U V hf s = g.appLE U V (e ▸ hf) s := by cases e; rfl

end Scheme.Hom

lemma Scheme.Opens.topIso_inv_eq_appLE (U : Y.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  rw [U.ι_appLE, topIso_inv]
  rfl

namespace Scheme.Opens

/-- Lift a map landing in `U`. -/
def liftHom (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) : X ⟶ U :=
  IsOpenImmersion.lift U.ι f (by rw [U.range_ι]; rintro _ ⟨x, rfl⟩; exact hf trivial)

@[simp]
lemma liftHom_ι (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.liftHom f hf ≫ U.ι = f :=
  IsOpenImmersion.lift_fac ..

lemma topIso_inv_liftHom_appTop (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.topIso.inv ≫ (U.liftHom f hf).appTop = f.appLE U ⊤ hf := by
  rw [topIso_inv_eq_appLE, Hom.appLE_appTop]
  exact Hom.appLE_congr_hom (U.liftHom_ι ..) _

lemma topIso_inv_liftHom_appTop_apply (U : Y.Opens) (f : X ⟶ Y)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (U.liftHom f hf).appTop (U.topIso.inv s) = f.appLE U ⊤ hf s :=
  ConcreteCategory.congr_hom (U.topIso_inv_liftHom_appTop f hf) s

end Scheme.Opens

namespace IsAffineOpen

open Scheme

variable {U : Y.Opens}

theorem appLE_hom_ext (hU : IsAffineOpen U) {f g : X ⟶ Y}
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (h : f.appLE U ⊤ hf = g.appLE U ⊤ hg) : f = g := by
  rw [← U.liftHom_ι _ hf, ← U.liftHom_ι _ hg]
  have : IsAffine U := hU
  congr 1
  apply ext_of_isAffine
  rwa [← cancel_epi U.topIso.inv, U.topIso_inv_liftHom_appTop,
    U.topIso_inv_liftHom_appTop]

theorem exists_appLE (hU : IsAffineOpen U) (φ : Γ(Y, U) ⟶ Γ(X, ⊤)) :
    ∃ f : X ⟶ Y, ∃ hf : ⊤ ≤ f ⁻¹ᵁ U, f.appLE U ⊤ hf = φ := by
  let g := X.toSpecΓ ≫ Spec.map φ ≫ hU.isoSpec.inv
  refine ⟨g ≫ U.ι, fun x _ ↦ (g x).2, ?_⟩
  rw [← Hom.appLE_appTop _ _ _ U.ι_preimage_self.ge, ← U.topIso_inv_eq_appLE]
  dsimp only [g]
  rw [Hom.comp_appTop, Hom.comp_appTop, hU.isoSpec_inv_appTop, toSpecΓ_appTop]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ΓSpecIso_naturality]

end IsAffineOpen

end AlgebraicGeometry
end
end

/- Geo.Proj.Chart -/
section
/-!
# Canonical affine charts on projective space

* `PSpace.chart`: standard affine open
* `PSpace.ratio i j`: the section `xⱼ/xᵢ` on the i-th standard open
* the sections generate freely as a ℤ-algebra (omitting j = i)
* cocycle identities
* `PSpace.exists_hom_chart`, `PSpace.hom_ext_chart`: universal property of the chart
* `PSpace.relChart`, `PSpace.relRatio`: charts and ratios on the relative
  projective space `S × PSpace ι`.
* `PSpace.relChartIso`: identification with affine space
-/


open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

local instance (σ R : Type) [CommRing R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

open MvPolynomial HomogeneousLocalization

variable {ι : Type}

theorem x_mem (i : ι) : X i ∈ (homogeneousSubmodule ι ℤ) 1 := isHomogeneous_X _ _

/-- Scaling formula for homogeneous polynomials, in the form convenient
for comparing two evaluations. -/
theorem hom_eval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (f g : MvPolynomial σ R →+* S)
    (t : S) (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (X i) = t * g (X i)) :
    f p = t ^ d * g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [monomial_eq, map_mul, map_mul, hC]
  simp only [Finsupp.prod, map_prod, map_pow, hX, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hp (mem_support_iff.mp he)]
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  rw [mul_left_comm]

section
variable (i j : ι)

def frac (i j : ι) : Away (homogeneousSubmodule ι ℤ) (X i) :=
  HomogeneousLocalization.mk ⟨1, ⟨X j, x_mem j⟩, ⟨X i, x_mem i⟩, Submonoid.mem_powers _⟩

private lemma val_frac : (frac i j).val =
    IsLocalization.mk' _ (X j) (⟨X i, Submonoid.mem_powers _⟩ :
      Submonoid.powers (X i : (MvPolynomial ι ℤ))) := by
  rw [frac, val_mk, Localization.mk_eq_mk']

private lemma frac_self : frac i i = 1 := by
  apply val_injective
  rw [val_frac, val_one]
  exact IsLocalization.mk'_self _ _


def into : (MvPolynomial {j : ι // j ≠ i} ℤ) →+* Away (homogeneousSubmodule ι ℤ) (X i) :=
  eval₂Hom (Int.castRingHom _) (fun j ↦ frac i j)

lemma into_X (j : {j : ι // j ≠ i}) :
    into i (X j) = frac i j :=
  eval₂_X _ _ _

theorem bijective_into : Function.Bijective (into i) := by
  classical
  let f : (MvPolynomial ι ℤ) →+* (MvPolynomial {j : ι // j ≠ i} ℤ) := eval₂Hom (Int.castRingHom _)
    (fun j ↦ if h : j = i then 1 else X ⟨j, h⟩)
  have fi : f (X i) = 1 := by simp [f]
  have fj (j : {j : ι // j ≠ i}) : f (X j.val) = X j := by simp [f, j.property]
  let D := Away (homogeneousSubmodule ι ℤ) (X i)
  let L := Localization (Submonoid.powers (X i : (MvPolynomial ι ℤ)))
  have hf : IsUnit (f (X i)) := fi.symm ▸ isUnit_one
  constructor
  · let g : D →+* (MvPolynomial {j : ι // j ≠ i} ℤ) := (IsLocalization.Away.lift _ hf).comp (algebraMap D L)
    suffices h : g.comp (into i) = RingHom.id (MvPolynomial {j : ι // j ≠ i} ℤ) from
      Function.LeftInverse.injective (f := into i) (g := g) (RingHom.congr_fun h)
    apply ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro j
      change IsLocalization.Away.lift _ hf ((into i (X j)).val) = X j
      rw [into_X, val_frac]
      rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      change _ = f (X i) * _
      rw [fj, fi, one_mul]
  · intro z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule ι ℤ) (x_mem i) z
    use f p
    symm
    apply val_injective
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hp' : p.IsHomogeneous n := by
      rw [smul_eq_mul, mul_one] at hp
      exact hp
    let g := (algebraMap D L).comp ((into i).comp f)
    change algebraMap (MvPolynomial ι ℤ) L p = g p * algebraMap (MvPolynomial ι ℤ) L (X i ^ n)
    rw [map_pow, mul_comm]
    apply hom_eval_scale hp'
    · exact RingHom.congr_fun (RingHom.ext_int ((algebraMap (MvPolynomial ι ℤ) L).comp C) (g.comp C))
    · intro k
      change _ = _ * (into i (f (X k))).val
      by_cases h : k = i
      · rw [h, fi, map_one, val_one, mul_one]
      rw [fj ⟨k, h⟩, into_X, val_frac, mul_comm]
      exact (IsLocalization.mk'_spec _ _ _).symm

end

-- For transporting along PSpace.eq_proj.
structure Atlas (σ : Type) (S : Scheme.{0}) where
  U : σ → S.Opens
  r : (i : σ) → σ → Γ(S, U i)
  iso : ∀ i : σ, MvPolynomial { j : σ // j ≠ i } ℤ ≃+* Γ(S, U i)
  cover : ⨆ i, U i = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  r_self : ∀ i, r i i = 1
  iso_X : ∀ i j, iso i (X j) = r i j
  unit : ∀ i j x (hi : x ∈ U i), IsUnit (S.presheaf.germ _ x hi (r i j)) ↔ x ∈ U j
  cocycle : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j),
    (S.presheaf.germ _ x hi (r i j)) * (S.presheaf.germ _ x hj (r j k))
      = S.presheaf.germ _ x hi (r i k)

def sec (i j : ι) : Γ(Proj (homogeneousSubmodule ι ℤ), Proj.basicOpen (homogeneousSubmodule ι ℤ) (X i)) :=
  Proj.awayToSection (homogeneousSubmodule ι ℤ) _ (frac i j)

theorem cover :
    ⨆ i, Proj.basicOpen (homogeneousSubmodule ι ℤ) (X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨_, x_mem i⟩) ?_
  refine top_le_iff.mp ?_
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [← Int.cast_id (n := n), map_intCast]
    exact intCast_mem _ _
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

local instance (x : ProjectiveSpectrum (homogeneousSubmodule ι ℤ)) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime

private def φ (x : ProjectiveSpectrum (homogeneousSubmodule ι ℤ)) :
    ((Proj (homogeneousSubmodule ι ℤ)).presheaf.stalk x) ≃+* AtPrime (homogeneousSubmodule ι ℤ) x.asHomogeneousIdeal.toIdeal :=
  Proj.stalkIso' (homogeneousSubmodule ι ℤ) x

private theorem val_germ_sec (i j : ι) (x : ProjectiveSpectrum (homogeneousSubmodule ι ℤ))
    (h : x ∈ Proj.basicOpen (homogeneousSubmodule ι ℤ) (X i)) :
    (φ x ((Proj (homogeneousSubmodule ι ℤ)).presheaf.germ _ x h (sec i j))).val =
      IsLocalization.mk' _ (X j) (⟨X i, h⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  refine Eq.trans (congrArg val (Proj.stalkIso'_germ (homogeneousSubmodule ι ℤ) _ x h (sec i j))) ?_
  refine Eq.trans (ProjectiveSpectrum.Proj.awayToSection_apply _ (X i) (frac i j) ⟨x, h⟩) ?_
  rw [val_frac, IsLocalization.map_mk']
  rfl

theorem germ_sec_unit (i j : ι) (x : ProjectiveSpectrum (homogeneousSubmodule ι ℤ))
    (h : x ∈ Proj.basicOpen (homogeneousSubmodule ι ℤ) (X i)) :
    IsUnit ((Proj (homogeneousSubmodule ι ℤ)).presheaf.germ _ x h (sec i j)) ↔ x ∈ Proj.basicOpen (homogeneousSubmodule ι ℤ) (X j) := by
  rw [← isUnit_map_iff (φ x), ← isUnit_iff_isUnit_val,
    val_germ_sec, IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

def projAtlas : Atlas ι (Proj (homogeneousSubmodule ι ℤ)) where
  U i := Proj.basicOpen (homogeneousSubmodule ι ℤ) (X i)
  r := sec
  iso i := (RingEquiv.ofBijective (into i) (bijective_into i)).trans
    ((Proj.basicOpenIsoAway (homogeneousSubmodule ι ℤ) (X i) (x_mem i) Nat.one_pos).commRingCatIsoToRingEquiv)
  cover := cover
  affine i := Proj.isAffineOpen_basicOpen (homogeneousSubmodule ι ℤ) (X i) (x_mem i) Nat.one_pos
  r_self i := by rw [sec, frac_self, map_one]
  iso_X i j := congrArg (fun z ↦ Proj.awayToSection (homogeneousSubmodule ι ℤ) (X i) z) (into_X i j)
  unit := germ_sec_unit
  cocycle i j k x hi hj := by
    apply (φ x).injective
    apply val_injective
    erw [map_mul, val_mul, val_germ_sec, val_germ_sec, val_germ_sec,
        ← IsLocalization.mk'_mul, mul_comm (X j), IsLocalization.mk'_mul,
        IsLocalization.mk'_self, mul_one]

def atlas : Atlas ι (PSpace ι) :=
  (eq_proj ι).symm ▸ projAtlas

/-- Standard open subset of projective space. -/
def chart (i : ι) : (PSpace ι).Opens :=
  atlas.U i

/-- Standard ratio section `xⱼ/xᵢ` on `chart i`. -/
def ratio (i j : ι) : Γ(PSpace ι, chart i) :=
  atlas.r i j

/-- The sections of projective space on `chart i` form a polynomial ring. -/
def chartEquiv (i : ι) :
    MvPolynomial { j : ι // j ≠ i } ℤ ≃+* Γ(PSpace ι, chart i) :=
  atlas.iso i

variable (i j : ι)

theorem iSup_chart : ⨆ i : ι, chart i = ⊤ := atlas.cover

theorem exists_mem_chart (x : PSpace ι) : ∃ i, x ∈ chart i :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_chart]; exact trivial)

theorem isAffineOpen_chart : IsAffineOpen (chart i) := atlas.affine i

@[simp]
theorem ratio_self : ratio i i = 1 := atlas.r_self i

@[simp]
theorem chartEquiv_X (k : { j : ι // j ≠ i }) :
    chartEquiv i (X k) = ratio i k := atlas.iso_X i k

theorem isUnit_germ_ratio (x : PSpace ι) (hi : x ∈ chart i) :
    IsUnit ((PSpace ι).presheaf.germ _ x hi (ratio i j)) ↔ x ∈ chart j :=
  atlas.unit i j x hi

theorem germ_ratio_mul (k : ι) (x : PSpace ι) (hi : x ∈ chart i) (hj : x ∈ chart j) :
    (PSpace ι).presheaf.germ _ x hi (ratio i j) *
      (PSpace ι).presheaf.germ _ x hj (ratio j k)
    = (PSpace ι).presheaf.germ _ x hi (ratio i k) :=
  atlas.cocycle i j k x hi hj

theorem basicOpen_ratio : (PSpace ι).basicOpen (ratio i j) = chart i ⊓ chart j := by
  refine SetLike.ext fun x ↦ ?_
  constructor
  · intro h
    have hi := (PSpace ι).basicOpen_le _ h
    rw [Scheme.mem_basicOpen _ _ _ hi, isUnit_germ_ratio] at h
    exact ⟨hi, h⟩
  · intro h
    rw [Scheme.mem_basicOpen _ _ _ h.1, isUnit_germ_ratio]
    exact h.2

/-- Identification with the standard open and ratio on `Proj ℤ[xᵢ]`, made
precise as equality of triples (scheme, open, section). -/
theorem chart_ratio_eq_proj :
    (⟨PSpace ι, chart i, ratio i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U)) =
    ⟨Proj (homogeneousSubmodule ι ℤ), Proj.basicOpen (homogeneousSubmodule ι ℤ) (X i), Proj.awayToSection (homogeneousSubmodule ι ℤ) _
      (HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X _ _⟩,
        ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩ := by
  let t (S) (a : Atlas ι S) :=
    (⟨S, a.U i, a.r i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U))
  suffices ∀ (S : Scheme.{0}) (h : Proj (homogeneousSubmodule ι ℤ) = S),
      t S (h ▸ projAtlas) = t _ projAtlas from this _ (eq_proj ι).symm
  rintro _ rfl
  rfl

end AlgebraicGeometry.PSpace

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)

theorem hom_ext_chart {f g : T ⟶ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ chart i) (hg : ⊤ ≤ g ⁻¹ᵁ chart i)
    (h : ∀ j, j ≠ i → f.appLE _ ⊤ hf (ratio i j) = g.appLE _ ⊤ hg (ratio i j)) :
    f = g := by
  apply (isAffineOpen_chart i).appLE_hom_ext hf hg
  rw [← cancel_epi (chartEquiv i).toCommRingCatIso.hom]
  ext : 1
  apply ringHom_ext'
  · exact RingHom.ext_int _ _
  intro j
  change f.appLE _ _ _ (chartEquiv i (X j)) = g.appLE _ _ _ (chartEquiv i (X j))
  rw [chartEquiv_X]
  exact h _ j.2

theorem exists_hom_chart (v : ({ j : ι // j ≠ i }) → Γ(T, ⊤)) :
    ∃ f : T ⟶ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ chart i,
    ∀ j : ({ j : ι // j ≠ i }), f.appLE _ ⊤ hf (ratio i j) = v j := by
  obtain ⟨f, hf, h⟩ := (isAffineOpen_chart i).exists_appLE
    ((chartEquiv i).toCommRingCatIso.inv ≫
      CommRingCat.ofHom (eval₂Hom (Int.castRingHom _) v))
  refine ⟨f, hf, fun j ↦ ?_⟩
  rw [h, ← chartEquiv_X]
  change eval₂ _ _ ((chartEquiv i).symm (chartEquiv i _)) = _
  rw [RingEquiv.symm_apply_apply, eval₂_X]

section Relative
variable (S)

/-- Relative chart. -/
abbrev relChart : (S ⨯ PSpace ι).Opens :=
  (prod.snd : S ⨯ PSpace ι ⟶ _) ⁻¹ᵁ chart i

/-- Ratio section on the relative chart. -/
def relRatio (j : ι) : Γ(S ⨯ PSpace ι, relChart S i) :=
  (prod.snd : S ⨯ _ ⟶ _).app _ (ratio i j)

@[simp]
theorem relRatio_self : relRatio S i i = 1 := by
  rw [relRatio, ratio_self, map_one]

theorem basicOpen_relRatio (j : ι) :
    (S ⨯ PSpace ι).basicOpen (relRatio S i j) =
      relChart S i ⊓ relChart S j := by
  rw [relRatio, ← Scheme.preimage_basicOpen, basicOpen_ratio]
  rfl

theorem exists_mem_relChart (x : ↥(S ⨯ PSpace ι)) : ∃ i, x ∈ relChart S i :=
  exists_mem_chart ((prod.snd : S ⨯ PSpace ι ⟶ _) x)

theorem iSup_relChart : ⨆ i : ι, relChart S i = ⊤ :=
  top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr (exists_mem_relChart S x)

variable {S}

theorem appLE_relRatio (f : T ⟶ S ⨯ PSpace ι) (U : T.Opens)
    (hf : U ≤ f ⁻¹ᵁ relChart S i) (j : ι) :
    f.appLE _ _ hf (relRatio S i j) =
      (f ≫ prod.snd).appLE (chart i) U hf (ratio i j) := by
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE f prod.snd (chart i) U hf) (ratio i j)).symm

theorem hom_ext_relChart {f g : T ⟶ S ⨯ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ relChart S i) (hg : ⊤ ≤ g ⁻¹ᵁ relChart S i)
    (h₁ : f ≫ prod.fst = g ≫ prod.fst)
    (h₂ : ∀ j, j ≠ i → f.appLE _ ⊤ hf (relRatio S i j) =
        g.appLE _ ⊤ hg (relRatio S i j)) :
    f = g := by
  refine prod.hom_ext h₁ (hom_ext_chart i hf hg ?_)
  simp only [appLE_relRatio] at h₂
  exact h₂

theorem exists_hom_relChart (g : T ⟶ S) (v : ({ j : ι // j ≠ i }) → Γ(T, ⊤)) :
    ∃ f : T ⟶ S ⨯ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ relChart S i,
    f ≫ prod.fst = g ∧
    ∀ j : ({ j : ι // j ≠ i }), f.appLE _ _ hf (relRatio S i j) = v j := by
  obtain ⟨h, hh, hv⟩ := exists_hom_chart i v
  have hf : ⊤ ≤ prod.lift g h ⁻¹ᵁ relChart S i := by
    change ⊤ ≤ (prod.lift g h ≫ prod.snd) ⁻¹ᵁ chart i
    rwa [prod.lift_snd]
  refine ⟨_, hf, prod.lift_fst _ _, fun j ↦ ?_⟩
  erw [appLE_relRatio, Scheme.Hom.appLE_congr_hom (prod.lift_snd ..)]
  exact hv j

variable (S)


private def relChartMap : ((relChart S i)).toScheme ⟶ 𝔸(({ j : ι // j ≠ i }); S) :=
  AffineSpace.homOfVector (((relChart S i)).ι ≫ prod.fst)
    (fun j ↦ ((relChart S i)).topIso.inv (relRatio S i j))

private lemma relChartMap_over :
    relChartMap S i ≫ (𝔸(({ j : ι // j ≠ i }); S) ↘ S) = ((relChart S i)).ι ≫ prod.fst :=
  AffineSpace.homOfVector_over ..

private lemma relChartMap_coord (j : ({ j : ι // j ≠ i })) :
    (relChartMap S i).appTop (AffineSpace.coord S j) =
      ((relChart S i)).topIso.inv (relRatio S i j) :=
  AffineSpace.homOfVector_appTop_coord ..

private lemma relChartMap_iso : IsIso (relChartMap S i) := by
  refine isIso_of_yoneda_map_bijective _ fun Z ↦ ⟨?_, ?_⟩
  · intro f g h
    change f ≫ relChartMap S i = g ≫ relChartMap S i at h
    have hm (a : Z ⟶ (relChart S i)) : ⊤ ≤ (a ≫ ((relChart S i)).ι) ⁻¹ᵁ (relChart S i) :=
      fun x _ ↦ (a x).2
    rw [← cancel_mono ((relChart S i)).ι]
    apply hom_ext_relChart i (hm f) (hm g)
    · rw [Category.assoc, Category.assoc, ← relChartMap_over, ← Category.assoc,
        ← Category.assoc, h]
    · intro j hj
      have hz := congrArg (fun a ↦ Scheme.Hom.appTop a
        (AffineSpace.coord S (⟨j, hj⟩ : ({ j : ι // j ≠ i })))) h
      dsimp only at hz
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply, relChartMap_coord,
        ((relChart S i)).topIso_inv_eq_appLE, Scheme.Hom.appLE_appTop_apply,
        Scheme.Hom.appLE_appTop_apply] at hz
      exact hz
  · intro f
    obtain ⟨g, hg, h₁, h₂⟩ := exists_hom_relChart i (f ≫ (𝔸(({ j : ι // j ≠ i }); S) ↘ S))
      (fun j ↦ f.appTop (AffineSpace.coord S j))
    refine ⟨((relChart S i)).liftHom g hg, AffineSpace.hom_ext ?_ ?_⟩
    · rw [Category.assoc, relChartMap_over, ← Category.assoc, ((relChart S i)).liftHom_ι, h₁]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, relChartMap_coord,
        ((relChart S i)).topIso_inv_liftHom_appTop_apply, h₂ j]

/-- Identification of the relative chart with affine space. -/
def relChartIso : ((relChart S i)).toScheme ≅ 𝔸(({ j : ι // j ≠ i }); S) :=
  have := relChartMap_iso S i
  asIso (relChartMap S i)

theorem relChartIso_hom_over :
    (relChartIso S i).hom ≫ (𝔸(({ j : ι // j ≠ i }); S) ↘ S) = ((relChart S i)).ι ≫ prod.fst :=
  relChartMap_over S i

theorem relChartIso_hom_coord (j : ({ j : ι // j ≠ i })) :
    (relChartIso S i).hom.appTop (AffineSpace.coord S j) =
      ((relChart S i)).topIso.inv (relRatio S i j) :=
  relChartMap_coord S i j

/-- Inclusion of affine space in relative projective space. -/
def ofAffine : 𝔸(({ j : ι // j ≠ i }); S) ⟶ S ⨯ PSpace ι :=
  (relChartIso S i).inv ≫ ((relChart S i)).ι

instance : IsOpenImmersion (ofAffine S i) := by unfold ofAffine; infer_instance

@[simp]
theorem ofAffine_fst : ofAffine S i ≫ prod.fst = (𝔸(({ j : ι // j ≠ i }); S) ↘ S) := by
  rw [ofAffine, Category.assoc, ← relChartIso_hom_over, Iso.inv_hom_id_assoc]

@[simp] theorem opensRange_ofAffine : (ofAffine S i).opensRange = (relChart S i) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans ((relChart S i)).opensRange_ι

theorem preimage_ofAffine : ofAffine S i ⁻¹ᵁ (relChart S i) = ⊤ :=
  top_le_iff.mp fun x _ ↦ ((relChartIso S i).inv x).2

theorem ofAffine_ratio (j : ({ j : ι // j ≠ i })) :
    (ofAffine S i).appLE _ ⊤ (preimage_ofAffine S i).ge (relRatio S i j) =
      AffineSpace.coord S j := by
  unfold ofAffine
  rw [← Scheme.Hom.appLE_appTop _ _ _ ((relChart S i)).ι_preimage_self.ge, CommRingCat.comp_apply,
      ← ((relChart S i)).topIso_inv_eq_appLE, ← relChartIso_hom_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

theorem isAffineOpen_relChart [IsAffine S] : IsAffineOpen (relChart S i) :=
  IsAffine.of_isIso (relChartIso S i).hom

variable [IsAffine S]

/-- Relative chart coordinates on an affine base. -/
def relChartEquiv :
    MvPolynomial ({ j : ι // j ≠ i }) Γ(S, ⊤) ≃+* Γ(S ⨯ PSpace ι, (relChart S i)) :=
  ((Scheme.ΓSpecIso (.of _)).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine ({ j : ι // j ≠ i }) S).op ≪≫
    Scheme.Γ.mapIso (relChartIso S i).op ≪≫ ((relChart S i)).topIso).commRingCatIsoToRingEquiv

private lemma relChartEquiv_apply_aux (a) :
    ((relChart S i)).topIso.inv (relChartEquiv S i a) =
    (relChartIso S i).hom.appTop (eval₂ ((𝔸(({ j : ι // j ≠ i }); S) ↘ S)).appTop.hom (AffineSpace.coord S) a) := by
  change ((relChart S i)).topIso.inv (((relChart S i)).topIso.hom ((relChartIso S i).hom.appTop
    ((AffineSpace.isoOfIsAffine ({ j : ι // j ≠ i }) S).hom.appTop
      ((Scheme.ΓSpecIso _).inv a)))) = _
  rw [Iso.hom_inv_id_apply, AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.comp_apply,
    Iso.inv_hom_id_apply]
  rfl

@[simp]
theorem relChartEquiv_X (j : ({ j : ι // j ≠ i })) : relChartEquiv S i (X j) = relRatio S i j := by
  apply (ConcreteCategory.bijective_of_isIso ((relChart S i)).topIso.inv).1
  rw [relChartEquiv_apply_aux, eval₂_X, relChartIso_hom_coord]

theorem relChartEquiv_C (x : Γ(S, ⊤)) :
    relChartEquiv S i (C x) =
    (prod.fst : S ⨯ PSpace ι ⟶ _).appLE ⊤ (relChart S i) le_top x := by
  apply (ConcreteCategory.bijective_of_isIso ((relChart S i)).topIso.inv).1
  erw [relChartEquiv_apply_aux, eval₂_C]
  change (relChartIso S i).hom.appTop (((𝔸(({ j : ι // j ≠ i }); S) ↘ S)).appTop x) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, relChartIso_hom_over,
    ((relChart S i)).topIso_inv_eq_appLE, ← CommRingCat.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_top]

end Relative

section Spec

/-- Relative chart coordinates over `Spec R`. -/
def relChartSpecEquiv (R : CommRingCat.{0}) (i : ι) :
    MvPolynomial {j : ι // j ≠ i} R ≃+*
      Γ(Spec R ⨯ PSpace ι, relChart (Spec R) i) :=
  (mapEquiv _ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv).trans
    (relChartEquiv (Spec R) i)

@[simp] theorem relChartSpecEquiv_X (R : CommRingCat.{0}) (i : ι) (j : {j : ι // j ≠ i}) :
    relChartSpecEquiv R i (X j) = relRatio (Spec R) i j := by
  simp [relChartSpecEquiv]

theorem relChartSpecEquiv_C (R : CommRingCat.{0}) (i : ι) (x : R) :
    relChartSpecEquiv R i (C x) =
    (prod.fst : Spec R ⨯ PSpace ι ⟶ _).appLE ⊤ (relChart (Spec R) i)
      le_top ((Scheme.ΓSpecIso R).inv x) := by
  simp [relChartSpecEquiv, relChartEquiv_C]

end Spec

end AlgebraicGeometry.PSpace
end
end

/- Geo.Topos.Defs -/
section
/-!
# Sites presented by points; concrete model of sheaves

For Godement cohomology and its applications throughout OAI.NumberTheory.Transcendence, we use
sites with a specified jointly conservative family of points. The coverage then
needs no separate field: an object is covered iff all its point fibers are.

A sheaf is represented by sets at those points, with a notion of which families
on site objects ("charts") are sections. Besides being quite convenient for
manual proofs about stalks, this model lets us make inverse images, maps of
sites «over» points, Godement resolutions, etc. **strictly** functorial. This
is useful for computing cohomology on diagrams with minimal casting.

This file gives baseline data structures. Interop with standard mathlib site
notions is provided separately.
-/


namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v

/-- A category ("charts") with a collection of flat functors to sets ("points").
We'll give it the topology of covers detected by the points. -/
structure Site where
  Obj : Type u
  [cat : Category.{0} Obj]
  pt : Type u
  ptOver : Obj → pt → Type
  map {U V : Obj} (f : U ⟶ V) (p : pt) : ptOver U p → ptOver V p
  map_id {U : Obj} (p : pt) (x : ptOver U p) : map (𝟙 U) p x = x
  map_comp {U V W : Obj} (f : U ⟶ V) (g : V ⟶ W) (p : pt) (x : ptOver U p) :
    map (f ≫ g) p x = map g p (map f p x)
  inhabited (p : pt) : ∃ U, Nonempty (ptOver U p)
  refine_pair {p : pt} {U V : Obj} (x : ptOver U p) (y : ptOver V p) :
    ∃ (W : Obj) (z : ptOver W p) (f : W ⟶ U) (g : W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V : Obj} (f g : U ⟶ V) {p : pt} (x : ptOver U p) :
    map f p x = map g p x →
    ∃ (W : Obj) (z : ptOver W p) (i : W ⟶ U), map i p z = x ∧ i ≫ f = i ≫ g

instance (S : Site) : Category.{0} S.Obj := S.cat
@[simp] lemma Site.chart_id (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    S.map (𝟙 U) p x = x := S.map_id p x
@[simp] lemma Site.chart_comp (S : Site) {U V W : S.Obj} (f : U ⟶ V) (g : V ⟶ W) (p : S.pt) (x : S.ptOver U p) :
    S.map (f ≫ g) p x = S.map g p (S.map f p x) := S.map_comp f g p x

/-- Type of (possibly discontinuous) sections of `A` «over» `U`. -/
abbrev Site.Fam (S : Site) (A : S.pt → Type*) (U : S.Obj) :=
  ∀ p, S.ptOver U p → A p

/-- The structure of a sheaf with given stalks. -/
structure Sheets {S : Site.{u}} (A : S.pt → Type v) where
  Good {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U : S.Obj} {s : S.Fam A U} (h : ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))) : Good s
  exists_good {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Good s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Good s) (ht : Good t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)

namespace Sheets

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}

/-- Global section predicate. -/
def Global (a : Sheets A) (s : ∀ p, A p) : Prop :=
  ∀ U, a.Good (U := U) (fun p _ => s p)

def Map (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, a.Good s → b.Good (fun p x => f p (s p x))

def Map₂ (a : Sheets A) (b : Sheets B) (c : Sheets C) (f : ∀ p, A p → B p → C p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄,
    a.Good s → b.Good t → c.Good (fun p x => f p (s p x) (t p x))

structure Hom (a : Sheets A) (b : Sheets B) where
  app : ∀ p, A p → B p
  map : a.Map b app

theorem Hom.ext {a : Sheets A} {b : Sheets B} {f g : a.Hom b} (e : f.app = g.app) : f = g := by
  cases f; cases g; congr

instance {a : Sheets A} {b : Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p, A p → B p) :=
  ⟨Hom.app⟩

end Sheets

structure Sh (S : Site.{u}) where
  carrier : S.pt → Type v
  sheets : Sheets carrier

variable {S : Site}

instance {S : Site.{u}} : CoeFun (Sh.{u,v} S) (fun _ => S.pt → Type v) :=
  ⟨Sh.carrier⟩

abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets

/-- A geometric map of pointed sites. The `«over»` data specify the inverse
images of representables, on-the-nose on the stalks. -/
structure Geom (S : Site) (T : Site) where
  pt : S.pt → T.pt
  «over» (U : T.Obj) : Sheets (S := S) (fun p => T.ptOver U (pt p))
  map {U V : T.Obj} (f : U ⟶ V) :
    («over» U).Map («over» V) (fun p => T.map f (pt p))

class Sheets.Additive {A : S.pt → Type*} [∀ p, AddCommGroup (A p)] (a : Sheets A) : Prop where
  zero : a.Global (fun _ => 0)
  add : a.Map₂ a a (fun _ => (· + ·))
  neg : a.Map a (fun _ => (- ·))

instance {T : Site} : CoeFun (Geom S T) (fun _ => S.pt → T.pt) :=
  ⟨Geom.pt⟩


structure AbSh (S : Site.{u}) where
  stalk : S.pt → AddCommGrpCat.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive

instance (A : AbSh S) : A.sheets.Additive := A.additive

abbrev AbSh.toSh (A : AbSh S) : Sh S := ⟨_, A.sheets⟩

structure AbSh.Hom (A : AbSh S) (B : AbSh S) where
  app : ∀ p, A.stalk p →+ B.stalk p
  map : A.sheets.Map B.sheets (fun p => app p)

end OAI.NumberTheory.Transcendence
end

/- Geo.ModSh.Defs -/
section
/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/


namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)

instance (A : RingSh S) (p : S.pt) : CommRing (A.stalk p) := A.instCommRing p

instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩

structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)

instance {R : RingSh S} (M : ModSh R) (p : S.pt) : AddCommGroup (M.stalk p) := M.instAddCommGroup p
instance {R : RingSh S} (M : ModSh R) (p : S.pt) : Module (R p) (M.stalk p) := M.instModule p

instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩

namespace RingSh

variable (R : RingSh S)

abbrev Fam := S.Fam R
abbrev Raw := ∀ p, R p
abbrev Good {U : S.Obj} := R.sheets.Good (U := U)

instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg

/-- The regular module «over» a sheaf of rings. -/
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul

end RingSh

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

abbrev Fam := S.Fam M
abbrev Raw := ∀ p, M p
abbrev Good {U : S.Obj} := M.sheets.Good (U := U)

instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg

abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance

abbrev toSh : Sh S := ⟨_, M.sheets⟩

end ModSh

abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
abbrev RingSh.toSh (R : RingSh S) := R.self.toSh

/-- Morphism of sheaves of rings on the same site. -/
structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

/-- Morphism of modules «over» the same sheaf of rings. -/
structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

namespace RingSh.Hom

variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩

def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end RingSh.Hom

namespace ModSh.Hom

theorem ext {M N : ModSh R} {f g : M.Hom N} (e : f.stalk = g.stalk) : f = g := by
  cases f; cases g; congr

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩

def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end ModSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)

instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩

instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩

instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩

instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩

instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩

instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩

instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl

def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl

end ModSh.Hom

structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)

instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence
end

/- Geo.Topos.Basic -/
section
/-! Core API. Generation from a basis; chart and constant sheaves;
sections are maps from chart sheaves; abelian group structure. -/


namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Site

theorem refine_square (S : Site) {U V W : S.Obj} (f : V ⟶ U) (g : W ⟶ U)
    {p : S.pt} (x : S.ptOver V p) (y : S.ptOver W p) (h : S.map f p x = S.map g p y) :
    ∃ (Z : S.Obj) (z : S.ptOver Z p) (i : Z ⟶ V) (j : Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ i ≫ f = j ≫ g := by
  obtain ⟨Z, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨Z', z', k, rfl, e⟩ := S.refine_eq (i ≫ f) (j ≫ g) z (by simpa using h)
  exact ⟨Z', z', k ≫ i, k ≫ j, S.map_comp .., S.map_comp .., by simpa using e⟩

end Site

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}

namespace Sheets

lemma Good.congr {s t : S.Fam A U} (hs : a.Good s)
    (h : ∀ p x, s p x = t p x) : a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs

lemma Good.res {s : S.Fam A U} (hs : a.Good s) (f : V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs

lemma exists_good_over (a : Sheets A) {p : S.pt} (x : S.ptOver U p) (v : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : S.Fam A V, a.Good s ∧ s p y = v := by
  obtain ⟨W, z, t, ht, rfl⟩ := a.exists_good v
  obtain ⟨V, y, i, j, rfl, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, i, rfl, _, ht.res j, rfl⟩

lemma Map.id (a : Sheets A) : a.Map a (fun _ x => x) :=
  fun _ _ h => h

lemma Map.comp {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hg : b.Map c g) (hf : a.Map b f) : a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)

lemma Map.global {f : ∀ p, A p → B p} (hf : a.Map b f) {s : ∀ p, A p} (hs : a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)

/-- Maps injective on stalks reflect goodness. -/
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, j ≫ i, S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'

lemma ext {a a' : Sheets A} (h : ∀ U (s : S.Fam A U), a.Good s ↔ a'.Good s) :
    a = a' := by
  have e : @a.Good = @a'.Good := funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl

lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩

def id (a : Sheets A) : a.Hom a := ⟨_, Map.id _⟩

def Hom.comp (g : b.Hom c) (f : a.Hom b) : a.Hom c :=
  ⟨_, g.map.comp f.map⟩

@[simp] lemma id_app (a : Sheets A) (p : S.pt) (x : A p) : a.id p x = x := rfl
@[simp] lemma Hom.comp_app (g : b.Hom c) (f : a.Hom b) (p : S.pt) (x : A p) :
    g.comp f p x = g p (f p x) := rfl

/-- A basis of sections, not required to be local. -/
structure Basis (A : S.pt → Type*) where
  Basic {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Basic s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Basic s) (ht : Basic t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)

namespace Basis

variable (e : Basis A)

def Local (s : S.Fam A U) : Prop :=
  ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))

lemma local_of_basic {s : S.Fam A U} (h : e.Basic s) : e.Local s :=
  fun p x => ⟨U, x, 𝟙 U, S.map_id p x, e.res _ h⟩

lemma local_res {s : S.Fam A U} (h : e.Local s) (f : V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)) := by
  intro p x
  obtain ⟨W, y, g, he, hb⟩ := h p (S.map f p x)
  obtain ⟨Z, z, i, j, hx, _, sq⟩ := S.refine_square f g x y he.symm
  refine ⟨Z, z, i, hx, ?_⟩
  simpa only [← S.map_comp, sq] using e.res j hb

def generate : Sheets A where
  Good := e.Local
  res f _ h := e.local_res h f
  locality h p x := by
    obtain ⟨V, y, i, rfl, h'⟩ := h p x
    obtain ⟨W, z, j, rfl, hb⟩ := h' p y
    exact ⟨W, z, j ≫ i, S.map_comp .., by simpa using hb⟩
  exists_good v := by
    obtain ⟨U, x, s, hs, h⟩ := e.exists_basic v
    exact ⟨U, x, s, e.local_of_basic hs, h⟩
  local_eq hs ht _ x h := by
    obtain ⟨V, y, i, rfl, hsb⟩ := hs _ x
    obtain ⟨W, z, j, rfl, htb⟩ := e.local_res ht i _ y
    obtain ⟨Z, z', k, rfl, he⟩ := e.local_eq (e.res j hsb) htb z h
    exact ⟨Z, z', k ≫ j ≫ i, by simp, by simpa using he⟩

lemma good {s : S.Fam A U} (h : e.Basic s) : e.generate.Good s :=
  e.local_of_basic h

lemma map {f : ∀ p, A p → B p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, e.Basic s → b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, i, h', hb⟩ := hs p x
  exact ⟨V, y, i, h', h hb⟩

lemma map₂ (e' : Basis B) {f : ∀ p, A p → B p → C p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄, e.Basic s → e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f := by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V, y, i, rfl, hs'⟩ := hs p x
  obtain ⟨W, z, j, rfl, ht'⟩ := (ht.res i) p y
  exact ⟨W, z, j ≫ i, S.map_comp .., by simpa using h (e.res j hs') ht'⟩

end Basis

end Sheets

namespace Site

def chartBasis (S : Site) (U : S.Obj) : Sheets.Basis (S.ptOver U) where
  Basic {V} s := ∃ f : V ⟶ U, S.map f = s
  res g _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨g ≫ f, funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x := ⟨U, x, S.map (𝟙 U), ⟨𝟙 U, rfl⟩, S.map_id ..⟩
  local_eq hs ht _ x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, y, i, e, hi⟩ := S.refine_eq f g x h
    exact ⟨W, y, i, e, fun q z => by rw [← S.map_comp, ← S.map_comp, hi]⟩

def chart (S : Site) (U : S.Obj) : Sheets (S.ptOver U) :=
  (S.chartBasis U).generate

lemma chart_good (S : Site) {U V : S.Obj} (f : V ⟶ U) : (S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f, rfl⟩

lemma chart_good_id (S : Site) (U : S.Obj) :
    (S.chart U).Good (U := U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..

end Site

namespace Sheets

lemma Good.map {s : S.Fam A U} (hs : a.Good s) : (S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f, rfl⟩; exact hs.res f)

lemma Map.good {s : S.Fam A U} (hs : (S.chart U).Map a s) : a.Good s :=
  hs (S.chart_good_id U)

abbrev Sec (a : Sheets A) (U : S.Obj) := (S.chart U).Hom a

def mkSec (a : Sheets A) (s : S.Fam A U) (hs : a.Good s) : a.Sec U :=
  ⟨s, hs.map⟩

@[simp] lemma mkSec_app (s : S.Fam A U) (hs : a.Good s) :
    (a.mkSec s hs).app = s := rfl

lemma Hom.good (s : a.Sec U) : a.Good s :=
  s.map.good

def Hom.res (s : a.Sec U) (i : V ⟶ U) : a.Sec V :=
  a.mkSec _ (s.good.res i)

@[simp] lemma Hom.res_app (s : a.Sec U) (i : V ⟶ U) (p : S.pt) (x : S.ptOver V p) :
    s.res i p x = s p (S.map i p x) := rfl

def constBasis (S : Site) (X : Type*) : Basis (fun _ : S.pt => X) where
  Basic s := ∃ x : X, s = fun _ _ => x
  res _ _ hs := by obtain ⟨x, rfl⟩ := hs; exact ⟨x, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨U, y.some, fun _ _ => x, ⟨x, rfl⟩, rfl⟩
  local_eq hs ht _ x h := by
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    exact ⟨_, x, 𝟙 _, S.map_id .., fun _ _ => h⟩

def const (S : Site) (X : Type*) : Sheets (fun _ : S.pt => X) :=
  (constBasis S X).generate

lemma global_const {X : Type*} (S : Site) (x : X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x, rfl⟩

lemma map_from_const {X : Type*} {f : ∀ p, X → A p}
    (h : ∀ x, a.Global (fun p => f p x)) : (const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x, rfl⟩; exact h x U)

lemma map_const (S : Site) {X Y : Type*} (f : X → Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _

lemma map₂_const (S : Site) {X Y Z : Type*} (f : X → Y → Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact global_const S _ U)

abbrev Sections (a : Sheets A) := (const S Unit).Hom a

def mkGlobal (a : Sheets A) (s : ∀ p, A p) (hs : a.Global s) : a.Sections :=
  ⟨fun p _ => s p, map_from_const fun _ => hs⟩

@[simp] lemma mkGlobal_app (s : ∀ p, A p) (hs : a.Global s) (p : S.pt) :
    a.mkGlobal s hs p () = s p := rfl

lemma Hom.isGlobal (s : a.Sections) : a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())

end Sheets

def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩

def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩

def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩

namespace Sheets

instance const_additive (S : Site) (X : Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero := global_const S 0
  add := map₂_const S _
  neg := map_const S _

section

variable [∀ p, AddCommGroup (A p)]

lemma global_zero (a : Sheets A) [ha : a.Additive] : a.Global 0 := ha.zero
lemma good_zero (a : Sheets A) [a.Additive] (U : S.Obj) : a.Good (U := U) 0 :=
  a.global_zero U

variable [ha : a.Additive] {s t : S.Fam A U}

lemma Good.add (hs : a.Good s) (ht : a.Good t) : a.Good (s + t) := ha.add hs ht

lemma Good.neg (hs : a.Good s) : a.Good (-s) := ha.neg hs

lemma Good.sub (hs : a.Good s) (ht : a.Good t) : a.Good (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma Good.nsmul (hs : a.Good s) (n : ℕ) : a.Good (n • s) := by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs

lemma Good.zsmul (hs : a.Good s) (z : ℤ) : a.Good (z • s) := by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg

end

namespace Hom

lemma app_injective : Function.Injective (fun f : a.Hom b => f.app) := by
  intro f g h
  exact Hom.ext h

variable [∀ p, AddCommGroup (B p)] [b.Additive]

instance : Zero (a.Hom b) :=
  ⟨⟨0, fun _ _ _ => b.good_zero _⟩⟩
instance : Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
instance : Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩
instance : Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
instance : SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩
instance : SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

instance : AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : a.Hom b).app = 0 := rfl
@[simp] lemma add_app (f g : a.Hom b) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : a.Hom b) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : a.Hom b) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : a.Hom b) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : a.Hom b) : (z • f).app = z • f.app := rfl

end Hom

def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl

end Sheets

namespace AbSh

abbrev Sec (A : AbSh S) (U : S.Obj) := A.sheets.Sec U
abbrev Sections (A : AbSh S) := A.sheets.Sections

abbrev const (S : Site) (X : Type*) [AddCommGroup X] : AbSh S where
  stalk _ := AddCommGrpCat.of X
  sheets := Sheets.const S X
  additive := Sheets.const_additive S X

end AbSh

end OAI.NumberTheory.Transcendence
end

/- Geo.ModSh.Sections -/
section
/-!
# Rings and modules of sections

`A.Sec U` denotes sections «over» a chart, `A.Sections` global sections,
`A.Over a` sections «over» an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`@[implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/


namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}

class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))

class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))

instance [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩

variable {a : Sheets A} {b : Sheets B} {U : S.Obj}

section

variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]

lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'

lemma Global.smul {s : ∀ p, A p} {t : ∀ p, B p}
    (h : a.Global s) (h' : b.Global t) : b.Global (s • t) :=
  fun V ↦ hs.smul (h V) (h' V)

instance : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩

@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl

end

section

variable [∀ p, One (A p)] [∀ p, Mul (A p)]

lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one

lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U

variable [hm : a.HasMul]

lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'

lemma Global.mul {s t} (h : a.Global s) (h' : a.Global t) : a.Global (s * t) :=
  fun V ↦ hm.mul (h V) (h' V)

instance : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩

instance : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩

@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl

@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl

end

section

variable [∀ p, CommRing (A p)]

lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

instance [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩

lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n

lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n

@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl

variable [a.Additive] [a.HasMul]

instance : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
instance : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩

instance : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl

@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl

variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]

instance : Module (d.Hom a) (d.Hom b) where
  one_smul f := Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)

end

end Sheets

variable {R : RingSh S}

instance (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul

instance (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul

abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections

abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

namespace RingSh

variable (R)

/-- Evaluation of sections. -/
def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation on a chart. -/
abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x

/-- Precomposition of sections. -/
def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)

variable {R} {T : RingSh S}

def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := by apply Sheets.Hom.ext; funext x hx; exact map_one (f _)
  map_zero' := by apply Sheets.Hom.ext; funext x hx; exact map_zero (f _)
  map_add' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_add (f _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_mul (f _) _ _

def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _

def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _

end RingSh

namespace ModSh

variable (M : ModSh R)

def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x

def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)

variable {M} {N : ModSh R}

def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_add (f _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_smul (f _) _ _

def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _

def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _

end ModSh

namespace RingSh
variable (M : RingSh S)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : RingSh S}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end RingSh

namespace ModSh
variable (M : ModSh R)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : ModSh R}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end ModSh

instance (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _

instance (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _

/-- Constant sheaf of rings. -/
abbrev RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul

abbrev ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'

namespace RingSh.Equiv

variable {M : RingSh S} {N : RingSh S} {P : RingSh S}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl

def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := RingEquiv.ofBijective (f p) (h p)
  good := f.good

def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃+* N.Sec U :=
  f.over _

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end RingSh.Equiv

namespace ModSh.Equiv

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl

def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good

def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃ₗ[R.Sec U] N.Sec U :=
  f.over _

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end ModSh.Equiv

end OAI.NumberTheory.Transcendence
end

/- Geo.TopSite.Basic -/
section
/-!
# The site of opens of a topological space
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace

/-- Site of opens; take all classical points. -/
abbrev TopSite (X : Type) [TopologicalSpace X] : Site where
  Obj := Opens X
  pt := X
  ptOver U x := PLift (x ∈ U)
  map f _ hx := ⟨f.le hx.down⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited _ := ⟨⊤, ⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V, ⟨h.down, k.down⟩, inf_le_left.hom, inf_le_right.hom, rfl, rfl⟩
  refine_eq _ _ _ h _ := ⟨_, h, 𝟙 _, rfl, rfl⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Map to topological site induced by a continuous map. -/
abbrev TopSite.map (f : C(X, Y)) : Geom (TopSite X) (TopSite Y) where
  pt := f
  «over» U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := fun h => ⟨Opens.comap f U, h, fun _ h' => h', trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, rfl, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial

@[simp]
theorem TopSite.map_pt (f : C(X, Y)) : (TopSite.map f).pt = (f : X → Y) := rfl

section
variable {S : Site}

theorem TopSite.over_good (f : Geom S (TopSite X)) (U : Opens X) {V : S.Obj}
    (s : S.Fam (fun x => (TopSite X).ptOver U (f x)) V) : (f.over U).Good s := by
  refine (f.over U).locality fun x hx => ?_
  obtain ⟨W, y, t, ht, -⟩ := (f.over U).exists_good (s x hx)
  obtain ⟨Z, z, i, j, hi, -⟩ := S.refine_pair hx y
  refine ⟨Z, z, i, hi, ?_⟩
  have : (fun p hp => s p (S.map i p hp)) = (fun p hp => t p (S.map j p hp)) :=
    Subsingleton.elim _ _
  rw [this]
  exact (f.over U).res j ht

/-- Geometric maps to a topological site are determined on points. -/
theorem TopSite.geom_ext {f g : Geom S (TopSite X)} (h : ∀ x, f x = g x) : f = g := by
  have hf := TopSite.over_good f
  have hg := TopSite.over_good g
  rcases f with ⟨p, a, _⟩
  rcases g with ⟨q, b, _⟩
  obtain rfl : p = q := funext h
  suffices a = b by subst b; rfl
  funext U
  have hU : @(a U).Good = @(b U).Good := by
    funext V s
    exact propext ⟨fun _ => hg U s, fun _ => hf U s⟩
  revert hU
  cases a U
  cases b U
  exact (Sheets.mk.injEq ..).mpr

end

/-- Geometric maps between topological sites come from continuous maps. -/
theorem Geom.continuous (f : Geom (TopSite X) (TopSite Y)) : Continuous f := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, y, t, -⟩ := (f.over ⟨U, hU⟩).exists_good (p := x) ⟨hx⟩
  exact ⟨V, fun _ hy => (t _ ⟨hy⟩).down, V.isOpen, y.down⟩

theorem TopSite.map_bijective :
    Function.Bijective (TopSite.map : C(X, Y) → Geom _ _) :=
  ⟨fun _ _ h => ContinuousMap.coe_injective (congrArg Geom.pt h),
    fun g => ⟨⟨g, g.continuous⟩, geom_ext (fun _ => rfl)⟩⟩

end OAI.NumberTheory.Transcendence
end
end

/- Geo.TopSite.Reg -/
section
/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A

/-- Turn an eventually into an open neighborhood. -/
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩

theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx

theorem TopSite.exists_extend [∀ x, Nonempty (A x)] {U : Opens X}
    (s : (TopSite X).Fam A U) :
    ∃ t : ∀ x, A x, ∀ x h, t x = s x h := by
  classical
  refine ⟨fun x => if h : x ∈ U then s x ⟨h⟩ else Classical.ofNonempty, fun x h => ?_⟩
  exact dif_pos h.down

namespace Sheets

/-- The family `s` defines a section in a neighborhood of `x`. -/
def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)

/-- The family `s` is regular at every point of `W` (equivalently in an
unspecified open neighborhood of `W`). Note this is not the same as restricting
to `W`, if `W` isn't open. -/
def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

theorem Good.regOn (h : a.Good (U := U) (fun y _ => s y)) : a.RegOn U s :=
  fun _ hx => ⟨U, hx, h⟩

theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩

theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U := U) (fun y _ => s y) :=
  ⟨RegOn.good, Good.regOn⟩

theorem RegAt.exists_regOn (h : a.RegAt x s) :
    ∃ U : Opens X, x ∈ U ∧ a.RegOn U s :=
  let ⟨U, hx, hU⟩ := h
  ⟨U, hx, hU.regOn⟩

theorem RegAt.eventually (h : a.RegAt x s) : ∀ᶠ y in 𝓝 x, a.RegAt y s :=
  let ⟨_, hx, hU⟩ := h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy

theorem isOpen_regAt : IsOpen {x | a.RegAt x s} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx

theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)

theorem RegAt.congr (h : a.RegAt x s) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.RegAt x t := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (h.eventually.and hst)
  have hs : a.RegOn U s := fun _ hy => (hU _ hy).1
  refine ⟨U, hx, ?_⟩
  have he : (fun y (_ : PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good

theorem RegOn.congr (h : a.RegOn W s) (ho : IsOpen W) (hst : ∀ y ∈ W, s y = t y) :
    a.RegOn W t :=
  fun x hx => (h hx).congr ((show ∀ᶠ y in 𝓝 x, y ∈ W from ho.mem_nhds hx).mono hst)

theorem RegAt.eventuallyEq (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hut : a.RegOn U t := fun _ hy => (hU _ hy).2
  obtain ⟨V, hy, _, -, hV⟩ := a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩

theorem Good.exists_extend [∀ x, Nonempty (A x)] {r : (TopSite X).Fam A U} (hr : a.Good r) :
    ∃ s, a.RegOn U s ∧ ∀ y h, s y = r y h := by
  obtain ⟨s, he⟩ := TopSite.exists_extend r
  refine ⟨s, regOn_iff_good.mpr ?_, he⟩
  have : (fun y _ => s y) = r := funext fun y => funext (he y)
  rw [this]
  exact hr

theorem exists_regAt [∀ x, Nonempty (A x)] (a : TopSheets A) (v : A x) :
    ∃ s, a.RegAt x s ∧ s x = v := by
  obtain ⟨U, hx, r, hr, he⟩ := a.exists_good v
  obtain ⟨s, hs, hs'⟩ := hr.exists_extend
  exact ⟨s, hs hx.down, (hs' x hx).trans he⟩

theorem Global.regAt (h : a.Global s) (x : X) : a.RegAt x s := ⟨⊤, trivial, h ⊤⟩

theorem Global.regOn (h : a.Global s) (W : Set X) : a.RegOn W s := fun x _ => h.regAt x

theorem global_of_regAt (h : ∀ x, a.RegAt x s) : a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)

theorem global_iff_regAt : a.Global s ↔ ∀ x, a.RegAt x s :=
  ⟨fun h => h.regAt, global_of_regAt⟩

@[simp] theorem regOn_univ : a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)), fun h => h.regOn _⟩

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

theorem Map.regAt (hf : a.Map b f) (hs : a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U, hx, hU⟩ := hs
  ⟨U, hx, hf hU⟩

theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)

theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩

theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)

theorem Hom.regAt (F : a.Hom b) (hs : a.RegAt x s) : b.RegAt x (fun y => F y (s y)) :=
  F.map.regAt hs

theorem Hom.regOn (F : a.Hom b) (hs : a.RegOn W s) : b.RegOn W (fun y => F y (s y)) :=
  F.map.regOn hs

variable [∀ x, Nonempty (A x)]

theorem map_of_regAt (h : ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y))) :
    a.Map b f := by
  intro V s hs
  obtain ⟨s', hs', he⟩ := hs.exists_extend
  have he' : (fun y _ => s' y) = s := funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)

theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩

theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this

variable [∀ x, Nonempty (B x)]

theorem map₂_of_regAt
    (h : ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g := by
  intro V s r hs hr
  obtain ⟨s', hs', hse⟩ := hs.exists_extend
  obtain ⟨r', hr', hre⟩ := hr.exists_extend
  have hse' : (fun y _ => s' y) = s := funext fun y => funext (hse y)
  have hre' : (fun y _ => r' y) = r := funext fun y => funext (hre y)
  rw [← hse', ← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)

theorem map₂_iff_regAt :
    a.Map₂ b d g ↔
      ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y)) :=
  ⟨fun hg _ _ _ => hg.regAt, map₂_of_regAt⟩

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Additive.zero (a := a)).regAt x

theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Additive.zero (a := a)).regOn W

theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Additive.add (a := a)).regAt hs ht

theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Additive.neg (a := a)).regAt hs

theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

def regAtAddSubgroup (a : TopSheets A) [a.Additive] (x : X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegAt x s}
  add_mem' := RegAt.add
  zero_mem' := a.regAt_zero x
  neg_mem' := RegAt.neg

theorem RegAt.nsmul (hs : a.RegAt x s) (n : ℕ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).nsmul_mem hs n

theorem RegAt.zsmul (hs : a.RegAt x s) (n : ℤ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n

theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegAt x (f i)) : a.RegAt x (∑ i ∈ I, f i) :=
  (a.regAtAddSubgroup x).sum_mem h

theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Additive.add (a := a)).regOn hs ht

theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Additive.neg (a := a)).regOn hs

theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

def regOnAddSubgroup (a : TopSheets A) [a.Additive] (W : Set X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegOn W s}
  add_mem' := RegOn.add
  zero_mem' := a.regOn_zero W
  neg_mem' := RegOn.neg

theorem RegOn.nsmul (hs : a.RegOn W s) (n : ℕ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).nsmul_mem hs n

theorem RegOn.zsmul (hs : a.RegOn W s) (n : ℤ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).zsmul_mem hs n

theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegOn W (f i)) : a.RegOn W (∑ i ∈ I, f i) :=
  (a.regOnAddSubgroup W).sum_mem h

end Additive

end Sheets

/-- Data of a sheaf on a space by a predicate of regularity at a point.
Equivalently `TopSheets A` if all stalks are nonempty. -/
structure SheetGerms (A : X → Type*) where
  RegAt (x : X) (s : ∀ y, A y) : Prop
  congr {x s t} : RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  eventually {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  exists_regAt {x : X} (v : A x) : ∃ s, RegAt x s ∧ s x = v
  local_eq {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y

def Sheets.sheetGerms [∀ x, Nonempty (A x)] (a : TopSheets A) : SheetGerms A where
  RegAt := a.RegAt
  congr := Sheets.RegAt.congr
  eventually := Sheets.RegAt.eventually
  exists_regAt := a.exists_regAt
  local_eq := Sheets.RegAt.eventuallyEq

namespace SheetGerms

variable (g : SheetGerms A)

def sheets : TopSheets A where
  Good {U} s := ∀ x ∈ U, ∃ t, g.RegAt x t ∧ ∀ᶠ y in 𝓝 x, ∀ h, t y = s y h
  res f _ hs x hx := by
    obtain ⟨t, ht, he⟩ := hs x (f.le hx)
    exact ⟨t, ht, he.mono fun _ hy _ => hy _⟩
  locality h x hx := by
    obtain ⟨V, hy, f, -, hV⟩ := h x ⟨hx⟩
    obtain ⟨t, ht, he⟩ := hV x hy.down
    refine ⟨t, ht, ?_⟩
    filter_upwards [he, TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v := by
    obtain ⟨s, hs, he⟩ := g.exists_regAt v
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, ⟨hx⟩, fun y _ => s y,
      fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩, he⟩
  local_eq {U s t} hs ht x hx he := by
    obtain ⟨s', hs', hse⟩ := hs x hx.down
    obtain ⟨t', ht', hte⟩ := ht x hx.down
    have he' : s' x = t' x := by rw [hse.self_of_nhds hx, hte.self_of_nhds hx, he]
    obtain ⟨V, hy, hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V, ⟨hx.down, hy⟩, inf_le_left.hom, rfl, fun y hz => ?_⟩
    obtain ⟨hst, hss, htt⟩ := hV y hz.down.2
    rw [← hss, ← htt, hst]

@[simp]
theorem regAt_sheets {x : X} {s : ∀ y, A y} : g.sheets.RegAt x s ↔ g.RegAt x s := by
  constructor
  · rintro ⟨U, hx, hs⟩
    obtain ⟨t, ht, he⟩ := hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, hx, fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩⟩

def equiv [∀ x, Nonempty (A x)] : SheetGerms A ≃ TopSheets A where
  toFun := sheets
  invFun := Sheets.sheetGerms
  left_inv g := by
    have h : g.sheets.sheetGerms.RegAt = g.RegAt :=
      funext fun _ => funext fun _ => propext g.regAt_sheets
    cases g
    exact (SheetGerms.mk.injEq ..).mpr h
  right_inv _ := Sheets.eq_of_regAt fun _ _ => regAt_sheets _

end SheetGerms

end OAI.NumberTheory.Transcendence
end
end

/- Geo.Topos.Geom -/
section
/-!
# Inverse image along a geometric map

A map is specified by points-to-points and by the inverse image on charts
(«over» those points). To pull a sheaf back, compose on stalks; as generators,
use all composites with sections of the inverse images of charts.
-/


namespace OAI.NumberTheory.Transcendence
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}

/-- Lift two plots simultaneously along chart maps near matching elements. -/
lemma lift_pair {W : T.Obj}
    (u : (f.over U).Sec D) (v : (f.over V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.over W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.over W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.over U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.over V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', m ≫ l ≫ k, (f.over W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'

def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.over U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.over U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x (k ≫ i) (k ≫ j) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')

def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate

lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.over U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩

/-- Pullback generated by the sections «over» charts. -/
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.over U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)

lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)

lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.over U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩

lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.over U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']

lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)

lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.over U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)

lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)

instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg

def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩

def pullSec (s : a.Sec U) : (f.over U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩

def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)

@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl

def pullSh (F : Sh T) : Sh S := ⟨_, f.pullSheets F.sheets⟩

def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets

def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  «over» U := g.pullSheets (f.over U)
  map i := g.pull_map (f.map i)

def id (S : Site) : Geom S S where
  pt p := p
  «over» := S.chart
  map i := (S.chart_good i).map

/-- Extensionality. Step 1: point maps. Step 2: on charts the canonical comparison
is a map of sheaves (it is enough to check one direction). -/
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.over U).Map (g.over U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl

lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map

lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map

lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _

@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _

@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _

lemma comp_pt (g : Geom R S) (p : R.pt) : (f.comp g) p = f (g p) := rfl
lemma id_pt (p : T.pt) : id T p = p := rfl

end Geom

lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)

end OAI.NumberTheory.Transcendence
end

/- Geo.TopSite.Local -/
section
/-!
# Local API for inverse image, sections, constant sheaves
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace TopSite

theorem map_id : map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)

theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)

theorem chart_good (U : Opens X) {V : Opens X}
    (s : (TopSite X).Fam ((TopSite X).ptOver U) V) : ((TopSite X).chart U).Good s :=
  over_good (Geom.id (TopSite X)) U s

theorem over_eq_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).over U = (TopSite X).chart (Opens.comap f U) :=
  Sheets.eq_of_le fun _ _ _ => chart_good _ _

theorem pull_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).pullSheets ((TopSite Y).chart U) = (TopSite X).chart (Opens.comap f U) :=
  ((map f).pull_chart U).trans (over_eq_chart f U)

theorem pull_id {A : X → Type*} (a : TopSheets A) :
    (map (ContinuousMap.id X)).pullSheets a = a :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hs =>
    (map (ContinuousMap.id X)).pull_good (u := fun _ h => h) trivial hs

theorem pull_comp {A : Z → Type*} (f : C(Y, Z)) (g : C(X, Y)) (a : TopSheets A) :
    (map (f.comp g)).pullSheets a = (map g).pullSheets ((map f).pullSheets a) := by
  apply Sheets.eq_of_le
  apply Geom.from_pull
  intro U s V t _
  have ht : ((map g).pullSheets ((map f).over U)).Good t := by
    rw [over_eq_chart]
    erw [pull_chart g (Opens.comap f U)]
    exact chart_good _ _
  exact (map g).pull_map ((map f).pullSec s).map ht

end TopSite

namespace Sheets

section Pull

variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}

variable (f : C(X, Y))

theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h

theorem RegAt.pull {s : ∀ y, B y} (h : b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_, hx, hU⟩ := h
  ⟨_, hx, hU.pull f⟩

theorem RegOn.pull {s : ∀ y, B y} {W : Set Y} (h : b.RegOn W s) :
    ((TopSite.map f).pullSheets b).RegOn (f ⁻¹' W) (fun z => s (f z)) :=
  fun _ hz => (h hz).pull f

def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)

@[simp]
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl

variable {f}

theorem regAt_pull_iff [∀ y, Nonempty (B y)] {s : ∀ x, B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t, b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x, t (f z) = s z := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := b.exists_regAt (s x)
    exact ⟨t, ht, (ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t, ht, he⟩
    exact (ht.pull f).congr he

variable {m : ∀ x, B (f x) → A x}

theorem map_pull_iff [∀ y, Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s, b.RegAt (f x) s → a.RegAt x (fun z => m z (s (f z))) := by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))

theorem map_pull_iff_good :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ (V : Opens Y) (s : (TopSite Y).Fam B V), b.Good s →
        a.Good (U := Opens.comap f V) (fun x hx => m x (s (f x) hx)) := by
  constructor
  · exact fun h _ _ hs => h (hs.pull f)
  · intro h
    apply Geom.from_pull
    intro V s
    rw [TopSite.over_eq_chart]
    exact (h _ _ s.good).map

end Pull

section Good

variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}

theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩

theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩

theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm

/-- Reflection of the section property along `f` inducing the final
topology on `U`. -/
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)

end Good

end Sheets

namespace TopSite

abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev subtype (W : Set X) := map (val W)

end TopSite

namespace Sheets

section Subtype

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Restriction to a subspace. -/
abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a

theorem RegOn.global_onSet {s : ∀ x, A x} {W : Set X} (h : a.RegOn W s) :
    (a.onSet W).Global (fun x => s x) :=
  global_of_regAt fun x => (h x.property).pull (TopSite.val W)

theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho

theorem regOn_iff_global_onSet {W : Set X} (ho : IsOpen W) {s : ∀ x, A x} :
    a.RegOn W s ↔ (a.onSet W).Global (fun x => s x) :=
  (regOn_iff_good (U := ⟨W, ho⟩)).trans good_iff_global_onSet

def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp]
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end Subtype

section Const

variable {R : Type*}

theorem regAt_const_iff {x : X} {s : X → R} :
    (const (TopSite X) R).RegAt x s ↔ ∀ᶠ y in 𝓝 x, s y = s x :=
  let h := (global_const (TopSite X) (s x)).regAt x
  ⟨fun hs => hs.eventuallyEq h rfl, fun hs => h.congr (hs.mono fun _ => Eq.symm)⟩

theorem global_const_iff {s : X → R} :
    (const (TopSite X) R).Global s ↔ IsLocallyConstant s := by
  rw [global_iff_regAt, IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_const_iff

theorem onSet_const (W : Set X) :
    (const (TopSite X) R).onSet W = const (TopSite W) R :=
  (TopSite.subtype W).pull_const R

theorem good_const_iff {U : Opens X} {s : (TopSite X).Fam (fun _ => R) U} :
    (const (TopSite X) R).Good s ↔
      IsLocallyConstant (fun x : U => s x ⟨x.property⟩) := by
  rw [good_iff_global_onSet, onSet_const, global_const_iff]
  rfl

end Const

section Extension

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Create a section from a family regular on an open set. -/
def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good

@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl

namespace Hom

variable [∀ x, Zero (A x)] (s : a.Sec U)

open Classical in
/-- Extend a section as a family on the whole space, by zero (of course, not
necessarily regular outside its domain). -/
def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0

@[simp]
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dif_pos h

@[simp]
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dif_neg h

theorem regOn_extend : a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)

@[simp]
theorem sec_extend : s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)

theorem extend_injective : Function.Injective (extend (a := a) (U := U)) := by
  intro s t e
  refine Hom.ext (funext fun x => funext fun h => ?_)
  exact (s.extend_of_mem h.down).symm.trans ((congrFun e x).trans (t.extend_of_mem h.down))

end Hom

section

variable [∀ x, AddCommGroup (A x)] [a.Additive]

@[simp]
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx

@[simp]
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]

def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add

@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl

end

end Extension

section Local

variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}

/-- Regularity at the image point can be checked after an open (at
the source point) base change. -/
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))

theorem Map.exists_lift_regAt (hm : a.Map b m) [∀ x, Nonempty (A x)]
    {t : ∀ x, B x} (ht : b.RegAt x t) (v : A x) (hv : m x v = t x) :
    ∃ s, a.RegAt x s ∧ s x = v ∧ ∀ᶠ z in 𝓝 x, m z (s z) = t z := by
  obtain ⟨s, hs, rfl⟩ := a.exists_regAt v
  exact ⟨s, hs, rfl, (hm.regAt hs).eventuallyEq ht hv⟩

theorem Map.reflect_regAt (hm : a.Map b m)
    (hi : ∀ᶠ z in 𝓝 x, Function.Injective (m z))
    (h : b.RegAt x (fun z => m z (s z))) :
    a.RegAt x s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, -, he⟩ := hm.exists_lift_regAt h (s x) rfl
  exact ht.congr ((hi.and he).mono fun _ hz => hz.1 hz.2)

end Local

end Sheets

end OAI.NumberTheory.Transcendence
end
end

/- Geo.ModSh.Top -/
section
/-!
# Modules on ordinary ringed spaces

Here `M : ModSh R`, `R : RingSh (TopSite X)` where `X` is a space.
For `s : M.Raw` (an arbitrary assignment of a stalk element to each point),
we have

* `M.RegAt x s`, regularity at a point
* `M.RegOn W s`, regularity on **a neighborhood** of a set
* `M.HomRegOn N W f`, a stalkwise linear map sends regular germs to
  regular germs at each point of `W`. Beware: this is a pointwise condition;
  e.g. even for a singleton it does *not* transport to a neighborhood
  in general. Typically take `W` open.
* `ModSh.GermData` for constructing sheaves from a regularity predicate.
-/


namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U V : Opens X} {W : Set X}

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
variable {a : TopSheets A} {b : TopSheets B} {s t : ∀ x, A x}

section

variable [∀ x, SMul (A x) (B x)] [hs : a.HasSMul b] {m : ∀ x, B x}

lemma RegAt.smul (h : a.RegAt x s) (h' : b.RegAt x m) : b.RegAt x (s • m) :=
  hs.smul.regAt h h'

lemma RegOn.smul (h : a.RegOn W s) (h' : b.RegOn W m) : b.RegOn W (s • m) :=
  hs.smul.regOn h h'

end

section

variable [∀ x, One (A x)] [∀ x, Mul (A x)]

lemma regAt_one (a : TopSheets A) [a.HasMul] (x : X) : a.RegAt x 1 :=
  a.global_one.regAt x

lemma regOn_one (a : TopSheets A) [a.HasMul] (W : Set X) : a.RegOn W 1 :=
  a.global_one.regOn W

variable [hm : a.HasMul]

lemma RegAt.mul (h : a.RegAt x s) (h' : a.RegAt x t) : a.RegAt x (s * t) :=
  hm.mul.regAt h h'

lemma RegOn.mul (h : a.RegOn W s) (h' : a.RegOn W t) : a.RegOn W (s * t) :=
  hm.mul.regOn h h'

end

section

variable [∀ x, CommRing (A x)]

def regAtSubring (a : TopSheets A) [a.Additive] [a.HasMul] (x : X) :
    Subring (∀ x, A x) where
  __ := a.regAtAddSubgroup x
  mul_mem' := RegAt.mul
  one_mem' := a.regAt_one x

def regOnSubring (a : TopSheets A) [a.Additive] [a.HasMul] (W : Set X) :
    Subring (∀ x, A x) where
  __ := a.regOnAddSubgroup W
  mul_mem' := RegOn.mul
  one_mem' := a.regOn_one W

variable [a.Additive] [a.HasMul]

lemma RegAt.pow (h : a.RegAt x s) (n : ℕ) : a.RegAt x (s ^ n) :=
  (a.regAtSubring x).pow_mem h n

lemma RegOn.pow (h : a.RegOn W s) (n : ℕ) : a.RegOn W (s ^ n) :=
  (a.regOnSubring W).pow_mem h n

end

section

variable [∀ x, CommRing (A x)] [a.HasMul]

lemma RegAt.exists_inv (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∃ t, a.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨b, e⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt b
  exact ⟨t, ht, (h.mul ht).eventuallyEq (a.regAt_one x) e⟩

lemma RegAt.eventually_isUnit (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨_, _, e⟩ := h.exists_inv hu
  exact e.mono fun _ h' ↦ isUnit_iff_exists_inv.mpr ⟨_, h'⟩

lemma RegAt.of_smul [∀ x, AddCommGroup (B x)] [∀ x, Module (A x) (B x)]
    [a.HasSMul b] {m : ∀ x, B x} (hm : b.RegAt x (s • m)) (h : a.RegAt x s)
    (hu : IsUnit (s x)) : b.RegAt x m := by
  obtain ⟨t, ht, e⟩ := h.exists_inv hu
  refine (ht.smul hm).congr (e.mono fun y hy ↦ ?_)
  change t y • s y • m y = _
  rw [← mul_smul, mul_comm, hy, one_smul]

lemma RegAt.units_inv {u : (∀ x, A x)ˣ} (h : a.RegAt x u) : a.RegAt x ↑(u⁻¹) := by
  refine RegAt.of_smul ?_ h (u.isUnit.map (Pi.evalRingHom A x))
  rw [smul_eq_mul, Units.mul_inv]
  exact a.regAt_one x

lemma RegOn.units_inv {u : (∀ x, A x)ˣ} (h : a.RegOn W u) : a.RegOn W ↑(u⁻¹) :=
  fun _ hy ↦ (h hy).units_inv

end

lemma RegOn.sec_apply (h : a.RegOn U s) (x : X) (hx) :
    h.sec x hx = s x := rfl

/-- Reflection of regularity by an injective family of maps. -/
lemma regAt_reflect [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (hs : b.RegAt x (fun y ↦ f y (s y))) :
    a.RegAt x s := by
  obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
  apply ht.congr
  filter_upwards [hi, (hf ht).eventuallyEq hs (congrArg _ e)] with y h h' using h h'

lemma good_of_regAt [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ x ∈ U, ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    {r : (TopSite X).Fam A U} (hr : a.Good r) :
    b.Good (fun y h ↦ f y (r y h)) := by
  obtain ⟨t, ht, e⟩ := hr.exists_extend
  have h : b.RegOn U (fun y ↦ f y (t y)) := fun y hy ↦ hf y hy (ht hy)
  exact h.good.congr (fun y hy ↦ congrArg (f y) (e y hy))

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W
lemma regAt_one (x : X) : M.RegAt x 1 := M.sheets.regAt_one x
lemma regOn_one (W : Set X) : M.RegOn W 1 := M.sheets.regOn_one W

lemma regAt_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ I, s i) :=
  Sheets.regAt_sum h

lemma regOn_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegOn W (s i)) :
    M.RegOn W (∑ i ∈ I, s i) :=
  Sheets.regOn_sum h

variable {M} {N : RingSh (TopSite X)} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

lemma Hom.regOn (f : M.Hom N) (h : M.RegOn W s) : N.RegOn W (f.rawMap s) :=
  f.good.regOn h

end RingSh

namespace ModSh

variable (M : ModSh R)

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W

lemma regAt_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ I, s i) :=
  Sheets.regAt_sum h

lemma regOn_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegOn W (s i)) :
    M.RegOn W (∑ i ∈ I, s i) :=
  Sheets.regOn_sum h

variable {M} {N : ModSh R} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

lemma Hom.regOn (f : M.Hom N) (h : M.RegOn W s) : N.RegOn W (f.rawMap s) :=
  f.good.regOn h

end ModSh

namespace ModSh

/-- Preservation of regularity on a set. Typically take `W` open; see caveat above. -/
def HomRegOn (M : ModSh R) (N : ModSh R) (W : Set X)
    (f : ∀ x, M x →ₗ[R x] N x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, M.RegAt x s → N.RegAt x (fun y ↦ f y (s y))

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

lemma Hom.homRegOn (f : M.Hom N) (W : Set X) : M.HomRegOn N W f :=
  fun _ _ _ h ↦ f.regAt h

lemma homRegOn_id (M : ModSh R) (W : Set X) :
    M.HomRegOn M W (fun _ ↦ .id) :=
  (Hom.id M).homRegOn W

lemma homRegOn_zero (M : ModSh R) (N : ModSh R) (W : Set X) :
    M.HomRegOn N W 0 :=
  (0 : M.Hom N).homRegOn W

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

lemma regOn (hs : M.RegOn W s) : N.RegOn W (fun y ↦ f y (s y)) :=
  fun _ hy ↦ hf hy (hs hy)

lemma mono {W' : Set X} (h : W' ⊆ W) : M.HomRegOn N W' f :=
  fun _ hx _ h' ↦ hf (h hx) h'

lemma add (hg : M.HomRegOn N W g) : M.HomRegOn N W (f + g) :=
  fun _ hx _ h ↦ (hf hx h).add (hg hx h)

lemma neg : M.HomRegOn N W (-f) :=
  fun _ hx _ h ↦ (hf hx h).neg

lemma sub (hg : M.HomRegOn N W g) : M.HomRegOn N W (f - g) :=
  fun _ hx _ h ↦ (hf hx h).sub (hg hx h)

lemma smul {a : R.Raw} (ha : R.RegOn W a) : M.HomRegOn N W (a • f) :=
  fun _ hx _ h ↦ (ha hx).smul (hf hx h)

lemma comp {g : ∀ x, P x →ₗ[R x] M x} (hg : P.HomRegOn M W g) :
    P.HomRegOn N W (fun x ↦ (f x).comp (g x)) :=
  fun _ hx _ h ↦ hf hx (hg hx h)

lemma congr (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegOn N W g := by
  intro x hx s hs
  exact (hf hx hs).congr ((h x hx).mono fun y e ↦ DFunLike.congr_fun e (s y))

lemma congr_of_isOpen (ho : IsOpen W) (h : ∀ y ∈ W, f y = g y) : M.HomRegOn N W g :=
  hf.congr fun _ hx ↦ mem_of_superset (ho.mem_nhds hx) (fun _ hy ↦ h _ hy)

lemma reflect (hx : x ∈ W) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (h : N.RegAt x (fun y ↦ f y (s y))) : M.RegAt x s :=
  Sheets.regAt_reflect (hf hx) hi h

omit hf

lemma symm {e : ∀ x, M x ≃ₗ[R x] N x}
    (h : M.HomRegOn N W (fun x ↦ (e x).toLinearMap)) :
    N.HomRegOn M W (fun x ↦ (e x).symm.toLinearMap) :=
  fun _ hx _ hs ↦ h.reflect hx (Eventually.of_forall fun y ↦ (e y).injective)
    (hs.congr (Eventually.of_forall fun y ↦ ((e y).apply_symm_apply _).symm))

lemma good (h : M.HomRegOn N U f) {s : M.Fam U} (hs : M.Good s) :
    N.Good (fun y hy ↦ f y (s y hy)) :=
  Sheets.good_of_regAt (f := fun x ↦ f x) (fun _ hx _ ht ↦ h hx ht) hs

/-- Induced map on sections. -/
def sec (h : M.HomRegOn N U f) : M.Sec U →ₗ[R.Sec U] N.Sec U where
  toFun s := N.sheets.mkSec _ (h.good s.good)
  map_add' s t := by apply Sheets.Hom.ext; funext x hx; exact map_add (f _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_smul (f _) _ _

@[simp]
lemma sec_apply (h : M.HomRegOn N U f) (s : M.Sec U) (x : X) (hx) :
    h.sec s x hx = f x (s x hx) := rfl

def hom (h : M.HomRegOn N Set.univ f) : M.Hom N :=
  ⟨f, Sheets.map_of_regAt fun _ _ ht ↦ h (Set.mem_univ _) ht⟩

@[simp] lemma hom_stalk (h : M.HomRegOn N Set.univ f) : h.hom.stalk = f := rfl

end HomRegOn
end ModSh

structure RingSh.GermData (A : X → Type*) [∀ x, CommRing (A x)] extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  one {p} : RegAt p 1
  mul {p s t} : RegAt p s → RegAt p t → RegAt p (s * t)

structure ModSh.GermData (R : RingSh (TopSite X)) (A : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
    extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  smul {p a s} : R.RegAt p a → RegAt p s → RegAt p (a • s)

variable {A : X → Type*}

lemma SheetGerms.additive_mk [∀ x, AddCommGroup (A x)] (d : SheetGerms A)
    (zero : ∀ x, d.RegAt x 0)
    (add : ∀ x s t, d.RegAt x s → d.RegAt x t → d.RegAt x (s+t))
    (neg : ∀ x s, d.RegAt x s → d.RegAt x (-s)) :
    d.sheets.Additive where
  zero := Sheets.global_of_regAt fun x ↦ d.regAt_sheets.mpr (zero x)
  add := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (add _ _ _ (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))
  neg := Sheets.map_of_regAt fun _ _ h ↦ d.regAt_sheets.mpr (neg _ _ (d.regAt_sheets.mp h))

namespace RingSh.GermData

variable [∀ x, CommRing (A x)] (d : RingSh.GermData A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasMul : d.sheets.HasMul where
  one := Sheets.global_of_regAt fun _ ↦ d.regAt_sheets.mpr d.one
  mul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.mul (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))

abbrev ringSh : RingSh (TopSite X) where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_one := d.hasMul.one _
  good_mul := fun h h' ↦ d.hasMul.mul h h'

@[simp] lemma regAt_ringSh {s : ∀ x, A x} : d.ringSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end RingSh.GermData

namespace ModSh.GermData

variable [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
  (d : ModSh.GermData R A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasSMul : R.sheets.HasSMul d.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.smul h (d.regAt_sheets.mp h'))

abbrev modSh : ModSh R where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_smul := fun h h' ↦ d.hasSMul.smul h h'

@[simp] lemma regAt_modSh {s : ∀ x, A x} : d.modSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end ModSh.GermData

end OAI.NumberTheory.Transcendence
end

/- Geo.Proj.Line -/
section
/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/


namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

structure LineBundle (R : RingSh (TopSite X)) where
  sheets : TopSheets (fun x : X => R x)
  trivialization (x : X) :
    ∃ u : R.Rawˣ, ∀ᶠ y in 𝓝 x, ∀ s, sheets.RegAt y s ↔ R.RegAt y (↑(u⁻¹) * s)

namespace LineBundle

abbrev RegAt (L : LineBundle R) (x : X) (s : R.Raw) := L.sheets.RegAt x s
def RegOn (L : LineBundle R) (W : Set X) (s : R.Raw) := ∀ ⦃x⦄, x ∈ W → L.RegAt x s
def Reg (L : LineBundle R) (s : R.Raw) := ∀ x, L.RegAt x s

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem exists_frame (L : LineBundle R) (x : X) : ∃ u : R.Rawˣ, L.RegAt x u := by
  obtain ⟨u, hu⟩ := L.trivialization x
  refine ⟨u, (hu.self_of_nhds u).mpr ?_⟩
  rw [Units.inv_mul]
  exact R.regAt_one x

theorem RegAt.left_mul (hs : L.RegAt x s) (ht : R.RegAt x t) :
    L.RegAt x (t * s) := by
  obtain ⟨u, hu⟩ := L.trivialization x
  apply (hu.self_of_nhds _).mpr
  rw [mul_left_comm]
  exact ht.mul ((hu.self_of_nhds _).mp hs)

theorem isUnit_apply (u : R.Rawˣ) (x : X) : IsUnit (u.val x) :=
  u.isUnit.map (Pi.evalRingHom R x)

theorem RegAt.mul_frame_iff (hu : L.RegAt x u) :
    L.RegAt x (s * u.val) ↔ R.RegAt x s :=
  ⟨Sheets.regAt_reflect (f := fun y z => z * u.val y) (fun _ => hu.left_mul)
    (Eventually.of_forall fun y => (isUnit_apply u y).isRegular.right),
    hu.left_mul⟩

theorem RegAt.frame_iff (hu : L.RegAt x u) :
    L.RegAt x s ↔ R.RegAt x (↑(u⁻¹) * s) := by
  rw [← hu.mul_frame_iff, mul_comm _ u.val, Units.mul_inv_cancel_left]

theorem RegAt.eventually (h : L.RegAt x s) : ∀ᶠ y in 𝓝 x, L.RegAt y s :=
  Sheets.RegAt.eventually h

theorem RegAt.congr (h : L.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) :
    L.RegAt x t :=
  Sheets.RegAt.congr h e

theorem RegAt.exists_regOn (h : L.RegAt x s) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ L.RegOn U s :=
  Sheets.RegAt.exists_regOn h

theorem ext (h : ∀ x s, L.RegAt x s ↔ M.RegAt x s) : L = M := by
  have : L.sheets = M.sheets := Sheets.eq_of_regAt h
  cases L; cases M; exact (LineBundle.mk.injEq ..).mpr this

theorem ext_frame (h : ∀ x, ∃ u : R.Rawˣ, L.RegAt x u ∧ M.RegAt x u) : L = M :=
  ext fun x _ =>
    let ⟨_, h₁, h₂⟩ := h x
    h₁.frame_iff.trans h₂.frame_iff.symm

@[simp] theorem regAt_zero (L : LineBundle R) (x : X) : L.RegAt x 0 := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_zero]
  exact R.regAt_zero x

theorem RegAt.add (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s + t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_add]
  exact (hu.frame_iff.mp hs).add (hu.frame_iff.mp ht)

theorem RegAt.neg (hs : L.RegAt x s) : L.RegAt x (-s) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_neg]
  exact (hu.frame_iff.mp hs).neg

instance (L : LineBundle R) : L.sheets.Additive where
  zero := Sheets.global_of_regAt (L.regAt_zero)
  add := Sheets.map₂_of_regAt fun _ _ _ => RegAt.add
  neg := Sheets.map_of_regAt fun _ _ => RegAt.neg

instance (L : LineBundle R) : R.sheets.HasSMul L.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' => RegAt.left_mul h' h

theorem RegAt.sub (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s - t) :=
  Sheets.RegAt.sub hs ht

theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.RegAt x (f i)) : L.RegAt x (∑ i ∈ I, f i) :=
  Sheets.regAt_sum h

abbrev toMod (L : LineBundle R) : ModSh R where
  stalk := R
  sheets := L.sheets
  good_zero := L.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := Sheets.Good.smul

@[simp] theorem toMod_regAt : L.toMod.RegAt x s ↔ L.RegAt x s := Iff.rfl
@[simp] theorem toMod_regOn : L.toMod.RegOn U s ↔ L.RegOn U s := Iff.rfl

instance : One (LineBundle R) :=
  ⟨⟨R.sheets, fun _ => ⟨1, Eventually.of_forall fun _ _ => by
    rw [inv_one, Units.val_one, one_mul]⟩⟩⟩

@[simp] theorem toMod_one : (1 : LineBundle R).toMod = R.self := rfl
@[simp] theorem one_regAt : (1 : LineBundle R).RegAt x s ↔ R.RegAt x s := Iff.rfl
@[simp] theorem one_regOn : (1 : LineBundle R).RegOn U s ↔ R.RegOn U s := Iff.rfl

theorem regAt_one (R : RingSh (TopSite X)) (x : X) :
    (1 : LineBundle R).RegAt x 1 :=
  R.regAt_one x

/-- Local frames with regular transition functions define a line. -/
structure Atlas (R : RingSh (TopSite X)) where
  Frame (x : X) (u : R.Rawˣ) : Prop
  eventually {x : X} {u : R.Rawˣ} : Frame x u → ∀ᶠ y in 𝓝 x, Frame y u
  cover (x : X) : ∃ u, Frame x u
  compat {x : X} {u v : R.Rawˣ} : Frame x u → Frame x v → R.RegAt x (↑(u⁻¹) * v.val)

def atlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x u
  eventually := RegAt.eventually
  cover := L.exists_frame
  compat hu hv := hu.frame_iff.mp hv

namespace Atlas

section

variable (a : Atlas R) (N : ModSh R)

def Twisted (x : X) (n : N.Raw) : Prop :=
  ∃ u, a.Frame x u ∧ N.RegAt x ((u⁻¹).val • n)

variable {a} {N}

theorem twisted_iff {n : N.Raw} (hu : a.Frame x u) :
    a.Twisted N x n ↔ N.RegAt x ((u⁻¹).val • n) := by
  refine ⟨?_, fun h => ⟨u, hu, h⟩⟩
  rintro ⟨v, hv, h⟩
  have := (a.compat hu hv).smul h
  rwa [← mul_smul, mul_assoc, Units.mul_inv, mul_one] at this

variable (a) (N)

def twistData : ModSh.GermData R N where
  RegAt := a.Twisted N
  congr h e := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, h.congr (e.mono fun y hy =>
      congrArg (fun z : N y => (u⁻¹).val y • z) hy)⟩
  eventually h := by
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [a.eventually hu, h.eventually] with _ h₁ h₂ using ⟨u, h₁, h₂⟩
  exists_regAt {x} z := by
    obtain ⟨u, hu⟩ := a.cover x
    obtain ⟨w, hw⟩ := MulAction.surjective (isUnit_apply u x).unit z
    obtain ⟨n, hn, rfl⟩ := N.exists_regAt w
    exact ⟨u.val • n, ⟨u, hu, by rwa [← mul_smul, Units.inv_mul, one_smul]⟩, hw⟩
  local_eq h h' e := by
    obtain ⟨u, hu, h⟩ := h
    exact (h.eventuallyEq ((twisted_iff hu).mp h')
      (by rw [Pi.smul_apply', Pi.smul_apply', e])).mono fun y hy =>
        MulAction.injective (isUnit_apply (u⁻¹) y).unit hy
  zero {x} := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, hu, by rw [smul_zero]; apply N.regAt_zero⟩
  add h h' := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_add]; exact h.add ((twisted_iff hu).mp h')⟩
  neg h := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_neg]; exact h.neg⟩
  smul h h' := by
    obtain ⟨u, hu, h'⟩ := h'
    exact ⟨u, hu, by rw [smul_comm]; exact h.smul h'⟩

theorem twistData_iff (hu : a.Frame x u) {n : N.Raw} :
    (a.twistData N).sheets.RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  (a.twistData N).regAt_sheets.trans (twisted_iff hu)

end

/-- Line bundle constructed from local frames. -/
def line (a : Atlas R) : LineBundle R where
  sheets := (a.twistData R.self).sheets
  trivialization x := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, (a.eventually hu).mono fun _ hy _ => a.twistData_iff R.self hy⟩

theorem regAt_line (a : Atlas R) (h : a.Frame x u) : a.line.RegAt x u := by
  refine (a.twistData_iff R.self h).mpr ?_
  change R.RegAt _ (↑(u⁻¹) * u.val)
  rw [Units.inv_mul]
  exact R.regAt_one x

end Atlas

end LineBundle

/-- Twist of a module by a line bundle. -/
abbrev ModSh.twist (M : ModSh R) (L : LineBundle R) : ModSh R :=
  { (L.atlas.twistData M).modSh with
    stalk := M
    instAddCommGroup := M.instAddCommGroup
    instModule := M.instModule }

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem RegAt.twist_iff (hu : L.RegAt x u) {N : ModSh R} {n : N.Raw} :
    (N.twist L).RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  L.atlas.twistData_iff N hu

instance : Mul (LineBundle R) :=
  ⟨fun L M => {
    sheets := (M.toMod.twist L).sheets
    trivialization x := by
      obtain ⟨u, hu⟩ := L.exists_frame x
      obtain ⟨v, hv⟩ := M.exists_frame x
      refine ⟨u * v, ?_⟩
      filter_upwards [hu.eventually, hv.eventually] with y hy hy' s
      rw [mul_inv_rev, Units.val_mul, mul_assoc]
      exact (hy.twist_iff (N := M.toMod)).trans hy'.frame_iff
  }⟩

theorem toMod_mul : (L * M).toMod = M.toMod.twist L := rfl

theorem RegAt.line_mul_iff (hu : L.RegAt x u) :
    (L * M).RegAt x s ↔ M.RegAt x (↑(u⁻¹) * s) :=
  hu.twist_iff (N := M.toMod)

theorem RegAt.mul (hs : L.RegAt x s) (ht : M.RegAt x t) :
    (L * M).RegAt x (s * t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.line_mul_iff, ← mul_assoc]
  exact ht.left_mul (hu.frame_iff.mp hs)

def invAtlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x ↑(u⁻¹)
  eventually := RegAt.eventually
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u⁻¹, by rwa [inv_inv]⟩
  compat hu hv := by
    have := hv.frame_iff.mp hu
    rwa [inv_inv, mul_comm] at this

instance : Inv (LineBundle R) := ⟨fun L => L.invAtlas.line⟩

theorem RegAt.inv (hu : L.RegAt x u) :
    (L⁻¹).RegAt x ↑(u⁻¹) :=
  L.invAtlas.regAt_line (show L.RegAt x ↑(u⁻¹⁻¹) by rwa [inv_inv])

instance : CommGroup (LineBundle R) where
  mul_assoc L M N := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    obtain ⟨w, hw⟩ := N.exists_frame x
    exact ⟨u * v * w, (hu.mul hv).mul hw, by rw [mul_assoc u]; exact hu.mul (hv.mul hw)⟩
  mul_comm L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    exact ⟨u * v, hu.mul hv, by rw [mul_comm u]; exact hv.mul hu⟩
  one_mul L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [one_mul] using (regAt_one R x).mul hu, hu⟩
  mul_one L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [mul_one] using hu.mul (regAt_one R x), hu⟩
  inv_mul_cancel L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨1, by simpa only [Units.inv_mul, Units.val_one] using hu.inv.mul hu, regAt_one R x⟩

theorem RegAt.pow (hs : L.RegAt x s) (n : ℕ) :
    (L ^ n).RegAt x (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact regAt_one R x
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul hs

theorem RegAt.zpow (hu : L.RegAt x u) (n : ℤ) :
    (L ^ n).RegAt x ↑(u ^ n) := by
  have h (k : ℕ) : (L ^ k).RegAt x ↑(u ^ k) := by
    rw [Units.val_pow_eq_pow_val]
    exact hu.pow _
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h n
  | negSucc n => simpa only [zpow_negSucc] using (h (n+1)).inv

theorem regAt_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).RegAt x (f i)) :
    (∏ i ∈ I, N i).RegAt x (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact regAt_one R x
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem RegAt.exists_inv (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∃ t, (L⁻¹).RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨t, ht, rfl⟩ := (L⁻¹).sheets.exists_regAt v
  have := hs.mul ht
  rw [mul_inv_cancel] at this
  exact ⟨t, ht, this.eventuallyEq (regAt_one R x) hv⟩

theorem RegAt.eventually_isUnit (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  let ⟨_, _, e⟩ := hs.exists_inv h
  e.mono fun _ hy => isUnit_iff_exists_inv.mpr ⟨_, hy⟩

theorem RegAt.of_mul (h : (L * M).RegAt x (s * t)) (hs : L.RegAt x s)
    (hu : IsUnit (s x)) : M.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv hu
  have := ha.mul h
  rw [inv_mul_cancel_left] at this
  exact this.congr (e.mono fun y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, mul_comm _ (s y), hy, one_mul])

section unitize

variable {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]

open Classical in
/-- Modify a family to be pointwise a unit, keeping values where already a unit. -/
def unitize (f : ∀ i, A i) : (∀ i, A i)ˣ :=
  (show IsUnit (fun i => if IsUnit (f i) then f i else 1) from
    Pi.isUnit_iff.mpr <| by
      intro i
      split
      · assumption
      · exact isUnit_one).unit

open Classical in
theorem unitize_apply {f : ∀ i, A i} {i} (h : IsUnit (f i)) :
    (unitize f).val i = f i :=
  if_pos h

end unitize

theorem RegAt.unitize (hs : L.RegAt x s) (h : IsUnit (s x)) :
    L.RegAt x ↑(unitize s) :=
  hs.congr ((hs.eventually_isUnit h).mono fun _ hy => (unitize_apply hy).symm)

theorem ext_unit (h : ∀ x, ∃ s, L.RegAt x s ∧ M.RegAt x s ∧ IsUnit (s x)) : L = M :=
  ext_frame fun x =>
    let ⟨_, h₁, h₂, h₃⟩ := h x
    ⟨_, h₁.unitize h₃, h₂.unitize h₃⟩

@[simp] theorem regOn_zero (L : LineBundle R) (U : Set X) : L.RegOn U 0 :=
  fun x _ => L.regAt_zero x

theorem RegOn.add (hs : L.RegOn U s) (ht : L.RegOn U t) :
    L.RegOn U (s + t) :=
  fun _ hx => (hs hx).add (ht hx)

theorem RegOn.neg (hs : L.RegOn U s) : L.RegOn U (-s) :=
  fun _ hx => (hs hx).neg

theorem RegOn.sub (hs : L.RegOn U s) (ht : L.RegOn U t) :
    L.RegOn U (s - t) :=
  fun _ hx => (hs hx).sub (ht hx)

theorem regOn_one (R : RingSh (TopSite X)) (U : Set X) :
    (1 : LineBundle R).RegOn U 1 :=
  fun x _ => regAt_one R x

theorem RegOn.mul (hs : L.RegOn U s) (ht : M.RegOn U t) :
    (L * M).RegOn U (s * t) :=
  fun _ hx => (hs hx).mul (ht hx)

theorem RegOn.pow (hs : L.RegOn U s) (n : ℕ) :
    (L ^ n).RegOn U (s ^ n) :=
  fun _ hx => (hs hx).pow n

theorem RegOn.inv (hu : L.RegOn U u) :
    (L⁻¹).RegOn U ↑(u⁻¹) :=
  fun _ hx => (hu hx).inv

theorem RegOn.zpow (hu : L.RegOn U u) (n : ℤ) :
    (L ^ n).RegOn U ↑(u ^ n) :=
  fun _ hx => (hu hx).zpow n

theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.RegOn U (f i)) : L.RegOn U (∑ i ∈ I, f i) :=
  fun _ hx => regAt_sum fun i hi => h i hi hx

theorem regOn_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).RegOn U (f i)) :
    (∏ i ∈ I, N i).RegOn U (∏ i ∈ I, f i) :=
  fun _ hx => regAt_prod fun i hi => h i hi hx

theorem RegOn.left_mul (hs : L.RegOn U s) (ht : R.RegOn U t) :
    L.RegOn U (t * s) :=
  fun _ hx => (hs hx).left_mul (ht hx)

@[simp] theorem reg_zero (L : LineBundle R) : L.Reg 0 :=
  fun x => L.regAt_zero x

theorem Reg.add (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s + t) :=
  fun x => (hs x).add (ht x)

theorem Reg.neg (hs : L.Reg s) : L.Reg (-s) :=
  fun x => (hs x).neg

theorem Reg.sub (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s - t) :=
  fun x => (hs x).sub (ht x)

theorem reg_one (R : RingSh (TopSite X)) :
    (1 : LineBundle R).Reg 1 :=
  fun x => regAt_one R x

theorem Reg.mul (hs : L.Reg s) (ht : M.Reg t) :
    (L * M).Reg (s * t) :=
  fun x => (hs x).mul (ht x)

theorem Reg.pow (hs : L.Reg s) (n : ℕ) :
    (L ^ n).Reg (s ^ n) :=
  fun x => (hs x).pow n

theorem Reg.inv (hu : L.Reg u) :
    (L⁻¹).Reg ↑(u⁻¹) :=
  fun x => (hu x).inv

theorem Reg.zpow (hu : L.Reg u) (n : ℤ) :
    (L ^ n).Reg ↑(u ^ n) :=
  fun x => (hu x).zpow n

theorem reg_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.Reg (f i)) : L.Reg (∑ i ∈ I, f i) :=
  fun x => regAt_sum fun i hi => h i hi x

theorem reg_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).Reg (f i)) :
    (∏ i ∈ I, N i).Reg (∏ i ∈ I, f i) :=
  fun x => regAt_prod fun i hi => h i hi x

theorem Reg.left_mul (hs : L.Reg s) (ht : ∀ x, R.RegAt x t) :
    L.Reg (t * s) :=
  fun x => (hs x).left_mul (ht x)

theorem RegOn.mono (hs : L.RegOn U s) {V} (i : V ⊆ U) : L.RegOn V s :=
  fun _ hx => hs (i hx)

theorem RegOn.congr (hs : L.RegOn U s) (ho : IsOpen U) (e : ∀ x ∈ U, s x = t x) :
    L.RegOn U t :=
  Sheets.RegOn.congr hs ho e

theorem RegOn.unitize (hs : L.RegOn U s) (h : ∀ x ∈ U, IsUnit (s x)) :
    L.RegOn U ↑(unitize s) :=
  fun x hx => (hs hx).unitize (h x hx)

theorem Reg.regOn (hs : L.Reg s) (U : Set X) : L.RegOn U s :=
  fun x _ => hs x

@[simp] theorem regOn_univ : L.RegOn Set.univ s ↔ L.Reg s :=
  ⟨fun h x => h (Set.mem_univ x), fun h => h.regOn _⟩

theorem reg_iff_global : L.Reg s ↔ L.sheets.Global s :=
  Sheets.global_iff_regAt.symm

@[simp] theorem sheets_regOn : L.sheets.RegOn U s ↔ L.RegOn U s := Iff.rfl
@[simp] theorem sheets_global : L.sheets.Global s ↔ L.Reg s := reg_iff_global.symm

@[simp] theorem toMod_global : L.toMod.sheets.Global s ↔ L.Reg s :=
  reg_iff_global.symm

def principalAtlas (u : R.Rawˣ) : Atlas R where
  Frame _ v := u = v
  eventually h := Eventually.of_forall fun _ => h
  cover _ := ⟨u, rfl⟩
  compat := by
    rintro x _ _ rfl rfl
    rw [Units.inv_mul]
    exact R.regAt_one x

/-- Change of discontinuous framing by a unit.
`principal R u * L` is obtained from `L` via multiplication by `u`. -/
def principal (R : RingSh (TopSite X)) : R.Rawˣ →* LineBundle R where
  toFun u := (principalAtlas u).line
  map_one' := ext_frame fun x => ⟨1, Atlas.regAt_line _ rfl, regAt_one R x⟩
  map_mul' u v := ext_frame fun _ =>
    ⟨u * v, Atlas.regAt_line _ rfl,
      ((principalAtlas u).regAt_line rfl).mul ((principalAtlas v).regAt_line rfl)⟩

theorem reg_principal (R : RingSh (TopSite X)) (u : R.Rawˣ) : (principal R u).Reg u :=
  fun _ => (principalAtlas u).regAt_line rfl

theorem Reg.eq_principal (h : L.Reg u) : L = principal R u :=
  ext_frame fun x => ⟨u, h x, reg_principal R u x⟩

theorem principal_mul_eq_iff :
    principal R u * L = M ↔ (M / L).Reg u := by
  constructor
  · rintro rfl
    rw [mul_div_cancel_right]
    exact reg_principal R u
  · exact fun h => (div_eq_iff_eq_mul.mp h.eq_principal).symm

@[simp]
theorem regAt_principal_mul :
    (principal R u * L).RegAt x (u.val * s) ↔ L.RegAt x s := by
  rw [(reg_principal R u x).line_mul_iff, Units.inv_mul_cancel_left]

@[simp]
theorem reg_principal_mul :
    (principal R u * L).Reg (u.val * s) ↔ L.Reg s :=
  forall_congr' fun _ => regAt_principal_mul

/-- The equivalence relation of being isomorphic as line bundles. -/
def Isomorphic (L M : LineBundle R) : Prop :=
  ∃ u, principal R u * L = M

namespace Isomorphic

theorem refl (L : LineBundle R) : L.Isomorphic L :=
  ⟨1, by rw [map_one, one_mul]⟩

theorem symm (h : L.Isomorphic M) : M.Isomorphic L := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩

theorem trans {N} (h : L.Isomorphic M) (h' : M.Isomorphic N) :
    L.Isomorphic N := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v * u, by rw [map_mul, mul_assoc]⟩

instance : Trans Isomorphic Isomorphic (@Isomorphic X _ R) := ⟨trans⟩

theorem mul {N P} (h : L.Isomorphic M) (h' : Isomorphic N P) :
    (L * N).Isomorphic (M * P) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u * v, by rw [map_mul, mul_mul_mul_comm]⟩

theorem inv (h : L.Isomorphic M) : (L⁻¹).Isomorphic M⁻¹ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, mul_inv]⟩

theorem pow (h : L.Isomorphic M) (n : ℕ) : (L ^ n).Isomorphic (M ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [map_pow, mul_pow]⟩

theorem zpow (h : L.Isomorphic M) (n : ℤ) : (L ^ n).Isomorphic (M ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [map_zpow, mul_zpow]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end

/- Geo.ModSh.Map -/
section
/-!
# Maps of modules «over» ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

namespace Geom

variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}

theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul

theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul

/-- Inverse image as a sheaf of rings. -/
abbrev pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'

/-- Inverse image as a sheaf of modules. -/
abbrev pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'

end Geom

variable {f : Geom X Y} {g : Geom Y Z}

/-- Ring map relative to a geometric map. -/
structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

/-- Module map relative to a morphism of ringed sites. -/
structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)

namespace RingSh.Map

instance : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩

variable (φ : Map f S R)

abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good

abbrev ofHom (h : (f.pullRing S).Hom R) : Map f S R where
  stalk := h
  good := h.good

def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)

lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl

/-- Stalk map with specified target point. -/
def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p

lemma stalk'_rfl (p : X.pt) : φ.stalk' p _ rfl = φ p := rfl

lemma rawMap_apply' (s : S.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    φ.rawMap s p = φ.stalk' p q h (s q) := by
  subst q; rfl

lemma ext {φ ψ : Map f S R} (h : φ.stalk = ψ.stalk) : φ = ψ := by
  cases φ; cases ψ; congr
end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end

/- Geo.ModSh.TopMap -/
section
/-!
# Maps of modules on spaces
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

def TopSite.secLE (h : U ≤ Opens.comap f V) : ((map f).over V).Sec U :=
  Sheets.mkSec _ (fun _ hx ↦ ⟨h hx.down⟩) trivial

namespace RingSh.Map

variable (φ)

lemma regAt {s : S.Raw} (h : S.RegAt (f x) s) : R.RegAt x (φ.rawMap s) :=
  φ.good.regAt (h.pull f)

lemma regOn {s : S.Raw} {W : Set Y} (h : S.RegOn W s) :
    R.RegOn (f ⁻¹' W) (φ.rawMap s) :=
  fun _ hx ↦ φ.regAt (h hx)

/-- Composition, strictly «over» the composite continuous map. -/
def topComp (ψ : Map (TopSite.map g) T S) : Map (TopSite.map (g.comp f)) T R where
  stalk x := (φ x).comp (ψ (f x))
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ φ.regAt (ψ.regAt h)

@[simp] lemma topComp_stalk (ψ : Map (TopSite.map g) T S) (x : X) :
    φ.topComp ψ x = (φ x).comp (ψ (f x)) := rfl

@[simp] lemma topComp_rawMap (ψ : Map (TopSite.map g) T S) :
    (φ.topComp ψ).rawMap = φ.rawMap.comp ψ.rawMap := rfl

def topId (R : RingSh (TopSite X)) : Map (TopSite.map (.id X)) R R where
  stalk x := RingHom.id (R x)
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk (x : X) : topId R x = RingHom.id (R x) := rfl

@[simp] lemma topId_rawMap : (topId R).rawMap = RingHom.id _ := rfl

end RingSh.Map


end OAI.NumberTheory.Transcendence
end
end

/- Geo.Proj.LinePull -/
section
/-!
# Pullback of line bundles

The discontinuous framing model makes this strictly functorial.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open LineBundle Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
variable {f : C(X, Y)} {g : C(Y, Z)}
variable (φ : RingSh.Map (TopSite.map f) S R) (ψ : RingSh.Map (TopSite.map g) T S)
variable {x : X} {U : Set X} {L L' : LineBundle S}

namespace RingSh.Map

def lineAtlas (L : LineBundle S) : LineBundle.Atlas R where
  Frame x v := ∃ u : S.Rawˣ, L.RegAt (f x) u ∧ Units.map φ.rawMap.toMonoidHom u = v
  eventually := by
    rintro x _ ⟨u, hu, rfl⟩
    exact (f.continuous.continuousAt.eventually hu.eventually).mono fun _ h => ⟨u, h, rfl⟩
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    exact ⟨_, u, hu, rfl⟩
  compat := by
    rintro x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have := φ.regAt (hu.frame_iff.mp hv)
    rw [← map_inv]
    rwa [map_mul] at this

theorem regAt_lineAtlas {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineAtlas L).line.RegAt x (φ.rawMap s) := by
  obtain ⟨u, hu⟩ := L.exists_frame (f x)
  rw [((φ.lineAtlas L).regAt_line ⟨u, hu, rfl⟩).frame_iff, ← map_inv]
  have := φ.regAt (hu.frame_iff.mp hs)
  rwa [map_mul] at this

def lineMap : LineBundle S →* LineBundle R where
  toFun L := (φ.lineAtlas L).line
  map_one' := ext_frame fun x => ⟨1,
    by simpa only [map_one, Units.val_one] using φ.regAt_lineAtlas (LineBundle.regAt_one S (f x)),
    LineBundle.regAt_one R x⟩
  map_mul' L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    obtain ⟨v, hv⟩ := M.exists_frame (f x)
    exact ⟨Units.map φ.rawMap.toMonoidHom (u * v),
      φ.regAt_lineAtlas (hu.mul hv),
      by rw [map_mul]; exact (φ.regAt_lineAtlas hu).mul (φ.regAt_lineAtlas hv)⟩

theorem regAt_lineMap {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineMap L).RegAt x (φ.rawMap s) :=
  φ.regAt_lineAtlas hs

theorem regOn_lineMap {s : S.Raw} {V} (hs : L.RegOn V s) :
    (φ.lineMap L).RegOn (f ⁻¹' V) (φ.rawMap s) :=
  fun x hx => φ.regAt_lineMap (hs (show f x ∈ V from hx))

theorem reg_lineMap {s : S.Raw} (hs : L.Reg s) :
    (φ.lineMap L).Reg (φ.rawMap s) :=
  fun x => φ.regAt_lineMap (hs (f x))

@[simp]
theorem topId_lineMap :
    (topId R).lineMap = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame x
    ⟨u, (topId R).regAt_lineMap hu, hu⟩

@[simp]
theorem topComp_lineMap :
    (φ.topComp ψ).lineMap = φ.lineMap.comp ψ.lineMap := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame (g (f x))
    ⟨Units.map (φ.topComp ψ).rawMap.toMonoidHom u,
      (φ.topComp ψ).regAt_lineMap hu, φ.regAt_lineMap (ψ.regAt_lineMap hu)⟩

theorem lineMap_principal (u : S.Rawˣ) :
    φ.lineMap (principal S u) = principal R (Units.map φ.rawMap.toMonoidHom u) :=
  Reg.eq_principal (φ.reg_lineMap (reg_principal S u))

theorem isomorphic_lineMap (h : L.Isomorphic L') :
    (φ.lineMap L).Isomorphic (φ.lineMap L') := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, lineMap_principal]
  exact ⟨_, rfl⟩

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end

/- Geo.Proj.UnitOpen -/
section
/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/


namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

def unitOpen (s : X.Raw) : X.Opens :=
  ⟨interior {x | IsUnit (s x)}, isOpen_interior⟩

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

lemma mem_unitOpen : x ∈ X.unitOpen s ↔ ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  mem_interior_iff_mem_nhds

lemma isUnit_of_mem_unitOpen (h : x ∈ X.unitOpen s) : IsUnit (s x) :=
  (mem_unitOpen.mp h).self_of_nhds

lemma RegAt.mem_unitOpen (h : X.RegAt x s) :
    x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨isUnit_of_mem_unitOpen, fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

lemma le_unitOpen : U ≤ X.unitOpen s ↔ ∀ x ∈ U, IsUnit (s x) :=
  ⟨fun h _ hx => isUnit_of_mem_unitOpen (h hx), fun h _ hx =>
    mem_unitOpen.mpr (mem_of_superset (U.isOpen.mem_nhds hx) (fun y hy => h y hy))⟩

lemma unitOpen_eq_top : X.unitOpen s = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, le_unitOpen, Pi.isUnit_iff]
  simp

lemma unitOpen_congr {t : X.Raw} (e : ∀ x ∈ U, s x = t x) :
    U ⊓ X.unitOpen s = U ⊓ X.unitOpen t := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [← e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)

variable (X)

@[simp] lemma unitOpen_one : X.unitOpen 1 = ⊤ :=
  unitOpen_eq_top.mpr isUnit_one

@[simp] lemma unitOpen_zero : X.unitOpen 0 = ⊥ :=
  bot_unique fun _ hx => (not_isUnit_zero (isUnit_of_mem_unitOpen hx)).elim

@[simp] lemma unitOpen_coe_unit (u : X.Rawˣ) : X.unitOpen u = ⊤ :=
  unitOpen_eq_top.mpr u.isUnit

@[simp] lemma unitOpen_mul (s t : X.Raw) :
    X.unitOpen (s * t) = X.unitOpen s ⊓ X.unitOpen t := by
  ext x
  simp [mem_unitOpen, IsUnit.mul_iff, eventually_and]

lemma unitOpen_pow (s : X.Raw) {n : ℕ} (hn : n ≠ 0) :
    X.unitOpen (s ^ n) = X.unitOpen s := by
  ext x
  simp [mem_unitOpen, isUnit_pow_iff hn]

lemma unitOpen_prod {ι : Type*} (I : Finset ι) (s : ι → X.Raw) :
    X.unitOpen (∏ i ∈ I, s i) = I.inf fun i => X.unitOpen (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [Finset.prod_insert hi, unitOpen_mul, ih, Finset.inf_insert]

variable {X}

@[simp]
lemma unitOpen_rawOf (X : Scheme.{u}) (U : X.Opens) (a : Γ(X, U)) :
    X.unitOpen (X.rawOf U a) = X.basicOpen a := by
  apply le_antisymm
  · intro x hx
    have hu := isUnit_of_mem_unitOpen hx
    by_cases h : x ∈ U
    · rw [X.rawOf_apply a h] at hu
      exact (X.mem_basicOpen a x h).mpr hu
    · simp [rawOf, h] at hu
  · exact le_unitOpen.mpr fun x hx => by
      rw [X.rawOf_apply a (X.basicOpen_le a hx)]
      exact (X.mem_basicOpen a x _).mp hx

lemma RegOn.unitOpen_eq (hs : X.RegOn U s) :
    U ⊓ X.unitOpen s = X.basicOpen hs.sectionOf := by
  rw [unitOpen_congr (t := X.rawOf U hs.sectionOf)
    (fun x hx => by rw [X.rawOf_apply _ hx, hs.germOs_sectionOf]),
    unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le _)]

namespace Hom

variable (f : X ⟶ Y)

@[simp] lemma isUnit_rawMap (s : Y.Raw) (x : X) :
    IsUnit (f.rawMap s x) ↔ IsUnit (s (f x)) :=
  isUnit_map_iff (f.mapOs x) _

lemma preimage_unitOpen_le (s : Y.Raw) :
    f ⁻¹ᵁ Y.unitOpen s ≤ X.unitOpen (f.rawMap s) :=
  le_unitOpen.mpr fun x hx => (f.isUnit_rawMap s x).mpr
    (isUnit_of_mem_unitOpen (f.mem_preimage.mp hx))

lemma preimage_unitOpen_of_open (s : Y.Raw) (ho : IsOpenMap f) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  refine le_antisymm (f.preimage_unitOpen_le s) (fun x hx => ?_)
  rw [f.mem_preimage, mem_unitOpen]
  refine Eventually.filter_mono (ho.nhds_le x) (eventually_map.mpr ?_)
  exact (mem_unitOpen.mp hx).mono fun y => (f.isUnit_rawMap s y).mp

/-! Additional API for restriction along open immersions. -/

lemma rawMap_surjective_of_injective (hi : Function.Injective f)
    (hs : ∀ x, Function.Surjective (f.mapOs x)) :
    Function.Surjective f.rawMap := by
  intro t
  have (y : Y) : ∃ a, ∀ x e, f.mapOs' x y e a = t x := by
    by_cases h : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨a, ha⟩ := hs x (t x)
      exact ⟨a, fun z e => by obtain rfl := hi e; exact ha⟩
    · exact ⟨0, fun x e => (h ⟨x,e⟩).elim⟩
  choose s hs using this
  exact ⟨s, funext fun x => hs (f x) x rfl⟩

lemma bijective_mapOs [IsOpenImmersion f] (x : X) : Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

lemma rawMap_surjective [IsOpenImmersion f] : Function.Surjective f.rawMap :=
  f.rawMap_surjective_of_injective f.isOpenEmbedding.injective
    fun x => (f.bijective_mapOs x).surjective

lemma regAt_rawMap_iff_of_open
    (ho : IsOpenMap f) (hi : ∀ x, Function.Injective (f.mapOs x))
    (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s := by
  refine ⟨?_, fun h => h.map f x⟩
  intro h
  obtain ⟨t, ht, e⟩ := Y.exists_regAt (s (f x))
  have := (ht.map f x).eventuallyEq h (congrArg (f.mapOs x) e)
  exact ht.congr (Eventually.filter_mono (ho.nhds_le x)
    (eventually_map.mpr (this.mono fun z hz => hi z hz)))

lemma regAt_rawMap_iff [IsOpenImmersion f] (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s :=
  f.regAt_rawMap_iff_of_open f.isOpenEmbedding.isOpenMap
    (fun y => (f.bijective_mapOs y).injective) x s

lemma regOn_rawMap_iff [IsOpenImmersion f] (U : Set X) (s : Y.Raw) :
    X.RegOn U (f.rawMap s) ↔ Y.RegOn (f '' U) s := by
  simp [Scheme.RegOn, f.regAt_rawMap_iff]

end Hom

end

end AlgebraicGeometry.Scheme
end

/- Geo.Scheme.Sheaf -/
section
/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

def germData : RingSh.GermData X.Os where
  RegAt := X.RegAt
  congr := RegAt.congr
  eventually := RegAt.eventually
  exists_regAt := X.exists_regAt
  local_eq := RegAt.eventuallyEq
  zero := X.regAt_zero _
  one := X.regAt_one _
  add := RegAt.add
  neg := RegAt.neg
  mul := RegAt.mul

/-- The structure sheaf. -/
abbrev 𝒪 : RingSh (TopSite X) :=
  X.germData.ringSh

instance (M : ModSh X.𝒪) (x : X) : Module (X.Os x) (M x) := M.instModule x


lemma regAt_𝒪 {x : X} {s : X.Raw} : X.𝒪.RegAt x s ↔ X.RegAt x s :=
  X.germData.regAt_ringSh

lemma regOn_𝒪 {W : Set X} {s : X.Raw} : X.𝒪.RegOn W s ↔ X.RegOn W s :=
  ⟨fun h _ hx ↦ X.regAt_𝒪.mp (h hx), fun h _ hx ↦ X.regAt_𝒪.mpr (h _ hx)⟩

variable {X}

lemma RegAt.to𝒪 {x : X} {s : X.Raw} (h : X.RegAt x s) : X.𝒪.RegAt x s :=
  X.regAt_𝒪.mpr h

lemma RegOn.to𝒪 {W : Set X} {s : X.Raw} (h : X.RegOn W s) : X.𝒪.RegOn W s :=
  X.regOn_𝒪.mpr h

variable {Y Z : Scheme.{0}}

namespace Hom

variable (f : X ⟶ Y)

/-- Underlying continuous map. -/
abbrev cts : C(X, Y) := f.base.hom

lemma cts_apply (x : X) : f.cts x = f x := rfl

/-- The induced map of structure sheaves. -/
abbrev map𝒪 : RingSh.Map (TopSite.map f.cts) Y.𝒪 X.𝒪 where
  stalk := f.mapOs
  good := Sheets.map_pull_iff.mpr fun x _ hs ↦
    X.regAt_𝒪.mpr ((Y.regAt_𝒪.mp hs).map f x)

lemma map𝒪_stalk (x : X) : f.map𝒪 x = f.mapOs x := rfl

lemma map𝒪_stalk' (x : X) (y : Y) (h : f x = y) :
    f.map𝒪.stalk' x y h = f.mapOs' x y h := by
  subst y; rfl

lemma map𝒪_rawMap : f.map𝒪.rawMap = f.rawMap := rfl

lemma map𝒪_id :
    (𝟙 X : X ⟶ X).map𝒪 = RingSh.Map.topId X.𝒪 :=
  RingSh.Map.ext (funext id_mapOs)

lemma map𝒪_comp (g : Y ⟶ Z) :
    (f ≫ g).map𝒪 = f.map𝒪.topComp g.map𝒪 :=
  RingSh.Map.ext (funext (f.comp_mapOs g))

end Hom
end AlgebraicGeometry.Scheme
end
end

/- Geo.Proj.LineScheme -/
section
/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

abbrev Line (X : Scheme.{0}) := LineBundle X.𝒪

/-- Synonym to make the `X.Raw` type explicit. -/
abbrev principalLine (X : Scheme.{0}) : X.Rawˣ →* X.Line :=
  LineBundle.principal X.𝒪

theorem reg_principalLine (X : Scheme.{0}) (u : X.Rawˣ) : (X.principalLine u).Reg u.val :=
  LineBundle.reg_principal X.𝒪 u

theorem RegAt.line {x : X} {s : X.Raw} (h : X.RegAt x s) : (1 : X.Line).RegAt x s :=
  h.to𝒪

theorem RegOn.line {U} {s : X.Raw} (h : X.RegOn U s) : (1 : X.Line).RegOn U s :=
  h.to𝒪

namespace Hom

def lineMap (f : X ⟶ Y) : Y.Line →* X.Line :=
  f.map𝒪.lineMap

@[simp]
theorem id_lineMap (X : Scheme.{0}) :
    (𝟙 X : X ⟶ X).lineMap = MonoidHom.id _ :=
  (congrArg RingSh.Map.lineMap (map𝒪_id (X := X))).trans
    (RingSh.Map.topId_lineMap (R := X.𝒪))

@[simp]
theorem comp_lineMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).lineMap = f.lineMap.comp g.lineMap :=
  (congrArg RingSh.Map.lineMap (f.map𝒪_comp g)).trans
    (RingSh.Map.topComp_lineMap f.map𝒪 g.map𝒪)

theorem lineMap_principalLine (f : X ⟶ Y) (u : Y.Rawˣ) :
    f.lineMap (Y.principalLine u) =
      X.principalLine (Units.map f.rawMap.toMonoidHom u) :=
  f.map𝒪.lineMap_principal u

end Hom

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem RegAt.scheme (h : (1 : X.Line).RegAt x s) : X.RegAt x s :=
  X.regAt_𝒪.mp h

theorem RegOn.scheme (h : (1 : X.Line).RegOn U s) : X.RegOn U s :=
  X.regOn_𝒪.mp h

theorem RegAt.frame_iff' (hu : L.RegAt x u.val) :
    L.RegAt x s ↔ X.RegAt x (↑(u⁻¹) * s) :=
  hu.frame_iff.trans X.regAt_𝒪

theorem RegOn.frame_iff' (hu : L.RegOn U u.val) :
    L.RegOn U s ↔ X.RegOn U (↑(u⁻¹) * s) :=
  ⟨fun h _ hx => (hu hx).frame_iff'.mp (h hx),
    fun h _ hx => (hu hx).frame_iff'.mpr (h _ hx)⟩

theorem RegAt.left_mul' (hs : L.RegAt x s) (ht : X.RegAt x t) :
    L.RegAt x (t * s) :=
  hs.left_mul ht.to𝒪

theorem RegOn.left_mul' (hs : L.RegOn U s) (ht : X.RegOn U t) :
    L.RegOn U (t * s) :=
  hs.left_mul ht.to𝒪

theorem Reg.left_mul' (hs : L.Reg s) (ht : ∀ x, X.RegAt x t) :
    L.Reg (t * s) :=
  hs.left_mul fun x => (ht x).to𝒪

theorem isomorphic_iff :
    L.Isomorphic M ↔ ∃ u, X.principalLine u * L = M :=
  Iff.rfl

theorem Reg.eq_principalLine (h : L.Reg u.val) : L = X.principalLine u :=
  h.eq_principal

@[simp] theorem reg_principalLine_mul :
    (X.principalLine u * L).Reg (u.val * s) ↔ L.Reg s :=
  reg_principal_mul

theorem exists_frame' (L : X.Line) (x : X) :
    ∃ u : X.Rawˣ, L.RegAt x u.val :=
  L.exists_frame x

theorem RegAt.mem_unitOpen (h : L.RegAt x s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨Scheme.isUnit_of_mem_unitOpen,
    fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

theorem Reg.mem_unitOpen (h : L.Reg s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  (h x).mem_unitOpen

end

section

variable (f : X ⟶ Y) {L M : Y.Line} {s : Y.Raw} {U : Set Y}

theorem RegAt.pull (x : X) (h : L.RegAt (f x) s) :
    (f.lineMap L).RegAt x (f.rawMap s) :=
  f.map𝒪.regAt_lineMap h

theorem RegOn.pull (h : L.RegOn U s) :
    (f.lineMap L).RegOn (f ⁻¹' U) (f.rawMap s) :=
  f.map𝒪.regOn_lineMap h

theorem Reg.pull (h : L.Reg s) : (f.lineMap L).Reg (f.rawMap s) :=
  f.map𝒪.reg_lineMap h

theorem Isomorphic.pull (h : L.Isomorphic M) :
    (f.lineMap L).Isomorphic (f.lineMap M) :=
  f.map𝒪.isomorphic_lineMap h

theorem Reg.preimage_unitOpen (h : L.Reg s) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  ext x
  change f x ∈ Y.unitOpen s ↔ x ∈ X.unitOpen (f.rawMap s)
  rw [h.mem_unitOpen, (h.pull f).mem_unitOpen, f.isUnit_rawMap]

variable [IsOpenImmersion f]

theorem regAt_pull_iff (x : X) :
    (f.lineMap L).RegAt x (f.rawMap s) ↔ L.RegAt (f x) s := by
  obtain ⟨u, hu⟩ : ∃ u : Y.Rawˣ, L.RegAt (f x) u.val := L.exists_frame (f x)
  have hv : (f.lineMap L).RegAt x (Units.map f.rawMap.toMonoidHom u).val := hu.pull f x
  rw [hv.frame_iff', hu.frame_iff', ← map_inv, ← f.regAt_rawMap_iff, map_mul]
  rfl

theorem reg_pull_iff :
    (f.lineMap L).Reg (f.rawMap s) ↔ L.RegOn (Set.range f) s := by
  simp [Reg, RegOn, regAt_pull_iff]

theorem exists_of_reg_pull {t : X.Raw} (h : (f.lineMap L).Reg t) :
    ∃ s, L.RegOn (Set.range f) s ∧ f.rawMap s = t := by
  obtain ⟨s, rfl⟩ := f.rawMap_surjective t
  exact ⟨s, (reg_pull_iff f).mp h, rfl⟩

end

variable {L M : X.Line}

theorem reg_pull_ι {s : X.Raw} (U : X.Opens) :
    (U.ι.lineMap L).Reg (U.ι.rawMap s) ↔ L.RegOn U s := by
  rw [reg_pull_iff, U.range_ι]

theorem RegOn.pull_ι {U : X.Opens} {s : X.Raw} (h : L.RegOn U s) :
    (U.ι.lineMap L).Reg (U.ι.rawMap s) :=
  (reg_pull_ι U).mpr h

theorem ext_pull (h : ∀ x : X, ∃ (Y : Scheme.{0}) (f : Y ⟶ X),
    IsOpenImmersion f ∧ x ∈ Set.range f ∧ f.lineMap L = f.lineMap M) : L = M := by
  apply ext
  intro x s
  obtain ⟨_, f, _, ⟨y, rfl⟩, he⟩ := h x
  rw [← regAt_pull_iff, ← regAt_pull_iff f y (L := M), he]

end OAI.NumberTheory.Transcendence.LineBundle
end
end

/- Geo.Proj.Tautological -/
section
/-!
# O(1) on projective space, and the universal property

* `PSpace.O1`, `PSpace.X`: the tautological quotient and its sections.
* `PSpace.HasCoords f s`: a morphism `f : T ⟶ PSpace ι` has homogeneous coordinates
  `s : ι → T.Raw`, meaning these agree with the pullbacks of `PSpace.X` up to scalar.
  This predicate does *not* mention the line bundle. It implies existence of a unique
  `L : T.Line` such that all the `s` are regular as sections of `L`; then `L` is
  isomorphic to the pullback of O(1).
* For `h : L.Generates s` we have `h.hom` with `h.hasCoords`; this is the unique
  morphism with these coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {T T' : Scheme.{0}} {ι κ : Type} {L M : T.Line} {s t : ι → T.Raw}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {σ τ : Type*}

/-- A family of generating global sections. -/
structure Generates (L : T.Line) (s : σ → T.Raw) : Prop where
  reg (i : σ) : L.Reg (s i)
  exists_isUnit (x : T) : ∃ i, IsUnit (s i x)

namespace Generates

variable {v : σ → T.Raw}

theorem exists_mem_unitOpen (h : L.Generates v) (x : T) :
    ∃ i, x ∈ T.unitOpen (v i) :=
  let ⟨i, hi⟩ := h.exists_isUnit x
  ⟨i, (h.reg i).mem_unitOpen.mpr hi⟩

theorem iSup_unitOpen (h : L.Generates v) :
    ⨆ i, T.unitOpen (v i) = ⊤ :=
  top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (h.exists_mem_unitOpen x)

theorem pull (h : L.Generates v) (p : T' ⟶ T) :
    (p.lineMap L).Generates (fun i => p.rawMap (v i)) :=
  ⟨fun i => (h.reg i).pull p, fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit (p x)
    ⟨i, hi.map (p.mapOs x)⟩⟩

theorem unique (h : L.Generates v) (hr : ∀ i, M.Reg (v i)) : L = M :=
  ext_unit fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨v i, h.reg i x, hr i x, hi⟩

theorem mul (h : L.Generates v) {w : τ → T.Raw} (h' : M.Generates w) :
    (L * M).Generates (fun ij : σ × τ => v ij.1 * w ij.2) :=
  ⟨fun _ => (h.reg _).mul (h'.reg _), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    let ⟨j, hj⟩ := h'.exists_isUnit x
    ⟨(i, j), hi.mul hj⟩⟩

theorem pow (h : L.Generates v) (n : ℕ) :
    (L ^ n).Generates (fun i => v i ^ n) :=
  ⟨fun i => (h.reg i).pow n, fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨i, hi.pow n⟩⟩

theorem scale (h : L.Generates v) (u : T.Rawˣ) :
    (T.principalLine u * L).Generates (fun i => u.val * v i) :=
  ⟨fun i => reg_principalLine_mul.mpr (h.reg i), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨i, (Pi.isUnit_iff.mp u.isUnit x).mul hi⟩⟩

theorem cancel {a b : T.Raw} (h : L.Generates v) (e : ∀ i, a * v i = b * v i) :
    a = b := by
  funext x
  obtain ⟨i, hi⟩ := h.exists_isUnit x
  exact hi.mul_left_inj.mp (congrFun (e i) x)

end Generates
end
end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open LineBundle

/-- The standard coordinate sections of O(1). To give them as Raw sections,
we need an identification on each stalk; we use an arbitrary standard chart
containing the point. -/
def X (i : ι) : (PSpace ι).Raw :=
  fun x => (PSpace ι).germOs _ x (exists_mem_chart x).choose_spec (ratio _ i)

theorem isUnit_X (i : ι) (x : PSpace ι) :
    IsUnit (X i x) ↔ x ∈ chart i :=
  isUnit_germ_ratio ..

theorem X_mul_ratio (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    X i x * (PSpace ι).germOs _ x hi (ratio i j) = X j x :=
  germ_ratio_mul ..

private theorem unitize_X {i : ι} {x : PSpace ι} (hi : x ∈ chart i) :
    (unitize (X i)).val x = X i x :=
  unitize_apply ((isUnit_X i x).mpr hi)

private theorem regAt_ratio_X (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    (PSpace ι).RegAt x (↑(unitize (X i))⁻¹ * X j) := by
  refine ⟨_, hi, ratio i j, fun y hy => ?_⟩
  rw [Pi.mul_apply, ← X_mul_ratio i j y hy, ← mul_assoc]
  have h : ((unitize (X i))⁻¹).val y * X i y = 1 := by
    simpa only [Pi.mul_apply, Pi.one_apply, unitize_X hy] using
      congrFun (unitize (X i)).inv_mul y
  rw [h, one_mul]

private def Xatlas (ι : Type) : LineBundle.Atlas (PSpace ι).𝒪 where
  Frame x u := ∃ i, x ∈ chart i ∧ u = unitize (X i)
  eventually := by
    rintro _ _ ⟨i, hi, rfl⟩
    filter_upwards [(chart i).isOpen.mem_nhds hi] with _ hy using ⟨i, hy, rfl⟩
  cover x :=
    let ⟨i, hi⟩ := exists_mem_chart x
    ⟨_, i, hi, rfl⟩
  compat := by
    rintro x _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    apply Scheme.RegAt.to𝒪
    apply (regAt_ratio_X i j x hi).congr
    filter_upwards [(chart j).isOpen.mem_nhds hj] with y hy
    rw [Pi.mul_apply, Pi.mul_apply, unitize_X hy]

/-- The tautological quotient line bundle. -/
def O1 (ι : Type) : (PSpace ι).Line := (Xatlas ι).line

theorem reg_X (i : ι) : (O1 ι).Reg (X i) := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_chart x
  have h : (O1 ι).RegAt x (↑(unitize (X j)) : (PSpace ι).Raw) :=
    (Xatlas ι).regAt_line ⟨j, hj, rfl⟩
  exact h.frame_iff'.mpr (regAt_ratio_X j i x hj)

@[simp]
theorem unitOpen_X (i : ι) : (PSpace ι).unitOpen (X i) = chart i := by
  refine SetLike.ext fun x => ?_
  rw [(reg_X i).mem_unitOpen, isUnit_X]

theorem generates_X (ι : Type) : (O1 ι).Generates X where
  reg := reg_X
  exists_isUnit x := by
    simp only [isUnit_X]
    exact exists_mem_chart x

theorem generates_pull_X (f : T ⟶ PSpace ι) :
    (f.lineMap (O1 ι)).Generates (fun i => f.rawMap (X i)) :=
  (generates_X ι).pull f

/-- Homogeneous coordinates for a morphism. -/
def HasCoords (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∃ u : T.Rawˣ, ∀ i, u.val * f.rawMap (X i) = s i

theorem hasCoords_X : HasCoords (𝟙 (PSpace ι)) X :=
  ⟨1, fun i => by simp⟩

theorem hasCoords_pull_X (f : T ⟶ PSpace ι) :
    HasCoords f (fun i => f.rawMap (X i)) :=
  ⟨1, fun i => by rw [Units.val_one, one_mul]⟩

variable {f g : T ⟶ PSpace ι}

namespace HasCoords

/-- The scalar in the definition of `HasCoords`, unique. -/
def unit (h : HasCoords f s) : T.Rawˣ := h.choose

theorem unit_mul (h : HasCoords f s) (i : ι) :
    h.unit.val * f.rawMap (X i) = s i :=
  h.choose_spec i

theorem unit_unique (h : HasCoords f s) {u : T.Rawˣ}
    (hu : ∀ i, u.val * f.rawMap (X i) = s i) : u = h.unit :=
  Units.ext ((generates_pull_X f).cancel fun i => (hu i).trans (h.unit_mul i).symm)

/-- The line bundle of the sections. -/
def line (h : HasCoords f s) : T.Line :=
  T.principalLine h.unit * f.lineMap (O1 ι)

theorem generates (h : HasCoords f s) : h.line.Generates s := by
  have := (generates_pull_X f).scale h.unit
  simp_rw [unit_mul] at this
  exact this

theorem line_eq (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    h.line = L :=
  h.generates.unique hr

theorem lineMap_isomorphic (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    (f.lineMap (O1 ι)).Isomorphic L :=
  ⟨h.unit, h.line_eq hr⟩

theorem exists_isUnit (h : HasCoords f s) (x : T) : ∃ i, IsUnit (s i x) :=
  h.generates.exists_isUnit x

theorem preimage_chart (h : HasCoords f s) (i : ι) :
    f ⁻¹ᵁ chart i = T.unitOpen (s i) := by
  rw [← unitOpen_X, (reg_X i).preimage_unitOpen, ← h.unit_mul, T.unitOpen_mul,
    T.unitOpen_coe_unit, top_inf_eq]

theorem mem_chart (h : HasCoords f s) (i : ι) (x : T) :
    f x ∈ chart i ↔ IsUnit (s i x) := by
  rw [← f.mem_preimage, h.preimage_chart, (h.generates.reg i).mem_unitOpen]

theorem mul_germ_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * f.mapOs x ((PSpace ι).germOs _ _ hx (ratio i j)) = s j x := by
  rw [← h.unit_mul i, ← h.unit_mul j, Pi.mul_apply, Pi.mul_apply, f.rawMap_apply,
    f.rawMap_apply, mul_assoc, ← map_mul, X_mul_ratio]

theorem mul_app_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * T.germOs _ x hx (f.app _ (ratio i j)) = s j x := by
  rw [← f.mapOs_germOs]
  exact h.mul_germ_ratio ..

theorem mul_appLE_ratio (h : HasCoords f s) (i j : ι) {U : T.Opens}
    (hU : U ≤ f ⁻¹ᵁ chart i) (x : T) (hx : x ∈ U) :
    s i x * T.germOs U x hx (f.appLE _ _ hU (ratio i j)) = s j x := by
  exact (congrArg (s i x * ·) (T.germOs_res (homOfLE hU) x hx _)).trans
    (h.mul_app_ratio i j x _)

theorem comp (h : HasCoords f s) (p : T' ⟶ T) :
    HasCoords (p ≫ f) (fun i => p.rawMap (s i)) :=
  ⟨Units.map p.rawMap.toMonoidHom h.unit, fun i => by
    dsimp only
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, ← h.unit_mul i, map_mul]; rfl⟩

theorem scale (h : HasCoords f s) (u : T.Rawˣ) :
    HasCoords f (fun i => u.val * s i) :=
  ⟨u * h.unit, fun i => by rw [Units.val_mul, mul_assoc, h.unit_mul]⟩

theorem scale_of (h : HasCoords f s) (u : T.Rawˣ)
    (hu : ∀ i, u.val * s i = t i) : HasCoords f t := by
  rw [← funext hu]
  exact h.scale u

theorem exists_scale (hs : HasCoords f s) (ht : HasCoords f t) :
    ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i :=
  ⟨ht.unit * hs.unit⁻¹, fun i => by
    rw [Units.val_mul, mul_assoc, ← hs.unit_mul i, Units.inv_mul_cancel_left, ht.unit_mul]⟩

theorem cross (hs : HasCoords f s) (ht : HasCoords f t) (i j : ι) :
    s i * t j = s j * t i := by
  obtain ⟨_, hu⟩ := hs.exists_scale ht
  rw [← hu, ← hu]
  ac_rfl

theorem of_cross (hs : HasCoords f s) (ht : ∀ x : T, ∃ i, IsUnit (t i x))
    (h : ∀ i j, s i * t j = s j * t i) : HasCoords f t := by
  have (x : T) : ∃ a, ∀ i, a * s i x = t i x := by
    obtain ⟨j, hj⟩ := hs.exists_isUnit x
    obtain ⟨a, ha⟩ := MulAction.surjective hj.unit (t j x)
    change s j x * a = _ at ha
    refine ⟨a, fun i => hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ha, mul_comm]
    exact congrFun (h i j) x
  choose a ha using this
  have hu : IsUnit a := Pi.isUnit_iff.mpr fun x => by
    obtain ⟨i, hi⟩ := ht x
    rw [← ha] at hi
    exact isUnit_of_mul_isUnit_left hi
  exact hs.scale_of hu.unit (fun i => funext fun x => ha x i)

private theorem unique_unit (hf : HasCoords f s) (hg : HasCoords g s) (i : ι)
    (hi : IsUnit (s i)) : f = g := by
  have hf' : ⊤ ≤ f ⁻¹ᵁ chart i := by
    rw [hf.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  have hg' : ⊤ ≤ g ⁻¹ᵁ chart i := by
    rw [hg.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  apply hom_ext_chart i hf' hg'
  intro j _
  apply T.germOs_ext
  intro x hx
  exact (Pi.isUnit_iff.mp hi x).mul_right_inj.mp
    ((hf.mul_appLE_ratio i j hf' x hx).trans (hg.mul_appLE_ratio i j hg' x hx).symm)

private theorem unitOpen_isUnit (v : T.Raw) :
    IsUnit ((T.unitOpen v).ι.rawMap v) :=
  Pi.isUnit_iff.mpr fun x =>
    (Scheme.isUnit_of_mem_unitOpen x.property).map ((T.unitOpen v).ι.mapOs x)

theorem unique (hf : HasCoords f s) (hg : HasCoords g s) : f = g := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨i, hi⟩ := hf.generates.exists_mem_unitOpen x
  exact ⟨_, hi, (hf.comp _).unique_unit (hg.comp _) i (unitOpen_isUnit _)⟩

theorem eq_iff (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i := by
  constructor
  · rintro rfl
    exact hf.exists_scale hg
  · rintro ⟨u, hu⟩
    exact (hf.scale_of u hu).unique hg

theorem eq_iff_cross (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∀ i j, s i * t j = s j * t i := by
  constructor
  · rintro rfl
    exact hf.cross hg
  · intro h
    exact (hf.of_cross hg.exists_isUnit h).unique hg

theorem of_local (h : ∀ x : T, ∃ (Z : Scheme.{0}) (p : Z ⟶ T),
      IsOpenImmersion p ∧ x ∈ Set.range p ∧
      HasCoords (p ≫ f) (fun i => p.rawMap (s i))) :
    HasCoords f s := by
  apply (hasCoords_pull_X f).of_cross
  · intro x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    obtain ⟨i, hi⟩ := hp.exists_isUnit y
    exact ⟨i, (p.isUnit_rawMap ..).mp hi⟩
  · intro i j
    funext x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    apply (p.bijective_mapOs y).injective
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul]
    exact congrFun (((hasCoords_pull_X f).comp p).cross hp i j) y

theorem of_mul_appLE_ratio (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ chart i) (h : IsUnit (s i))
    (e : ∀ j, j ≠ i → ∀ x, s i x * T.germOs ⊤ x trivial (f.appLE _ _ hi (ratio i j)) = s j x) :
    HasCoords f s := by
  have hf := hasCoords_pull_X f
  have hu : IsUnit (f.rawMap (X i)) := Scheme.unitOpen_eq_top.mp (by
    rw [← hf.preimage_chart i]; exact top_le_iff.mp hi)
  let u := h.unit * hu.unit⁻¹
  have hui : u.val * f.rawMap (X i) = s i := by
    change (_ * _) * hu.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
    rfl
  refine ⟨u, fun j => ?_⟩
  by_cases hj : j = i
  · rwa [hj]
  funext x
  rw [Pi.mul_apply, ← hf.mul_appLE_ratio i j hi x trivial, ← mul_assoc,
    ← Pi.mul_apply, hui, e j hj x]

end HasCoords

theorem exists_hom_unit (hs : ∀ i, L.Reg (s i)) (i : ι) (hi : IsUnit (s i)) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  have h : L.Reg (↑hi.unit : T.Raw) := by simpa using hs i
  have h' (j : ι) : T.RegOn (⊤ : T.Opens) (↑(hi.unit⁻¹) * s j) :=
    (h.regOn _).frame_iff'.mp ((hs j).regOn _)
  obtain ⟨f, hf, e⟩ := exists_hom_chart i (fun j => (h' j).sectionOf)
  refine ⟨f, HasCoords.of_mul_appLE_ratio i hf hi (fun j hj x => ?_)⟩
  erw [e ⟨j, hj⟩, Scheme.RegOn.germOs_sectionOf]
  exact congrFun (Units.mul_inv_cancel_left hi.unit (s j)) x

open Limits in
theorem exists_hom_of_cover (𝒰 : T.OpenCover)
    (h : ∀ i, ∃ f : 𝒰.X i ⟶ PSpace ι, HasCoords f (fun j => (𝒰.f i).rawMap (s j))) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  choose f hf using h
  have e (a b) : pullback.fst (𝒰.f a) (𝒰.f b) ≫ f a =
      pullback.snd (𝒰.f a) (𝒰.f b) ≫ f b := by
    have h₁ := (hf a).comp (pullback.fst (𝒰.f a) (𝒰.f b))
    have h₂ := (hf b).comp (pullback.snd (𝒰.f a) (𝒰.f b))
    simp only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition] at h₁ h₂
    exact h₁.unique h₂
  refine ⟨𝒰.glueMorphisms f e, HasCoords.of_local fun x =>
    ⟨_, _, inferInstance, 𝒰.covers x, ?_⟩⟩
  rw [𝒰.ι_glueMorphisms]
  exact hf _

theorem exists_hom (h : L.Generates s) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  let 𝒰 := T.openCoverOfIsOpenCover _ h.iSup_unitOpen
  exact exists_hom_of_cover 𝒰 fun i =>
    exists_hom_unit (h.pull (𝒰.f i)).reg i (HasCoords.unitOpen_isUnit _)

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle.Generates

variable (h : L.Generates s)
include h

/-- The morphism associated to a family of generating sections. -/
def hom : T ⟶ PSpace ι := (PSpace.exists_hom h).choose

theorem hasCoords : PSpace.HasCoords h.hom s :=
  (PSpace.exists_hom h).choose_spec

theorem hom_eq_iff (f : T ⟶ PSpace ι) :
    h.hom = f ↔ PSpace.HasCoords f s :=
  ⟨fun e => e ▸ h.hasCoords, h.hasCoords.unique⟩

theorem hom_lineMap : (h.hom.lineMap (PSpace.O1 ι)).Isomorphic L :=
  h.hasCoords.lineMap_isomorphic h.reg

theorem preimage_chart (i : ι) :
    h.hom ⁻¹ᵁ PSpace.chart i = T.unitOpen (s i) :=
  h.hasCoords.preimage_chart i

@[simp] theorem pull_hom (p : T' ⟶ T) :
    (h.pull p).hom = p ≫ h.hom :=
  (h.pull p).hasCoords.unique (h.hasCoords.comp p)

@[simp] theorem scale_hom (u : T.Rawˣ) :
    (h.scale u).hom = h.hom :=
  (h.scale u).hasCoords.unique (h.hasCoords.scale u)

end OAI.NumberTheory.Transcendence.LineBundle.Generates

namespace AlgebraicGeometry.PSpace

@[simp] theorem generates_X_hom : (generates_X ι).hom = 𝟙 (PSpace ι) :=
  (generates_X ι).hasCoords.unique hasCoords_X

@[simp] theorem generates_pull_X_hom (f : T ⟶ PSpace ι) :
    (generates_pull_X f).hom = f :=
  (generates_pull_X f).hasCoords.unique (hasCoords_pull_X f)

theorem universal (h : L.Generates s) :
    ∃! p : (T ⟶ PSpace ι) × T.Rawˣ,
      T.principalLine p.2 * p.1.lineMap (O1 ι) = L ∧
      ∀ i, p.2.val * p.1.rawMap (X i) = s i := by
  refine ⟨⟨h.hom, h.hasCoords.unit⟩, ⟨h.hasCoords.line_eq h.reg, h.hasCoords.unit_mul⟩, ?_⟩
  rintro ⟨f, u⟩ ⟨-, e⟩
  obtain rfl := h.hasCoords.unique (g := f) ⟨u, e⟩
  exact Prod.ext rfl (h.hasCoords.unit_unique e)

/-! ### Relative projective space -/

open Limits
variable (S : Scheme.{0})

/-- Relative O(1). -/
abbrev relO1 (ι : Type) : (S ⨯ PSpace ι).Line :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).lineMap (O1 ι)

/-- Relative coordinate sections. -/
abbrev relX (i : ι) : (S ⨯ PSpace ι).Raw :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).rawMap (X i)

theorem reg_relX (i : ι) : (relO1 S ι).Reg (relX S i) :=
  (reg_X i).pull _

theorem hasCoords_relX : HasCoords prod.snd (relX S (ι := ι)) :=
  hasCoords_pull_X _

theorem generates_relX (ι : Type) : (relO1 S ι).Generates (relX S) :=
  generates_pull_X _

@[simp] theorem unitOpen_relX (i : ι) :
    (S ⨯ PSpace ι).unitOpen (relX S i) = relChart S i :=
  ((hasCoords_relX S).preimage_chart i).symm

theorem isUnit_relX (i : ι) (x : ↥(S ⨯ PSpace ι)) :
    IsUnit (relX S i x) ↔ x ∈ relChart S i :=
  ((hasCoords_relX S).mem_chart i x).symm

theorem relX_mul_relRatio (i j : ι) (x : ↥(S ⨯ PSpace ι)) (hi : x ∈ relChart S i) :
    relX S i x * (S ⨯ PSpace ι).germOs _ x hi (relRatio S i j) = relX S j x :=
  (hasCoords_relX S).mul_app_ratio i j x hi

variable {S}

theorem rawMap_relX (f : T ⟶ S ⨯ PSpace ι) (i : ι) :
    f.rawMap (relX S i) = (f ≫ prod.snd).rawMap (X i) := by
  rw [Scheme.Hom.comp_rawMap]; rfl

theorem lineMap_relO1 (f : T ⟶ S ⨯ PSpace ι) :
    f.lineMap (relO1 S ι) = (f ≫ prod.snd).lineMap (O1 ι) := by
  rw [Scheme.Hom.comp_lineMap]; rfl

@[simp] theorem prod_lift_rawMap_relX (a : T ⟶ S) (f : T ⟶ PSpace ι) (i : ι) :
    (prod.lift a f).rawMap (relX S i) = f.rawMap (X i) := by
  rw [rawMap_relX, prod.lift_snd]

@[simp] theorem prod_lift_lineMap_relO1 (a : T ⟶ S) (f : T ⟶ PSpace ι) :
    (prod.lift a f).lineMap (relO1 S ι) = f.lineMap (O1 ι) := by
  rw [lineMap_relO1, prod.lift_snd]

end AlgebraicGeometry.PSpace
end
end

/- Geo.Ideal.Line -/
section
/-! # Effective Cartier ideals to line bundles -/

noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {L M : LineBundle R} {x : X} {s t : R.Raw}

/-- Regularity against a non-zero-divisor section. -/
lemma RegAt.div (hs : L.RegAt x s) (hr : ∀ᶠ y in 𝓝 x, s y ∈ (R y)⁰)
    (ht : (L * M).RegAt x (s * t)) : M.RegAt x t :=
  M.sheets.regAt_reflect (b := (L * M).sheets) (f := fun y a ↦ s y * a)
    (fun _ h ↦ hs.mul h)
    (hr.mono fun _ h _ _ e ↦ (mul_cancel_left_mem_nonZeroDivisors h).mp e) ht

lemma Reg.div (hs : L.Reg s) (hr : ∀ x, s x ∈ (R x)⁰)
    (ht : (L * M).Reg (s * t)) : M.Reg t :=
  fun x ↦ (hs x).div (Eventually.of_forall hr) (ht x)

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.Scheme.IdealSheafData

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {I : X.IdealSheafData}

section

variable {A : Type*} [CommRing A] {a b : A}

lemma span_le_mul_iff (ha : a ∈ A⁰) :
    Ideal.span {a} ≤ Ideal.span {a * b} ↔ IsUnit b := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change a ∈ Ideal.span {a * b} ↔ _
  rw [Ideal.mem_span_singleton, isUnit_iff_exists_inv]
  exact exists_congr fun c ↦ by
    rw [mul_assoc]
    conv_rhs => rw [← mul_cancel_left_mem_nonZeroDivisors ha, mul_one]
    exact eq_comm

lemma exists_unit_of_span_eq (ha : a ∈ A⁰) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ u, IsUnit u ∧ u * a = b := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp
    (h.ge (Ideal.subset_span (Set.mem_singleton b)))
  exact ⟨c, (span_le_mul_iff ha).mp h.le, mul_comm ..⟩

end

namespace IsCartier

variable {e : X.Raw}

private lemma cover (h : I.IsCartier) (he : ∀ x, I.stalk x = Ideal.span {e x})
    (x : X) : ∃ u : X.Rawˣ, X.RegAt x (↑(u⁻¹) * e) := by
  obtain ⟨s,hs,hs'⟩ := h.exists_span x
  have ex (y : X) : ∃ a, IsUnit a ∧
      (I.stalk y = Ideal.span {s y} → a * e y = s y) := by
    by_cases hy : I.stalk y = Ideal.span {s y}
    · obtain ⟨a,ha,ea⟩ := exists_unit_of_span_eq
        ((h.principal y).of_le_span (he y).le) ((he y).symm.trans hy)
      exact ⟨a,ha,fun _ ↦ ea⟩

    · exact ⟨1,isUnit_one,fun h' ↦ False.elim (hy h')⟩
  choose a ha ea using ex
  have hu : IsUnit a := Pi.isUnit_iff.mpr ha
  refine ⟨hu.unit⁻¹,?_⟩
  rw [inv_inv]
  exact hs.congr (hs'.mono fun y hy ↦ (ea y hy.1).symm)

private lemma compat {x : X} {u v : X.Rawˣ} (hr : ∀ y, e y ∈ (X.Os y)⁰)
    (hu : X.RegAt x (↑(u⁻¹) * e)) (hv : X.RegAt x (↑(v⁻¹) * e)) :
    (1 : X.Line).RegAt x ((u⁻¹).val * v.val) := by
  refine hv.line.div (Eventually.of_forall fun y ↦
    mul_mem (isUnit_apply _ _).mem_nonZeroDivisors (hr y)) ?_
  rw [one_mul]
  have eq : ↑(v⁻¹) * e * (↑(u⁻¹) * v.val) = ↑(u⁻¹) * e := by
    calc
      _ = ↑(u⁻¹) * (v.val * (↑(v⁻¹) * e)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv_cancel_left]
  exact eq.symm ▸ hu.line

lemma exists_line_reg (h : I.IsCartier) (he : ∀ x, I.stalk x = Ideal.span {e x}) :
    ∃ L : X.Line, L.Reg e := by
  let a : Atlas X.𝒪 :=
    { Frame := fun x (u : X.Rawˣ) ↦ X.RegAt x ((u⁻¹).val * e)
      cover := cover h he
      eventually := fun hx ↦ hx.eventually
      compat := fun hu hv ↦ compat
        (fun y ↦ (h.principal y).of_le_span (he y).le) hu hv }
  refine ⟨a.line,fun x ↦ ?_⟩
  obtain ⟨u,hu⟩ := a.cover x
  exact (a.regAt_line hu).frame_iff'.mpr hu

lemma exists_line (h : I.IsCartier) :
    ∃ (L : X.Line) (e : X.Raw), L.Reg e ∧ ∀ x, I.stalk x = Ideal.span {e x} := by
  choose e hr he using h.exists_stalk
  obtain ⟨L,hL⟩ := h.exists_line_reg he
  exact ⟨L,e,hL,he⟩

end IsCartier

lemma fgAt_span_line {L : X.Line} {e : X.Raw} {x : X} (h : L.RegAt x e) :
    FGAt x (fun y ↦ Ideal.span {e y}) := by
  obtain ⟨u,hu⟩ := L.exists_frame' x
  refine (fgAt_span_singleton (hu.frame_iff'.mp h)).congr
    (Eventually.of_forall fun y ↦ ?_)
  exact Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit y) (e y)

lemma exists_ideal_line {L : X.Line} {e : X.Raw} (h : L.Reg e) :
    ∃ I : X.IdealSheafData, ∀ x, I.stalk x = Ideal.span {e x} :=
  ⟨ofStalk _ (fun x ↦ (fgAt_span_line (h x)).qcAt), fun _ ↦ by rw [stalk_ofStalk]⟩

lemma fg_line {L : X.Line} {e : X.Raw} (h : L.Reg e)
    (he : ∀ x, I.stalk x = Ideal.span {e x}) : I.FG := by
  rw [fg_iff, funext he]
  exact fun x ↦ fgAt_span_line (h x)

lemma isCartier_line {L : X.Line} {e : X.Raw} (h : L.Reg e)
    (hr : ∀ x, e x ∈ (X.Os x)⁰) (he : ∀ x, I.stalk x = Ideal.span {e x}) :
    I.IsCartier :=
  ⟨fg_line h he, fun x ↦ ⟨_,hr x,he x⟩⟩

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

/- Geo.Blowup.Projection -/
section
/-! # Projection to projective space from a blowup

When a family of sections generates an ideal that becomes effective Cartier,
the corresponding map to projective space exists on the blowup.

* `PSpace.Incidence`: cross-relations for sections (not necessarily generating)
* `IsBlowup.exists_incidence`
* `IsBlowup.originProjection` blowing up the origin of affine space
-/

noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {T T' : Scheme.{0}} {ι : Type}

namespace PSpace

/-- Incidence equations. -/
def Incidence (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∀ i j, s i * f.rawMap (X j) = s j * f.rawMap (X i)

variable {f g : T ⟶ PSpace ι} {s t : ι → T.Raw}

lemma HasCoords.incidence (h : HasCoords f s) : Incidence f s :=
  h.cross (hasCoords_pull_X f)

namespace Incidence

lemma scale (h : Incidence f s) (a : T.Raw) :
    Incidence f (fun i ↦ a * s i) := fun i j ↦ by
  rw [mul_assoc, mul_assoc, h]

lemma comp (h : Incidence f s) (p : T' ⟶ T) :
    Incidence (p ≫ f) (fun i ↦ p.rawMap (s i)) := fun i j ↦ by
  rw [Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
    ← map_mul, h]

lemma of_scale {a : T.Raw} (h : Incidence f s)
    (hr : ∀ x, a x ∈ (T.Os x)⁰) (e : ∀ i, a * t i = s i) :
    Incidence f t := by
  intro i j
  have hs := h i j
  rw [← e, ← e, mul_assoc, mul_assoc] at hs
  exact funext fun x ↦ (mul_cancel_left_mem_nonZeroDivisors (hr x)).mp (congrFun hs x)

lemma hasCoords (h : Incidence f s) (hu : ∀ x : T, ∃ i, IsUnit (s i x)) :
    HasCoords f s :=
  (hasCoords_pull_X f).of_cross hu fun i j ↦ by
    rw [mul_comm, h, mul_comm]

lemma exists_scale (h : Incidence f s) :
    ∃ a, ∀ i, a * f.rawMap (X i) = s i := by
  have ex (x : T) : ∃ b, ∀ i, b * f.rawMap (X i) x = s i x := by
    obtain ⟨j,hj⟩ := (hasCoords_pull_X f).exists_isUnit x
    obtain ⟨b,eb⟩ := show _ ∣ s j x from hj.dvd
    refine ⟨b, fun i ↦ hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ← eb, mul_comm _ (s i x)]
    exact congrFun (h j i) x
  choose a ea using ex
  exact ⟨a, fun i ↦ funext fun x ↦ ea x i⟩

lemma mul_germ_ratio (h : Incidence f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * f.mapOs x ((PSpace ι).germOs _ _ hx (ratio i j)) = s j x := by
  obtain ⟨a,ea⟩ := h.exists_scale
  rw [← ea, ← ea, Pi.mul_apply, Pi.mul_apply, mul_assoc,
    (hasCoords_pull_X f).mul_germ_ratio]

private lemma span_eq {a : T.Raw} (ea : ∀ i, a * f.rawMap (X i) = s i) (x : T) :
    Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {a x} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← ea]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
    rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,(congrFun (ea i) x).symm⟩)

lemma mem_chart (h : Incidence f s) (i : ι) (x : T)
    (hc : PrincipalCartier (Ideal.span (Set.range fun j ↦ s j x))) :
    f x ∈ chart i ↔ Ideal.span (Set.range fun j ↦ s j x) ≤ Ideal.span {s i x} := by
  obtain ⟨a,ea⟩ := h.exists_scale
  rw [span_eq ea, ← ea i, Pi.mul_apply, span_le_mul_iff (hc.of_le_span (span_eq ea x).le)]
  exact (hasCoords_pull_X f).mem_chart ..

lemma unique (h : Incidence f s) (h' : Incidence g s)
    (hc : ∀ x, PrincipalCartier (Ideal.span (Set.range fun j ↦ s j x))) :
    f = g := by
  obtain ⟨a,ea⟩ := h.exists_scale
  exact (hasCoords_pull_X f).unique
    ((h'.of_scale (fun x ↦ (hc x).of_le_span (span_eq ea x).le) ea).hasCoords
      (hasCoords_pull_X f).exists_isUnit)

end Incidence

lemma generates_of_span {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (h : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    ∃ t : ι → T.Raw, M.Generates t ∧ ∀ i, e * t i = s i := by
  have hd (i x) : e x ∣ s i x :=
    Ideal.mem_span_singleton.mp ((h x).le (Ideal.subset_span ⟨i,rfl⟩))
  choose t ht using hd
  have eq (i) : e * t i = s i := funext fun x ↦ (ht i x).symm
  refine ⟨t,⟨fun i ↦ he.div hr (by rw [eq]; exact hs i), fun x ↦ ?_⟩,eq⟩
  have pc : PrincipalCartier (Ideal.span {e x}) := ⟨_,hr x,rfl⟩
  obtain ⟨i,hi⟩ := pc.le_of_iSup (fun i ↦ Ideal.span {s i x})
    (by simpa only [Ideal.span_range_eq_iSup] using h x)
  rw [ht i x] at hi
  exact ⟨i,(span_le_mul_iff (hr x)).mp hi⟩

lemma exists_incidence {L : T.Line} {I : T.IdealSheafData}
    (hc : I.IsCartier) (hs : ∀ i, L.Reg (s i))
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! f, Incidence f s := by
  obtain ⟨N,e,he,ee⟩ := hc.exists_line
  obtain ⟨t,ht,et⟩ := generates_of_span (M := N⁻¹ * L) he
    (fun x ↦ (hc.principal x).of_le_span (ee x).le) (by rwa [mul_inv_cancel_left])
    (fun x ↦ (h x).symm.trans (ee x))
  have hi : Incidence ht.hom s := by rw [← funext et]; exact ht.hasCoords.incidence.scale e
  exact ⟨_,hi,fun _ hg ↦ (hi.unique hg (fun x ↦ (h x) ▸ hc.principal x)).symm⟩

lemma Incidence.lineMap_isomorphic (h : Incidence f s)
    {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (heq : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    (f.lineMap (O1 ι)).Isomorphic M := by
  obtain ⟨t,ht,et⟩ := generates_of_span he hr hs heq
  exact ((h.of_scale hr et).hasCoords ht.exists_isUnit).lineMap_isomorphic ht.reg

end PSpace

namespace Scheme.IdealSheafData

lemma stalk_comap_span {I : T.IdealSheafData} {s : ι → T.Raw}
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : T' ⟶ T) (y : T') :
    (I.comap p).stalk y = Ideal.span (Set.range fun i ↦ p.rawMap (s i) y) := by
  rw [stalk_comap, h, Ideal.map_span, ← Set.range_comp]
  rfl

namespace IsBlowup

variable {p : T' ⟶ T} {I : T.IdealSheafData} {s : ι → T.Raw}

lemma exists_incidence (h : I.IsBlowup p) {L : T.Line}
    (hs : ∀ i, L.Reg (s i)) (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! g, PSpace.Incidence g (fun i ↦ p.rawMap (s i)) :=
  PSpace.exists_incidence h.isCartier (fun i ↦ (hs i).pull p) (stalk_comap_span he p)

lemma mem_chart_of_incidence (h : I.IsBlowup p) {g : T' ⟶ PSpace ι}
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i)))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) (i : ι) (y : T') :
    g y ∈ PSpace.chart i ↔
      (I.comap p).stalk y ≤ Ideal.span {p.rawMap (s i) y} := by
  rw [stalk_comap_span he]
  exact hg.mem_chart i y ((stalk_comap_span he p y) ▸ h.isCartier.principal y)

end IsBlowup
end Scheme.IdealSheafData
end AlgebraicGeometry
end
end

/- Geo.Ideal.Colon -/
section
/-! # Ideal quotients -/

noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Colon with denominator an ideal. -/
def quotBy (I J : Ideal R) : Ideal R := I.colon J

variable {I J K : Ideal R}

lemma mem_quotBy {a : R} : a ∈ I.quotBy J ↔ ∀ b ∈ J, a * b ∈ I :=
  Submodule.mem_colon

lemma mem_quotBy_span_singleton {a b : R} :
    a ∈ I.quotBy (span {b}) ↔ a * b ∈ I :=
  mem_colon_span_singleton

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I :=
  ⟨fun h ↦ mul_le.mpr fun _ ha _ hb ↦ mem_quotBy.mp (h ha) _ hb,
   fun h _ ha ↦ mem_quotBy.mpr fun _ hb ↦ h (mul_mem_mul ha hb)⟩

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma le_quotBy : I ≤ I.quotBy J :=
  le_quotBy_iff.mpr mul_le_left

lemma quotBy_mono {I' J' : Ideal R} (h : I ≤ I') (h' : J' ≤ J) :
    I.quotBy J ≤ I'.quotBy J' :=
  le_quotBy_iff.mpr ((mul_mono le_rfl h').trans (quotBy_mul_le.trans h))

variable (I J K)

lemma map_quotBy_le (φ : R →+* S) :
    (I.quotBy J).map φ ≤ (I.map φ).quotBy (J.map φ) := by
  rw [le_quotBy_iff, ← Ideal.map_mul]
  exact map_mono quotBy_mul_le

lemma quotBy_top : I.quotBy ⊤ = I :=
  le_antisymm (by simpa using (quotBy_mul_le (I := I) (J := ⊤))) le_quotBy

lemma quotBy_sup : I.quotBy (J ⊔ K) = I.quotBy J ⊓ I.quotBy K :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, mul_sup, sup_le_iff,
    le_inf_iff, le_quotBy_iff, le_quotBy_iff]

lemma quotBy_mul : I.quotBy (J * K) = (I.quotBy K).quotBy J :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, le_quotBy_iff, le_quotBy_iff, mul_assoc]

lemma bot_quotBy_span_eq_bot (x : R) :
    (⊥ : Ideal R).quotBy (span {x}) = ⊥ ↔ x ∈ R⁰ := by
  rw [← le_bot_iff, mem_nonZeroDivisors_iff_right]
  exact ⟨fun h _ e ↦ h (mem_quotBy_span_singleton.mpr e),
    fun h _ e ↦ h _ (mem_quotBy_span_singleton.mp e)⟩

lemma _root_.IsLocalization.map_quotBy (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.quotBy J).map (algebraMap R A) =
      (I.map (algebraMap R A)).quotBy (J.map (algebraMap R A)) := by
  induction J, hJ using Submodule.fg_induction with
  | singleton x =>
    change (I.quotBy (span {x})).map _ = (I.map _).quotBy ((span {x}).map _)
    rw [Ideal.map_span, Set.image_singleton]
    apply (Function.LeftInverse.injective (IsLocalization.map_under M A))
    ext y
    rw [mem_under, mem_under, mem_quotBy_span_singleton, ← map_mul,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M]
    simp only [mem_quotBy_span_singleton, mul_assoc]
  | sup J₁ J₂ _ _ ih₁ ih₂ =>
    rw [Ideal.map_sup, quotBy_sup, quotBy_sup, IsLocalization.map_inf M, ih₁, ih₂]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

lemma Represents.quotBy {I J : IdealFamily X} {U : X.Opens} (hU : IsAffineOpen U)
    {A B : Ideal Γ(X, U)} (h : Represents I A) (h' : Represents J B) (hB : B.FG) :
    Represents (fun y ↦ (I y).quotBy (J y)) (A.quotBy B) := by
  intro y hy
  dsimp only
  rw [← h y hy, ← h' y hy]
  let := (X.germOs U y hy).toAlgebra
  have : IsLocalization (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl (X.Os y) :=
    hU.isLocalization_stalk ⟨y,hy⟩
  exact IsLocalization.map_quotBy (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl _ A hB

lemma QCAt.quotBy {I J : IdealFamily X} (h : QCAt x I) (h' : FGAt x J) :
    QCAt x (fun y ↦ (I y).quotBy (J y)) := by
  obtain ⟨U,hx,A,hA⟩ := h
  obtain ⟨V,hv,hv',B,hB,hr⟩ := h'.exists_affine_nhds (U.isOpen.eventually_mem hx)
  exact ⟨V,hv,_,(hA.res (homOfLE (fun y ↦ hv' y))).quotBy V.2 hr hB⟩

lemma FGAt.quotBy {I J : IdealFamily X} [IsLocallyNoetherian X]
    (h : FGAt x I) (h' : FGAt x J) :
    FGAt x (fun y ↦ (I y).quotBy (J y)) :=
  (h.qcAt.quotBy h').fgAt

/-- Ideal quotient (in quasi-coherent ideals); agrees stalkwise when the denominator is FG. -/
def quotBy (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ K : {K // K * J ≤ I}, K.val

variable {I J K : X.IdealSheafData}

lemma stalk_quotBy_le (x : X) :
    (I.quotBy J).stalk x ≤ (I.stalk x).quotBy (J.stalk x) := by
  rw [quotBy, stalk_iSup]
  exact iSup_le fun K ↦ Ideal.le_quotBy_iff.mpr
    (by rw [← stalk_mul]; exact stalk_mono K.property x)

lemma le_quotBy_iff_stalk :
    K ≤ I.quotBy J ↔ ∀ x, K.stalk x ≤ (I.stalk x).quotBy (J.stalk x) := by
  refine ⟨fun h x ↦ (stalk_mono h x).trans (stalk_quotBy_le x), fun h ↦ ?_⟩

  have : K * J ≤ I := by simpa only [le_iff_stalk, stalk_mul, ← Ideal.le_quotBy_iff] using h
  exact le_iSup (fun K : {K // K * J ≤ I} ↦ K.val) ⟨K,this⟩

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I := by
  rw [le_quotBy_iff_stalk, le_iff_stalk]
  simp only [Ideal.le_quotBy_iff, stalk_mul]

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma stalk_quotBy (I : X.IdealSheafData) (h : J.FG) (x : X) :
    (I.quotBy J).stalk x = (I.stalk x).quotBy (J.stalk x) := by
  have hh y := (I.qcAt_stalk y).quotBy (h.fgAt y)
  have le : ofStalk _ hh ≤ I.quotBy J := by rw [le_quotBy_iff_stalk, stalk_ofStalk]; intro; rfl
  have := stalk_mono le x
  rw [stalk_ofStalk] at this
  exact le_antisymm (stalk_quotBy_le x) this

lemma ideal_quotBy (I : X.IdealSheafData) (h : J.FG) (U : X.affineOpens) :
    (I.quotBy J).ideal U = (I.ideal U).quotBy (J.ideal U) :=
  ideal_ext U.2 fun x hx ↦ by
    rw [map_germOs_ideal, stalk_quotBy _ h]
    exact ((I.represents_ideal U).quotBy U.2 (J.represents_ideal U) (h U) x hx).symm

lemma comap_quotBy_le {Y : Scheme.{u}} (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I.quotBy J).comap f ≤ (I.comap f).quotBy (J.comap f) := by
  rw [le_quotBy_iff, ← comap_mul]
  exact comap_mono f quotBy_mul_le

lemma IsCartier.bot_quotBy (h : I.IsCartier) : (⊥ : X.IdealSheafData).quotBy I = ⊥ :=
  ext_stalk fun x ↦ by
    obtain ⟨a,ha,e⟩ := h.exists_stalk x
    rw [stalk_quotBy _ h.fg, e, stalk_bot, Ideal.bot_quotBy_span_eq_bot]
    exact ha

lemma isCartier_of_bot_quotBy (hf : I.FG) (h : (⊥ : X.IdealSheafData).quotBy I = ⊥)
    (he : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier where
  fg := hf
  exists_stalk x := by
    obtain ⟨a,e⟩ := he x
    refine ⟨a,?_,e⟩
    have := congrArg (stalk · x) h
    change stalk _ x = _ at this
    rwa [stalk_quotBy _ hf, stalk_bot, e, Ideal.bot_quotBy_span_eq_bot] at this

lemma isCartier_of_comap {Y : Scheme.{u}} (f : Y ⟶ X) (hd : f.ker = ⊥)
    (hc : (I.comap f).IsCartier) (hf : I.FG)
    (he : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine isCartier_of_bot_quotBy hf ?_ he
  have := comap_quotBy_le ⊥ I f
  rwa [comap_bot, hc.bot_quotBy, le_bot_iff, comap_eq_bot_iff, hd, le_bot_iff] at this

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

/- Geo.Blowup.Proper -/
section
/-! # Projective embeddings of blowups

If sections of some line bundle generate a center, the corresponding
map of the blowup into relative projective space is a closed immersion.
We argue by identifying the scheme-theoretic image: the incidence equations
descend to the image, implying that the center pulls back to a locally
principal ideal; a schematic density argument using the annihilator of this
ideal then shows it's Cartier.

Consequently blowups with finite-type center are proper. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

variable {T U : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle.Reg

variable {L : T.Line} {s t : T.Raw}

lemma zero_of_ker (h : L.Reg s) (p : U ⟶ T) (hp : p.ker = ⊥) (hs : p.rawMap s = 0) :
    s = 0 := by
  obtain ⟨I,e⟩ := Scheme.IdealSheafData.exists_ideal_line h
  have hi : I ≤ p.ker :=
    (p.le_ker_iff_stalk I).mpr fun x ↦ by
      rw [e, Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.mpr (congrFun hs x)
  have hb : I = ⊥ := le_bot_iff.mp (hi.trans hp.le)
  funext y
  have hy := (e y).symm
  rw [hb, Scheme.IdealSheafData.stalk_bot] at hy
  exact Ideal.span_singleton_eq_bot.mp hy

lemma eq_of_ker (h : L.Reg s) (ht : L.Reg t) (p : U ⟶ T)
    (hp : p.ker = ⊥) (e : p.rawMap s = p.rawMap t) : s = t :=
  sub_eq_zero.mp ((h.sub ht).zero_of_ker p hp (by rw [map_sub, e, sub_self]))

end OAI.NumberTheory.Transcendence.LineBundle.Reg

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {ι : Type}

namespace PSpace.Incidence

variable {L : T.Line} {s : ι → T.Raw} {f : T ⟶ PSpace ι}

lemma of_ker (p : U ⟶ T) (hp : p.ker = ⊥) (hs : ∀ i, L.Reg (s i))
    (h : Incidence (p ≫ f) (fun i ↦ p.rawMap (s i))) :
    Incidence f s := by
  intro i j
  refine ((hs i).mul ((reg_X j).pull f)).eq_of_ker ((hs j).mul ((reg_X i).pull f)) p hp ?_
  rw [map_mul, map_mul, ← RingHom.comp_apply _ _ (X j),
    ← RingHom.comp_apply _ _ (X i), ← Hom.comp_rawMap]
  exact h i j

lemma exists_reg_scale (h : Incidence f s) (hs : ∀ i, L.Reg (s i)) :
    ∃ a : T.Raw, (L / f.lineMap (O1 ι)).Reg a ∧ ∀ i, a * f.rawMap (X i) = s i := by
  obtain ⟨a,e⟩ := h.exists_scale
  refine ⟨a,fun x ↦ ?_,e⟩
  obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
  apply OAI.NumberTheory.Transcendence.LineBundle.RegAt.of_mul _ (((reg_X i).pull f) x) hi
  rw [mul_div_cancel, mul_comm _ a, e]
  exact hs i x

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.span_mul
    (h : L.Generates s) (a : T.Raw) (x : T) :
    Ideal.span (Set.range fun i ↦ a x * s i x) = Ideal.span {a x} := by
  obtain ⟨i,hi⟩ := h.exists_isUnit x
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

lemma isCartier (h : Incidence f s) (hs : ∀ i, L.Reg (s i))
    {I : T.IdealSheafData} (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : U ⟶ T) (hp : p.ker = ⊥) (hc : (I.comap p).IsCartier) :
    I.IsCartier := by
  obtain ⟨a,ha,ea⟩ := h.exists_reg_scale hs
  have e (x) : I.stalk x = Ideal.span {a x} := by
    simp_rw [he, ← ea]
    exact (generates_pull_X f).span_mul a x
  exact isCartier_of_comap p hp hc (fg_line ha e) (fun x ↦ ⟨_,e x⟩)

end PSpace.Incidence

private lemma ker_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) : f.toImage.ker = ⊥ := by
  have ke : f.imageι.ker = f.ker := f.ker.ker_subschemeι
  let i := f.toImage.imageι
  have le : (i ≫ f.imageι).ker ≤ f.imageι.ker := by
    rw [ke]
    have e : f.toImage.toImage ≫ i ≫ f.imageι = f := by simp [i]
    exact (map_bot _).ge.trans (((map_gc _).monotone_u bot_le).trans
      ((Hom.ker_comp _ _).ge.trans (congrArg Hom.ker e).le))
  let a := IsClosedImmersion.lift _ _ le
  have e : a ≫ i = 𝟙 _ := by
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac ..
  apply le_bot_iff.mp
  have ei : i.ker = f.toImage.ker := f.toImage.ker.ker_subschemeι
  rw [← ei, ← map_bot i]
  exact ((map_gc _).monotone_u bot_le).trans
    ((Hom.ker_comp a i).ge.trans (by rw [e, ← map_bot, IdealSheafData.map_id]))

namespace Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {L : X.Line} {s : ι → X.Raw} {g : Y ⟶ PSpace ι}

private lemma iso_image (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i)))
    (j : T ⟶ X ⨯ PSpace ι) [Mono j] (q : Y ⟶ T)
    (hq : q.ker = ⊥) (e : q ≫ j = prod.lift p g) :
    IsIso q := by
  let r := j ≫ prod.fst
  let t := j ≫ prod.snd
  have er : q ≫ r = p := by unfold r; rw [← Category.assoc, e, prod.lift_fst]
  have et : q ≫ t = g := by unfold t; rw [← Category.assoc, e, prod.lift_snd]
  have hi : PSpace.Incidence t (fun i ↦ r.rawMap (s i)) := by
    refine .of_ker q hq (fun i ↦ (hs i).pull r) ?_
    simp only [et, ← RingHom.comp_apply, ← Hom.comp_rawMap, er]
    exact hg
  have hc := hi.isCartier (fun i ↦ (hs i).pull r) (stalk_comap_span he r)
    q hq (by rw [← comap_comp, er]; exact h.isCartier)

  obtain ⟨a,ea,-⟩ := h.universal r hc
  change a ≫ p = r at ea
  have ag := hg.comp a
  simp only [← RingHom.comp_apply, ← Hom.comp_rawMap, ea] at ag
  have ea' : a ≫ g = t :=
    ag.unique hi (fun x ↦ (stalk_comap_span he r x) ▸ hc.principal x)
  refine ⟨a, h.unique h.isCartier (by rw [Category.assoc, ea]; exact er)
    (Category.id_comp _), ?_⟩
  rw [← cancel_mono j, Category.assoc, e, Category.id_comp]
  exact prod.hom_ext (by rw [Category.assoc, prod.lift_fst]; exact ea)
    (by rw [Category.assoc, prod.lift_snd]; exact ea')

theorem isClosedImmersion_incidence (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i))) :
    IsClosedImmersion (prod.lift p g) := by
  have := iso_image h hs he hg (prod.lift p g).imageι _ (ker_toImage _) (Hom.toImage_imageι _)
  rw [← (prod.lift p g).toImage_imageι]
  infer_instance

lemma isProjective_of_span [Finite ι] (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    IsProjective p := by
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs he
  exact ⟨ι,‹_›,g,h.isClosedImmersion_incidence hs he hg⟩

lemma _root_.AlgebraicGeometry.Scheme.IdealSheafData.FG.exists_span_raw
    [IsAffine X] (hf : I.FG) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, (1 : X.Line).Reg (s i)) ∧
      (∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨n,z,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hf U)
  change Ideal.span (Set.range z) = I.ideal U at e
  refine ⟨n,fun i ↦ X.rawOf ⊤ (z i),
    fun i x ↦ (X.regOn_rawOf ⊤ (z i) x trivial).line, fun x ↦ ?_⟩
  rw [← map_germOs_ideal I U x trivial, ← e, Ideal.map_span, ← Set.range_comp]
  simp only [X.rawOf_apply _ (show x ∈ (⊤ : X.Opens) from trivial)]
  rfl

lemma isProjective_of_isAffine [IsAffine X] (h : I.IsBlowup p) (hf : I.FG) :
    IsProjective p := by
  obtain ⟨_,_,hs,e⟩ := hf.exists_span_raw
  exact h.isProjective_of_span hs e

theorem proper (h : I.IsBlowup p) (hf : I.FG) : IsProper p := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) X.affineCover).mpr
    (fun i ↦ ?_)
  have := (h.baseChangeFlat (.of_hasPullback p (X.affineCover.f i))).isProjective_of_isAffine
    (hf.comap _)
  exact IsProjective.isProper (pullback.snd p (X.affineCover.f i))

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
end
end

/- Geo.Ideal.Map -/
section
/-!
# Ideals of scheme-theoretic images

Stalks on the image, for quasi-compact maps inducing
the topology. Also restriction of kernel to an open.
-/

noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y)

lemma stalk_map_le (x : X) :
    (I.map f).stalk (f x) ≤ (I.stalk x).comap (f.mapOs x) := by
  rw [← Ideal.map_le_iff_le_comap, ← stalk_comap]
  exact stalk_mono (I.comap_map_le f) x

variable [QuasiCompact f]

lemma mem_stalk_map_iff {y : Y} {s : Y.Raw} (hs : Y.RegAt y s) :
    s y ∈ (I.map f).stalk y ↔
      ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x ∈ I.stalk x := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ (I.map f).stalk z}, (I.map f).eventually_mem_stalk hs h,
      fun x hx => I.stalk_map_le f x hx⟩
  · rintro ⟨V,hV,h⟩
    apply ((I.subschemeι ≫ f).mem_stalk_ker_iff hs).mpr
    refine ⟨V,hV,fun x hx => ?_⟩
    change (I.subschemeι ≫ f).rawMap s x = 0
    rw [Hom.comp_rawMap, RingHom.comp_apply, Hom.rawMap_apply,
      ← RingHom.mem_ker, ker_mapOs_subschemeι]
    exact @h (I.subschemeι x) hx

lemma stalk_map_of_isInducing (hf : IsInducing f) (x : X) :
    (I.map f).stalk (f x) = (I.stalk x).comap (f.mapOs x) := by
  refine le_antisymm (I.stalk_map_le f x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [mem_stalk_map_iff _ _ hs, ← hf.nhds_eq_comap]
  exact I.eventually_mem_stalk (hs.map f x) ha

lemma stalk_map [IsPreimmersion f] (x : X) :
    (I.map f).stalk (f x) = (I.stalk x).comap (f.mapOs x) :=
  I.stalk_map_of_isInducing f f.isEmbedding.isInducing x

lemma comap_map [IsPreimmersion f] : (I.map f).comap f = I := by
  apply ext_stalk
  intro x
  rw [stalk_comap, stalk_map]
  exact Ideal.map_comap_of_surjective _ (f.stalkMap_surjective x) _

lemma comap_ker_of_isOpenImmersion {X' Y' : Scheme.{u}} {g : Y' ⟶ Y}
    [IsOpenImmersion g] {f' : X' ⟶ Y'} {i : X' ⟶ X}
    (sq : IsPullback f' i g f) : f.ker.comap g = f'.ker :=
  IdealSheafData.ext (funext fun U => (ideal_comap_of_isOpenImmersion ..).trans
    (ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ sq U).symm)

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

/- Geo.Ideal.Dense -/
section
/-! # Density of Cartier complements -/


open Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}} {x : X} {s t : X.Raw}

open IdealSheafData

lemma IdealSheafData.QCAt.exists_pow_mul_mem {I : IdealFamily X} (h : QCAt x I)
    (hs : X.RegAt x s) (ht : X.RegAt x t)
    (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y ∈ I y) :
    ∃ n : ℕ, s x ^ n * t x ∈ I x := by
  obtain ⟨U, hx, hu⟩ := IdealSheafData.exists_affine_nhds
    (he.and (h.eventually.and (hs.eventually.and ht.eventually)))
  have rs : X.RegOn (U.1 : Set X) s := fun y hy ↦ (hu y hy).2.2.1
  have rt : X.RegOn (U.1 : Set X) t := fun y hy ↦ (hu y hy).2.2.2
  obtain ⟨n, hn⟩ := exists_power_mem_sections U.2.isCompact
    (fun y hy ↦ (hu y hy).2.1) rt.sectionOf rs.sectionOf (fun y hy ↦ by
      rw [rs.germOs_sectionOf, rt.germOs_sectionOf]
      exact (hu y hy).1)
  have := mem_sections.mp hn x hx
  rw [map_mul, map_pow, rs.germOs_sectionOf, rt.germOs_sectionOf] at this
  exact ⟨n, this⟩

lemma RegAt.exists_pow_mul_eq_zero (hs : X.RegAt x s) (ht : X.RegAt x t)
    (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y = 0) :
    ∃ n : ℕ, s x ^ n * t x = 0 := by
  obtain ⟨n, hn⟩ := ((⊥ : X.IdealSheafData).qcAt_stalk x).exists_pow_mul_mem hs ht
    (he.mono fun _ h hy ↦ by simp [h hy])
  exact ⟨n, by simpa using hn⟩

lemma RegAt.eq_zero_of_eventually (hs : X.RegAt x s) (ht : X.RegAt x t)
    (h : s x ∈ (X.Os x)⁰) (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y = 0) :
    t x = 0 := by
  obtain ⟨n, hn⟩ := hs.exists_pow_mul_eq_zero ht he
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem h n)).mp (by rw [hn, mul_zero])

lemma RegAt.frequently_isUnit (hs : X.RegAt x s) (h : s x ∈ (X.Os x)⁰) :
    ∃ᶠ y in 𝓝 x, IsUnit (s y) :=
  fun hn ↦ one_ne_zero (hs.eq_zero_of_eventually (X.regAt_one _) h
    (hn.mono fun _ nh hy ↦ (nh hy).elim))

lemma RegAt.mem_closure_unitOpen (hs : X.RegAt x s) (h : s x ∈ (X.Os x)⁰) :
    x ∈ closure (X.unitOpen s : Set X) :=
  mem_closure_iff_frequently.mpr (((hs.frequently_isUnit h).and_eventually hs.eventually).mono
    fun _ hy ↦ hy.2.mem_unitOpen.mpr hy.1)

namespace IdealSheafData

variable {I : X.IdealSheafData}

lemma eq_zero_of_eventually {a : X.Os x} (ha : a ∈ (X.Os x)⁰) (hm : a ∈ I.stalk x)
    (ht : X.RegAt x t) (he : ∀ᶠ y in 𝓝 x, y ∉ I.support → t y = 0) :
    t x = 0 := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  apply hs.eq_zero_of_eventually ht ha
  filter_upwards [I.eventually_mem_stalk hs hm, he] with y hy ey unit
  exact ey (fun h ↦ (I.mem_support_iff_stalk_le.mp h hy) unit)

lemma mem_closure_compl {a : X.Os x} (ha : a ∈ (X.Os x)⁰) (hm : a ∈ I.stalk x) :
    x ∈ closure (I.support.compl : Set X) :=
  mem_closure_iff_frequently.mpr fun hn ↦
    one_ne_zero (eq_zero_of_eventually ha hm (X.regAt_one _)
      (hn.mono fun _ nh hy ↦ (nh hy).elim))

lemma IsCartier.dense_compl (h : I.IsCartier) :
    Dense (I.support.compl : Set X) := by
  intro x
  obtain ⟨a, ha, eq⟩ := h.exists_stalk x
  exact mem_closure_compl ha (by rw [eq]; exact Ideal.mem_span_singleton_self a)

end IdealSheafData
end AlgebraicGeometry.Scheme
end

/- Ideal -/
section
/-!
# Extending ideals

Some lemmas for compactification. We extend finite-type ideals on
quasi-compact opens by shrinking an ambient ideal, inductively enlarging
the region of finite generation one affine at a time.
-/


open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

lemma shrink_affine [IsAffine X] {U : X.Opens} (hU : IsCompact (U : Set X))
    (J : X.IdealSheafData) (hJ : ∀ x ∈ U, FGAt x J.stalk) :
    ∃ K ≤ J, K.FG ∧ ∀ x ∈ U, K.stalk x = J.stalk x := by
  let L := {K : X.IdealSheafData // K ≤ J ∧ K.FG}
  have : Nonempty L := ⟨⟨⊥, bot_le, fg_bot⟩⟩
  let p (K : L) x := J.stalk x ≤ K.val.stalk x
  have hm (K K' : L) (le : K.val ≤ K'.val) : p K ≤ p K' := fun x h =>
    le_trans h (stalk_mono le x)
  refine (compact_directed hU p
    (fun K K' => ⟨⟨_, sup_le K.2.1 K'.2.1, K.2.2.sup K'.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩) (fun x hx => ?_)).elim fun K hK =>
    ⟨K, K.2.1, K.2.2, fun x hx => (stalk_mono K.2.1 x).antisymm (hK x hx)⟩
  have eq (J : X.IdealSheafData) : Ideal.map (X.germOs ⊤ x trivial) (equivOfIsAffine J) =
      J.stalk x := J.map_germOs_ideal ⟨⊤,isAffineOpen_top _⟩ x trivial
  obtain ⟨I, le, fg, e⟩ := exists_fg_subideal (X.germOs ⊤ x trivial) (equivOfIsAffine J)
    (by rw [eq]; exact (hJ x hx).fg)
  obtain ⟨K, rfl⟩ := equivOfIsAffine.surjective I
  have e' : J.stalk x ≤ K.stalk x := by rw [← eq, ← eq]; exact e
  exact ⟨⟨K, le_of_isAffine le, fg_iff_of_isAffine.mpr fg⟩,
    (hJ x hx).eventually_le (K.qcAt_stalk x) e'⟩

lemma shrink_step {U : X.Opens} (hU : IsCompact (U : Set X))
    (J : X.IdealSheafData) (hJ : ∀ x ∈ U, FGAt x J.stalk)
    (f : Y ⟶ X) [IsAffine Y] [IsOpenImmersion f] [QuasiCompact f] :
    ∃ K ≤ J, (∀ x ∈ U, K.stalk x = J.stalk x) ∧
      ∀ x ∈ U ⊔ f.opensRange, FGAt x K.stalk := by
  obtain ⟨I, le, fg, eq⟩ := shrink_affine (f.isCompact_preimage hU) (J.comap f)
    (fun y hy => (J.fgAt_comap_iff f y).mpr (hJ _ hy))
  let K := J ⊓ I.map f
  have same (x) (hx : x ∈ U) : K.stalk x = J.stalk x := by
    rw [stalk_inf]; refine inf_eq_left.mpr ?_
    intro a ha
    obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
    rw [mem_stalk_map_iff _ _ hs, eventually_comap]
    filter_upwards [U.isOpen.mem_nhds hx, J.eventually_mem_stalk hs ha] with _ hy h y rfl
    rw [eq y hy, stalk_comap]
    exact Ideal.mem_map_of_mem _ h
  refine ⟨K, inf_le_left, same, ?_⟩
  rintro x (hx|⟨y, rfl⟩)
  · exact (hJ x hx).congr ((U.isOpen.eventually_mem hx).mono fun x hx => (same x hx).symm)
  rw [← fgAt_comap_iff _ f y]
  have e : K.comap f = I := by
    refine ext_stalk fun y => ?_
    rw [stalk_comap, stalk_inf, inf_eq_right.mpr ?_, ← stalk_comap, IdealSheafData.comap_map]
    have h := stalk_mono le y
    rw [stalk_comap] at h
    rw [stalk_map]
    exact (Ideal.comap_mono h).trans_eq (Ideal.comap_map_of_bijective _ (f.bijective_mapOs y))
  rw [e]
  exact fg.fgAt y

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma shrink {U : X.Opens} (hU : IsCompact (U : Set X))
    (J : X.IdealSheafData) (hJ : ∀ x ∈ U, FGAt x J.stalk) :
    ∃ K ≤ J, K.FG ∧ ∀ x ∈ U, K.stalk x = J.stalk x := by
  refine (compact_open_induction_on (X := X) (P := fun V =>
    ∃ K ≤ J, (∀ x ∈ U, K.stalk x = J.stalk x) ∧ ∀ x ∈ U ⊔ V, FGAt x K.stalk)
    ⊤ isCompact_univ ⟨J, le_rfl, fun _ _ => rfl, by rwa [sup_bot_eq]⟩ ?_).imp fun K h =>
      ⟨h.1, fg_iff.mpr fun x => h.2.2 x (.inr trivial), h.2.1⟩
  rintro V hV W ⟨K, le, e, fg⟩
  obtain ⟨L, le', e', fg'⟩ := shrink_step (U := U ⊔ V) (hU.union hV) K fg W.1.ι
  rw [Opens.opensRange_ι, sup_assoc] at fg'
  exact ⟨L, le'.trans le, fun x hx => (e' x (.inl hx)).trans (e x hx), fg'⟩

/-- Open complement of an ideal. -/
abbrev D (I : X.IdealSheafData) : X.Opens := I.support.compl
end

lemma mem_D {I : X.IdealSheafData} {x : X} :
    x ∈ D I ↔ I.stalk x = ⊤ :=
  (not_congr I.mem_support_iff_stalk_ne_top).trans not_not

lemma D_mul (I J : X.IdealSheafData) : D (I * J) = D I ⊓ D J := by
  ext; exact not_or

lemma D_mono {I J : X.IdealSheafData} (h : I ≤ J) : D I ≤ D J :=
  fun x hx => mem_D.mpr (top_unique ((mem_D.mp hx).ge.trans (stalk_mono h x)))

lemma D_comap (I : X.IdealSheafData) (f : Y ⟶ X) : D (I.comap f) = f ⁻¹ᵁ D I := by
  unfold D; rw [support_comap]; rfl

lemma comap_top_of_maps (I : X.IdealSheafData) (f : Y ⟶ X) (h : ∀ y, f y ∈ D I) :
    I.comap f = ⊤ := by
  refine ext_stalk fun y => ?_
  rw [stalk_top, ← mem_D, D_comap]
  exact h y

lemma fgAt_of_mem_D (I : X.IdealSheafData) (x : X) (hx : x ∈ D I) : FGAt x I.stalk :=
  (fgAt_top x).congr (((D I).isOpen.eventually_mem hx).mono fun _ hy => (mem_D.mp hy).symm)

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma admiss_map (f : Y ⟶ X) [QuasiCompact f] {U : X.Opens} {I : Y.IdealSheafData}
    (h : f ⁻¹ᵁ U ≤ D I) : U ≤ D (I.map f) := by
  unfold D; rw [support_map]
  have le : closure (f '' (I.support : Set Y)) ⊆ (U : Set X)ᶜ := by
    refine closure_minimal ?_ U.isOpen.isClosed_compl
    rintro _ ⟨y, hy, rfl⟩ hx
    exact (h hx) hy
  exact fun _ hx hy => le hy hx

lemma cut {U : X.Opens} (hU : IsCompact (U : Set X)) :
    ∃ I : X.IdealSheafData, I.FG ∧ D I = U := by
  let J := vanishingIdeal U.compl
  have e : D J = U := by ext; exact not_not
  obtain ⟨I, le, fg, same⟩ := shrink hU J (fun x hx => fgAt_of_mem_D J x (e.ge hx))
  refine ⟨I, fg, le_antisymm ((D_mono le).trans e.le) fun x hx =>
    mem_D.mpr ((same _ hx).trans (mem_D.mp (e.ge hx)))⟩

lemma extend [CompactSpace Y] {U : X.Opens} (hU : IsCompact (U : Set X))
    (f : Y ⟶ X) [IsOpenImmersion f] {I : Y.IdealSheafData}
    (fg : I.FG) (h : f ⁻¹ᵁ U ≤ D I) :
    ∃ J : X.IdealSheafData, J.FG ∧ U ≤ D J ∧ J.comap f = I := by
  have hu : U ≤ D (I.map f) := by
    exact admiss_map f h
  have hJ : ∀ x ∈ U ⊔ f.opensRange, FGAt x (I.map f).stalk := by
    rintro x (hx|⟨y,rfl⟩)
    · exact fgAt_of_mem_D _ _ (hu hx)
    rw [← fgAt_comap_iff, IdealSheafData.comap_map]
    exact fg.fgAt y
  obtain ⟨J, -, fg, e⟩ := shrink (U := U ⊔ f.opensRange)
    (hU.union (isCompact_range f.continuous)) _ hJ
  refine ⟨J, fg, fun x hx => mem_D.mpr ((e x (.inl hx)).trans (mem_D.mp (hu hx))), ?_⟩
  refine Eq.trans ?_ (I.comap_map f)
  refine ext_stalk fun y => ?_
  rw [stalk_comap, stalk_comap, e _ (.inr ⟨y,rfl⟩)]

end

/-! ## Cartier lemmas -/

open scoped nonZeroDivisors

lemma factor_principal {R : Type} [CommRing R] [IsLocalRing R] {I J : Ideal R}
    (h : PrincipalCartier (I * J)) : PrincipalCartier I := by
  have hn := h.not_le_maximal_mul
  rw [Ideal.mul_le] at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hn⟩ := hn
  have le : I * J ≤ Ideal.span {a * b} := by
    by_contra e
    exact hn (h.le_maximal_mul ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mul_mem_mul ha hb)) e (Ideal.mem_span_singleton_self _))
  obtain ⟨ha', hb'⟩ := mul_mem_nonZeroDivisors.mp (h.of_le_span le)
  refine ⟨a, ha', le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  intro x hx
  obtain ⟨c,e⟩ := Ideal.mem_span_singleton.mp (le (Ideal.mul_mem_mul hx hb))
  exact Ideal.mem_span_singleton.mpr ⟨c,
    (mul_cancel_right_mem_nonZeroDivisors hb').mp (e.trans (mul_right_comm ..))⟩

lemma factor_cartier {I J : X.IdealSheafData} (fg : I.FG) (h : (I * J).IsCartier) :
    I.IsCartier :=
  ⟨fg, fun x => factor_principal (stalk_mul I J x ▸ h.principal x)⟩

lemma dense_D {I : X.IdealSheafData} (h : I.IsCartier) :
    IsSchemeTheoreticallyDominant (D I).ι := by
  refine ⟨ext_stalk fun x => ?_⟩
  rw [stalk_bot]; refine bot_unique ?_
  intro b hb
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
  obtain ⟨a, ha, e⟩ := h.principal x
  suffices s x = 0 from this
  apply eq_zero_of_eventually (I := I) ha (e.ge (Ideal.mem_span_singleton_self _)) hs
  filter_upwards [(D I).ι.ker.eventually_mem_stalk hs hb] with y hy hy'
  let z : (D I : Scheme) := ⟨y, hy'⟩
  apply ((D I).ι.bijective_mapOs z).1
  refine Eq.trans ?_ (map_zero _).symm
  exact RingHom.mem_ker.mp ((D I).ι.stalk_ker_le z hy)

lemma range_pb {p : Z ⟶ X} {q : T ⟶ Y} {f : Y ⟶ X} {g : T ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] (sq : IsPullback q g f p) :
    p ⁻¹ᵁ f.opensRange = g.opensRange := by
  simpa using (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback sq ⊤).symm

lemma lift_interior {I : X.IdealSheafData} {p : Z ⟶ X} (b : I.IsBlowup p)
    (f : Y ⟶ X) [IsOpenImmersion f] (h : f.opensRange ≤ D I) :
    ∃ (g : Y ⟶ Z) (_ : IsOpenImmersion g), g ≫ p = f ∧ p ⁻¹ᵁ f.opensRange = g.opensRange := by
  have hc : (I.comap f).IsCartier := by
    rw [comap_top_of_maps I f (fun y => h ⟨y,rfl⟩)]
    exact isCartier_top
  have sq := b.isPullback (i := b.lift f hc) (.id hc) (by simp)
  have inst : IsOpenImmersion (b.lift f hc) := MorphismProperty.of_isPullback sq.flip inferInstance
  exact ⟨_, inst, b.lift_fac f hc,
    range_pb sq.flip⟩

/-! ## A two-open cover after blow-up -/

lemma shrink_open [CompactSpace X] {U V A B : X.Opens}
    (hu : IsCompact (U : Set X)) (hv : IsCompact (V : Set X))
    (ha : U ≤ A) (hb : V ≤ B) (cov : A ⊔ B = ⊤) :
    ∃ A' B' : X.Opens, IsCompact (A' : Set X) ∧ IsCompact (B' : Set X) ∧
      U ≤ A' ∧ V ≤ B' ∧ A' ≤ A ∧ B' ≤ B ∧ A' ⊔ B' = ⊤ := by
  have one {U A B : X.Opens} (h : IsCompact (U : Set X)) (le : U ≤ A)
      (cov : A ⊔ B = ⊤) :
      ∃ C : X.Opens, IsCompact (C : Set X) ∧ U ≤ C ∧ C ≤ A ∧ B ⊔ C = ⊤ := by
    have l : (U : Set X) ∪ (B : Set X)ᶜ ⊆ A := Set.union_subset le fun _ hx =>
      Or.resolve_right (cov.ge trivial) hx
    obtain ⟨W, hW, o, l', s⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
      (h.union B.isOpen.isClosed_compl.isCompact) A.isOpen l
    exact ⟨⟨W,o⟩, hW, fun _ hx => l' (.inl hx), s, top_unique (fun _ _ =>
      or_iff_not_imp_left.mpr fun hx => l' (.inr hx))⟩
  obtain ⟨C,hC,lC,rC,e⟩ := one hu ha cov
  obtain ⟨D,hD,lD,rD,e⟩ := one hv hb e
  exact ⟨C,D,hC,hD,lC,lD,rC,rD,e⟩

lemma D_sup (I J : X.IdealSheafData) : D (I ⊔ J) = D I ⊔ D J := by
  unfold D; rw [support_sup]
  ext; exact not_and_or

lemma chart_cover {I J : X.IdealSheafData} {p : Y ⟶ X} (b : (I ⊔ J).IsBlowup p) :
    b.chart le_sup_left ⊔ b.chart le_sup_right = ⊤ := by
  refine top_unique fun y _ => ?_
  change y ∈ b.chart le_sup_left ∨ y ∈ b.chart le_sup_right
  rw [b.mem_chart, b.mem_chart]
  have h := b.isCartier.principal y
  rw [IdealSheafData.comap_sup, stalk_sup] at h ⊢
  by_contra! e
  exact h.not_le_maximal_mul (sup_le (h.le_maximal_mul le_sup_left e.1)
    (h.le_maximal_mul le_sup_right e.2))

lemma chart_over {I J : X.IdealSheafData} {p : Y ⟶ X} (b : J.IsBlowup p) (le : I ≤ J) :
    b.chart le ⊓ p ⁻¹ᵁ D J = p ⁻¹ᵁ D I := by
  have l := D_mono le
  ext y
  have l' : y ∈ p ⁻¹ᵁ D I → y ∈ p ⁻¹ᵁ D J := fun h => l h
  rw [← D_comap, ← D_comap] at *
  change y ∈ b.chart le ∧ y ∈ D (J.comap p) ↔ y ∈ D (I.comap p)
  rw [b.mem_chart, mem_D, mem_D]
  rw [mem_D, mem_D] at l'
  exact ⟨fun ⟨h,e⟩ => top_unique (e.ge.trans h), fun h => ⟨le_top.trans h.ge, l' h⟩⟩

/-- Separate a pair of opens. After modification outside their union,
they extend to a cover. -/
lemma separate [CompactSpace X] [QuasiSeparatedSpace X] {U V : X.Opens}
    (hu : IsCompact (U : Set X)) (hv : IsCompact (V : Set X)) :
    ∃ (I : X.IdealSheafData) (Y : Scheme) (p : Y ⟶ X) (A B : Y.Opens),
      D I = U ⊔ V ∧ I.IsBlowup p ∧ IsProper p ∧
      IsCompact (A : Set Y) ∧ IsCompact (B : Set Y) ∧ A ⊔ B = ⊤ ∧
      A ⊓ p ⁻¹ᵁ (U ⊔ V) = p ⁻¹ᵁ U ∧ B ⊓ p ⁻¹ᵁ (U ⊔ V) = p ⁻¹ᵁ V := by
  obtain ⟨I,hI,rfl⟩ := cut hu
  obtain ⟨J,hJ,rfl⟩ := cut hv
  obtain ⟨Y,p,b⟩ := (I ⊔ J).exists_isBlowup
  have := b.proper (hI.sup hJ)
  have := (quasiCompact_iff_compactSpace p).mp inferInstance
  have l := chart_over b le_sup_left
  have r := chart_over b le_sup_right
  obtain ⟨A,B,cA,cB,sA,sB,tA,tB,e⟩ := shrink_open (p.isCompact_preimage hu)
    (p.isCompact_preimage hv) (l.ge.trans inf_le_left) (r.ge.trans inf_le_left)
    (chart_cover b)
  refine ⟨_,Y,p,A,B,D_sup I J,b,inferInstance,cA,cB,e,?_,?_⟩
  · rw [← D_sup]
    exact le_antisymm ((inf_le_inf_right _ tA).trans l.le)
      (le_inf sA (l.ge.trans inf_le_right))
  · rw [← D_sup]
    exact le_antisymm ((inf_le_inf_right _ tB).trans r.le)
      (le_inf sB (r.ge.trans inf_le_right))

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end

/- Denominators -/
section
/-!
# Opening up a morphism: affine denominator lemma

Let f : Y → X between affines, finite type, with f an open immersion over
a qc open U. We build a blowing-up ideal on X (unit over U) such that after
principalizing it, one can lift locally to Y wherever there is a point on
the strict transform. This uses denominators d cutting out opens over which
f is an isomorphism, along with numerators expressing generators of Γ(Y).
-/


open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

def pr (a : Γ(X, ⊤)) : X.IdealSheafData := ofIdealTop (Ideal.span {a})

lemma pr_fg (a : Γ(X, ⊤)) : (pr a).FG :=
  fun _ => Ideal.FG.map (Submodule.fg_span_singleton a) _

lemma pr_stalk (a : Γ(X, ⊤)) (x : X) :
    (pr a).stalk x = Ideal.span {X.germOs ⊤ x trivial a} := by
  obtain ⟨U,hx⟩ := IdealSheafData.exists_mem_affine x
  rw [← map_germOs_ideal _ U x hx, pr, ofIdealTop_ideal, map_germOs_res,
    Ideal.map_span, Set.image_singleton]

lemma pr_comap (a : Γ(X, ⊤)) (f : Y ⟶ X) :
    (pr a).comap f = pr (f.appTop a) := by
  refine ext_stalk fun y => ?_
  erw [stalk_comap, pr_stalk, Ideal.map_span, Set.image_singleton,
    f.mapOs_germOs, pr_stalk]
  rfl

lemma D_pr (a : Γ(X, ⊤)) : D (pr a) = X.basicOpen a := by
  ext x
  change x ∈ D (pr a) ↔ x ∈ X.basicOpen a
  rw [mem_D, pr_stalk, Ideal.span_singleton_eq_top]
  exact (X.mem_basicOpen a x trivial).symm

lemma pr_le_iff [IsAffine X] (a b : Γ(X, ⊤)) : pr a ≤ pr b ↔ b ∣ a := by
  change equivOfIsAffine.symm (Ideal.span {a}) ≤ equivOfIsAffine.symm (Ideal.span {b}) ↔ _
  exact (equivOfIsAffine (X := X)).symm.map_le_map_iff'.trans Ideal.span_singleton_le_span_singleton

lemma fg_iSup {ι : Type} [Finite ι] {I : ι → X.IdealSheafData}
    (h : ∀ i, (I i).FG) : (⨆ i, I i).FG := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction fg_bot (fun _ h _ => FG.sup h) (fun i _ => h i)

lemma pull_iSup {ι : Type} (I : ι → X.IdealSheafData) (f : Y ⟶ X) :
    (⨆ i, I i).comap f = ⨆ i, (I i).comap f :=
  (show GaloisConnection (IdealSheafData.comap · f) (IdealSheafData.map · f) from fun _ _ =>
    le_map_iff_comap_le.symm).l_iSup

lemma numerator [IsAffine X] [IsAffine Y] (f : Y ⟶ X)
    {d : Γ(X, ⊤)} (h : IsIso (f ∣_ X.basicOpen d)) (z : Γ(Y, ⊤)) :
    ∃ (a : Γ(X, ⊤)) (n : ℕ), f.appTop a = f.appTop d ^ n * z := by
  have happ := (isIso_morphismRestrict_iff_isIso_app f ((isAffineOpen_top X).basicOpen d)).mp h
  have hw := (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    ((isAffineOpen_top X).appBasicOpenIsoAwayMap f (isAffineOpen_top Y) d)).mp happ
  change IsIso _ at hw
  exact (IsLocalization.Away.map_surjective_iff (S := Γ(X, X.basicOpen d))
    (Q := Γ(Y, Y.basicOpen (f.appTop d))) f.appTop.hom d).mp
    ((ConcreteCategory.isIso_iff_bijective _).mp hw).2 z

lemma factor (p : Y ⟶ X) (j : Z ⟶ X) [IsOpenImmersion j]
    (h : ∀ y, p y ∈ j.opensRange) : ∃ g : Y ⟶ Z, g ≫ j = p :=
  ⟨_, IsOpenImmersion.lift_fac j p (by rintro _ ⟨y,rfl⟩; exact h y)⟩

lemma factor_open (p : Y ⟶ X) (U : X.Opens) (h : ∀ y, p y ∈ U) :
    ∃ g : Y ⟶ U, g ≫ U.ι = p :=
  factor _ _ (by rwa [Opens.opensRange_ι])

lemma oi (i : Z ⟶ Y) (f : Y ⟶ X) [IsOpenImmersion f] (h : IsOpenImmersion (i ≫ f)) :
    IsOpenImmersion i :=
  .of_comp i f

/-- Open immersion over an open. -/
def OpenOver (f : Y ⟶ X) (U : X.Opens) : Prop :=
  IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f)

lemma OpenOver.apply {f : Y ⟶ X} {U : X.Opens} (h : OpenOver f U)
    (i : Z ⟶ Y) [IsOpenImmersion i] (hi : ∀ z, f (i z) ∈ U) :
    IsOpenImmersion (i ≫ f) := by
  obtain ⟨g,e⟩ := factor_open i (f ⁻¹ᵁ U) hi
  have := oi g (f ⁻¹ᵁ U).ι (by rw [e]; infer_instance)
  unfold OpenOver at h
  rw [← e, Category.assoc]
  infer_instance

lemma OpenOver.iso {f : Y ⟶ X} {U V : X.Opens} (h : OpenOver f U) (le : V ≤ U)
    (hs : ∀ x ∈ V, x ∈ Set.range f) : IsIso (f ∣_ V) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  constructor
  · exact oi _ V.ι (by rw [morphismRestrict_ι]; exact h.apply _ (fun z => le z.2))
  · constructor
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hs x hx
    refine ⟨⟨y,hx⟩, V.ι.isEmbedding.injective ?_⟩
    change ((f ∣_ V) ≫ V.ι) ⟨y,hx⟩ = f y
    rw [morphismRestrict_ι]
    rfl

section

variable {J : Type}

structure Den (f : Y ⟶ X) (z : J → Γ(Y, ⊤)) where
  d : Γ(X, ⊤)
  iso : IsIso (f ∣_ X.basicOpen d)
  num : J → Γ(X, ⊤)
  eqn j : f.appTop (num j) = f.appTop d * z j

lemma exists_den [Finite J] [IsAffine X] [IsAffine Y] {f : Y ⟶ X} {U : X.Opens}
    (h : OpenOver f U) (z : J → Γ(Y, ⊤)) (y : Y) (hy : f y ∈ U) :
    ∃ g : Den f z, f y ∈ X.basicOpen g.d := by
  let i := (f ⁻¹ᵁ U).ι
  have : IsOpenImmersion (i ≫ f) := h
  obtain ⟨r,le,hyr⟩ := (isAffineOpen_top X).exists_basicOpen_le
    (V := (i ≫ f).opensRange) ⟨f y, ⟨⟨y,hy⟩, rfl⟩⟩ trivial
  have iso : IsIso (f ∣_ X.basicOpen r) := by
    apply h.iso
    · intro x hx
      obtain ⟨s,rfl⟩ := le hx
      exact s.2
    · intro x hx
      obtain ⟨s,rfl⟩ := le hx
      exact ⟨i s,rfl⟩
  let := Fintype.ofFinite J
  choose a n e using fun j => numerator f iso (z j)
  let m := Finset.univ.sup n + 1
  have eU := X.basicOpen_pow r (show 0 < m by exact Nat.succ_pos _)
  refine ⟨⟨r ^ m, by rwa [eU], (fun j => r ^ (m - n j) * a j), ?_⟩, eU.ge hyr⟩
  intro j
  have le : n j ≤ m := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ j))
  rw [map_mul, map_pow, map_pow, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le]

lemma enlarge_admissible [CompactSpace X] [QuasiSeparatedSpace X]
    {U : X.Opens} (hc : IsCompact (U : Set X)) (f : Y ⟶ X) [QuasiCompact f]
    {I : X.IdealSheafData} (fg : I.FG) (h : f ⁻¹ᵁ U ≤ D (I.comap f)) :
    ∃ K : X.IdealSheafData, K.FG ∧ U ≤ D K ∧ I ≤ K ∧ K.comap f = I.comap f := by
  have hu : U ≤ D ((I.comap f).map f) := by
    exact admiss_map f h
  obtain ⟨L, le, fg', e⟩ := shrink hc ((I.comap f).map f) (fun x hx => fgAt_of_mem_D _ _ (hu hx))
  have le' : U ≤ D L := fun x hx => mem_D.mpr ((e x hx).trans (mem_D.mp (hu hx)))
  exact ⟨I ⊔ L, fg.sup fg', le'.trans (D_mono le_sup_right), le_sup_left,
    (IdealSheafData.comap_sup ..).trans (sup_eq_left.mpr (le_map_iff_comap_le.mp le))⟩

def Den.ideal {f : Y ⟶ X} {z : J → Γ(Y, ⊤)} (g : Den f z) : X.IdealSheafData :=
  pr g.d ⊔ ⨆ j, pr (g.num j)

lemma Den.comap_ideal [IsAffine Y] {f : Y ⟶ X} {z : J → Γ(Y, ⊤)} (g : Den f z) :
    g.ideal.comap f = (pr g.d).comap f := by
  rw [Den.ideal, IdealSheafData.comap_sup, pull_iSup]
  refine sup_eq_left.mpr (iSup_le fun j => ?_)
  rw [pr_comap, pr_comap, g.eqn, pr_le_iff]
  exact dvd_mul_right _ _

/-- Build K containing finitely many denominator + numerator ideals.
It is generated after pullback by just those denominators. -/
lemma den_ideal [Finite J] [IsAffine X] [IsAffine Y] {f : Y ⟶ X} {U : X.Opens}
    (hc : IsCompact (U : Set X)) (h : OpenOver f U) (z : J → Γ(Y, ⊤)) :
    ∃ (K : X.IdealSheafData) (F : Finset (Den f z)), K.FG ∧ U ≤ D K ∧
      (∀ g : F, g.val.ideal ≤ K) ∧ K.comap f = ⨆ g : F, (pr g.val.d).comap f := by
  obtain ⟨F, hF⟩ := (f.isCompact_preimage hc).elim_finite_subcover
    (fun g : Den f z => (f ⁻¹ᵁ X.basicOpen g.d : Y.Opens)) (fun _ => TopologicalSpace.Opens.isOpen _)
    (fun y hy => Set.mem_iUnion.mpr (exists_den h z y hy))
  let I := ⨆ g : F, g.val.ideal
  have fg : I.FG := fg_iSup fun _ => (pr_fg _).sup (fg_iSup fun _ => pr_fg _)
  have le : f ⁻¹ᵁ U ≤ D (I.comap f) := by
    rw [D_comap]
    intro y hy
    obtain ⟨g,hg,hyg⟩ := Set.mem_iUnion₂.mp (hF hy)
    have p : pr g.d ≤ I := le_iSup_of_le ⟨g,hg⟩ le_sup_left
    exact D_mono p ((D_pr g.d).ge hyg)
  obtain ⟨K, fg', hu, l, e⟩ := enlarge_admissible hc f fg le
  refine ⟨K, F, fg', hu, fun g => (le_iSup _ g).trans l, ?_⟩
  rw [e, pull_iSup]
  exact iSup_congr fun g => g.val.comap_ideal

def Generates (f : Y ⟶ X) (z : J → Γ(Y, ⊤)) : Prop :=
  ∀ R : Subring Γ(Y, ⊤), (∀ j, z j ∈ R) → (∀ a, f.appTop a ∈ R) → ∀ b, b ∈ R

lemma generators [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [LocallyOfFiniteType f] :
    ∃ S : Finset Γ(Y, ⊤), Generates f (fun j : S => j.val) := by
  have h := f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  rw [Hom.appLE_top] at h
  let := f.appTop.hom.toAlgebra
  change Algebra.FiniteType Γ(X, ⊤) Γ(Y, ⊤) at h
  obtain ⟨⟨S,hS⟩⟩ := h
  refine ⟨S, fun R hs ha b => ?_⟩
  have hb : b ∈ Algebra.adjoin Γ(X, ⊤) (S : Set Γ(Y, ⊤)) := hS.ge Algebra.mem_top
  exact Algebra.adjoin_induction (p := fun x _ => x ∈ R) (fun x hx => hs ⟨x,hx⟩)
    ha (fun _ _ _ _ => R.add_mem) (fun _ _ _ _ => R.mul_mem) hb

lemma lift_range {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (φ : R →+* A) (j : S →+* A) (inj : Function.Injective j) (h : ∀ a, φ a ∈ j.range) :
    ∃ ψ : R →+* S, ∀ a, j (ψ a) = φ a := by
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (φ.codRestrict _ h), fun a =>
    congrArg Subtype.val (e.apply_symm_apply ((φ.codRestrict _ h) a))⟩

lemma comm_app {f : Y ⟶ X} {p : T ⟶ X} {j : Z ⟶ T} {q : Z ⟶ Y}
    (e : j ≫ p = q ≫ f) (a : Γ(X, ⊤)) :
    j.appTop (p.appTop a) = q.appTop (f.appTop a) :=
  congr($(congrArg Hom.appTop e) a)

lemma extend_lift [IsAffine X] [IsAffine Y] [IsAffine T] {f : Y ⟶ X}
    {z : J → Γ(Y, ⊤)} (hz : Generates f z)
    (p : T ⟶ X) (j : Z ⟶ T) [QuasiCompact j] [IsSchemeTheoreticallyDominant j]
    (q : Z ⟶ Y) (e : j ≫ p = q ≫ f) (h : ∀ i, q.appTop (z i) ∈ j.appTop.hom.range) :
    ∃ s : T ⟶ Y, s ≫ f = p := by
  have le := hz (j.appTop.hom.range.comap q.appTop.hom) h (fun a => ⟨_, comm_app e a⟩)
  obtain ⟨s,hs⟩ := lift_range q.appTop.hom j.appTop.hom (j.app_injective ⊤) le
  have e' : f.appTop ≫ CommRingCat.ofHom s = p.appTop :=
    ConcreteCategory.hom_ext _ _ fun a => j.app_injective ⊤ ((hs _).trans (comm_app e a).symm)
  refine ⟨T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom s) ≫ Y.isoSpec.inv, ?_⟩
  rw [Category.assoc, Category.assoc, ← isoSpec_inv_naturality,
    ← Spec.map_comp_assoc, e', isoSpec_inv_naturality, Iso.hom_inv_id_assoc]

lemma lift_iso {f : Y ⟶ X} {U : X.Opens} (h : IsIso (f ∣_ U))
    (p : T ⟶ X) (hp : ∀ t, p t ∈ U) : ∃ q : T ⟶ Y, p = q ≫ f := by
  obtain ⟨i,e⟩ := factor_open p U hp
  exact ⟨i ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι, by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, e]⟩

lemma Den.lift [IsAffine X] [IsAffine Y] [IsAffine T] {f : Y ⟶ X}
    {z : J → Γ(Y, ⊤)} (hz : Generates f z) (g : Den f z) (p : T ⟶ X)
    (hc : ((pr g.d).comap p).IsCartier)
    (hle : g.ideal.comap p ≤ (pr g.d).comap p) :
    ∃ s : T ⟶ Y, s ≫ f = p := by
  let V := D ((pr g.d).comap p)
  obtain ⟨q,e⟩ := lift_iso g.iso (V.ι ≫ p) (fun t => by
    have : V = p ⁻¹ᵁ X.basicOpen g.d := by rw [← D_pr, ← D_comap]
    exact this.le t.2)
  have eV : V = T.basicOpen (p.appTop g.d) := by unfold V; rw [pr_comap, D_pr]
  have : IsAffine (V : Scheme) := by
    rw [eV]; exact (isAffineOpen_top T).basicOpen _
  have : IsSchemeTheoreticallyDominant V.ι := dense_D hc
  refine extend_lift hz p V.ι q e (fun j => ?_)
  have le : ((pr (g.num j)).comap p) ≤ (pr g.d).comap p :=
    (IdealSheafData.comap_mono p (show pr (g.num j) ≤ g.ideal from
      le_sup_of_le_right (le_iSup (fun j => pr (g.num j)) j))).trans hle
  rw [pr_comap, pr_comap, pr_le_iff] at le
  have unit : IsUnit (V.ι.appTop (p.appTop g.d)) := by
    rw [isUnit_iff_dvd_one, ← pr_le_iff, ← pr_comap, ← pr_comap,
      comap_top_of_maps ((pr g.d).comap p) V.ι (fun t => t.2)]
    exact le_top
  obtain ⟨b,hb⟩ := le
  refine ⟨b, ?_⟩
  change V.ι.appTop b = _
  apply unit.mul_right_inj.mp
  rw [← map_mul, ← hb, comm_app e, comm_app e, g.eqn, map_mul]

end

/-- Neighborhood lift to Y. -/
def LocalLift (f : Y ⟶ X) (p : T ⟶ X) (t : T) : Prop :=
  ∃ (W : Scheme) (i : W ⟶ T) (_ : IsOpenImmersion i), t ∈ i.opensRange ∧
    ∃ s : W ⟶ Y, s ≫ f = i ≫ p

/-- Principalizing K suffices to lift locally under a point of the
strict transform over y. -/
def GoodAt (f : Y ⟶ X) (K : X.IdealSheafData) (y : Y) : Prop :=
  ∀ {T Z : Scheme} (p : T ⟶ X) (v : Z ⟶ T) (q : Z ⟶ Y), v ≫ p = q ≫ f →
    (K.comap p).IsCartier → (K.comap (v ≫ p)).IsCartier →
    ∀ z, q z = y → LocalLift f p (v z)

lemma near_eq {I J : X.IdealSheafData} {x : X} (hi : I.FG) (hj : J.FG)
    (e : I.stalk x = J.stalk x) :
    ∃ U : X.affineOpens, x ∈ U.1.ι.opensRange ∧ I.comap U.1.ι = J.comap U.1.ι := by
  obtain ⟨U,hx,h⟩ := IdealSheafData.exists_affine_nhds (hi.eventually_stalk_eq hj e)
  refine ⟨U, by rwa [Opens.opensRange_ι], ext_stalk fun y => ?_⟩
  rw [stalk_comap, stalk_comap, h (U.1.ι y) y.2]

lemma pick_factor {F : Type} {I : X.IdealSheafData} (J : F → X.IdealSheafData)
    (le : ∀ g, J g ≤ I) (v : Z ⟶ X) (h : I.IsCartier) (h' : (I.comap v).IsCartier)
    (he : I.comap v = ⨆ g, (J g).comap v) (z : Z) :
    ∃ g, (J g).stalk (v z) = I.stalk (v z) := by
  obtain ⟨g,hg⟩ := (h'.principal z).le_of_iSup
    (fun g => ((J g).comap v).stalk z) (by rw [he, stalk_iSup])
  have l := stalk_mono (le g) (v z)
  refine ⟨g, l.antisymm (((h.principal (v z)).le_iff_map l (v.mapOs z)
    (by rw [← stalk_comap]; exact h'.principal z)).mpr ?_)⟩
  rwa [← stalk_comap, ← stalk_comap]

lemma good_affine [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [LocallyOfFiniteType f]
    {U : X.Opens} (hc : IsCompact (U : Set X)) (h : OpenOver f U) :
    ∃ K : X.IdealSheafData, K.FG ∧ U ≤ D K ∧ ∀ y, GoodAt f K y := by
  obtain ⟨S,hS⟩ := generators f
  obtain ⟨K,F,hK,le,l,e⟩ := den_ideal hc h (fun j : S => j.val)
  refine ⟨K,hK,le, ?_⟩
  intro y T Z p v q w h h' z _
  rw [IdealSheafData.comap_comp] at h'
  have he : (K.comap p).comap v = ⨆ g : F, ((pr g.val.d).comap p).comap v := by
    simp only [← IdealSheafData.comap_comp, w]
    simp only [IdealSheafData.comap_comp, e, pull_iSup]
  obtain ⟨g,hg⟩ := pick_factor (fun g : F => (pr g.val.d).comap p)
    (fun g => IdealSheafData.comap_mono p
      ((show pr g.val.d ≤ g.val.ideal from le_sup_left).trans (l g))) v h h' he z
  obtain ⟨W,hz,eW⟩ := near_eq ((pr_fg _).comap p) h.fg hg
  refine ⟨_, W.1.ι, inferInstance, hz, g.val.lift hS _ ?_ ?_⟩
  · rw [IdealSheafData.comap_comp, eW]
    exact h.comap _
  · simp only [IdealSheafData.comap_comp, eW]
    exact IdealSheafData.comap_mono _ (IdealSheafData.comap_mono _ (l g))

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end

/- Geo.Point.Density -/
section
/-!
# Schematic density, closure

* Maps to schematic images are schematically dominant.
* Lifting and uniqueness against separated and closed maps.
* A criterion for closure to give a model.
-/


namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  f.ker.ker_subschemeι

namespace IsSchemeTheoreticallyDominant

instance (f : X ⟶ Y) : IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  rw [← f.toImage.ker_imageι, ← IsClosedImmersion.isIso_iff_ker_eq_bot]
  refine IsClosedImmersion.isIso_of_ker_eq _ f.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, f.toImage.ker_imageι, ← Scheme.Hom.ker_comp,
    f.toImage_imageι, f.ker_imageι]

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant (f ≫ g)] :
    IsSchemeTheoreticallyDominant g :=
  ⟨le_bot_iff.mp ((f.le_ker_comp g).trans (f ≫ g).ker_eq_bot.le)⟩

lemma ker_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant f] :
    (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

lemma isIso (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] [IsClosedImmersion f] :
    IsIso f := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

lemma ker_le (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) (e : f ≫ g = h ≫ i) :
    i.ker ≤ g.ker := by
  rw [← ker_comp f g, e]
  exact h.le_ker_comp i

lemma exists_lift (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) [IsClosedImmersion i] (e : f ≫ g = h ≫ i) :
    ∃ j : Y ⟶ W, j ≫ i = g :=
  ⟨_, IsClosedImmersion.lift_fac _ _ (ker_le f g h i e)⟩


/-- Uniqueness of extensions when the codomain is separated. -/
lemma ext {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] (e : f ≫ s = g ≫ s)
    (i : W ⟶ X) [IsSchemeTheoreticallyDominant i] (h : i ≫ f = i ≫ g) : f = g := by
  obtain ⟨l, hl⟩ := exists_lift i (pullback.lift f g e) (i ≫ f) (pullback.diagonal s)
    (by ext <;> simp [pullback.lift_fst,pullback.lift_snd,h])
  have hl₁ : l = f := by simpa [pullback.lift_fst,pullback.lift_snd] using hl =≫ pullback.fst _ _
  have hl₂ : l = g := by simpa [pullback.lift_fst,pullback.lift_snd] using hl =≫ pullback.snd _ _
  exact hl₁.symm.trans hl₂

/--
If X over S embeds closed into the base change of Y along a flat monomorphism
and is schematically dense in Y (via a quasi-compact map),
then Y is in fact a model of X.
-/
lemma isPullback_of_lift_closed (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f p q u := by
  have hd := of_isPullback (f := f) (g := pullback.fst q u)
    (pX := 𝟙 X) (pY := pullback.lift f p e) (.of_horiz_isIso_mono ⟨by simp [pullback.lift_fst]⟩)
  have := isIso (pullback.lift f p e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift f p e)) (by simp [pullback.lift_fst]) (by simp [pullback.lift_snd])

end IsSchemeTheoreticallyDominant

/-- If the composite embeds closed and an ambient target is separated,
we may already embed there. -/
lemma IsClosedImmersion.of_comp_sep
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : Y ⟶ S) (q : Z ⟶ S)
    [IsSeparated p] (e : g ≫ q = p) (h : IsClosedImmersion (f ≫ g)) :
    IsClosedImmersion f := by
  subst p
  have := IsSeparated.of_comp g q
  exact IsClosedImmersion.of_comp f g

/--
Let X over S embed closed into the base change of separated Y along a flat mono.
Its schematic closure in Y is a model of X (assuming X→Y quasi-compact).
-/
lemma Scheme.Hom.isPullback_toImage_of_lift_closed
    (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSeparated q]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f.toImage p (f.imageι ≫ q) u := by
  refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simp [e]) ?_
  let g : pullback (f.imageι ≫ q) u ⟶ pullback q u :=
    pullback.lift (pullback.fst _ _ ≫ f.imageι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  refine IsClosedImmersion.of_comp_sep _ g (pullback.snd _ _) (pullback.snd _ _)
    (pullback.lift_snd ..) ?_
  refine Eq.mpr (congrArg IsClosedImmersion ?_) h
  ext <;> simp [g, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]

end AlgebraicGeometry
end

/- Modification -/
section
/-!
# Opening up a morphism

An elementary special case of flattening; `prepare` makes a modification
an open immersion after blowing up. No noetherian or finite presentation
assumption is needed.
-/


open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

lemma LocalLift.restrict {f : Y ⟶ X} {p : T ⟶ X} {t : T} {A : T.Opens}
    (h : LocalLift f p t) (ht : t ∈ A) :
    ∃ V : T.Opens, t ∈ V ∧ V ≤ A ∧ ∃ s : (V : Scheme) ⟶ Y, s ≫ f = V.ι ≫ p := by
  obtain ⟨W,i,_,hi,s,e⟩ := h
  let V := i.opensRange ⊓ A
  obtain ⟨j,r⟩ := factor V.ι i (fun v => v.2.1)
  exact ⟨V, ⟨hi,ht⟩, inf_le_right, j ≫ s, by rw [Category.assoc, e, ← Category.assoc, r]⟩

lemma GoodAt.mul {f : Y ⟶ X} {K : X.IdealSheafData} {y : Y}
    (h : GoodAt f K y) (fg : K.FG) (L : X.IdealSheafData) :
    GoodAt f (K * L) y := by
  intro T Z p v q e h₁ h₂
  rw [IdealSheafData.comap_mul] at h₁ h₂
  exact h p v q e (factor_cartier (fg.comap _) h₁) (factor_cartier (fg.comap _) h₂)

lemma GoodAt.of_chart {f : Y ⟶ X} {K : X.IdealSheafData} {A : X.Opens} {B : Y.Opens}
    (g : (B : Scheme) ⟶ A) (e : g ≫ A.ι = B.ι ≫ f)
    (h : ∀ b, GoodAt g (K.comap A.ι) b) (y : Y) (hy : y ∈ B) :
    GoodAt f K y := by
  intro T Z p v q w hc hc' z hz
  let W := q ⁻¹ᵁ B
  let V := p ⁻¹ᵁ A
  obtain ⟨q',eq⟩ := factor_open (W.ι ≫ q) B (fun b => b.2)
  have e₁ : (W.ι ≫ v) ≫ p = (q' ≫ g) ≫ A.ι := by
    rw [Category.assoc, w, Category.assoc, e, ← Category.assoc q', eq, Category.assoc]
  obtain ⟨v',ev⟩ := factor_open (W.ι ≫ v) V (fun b => by
    change p _ ∈ A
    rw [← Hom.comp_apply, e₁, Hom.comp_apply]
    exact ((q' ≫ g) b).2)
  let z' : (W : Scheme) := ⟨z, show q z ∈ B by rwa [hz]⟩
  have w' : v' ≫ (p ∣_ A) = q' ≫ g := by
    rw [← cancel_mono A.ι, Category.assoc, morphismRestrict_ι, ← e₁,
      ← Category.assoc, ev]
  obtain ⟨S,i,_,⟨s,hs⟩,r,er⟩ := h _ _ _ _ w' (by
    rw [← IdealSheafData.comap_comp, morphismRestrict_ι, IdealSheafData.comap_comp]
    exact hc.comap _) (by
    rw [← IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, ev, Category.assoc, IdealSheafData.comap_comp]
    exact hc'.comap _) z' rfl
  refine ⟨S,i ≫ V.ι,inferInstance,⟨s,?_⟩,r ≫ B.ι,?_⟩
  · rw [Hom.comp_apply, hs, ← Hom.comp_apply, ev]; rfl
  · rw [Category.assoc, ← e, ← Category.assoc, er, Category.assoc,
      morphismRestrict_ι, Category.assoc]

lemma good_chart [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (h : OpenOver f (U ⊓ C)) (y : Y) (hy : f y ∈ C) :
    ∃ K : X.IdealSheafData, K.FG ∧ U ≤ D K ∧ ∀ᶠ z in 𝓝 y, GoodAt f K z := by
  obtain ⟨A,hy',le⟩ := IdealSheafData.exists_affine_nhds (C.isOpen.eventually_mem hy)
  obtain ⟨B,hy'',lb⟩ := IdealSheafData.exists_affine_nhds ((f ⁻¹ᵁ A.1).isOpen.eventually_mem
    (show y ∈ f ⁻¹ᵁ A.1 from hy'))
  obtain ⟨g,e⟩ := factor_open (B.1.ι ≫ f) A.1 (fun z => lb _ z.2)
  have : LocallyOfFiniteType (g ≫ A.1.ι) := by rw [e]; infer_instance
  have := locallyOfFiniteType_of_comp g A.1.ι
  have hg : OpenOver g (A.1.ι ⁻¹ᵁ U) := by
    apply oi _ A.1.ι
    rw [Category.assoc, e, ← Category.assoc]
    apply h.apply
    intro z
    rw [Hom.comp_apply, ← Hom.comp_apply B.1.ι f, ← e, Hom.comp_apply]
    exact ⟨z.2, le _ (g z.1).2⟩
  obtain ⟨J,fg,l,hJ⟩ := good_affine g (A.1.ι.isCompact_preimage hu) hg
  obtain ⟨K,hK,lK,rfl⟩ := extend hu A.1.ι fg l
  exact ⟨K,hK,lK,(B.1.isOpen.eventually_mem hy'').mono (GoodAt.of_chart g e hJ)⟩

lemma good [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (hc : IsCompact (C : Set X))
    (h : OpenOver f (U ⊓ C)) :
    ∃ K : X.IdealSheafData, K.FG ∧ D K = U ∧ ∀ y, f y ∈ C → GoodAt f K y := by
  obtain ⟨K,fg,e⟩ := cut hu
  let L := {I : X.IdealSheafData // I.FG ∧ D I = U}
  have : Nonempty L := ⟨⟨K,fg,e⟩⟩
  refine (compact_directed (f.isCompact_preimage hc) (fun i : L => GoodAt f i.val)
    ?_ ?_).elim fun i h => ⟨i,i.2.1,i.2.2,h⟩
  · rintro ⟨I,hi,ei⟩ ⟨J,hj,ej⟩
    refine ⟨⟨I*J,hi.mul hj, by rw [D_mul,ei,ej,inf_idem]⟩, fun y h => h.mul hi _,
      fun y h => ?_⟩
    change GoodAt f (I*J) y
    rw [mul_comm]; exact h.mul hj _
  · intro y hy
    obtain ⟨I,hi,l,hi'⟩ := good_chart f hu h y hy
    exact ⟨⟨I*K, hi.mul fg, by rw [D_mul,e,inf_eq_right.mpr l]⟩, hi'.mono fun _ hg => hg.mul hi _⟩

lemma OpenOver.ext {f : Y ⟶ X} {U : X.Opens} (h : OpenOver f U)
    {a b : Z ⟶ Y} (e : a ≫ f = b ≫ f) (ha : ∀ z, (a ≫ f) z ∈ U) : a = b := by
  obtain ⟨a',rfl⟩ := factor_open a (f ⁻¹ᵁ U) ha
  rw [e] at ha
  obtain ⟨b',rfl⟩ := factor_open b (f ⁻¹ᵁ U) ha
  unfold OpenOver at h
  rw [Category.assoc, Category.assoc, cancel_mono] at e
  rw [e]

lemma OpenOver.cart_ext {f : Y ⟶ X} [IsSeparated f] {K : X.IdealSheafData} {C : X.Opens}
    (h : OpenOver f (D K ⊓ C)) {p : Z ⟶ X}
    (hc : (K.comap p).IsCartier) (hp : ∀ z, p z ∈ C)
    {a b : Z ⟶ Y} (ha : a ≫ f = p) (hb : b ≫ f = p) : a = b := by
  have hd := dense_D hc
  rw [D_comap] at hd
  refine IsSchemeTheoreticallyDominant.ext f (ha.trans hb.symm) (p ⁻¹ᵁ D K).ι
    (h.ext (by rw [Category.assoc, Category.assoc, ha, hb]) (fun z => ?_))
  rw [Category.assoc, ha]
  exact ⟨z.2, hp _⟩

lemma iso_restrict {f : Y ⟶ X} {V : X.Opens} (s : (V : Scheme) ⟶ Y)
    (l : s ≫ f = V.ι) (r : (f ∣_ V) ≫ s = (f ⁻¹ᵁ V).ι) : IsIso (f ∣_ V) := by
  obtain ⟨j,e⟩ := factor_open s (f ⁻¹ᵁ V) (fun z => by
    change f (s z) ∈ V; rw [← Hom.comp_apply,l]; exact z.2)
  exact ⟨j, by rw [← cancel_mono (f ⁻¹ᵁ V).ι, Category.assoc, e, r, Category.id_comp],
    by rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, e, l,
      Category.id_comp]⟩

lemma OpenOver.of_iso {f : Y ⟶ X} {V : X.Opens} (h : IsIso (f ∣_ V)) :
    OpenOver f V := by
  unfold OpenOver; rw [← morphismRestrict_ι]; infer_instance

lemma OpenOver.of_local {f : Y ⟶ X} {U : X.Opens}
    (h : ∀ y, f y ∈ U → ∃ V, f y ∈ V ∧ OpenOver f V) : OpenOver f U := by
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage
  intro y
  obtain ⟨V,hv,h⟩ := h _ y.2
  refine ⟨V,hv,?_⟩
  rw [← Category.assoc]
  exact h.apply _ (fun z => z.2)

lemma bl_map {f : Y ⟶ X} {K : X.IdealSheafData} {p : T ⟶ X} {q : Z ⟶ Y}
    (bp : K.IsBlowup p) (bq : (K.comap f).IsBlowup q) :
    ∃ g : Z ⟶ T, g ≫ p = q ≫ f :=
  ⟨_, bp.lift_fac (q ≫ f) (by rw [IdealSheafData.comap_comp]; exact bq.isCartier)⟩

lemma open_blow {f : Y ⟶ X} [IsSeparated f] {C : X.Opens} {K : X.IdealSheafData}
    (h : OpenOver f (D K ⊓ C)) (good : ∀ y, f y ∈ C → GoodAt f K y)
    {p : T ⟶ X} {q : Z ⟶ Y} {g : Z ⟶ T}
    (bp : K.IsBlowup p) (bq : (K.comap f).IsBlowup q) (w : g ≫ p = q ≫ f) :
    OpenOver g (p ⁻¹ᵁ C) := by
  refine OpenOver.of_local fun z hz => ?_
  have hc : (K.comap (g ≫ p)).IsCartier := by
    rw [w, IdealSheafData.comap_comp]; exact bq.isCartier
  have hy : f (q z) ∈ C := by rw [← Hom.comp_apply, ← w]; exact hz
  obtain ⟨V,hv,l,s,e⟩ := (good _ hy p g q w bp.isCartier hc z rfl).restrict hz
  have hi : (K.comap (V.ι ≫ p)).IsCartier := by
    rw [IdealSheafData.comap_comp]; exact bp.isCartier.comap _
  let s' := bq.lift s (by rw [← IdealSheafData.comap_comp, e]; exact hi)
  have es : s' ≫ q = s := bq.lift_fac ..
  refine ⟨V,hv,.of_iso (iso_restrict s' ?_ ?_)⟩
  · refine bp.unique hi ?_ rfl
    rw [Category.assoc,w, ← Category.assoc, es, e]
  · have hj : ((K.comap f).comap ((g ⁻¹ᵁ V).ι ≫ q)).IsCartier := by
      rw [IdealSheafData.comap_comp]; exact bq.isCartier.comap _
    refine bq.unique hj ?_ rfl
    rw [Category.assoc, es]
    rw [← IdealSheafData.comap_comp] at hj
    refine h.cart_ext hj (fun t => ?_) ?_ rfl
    · rw [Category.assoc, ← w]
      exact l t.2
    rw [Category.assoc, e, morphismRestrict_ι_assoc, w, Category.assoc]

/-- Elementary preparation. The induced map on blowups for a suitable
center (with prescribed vanishing set) is an open immersion on C. -/
theorem prepare [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (hc : IsCompact (C : Set X))
    (h : OpenOver f (U ⊓ C)) :
    ∃ K : X.IdealSheafData, K.FG ∧ D K = U ∧
      ∀ {T Z : Scheme} {p : T ⟶ X} {q : Z ⟶ Y}, K.IsBlowup p →
        (K.comap f).IsBlowup q →
        ∃ g : Z ⟶ T, g ≫ p = q ≫ f ∧ OpenOver g (p ⁻¹ᵁ C) := by
  obtain ⟨K,fg,rfl,hg⟩ := good f hu hc h
  refine ⟨K,fg,rfl,?_⟩
  intro T Z p q bp bq
  obtain ⟨g,e⟩ := bl_map bp bq
  exact ⟨g,e,open_blow h hg bp bq e⟩

lemma OpenOver.top {f : Y ⟶ X} {U : X.Opens} (h : OpenOver f U)
    (hu : ∀ y, f y ∈ U) : IsOpenImmersion f := by
  rw [← Category.id_comp f]
  exact h.apply _ hu

lemma fibers_interior {K : X.IdealSheafData} {p : T ⟶ X} (bp : K.IsBlowup p)
    (x : X) (hx : x ∈ D K) :
    ∃! t : T, p t = x := by
  obtain ⟨j,_,e,r⟩ := lift_interior bp (D K).ι (by rw [Opens.opensRange_ι])
  have eq (z) : p (j z) = z.val := by rw [← Hom.comp_apply,e]; rfl
  refine ⟨j ⟨x,hx⟩, eq _, fun t ht => ?_⟩
  change p t = x at ht
  rw [Opens.opensRange_ι] at r
  obtain ⟨z,rfl⟩ := r.le (show t ∈ p ⁻¹ᵁ D K from show p t ∈ D K by rwa [ht])
  exact congrArg j (Subtype.ext ((eq z).symm.trans ht))

theorem prepare_proper [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [IsProper f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (hc : IsCompact (C : Set X))
    (h : OpenOver f (U ⊓ C)) (hs : ∀ x ∈ U ⊓ C, x ∈ Set.range f) :
    ∃ K : X.IdealSheafData, K.FG ∧ D K = U ∧
      ∀ {T Z : Scheme} {p : T ⟶ X} {q : Z ⟶ Y}, K.IsBlowup p →
        (K.comap f).IsBlowup q →
        ∃ g : Z ⟶ T, g ≫ p = q ≫ f ∧ IsProper g ∧ IsIso (g ∣_ (p ⁻¹ᵁ C)) := by
  obtain ⟨K,fg,rfl,m⟩ := prepare f hu hc h
  refine ⟨K,fg,rfl,?_⟩
  intro T Z p q bp bq
  obtain ⟨g,w,hg⟩ := m bp bq
  have := bp.proper fg
  have := bq.proper (fg.comap _)
  have : IsProper (g ≫ p) := by rw [w]; infer_instance
  have := IsProper.of_comp g p
  refine ⟨g,w,this,hg.iso le_rfl (fun t ht => ?_)⟩
  apply g.isClosedMap.isClosed_range.closure_subset
  have hd : Dense (D (K.comap p) : Set T) := bp.isCartier.dense_compl
  rw [D_comap] at hd
  refine mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp (hd t)).and_eventually
    ((p ⁻¹ᵁ C).isOpen.eventually_mem ht)).mono ?_)
  rintro r ⟨hr,hr'⟩
  obtain ⟨y,e⟩ := hs (p r) ⟨hr,hr'⟩
  obtain ⟨z,hz,-⟩ := fibers_interior bq y (by
    rw [D_comap]; exact show f y ∈ D K by rw [e]; exact hr)
  refine ⟨z,(fibers_interior bp (p r) hr).unique ?_ rfl⟩
  rw [← Hom.comp_apply,w,Hom.comp_apply]
  exact (congrArg f hz).trans e

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end

/- Graph -/
section
/-!
# Attaching a neighbor and constructing an open extension

If U admits a compactification and is glued in a separated fashion to V along W,
we can "attach" V: i.e., make a choice of compactification containing, as an open,
a modification of V, whose overlap with U is exactly W. Take a graph closure
and apply preparation.

Separating U from this attached open after a further blow-up gives an open extension.
This is a neighborhood A of U in a compactification, with a closed core in A
cutting out U ∖ W on U, such that the same gluing with V works with U replaced
by A.
-/


open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

variable {U V W P S : Scheme.{0}}

lemma sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  constructor; rw [← terminal.comp_from f]; infer_instance

lemma compact (f : X ⟶ Y) [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance

lemma qc (f : X ⟶ Y) [CompactSpace X] : IsCompact (Set.range f) := isCompact_range f.continuous

lemma ext_dense [Y.IsSeparated] (r : T ⟶ X) [IsSchemeTheoreticallyDominant r] {f g : X ⟶ Y}
    (h : r ≫ f = r ≫ g) : f = g :=
  IsSchemeTheoreticallyDominant.ext (terminal.from _) (by ext) r h

/-- A useful closed graph test via extension against schematically dense maps. -/
def Graph (i : W ⟶ U) (j : W ⟶ V) : Prop :=
  ∀ {X Y : Scheme} (r : Y ⟶ X) [IsSchemeTheoreticallyDominant r]
    (w : Y ⟶ W) (a : X ⟶ U) (b : X ⟶ V),
    r ≫ a = w ≫ i → r ≫ b = w ≫ j → ∃ z : X ⟶ W, z ≫ i = a ∧ z ≫ j = b

lemma Graph.pull [X.IsSeparated] {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}
    (sq : IsPullback i j a b) : Graph i j := by
  intro Y Z r _ w u v e f
  exact sq.exists_lift u v (ext_dense r (by simp only [← Category.assoc,e,f]; simp [sq.w]))

lemma Graph.flip {i : W ⟶ U} {j : W ⟶ V} (h : Graph i j) : Graph j i := by
  intro X Y r _ w a b e f
  exact (h r w b a f e).imp fun _ => And.symm

lemma Graph.proper (i : W ⟶ U) (j : W ⟶ V) [U.IsSeparated]
    [IsOpenImmersion i] [IsProper j] : Graph i j := by
  let p := terminal.from U
  let q := terminal.from V
  let k : W ⟶ pullback p q := pullback.lift i j (by ext)
  have l : k ≫ pullback.fst _ _ = i := pullback.lift_fst ..
  have r : k ≫ pullback.snd _ _ = j := pullback.lift_snd ..
  have : IsImmersion (k ≫ pullback.fst _ _) := by rw [l]; infer_instance
  have := IsImmersion.of_comp k (pullback.fst ..)
  have : IsProper (k ≫ pullback.snd _ _) := by rw [r]; infer_instance
  have := IsProper.of_comp k (pullback.snd ..)
  have : IsClosedImmersion k := ⟨⟨k.isEmbedding,k.isClosedMap.isClosed_range⟩⟩
  intro X Y d _ w a b e f
  obtain ⟨z,hz⟩ := IsSchemeTheoreticallyDominant.exists_lift d (pullback.lift a b (by ext)) w k
    (by ext1 <;> simp [pullback.lift_fst,pullback.lift_snd,l,r,e,f])
  exact ⟨z, by rw [← l, ← Category.assoc, hz, pullback.lift_fst],
    by rw [← r, ← Category.assoc, hz, pullback.lift_snd]⟩

lemma Graph.base {i : W ⟶ U} {j : W ⟶ V} (h : Graph i j)
    {u : X ⟶ Y} {v : X ⟶ V} {a : Y ⟶ U} {c : X ⟶ W}
    (sq : IsPullback u c a i) (e : c ≫ j = v) : Graph u v := by
  intro T Z r _ w α β e₁ e₂
  obtain ⟨z,l,r⟩ := h r (w ≫ c) (α ≫ a) β
    (by rw [← Category.assoc,e₁,Category.assoc,sq.w,Category.assoc]) (by rw [Category.assoc,e,e₂])
  obtain ⟨y,ly,ry⟩ := sq.exists_lift α z l.symm
  exact ⟨y,ly,by rw [← e, ← Category.assoc,ry,r]⟩

lemma to_range [X.IsSeparated] (w : W ⟶ X) [IsOpenImmersion w]
    [IsSchemeTheoreticallyDominant w] [QuasiCompact w] (L : X.Opens)
    (h : ∀ {Y : Scheme} (r : Y ⟶ L) [IsSchemeTheoreticallyDominant r]
       (u : Y ⟶ W), r ≫ L.ι = u ≫ w → ∃ z : (L : Scheme) ⟶ W, r ≫ z = u) :
    L ≤ w.opensRange := by
  have := IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict w L).flip
  obtain ⟨z,e⟩ := h _ _ (morphismRestrict_ι w L)
  have ez : z ≫ w = L.ι := ext_dense (w ∣_ L) (by rw [← Category.assoc, e, morphismRestrict_ι])
  exact fun x hx => ⟨z ⟨x,hx⟩, congrArg (fun a : (L : Scheme) ⟶ X => a ⟨x,hx⟩) ez⟩

lemma into {i : X ⟶ Z} {j : Y ⟶ T} [IsOpenImmersion i] [IsOpenImmersion j]
    {f : X ⟶ Y} {g : Z ⟶ T} (e : i ≫ g = f ≫ j) : i.opensRange ≤ g ⁻¹ᵁ j.opensRange := by
  rintro _ ⟨x,rfl⟩
  exact ⟨f x, by rw [← Hom.comp_apply, ← e]; rfl⟩

/-- A bridge between opens of P and of V. -/
structure Bridge (i : W ⟶ U) (j : W ⟶ V) (c : U ⟶ P)
    [IsOpenImmersion c] [IsOpenImmersion j]
    (w : W ⟶ X) [IsOpenImmersion w] (k : X ⟶ P) (t : X ⟶ V) : Prop where
  left : w ≫ k = i ≫ c
  right : w ≫ t = j

  onU : k ⁻¹ᵁ c.opensRange = w.opensRange
  onW : t ⁻¹ᵁ j.opensRange = w.opensRange


lemma Bridge.closure [X.IsSeparated] {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion c] [IsOpenImmersion j] (g : Graph i j)
    {w : W ⟶ X} [IsOpenImmersion w] [IsSchemeTheoreticallyDominant w] [QuasiCompact w]
    {k : X ⟶ P} {t : X ⟶ V} (l : w ≫ k = i ≫ c) (r : w ≫ t = j) : Bridge i j c w k t := by
  refine ⟨l,r,le_antisymm (to_range w _ ?_) (into l),
    le_antisymm (to_range w _ ?_) (into (r.trans (Category.id_comp _).symm))⟩
  · intro Y d _ u e
    let L := k ⁻¹ᵁ c.opensRange
    obtain ⟨a,ea⟩ := factor (L.ι ≫ k) c fun x => x.2
    have eb : d ≫ L.ι ≫ t = u ≫ j := by rw [← Category.assoc,e,Category.assoc,r]
    obtain ⟨z,-,ez⟩ := g d u a _ (by rw [← cancel_mono c,Category.assoc,ea,
      ← Category.assoc,e,Category.assoc,l,Category.assoc]) eb
    exact ⟨z,by rw [← cancel_mono j,Category.assoc,ez,eb]⟩
  · intro Y d _ u e
    let L := t ⁻¹ᵁ j.opensRange
    obtain ⟨z,ez⟩ := factor (L.ι ≫ t) j fun x => x.2

    exact ⟨z,by rw [← cancel_mono j,Category.assoc,ez,← Category.assoc,e,Category.assoc,r]⟩

lemma bridge [S.IsSeparated] [V.IsSeparated] [CompactSpace W] {i : W ⟶ U} {j : W ⟶ V}
    {c : U ⟶ P} [IsOpenImmersion c] [IsOpenImmersion j] (g : Graph i j)
    {π : P ⟶ S} [IsProper π] {v : V ⟶ S} (e : (i ≫ c) ≫ π = j ≫ v) :
    ∃ (R : Scheme) (w : W ⟶ R) (_ : IsOpenImmersion w) (k : R ⟶ P) (t : R ⟶ V),
      IsProper t ∧ k ≫ π = t ≫ v ∧ Bridge i j c w k t := by
  let f := pullback.lift _ _ e
  have : IsImmersion (f ≫ pullback.snd _ _) := by rw [pullback.lift_snd]; infer_instance
  have := IsImmersion.of_comp f (pullback.snd ..)
  have := sep (pullback.snd π v)
  have := sep f.imageι
  refine ⟨_,f.toImage,inferInstance,f.imageι ≫ pullback.fst _ _,f.imageι ≫ pullback.snd _ _,
    inferInstance,by simp only [Category.assoc,pullback.condition],
    .closure g (by rw [Hom.toImage_imageι_assoc,pullback.lift_fst])
      (by rw [Hom.toImage_imageι_assoc,pullback.lift_snd])⟩

lemma openOver_chart (k : X ⟶ Y) (L : Y.Opens) (w : W ⟶ X) [IsOpenImmersion w]
    (h : k ⁻¹ᵁ L ≤ w.opensRange) (h' : IsOpenImmersion (w ≫ k)) : OpenOver k L := by
  obtain ⟨u,e⟩ := factor (k ⁻¹ᵁ L).ι w (fun x => h x.2)
  have := oi u w (by rw [e]; infer_instance)
  unfold OpenOver; rw [← e, Category.assoc]; infer_instance

/-- Lifting an open identically. -/
structure Keep (p : Y ⟶ X) (i : W ⟶ X) (j : W ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] : Prop where
  fac : j ≫ p = i
  eq : p ⁻¹ᵁ i.opensRange = j.opensRange

lemma Keep.fac_assoc {p : Y ⟶ X} {i : W ⟶ X} {j : W ⟶ Y}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : Keep p i j) (t : X ⟶ T) :
    j ≫ p ≫ t = i ≫ t := by rw [← Category.assoc,h.fac]

lemma keep {I : X.IdealSheafData} {p : Y ⟶ X} (h : I.IsBlowup p)
    (i : W ⟶ X) [IsOpenImmersion i] (l : i.opensRange ≤ D I) :
    ∃ (j : W ⟶ Y) (_ : IsOpenImmersion j), Keep p i j :=
  let ⟨j,hj,e,r⟩ := lift_interior h i l
  ⟨j,hj,e,r⟩

lemma Keep.id (i : W ⟶ X) [IsOpenImmersion i] : Keep (𝟙 X) i i :=
  ⟨Category.comp_id _, rfl⟩

section
variable {p : Y ⟶ X} {i : W ⟶ X} {j : W ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]

lemma Keep.lift (h : Keep p i j) {f : T ⟶ Y} {g : T ⟶ W}
    (e : f ≫ p = g ≫ i) : f = g ≫ j :=
  (openOver_chart p _ j h.eq.le (by rw [h.fac]; infer_instance)).ext
    (by rw [Category.assoc,h.fac,e]) (fun t => by rw [e]; exact ⟨_,rfl⟩)

lemma Keep.sub (h : Keep p i j) (k : U ⟶ W) [IsOpenImmersion k] :
    Keep p (k ≫ i) (k ≫ j) :=
  let sq : IsPullback (𝟙 W) j i p :=
    IsOpenImmersion.isPullback _ _ _ _ (by rw [h.fac,Category.id_comp]) h.eq
  let sq' : IsPullback (𝟙 U) k k (𝟙 W) := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  ⟨by rw [Category.assoc,h.fac], range_pb (sq'.paste_vert sq)⟩

end

lemma Bridge.modify {P' V' : Scheme} {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion j] [IsOpenImmersion c] {w : W ⟶ X} [IsOpenImmersion w]
    {k : X ⟶ P} {t : X ⟶ V}
    (b : Bridge i j c w k t)
    {j' : W ⟶ V'} {c' : U ⟶ P'} {w' : W ⟶ Y}
    [IsOpenImmersion j'] [IsOpenImmersion c'] [IsOpenImmersion w']
    {k' : Y ⟶ P'} {t' : Y ⟶ V'}
    {p : P' ⟶ P} {m : Y ⟶ X} {v : V' ⟶ V}
    (hc : Keep p c c') (hw : Keep m w w') (hj : Keep v j j')
    (ek : k' ≫ p = m ≫ k) (et : t' ≫ v = m ≫ t) :
    Bridge i j' c' w' k' t' where
  left := hc.lift (by rw [Category.assoc,ek,hw.fac_assoc,b.left])
  right := (hj.lift (g := 𝟙 W) (by rw [Category.assoc,et,hw.fac_assoc,b.right,Category.id_comp])).trans
    (Category.id_comp _)
  onU := by rw [← hc.eq, ← Hom.comp_preimage, ek, Hom.comp_preimage, b.onU, hw.eq]
  onW := by rw [← hj.eq, ← Hom.comp_preimage, et, Hom.comp_preimage, b.onW, hw.eq]

/-- Admits a compactification. -/
def HasCompactification (f : X ⟶ S) : Prop :=
  ∃ (P : Scheme) (c : X ⟶ P) (π : P ⟶ S), IsOpenImmersion c ∧ IsProper π ∧ c ≫ π = f

section

variable [S.IsSeparated] [CompactSpace S] [V.IsSeparated]
  [CompactSpace U] [CompactSpace V] [CompactSpace W]
  {u : U ⟶ S} {v : V ⟶ S} [LocallyOfFiniteType v]
  {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]

theorem attach (g : Graph i j) (e : i ≫ u = j ≫ v) (hu : HasCompactification u) :
    ∃ (P R : Scheme) (c : U ⟶ P) (π : P ⟶ S) (w : W ⟶ R) (k : R ⟶ P) (t : R ⟶ V)
      (_ : IsOpenImmersion c) (_ : IsOpenImmersion w),
      IsProper π ∧ c ≫ π = u ∧ IsOpenImmersion k ∧ IsProper t ∧
      k ≫ π = t ≫ v ∧ Bridge i j c w k t := by
  obtain ⟨P,c,π,_,_,rfl⟩ := hu
  have := sep π
  have := compact π
  obtain ⟨R,w,_,k,t,_,l,b⟩ := bridge g ((Category.assoc i c π).trans e)
  have := sep t
  have := compact t
  have : LocallyOfFiniteType (k ≫ π) := by rw [l]; infer_instance
  have := locallyOfFiniteType_of_comp k π
  obtain ⟨I,fg,D,prep⟩ := prepare k (U := c.opensRange) (C := ⊤) (qc c) isCompact_univ (by
    rw [inf_top_eq]; exact openOver_chart k _ w b.onU.le (by rw [b.left]; infer_instance))

  obtain ⟨P',p,bp⟩ := I.exists_isBlowup
  obtain ⟨R',r,br⟩ := (I.comap k).exists_isBlowup
  have := bp.proper fg
  have := br.proper (fg.comap _)
  obtain ⟨c',_,hc⟩ := keep bp c D.ge
  obtain ⟨w',_,hw⟩ := keep br w (by rw [D_comap,D,b.onU])
  obtain ⟨k',ek,hk⟩ := prep bp br
  exact ⟨_,_,c',p ≫ π,w',k',r ≫ t,inferInstance,inferInstance,inferInstance,
    hc.fac_assoc _,hk.top (fun _ => trivial),inferInstance,
    by rw [← Category.assoc,ek,Category.assoc,l,Category.assoc],
    b.modify hc hw (.id _) ek (Category.comp_id _)⟩

end

/-- The complement of C in X is proper. -/
def Core (π : X ⟶ S) (C : X.Opens) : Prop :=
  ∃ (Z : Scheme) (z : Z ⟶ X), IsProper (z ≫ π) ∧ Set.range z = (C : Set X)ᶜ

lemma Core.cover (π : X ⟶ S) [IsProper π] {A B : X.Opens} (cov : A ⊔ B = ⊤) :
    Core (A.ι ≫ π) (A.ι ⁻¹ᵁ B) := by
  let k := (vanishingIdeal B.compl).subschemeι
  have r : Set.range k = (B : Set X)ᶜ := range_subschemeι _
  obtain ⟨z,e⟩ := factor_open k A (fun x =>
    Or.resolve_right (cov.ge trivial) (r.le ⟨x,rfl⟩))
  refine ⟨_,z,by rw [← Category.assoc,e]; infer_instance,?_⟩
  change Set.range z = A.ι ⁻¹' (B : Set X)ᶜ
  rw [← r, ← e]
  exact (by
    change Set.range z = A.ι ⁻¹' Set.range (A.ι ∘ z)
    rw [Set.range_comp, Set.preimage_image_eq _ A.ι.isOpenEmbedding.injective])

lemma Core.pull {π : X ⟶ S} {C : X.Opens} (h : Core π C) (p : Y ⟶ X) [IsProper p] :
    Core (p ≫ π) (p ⁻¹ᵁ C) :=
  let ⟨Z,z,_,r⟩ := h
  ⟨_,pullback.fst p z, by rw [pullback.condition_assoc]; infer_instance,
    by rw [Scheme.Pullback.range_fst,r]; rfl⟩

lemma sep_pre {A R L : X.Opens} (e : A ⊓ (L ⊔ R) = L)
    (f : Y ⟶ X) (h : ∀ y, f y ∈ R) : f ⁻¹ᵁ A = f ⁻¹ᵁ L := by
  ext y; exact ⟨fun hy => e.le ⟨hy,.inr (h y)⟩, fun hy => (e.ge hy).1⟩

lemma Bridge.pb {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion j] [IsOpenImmersion c] {w : W ⟶ X} [IsOpenImmersion w]
    {k : X ⟶ P} {t : X ⟶ V} (b : Bridge i j c w k t) :
    IsPullback i w c k := IsOpenImmersion.isPullback _ _ _ _ b.left b.onU

section

variable [S.IsSeparated] [CompactSpace S] [V.IsSeparated]
  [CompactSpace U] [CompactSpace V] [CompactSpace W]
  {u : U ⟶ S} {v : V ⟶ S} [LocallyOfFiniteType v]
  {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]

theorem exists_openExtension (g : Graph i j) (e : i ≫ u = j ≫ v) (hu : HasCompactification u) :
    ∃ (A : Scheme) (a : U ⟶ A) (π : A ⟶ S) (C : A.Opens),
      A.IsSeparated ∧ CompactSpace A ∧ LocallyOfFiniteType π ∧
      IsOpenImmersion a ∧ a ≫ π = u ∧
      IsCompact (C : Set A) ∧ Core π C ∧ a ⁻¹ᵁ C = i.opensRange ∧ Graph (i ≫ a) j := by
  obtain ⟨P,R,c,s,w,k,t,_,_,_,rfl,_,_,_,b⟩ := attach g e hu
  have := sep s
  have := compact s
  have := compact t

  obtain ⟨I,P',p,A,B,D,bp,_,hA,hB,cov,l,r⟩ := separate
    (U := c.opensRange) (V := k.opensRange) (qc c) (qc k)
  obtain ⟨c',_,hc⟩ := keep bp c (by rw [D]; exact le_sup_left)
  obtain ⟨k',_,hk⟩ := keep bp k (by rw [D]; exact le_sup_right)
  have b' := b.modify hc (.id _) (.id j)
    (hk.fac.trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [Hom.preimage_sup,hc.eq,hk.eq] at l r
  rw [sup_comm] at r
  obtain ⟨a,ea⟩ := factor_open c' A (fun x => (l.ge ⟨x,rfl⟩).1)
  have := sep p
  have : CompactSpace (A : Scheme) := isCompact_iff_compactSpace.mp hA
  refine ⟨_,a,A.ι ≫ p ≫ s,A.ι ⁻¹ᵁ B,sep A.ι,inferInstance,inferInstance,
    oi _ A.ι (by rw [ea]; infer_instance),
    by rw [← Category.assoc,ea,hc.fac_assoc],
    A.ι.isCompact_preimage hB,.cover _ cov,?_,Graph.base (a := A.ι) (Graph.proper k' t) ?_ b'.right⟩
  · rw [← Hom.comp_preimage,ea,sep_pre r c' (fun x => ⟨x,rfl⟩)]
    exact range_pb b'.pb.flip
  exact IsOpenImmersion.isPullback _ _ A.ι _ (by rw [b'.left,Category.assoc,ea])
    (by rw [Opens.opensRange_ι,sep_pre l k' (fun x => ⟨x,rfl⟩),b'.onU])

end

/-! ## Building the common modification

After constructing the open extension A on the U side, use the attachment lemma
the other way around to get a bridge, open in a compactification of V,
with a proper map to A. We can arrange that this map is an iso over the
collar (complement in A of the core), by preparing it there.
-/

lemma cap {i : W ⟶ U} {a : U ⟶ X} [IsOpenImmersion i] [IsOpenImmersion a]
    {C : X.Opens} (e : a ⁻¹ᵁ C = i.opensRange) :
    a.opensRange ⊓ C = (i ≫ a).opensRange := by
  ext x
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    obtain ⟨w,rfl⟩ := e.le hu
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨⟨i w,rfl⟩,e.ge ⟨w,rfl⟩⟩

section

variable [S.IsSeparated] [CompactSpace S] [V.IsSeparated]
  [CompactSpace U] [CompactSpace V] [CompactSpace W]
  {u : U ⟶ S} {v : V ⟶ S} [LocallyOfFiniteType v]
  {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]

theorem exists_commonModification (g : Graph i j) (e : i ≫ u = j ≫ v) (hu : HasCompactification u) (hv : HasCompactification v) :
    ∃ (A B Q : Scheme) (a : U ⟶ A) (α : A ⟶ S) (C : A.Opens)
      (c : V ⟶ Q) (π : Q ⟶ S) (w : W ⟶ B) (k : B ⟶ Q) (t : B ⟶ A)
      (_ : IsOpenImmersion a) (_ : IsOpenImmersion c) (_ : IsOpenImmersion w),

      A.IsSeparated ∧ LocallyOfFiniteType α ∧ a ≫ α = u ∧ Core α C ∧ a ⁻¹ᵁ C = i.opensRange ∧
      IsProper π ∧ c ≫ π = v ∧ IsOpenImmersion k ∧ IsProper t ∧ k ≫ π = t ≫ α ∧
      Bridge j (i ≫ a) c w k t ∧ IsIso (t ∣_ C) := by
  obtain ⟨A,a,α,C,_,_,_,_,rfl,hC,core,cuts,g'⟩ := exists_openExtension g e hu
  obtain ⟨Q,B,c,π,w,k,t,_,_,_,cv,_,_,ov,b⟩ :=
    attach (Graph.flip g') (e.symm.trans (Category.assoc ..).symm) hv
  obtain ⟨I,fg,di,h⟩ := prepare_proper t (U := a.opensRange) (qc a) hC (by
      rw [cap cuts]
      exact openOver_chart t _ w b.onW.le (by rw [b.right]; infer_instance))
    (by rw [cap cuts]; rintro _ ⟨x,rfl⟩; exact ⟨w x,by rw [← Hom.comp_apply,b.right]⟩)
  have := compact π
  have := sep π
  have := compact t
  have hw : w.opensRange ≤ D (I.comap t) := by
    rw [D_comap,di]; exact into b.right
  obtain ⟨J,fg',dj,eq⟩ := extend (U := c.opensRange) (qc c) k (fg.comap t)
    (b.onU.le.trans hw)

  obtain ⟨A',p,bp⟩ := I.exists_isBlowup
  obtain ⟨B',r,br⟩ := (I.comap t).exists_isBlowup
  obtain ⟨Q',q,bq⟩ := J.exists_isBlowup

  have := bp.proper fg
  have := bq.proper fg'
  obtain ⟨t',et,_,iso⟩ := h bp br
  obtain ⟨a',_,ha⟩ := keep bp a di.ge
  obtain ⟨w',_,hw⟩ := keep br w hw
  obtain ⟨c',_,hc⟩ := keep bq c dj
  rw [← eq] at br
  obtain ⟨k',ek⟩ := bl_map bq br
  exact ⟨_,_,_,a',p ≫ α,_,c',q ≫ π,w',k',t',inferInstance,inferInstance,inferInstance,
    sep p,inferInstance,ha.fac_assoc _,core.pull p,by rw [← Hom.comp_preimage,ha.fac,cuts],
    inferInstance,(hc.fac_assoc _).trans cv,
    MorphismProperty.of_isPullback (bq.isPullback br ek).flip inferInstance,
    inferInstance, by rw [← Category.assoc, ek, ← Category.assoc t', et,
      Category.assoc, ov, Category.assoc],
    b.modify hc hw (ha.sub i) ek et, iso⟩

end

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end

/- Gluing -/
section
/-!
# Contracting one side of the common modification

Glue along the collar and check properness. This gives the union
lemma for compactifications.
-/


open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

variable {U V W P S : Scheme.{0}}

structure Union (i : W ⟶ U) (j : W ⟶ V) (a : U ⟶ X) (b : V ⟶ X) : Prop where
  pb : IsPullback i j a b
  cov : ∀ x : X, x ∈ Set.range a ∨ x ∈ Set.range b

open WalkingSpan in
lemma glue (i : W ⟶ U) (j : W ⟶ V) [IsOpenImmersion i] [IsOpenImmersion j] :
    ∃ (X : Scheme) (a : U ⟶ X) (b : V ⟶ X),
      IsOpenImmersion a ∧ IsOpenImmersion b ∧ Union i j a b := by
  let F := span i j
  let a : U ⟶ _ := colimit.ι F left
  let b : V ⟶ _ := colimit.ι F right
  have ea : i ≫ a = colimit.ι F zero := colimit.w F WalkingSpan.Hom.fst
  have eb : j ≫ b = colimit.ι F zero := colimit.w F WalkingSpan.Hom.snd
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (colimit.ι F left))
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (colimit.ι F right))
  have e := eb.trans ea.symm
  refine ⟨_,a,b,inferInstance,inferInstance, IsOpenImmersion.isPullback i j a b e
    (le_antisymm ?_ (into e)), ?_⟩
  · rintro y ⟨x,h⟩
    obtain ⟨k,f,g,z,-,ez⟩ := (IsLocallyDirected.ι_eq_ι_iff F (i := left) (j := right)).mp h
    obtain (_ | _) := f <;> obtain (_ | _) := g
    exact ⟨z,ez⟩
  · intro x
    obtain ⟨(_ | (_ | _)),y,rfl⟩ := IsLocallyDirected.ι_jointly_surjective F x
    · exact .inl ⟨i y,congrArg (fun r : W ⟶ colimit F => r (show W from y)) ea⟩
    · exact .inl ⟨y,rfl⟩
    · exact .inr ⟨y,rfl⟩

namespace Union

variable {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}

lemma flip (h : Union i j a b) : Union j i b a := ⟨h.pb.flip,fun x => (h.cov x).symm⟩

lemma compat (h : Union i j a b) {u : U ⟶ S} {v : V ⟶ S} (e : i ≫ u = j ≫ v) :
    pullback.fst a b ≫ u = pullback.snd a b ≫ v := by
  obtain ⟨l,e₁,e₂⟩ := h.pb.exists_lift _ _ pullback.condition
  rw [← e₁, ← e₂, Category.assoc, e, Category.assoc]

variable [IsOpenImmersion a] [IsOpenImmersion b]

abbrev cover (h : Union i j a b) : X.OpenCover :=
  Cover.mkOfCovers Bool (Bool.rec U V) (Bool.rec a b)
    (by exact fun x => (h.cov x).elim (fun r => ⟨false,r⟩) (fun r => ⟨true,r⟩))
    (by exact Bool.rec (inferInstanceAs (IsOpenImmersion a)) (inferInstanceAs (IsOpenImmersion b)))

lemma ext (h : Union i j a b) {f g : X ⟶ Y} (l : a ≫ f = a ≫ g) (r : b ≫ f = b ≫ g) : f = g :=
  h.cover.hom_ext f g (Bool.rec l r)

lemma desc (h : Union i j a b) {u : U ⟶ S} {v : V ⟶ S} (e : i ≫ u = j ≫ v) :
    ∃ π : X ⟶ S, a ≫ π = u ∧ b ≫ π = v := by
  let d : ∀ x, h.cover.X x ⟶ S := Bool.rec u v
  have r (x y) : pullback.fst (h.cover.f x) (h.cover.f y) ≫ d x =
      pullback.snd (h.cover.f x) (h.cover.f y) ≫ d y := by
    have same (z) : pullback.fst (h.cover.f z) (h.cover.f z) = pullback.snd _ _ :=
      (cancel_mono (h.cover.f z)).mp pullback.condition
    cases x <;> cases y
    · exact congrArg (· ≫ d false) (same false)
    · exact h.compat e
    · exact h.flip.compat e.symm
    · exact congrArg (· ≫ d true) (same true)
  exact ⟨_,h.cover.ι_glueMorphisms d r false,h.cover.ι_glueMorphisms d r true⟩

lemma lft (h : Union i j a b) (f : X ⟶ S)
    (l : LocallyOfFiniteType (a ≫ f)) (r : LocallyOfFiniteType (b ≫ f)) :
    LocallyOfFiniteType f := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  exact (IsZariskiLocalAtSource.iff_of_openCover h.cover).mpr (Bool.rec l r)

variable [IsOpenImmersion i] [IsOpenImmersion j] (h : Union i j a b)
  (f : X ⟶ Y) [IsOpenImmersion (a ≫ f)] [IsOpenImmersion (b ≫ f)]
  (sq : IsPullback i j (a ≫ f) (b ≫ f))
include h sq

omit [IsOpenImmersion b] [IsOpenImmersion (b ≫ f)] [IsOpenImmersion i] in
lemma chart : OpenOver f (a ≫ f).opensRange := by
  refine openOver_chart f _ a ?_ inferInstance
  intro x hx
  rcases h.cov x with hx | ⟨v,rfl⟩
  · exact hx
  exact (range_pb h.pb).ge ((range_pb sq).le hx)

lemma openImm : IsOpenImmersion f := by
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage
  intro x
  rcases h.cov x with ⟨u,rfl⟩ | ⟨v,rfl⟩
  · exact ⟨(a ≫ f).opensRange,⟨u,rfl⟩,h.chart f sq⟩
  · exact ⟨(b ≫ f).opensRange,⟨v,rfl⟩,h.flip.chart f sq.flip⟩

end Union

lemma closed_local (f : X ⟶ Y) [Mono f] (L : Y.Opens)
    (h : ∀ {T Z : Scheme} (r : T ⟶ Z) [IsSchemeTheoreticallyDominant r]
      (x : T ⟶ X) (y : Z ⟶ Y), r ≫ y = x ≫ f → (∀ z, y z ∈ L) →
        ∃ i : Z ⟶ X, i ≫ f = y) :
    IsClosedImmersion (f ∣_ L) := by
  let g := f ∣_ L
  obtain ⟨i,ei⟩ := h g.toImage (f ⁻¹ᵁ L).ι (g.imageι ≫ L.ι)
    (by rw [Hom.toImage_imageι_assoc]; exact morphismRestrict_ι f L)
    (fun z => (g.imageι z).2)
  obtain ⟨j,l,m⟩ := (isPullback_morphismRestrict f L).exists_lift _ _ ei.symm
  have : IsIso g.toImage := ⟨j,
    by rw [← cancel_mono (f ⁻¹ᵁ L).ι, Category.assoc,m, Category.id_comp,
      ← cancel_mono f, Category.assoc, ei, Hom.toImage_imageι_assoc]; exact morphismRestrict_ι f L,
    by rw [← cancel_mono g.imageι, Category.assoc, Hom.toImage_imageι, Category.id_comp]; exact l⟩
  change IsClosedImmersion g; rw [← g.toImage_imageι]; infer_instance

lemma diag_local (f : X ⟶ S) {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}
    [IsOpenImmersion a] [IsOpenImmersion b] (sq : IsPullback i j a b) (g : Graph i j)
    {x : (pullback f f : Scheme)} (l : pullback.fst f f x ∈ Set.range a) (r : pullback.snd f f x ∈ Set.range b) :
    ∃ L, x ∈ L ∧ IsClosedImmersion ((pullback.diagonal f) ∣_ L) := by
  refine ⟨pullback.fst f f ⁻¹ᵁ a.opensRange ⊓ pullback.snd f f ⁻¹ᵁ b.opensRange,
    ⟨l,r⟩, closed_local _ _ ?_⟩
  intro T Z d _ t y e hy
  obtain ⟨u,eu⟩ := factor (y ≫ pullback.fst ..) a (fun z => (hy z).1)
  obtain ⟨v,ev⟩ := factor (y ≫ pullback.snd ..) b (fun z => (hy z).2)
  obtain ⟨w,l,r⟩ := sq.exists_lift (d ≫ u) (d ≫ v) (by
    rw [Category.assoc, Category.assoc, eu, ev, ← Category.assoc, ← Category.assoc d y, e]; simp)
  obtain ⟨k,rfl,rfl⟩ := g d w u v l.symm r.symm
  refine ⟨(k ≫ i) ≫ a, pullback.hom_ext (by simpa using eu) ?_⟩
  simpa [sq.w] using ev

lemma Union.sep [U.IsSeparated] [V.IsSeparated] {i : W ⟶ U} {j : W ⟶ V}
    {a : U ⟶ X} {b : V ⟶ X} [IsOpenImmersion a] [IsOpenImmersion b]
    (h : Union i j a b) (g : Graph i j) (f : X ⟶ S) : IsSeparated f := by
  constructor
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  have self {T} (a : T ⟶ X) [Mono a] : IsPullback (𝟙 T) (𝟙 T) a a :=
    .of_horiz_isIso_mono ⟨rfl⟩
  intro x
  rcases h.cov (pullback.fst f f x) with l|l <;> rcases h.cov (pullback.snd f f x) with r|r
  · exact diag_local f (self a) (Graph.proper (𝟙 _) (𝟙 _)) l r
  · exact diag_local f h.pb g l r
  · exact diag_local f h.pb.flip (Graph.flip g) l r
  · exact diag_local f (self b) (Graph.proper (𝟙 _) (𝟙 _)) l r

lemma uc (f : X ⟶ S) (a : U ⟶ X) (b : V ⟶ X)
    (ha : IsProper (a ≫ f)) (hb : IsProper (b ≫ f))
    (cov : ∀ x, x ∈ Set.range a ∨ x ∈ Set.range b) :
    UniversallyClosed f := by
  constructor
  intro Z T i j g sq C hC
  have part {W} (w : W ⟶ X) (hw : IsProper (w ≫ f)) :
      IsClosed (g '' (C ∩ i ⁻¹' Set.range w)) := by
    have : IsProper (pullback.fst i w ≫ g) := MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback i w).paste_horiz sq).flip hw
    rw [← Scheme.Pullback.range_fst, ← Set.image_preimage_eq_inter_range, ← Set.image_comp]
    exact (pullback.fst i w ≫ g).isClosedMap _ (hC.preimage (pullback.fst i w).continuous)
  have e : C ∩ i ⁻¹' Set.range a ∪ (C ∩ i ⁻¹' Set.range b) = C := by
    rw [← Set.inter_union_distrib_left]
    exact Set.inter_eq_self_of_subset_left (fun _ _ => cov _)
  rw [← e,Set.image_union]
  exact (part a ha).union (part b hb)

variable {Q A B : Scheme.{0}}

lemma outer (k : B ⟶ Q) [IsOpenImmersion k] {π : Q ⟶ S} [IsSeparated π]
    {L : B.Opens} (h : Core (k ≫ π) L) :
    ∃ D : Q.Opens, k ⁻¹ᵁ D = L ∧ ∀ q, q ∈ k.opensRange ∨ q ∈ D := by
  obtain ⟨Z,z,hz,r⟩ := h
  rw [← Category.assoc] at hz
  have := IsProper.of_comp (z ≫ k) π
  refine ⟨⟨_,(z ≫ k).isClosedMap.isClosed_range.isOpen_compl⟩,?_, fun q =>
    or_iff_not_imp_left.mpr fun h ⟨x,e⟩ => h ⟨z x,e⟩⟩
  apply SetLike.coe_injective
  change k ⁻¹' (Set.range (k ∘ z))ᶜ = (L : Set B)
  rw [Set.range_comp,Set.preimage_compl,Set.preimage_image_eq _ k.isOpenEmbedding.injective,
    r,compl_compl]

/-- Contract Q along the given proper map on B. The result is still proper,
absorbs A and is locally unchanged off the inverse image of the core.
We record this last conclusion as preservation of any open subspace V there. -/
lemma contract [S.IsSeparated] [A.IsSeparated] {α : A ⟶ S} [LocallyOfFiniteType α]
    {C : A.Opens} (core : Core α C)
    {k : B ⟶ Q} [IsOpenImmersion k] {t : B ⟶ A} [IsProper t] [IsIso (t ∣_ C)]
    {π : Q ⟶ S} [IsProper π] (e : k ≫ π = t ≫ α)
    (c : V ⟶ Q) [IsOpenImmersion c] (hc : k ⁻¹ᵁ c.opensRange ≤ t ⁻¹ᵁ C) :
    ∃ (N : Scheme) (a : A ⟶ N) (_ : IsOpenImmersion a) (n : Q ⟶ N) (s : N ⟶ S),
      IsProper s ∧ a ≫ s = α ∧ n ≫ s = π ∧
      k ≫ n = t ≫ a ∧ n ⁻¹ᵁ a.opensRange = k.opensRange ∧ IsOpenImmersion (c ≫ n) := by
  let L := t ⁻¹ᵁ C
  obtain ⟨D,eq,cov⟩ := outer k (π := π) (L := L) (by rw [e]; exact core.pull t)
  obtain ⟨j,ej⟩ := factor_open (L.ι ≫ k) D (fun z => eq.ge z.2)
  have := oi j D.ι (by rw [ej]; infer_instance)

  have old : Union L.ι j k D.ι := ⟨(IsOpenImmersion.isPullback j L.ι D.ι k ej.symm
    (by rw [Opens.opensRange_ι,Opens.opensRange_ι,eq])).flip,
    fun q => (cov q).imp_right (fun h => ⟨⟨q,h⟩,rfl⟩)⟩
  have := sep π
  have := sep D.ι
  have : IsOpenImmersion (L.ι ≫ t) := OpenOver.of_iso (inferInstance : IsIso (t ∣_ C))
  obtain ⟨N,a,d,_,_,h⟩ := glue (L.ι ≫ t) j
  obtain ⟨s,sa,sd⟩ := h.desc (u := α) (v := D.ι ≫ π) (by
    rw [Category.assoc, ← e, ← Category.assoc, ← ej, Category.assoc])
  have := h.lft s (by rw [sa]; infer_instance) (by rw [sd]; infer_instance)
  have := h.sep (Graph.flip (Graph.base (Graph.proper k t) old.pb.flip rfl)) s
  obtain ⟨n,nk,nd⟩ := old.desc ((Category.assoc L.ι t a).symm.trans h.pb.w)
  have ns : n ≫ s = π := old.ext
    (by rw [← Category.assoc,nk,Category.assoc,sa,e]) (by rw [← Category.assoc,nd,sd])

  have : UniversallyClosed s := by
    obtain ⟨Z,z,hz,r⟩ := core
    apply uc s (z ≫ a) n (by rw [Category.assoc,sa]; exact hz) (by rw [ns]; infer_instance)

    intro x
    rcases h.cov x with ⟨x,rfl⟩|⟨y,rfl⟩
    · by_cases hx : x ∈ C
      · obtain ⟨y,hy⟩ := (t ∣_ C).surjective ⟨x,hx⟩
        have he : t (L.ι y) = x := by
          rw [← Hom.comp_apply, ← morphismRestrict_ι, Hom.comp_apply,hy]; rfl
        exact .inr ⟨k (L.ι y), by rw [← Hom.comp_apply, nk, Hom.comp_apply, he]⟩
      obtain ⟨y,rfl⟩ := r.ge hx
      exact .inl ⟨y,rfl⟩
    exact .inr ⟨D.ι y,by rw [← Hom.comp_apply,nd]⟩
  refine ⟨_,a,inferInstance,n,s,⟨⟩,sa,ns,nk,le_antisymm ?_ (into nk),?_⟩
  · intro q hq
    rcases old.cov q with h | ⟨x,rfl⟩
    · exact h
    change (D.ι ≫ n) x ∈ a.opensRange at hq
    rw [nd] at hq
    exact (range_pb old.pb).ge ((range_pb h.pb).le hq)
  · have l : k ⁻¹ᵁ c.opensRange ≤ k ⁻¹ᵁ D := hc.trans eq.ge
    obtain ⟨v,ev⟩ := factor_open c D (fun x =>
      (cov (c x)).elim (by rintro ⟨b,hb⟩; rw [← hb]; exact l ⟨x,hb.symm⟩) id)
    have := oi v D.ι (by rw [ev]; infer_instance)
    rw [← ev,Category.assoc,nd]; infer_instance

/-- Compactifiability is preserved under separated union. -/
theorem hasCompactification_union [S.IsSeparated] [CompactSpace S] [X.IsSeparated]
    [CompactSpace U] [CompactSpace V] [CompactSpace W]
    {i : W ⟶ U} {j : W ⟶ V} [IsOpenImmersion i] [IsOpenImmersion j]
    {u : U ⟶ X} {v : V ⟶ X} [IsOpenImmersion u] [IsOpenImmersion v]
    (h : Union i j u v)
    (f : X ⟶ S) [LocallyOfFiniteType f] (hu : HasCompactification (u ≫ f)) (hv : HasCompactification (v ≫ f)) :
    HasCompactification f := by
  have := sep v
  obtain ⟨A,B,Q,a,α,C,c,π,w,k,t,_,_,_,_,_,au,core,cuts,_,cv,_,_,e,b,_⟩ :=
    exists_commonModification (Graph.pull h.pb) (h.pb.w_assoc f) hu hv
  obtain ⟨N,d,_,n,s,_,sd,sn,nk,eq,_⟩ := contract core e c (by
    rw [b.onU, ← b.onW]
    exact fun _ hx => ((cap cuts).ge hx).2)

  have comm : i ≫ a ≫ d = j ≫ c ≫ n := by
    rw [← Category.assoc, ← b.right, ← Category.assoc j c, ← b.left,
      Category.assoc, Category.assoc, nk]
  have pb : IsPullback i j (a ≫ d) (c ≫ n) :=
    IsOpenImmersion.isPullback _ _ _ _ comm.symm
      (le_antisymm (by
        rw [← range_pb b.pb.flip, ← eq, ← Hom.comp_preimage]
        rintro x ⟨y,r⟩; exact ⟨a y,r⟩)
      (into comm.symm))

  obtain ⟨x,xu,xv⟩ := h.desc comm
  have : IsOpenImmersion (u ≫ x) := by rw [xu]; infer_instance
  have : IsOpenImmersion (v ≫ x) := by rw [xv]; infer_instance
  exact ⟨_,x,s,h.openImm x (by rw [xu,xv]; exact pb),inferInstance,
    h.ext (by rw [← Category.assoc,xu,Category.assoc,sd,au])
      (by rw [← Category.assoc,xv,Category.assoc,sn,cv])⟩

lemma hasCompactification_cover [S.IsSeparated] [CompactSpace S] [X.IsSeparated]
    [CompactSpace U] [CompactSpace V]
    (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (cov : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (f : X ⟶ S) [LocallyOfFiniteType f] (hu : HasCompactification (u ≫ f)) (hv : HasCompactification (v ≫ f)) :
    HasCompactification f :=
  have := sep u
  have := compact (pullback.fst u v)
  hasCompactification_union ⟨.of_hasPullback u v,cov⟩ f hu hv

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end

/- Geo.Proj.BaseChange -/
section
/-! # Base-changing projective and quasi-projective morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma isPullback_prodLift_of_isPullback (sq : IsPullback a f' f b) (g : X ⟶ Y) :
    IsPullback a (prod.lift f' (a ≫ g)) (prod.lift f g) (prod.map b (𝟙 Y)) := by
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := b) ?_ ?_ ?_
  · rw [prod.lift_fst, prod.lift_fst]; exact sq
  · ext <;> simp [sq.w]
  · refine IsPullback.of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' S Y).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' S' Y).flip

lemma IsProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsProjective f) : IsProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩

lemma IsQuasiProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsQuasiProjective f) : IsQuasiProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩
  quasiCompact := MorphismProperty.of_isPullback sq h.quasiCompact

instance : MorphismProperty.IsStableUnderBaseChange @IsProjective :=
  ⟨IsProjective.of_isPullback⟩

instance : MorphismProperty.IsStableUnderBaseChange @IsQuasiProjective :=
  ⟨IsQuasiProjective.of_isPullback⟩

instance [IsProjective f] : IsProjective (pullback.snd f b) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback f b) ‹IsProjective f›

instance [IsProjective f] : IsProjective (pullback.fst b f) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsProjective f›

instance [IsQuasiProjective f] : IsQuasiProjective (pullback.snd f b) :=
  IsQuasiProjective.of_isPullback (IsPullback.of_hasPullback f b) ‹IsQuasiProjective f›

instance [IsQuasiProjective f] : IsQuasiProjective (pullback.fst b f) :=
  IsQuasiProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsQuasiProjective f›

end BaseChange

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsQuasiProjective.of_comp [QuasiSeparated g] [h : IsQuasiProjective (f ≫ g)] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    have : IsImmersion (prod.lift f u ≫ prod.map g (𝟙 _)) := by
      convert hu using 1
      ext <;> simp
    exact ⟨ι, ‹_›, u, IsImmersion.of_comp _ (prod.map g (𝟙 _))⟩
  quasiCompact :=
    letI := h.quasiCompact
    QuasiCompact.of_comp f g

lemma IsProjective.of_comp [IsSeparated g] [IsProjective (f ≫ g)] :
    IsProjective f := by
  obtain ⟨hq, hp⟩ := (isProjective_iff (f ≫ g)).mp inferInstance
  exact (isProjective_iff f).mpr
    ⟨IsQuasiProjective.of_comp f g, IsProper.of_comp f g⟩

lemma IsQuasiProjective.comp_isImmersion [IsImmersion f] [QuasiCompact f]
    [h : IsQuasiProjective g] : IsQuasiProjective (f ≫ g) where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    refine ⟨ι, ‹_›, f ≫ u, ?_⟩
    rw [← prod.comp_lift]
    infer_instance
  quasiCompact :=
    letI := h.quasiCompact
    inferInstance

lemma IsProjective.comp_isClosedImmersion [IsClosedImmersion f]
    [h : IsProjective g] : IsProjective (f ≫ g) where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    refine ⟨ι, ‹_›, f ≫ u, ?_⟩
    rw [← prod.comp_lift]
    infer_instance

end AlgebraicGeometry
end
end

/- Geo.Proj.Projective -/
section
/-!
# Properties of projective and quasi-projective morphisms

Composition via Segre; finite-type morphisms of affines are quasi-projective.
-/

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

/-! ## Affine morphisms and affine space -/

instance [Finite ι] : IsQuasiProjective (𝔸(ι; S) ↘ S) := by
  classical
  let i : Option ι := none
  let e : { j // j ≠ i } ≃ ι :=
    (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e S) := by
    refine ⟨AffineSpace.reindex e.symm S, ?_, ?_⟩
    · have h₁ := (AffineSpace.reindex_comp (TypeCat.ofHom e.symm) (TypeCat.ofHom e) S).symm
      exact h₁.trans ((congrArg (fun f : ι → ι => AffineSpace.reindex f S)
        (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id S))
    · have h₂ := (AffineSpace.reindex_comp (TypeCat.ofHom e) (TypeCat.ofHom e.symm) S).symm
      exact h₂.trans ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f S)
        (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id S))
  let h := AffineSpace.reindex e S ≫ PSpace.ofAffine S i
  have hw : h ≫ prod.fst = 𝔸(ι; S) ↘ S := by simp [h]
  have : IsOpenImmersion h := by unfold h; infer_instance
  refine ⟨⟨Option ι, inferInstance, h ≫ prod.snd, ?_⟩, inferInstance⟩
  rw [← hw, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  infer_instance

theorem exists_isClosedImmersion_affineSpace [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ 𝔸(σ; Y)),
      g ≫ 𝔸(σ; Y) ↘ Y = f ∧ IsClosedImmersion g := by
  let := f.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  obtain ⟨s, hs⟩ := this.out
  let g := AffineSpace.homOfVector f (fun i : s => i.val)
  have hg : g ≫ 𝔸(↥s; Y) ↘ Y = f := AffineSpace.homOfVector_over ..
  refine ⟨s, inferInstance, g, hg, IsClosedImmersion.of_surjective_of_isAffine g ?_⟩
  let A : Subalgebra Γ(Y, ⊤) Γ(X, ⊤) :=
    { g.appTop.hom.range with
      algebraMap_mem' := fun a =>
        ⟨(𝔸(↥s; Y) ↘ Y).appTop a,
          show g.appTop _ = f.appTop a by
            rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hg]⟩ }
  have : ⊤ ≤ A := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun a ha => ⟨AffineSpace.coord Y (⟨a, ha⟩ : s),
      AffineSpace.homOfVector_appTop_coord ..⟩
  exact fun _ => this trivial

theorem IsQuasiProjective.of_affine [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] : IsQuasiProjective f := by
  obtain ⟨_, _, g, hg, _⟩ := exists_isClosedImmersion_affineSpace f
  rw [← hg]
  exact .comp_isImmersion g _

theorem IsProjective.of_finite [IsAffine Y] [IsFinite f] : IsProjective f :=
  have := isAffine_of_isAffineHom f
  (isProjective_iff f).mpr ⟨.of_affine f, inferInstance⟩

end AlgebraicGeometry
end
end

/- Compactification -/
section
/-!
# Nagata compactification

Gluing compactifications reduces the theorem to the affine case by induction on quasi-compact opens.
-/

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations
namespace Nagata.Gluing

variable {X S : Scheme.{0}} [IsAffine S]

lemma hasCompactification_affine [IsAffine X] (f : X ⟶ S) [LocallyOfFiniteType f] : HasCompactification f := by
  have := IsQuasiProjective.of_affine f
  obtain ⟨ι,_,g,_⟩ := IsQuasiProjective.embedding (f := f)
  let p : S ⨯ PSpace ι ⟶ S := prod.fst
  have := sep p
  let i := prod.lift f g
  exact ⟨_,i.toImage, i.imageι ≫ p, inferInstance,inferInstance, by
    rw [Hom.toImage_imageι_assoc]; exact prod.lift_fst ..⟩

lemma hasCompactification [CompactSpace X] [X.IsSeparated] (f : X ⟶ S) [LocallyOfFiniteType f] :
    HasCompactification f := by
  have h : HasCompactification ((topIso X).hom ≫ f) := by
    refine compact_open_induction_on (P := fun U => HasCompactification (U.ι ≫ f))
      ⊤ isCompact_univ ?_ ?_
    · have : IsAffine ((⊥ : X.Opens) : Scheme) := isAffineOpen_bot _
      exact hasCompactification_affine _
    intro U hu V ih
    have : CompactSpace (U : Scheme) := isCompact_iff_compactSpace.mp hu
    have := sep (U ⊔ V.1).ι
    refine hasCompactification_cover (X.homOfLE (U := U) le_sup_left)
      (X.homOfLE (U := V.1) le_sup_right) ?_ _ ?_ (hasCompactification_affine _)
    · rintro ⟨x,hx|hx⟩
      · exact .inl ⟨⟨x,hx⟩, Subtype.ext (homOfLE_apply _ _)⟩
      exact .inr ⟨⟨x,hx⟩, Subtype.ext (homOfLE_apply _ _)⟩
    rwa [homOfLE_ι_assoc]
  obtain ⟨P,c,π,_,_,e⟩ := h
  exact ⟨_,(topIso X).inv ≫ c,π,inferInstance,inferInstance,
    by rw [Category.assoc,e,Iso.inv_hom_id_assoc]⟩

end Nagata.Gluing
end OAI.NumberTheory.Transcendence.PeriodRelations
end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EquivariantCompactification

variable {S X Z : Scheme.{0}}

/-- 用有限次拉回构造底概形上的幂，同时记录其泛性质和固有性。 -/
lemma properPower (s : Z ⟶ S) [IsProper s] (I : Type) [Finite I] :
    ∃ (P : Scheme.{0}) (p : P ⟶ S) (π : I → (P ⟶ Z)),
      IsProper p ∧ (∀ i, π i ≫ s = p) ∧
      (∀ {T : Scheme.{0}} (t : T ⟶ S) (v : I → (T ⟶ Z)), (∀ i, v i ≫ s = t) →
        ∃ a : T ⟶ P, a ≫ p = t ∧ ∀ i, a ≫ π i = v i) ∧
      (∀ {T : Scheme.{0}} (a b : T ⟶ P), a ≫ p = b ≫ p →
        (∀ i, a ≫ π i = b ≫ π i) → a = b) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨P,p,π,hp,w,L,E⟩ := ih
    refine ⟨P,p,π ∘ e.symm,hp,fun i => w _,?_,?_⟩
    · intro T t v hv
      obtain ⟨a,ha,he⟩ := L t (v ∘ e) (fun i => hv _)
      exact ⟨a,ha,fun i => by simpa using he (e.symm i)⟩
    · intro T a b h hab
      exact E a b h (fun i => by simpa using hab (e i))
  | h_empty =>
    refine ⟨S,𝟙 S,PEmpty.elim,inferInstance,fun i => PEmpty.elim i,?_,?_⟩
    · exact fun t _ _ => ⟨t,Category.comp_id _,fun i => PEmpty.elim i⟩
    · intro T a b h _
      simpa using h
  | h_option ih =>
    obtain ⟨P,p,π,hp,w,L,E⟩ := ih
    refine ⟨pullback p s,pullback.fst p s ≫ p,
      fun i => i.elim (pullback.snd p s) (fun k => pullback.fst p s ≫ π k),
      inferInstance,?_,?_,?_⟩
    · rintro (_|i)
      · exact pullback.condition.symm
      · exact (Category.assoc ..).trans (congrArg _ (w i))
    · intro T t v hv
      obtain ⟨a,ha,he⟩ := L t (fun i => v (some i)) (fun i => hv _)
      refine ⟨pullback.lift a (v none) (ha.trans (hv none).symm),?_,?_⟩
      · rw [pullback.lift_fst_assoc, ha]
      rintro (_|i)
      · exact pullback.lift_snd ..
      · exact (pullback.lift_fst_assoc ..).trans (he i)
    · intro T a b h hab
      refine pullback.hom_ext (E _ _ ?_ ?_) (hab none)
      · simpa only [Category.assoc] using h
      · intro i
        rw [Category.assoc, Category.assoc]
        exact hab (some i)

/-- 闭包的既约性来自稠密像，约化性来自概形论稠密性。 -/
lemma integralImage (f : X ⟶ Z) [IsIntegral X] [QuasiCompact f] :
    IsIntegral f.image := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  refine ⟨(irreducibleSpace_def _).mpr ?_,IsSchemeTheoreticallyDominant.isReduced f.toImage⟩
  have h := (IrreducibleSpace.isIrreducible_univ X).image f.toImage
    f.toImage.continuous.continuousOn
  rw [Set.image_univ] at h
  change IsIrreducible (Set.univ : Set f.image)
  rw [← f.toImage.denseRange.closure_eq]
  exact h.closure

end EquivariantCompactification

open EquivariantCompactification
open OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

theorem OMA.solution : type_of% @OMA.S_mo_224509.main := by
  intro G _ _ X sX _ _ _ _ ρ hρ
  have mulHom (g h : G) : (ρ (g*h)).hom = (ρ h).hom ≫ (ρ g).hom := by
    rw [map_mul]
    rfl
  have := compact sX
  have := sep sX
  obtain ⟨Z,i,s,hi,hs,his⟩ := hasCompactification sX
  obtain ⟨P,p,π,hp,w,L,E⟩ := properPower s G
  -- 每一坐标先作用再嵌入，单位元坐标给出原开浸入。
  obtain ⟨f,hf,hπ⟩ := L sX (fun g => (ρ g).hom ≫ i) (by
    intro g
    rw [Category.assoc,his,hρ])
  have : IsImmersion (f ≫ π 1) := by
    rw [hπ,map_one,show (1 : Aut X).hom = 𝟙 X from rfl,Category.id_comp]
    infer_instance
  have := IsImmersion.of_comp f (π 1)
  have : QuasiCompact (f ≫ p) := by rw [hf]; infer_instance
  have := QuasiCompact.of_comp f p
  let j := f.toImage
  let q := f.imageι ≫ p
  have jq : j ≫ q = sX := by rw [← Category.assoc, f.toImage_imageι, hf]
  -- 右平移坐标，利用概形论像的泛性质下降到闭包。
  have extend (g : G) : ∃ b : f.image ⟶ f.image,
      b ≫ q = q ∧ j ≫ b = (ρ g).hom ≫ j := by
    obtain ⟨a,ha,hap⟩ := L p (fun k => π (k * g)) (fun k => w _)
    have e : f ≫ a = (ρ g).hom ≫ f := by
      apply E
      · rw [Category.assoc,ha,Category.assoc,hf,hρ]
      intro k
      rw [Category.assoc,hap,Category.assoc,hπ,hπ,mulHom,Category.assoc]
    obtain ⟨b,hb⟩ := IsSchemeTheoreticallyDominant.exists_lift f.toImage
      (f.imageι ≫ a) ((ρ g).hom ≫ f.toImage) f.imageι (by
        rw [← Category.assoc, f.toImage_imageι, e, Category.assoc, f.toImage_imageι])
    refine ⟨b,?_,?_⟩
    · unfold q
      rw [← Category.assoc,hb,Category.assoc,ha]
    · unfold j
      rw [← cancel_mono f.imageι,Category.assoc,hb,← Category.assoc,
        f.toImage_imageι, e, Category.assoc, f.toImage_imageι]
  choose b hb he using extend
  have hq : IsProper q := by unfold q; infer_instance
  have b1 : b 1 = 𝟙 _ := by
    apply IsSchemeTheoreticallyDominant.ext q (by rw [hb,Category.id_comp]) j
    rw [he,map_one,show (1 : Aut X).hom = 𝟙 X from rfl,Category.id_comp,Category.comp_id]
  have bm (g h : G) : b (g*h) = b h ≫ b g := by
    apply IsSchemeTheoreticallyDominant.ext q (by rw [hb,Category.assoc,hb,hb]) j
    rw [he,mulHom,← Category.assoc j,he,Category.assoc,Category.assoc,he]
  let A (g : G) : Aut f.image :=
    { hom := b g
      inv := b g⁻¹
      hom_inv_id := by rw [← bm,inv_mul_cancel,b1]
      inv_hom_id := by rw [← bm,mul_inv_cancel,b1] }
  let act : G →* Aut f.image :=
    { toFun := A
      map_one' := Aut.ext b1
      map_mul' := fun g h => Aut.ext (bm g h) }
  exact ⟨f.image,q,act,j,integralImage f,hq,hb,inferInstance,
    f.toImage.denseRange,jq,fun g => (he g).symm⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
