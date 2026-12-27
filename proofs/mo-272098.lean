import OMAStatements.S_mo_272098
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.RingTheory.Morita.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Group.Equiv.Basic

/-! MathOverflow 272098. The two-by-two triangular matrix algebra has the same graded Hochschild ring as its minimal faithful projective-injective corner. The upper triangular Hochschild computation is classical (Redondo, Example 4.7(1)). -/

namespace HHCornerMatrix

variable (k : Type*) [Field k]

abbrev U := Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

def f : U k := ⟨Matrix.single 1 1 1, Matrix.blockTriangular_single (le_refl _) _⟩

def embed : k →ₗ[k] U k := (LinearMap.id : k →ₗ[k] k).smulRight (f k)

theorem embed_apply (x : k) : (embed k x).val = Matrix.single 1 1 x := by
  change x • Matrix.single 1 1 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

theorem embed_injective : Function.Injective (embed k) := by
  intro x y h
  have h' := congrArg (fun m : U k ↦ m.val 1 1) h
  simpa [embed_apply] using h'

theorem embed_one : embed k 1 = f k := by
  apply Subtype.ext
  exact embed_apply k 1

theorem embed_mul (x y : k) : embed k (x*y) = embed k x * embed k y := by
  apply Subtype.ext
  change (embed k (x*y)).val = (embed k x).val * (embed k y).val
  rw [embed_apply, embed_apply, embed_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

theorem sandwich (m : U k) : f k * m * f k = embed k (m.val 1 1) := by
  apply Subtype.ext
  change Matrix.single 1 1 1 * m.val * Matrix.single 1 1 1 = _
  rw [embed_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

theorem corner_range :
    Set.range (embed k) = Set.range (fun m : U k ↦ f k * m * f k) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨embed k x, ?_⟩
    simp [sandwich, embed_apply]
  · rintro ⟨m,rfl⟩
    exact ⟨m.val 1 1, (sandwich k m).symm⟩

theorem central_idempotent (e : U k) (he : e * e = e) (hc : ∀ x, e*x = x*e) :
    e = 0 ∨ e = 1 := by
  let a : U k := ⟨Matrix.single 0 1 1,
    Matrix.blockTriangular_single (by decide : (0 : Fin 2) ≤ 1) _⟩
  have h₁ := congrArg (fun x : U k ↦ x.val 0 1) (hc (f k))
  have h₂ := congrArg (fun x : U k ↦ x.val 0 1) (hc a)
  have h₃ := congrArg (fun x : U k ↦ x.val 0 0) he
  have hlo : e.val 1 0 = 0 := e.property (by decide : (0 : Fin 2) < 1)
  change (e.val * (f k).val) 0 1 = ((f k).val * e.val) 0 1 at h₁
  change (e.val * a.val) 0 1 = (a.val * e.val) 0 1 at h₂
  change (e.val * e.val) 0 0 = e.val 0 0 at h₃
  simp [f, Matrix.mul_apply, Matrix.single] at h₁
  simp [a, Matrix.mul_apply, Matrix.single] at h₂
  simp [Matrix.mul_apply, Fin.sum_univ_two, hlo] at h₃
  rcases (IsIdempotentElem.iff_eq_zero_or_one).mp h₃ with hz | ho
  · left
    apply Subtype.ext
    change e.val = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz,h₁,hlo,← h₂]
  · right
    apply Subtype.ext
    change e.val = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ho,h₁,hlo,← h₂]

end HHCornerMatrix

namespace HHMorita

open CategoryTheory

variable (k : Type) [Field k]

theorem vector_inner {V : Type} [AddCommGroup V] [Module k V] (f : V →ₗ[k] V) :
    ∃ g : V →ₗ[k] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨s.comp p, fun x ↦ ?_⟩
  have hr := LinearMap.congr_fun hp (f.rangeRestrict x)
  change p (f x) = f.rangeRestrict x at hr
  change f (s (p (f x))) = f x
  rw [hr]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

/-- Transport splitting of the image of an endomorphism from vector spaces. -/
theorem inner_of_morita {A : Type} [Ring A] [Algebra k A] (h : IsMoritaEquivalent k A k)
    (a : A) : ∃ b : A, a * b * a = a := by
  obtain ⟨⟨E⟩⟩ := h
  let F := E.eqv.functor
  let V := ModuleCat.of A A
  let u : V ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton A A a)
  obtain ⟨v, hv⟩ := vector_inner k (F.map u).hom
  let w : V ⟶ V := F.preimage (ModuleCat.ofHom v)
  have hw : F.map w = ModuleCat.ofHom v := F.map_preimage _
  have hcomp : u ≫ w ≫ u = u := by
    apply F.map_injective
    simp only [Functor.map_comp, hw]
    ext x
    exact hv x
  have he := congrArg (fun t : V ⟶ V ↦ t.hom (1 : A)) hcomp
  change (w.hom ((1 : A) * a)) * a = 1 * a at he
  simp only [one_mul] at he
  have heval : w.hom a = a * w.hom 1 := by
    simpa [smul_eq_mul] using w.hom.map_smul a (1 : A)
  exact ⟨w.hom 1, by rwa [heval] at he⟩

abbrev U := Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

def arrow : U k := ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (by decide : (0 : Fin 2) ≤ 1) _⟩

theorem no_morita : ¬ IsMoritaEquivalent k (U k) k := by
  intro h
  obtain ⟨b,hb⟩ := inner_of_morita k h (arrow k)
  have h₀ : b.val 1 0 = 0 := b.property (by decide : (0 : Fin 2) < 1)
  have h₁ := congrArg (fun x : U k ↦ x.val 0 1) hb
  change ((Matrix.single 0 1 (1:k) : Matrix (Fin 2) (Fin 2) k) * b.val * Matrix.single 0 1 (1:k) : Matrix (Fin 2) (Fin 2) k) 0 1 =
    (Matrix.single 0 1 (1:k) : Matrix (Fin 2) (Fin 2) k) 0 1 at h₁
  simp [Matrix.mul_apply, Matrix.single, h₀] at h₁

end HHMorita

namespace HHMinimal

abbrev LeftIdeal {A : Type} [Ring A] (f : A) := Submodule.span A ({f} : Set A)

def MinimalFaithfulPI {A : Type} [Ring A] (f : A) : Prop :=
  let P := LeftIdeal f
  FaithfulSMul A P ∧ Module.Projective A P ∧ Module.Injective A P ∧
    ∀ (M : ModuleCat.{0} A), FaithfulSMul A M →
      ∃ (i : P →ₗ[A] M) (p : M →ₗ[A] P), p.comp i = LinearMap.id

variable (k : Type) [Field k]

abbrev U := Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

def f : U k := ⟨Matrix.single 1 1 1, Matrix.blockTriangular_single (le_refl _) _⟩

abbrev P := ↥(LeftIdeal (f k))

variable {k}

private abbrev tl (s : U k) := s.val 0 0
private abbrev ar (s : U k) := s.val 0 1
private abbrev br (s : U k) := s.val 1 1

@[simp] private theorem lower (s : U k) : s.val 1 0 = 0 :=
  s.property (by decide : (0 : Fin 2) < 1)

private theorem extU {s t : U k} (h₁ : tl s = tl t) (h₂ : ar s = ar t)
    (h₃ : br s = br t) : s = t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃ | simp

private def mat (x y z : k) : U k :=
  ⟨!![x, y; 0, z], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert hij; decide)⟩

@[simp] private theorem tl_mat (x y z : k) : tl (mat x y z) = x := rfl
@[simp] private theorem ar_mat (x y z : k) : ar (mat x y z) = y := rfl
@[simp] private theorem br_mat (x y z : k) : br (mat x y z) = z := rfl

@[simp] private theorem tl_mul (s t : U k) : tl (s*t) = tl s * tl t := by
  change (s.val * t.val) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, tl]
@[simp] private theorem ar_mul (s t : U k) : ar (s*t) = tl s * ar t + ar s * br t := by
  change (s.val * t.val) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, tl, ar, br]
@[simp] private theorem br_mul (s t : U k) : br (s*t) = br s * br t := by
  change (s.val * t.val) 1 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, br]

@[simp] private theorem tl_f : tl (f k) = 0 := by simp [f, tl, Matrix.single]
@[simp] private theorem ar_f : ar (f k) = 0 := by simp [f, ar, Matrix.single]
@[simp] private theorem br_f : br (f k) = 1 := by simp [f, br, Matrix.single]

theorem f_idempotent : f k * f k = f k := by apply extU <;> simp

private theorem fix_col (p : P k) : (p : U k) * f k = p := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp p.property
  change s * f k = (p : U k) at hs
  rw [← hs, mul_assoc, f_idempotent]

@[simp] private theorem tl_col (p : P k) : tl (p : U k) = 0 := by
  simpa using (congrArg tl (fix_col p)).symm

private theorem extP {p q : P k} (h₁ : ar (p : U k) = ar (q : U k))
    (h₂ : br (p : U k) = br (q : U k)) : p = q :=
  Subtype.ext (extU (by simp) h₁ h₂)

private def column (x y : k) : P k :=
  ⟨mat 0 x y, Submodule.mem_span_singleton.mpr ⟨mat 0 x y, by
    change mat 0 x y * f k = _
    apply extU <;> simp⟩⟩

theorem projective : Module.Projective (U k) (P k) := by
  let gen : P k := ⟨f k, Submodule.mem_span_singleton_self _⟩
  apply Module.Projective.of_split (LeftIdeal (f k)).subtype
    (LinearMap.toSpanSingleton (U k) (P k) gen)
  exact LinearMap.ext fun p ↦ Subtype.ext (fix_col p)

theorem faithful : FaithfulSMul (U k) (P k) := by
  constructor
  intro s t h
  have h₁ := congrArg (fun p : P k ↦ ar (p : U k)) (h (column 1 0))
  have h₂ := congrArg (fun p : P k ↦ ar (p : U k)) (h (column 0 1))
  have h₃ := congrArg (fun p : P k ↦ br (p : U k)) (h (column 0 1))
  change ar (s * mat 0 1 0) = ar (t * mat 0 1 0) at h₁
  change ar (s * mat 0 0 1) = ar (t * mat 0 0 1) at h₂
  change br (s * mat 0 0 1) = br (t * mat 0 0 1) at h₃
  exact extU (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)

private abbrev vertex (k : Type) [Field k] := mat (1 : k) 0 0
private abbrev arrow (k : Type) [Field k] := mat (0 : k) 1 0

private theorem vertex_mul (s : U k) :
    vertex k * s = tl s • vertex k + ar s • arrow k := by
  apply extU
  · change tl (vertex k * s) = tl s * 1 + ar s * 0
    simp [vertex]
  · change ar (vertex k * s) = tl s * 0 + ar s * 1
    simp [vertex]
  · change br (vertex k * s) = tl s * 0 + ar s * 0
    simp [vertex]

private theorem arrow_mul (s : U k) : arrow k * s = br s • arrow k := by
  apply extU
  · change tl (arrow k * s) = br s * 0
    simp [arrow]
  · change ar (arrow k * s) = br s * 1
    simp [arrow]
  · change br (arrow k * s) = br s * 0
    simp [arrow]

/-- A field-linear functional yields a module map to the last column by
evaluating it on the actions of the two first-row matrix units. -/
private def fromFunctional {X : Type} [AddCommGroup X] [Module (U k) X]
    [Module k X] [IsScalarTower k (U k) X] (l : X →ₗ[k] k) : X →ₗ[U k] P k where
  toFun x := column (l (vertex k • x)) (l (arrow k • x))
  map_add' x y := by
    apply extP
    all_goals change l (_ • (x + y)) = l (_ • x) + l (_ • y)
    all_goals simp [smul_add]
  map_smul' s x := by
    apply extP
    · change l (vertex k • s • x) = ar (s * mat 0 _ _)
      rw [← mul_smul, vertex_mul, add_smul, smul_assoc, smul_assoc]
      simp
    · change l (arrow k • s • x) = br (s * mat 0 _ _)
      rw [← mul_smul, arrow_mul, smul_assoc]
      simp

private def entry : U k →ₗ[k] k where
  toFun := ar
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective : Module.Injective (U k) (P k) := by
  constructor
  intro X Y _ _ _ _ i hi g
  let := Module.restrictScalars k (U k) X
  let := Module.restrictScalars k (U k) Y
  let := IsScalarTower.restrictScalars k (U k) X
  let := IsScalarTower.restrictScalars k (U k) Y
  let l := (entry (k := k)).comp (((LeftIdeal (f k)).subtype.comp g).restrictScalars k)
  obtain ⟨w, hw⟩ := LinearMap.dualMap_surjective_of_injective
    (f := i.restrictScalars k) hi l
  have hw' (x : X) : w (i x) = ar (g x : U k) := DFunLike.congr_fun hw x
  refine ⟨fromFunctional w, fun x ↦ extP ?_ ?_⟩
  · change w (vertex k • i x) = _
    rw [← i.map_smul, hw', g.map_smul]
    change ar (vertex k * (g x : U k)) = _
    simp [vertex]
  · change w (arrow k • i x) = _
    rw [← i.map_smul, hw', g.map_smul]
    change ar (arrow k * (g x : U k)) = _
    simp [arrow]

theorem minimalFaithfulPI (k : Type) [Field k] : MinimalFaithfulPI (f k) := by
  refine ⟨faithful, projective, injective, ?_⟩
  intro M hM
  let := Module.restrictScalars k (U k) M
  let := IsScalarTower.restrictScalars k (U k) M
  have h : ∃ m : M, arrow k • m ≠ 0 := by
    by_contra! h
    have he : arrow k = 0 := hM.eq_of_smul_eq_smul fun m ↦ by simp [h]
    have := congrArg ar he
    exact one_ne_zero (this : (1 : k) = 0)
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hm
  let i := (LinearMap.toSpanSingleton (U k) M m).comp (LeftIdeal (f k)).subtype
  refine ⟨i, fromFunctional l, LinearMap.ext fun p ↦ extP ?_ ?_⟩
  · change l (vertex k • (p : U k) • m) = ar (p : U k)
    rw [← mul_smul, vertex_mul, tl_col, zero_smul, zero_add, smul_assoc, map_smul, hl]
    simp
  · change l (arrow k • (p : U k) • m) = br (p : U k)
    rw [← mul_smul, arrow_mul, smul_assoc, map_smul, hl]
    simp

end HHMinimal

namespace HHUpperTriangular

open scoped TensorProduct
open MulOpposite

variable (k : Type*) [Field k]

/-- The actual upper triangular matrix algebra over the field. -/
abbrev A := Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
abbrev E := A k ⊗[k] (A k)ᵐᵒᵖ

-- Use the semiring underlying the enveloping ring also for its submodules.
scoped instance : Semiring (E k) := (inferInstance : Ring (E k)).toSemiring

scoped instance : Module (E k) (A k) := instModuleTensorProductMop k (A k)

scoped instance : IsScalarTower k (E k) (A k) where
  smul_assoc c z x := by
    change TensorProduct.Algebra.moduleAux _ _ = _ • TensorProduct.Algebra.moduleAux _ _
    simp

scoped instance (S : Submodule (E k) (A k)) : AddCommGroup S := Submodule.addCommGroup S

variable {k}

abbrev tl (x : A k) := x.val 0 0
abbrev ar (x : A k) := x.val 0 1
abbrev br (x : A k) := x.val 1 1

@[simp] theorem lower_zero (x : A k) : x.val 1 0 = 0 := x.property (by decide : (0 : Fin 2) < 1)

theorem matrix_ext {x y : A k} (h₁ : tl x = tl y) (hu : ar x = ar y)
    (h₂ : br x = br y) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact hu | exact h₂ | simp

def mat (a z b : k) : A k :=
  ⟨!![a, z; 0, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (False.elim (by revert hij; decide))⟩

@[simp] theorem tl_mat (a z b : k) : tl (mat a z b) = a := rfl
@[simp] theorem ar_mat (a z b : k) : ar (mat a z b) = z := rfl
@[simp] theorem br_mat (a z b : k) : br (mat a z b) = b := rfl

@[simp] theorem tl_mul (x y : A k) : tl (x*y) = tl x * tl y := by
  change (x.val * y.val) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, tl]

@[simp] theorem ar_mul (x y : A k) : ar (x*y) = tl x * ar y + ar x * br y := by
  change (x.val * y.val) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, tl, ar, br]

@[simp] theorem br_mul (x y : A k) : br (x*y) = br x * br y := by
  change (x.val * y.val) 1 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, br]

theorem tensor_action (a : A k) (b : (A k)ᵐᵒᵖ) (x : A k) :
    (a ⊗ₜ[k] b) • x = a * x * b.unop :=
  AlgHom.mulLeftRight_apply k (A k) a b x

/-- Evaluation at a diagonal vertex as a `k`-algebra map. -/
def vertex₁ : A k →ₐ[k] k where
  toFun := tl
  map_one' := rfl
  map_mul' := tl_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := by simp [tl, Algebra.algebraMap_eq_smul_one]

def vertex₂ : A k →ₐ[k] k where
  toFun := br
  map_one' := rfl
  map_mul' := br_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := by simp [br, Algebra.algebraMap_eq_smul_one]

/-- The kernel of either diagonal character is a sub-bimodule. -/
def vertexKer (v : A k →ₐ[k] k) : Submodule (E k) (A k) where
  carrier := {x | v x = 0}
  zero_mem' := map_zero v
  add_mem' {x y} hx hy := by
    change v x = 0 at hx
    change v y = 0 at hy
    change v (x + y) = 0
    rw [map_add, hx, hy, zero_add]
  smul_mem' z x hx := by
    change v x = 0 at hx
    change v (z • x) = 0
    induction z using TensorProduct.induction_on with
    | zero => exact (congrArg v (zero_smul (E k) x)).trans (map_zero v)
    | tmul a b => simp [tensor_action, hx]
    | add a b ha hb => simp [add_smul, ha, hb]

variable (k)

/-- Top row, last column, and their common arrow line. -/
abbrev row := vertexKer (vertex₂ (k := k))
abbrev col := vertexKer (vertex₁ (k := k))
abbrev arrow := row k ⊓ col k
abbrev P₀ := row k × col k
abbrev P₁ := ↥(arrow k)

/-- The sign is chosen so that applying Hom gives `(a,b) ↦ b - a`. -/
def boundary : P₁ k →ₗ[E k] P₀ k :=
  (-(Submodule.inclusion (inf_le_left : arrow k ≤ row k) : P₁ k →ₗ[E k] row k)).prod
    (Submodule.inclusion (inf_le_right : arrow k ≤ col k))

def augment : P₀ k →ₗ[E k] A k := (row k).subtype.coprod (col k).subtype

theorem boundary_injective : Function.Injective (boundary k) := by
  intro x y h
  exact Subtype.ext (congrArg (fun w : P₀ k ↦ (w.2 : A k)) h)

theorem range_boundary : LinearMap.range (boundary k) = LinearMap.ker (augment k) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    change -(z : A k) + z = 0
    exact neg_add_cancel _
  · intro h
    change (w.1 : A k) + (w.2 : A k) = 0 at h
    have he := eq_neg_of_add_eq_zero_left h
    have hr : (w.2 : A k) ∈ row k := by
      have := w.1.property
      rw [he] at this
      exact (Submodule.neg_mem_iff (row k)).mp this
    refine ⟨⟨w.2, hr, w.2.property⟩, Prod.ext (Subtype.ext he.symm) rfl⟩

/-- A splitting of the augmentation on underlying vector spaces. -/
def sectionₖ : A k →ₗ[k] P₀ k where
  toFun x := (⟨mat (tl x) (ar x) 0, rfl⟩, ⟨mat 0 0 (br x), rfl⟩)
  map_add' _ _ := Prod.ext (Subtype.ext (matrix_ext rfl rfl (zero_add _).symm))
    (Subtype.ext (matrix_ext (zero_add _).symm (zero_add _).symm rfl))
  map_smul' c x := by
    apply Prod.ext <;> apply Subtype.ext <;> apply matrix_ext <;>
      first | rfl | exact (mul_zero _).symm

theorem augment_section (x : A k) : augment k (sectionₖ k x) = x := by
  apply matrix_ext
  · exact add_zero _
  · exact add_zero _
  · exact zero_add _

theorem augment_surjective : Function.Surjective (augment k) :=
  fun x ↦ ⟨sectionₖ k x, augment_section k x⟩

def p : row k := ⟨mat 1 0 0, rfl⟩
def q : col k := ⟨mat 0 0 1, rfl⟩
def u : P₁ k := ⟨mat 0 1 0, rfl, rfl⟩

variable {k}

@[simp] theorem tl_smul (c : k) (x : A k) : tl (c • x) = c * tl x := rfl
@[simp] theorem ar_smul (c : k) (x : A k) : ar (c • x) = c * ar x := rfl
@[simp] theorem br_smul (c : k) (x : A k) : br (c • x) = c * br x := rfl

@[simp] theorem br_row (x : row k) : br (x : A k) = 0 := x.property
@[simp] theorem tl_col (x : col k) : tl (x : A k) = 0 := x.property
@[simp] theorem br_arrow (x : P₁ k) : br (x : A k) = 0 := x.property.1
@[simp] theorem tl_arrow (x : P₁ k) : tl (x : A k) = 0 := x.property.2

theorem mul_row (a : A k) (x : row k) : a * (x : A k) = tl a • (x : A k) := by
  apply matrix_ext <;> simp

theorem col_mul (x : col k) (b : A k) : (x : A k) * b = br b • (x : A k) := by
  apply matrix_ext <;> simp [mul_comm]

private def extendAction {S : Submodule (E k) (A k)} (f : S →+ E k)
    (h : ∀ (a : A k) (b : (A k)ᵐᵒᵖ) (x : S),
      f ((a ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) * f x) : S →ₗ[E k] E k where
  __ := f
  map_smul' z x := by
    change f (z • x) = z * f x
    induction z using TensorProduct.induction_on with
    | zero => simp only [zero_smul, map_zero, zero_mul]
    | tmul a b => exact h a b x
    | add z w hz hw => simp only [add_smul, map_add, hz, hw, add_mul]

variable (k)

/-- Split the top-row module off the free enveloping module using `x ↦ p ⊗ xᵒᵖ`. -/
def rowSection : row k →ₗ[E k] E k := extendAction
  { toFun x := (p k : A k) ⊗ₜ[k] op (x : A k)
    map_zero' := TensorProduct.tmul_zero _ _
    map_add' x y := TensorProduct.tmul_add (R := k) (p k : A k) (op (x : A k)) (op (y : A k)) } (by
    intro a b x
    change (p k : A k) ⊗ₜ[k] op ((a ⊗ₜ[k] b) • (x : A k)) =
      (a ⊗ₜ[k] b) * ((p k : A k) ⊗ₜ[k] op (x : A k))
    rw [tensor_action, mul_row, smul_mul_assoc, op_smul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_row, TensorProduct.smul_tmul]
    rfl)

/-- Split the last-column module off the free enveloping module using `x ↦ x ⊗ qᵒᵖ`. -/
def colSection : col k →ₗ[E k] E k := extendAction
  { toFun x := (x : A k) ⊗ₜ[k] op (q k : A k)
    map_zero' := TensorProduct.zero_tmul _ _
    map_add' x y := TensorProduct.add_tmul _ _ _ } (by
    intro a b x
    change ((a ⊗ₜ[k] b) • (x : A k)) ⊗ₜ[k] op (q k : A k) =
      (a ⊗ₜ[k] b) * ((x : A k) ⊗ₜ[k] op (q k : A k))
    rw [tensor_action, mul_assoc, col_mul, mul_smul_comm, TensorProduct.smul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    change _ = (a * (x : A k)) ⊗ₜ[k] op ((q k : A k) * b.unop)
    rw [col_mul, op_smul])

/-- The arrow summand splits off the free module at `p ⊗ qᵒᵖ`. -/
def arrowSection : P₁ k →ₗ[E k] E k := extendAction
  { toFun x := (ar (x : A k) • (p k : A k)) ⊗ₜ[k] op (q k : A k)
    map_zero' := by change ((0 : k) • _) ⊗ₜ[k] _ = _; rw [zero_smul, TensorProduct.zero_tmul]
    map_add' x y := by
      change ((ar (x : A k) + ar (y : A k)) • _) ⊗ₜ[k] _ = _
      rw [add_smul, TensorProduct.add_tmul] } (by
    intro a b x
    change (ar ((a ⊗ₜ[k] b) • (x : A k)) • (p k : A k)) ⊗ₜ[k] op (q k : A k) =
      (a ⊗ₜ[k] b) * ((ar (x : A k) • (p k : A k)) ⊗ₜ[k] op (q k : A k))
    rw [tensor_action, Algebra.TensorProduct.tmul_mul_tmul]
    change _ = (a * (ar (x : A k) • (p k : A k))) ⊗ₜ[k] op ((q k : A k) * b.unop)
    simp only [ar_mul, tl_mul, tl_arrow, br_arrow, zero_mul, mul_zero, add_zero, zero_add,
      mul_smul_comm, mul_row, col_mul, op_smul, ← TensorProduct.smul_tmul, smul_smul]
    rw [show tl a * ar (x : A k) * br b.unop = br b.unop * (ar (x : A k) * tl a) by ring])

private theorem row_split (x : row k) : rowSection k x • p k = x := by
  apply Subtype.ext
  change ((p k : A k) ⊗ₜ[k] op (x : A k)) • (p k : A k) = _
  rw [tensor_action]
  apply matrix_ext <;> simp [p, br_row]

private theorem col_split (x : col k) : colSection k x • q k = x := by
  apply Subtype.ext
  change ((x : A k) ⊗ₜ[k] op (q k : A k)) • (q k : A k) = _
  rw [tensor_action]
  apply matrix_ext <;> simp [q, tl_col]

private theorem arrow_split (x : P₁ k) : arrowSection k x • u k = x := by
  apply Subtype.ext
  change ((ar (x : A k) • (p k : A k)) ⊗ₜ[k] op (q k : A k)) • (u k : A k) = _
  rw [tensor_action]
  apply matrix_ext <;> simp [p, q, u]

private theorem projective_of_section {S : Submodule (E k) (A k)} (g : S)
    (s : S →ₗ[E k] E k) (hs : ∀ x, s x • g = x) : Module.Projective (E k) S :=
  Module.Projective.of_split s (LinearMap.toSpanSingleton (E k) S g) (LinearMap.ext hs)

theorem row_projective : Module.Projective (E k) (row k) :=
  projective_of_section k (p k) _ (row_split k)

theorem col_projective : Module.Projective (E k) (col k) :=
  projective_of_section k (q k) _ (col_split k)

theorem arrow_projective : Module.Projective (E k) (P₁ k) :=
  projective_of_section k (u k) _ (arrow_split k)

theorem vertex_projective : Module.Projective (E k) (P₀ k) := by
  let _ := row_projective k
  let _ := col_projective k
  infer_instance

/-- A cyclic summand has one-dimensional Hom into the diagonal if the corner
cut out by its generator is the line spanned by the same matrix unit. -/
private def cornerHom {S : Submodule (E k) (A k)} (g : S) (s : S →ₗ[E k] E k)
    (hs : ∀ x, s x • g = x) (v : A k →ₗ[k] k) (hg : v g = 1)
    (z : E k) (hz : ∀ y : A k, z • y = v y • (g : A k)) :
    k ≃ₗ[k] (S →ₗ[E k] A k) where
  toFun c := c • S.subtype
  invFun f := v (f g)
  left_inv c := by change v (c • (g : A k)) = c; simp [hg]
  right_inv f := by
    have hzg : z • g = g := Subtype.ext (by simpa [hg] using hz (g : A k))
    have hfg : v (f g) • (g : A k) = f g :=
      (hz (f g)).symm.trans ((f.map_smul z g).symm.trans (congrArg f hzg))
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ : ∃ w : E k, w • g = x := ⟨s x, hs x⟩
    change v (f g) • (w • (g : A k)) = f (w • g)
    rw [smul_comm (v (f g)) w, hfg, map_smul]
  map_add' c d := add_smul c d S.subtype
  map_smul' c d := mul_smul c d S.subtype

private def rowHom : k ≃ₗ[k] (row k →ₗ[E k] A k) :=
  cornerHom k (p k) _ (row_split k) vertex₁.toLinearMap rfl
    ((p k : A k) ⊗ₜ[k] op (p k : A k)) (fun y ↦ by
      rw [tensor_action]
      change (p k : A k) * y * (p k : A k) = tl y • (p k : A k)
      apply matrix_ext <;> simp [p])

private def colHom : k ≃ₗ[k] (col k →ₗ[E k] A k) :=
  cornerHom k (q k) _ (col_split k) vertex₂.toLinearMap rfl
    ((q k : A k) ⊗ₜ[k] op (q k : A k)) (fun y ↦ by
      rw [tensor_action]
      change (q k : A k) * y * (q k : A k) = br y • (q k : A k)
      apply matrix_ext <;> simp [q])

/-- All bimodule maps out of the vertex term, parametrized by their two scalars. -/
def hom₀ : (k × k) ≃ₗ[k] (P₀ k →ₗ[E k] A k) :=
  ((rowHom k).prodCongr (colHom k)).trans (LinearMap.coprodEquiv k)

/-- All bimodule maps out of the arrow term, parametrized by the arrow coefficient. -/
def hom₁ : k ≃ₗ[k] (P₁ k →ₗ[E k] A k) :=
  cornerHom k (u k) _ (arrow_split k) ⟨⟨ar, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ rfl
    ((p k : A k) ⊗ₜ[k] op (q k : A k)) (fun y ↦ by
      rw [tensor_action]
      change (p k : A k) * y * (q k : A k) = ar y • (u k : A k)
      apply matrix_ext <;> simp [p, q, u])

def delta : (k × k) →ₗ[k] k := LinearMap.snd k k k - LinearMap.fst k k k

/-- Precomposition by the bimodule boundary induces precisely `(a,b) ↦ b-a`. -/
theorem hom_boundary (ab : k × k) :
    (hom₀ k ab).comp (boundary k) = hom₁ k (delta k ab) := by
  apply LinearMap.ext
  intro x
  change ab.1 • (-(x : A k)) + ab.2 • (x : A k) = (ab.2 - ab.1) • (x : A k)
  rw [smul_neg, sub_smul, sub_eq_add_neg, add_comm]

theorem delta_apply (a b : k) : delta k (a,b) = b - a := rfl

/-- The kernel in degree zero is the diagonal copy of the field. -/
theorem ker_delta : LinearMap.ker (delta k) =
    LinearMap.range ((LinearMap.id : k →ₗ[k] k).prod LinearMap.id) := by
  ext ⟨a,b⟩
  change b - a = 0 ↔ ∃ c : k, (c,c) = (a,b)
  constructor
  · intro h
    exact ⟨a, Prod.ext rfl (sub_eq_zero.mp h).symm⟩
  · rintro ⟨c, h⟩
    exact sub_eq_zero.mpr ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))

theorem delta_surjective : Function.Surjective (delta k) :=
  fun c ↦ ⟨(0,c), sub_zero c⟩

theorem hom_boundary_surjective :
    Function.Surjective (fun f : P₀ k →ₗ[E k] A k ↦ f.comp (boundary k)) := by
  intro g
  obtain ⟨c, rfl⟩ := (hom₁ k).surjective g
  obtain ⟨ab, rfl⟩ := delta_surjective k c
  exact ⟨hom₀ k ab, hom_boundary k ab⟩

open CategoryTheory CategoryTheory.Abelian

abbrev diagonal := ModuleCat.of (E k) (A k)

/-- The augmented projective presentation as a short complex of bimodules. -/
abbrev resolution : ShortComplex (ModuleCat (E k)) :=
  ModuleCat.shortComplexOfCompEqZero (boundary k) (augment k)
    (LinearMap.ext fun x ↦ neg_add_cancel (x : A k))

theorem resolution_shortExact : (resolution k).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_iff.mpr (range_boundary k).symm)
    (boundary_injective k) (augment_surjective k)

universe w

/-- Positive Hochschild cohomology of the actual upper triangular matrix algebra vanishes. -/
theorem positiveHH [HasExt.{w} (ModuleCat (E k))] (n : ℕ) :
    Subsingleton (Ext.{w} (diagonal k) (diagonal k) (n + 1)) := by
  let S := resolution k
  have hs : S.ShortExact := resolution_shortExact k
  have : Projective S.X₁ := (IsProjective.iff_projective (R := E k) (P₁ k)).mp (arrow_projective k)
  have : Projective S.X₂ := (IsProjective.iff_projective (R := E k) (P₀ k)).mp (vertex_projective k)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs (diagonal k) x
    (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
  rw [← hy]
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    obtain ⟨g, hg⟩ := hom_boundary_surjective k f.hom
    have hf : S.f ≫ ModuleCat.ofHom g = f := ModuleCat.hom_ext hg
    rw [← hf, ← Ext.mk₀_comp_mk₀]
    exact hs.extClass_comp_assoc _
  | succ n => rw [Ext.eq_zero_of_projective y, Ext.comp_zero]

end HHUpperTriangular

namespace HHVanishing

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
open OMA.S_mo_272098

section Field

variable (k : Type) [Field k]

local instance : Module (k ⊗[k] kᵐᵒᵖ) k := instModuleTensorProductMop k k
local instance : HasExt.{0} (ModuleCat.{0} (k ⊗[k] kᵐᵒᵖ)) := hasExt_of_enoughProjectives _

/-- Evaluation at 1 identifies the free enveloping module with the diagonal field. -/
theorem field_diagonal_projective : Projective (diagonal k k) := by
  let ev := LinearMap.toSpanSingleton (k ⊗[k] kᵐᵒᵖ) k (1 : k)
  have he (z : k ⊗[k] kᵐᵒᵖ) : ((TensorProduct.lid k kᵐᵒᵖ) z).unop = ev z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change _ = (AlgHom.mulLeftRight k k (a ⊗ₜ[k] b)) 1
      rw [AlgHom.mulLeftRight_apply, TensorProduct.lid_tmul, mul_one]
      rfl
    | add x y hx hy => simp [hx, hy]
  have bij : Function.Bijective ev := by
    constructor
    · intro x y h
      apply (TensorProduct.lid k kᵐᵒᵖ).injective
      exact MulOpposite.unop_injective ((he x).trans (h.trans (he y).symm))
    · intro x
      refine ⟨1 ⊗ₜ[k] MulOpposite.op x, ?_⟩
      rw [← he, TensorProduct.lid_tmul, one_smul]
      rfl
  apply (IsProjective.iff_projective k).mp
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective ev bij)

theorem field_hh_succ (n : ℕ) : Subsingleton (HH k k (n + 1)) := by
  have := field_diagonal_projective k
  exact Ext.subsingleton_of_projective (diagonal k k) (diagonal k k) n

end Field

end HHVanishing

namespace HHZero
open OMA.S_mo_272098
open CategoryTheory CategoryTheory.Abelian MulOpposite
open scoped TensorProduct ModuleCat.Algebra

variable (k A : Type) [Field k] [Ring A] [Algebra k A]
local instance : HasExt.{0} (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) := hasExt_of_enoughProjectives.{0} _
local instance : Module (A ⊗[k] Aᵐᵒᵖ) A := instModuleTensorProductMop k A

abbrev D := diagonal k A
abbrev sc (c : k) : D k A ⟶ D k A := c • 𝟙 _

theorem sc_apply (c : k) (x : A) : (sc k A c).hom x = algebraMap k A c * x := by
  change (algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) • x = _
  rw [Algebra.TensorProduct.algebraMap_apply]
  exact (AlgHom.mulLeftRight_apply k A _ _ _).trans (mul_one _)

theorem end_formula (g : D k A ⟶ D k A) (x : A) :
    g.hom x = x * (g.hom (1:A) : A) ∧ g.hom x = (g.hom (1:A) : A) * x := by
  have act (u v y : A) : (u ⊗ₜ[k] op v) • y = u * y * v :=
    AlgHom.mulLeftRight_apply k A u (op v) y
  have l := g.hom.map_smul (x ⊗ₜ[k] op (1:A)) (1:A)
  have r := g.hom.map_smul ((1:A) ⊗ₜ[k] op x) (1:A)
  change g.hom ((x ⊗ₜ[k] op (1:A)) • (1:A)) = (x ⊗ₜ[k] op (1:A)) • (g.hom 1 : A) at l
  change g.hom (((1:A) ⊗ₜ[k] op x) • (1:A)) = ((1:A) ⊗ₜ[k] op x) • (g.hom 1 : A) at r
  simpa only [act, one_mul, mul_one] using And.intro l r

abbrev CenterScalar := ∀ z : A, (∀ x : A, z * x = x * z) → ∃ c : k, algebraMap k A c = z

noncomputable def scalarClass : k →+ HH k A 0 where
  toFun c := Ext.mk₀ (sc k A c)
  map_zero' := by simp [sc]
  map_add' a b := by simp [sc,add_smul,Ext.mk₀_add]

theorem scalar_bij [Nontrivial A] (h : CenterScalar k A) :
    Function.Bijective (scalarClass k A) := by
  constructor
  · intro a b hab
    have hg := (Ext.mk₀_bijective (D k A) (D k A)).injective hab
    have hx := congrArg (fun g : D k A ⟶ D k A ↦ g.hom (1:A)) hg
    change (sc k A a).hom 1 = (sc k A b).hom 1 at hx
    apply (algebraMap k A).injective
    have ha := (sc_apply k A a (1:A)).trans (mul_one _)
    have hb := (sc_apply k A b (1:A)).trans (mul_one _)
    exact ha.symm.trans (hx.trans hb)
  · intro x
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective (D k A) (D k A)).surjective x
    obtain ⟨c,hc⟩ := h (g.hom 1) (fun a ↦ (end_formula k A g a).2.symm.trans (end_formula k A g a).1)
    refine ⟨c, congrArg Ext.mk₀ ?_⟩
    ext y
    rw [sc_apply, hc]
    exact (end_formula k A g y).2.symm

theorem scalar_one : scalarClass k A 1 = hhUnit k A := by simp [scalarClass,sc,hhUnit]

theorem scalar_cup (a b : k) :
    cup k A (scalarClass k A a) (scalarClass k A b) = scalarClass k A (a*b) := by
  change (Ext.mk₀ (sc k A a)).comp (Ext.mk₀ (sc k A b)) _ = Ext.mk₀ (sc k A (a*b))
  rw [Ext.mk₀_comp_mk₀]
  apply congrArg Ext.mk₀
  ext x
  change (sc k A b).hom ((sc k A a).hom x) = (sc k A (a*b)).hom x
  rw [sc_apply,sc_apply,sc_apply,← mul_assoc,← map_mul,mul_comm b a]


theorem same_of_scalar (B : Type) [Ring B] [Algebra k B] [Nontrivial A] [Nontrivial B]
    (hA : CenterScalar k A) (hB : CenterScalar k B)
    (vA : ∀ n : ℕ, 0 < n → Subsingleton (HH k A n))
    (vB : ∀ n : ℕ, 0 < n → Subsingleton (HH k B n)) : SameHH k A B := by
  classical
  let a := AddEquiv.ofBijective (scalarClass k A) (scalar_bij k A hA)
  let b := AddEquiv.ofBijective (scalarClass k B) (scalar_bij k B hB)
  let e : (n : ℕ) → HH k A n ≃+ HH k B n
    | 0 => a.symm.trans b
    | n+1 => by
      letI := vA (n+1) (by omega)
      letI := vB (n+1) (by omega)
      letI := uniqueOfSubsingleton (0 : HH k A (n+1))
      letI := uniqueOfSubsingleton (0 : HH k B (n+1))
      exact AddEquiv.ofUnique
  have ec (r : k) : e 0 (scalarClass k A r) = scalarClass k B r := by
    change b (a.symm (a r)) = b r
    rw [a.symm_apply_apply]
  refine ⟨e, ?_, ?_⟩
  · rw [← scalar_one k A, ← scalar_one k B]
    exact ec 1
  · intro m n x y
    by_cases hmn : 0 < m+n
    · exact (vB _ hmn).elim _ _
    · obtain rfl : m = 0 := by omega
      obtain rfl : n = 0 := by omega
      obtain ⟨r,rfl⟩ := (scalar_bij k A hA).surjective x
      obtain ⟨s,rfl⟩ := (scalar_bij k A hA).surjective y
      rw [ec r, ec s]
      exact (congrArg (e 0) (scalar_cup k A r s)).trans
        ((ec (r*s)).trans (scalar_cup k B r s).symm)

theorem upper_center : CenterScalar k (HHCornerMatrix.U k) := by
  intro z hz
  let a : HHCornerMatrix.U k := ⟨Matrix.single 0 1 1,
    Matrix.blockTriangular_single (by decide : (0 : Fin 2) ≤ 1) _⟩
  have h₁ := congrArg (fun x : HHCornerMatrix.U k ↦ x.val 0 1) (hz (HHCornerMatrix.f k))
  have h₂ := congrArg (fun x : HHCornerMatrix.U k ↦ x.val 0 1) (hz a)
  change (z.val * (HHCornerMatrix.f k).val) 0 1 = ((HHCornerMatrix.f k).val * z.val) 0 1 at h₁
  change (z.val * a.val) 0 1 = (a.val * z.val) 0 1 at h₂
  simp [HHCornerMatrix.f, Matrix.mul_apply, Matrix.single] at h₁
  simp [a,Matrix.mul_apply, Matrix.single] at h₂
  have h₀ : z.val 1 0 = 0 := z.property (by decide : (0 : Fin 2) < 1)
  refine ⟨z.val 0 0, Subtype.ext ?_⟩
  change algebraMap k (Matrix (Fin 2) (Fin 2) k) (z.val 0 0) = z.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal,Matrix.diagonal,h₁,h₀,← h₂]

end HHZero

open OMA.S_mo_272098

namespace HHCornerProof

/-- The upper triangular matrix witness works over an arbitrary field. -/
theorem over_field (k : Type) [Field k] :
    let U := HHCornerMatrix.U k
    let f := HHCornerMatrix.f k
    Connected U ∧ Connected k ∧ f*f = f ∧ MinimalFaithfulPI f ∧
      IsCorner k U k f ∧ ¬ IsMoritaEquivalent k U k ∧ SameHH k U k := by
  dsimp only
  refine ⟨⟨inferInstance, HHCornerMatrix.central_idempotent k⟩,
    ⟨inferInstance, fun e he _ ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he⟩,
    HHMinimal.f_idempotent (k := k), HHMinimal.minimalFaithfulPI k, ?_, HHMorita.no_morita k, ?_⟩
  · exact ⟨HHCornerMatrix.embed k, HHCornerMatrix.embed_injective k, HHCornerMatrix.embed_one k,
      HHCornerMatrix.embed_mul k, HHCornerMatrix.corner_range k⟩
  · apply HHZero.same_of_scalar k (HHCornerMatrix.U k) k (HHZero.upper_center k)
      (fun z _ ↦ ⟨z,rfl⟩)
    · rintro (_ | n) h
      · exact (Nat.lt_irrefl _ h).elim
      · let := CategoryTheory.hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (HHUpperTriangular.E k))
        exact HHUpperTriangular.positiveHH k n
    · rintro (_ | n) h
      · exact (Nat.lt_irrefl _ h).elim
      · exact HHVanishing.field_hh_succ k n

end HHCornerProof

theorem OMA.solution : type_of% @OMA.S_mo_272098.main := by
  exact ⟨ℚ, inferInstance, HHCornerMatrix.U ℚ, inferInstance, inferInstance, ℚ,
    inferInstance, inferInstance, HHCornerMatrix.f ℚ, HHCornerProof.over_field ℚ⟩
