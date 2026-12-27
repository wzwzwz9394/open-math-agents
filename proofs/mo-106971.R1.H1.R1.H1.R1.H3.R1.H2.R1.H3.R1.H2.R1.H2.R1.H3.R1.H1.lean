import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory Opposite Simplicial
open scoped BigOperators

noncomputable section

namespace OMA.DiagonalRectangleExactness

private abbrev Rect := SimplexCategory × SimplexCategory × SimplexCategory
private abbrev diag (a : SimplexCategory) : Rect := (a, a, a)

private abbrev diagHom {a b : SimplexCategory} (f : a ⟶ b) : diag a ⟶ diag b :=
  (f, f, f)

private abbrev Presheaf := Rectᵒᵖ ⥤ Type

private abbrev Point (X : Presheaf) (n : ℕ) :=
  Σ _ : Unit, X.obj (op (diag ⦋n⦌))

private abbrev Chain (X : Presheaf) (n : ℕ) := Point X n →₀ ℤ

private def basis {X : Presheaf} {n : ℕ} (x : Point X n) : Chain X n :=
  Finsupp.single x 1

private theorem ext_basis {X : Presheaf} {n : ℕ}
    {M : Type} [AddCommGroup M] [Module ℤ M] {f g : Chain X n →ₗ[ℤ] M}
    (h : ∀ x, f (basis x) = g (basis x)) : f = g := by
  apply Finsupp.lhom_ext
  intro x a
  have e : Finsupp.single x a = a • (basis x : Chain X n) := by
    simp [basis, Finsupp.smul_single]
  rw [e, f.map_smul, g.map_smul, h]

private def pull {X : Presheaf} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Chain X n →ₗ[ℤ] Chain X m :=
  Finsupp.lmapDomain ℤ ℤ fun x => ⟨x.1, X.map (diagHom f).op x.2⟩

@[simp] private theorem pull_basis {X : Presheaf} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (x : Point X n) :
    pull f (basis x) = basis (X := X) ⟨x.1, X.map (diagHom f).op x.2⟩ := by
  simp [pull, basis]

private def simplicialChains (X : Presheaf) : SimplicialObject AddCommGrpCat where
  obj a := AddCommGrpCat.of (Chain X a.unop.len)
  map f := AddCommGrpCat.ofHom (pull (X := X) f.unop).toAddMonoidHom
  map_id a := by
    have h : pull (X := X) (𝟙 a.unop) = LinearMap.id := by
      apply ext_basis
      intro x
      rw [pull_basis]
      change basis (X := X) ⟨x.1, X.map (𝟙 (op (diag a.unop))) x.2⟩ =
        LinearMap.id (basis x)
      rw [X.map_id] <;> rfl
    exact congrArg (fun k : Chain X a.unop.len →ₗ[ℤ] _ =>
      AddCommGrpCat.ofHom k.toAddMonoidHom) h
  map_comp {a b c} f g := by
    have h : pull (X := X) (g.unop ≫ f.unop) = (pull g.unop).comp (pull f.unop) := by
      apply ext_basis
      intro x
      simp only [LinearMap.comp_apply, pull_basis]
      rw [show (diagHom (g.unop ≫ f.unop)).op =
        (diagHom f.unop).op ≫ (diagHom g.unop).op from rfl, X.map_comp]
      rfl
    exact congrArg (fun k : Chain X a.unop.len →ₗ[ℤ] Chain X c.unop.len =>
      AddCommGrpCat.ofHom k.toAddMonoidHom) h

private def diff (X : Presheaf) (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • pull (SimplexCategory.δ i)

private def parentDiff (X : Presheaf) (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ fun x =>
    Finsupp.lmapDomain ℤ ℤ
      (fun t : Point (yoneda.obj (diag ⦋n + 1⦌)) n =>
        (⟨t.1, (yonedaEquiv.symm x.2).app _ t.2⟩ : Point X n))
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        basis (X := yoneda.obj (diag ⦋n + 1⦌)) ⟨(), diagHom (SimplexCategory.δ i)⟩)

private theorem parentDiff_eq (X : Presheaf) (n : ℕ) :
    parentDiff X n = diff X n := by
  apply ext_basis
  rintro ⟨⟨⟩, x⟩
  simp [parentDiff, diff, basis, pull, LinearMap.sum_apply, yonedaEquiv_symm_app_apply]

private theorem diff_basis (X : Presheaf) (n : ℕ) (x : Point X (n + 1)) :
    diff X n (basis x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        basis (X := X) ⟨x.1, X.map (diagHom (SimplexCategory.δ i)).op x.2⟩ := by
  simp [diff, LinearMap.sum_apply]

private theorem diff_squared (n : ℕ) (X : Presheaf) (z : Chain X (n + 2)) :
    diff X n (diff X (n + 1) z) = 0 := by
  let D := AlgebraicTopology.AlternatingFaceMapComplex.objD (simplicialChains X)
  have h (n : ℕ) (x : Chain X (n + 1)) : D n x = diff X n x := by
    change (AddCommGrpCat.homAddEquiv
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        AddCommGrpCat.ofHom (pull (X := X) (SimplexCategory.δ i)).toAddMonoidHom :
        AddCommGrpCat.of (Chain X (n + 1)) ⟶ AddCommGrpCat.of (Chain X n))) x = _
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    simp only [map_zsmul, AddMonoidHom.zsmul_apply, diff, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rfl
  have e := AlgebraicTopology.AlternatingFaceMapComplex.d_squared (simplicialChains X) n
  have hz := ConcreteCategory.congr_hom e z
  change D n (D (n + 1) z) = 0 at hz
  rw [h, h] at hz
  exact hz

private def augment (X : Presheaf) : Chain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

@[simp] private theorem augment_basis (X : Presheaf) (x : Point X 0) :
    augment X (basis x) = 1 := by
  simp [augment, basis]

private theorem augment_diff (X : Presheaf) (z : Chain X 1) :
    augment X (diff X 0 z) = 0 := by
  have h : (augment X).comp (diff X 0) = 0 := by
    apply ext_basis
    intro x
    simp [diff_basis, Fin.sum_univ_two]
  exact LinearMap.congr_fun h z

private abbrev Model (a : Rect) := yoneda.obj a

private def conePoint {a : Rect} {n : ℕ} (x : Point (Model a) n) :
    Point (Model a) (n + 1) :=
  ⟨x.1, SSet.Augmented.StandardSimplex.shift x.2.1, SSet.Augmented.StandardSimplex.shift x.2.2.1,
    SSet.Augmented.StandardSimplex.shift x.2.2.2⟩

private def cone (a : Rect) (n : ℕ) : Chain (Model a) n →ₗ[ℤ] Chain (Model a) (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ conePoint

@[simp] private theorem cone_basis (a : Rect) (n : ℕ) (x : Point (Model a) n) :
    cone a n (basis x) = basis (conePoint x) := by
  simp [cone, basis]

private theorem shift_face_zero {n : ℕ} {a : SimplexCategory} (f : ⦋n⦌ ⟶ a) :
    SimplexCategory.δ 0 ≫ SSet.Augmented.StandardSimplex.shift f = f := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  rfl

private theorem shift_face_succ {n : ℕ} {a : SimplexCategory} (f : ⦋n + 1⦌ ⟶ a)
    (i : Fin (n + 2)) :
    SimplexCategory.δ i.succ ≫ SSet.Augmented.StandardSimplex.shift f =
      SSet.Augmented.StandardSimplex.shift (SimplexCategory.δ i ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change SSet.Augmented.StandardSimplex.shiftFun f.toOrderHom (i.succ.succAbove j) =
    SSet.Augmented.StandardSimplex.shiftFun (fun k => f.toOrderHom (i.succAbove k)) j
  cases j using Fin.cases <;> simp

private def baseVertex (a : Rect) : Point (Model a) 0 :=
  ⟨(), SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 0⟩

private theorem shift_face_one {a : SimplexCategory} (f : ⦋0⦌ ⟶ a) :
    SimplexCategory.δ 1 ≫ SSet.Augmented.StandardSimplex.shift f = SimplexCategory.const _ _ 0 := by
  apply SimplexCategory.Hom.ext_zero_left
  rfl

private theorem cone_face_zero (a : Rect) (n : ℕ) (x : Point (Model a) n) :
    (⟨(conePoint x).1, (Model a).map (diagHom (SimplexCategory.δ 0)).op (conePoint x).2⟩ :
      Point (Model a) n) = x := by
  obtain ⟨u, f, g, h⟩ := x
  change (⟨u, SimplexCategory.δ 0 ≫ SSet.Augmented.StandardSimplex.shift f,
    SimplexCategory.δ 0 ≫ SSet.Augmented.StandardSimplex.shift g,
    SimplexCategory.δ 0 ≫ SSet.Augmented.StandardSimplex.shift h⟩ : Point (Model a) n) = _
  rw [shift_face_zero, shift_face_zero, shift_face_zero]

private theorem cone_face_succ (a : Rect) (n : ℕ) (x : Point (Model a) (n + 1))
    (i : Fin (n + 2)) :
    (⟨(conePoint x).1, (Model a).map (diagHom (SimplexCategory.δ i.succ)).op (conePoint x).2⟩ :
      Point (Model a) (n + 1)) =
    conePoint (a := a) ⟨x.1, (Model a).map (diagHom (SimplexCategory.δ i)).op x.2⟩ := by
  obtain ⟨u, f, g, h⟩ := x
  change (⟨u, SimplexCategory.δ i.succ ≫ SSet.Augmented.StandardSimplex.shift f,
    SimplexCategory.δ i.succ ≫ SSet.Augmented.StandardSimplex.shift g,
    SimplexCategory.δ i.succ ≫ SSet.Augmented.StandardSimplex.shift h⟩ : Point (Model a) (n + 1)) =
    ⟨u, SSet.Augmented.StandardSimplex.shift (SimplexCategory.δ i ≫ f),
      SSet.Augmented.StandardSimplex.shift (SimplexCategory.δ i ≫ g),
      SSet.Augmented.StandardSimplex.shift (SimplexCategory.δ i ≫ h)⟩
  rw [shift_face_succ, shift_face_succ, shift_face_succ]

private theorem cone_face_one (a : Rect) (x : Point (Model a) 0) :
    (⟨(conePoint x).1, (Model a).map (diagHom (SimplexCategory.δ 1)).op (conePoint x).2⟩ :
      Point (Model a) 0) = baseVertex a := by
  obtain ⟨⟨⟩, f, g, h⟩ := x
  change (⟨(), SimplexCategory.δ 1 ≫ SSet.Augmented.StandardSimplex.shift f,
    SimplexCategory.δ 1 ≫ SSet.Augmented.StandardSimplex.shift g,
    SimplexCategory.δ 1 ≫ SSet.Augmented.StandardSimplex.shift h⟩ : Point (Model a) 0) = _
  rw [shift_face_one, shift_face_one, shift_face_one]
  rfl

private theorem contract (a : Rect) (n : ℕ) (z : Chain (Model a) (n + 1)) :
    diff (Model a) (n + 1) (cone a (n + 1) z) + cone a n (diff (Model a) n z) = z := by
  have h : (diff (Model a) (n + 1)).comp (cone a (n + 1)) +
      (cone a n).comp (diff (Model a) n) = LinearMap.id := by
    apply ext_basis
    intro x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      cone_basis, diff_basis, map_sum, map_smul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, cone_face_zero, cone_face_succ,
      Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    abel
  exact LinearMap.congr_fun h z

private theorem contract_zero (a : Rect) (z : Chain (Model a) 0) :
    diff (Model a) 0 (cone a 0 z) + augment (Model a) z • basis (baseVertex a) = z := by
  have h : (diff (Model a) 0).comp (cone a 0) +
      (LinearMap.toSpanSingleton ℤ _ (basis (baseVertex a))).comp (augment (Model a)) =
        LinearMap.id := by
    apply ext_basis
    intro x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      cone_basis, diff_basis]
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      basis (X := Model a) ⟨(conePoint x).1,
        (Model a).map (diagHom (SimplexCategory.δ i)).op (conePoint x).2⟩) +
      augment (Model a) (basis x) • basis (baseVertex a) = basis x
    rw [Fin.sum_univ_two, cone_face_zero a 0 x, cone_face_one a x]
    simp
  exact LinearMap.congr_fun h z

end OMA.DiagonalRectangleExactness

open OMA.DiagonalRectangleExactness

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  change (∀ n X z, parentDiff X n (parentDiff X (n + 1) z) = 0) ∧
    (∀ X z, augment X (parentDiff X 0 z) = 0) ∧
    ∀ a : Rect, let X := Model a
      (∀ z, augment X z = 0 → ∃ w, parentDiff X 0 w = z) ∧
      ∀ n z, parentDiff X n z = 0 → ∃ w, parentDiff X (n + 1) w = z
  simp only [parentDiff_eq]
  refine ⟨diff_squared, augment_diff, fun a => ⟨?_, ?_⟩⟩
  · intro z hz
    exact ⟨cone a 0 z, by simpa [hz] using contract_zero a z⟩
  · intro n z hz
    exact ⟨cone a (n + 1) z, by simpa [hz] using contract a n z⟩
