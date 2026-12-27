import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic

-- Credit: @bigdegenenergy

open CategoryTheory Opposite Simplicial
open scoped BigOperators

noncomputable section

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2

variable {J : Type} [SmallCategory J]
private structure Shapes (J : Type) where
  index : ℕ → Type
  obj : ∀ n, index n → J

private abbrev Presheaf (J : Type) [SmallCategory J] := Jᵒᵖ ⥤ Type

private abbrev Points (B : Shapes J) (X : Presheaf J) (n : ℕ) :=
  Σ i : B.index n, X.obj (op (B.obj n i))

private abbrev Chains (B : Shapes J) (X : Presheaf J) (n : ℕ) :=
  Points B X n →₀ ℤ

private def gen {B : Shapes J} {X : Presheaf J} {n : ℕ} (a : Points B X n) :
    Chains B X n := Finsupp.single a 1

private theorem chains_ext {B : Shapes J} {X : Presheaf J} {n : ℕ}
    {M : Type} [AddCommGroup M] [Module ℤ M] {f g : Chains B X n →ₗ[ℤ] M}
    (h : ∀ a, f (gen a) = g (gen a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a b
  have e : Finsupp.single a b = b • (gen a : Chains B X n) := by
    simp [gen, Finsupp.smul_single]
  rw [e, f.map_smul, g.map_smul, h]

private def chainMap (B : Shapes J) (n : ℕ) {X Y : Presheaf J} (f : X ⟶ Y) :
    Chains B X n →ₗ[ℤ] Chains B Y n :=
  Finsupp.lmapDomain ℤ ℤ fun a => ⟨a.1, f.app _ a.2⟩

@[simp] private theorem chainMap_gen (B : Shapes J) (n : ℕ) {X Y : Presheaf J}
    (f : X ⟶ Y) (a : Points B X n) :
    chainMap B n f (gen a) = gen ⟨a.1, f.app _ a.2⟩ := by
  simp [chainMap, gen]

private structure Op (B : Shapes J) (n : ℕ) (D : Shapes J) (m : ℕ) where
  app : ∀ X : Presheaf J, Chains B X n →ₗ[ℤ] Chains D X m
  natural : ∀ {X Y : Presheaf J} (f : X ⟶ Y) (z : Chains B X n),
    app Y (chainMap B n f z) = chainMap D m f (app X z)

private def universal (B : Shapes J) (n : ℕ) (i : B.index n) :
    Chains B (yoneda.obj (B.obj n i)) n :=
  gen ⟨i, 𝟙 _⟩

private def pointMap {a : J} {X : Presheaf J} (x : X.obj (op a)) :
    yoneda.obj a ⟶ X := yonedaEquiv.symm x

private theorem pointMap_id {a : J} {X : Presheaf J} (x : X.obj (op a)) :
    (pointMap x).app (op a) (𝟙 a) = x :=
  yonedaEquiv.apply_symm_apply x

private theorem pointMap_comp {a : J} {X Y : Presheaf J} (x : X.obj (op a))
    (f : X ⟶ Y) : pointMap (f.app _ x) = pointMap x ≫ f := by
  apply yonedaEquiv.injective
  change (pointMap (f.app _ x)).app _ (𝟙 a) = f.app _ ((pointMap x).app _ (𝟙 a))
  rw [pointMap_id, pointMap_id]

private theorem chainMap_comp {B : Shapes J} {n : ℕ} {X Y Z : Presheaf J}
    (f : X ⟶ Y) (g : Y ⟶ Z) (z : Chains B X n) :
    chainMap B n (f ≫ g) z = chainMap B n g (chainMap B n f z) := by
  apply LinearMap.congr_fun (g := (chainMap B n g).comp (chainMap B n f)) _ z
  apply chains_ext
  intro a
  simp only [chainMap_gen, LinearMap.comp_apply]
  rfl

private def fromModel {B D : Shapes J} {n m : ℕ}
    (w : ∀ i : B.index n, Chains D (yoneda.obj (B.obj n i)) m) : Op B n D m where
  app X := Finsupp.linearCombination ℤ fun a => chainMap D m (pointMap a.2) (w a.1)
  natural f z := by
    apply LinearMap.congr_fun (f := (Finsupp.linearCombination ℤ _).comp (chainMap B n f))
      (g := (chainMap D m f).comp (Finsupp.linearCombination ℤ _)) _ z
    apply chains_ext
    rintro ⟨i, x⟩
    simp only [LinearMap.comp_apply, chainMap_gen]
    simp only [gen, Finsupp.linearCombination_single, one_smul]
    rw [pointMap_comp, chainMap_comp]

private theorem fromModel_gen {B D : Shapes J} {n m : ℕ}
    (w : ∀ i : B.index n, Chains D (yoneda.obj (B.obj n i)) m)
    {X : Presheaf J} (i : B.index n) (x : X.obj (op (B.obj n i))) :
    (fromModel w).app X (gen ⟨i,x⟩) = chainMap D m (pointMap x) (w i) := by
  simp [fromModel, gen]

@[simp] private theorem pointMap_app {a b : J} {X : Presheaf J}
    (x : X.obj (op a)) (f : b ⟶ a) :
    (pointMap x).app (op b) f = X.map f.op x :=
  yonedaEquiv_symm_app_apply x (op b) f

private def aug (B : Shapes J) (X : Presheaf J) : Chains B X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

@[simp] private theorem aug_gen {B : Shapes J} {X : Presheaf J} (a : Points B X 0) :
    aug B X (gen a) = 1 := by simp [gen, aug]

private abbrev Rect := SimplexCategory × SimplexCategory × SimplexCategory

private abbrev rect (p q r : ℕ) : Rect := (⦋p⦌, ⦋q⦌, ⦋r⦌)

private abbrev DiagShapes : Shapes Rect :=
  ⟨fun _ => Unit, fun n _ => rect n n n⟩

private abbrev TotalShapes : Shapes Rect :=
  ⟨fun n => { a : ℕ × ℕ × ℕ // a.1 + a.2.1 + a.2.2 = n },
    fun _ a => rect a.val.1 a.val.2.1 a.val.2.2⟩

private abbrev tIndex {n : ℕ} (p q r : ℕ) (h : p + q + r = n) : TotalShapes.index n :=
  ⟨(p,q,r), h⟩

private def firstFace {p q r : ℕ} (i : Fin (p + 2)) : rect p q r ⟶ rect (p+1) q r :=
  (SimplexCategory.δ i, 𝟙 _, 𝟙 _)

private def secondFace {p q r : ℕ} (i : Fin (q + 2)) : rect p q r ⟶ rect p (q+1) r :=
  (𝟙 _, SimplexCategory.δ i, 𝟙 _)

private def thirdFace {p q r : ℕ} (i : Fin (r + 2)) : rect p q r ⟶ rect p q (r+1) :=
  (𝟙 _, 𝟙 _, SimplexCategory.δ i)

private def firstTerm (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n + 1)
    (x : X.obj (op (rect p q r))) : Chains TotalShapes X n := by
  cases p with
  | zero => exact 0
  | succ p =>
    exact ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      gen ⟨tIndex p q r (by omega), X.map (firstFace i).op x⟩

private def secondTerm (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n + 1)
    (x : X.obj (op (rect p q r))) : Chains TotalShapes X n := by
  cases q with
  | zero => exact 0
  | succ q =>
    exact ∑ i : Fin (q + 2), (-1 : ℤ) ^ (p + i.val) •
      gen ⟨tIndex p q r (by omega), X.map (secondFace i).op x⟩

private def thirdTerm (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n + 1)
    (x : X.obj (op (rect p q r))) : Chains TotalShapes X n := by
  cases r with
  | zero => exact 0
  | succ r =>
    exact ∑ i : Fin (r + 2), (-1 : ℤ) ^ (p + q + i.val) •
      gen ⟨tIndex p q r (by omega), X.map (thirdFace i).op x⟩

private def totalDiffOp (n : ℕ) : Op TotalShapes (n + 1) TotalShapes n :=
  fromModel fun ⟨⟨p,q,r⟩, h⟩ =>
    firstTerm _ n p q r h (𝟙 _) + secondTerm _ n p q r h (𝟙 _) +
      thirdTerm _ n p q r h (𝟙 _)


private theorem firstTerm_zero (X : Presheaf Rect) (n q r : ℕ) (h : 0+q+r=n+1) (x) :
    firstTerm X n 0 q r h x = 0 := rfl

private theorem firstTerm_succ (X : Presheaf Rect) (n p q r : ℕ) (h : (p+1)+q+r=n+1) (x) :
    firstTerm X n (p+1) q r h x =
      ∑ i : Fin (p+2), (-1 : ℤ)^(i.val) •
        gen ⟨tIndex p q r (by omega), X.map (firstFace i).op x⟩ := rfl

private theorem secondTerm_zero (X : Presheaf Rect) (n p r : ℕ) (h : p+0+r=n+1) (x) :
    secondTerm X n p 0 r h x = 0 := rfl

private theorem secondTerm_succ (X : Presheaf Rect) (n p q r : ℕ) (h : p+(q+1)+r=n+1) (x) :
    secondTerm X n p (q+1) r h x =
      ∑ i : Fin (q+2), (-1 : ℤ)^(p+i.val) •
        gen ⟨tIndex p q r (by omega), X.map (secondFace i).op x⟩ := rfl

private theorem thirdTerm_zero (X : Presheaf Rect) (n p q : ℕ) (h : p+q+0=n+1) (x) :
    thirdTerm X n p q 0 h x = 0 := rfl

private theorem thirdTerm_succ (X : Presheaf Rect) (n p q r : ℕ) (h : p+q+(r+1)=n+1) (x) :
    thirdTerm X n p q (r+1) h x =
      ∑ i : Fin (r+2), (-1 : ℤ)^(p+q+i.val) •
        gen ⟨tIndex p q r (by omega), X.map (thirdFace i).op x⟩ := rfl

private theorem yoneda_map_identity {a b : J} (f : a ⟶ b) :
    (yoneda.obj b).map f.op (𝟙 b) = f := by
  change f ≫ 𝟙 b = f
  simp

private theorem total_gen (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n+1)
    (x : X.obj (op (rect p q r))) :
    (totalDiffOp n).app X (gen ⟨tIndex p q r h, x⟩) =
      firstTerm X n p q r h x + secondTerm X n p q r h x + thirdTerm X n p q r h x := by
  change (fromModel _).app X (gen ⟨tIndex p q r h, x⟩) = _
  rw [fromModel_gen]
  change chainMap _ _ (pointMap x) (firstTerm _ n p q r h (𝟙 _) +
    secondTerm _ n p q r h (𝟙 _) + thirdTerm _ n p q r h (𝟙 _)) = _
  simp only [map_add]
  congr 1
  · congr 1
    · cases p <;> simp only [firstTerm_zero, firstTerm_succ, map_zero, map_sum, map_smul, chainMap_gen, pointMap_app, yoneda_map_identity]
    · cases q <;> simp only [secondTerm_zero, secondTerm_succ, map_zero, map_sum, map_smul, chainMap_gen, pointMap_app, yoneda_map_identity]
  · cases r <;> simp only [thirdTerm_zero, thirdTerm_succ, map_zero, map_sum, map_smul, chainMap_gen, pointMap_app, yoneda_map_identity]

private abbrev Cell (X : Presheaf Rect) :=
  Σ p : ℕ, Σ q : ℕ, Σ r : ℕ, X.obj (op (rect p q r))

private abbrev AllChains (X : Presheaf Rect) := Cell X →₀ ℤ

private def cell {X : Presheaf Rect} (p q r : ℕ) (x : X.obj (op (rect p q r))) :
    AllChains X := Finsupp.single ⟨p,q,r,x⟩ 1

private theorem all_ext {X : Presheaf Rect} {M : Type} [AddCommGroup M] [Module ℤ M]
    {f g : AllChains X →ₗ[ℤ] M}
    (h : ∀ p q r x, f (cell p q r x) = g (cell p q r x)) : f = g := by
  apply Finsupp.lhom_ext
  rintro ⟨p,q,r,x⟩ b
  have e : Finsupp.single (⟨p,q,r,x⟩ : Cell X) b = b • cell p q r x := by
    simp [cell, Finsupp.smul_single]
  rw [e, f.map_smul, g.map_smul, h]

private def axisD₁ (X : Presheaf Rect) : AllChains X →ₗ[ℤ] AllChains X :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨0, _, _, _⟩ => 0
    | ⟨p + 1,q,r,x⟩ => ∑ i : Fin (p+2), (-1 : ℤ)^i.val • cell p q r (X.map (firstFace i).op x))

private def axisD₂ (X : Presheaf Rect) : AllChains X →ₗ[ℤ] AllChains X :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨_, 0, _, _⟩ => 0
    | ⟨p,q + 1,r,x⟩ => ∑ i : Fin (q+2), (-1 : ℤ)^(p+i.val) • cell p q r (X.map (secondFace i).op x))

private def axisD₃ (X : Presheaf Rect) : AllChains X →ₗ[ℤ] AllChains X :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨_, _, 0, _⟩ => 0
    | ⟨p,q,r + 1,x⟩ => ∑ i : Fin (r+2), (-1 : ℤ)^(p+q+i.val) • cell p q r (X.map (thirdFace i).op x))

@[simp] private theorem axisD₁_zero (X : Presheaf Rect) (q r : ℕ) (x) :
    axisD₁ X (cell 0 q r x) = 0 := by simp [axisD₁, cell]
@[simp] private theorem axisD₂_zero (X : Presheaf Rect) (p r : ℕ) (x) :
    axisD₂ X (cell p 0 r x) = 0 := by simp [axisD₂, cell]
@[simp] private theorem axisD₃_zero (X : Presheaf Rect) (p q : ℕ) (x) :
    axisD₃ X (cell p q 0 x) = 0 := by simp [axisD₃, cell]

@[simp] private theorem axisD₁_succ (X : Presheaf Rect) (p q r : ℕ) (x) :
    axisD₁ X (cell (p+1) q r x) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • cell p q r (X.map (firstFace i).op x) := by
  simp [axisD₁, cell]
@[simp] private theorem axisD₂_succ (X : Presheaf Rect) (p q r : ℕ) (x) :
    axisD₂ X (cell p (q+1) r x) =
      ∑ i : Fin (q+2), (-1 : ℤ)^(p+i.val) • cell p q r (X.map (secondFace i).op x) := by
  simp [axisD₂, cell]
@[simp] private theorem axisD₃_succ (X : Presheaf Rect) (p q r : ℕ) (x) :
    axisD₃ X (cell p q (r+1) x) =
      ∑ i : Fin (r+2), (-1 : ℤ)^(p+q+i.val) • cell p q r (X.map (thirdFace i).op x) := by
  simp [axisD₃, cell]

private def dAll (X : Presheaf Rect) : AllChains X →ₗ[ℤ] AllChains X :=
  axisD₁ X + axisD₂ X + axisD₃ X

private def forgetDegree (X : Presheaf Rect) (n : ℕ) :
    Chains TotalShapes X n →ₗ[ℤ] AllChains X :=
  Finsupp.lmapDomain ℤ ℤ fun ⟨⟨⟨p,q,r⟩,_⟩,x⟩ => ⟨p,q,r,x⟩

private theorem forgetDegree_injective (X : Presheaf Rect) (n : ℕ) :
    Function.Injective (forgetDegree X n) := by
  apply Finsupp.mapDomain_injective
  rintro ⟨⟨⟨p,q,r⟩,h⟩,x⟩ ⟨⟨⟨p',q',r'⟩,h'⟩,x'⟩ e
  change (⟨p,q,r,x⟩ : Cell X) = ⟨p',q',r',x'⟩ at e
  cases e
  rfl

@[simp] private theorem forgetDegree_gen (X : Presheaf Rect) (n p q r : ℕ)
    (h : p+q+r=n) (x : X.obj (op (rect p q r))) :
    forgetDegree X n (gen ⟨tIndex p q r h,x⟩) = cell p q r x := by
  simp [forgetDegree, gen, cell]

private theorem forgetDegree_d (X : Presheaf Rect) (n : ℕ) (z : Chains TotalShapes X (n+1)) :
    forgetDegree X n ((totalDiffOp n).app X z) = dAll X (forgetDegree X (n+1) z) := by
  apply LinearMap.congr_fun (f := (forgetDegree X n).comp ((totalDiffOp n).app X))
    (g := (dAll X).comp (forgetDegree X (n+1))) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩,h⟩,x⟩
  change forgetDegree X n ((totalDiffOp n).app X (gen ⟨tIndex p q r h,x⟩)) =
    dAll X (forgetDegree X (n+1) (gen ⟨tIndex p q r h,x⟩))
  rw [total_gen, forgetDegree_gen]
  simp only [dAll, LinearMap.add_apply, map_add]
  congr 1
  · congr 1
    · cases p <;> simp only [firstTerm_zero, firstTerm_succ, map_zero, map_sum, map_smul, chainMap_gen, pointMap_app,
          forgetDegree, gen, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, cell,
          axisD₁, axisD₂, axisD₃, Finsupp.linearCombination_single, one_smul]
    · cases q <;> simp only [secondTerm_zero, secondTerm_succ, map_zero, map_sum, map_smul, chainMap_gen, pointMap_app,
          forgetDegree, gen, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, cell,
          axisD₁, axisD₂, axisD₃, Finsupp.linearCombination_single, one_smul]
  · cases r <;> simp only [thirdTerm_zero, thirdTerm_succ, map_zero, map_sum, map_smul, chainMap_gen, pointMap_app,
          forgetDegree, gen, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, cell,
          axisD₁, axisD₂, axisD₃, Finsupp.linearCombination_single, one_smul]

private theorem faceSumZero {M : Type} [AddCommGroup M] (n : ℕ)
    (f : (⦋n⦌ ⟶ ⦋n+2⦌) → M) :
    (∑ j : Fin (n+3), ∑ i : Fin (n+2),
      ((-1 : ℤ)^j.val * (-1 : ℤ)^i.val) • f (SimplexCategory.δ i ≫ SimplexCategory.δ j)) = 0 := by
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := Finset.univ.filter (fun ij : P => (ij.2 : ℕ) ≤ (ij.1 : ℕ))
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' he
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd he,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst he)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    dsimp
    rw [← neg_smul, SimplexCategory.δ_comp_δ'' (by change j.val ≤ i.val; simpa [S] using hij)]
    congr 1
    simp only [φ, Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

private theorem pull_pull {X : Presheaf Rect} {a b c : Rect}
    (f : a ⟶ b) (g : b ⟶ c) (x : X.obj (op c)) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [op_comp, X.map_comp]
  rfl

private theorem faceFirst_comp {p q r : ℕ} (i : Fin (p+2)) (j : Fin (p+3)) :
    firstFace (q := q) (r := r) i ≫ firstFace j =
      ((SimplexCategory.δ i ≫ SimplexCategory.δ j), 𝟙 _, 𝟙 _) := by
  change (SimplexCategory.δ i ≫ SimplexCategory.δ j, (𝟙 ⦋q⦌) ≫ 𝟙 _, (𝟙 ⦋r⦌) ≫ 𝟙 _) = _
  simp

private theorem faceSecond_comp {p q r : ℕ} (i : Fin (q+2)) (j : Fin (q+3)) :
    secondFace (p := p) (r := r) i ≫ secondFace j =
      (𝟙 _, (SimplexCategory.δ i ≫ SimplexCategory.δ j), 𝟙 _) := by
  change ((𝟙 ⦋p⦌) ≫ 𝟙 _, SimplexCategory.δ i ≫ SimplexCategory.δ j, (𝟙 ⦋r⦌) ≫ 𝟙 _) = _
  simp

private theorem faceThird_comp {p q r : ℕ} (i : Fin (r+2)) (j : Fin (r+3)) :
    thirdFace (p := p) (q := q) i ≫ thirdFace j =
      (𝟙 _, 𝟙 _, (SimplexCategory.δ i ≫ SimplexCategory.δ j)) := by
  change ((𝟙 ⦋p⦌) ≫ 𝟙 _, (𝟙 ⦋q⦌) ≫ 𝟙 _, SimplexCategory.δ i ≫ SimplexCategory.δ j) = _
  simp

private theorem axisD₁_square (X : Presheaf Rect) :
    (axisD₁ X).comp (axisD₁ X) = 0 := by
  apply all_ext
  rintro (_ | _ | p) q r x
  · simp
  · simp [map_sum, map_smul]
  · simp only [LinearMap.comp_apply, axisD₁_succ, map_sum, map_smul, Finset.smul_sum, smul_smul,
      pull_pull, faceFirst_comp, LinearMap.zero_apply]
    exact faceSumZero p (fun f => cell p q r (X.map (Quiver.Hom.op (X := rect p q r) (Y := rect (p+2) q r) (f, 𝟙 _, 𝟙 _)) x))

private theorem signedFaceSumZero {M : Type} [AddCommGroup M] (n k : ℕ)
    (f : (⦋n⦌ ⟶ ⦋n+2⦌) → M) :
    (∑ j : Fin (n+3), ∑ i : Fin (n+2),
      ((-1 : ℤ)^(k+j.val) * (-1 : ℤ)^(k+i.val)) •
        f (SimplexCategory.δ i ≫ SimplexCategory.δ j)) = 0 := by
  have rearrange (i j : ℕ) :
      (-1 : ℤ)^(k+j) * (-1 : ℤ)^(k+i) =
        ((-1 : ℤ)^k * (-1 : ℤ)^k) * ((-1 : ℤ)^j * (-1 : ℤ)^i) := by
    simp only [pow_add]
    ring
  have hh : (-1 : ℤ)^k * (-1 : ℤ)^k = 1 := by
    rw [← mul_pow]
    norm_num
  simp_rw [rearrange, hh, one_mul]
  exact faceSumZero n f

private theorem axisD₂_square (X : Presheaf Rect) :
    (axisD₂ X).comp (axisD₂ X) = 0 := by
  apply all_ext
  rintro p (_ | _ | q) r x
  · simp
  · simp [map_sum, map_smul]
  · simp only [LinearMap.comp_apply, axisD₂_succ, map_sum, map_smul, Finset.smul_sum, smul_smul,
      pull_pull, faceSecond_comp, LinearMap.zero_apply]
    exact signedFaceSumZero q p (fun f => cell p q r (X.map (Quiver.Hom.op (X := rect p q r) (Y := rect p (q+2) r) (𝟙 _, f, 𝟙 _)) x))

private theorem axisD₃_square (X : Presheaf Rect) :
    (axisD₃ X).comp (axisD₃ X) = 0 := by
  apply all_ext
  rintro p q (_ | _ | r) x
  · simp
  · simp [map_sum, map_smul]
  · simp only [LinearMap.comp_apply, axisD₃_succ, map_sum, map_smul, Finset.smul_sum, smul_smul,
      pull_pull, faceThird_comp, LinearMap.zero_apply]
    exact signedFaceSumZero r (p+q) (fun f => cell p q r (X.map (Quiver.Hom.op (X := rect p q r) (Y := rect p q (r+2)) (𝟙 _, 𝟙 _, f)) x))

private theorem axisD₁₂ (X : Presheaf Rect) :
    (axisD₁ X).comp (axisD₂ X) = - (axisD₂ X).comp (axisD₁ X) := by
  apply all_ext
  rintro (_ | p) (_ | q) r x
  all_goals simp only [LinearMap.comp_apply, LinearMap.neg_apply, axisD₁_zero, axisD₁_succ,
    axisD₂_zero, axisD₂_succ, map_zero, map_sum, map_smul, smul_zero, Finset.sum_const_zero,
    neg_zero, Finset.smul_sum, smul_smul, pull_pull]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [firstFace, secondFace, prod_comp, Category.id_comp, Category.comp_id,
    ← neg_smul, pow_add, pow_one]
  congr 1
  ring

private theorem axisD₁₃ (X : Presheaf Rect) :
    (axisD₁ X).comp (axisD₃ X) = - (axisD₃ X).comp (axisD₁ X) := by
  apply all_ext
  rintro (_ | p) q (_ | r) x
  all_goals simp only [LinearMap.comp_apply, LinearMap.neg_apply, axisD₁_zero, axisD₁_succ,
    axisD₃_zero, axisD₃_succ, map_zero, map_sum, map_smul, smul_zero, Finset.sum_const_zero,
    neg_zero, Finset.smul_sum, smul_smul, pull_pull]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [firstFace, thirdFace, prod_comp, Category.id_comp, Category.comp_id,
    ← neg_smul, pow_add, pow_one]
  congr 1
  ring

private theorem axisD₂₃ (X : Presheaf Rect) :
    (axisD₂ X).comp (axisD₃ X) = - (axisD₃ X).comp (axisD₂ X) := by
  apply all_ext
  rintro p (_ | q) (_ | r) x
  all_goals simp only [LinearMap.comp_apply, LinearMap.neg_apply, axisD₂_zero, axisD₂_succ,
    axisD₃_zero, axisD₃_succ, map_zero, map_sum, map_smul, smul_zero, Finset.sum_const_zero,
    neg_zero, Finset.smul_sum, smul_smul, pull_pull]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [secondFace, thirdFace, prod_comp, Category.id_comp, Category.comp_id,
    ← neg_smul, pow_add, pow_one]
  congr 1
  ring

private theorem dAll_square (X : Presheaf Rect) : (dAll X).comp (dAll X) = 0 := by
  simp only [dAll, LinearMap.add_comp, LinearMap.comp_add, axisD₁_square, axisD₂_square,
    axisD₃_square, axisD₁₂, axisD₁₃, axisD₂₃]
  abel

private def cone {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : ⦋n+1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom {
    toFun := Fin.cons (α := fun _ => Fin (m+1)) 0 (fun i => f.toOrderHom i)
    monotone' := by
      intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · intro _
        rw [Fin.cons_zero]
        exact Fin.zero_le _
      · refine Fin.cases ?_ (fun j hij => ?_) j
        · intro hij
          exact ((Fin.not_le.mpr (Fin.succ_pos i)) hij).elim
        · simpa only [Fin.cons_succ] using f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij) }

private def origin (m : ℕ) : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const _ _ 0

@[simp] private theorem face_zero_cone {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    SimplexCategory.δ 0 ≫ cone f = f := by
  ext i : 3
  change Fin.cons (α := fun _ => Fin (m+1)) 0 (fun i => f.toOrderHom i) ((0 : Fin (n+2)).succAbove i) = _
  simp

@[simp] private theorem face_succ_cone {n m : ℕ} (i : Fin (n+2)) (f : ⦋n+1⦌ ⟶ ⦋m⦌) :
    SimplexCategory.δ i.succ ≫ cone f = cone (SimplexCategory.δ i ≫ f) := by
  ext j : 3
  change Fin.cons (α := fun _ => Fin (m+1)) 0 (fun i => f.toOrderHom i) (i.succ.succAbove j) =
    Fin.cons (α := fun _ => Fin (m+1)) 0 (fun j => f.toOrderHom (i.succAbove j)) j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _), Fin.cons_zero, Fin.cons_zero]
  · have he : i.succ.succAbove k.succ = (i.succAbove k).succ := by
      apply Fin.ext
      unfold Fin.succAbove
      split <;> split <;> simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega
    rw [he, Fin.cons_succ, Fin.cons_succ]

@[simp] private theorem face_one_cone {m : ℕ} (f : ⦋0⦌ ⟶ ⦋m⦌) :
    SimplexCategory.δ (1 : Fin 2) ≫ cone f = origin m := by
  apply SimplexCategory.Hom.ext_zero_left
  rfl

private theorem sign_squared (k : ℕ) : (-1 : ℤ)^k * (-1 : ℤ)^k = 1 := by
  rw [← mul_pow]
  norm_num

private theorem coneSumBase {M : Type} [AddCommGroup M] {m : ℕ} (k : ℕ)
    (f : ⦋0⦌ ⟶ ⦋m⦌) (g : (⦋0⦌ ⟶ ⦋m⦌) → M) :
    (∑ i : Fin 2, ((-1 : ℤ)^k * (-1 : ℤ)^(k+i.val)) •
      g (SimplexCategory.δ i ≫ cone f)) = g f - g (origin m) := by
  rw [Fin.sum_univ_two]
  simp [pow_add, ← mul_assoc, sign_squared, sub_eq_add_neg]

private theorem coneSumSucc {M : Type} [AddCommGroup M] {n m : ℕ} (k : ℕ)
    (f : ⦋n+1⦌ ⟶ ⦋m⦌) (g : (⦋n+1⦌ ⟶ ⦋m⦌) → M) :
    (∑ i : Fin (n+3), ((-1 : ℤ)^k * (-1 : ℤ)^(k+i.val)) •
      g (SimplexCategory.δ i ≫ cone f)) +
    (∑ i : Fin (n+2), ((-1 : ℤ)^(k+i.val) * (-1 : ℤ)^k) •
      g (cone (SimplexCategory.δ i ≫ f))) = g f := by
  have sign (i : ℕ) : (-1 : ℤ)^(k+i) * (-1 : ℤ)^k = (-1 : ℤ)^i := by
    rw [Nat.add_comm, pow_add, mul_assoc, sign_squared, mul_one]
  have sign' (i : ℕ) : (-1 : ℤ)^k * (-1 : ℤ)^(k+i) = (-1 : ℤ)^i := by
    rw [mul_comm, sign]
  simp_rw [sign, sign']
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, face_zero_cone, Fin.val_succ, face_succ_cone,
    pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  abel


private abbrev Model (a b c : ℕ) : Presheaf Rect := yoneda.obj (rect a b c)

private abbrev ModelPoint (a b c p q r : ℕ) :=
  (⦋p⦌ ⟶ ⦋a⦌) × (⦋q⦌ ⟶ ⦋b⦌) × (⦋r⦌ ⟶ ⦋c⦌)

@[simp] private theorem yoneda_rect_map {a b c p q r p' q' r' : ℕ}
    (f : rect p q r ⟶ rect p' q' r') (x : ModelPoint a b c p' q' r') :
    (Model a b c).map f.op x =
      ((f.1 ≫ x.1, f.2.1 ≫ x.2.1, f.2.2 ≫ x.2.2) : ModelPoint a b c p q r) := rfl


private theorem smul_zero_of_coeff {M : Type} [AddCommGroup M] {k : ℤ} (z : M)
    (hk : k = 0) : k • z = 0 := by rw [hk, zero_smul]

private abbrev ModelEnd (a b c : ℕ) :=
  AllChains (Model a b c) →ₗ[ℤ] AllChains (Model a b c)

private def coneMap₁ (a b c : ℕ) : ModelEnd a b c :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨p,q,r,(f,g,h)⟩ => cell (X := Model a b c) (p+1) q r (cone f, g, h))

@[simp] private theorem coneMap₁_cell {a b c p q r : ℕ} (x : ModelPoint a b c p q r) :
    coneMap₁ a b c (cell (X := Model a b c) p q r x) =
      cell (X := Model a b c) (p+1) q r (cone x.1, x.2.1, x.2.2) := by
  obtain ⟨f,g,h⟩ := x
  simp [coneMap₁, cell]

private def resetMap₁ (a b c : ℕ) : ModelEnd a b c :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨0,q,r,(f,g,h)⟩ => cell (X := Model a b c) 0 q r (origin a, g, h)
    | _ => 0)

@[simp] private theorem resetMap₁_zero {a b c q r : ℕ}
    (x : ModelPoint a b c 0 q r) :
    resetMap₁ a b c (cell (X := Model a b c) 0 q r x) =
      cell (X := Model a b c) 0 q r (origin a, x.2.1, x.2.2) := by
  obtain ⟨f,g,h⟩ := x
  simp [resetMap₁, cell]

@[simp] private theorem resetMap₁_succ {a b c p q r : ℕ}
    (x : ModelPoint a b c (p+1) q r) :
    resetMap₁ a b c (cell (X := Model a b c) (p+1) q r x) = 0 := by
  obtain ⟨f,g,h⟩ := x
  simp [resetMap₁, cell]

private theorem coneMap₁_axis (a b c : ℕ) :
    (axisD₁ (Model a b c)).comp (coneMap₁ a b c) +
      (coneMap₁ a b c).comp (axisD₁ (Model a b c)) =
      LinearMap.id - resetMap₁ a b c := by
  apply all_ext
  rintro (_ | p) q r x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  all_goals
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, coneMap₁_cell, axisD₁_succ, axisD₁_zero,
      resetMap₁_zero, resetMap₁_succ, map_zero, map_sum, map_smul,
      Finset.smul_sum, smul_smul, add_zero, sub_zero, firstFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp]
  · simpa only [Finset.smul_sum, smul_smul, pow_zero, one_smul, Nat.zero_add, one_mul, mul_one] using
      coneSumBase 0 f (fun u => cell (X := Model a b c) 0 q r (u,g,h))
  · simpa only [Finset.smul_sum, smul_smul, pow_zero, one_smul, Nat.zero_add, one_mul, mul_one] using
      coneSumSucc 0 f (fun u => cell (X := Model a b c) (p+1) q r (u,g,h))

private theorem coneMap₁_axis₂ (a b c : ℕ) :
    (axisD₂ (Model a b c)).comp (coneMap₁ a b c) +
      (coneMap₁ a b c).comp (axisD₂ (Model a b c)) = 0 := by
  apply all_ext
  rintro p (_ | q) r x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  · simp [coneMap₁_cell]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      coneMap₁_cell, axisD₂_succ, map_sum, map_smul, secondFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    rw [← add_smul]
    apply smul_zero_of_coeff
    simp only [pow_add, pow_one]
    ring

private theorem coneMap₁_axis₃ (a b c : ℕ) :
    (axisD₃ (Model a b c)).comp (coneMap₁ a b c) +
      (coneMap₁ a b c).comp (axisD₃ (Model a b c)) = 0 := by
  apply all_ext
  rintro p q (_ | r) x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  · simp [coneMap₁_cell]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      coneMap₁_cell, axisD₃_succ, map_sum, map_smul, thirdFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    rw [← add_smul]
    apply smul_zero_of_coeff
    simp only [pow_add, pow_one]
    ring

private theorem coneMap₁_identity (a b c : ℕ) :
    (dAll (Model a b c)).comp (coneMap₁ a b c) +
      (coneMap₁ a b c).comp (dAll (Model a b c)) =
      LinearMap.id - resetMap₁ a b c := by
  simp only [dAll, LinearMap.add_comp, LinearMap.comp_add]
  calc
    _ =
      ((axisD₁ (Model a b c)).comp (coneMap₁ a b c) +
        (coneMap₁ a b c).comp (axisD₁ (Model a b c))) + 
      ((axisD₂ (Model a b c)).comp (coneMap₁ a b c) +
        (coneMap₁ a b c).comp (axisD₂ (Model a b c))) + 
      ((axisD₃ (Model a b c)).comp (coneMap₁ a b c) +
        (coneMap₁ a b c).comp (axisD₃ (Model a b c))) := by abel
    _ = _ := by
      rw [coneMap₁_axis, coneMap₁_axis₂, coneMap₁_axis₃]
      abel

private def coneMap₂ (a b c : ℕ) : ModelEnd a b c :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨p,q,r,(f,g,h)⟩ => (-1 : ℤ)^p • cell (X := Model a b c) p (q+1) r (f, cone g, h))

@[simp] private theorem coneMap₂_cell {a b c p q r : ℕ} (x : ModelPoint a b c p q r) :
    coneMap₂ a b c (cell (X := Model a b c) p q r x) =
      (-1 : ℤ)^p • cell (X := Model a b c) p (q+1) r (x.1, cone x.2.1, x.2.2) := by
  obtain ⟨f,g,h⟩ := x
  simp [coneMap₂, cell]

private def resetMap₂ (a b c : ℕ) : ModelEnd a b c :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨p,0,r,(f,g,h)⟩ => cell (X := Model a b c) p 0 r (f, origin b, h)
    | _ => 0)

@[simp] private theorem resetMap₂_zero {a b c p r : ℕ}
    (x : ModelPoint a b c p 0 r) :
    resetMap₂ a b c (cell (X := Model a b c) p 0 r x) =
      cell (X := Model a b c) p 0 r (x.1, origin b, x.2.2) := by
  obtain ⟨f,g,h⟩ := x
  simp [resetMap₂, cell]

@[simp] private theorem resetMap₂_succ {a b c p q r : ℕ}
    (x : ModelPoint a b c p (q+1) r) :
    resetMap₂ a b c (cell (X := Model a b c) p (q+1) r x) = 0 := by
  obtain ⟨f,g,h⟩ := x
  simp [resetMap₂, cell]

private theorem coneMap₂_axis (a b c : ℕ) :
    (axisD₂ (Model a b c)).comp (coneMap₂ a b c) +
      (coneMap₂ a b c).comp (axisD₂ (Model a b c)) =
      LinearMap.id - resetMap₂ a b c := by
  apply all_ext
  rintro p (_ | q) r x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  all_goals
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, coneMap₂_cell, axisD₂_succ, axisD₂_zero,
      resetMap₂_zero, resetMap₂_succ, map_zero, map_sum, map_smul,
      Finset.smul_sum, smul_smul, add_zero, sub_zero, secondFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp]
  · simpa only [Finset.smul_sum, smul_smul, pow_zero] using
      coneSumBase p g (fun u => cell (X := Model a b c) p 0 r (f,u,h))
  · simpa only [Finset.smul_sum, smul_smul, pow_zero] using
      coneSumSucc p g (fun u => cell (X := Model a b c) p (q+1) r (f,u,h))

private theorem coneMap₂_axis₁ (a b c : ℕ) :
    (axisD₁ (Model a b c)).comp (coneMap₂ a b c) +
      (coneMap₂ a b c).comp (axisD₁ (Model a b c)) = 0 := by
  apply all_ext
  rintro (_ | p) q r x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  · simp [coneMap₂_cell]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      coneMap₂_cell, axisD₁_succ, map_sum, map_smul, firstFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    rw [← add_smul]
    apply smul_zero_of_coeff
    simp only [pow_add, pow_one]
    ring

private theorem coneMap₂_axis₃ (a b c : ℕ) :
    (axisD₃ (Model a b c)).comp (coneMap₂ a b c) +
      (coneMap₂ a b c).comp (axisD₃ (Model a b c)) = 0 := by
  apply all_ext
  rintro p q (_ | r) x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  · simp [coneMap₂_cell]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      coneMap₂_cell, axisD₃_succ, map_sum, map_smul, thirdFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    rw [← add_smul]
    apply smul_zero_of_coeff
    simp only [pow_add, pow_one]
    ring

private theorem coneMap₂_identity (a b c : ℕ) :
    (dAll (Model a b c)).comp (coneMap₂ a b c) +
      (coneMap₂ a b c).comp (dAll (Model a b c)) =
      LinearMap.id - resetMap₂ a b c := by
  simp only [dAll, LinearMap.add_comp, LinearMap.comp_add]
  calc
    _ =
      ((axisD₁ (Model a b c)).comp (coneMap₂ a b c) +
        (coneMap₂ a b c).comp (axisD₁ (Model a b c))) + 
      ((axisD₂ (Model a b c)).comp (coneMap₂ a b c) +
        (coneMap₂ a b c).comp (axisD₂ (Model a b c))) + 
      ((axisD₃ (Model a b c)).comp (coneMap₂ a b c) +
        (coneMap₂ a b c).comp (axisD₃ (Model a b c))) := by abel
    _ = _ := by
      rw [coneMap₂_axis₁, coneMap₂_axis, coneMap₂_axis₃]
      abel

private def coneMap₃ (a b c : ℕ) : ModelEnd a b c :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨p,q,r,(f,g,h)⟩ => (-1 : ℤ)^(p+q) • cell (X := Model a b c) p q (r+1) (f, g, cone h))

@[simp] private theorem coneMap₃_cell {a b c p q r : ℕ} (x : ModelPoint a b c p q r) :
    coneMap₃ a b c (cell (X := Model a b c) p q r x) =
      (-1 : ℤ)^(p+q) • cell (X := Model a b c) p q (r+1) (x.1, x.2.1, cone x.2.2) := by
  obtain ⟨f,g,h⟩ := x
  simp [coneMap₃, cell]

private def resetMap₃ (a b c : ℕ) : ModelEnd a b c :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨p,q,0,(f,g,h)⟩ => cell (X := Model a b c) p q 0 (f, g, origin c)
    | _ => 0)

@[simp] private theorem resetMap₃_zero {a b c p q : ℕ}
    (x : ModelPoint a b c p q 0) :
    resetMap₃ a b c (cell (X := Model a b c) p q 0 x) =
      cell (X := Model a b c) p q 0 (x.1, x.2.1, origin c) := by
  obtain ⟨f,g,h⟩ := x
  simp [resetMap₃, cell]

@[simp] private theorem resetMap₃_succ {a b c p q r : ℕ}
    (x : ModelPoint a b c p q (r+1)) :
    resetMap₃ a b c (cell (X := Model a b c) p q (r+1) x) = 0 := by
  obtain ⟨f,g,h⟩ := x
  simp [resetMap₃, cell]

private theorem coneMap₃_axis (a b c : ℕ) :
    (axisD₃ (Model a b c)).comp (coneMap₃ a b c) +
      (coneMap₃ a b c).comp (axisD₃ (Model a b c)) =
      LinearMap.id - resetMap₃ a b c := by
  apply all_ext
  rintro p q (_ | r) x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  all_goals
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, coneMap₃_cell, axisD₃_succ, axisD₃_zero,
      resetMap₃_zero, resetMap₃_succ, map_zero, map_sum, map_smul,
      Finset.smul_sum, smul_smul, add_zero, sub_zero, thirdFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp]
  · simpa only [Finset.smul_sum, smul_smul, pow_zero] using
      coneSumBase (p+q) h (fun u => cell (X := Model a b c) p q 0 (f,g,u))
  · simpa only [Finset.smul_sum, smul_smul, pow_zero] using
      coneSumSucc (p+q) h (fun u => cell (X := Model a b c) p q (r+1) (f,g,u))

private theorem coneMap₃_axis₁ (a b c : ℕ) :
    (axisD₁ (Model a b c)).comp (coneMap₃ a b c) +
      (coneMap₃ a b c).comp (axisD₁ (Model a b c)) = 0 := by
  apply all_ext
  rintro (_ | p) q r x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  · simp [coneMap₃_cell]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      coneMap₃_cell, axisD₁_succ, map_sum, map_smul, firstFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    rw [← add_smul]
    apply smul_zero_of_coeff
    simp only [pow_add, pow_one]
    ring

private theorem coneMap₃_axis₂ (a b c : ℕ) :
    (axisD₂ (Model a b c)).comp (coneMap₃ a b c) +
      (coneMap₃ a b c).comp (axisD₂ (Model a b c)) = 0 := by
  apply all_ext
  rintro p (_ | q) r x
  all_goals
    change (_ ⟶ _) × (_ ⟶ _) × (_ ⟶ _) at x
    obtain ⟨f,g,h⟩ := x
  · simp [coneMap₃_cell]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      coneMap₃_cell, axisD₂_succ, map_sum, map_smul, secondFace,
      yoneda_rect_map, Prod.fst, Prod.snd, Category.id_comp, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    rw [← add_smul]
    apply smul_zero_of_coeff
    simp only [pow_add, pow_one]
    ring

private theorem coneMap₃_identity (a b c : ℕ) :
    (dAll (Model a b c)).comp (coneMap₃ a b c) +
      (coneMap₃ a b c).comp (dAll (Model a b c)) =
      LinearMap.id - resetMap₃ a b c := by
  simp only [dAll, LinearMap.add_comp, LinearMap.comp_add]
  calc
    _ =
      ((axisD₁ (Model a b c)).comp (coneMap₃ a b c) +
        (coneMap₃ a b c).comp (axisD₁ (Model a b c))) + 
      ((axisD₂ (Model a b c)).comp (coneMap₃ a b c) +
        (coneMap₃ a b c).comp (axisD₂ (Model a b c))) + 
      ((axisD₃ (Model a b c)).comp (coneMap₃ a b c) +
        (coneMap₃ a b c).comp (axisD₃ (Model a b c))) := by abel
    _ = _ := by
      rw [coneMap₃_axis₁, coneMap₃_axis₂, coneMap₃_axis]
      abel

private def totalCone (a b c : ℕ) : ModelEnd a b c :=
  coneMap₁ a b c + (coneMap₂ a b c).comp (resetMap₁ a b c) +
    (coneMap₃ a b c).comp ((resetMap₂ a b c).comp (resetMap₁ a b c))

private def totalReset (a b c : ℕ) : ModelEnd a b c :=
  (resetMap₃ a b c).comp ((resetMap₂ a b c).comp (resetMap₁ a b c))

private theorem cone_on_cycle {X : Presheaf Rect} {s t : AllChains X →ₗ[ℤ] AllChains X}
    (h : (dAll X).comp s + s.comp (dAll X) = LinearMap.id - t)
    (z : AllChains X) (hz : dAll X z = 0) :
    dAll X (s z) = z - t z ∧ dAll X (t z) = 0 := by
  have h₁ : dAll X (s z) = z - t z := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hz, map_zero, add_zero] using LinearMap.congr_fun h z
  refine ⟨h₁, ?_⟩
  have hs : dAll X (dAll X (s z)) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (dAll_square X) (s z)
  rw [h₁, map_sub, hz, zero_sub, neg_eq_zero] at hs
  exact hs

private theorem totalCone_on_cycle (a b c : ℕ) (z : AllChains (Model a b c))
    (hz : dAll (Model a b c) z = 0) :
    dAll (Model a b c) (totalCone a b c z) = z - totalReset a b c z := by
  obtain ⟨h₁, hz₁⟩ := cone_on_cycle (coneMap₁_identity a b c) z hz
  obtain ⟨h₂, hz₂⟩ := cone_on_cycle (coneMap₂_identity a b c) _ hz₁
  obtain ⟨h₃, _⟩ := cone_on_cycle (coneMap₃_identity a b c) _ hz₂
  simp only [totalCone, totalReset, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [h₁, h₂, h₃]
  abel

private def gradedCone₁ (a b c n : ℕ) :
    Chains TotalShapes (Model a b c) n →ₗ[ℤ] Chains TotalShapes (Model a b c) (n+1) :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨⟨⟨p,q,r⟩,e⟩,(f,g,h)⟩ =>
        gen ⟨tIndex (p+1) q r (by change p+q+r=n at e; omega),(cone f,g,h)⟩)

private def gradedCone₂ (a b c n : ℕ) :
    Chains TotalShapes (Model a b c) n →ₗ[ℤ] Chains TotalShapes (Model a b c) (n+1) :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨⟨⟨0,q,r⟩,e⟩,(_,g,h)⟩ =>
        gen ⟨tIndex 0 (q+1) r (by change 0+q+r=n at e; omega),(origin a,cone g,h)⟩
    | _ => 0)

private def gradedCone₃ (a b c n : ℕ) :
    Chains TotalShapes (Model a b c) n →ₗ[ℤ] Chains TotalShapes (Model a b c) (n+1) :=
  Finsupp.linearCombination ℤ (fun x =>
    match x with
    | ⟨⟨⟨0,0,r⟩,e⟩,(_,_,h)⟩ =>
        gen ⟨tIndex 0 0 (r+1) (by change 0+0+r=n at e; omega),(origin a,origin b,cone h)⟩
    | _ => 0)

private def gradedCone (a b c n : ℕ) :
    Chains TotalShapes (Model a b c) n →ₗ[ℤ] Chains TotalShapes (Model a b c) (n+1) :=
  gradedCone₁ a b c n + gradedCone₂ a b c n + gradedCone₃ a b c n

private theorem forgetDegree_cone (a b c n : ℕ) (z : Chains TotalShapes (Model a b c) n) :
    forgetDegree (Model a b c) (n+1) (gradedCone a b c n z) =
      totalCone a b c (forgetDegree (Model a b c) n z) := by
  apply LinearMap.congr_fun
    (f := (forgetDegree (Model a b c) (n+1)).comp (gradedCone a b c n))
    (g := (totalCone a b c).comp (forgetDegree (Model a b c) n)) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩,e⟩,⟨f,g,h⟩⟩
  change forgetDegree (Model a b c) (n+1) (gradedCone a b c n (gen ⟨tIndex p q r e, (f,g,h)⟩)) =
    totalCone a b c (forgetDegree (Model a b c) n (gen ⟨tIndex p q r e, (f,g,h)⟩))
  rw [forgetDegree_gen]
  simp only [LinearMap.comp_apply, totalCone, gradedCone, LinearMap.add_apply, map_add]
  cases p <;> cases q <;>
    simp only [gradedCone₁, gradedCone₂, gradedCone₃, gen, Finsupp.linearCombination_single,
      one_smul, forgetDegree, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cell,
      map_zero, add_zero, coneMap₁, coneMap₂, coneMap₃, resetMap₁, resetMap₂,
      Nat.zero_add, pow_zero]

private theorem resetPositive (a b c n : ℕ) (z : Chains TotalShapes (Model a b c) (n+1)) :
    totalReset a b c (forgetDegree (Model a b c) (n+1) z) = 0 := by
  apply LinearMap.congr_fun
    (f := (totalReset a b c).comp (forgetDegree (Model a b c) (n+1)))
    (g := 0) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩,e⟩,⟨f,g,h⟩⟩
  change p+q+r=n+1 at e
  change totalReset a b c (forgetDegree (Model a b c) (n+1)
    (gen ⟨tIndex p q r e, (f,g,h)⟩)) = 0
  rw [forgetDegree_gen]
  cases p <;> cases q <;> cases r
  all_goals first | omega | simp [totalReset]

private theorem resetDegreeZero (a b c : ℕ) (z : Chains TotalShapes (Model a b c) 0) :
    totalReset a b c (forgetDegree (Model a b c) 0 z) =
      aug TotalShapes (Model a b c) z •
        cell (X := Model a b c) 0 0 0 (origin a,origin b,origin c) := by
  apply LinearMap.congr_fun
    (f := (totalReset a b c).comp (forgetDegree (Model a b c) 0))
    (g := (aug TotalShapes (Model a b c)).smulRight
      (cell (X := Model a b c) 0 0 0 (origin a,origin b,origin c))) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩,e⟩,⟨f,g,h⟩⟩
  change p+q+r=0 at e
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  obtain rfl : r = 0 := by omega
  change totalReset a b c (forgetDegree (Model a b c) 0
    (gen ⟨tIndex 0 0 0 e, (f,g,h)⟩)) =
      aug TotalShapes (Model a b c) (gen ⟨tIndex 0 0 0 e, (f,g,h)⟩) •
        cell (X := Model a b c) 0 0 0 (origin a,origin b,origin c)
  rw [forgetDegree_gen, aug_gen, one_smul]
  simp [totalReset]

private theorem augmentedSquare (n : ℕ) (X : Presheaf Rect) (z) :
    (totalDiffOp n).app X ((totalDiffOp (n+1)).app X z) = 0 := by
  apply forgetDegree_injective X n
  rw [forgetDegree_d, forgetDegree_d, map_zero]
  exact LinearMap.congr_fun (dAll_square X) (forgetDegree X (n+2) z)

private theorem augmentedZero (X : Presheaf Rect) (z) :
    aug TotalShapes X ((totalDiffOp 0).app X z) = 0 := by
  apply LinearMap.congr_fun
    (f := (aug TotalShapes X).comp ((totalDiffOp 0).app X))
    (g := 0) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩,e⟩,x⟩
  change p+q+r=1 at e
  have hh : (p = 1 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 1 ∧ r = 0) ∨
      (p = 0 ∧ q = 0 ∧ r = 1) := by omega
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [total_gen]
    simp only [firstTerm_zero, firstTerm_succ, secondTerm_zero, secondTerm_succ,
      thirdTerm_zero, thirdTerm_succ]
    simp only [map_zero, map_add, map_sum, map_smul, aug_gen, Nat.zero_add, Fin.sum_univ_two]
    all_goals exact (show (∑ i : Fin 2, (-1 : ℤ)^i.val) = 0 by simp [Fin.sum_univ_two])

private theorem exactDegreeZero (a b c : ℕ) (z : Chains TotalShapes (Model a b c) 0)
    (hz : aug TotalShapes (Model a b c) z = 0) :
    ∃ w, (totalDiffOp 0).app (Model a b c) w = z := by
  refine ⟨gradedCone a b c 0 z, forgetDegree_injective _ _ ?_⟩
  rw [forgetDegree_d, forgetDegree_cone, totalCone_on_cycle, resetDegreeZero, hz,
    zero_smul, sub_zero]
  apply LinearMap.congr_fun
    (f := (dAll (Model a b c)).comp (forgetDegree (Model a b c) 0))
    (g := 0) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩,e⟩,x⟩
  change p+q+r=0 at e
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  obtain rfl : r = 0 := by omega
  change dAll (Model a b c) (forgetDegree (Model a b c) 0 (gen ⟨tIndex 0 0 0 e,x⟩)) = 0
  rw [forgetDegree_gen]
  simp [dAll]

private theorem exactDegreePositive (a b c n : ℕ) (z : Chains TotalShapes (Model a b c) (n+1))
    (hz : (totalDiffOp n).app (Model a b c) z = 0) :
    ∃ w, (totalDiffOp (n+1)).app (Model a b c) w = z := by
  have hdz : dAll (Model a b c) (forgetDegree (Model a b c) (n+1) z) = 0 := by
    rw [← forgetDegree_d, hz, map_zero]
  refine ⟨gradedCone a b c (n+1) z, forgetDegree_injective _ _ ?_⟩
  rw [forgetDegree_d, forgetDegree_cone, totalCone_on_cycle _ _ _ _ hdz, resetPositive, sub_zero]

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2

open CategoryTheory OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  change
    (∀ n X z, (totalDiffOp n).app X ((totalDiffOp (n+1)).app X z) = 0) ∧
    (∀ X z, aug TotalShapes X ((totalDiffOp 0).app X z) = 0) ∧
    ∀ a : Rect, let X := yoneda.obj a
      (∀ z, aug TotalShapes X z = 0 → ∃ w, (totalDiffOp 0).app X w = z) ∧
      ∀ n z, (totalDiffOp n).app X z = 0 → ∃ w, (totalDiffOp (n+1)).app X w = z
  refine ⟨augmentedSquare, augmentedZero, ?_⟩
  rintro ⟨⟨a⟩,⟨b⟩,⟨c⟩⟩
  exact ⟨exactDegreeZero a b c, exactDegreePositive a b c⟩
