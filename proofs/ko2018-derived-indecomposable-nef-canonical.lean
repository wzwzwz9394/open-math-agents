import OMAStatements.S_ko2018_derived_indecomposable_nef_canonical

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace OMA.S_ko2018_derived_indecomposable_nef_canonical

variable {C : Type 1} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

-- 从分解三角中的两个泛态射，分别构造两个包含函子的伴随。
private lemma adjoints (P Q : ObjectProperty C) [P.IsTriangulated] [Q.IsTriangulated]
    (orth : P ≤ Q.leftOrthogonal) (gen : P.extensionProduct Q = ⊤) :
    P.ι.IsLeftAdjoint ∧ Q.ι.IsRightAdjoint := by
  have ex : ∀ X : C, P.extensionProduct Q X := by rw [gen]; exact fun _ => trivial
  choose U V u v w ht hu hv using fun X => (P.extensionProduct_iff Q X).mp (ex X)
  let R : C → P.FullSubcategory := fun X => ⟨U X, hu X⟩
  let L : C → Q.FullSubcategory := fun X => ⟨V X, hv X⟩
  have bu (Z : P.FullSubcategory) (X : C) :
      Function.Bijective (fun f : Z.obj ⟶ U X => f ≫ u X) := by
    have h : Q.trW.isColocal Z.obj := by
      rw [Q.isColocal_trW]
      exact orth _ Z.property
    exact h _ (trW.mk Q (ht X) (hv X))
  have bv (X : C) (Z : Q.FullSubcategory) :
      Function.Bijective (fun f : V X ⟶ Z.obj => v X ≫ f) := by
    have h : P.trW.isLocal Z.obj := by
      rw [P.isLocal_trW]
      exact fun _ f hf => orth _ hf f Z.property
    exact h _ (trW.mk' P (ht X) (hu X))
  let eu (Z : P.FullSubcategory) (X : C) : (Z ⟶ R X) ≃ (P.ι.obj Z ⟶ X) :=
    P.fullyFaithfulι.homEquiv.trans (Equiv.ofBijective _ (bu Z X))
  let ev (X : C) (Z : Q.FullSubcategory) : (L X ⟶ Z) ≃ (X ⟶ Q.ι.obj Z) :=
    Q.fullyFaithfulι.homEquiv.trans (Equiv.ofBijective _ (bv X Z))
  constructor
  · refine (Adjunction.adjunctionOfEquivRight (F := P.ι) (G_obj := R)
      (fun Z X => (eu Z X).symm) ?_).isLeftAdjoint
    intro Z' Z X f g
    apply (eu Z' X).injective
    rw [Equiv.apply_symm_apply]
    have nat (k : Z ⟶ R X) : eu Z' X (f ≫ k) = P.ι.map f ≫ eu Z X k :=
      Category.assoc f.hom k.hom (u X)
    rw [nat, Equiv.apply_symm_apply]
  · refine (Adjunction.adjunctionOfEquivLeft (G := Q.ι) (F_obj := L) ev ?_).isRightAdjoint
    intro X Z Z' f g
    exact (Category.assoc (v X) g.hom f.hom).symm

private abbrev orbit (E : C) := (ObjectProperty.singleton E).shiftClosure ℤ

section
omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [Preadditive C] in
private lemma inOrbit (E : C) (n : ℤ) : orbit E (E⟦n⟧) :=
  ⟨E, n, Iso.refl _, by simp⟩

private lemma right_iff (E X : C) :
    (orbit E).rightOrthogonal X ↔ ∀ n : ℤ, ∀ f : E⟦n⟧ ⟶ X, f = 0 := by
  refine ⟨fun h n f => h f (inOrbit E n), ?_⟩
  rintro h Z f ⟨W, n, e, hW⟩
  obtain rfl := (ObjectProperty.singleton_iff _ _).mp hW
  exact (Preadditive.IsIso.comp_left_eq_zero e.inv f).mp (h n _)

private lemma left_iff (E X : C) :
    (orbit E).leftOrthogonal X ↔ ∀ n : ℤ, ∀ f : X ⟶ E⟦n⟧, f = 0 := by
  refine ⟨fun h n f => h f (inOrbit E n), ?_⟩
  rintro h Z f ⟨W, n, e, hW⟩
  obtain rfl := (ObjectProperty.singleton_iff _ _).mp hW
  exact (Preadditive.IsIso.comp_right_eq_zero f e.hom).mp (h n _)

end

-- 左、右消去共用的终止论证。每个次数上都是满射，选中的次数上核非零。
private lemma eliminate {D : Type 1} (H : D → ℤ → Type)
    [∀ X n, AddCommGroup (H X n)] [∀ X n, Module ℂ (H X n)]
    [∀ X n, FiniteDimensional ℂ (H X n)] (U : D → Prop)
    (done : ∀ X, (∀ n, ∀ f : H X n, f = 0) → U X)
    (step : ∀ X i, ∀ f : H X i, f ≠ 0 →
      ∃ Z, (U Z → U X) ∧ ∃ p : ∀ n, H X n →ₗ[ℂ] H Z n,
        (∀ n, Function.Surjective (p n)) ∧ p i f = 0)
    (X : D) (s : Finset ℤ) (hs : ∀ n ∉ s, ∀ f : H X n, f = 0) : U X := by
  let dim (Z : D) := ∑ n ∈ s, Module.finrank ℂ (H Z n)
  induction hd : dim X using Nat.strong_induction_on generalizing X with
  | h d ih =>
    by_cases h : ∀ n, ∀ f : H X n, f = 0
    · exact done X h
    push Not at h
    obtain ⟨i, f, hf⟩ := h
    obtain ⟨Z, back, p, surj, kill⟩ := step X i f hf
    have hi : i ∈ s := by
      by_contra hout
      exact hf (hs i hout f)
    have hlt : dim Z < dim X := by
      apply Finset.sum_lt_sum (fun n _ => LinearMap.finrank_le_finrank_of_surjective (surj n))
      refine ⟨i, hi, lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective (surj i)) ?_⟩
      intro eq
      have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq.symm).mpr (surj i)
      exact hf (inj (kill.trans (map_zero (p i)).symm))
    apply back
    refine ih (dim Z) (hlt.trans_eq hd) Z ?_ rfl
    intro n hn g
    obtain ⟨k, rfl⟩ := surj n g
    rw [hs n hn k, map_zero]

variable [Linear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [IsTriangulated C]

-- 取非零 f 的锥。连接映射与任意来自 E[n] 的态射复合都为零，
-- 否则该复合可逆，迫使 f[1] 为零。
omit [IsTriangulated C] in
private lemma peel (E : C)
    (exc : ∀ i j : ℤ, ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f ≠ 0 → IsIso f)
    (finite : ∀ X : C, ∃ s : Finset ℤ, ∀ n ∉ s, ∀ f : E⟦n⟧ ⟶ X, f = 0)
    (U : C → Prop) (done : ∀ X, (orbit E).rightOrthogonal X → U X)
    (step : ∀ (W Z : C) (i : ℤ) (f : E⟦i⟧ ⟶ W) (g : W ⟶ Z)
      (h : Z ⟶ E⟦i⟧⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C → f ≠ 0 →
      (∀ n : ℤ, ∀ k : E⟦n⟧ ⟶ Z, k ≫ h = 0) → U Z → U W) (X : C) : U X := by
  obtain ⟨s, hs⟩ := finite X
  refine eliminate (fun Z n => E⟦n⟧ ⟶ Z) U
    (fun Z hz => done Z ((right_iff E Z).mpr hz)) ?_ X s hs
  intro W i f hf
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle f
  have van (n : ℤ) (k : E⟦n⟧ ⟶ Z) : k ≫ h = 0 := by
    by_contra hn
    let e : E⟦i + 1⟧ ≅ (E⟦i⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd C i 1).app E
    have hiso := exc n (i+1) ((k ≫ h) ≫ e.inv)
      (fun eq => hn ((Preadditive.IsIso.comp_right_eq_zero _ _).mp eq))
    have : IsIso (k ≫ h) := (isIso_comp_right_iff _ e.inv).mp hiso
    have zero : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ ht
    apply hf
    apply (Functor.map_eq_zero_iff (shiftFunctor C (1 : ℤ))).mp
    apply (Preadditive.IsIso.comp_left_eq_zero (k ≫ h) _).mp
    rw [Category.assoc, zero, comp_zero]
  refine ⟨Z, step W Z i f g h ht hf van, fun n => Linear.rightComp ℂ (E⟦n⟧) g,
    ?_, comp_distTriang_mor_zero₁₂ _ ht⟩
  intro n k
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₃ _ ht k (van n k)
  exact ⟨l, hl.symm⟩

private lemma fromOrbit (E : C)
    (exc : ∀ i j : ℤ, ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f ≠ 0 → IsIso f)
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (mem : ∀ i : ℤ, P (E⟦i⟧))
    (finite : ∀ X : C, ∃ s : Finset ℤ, ∀ n ∉ s, ∀ f : E⟦n⟧ ⟶ X, f = 0) :
    P.extensionProduct (orbit E).rightOrthogonal = ⊤ := by
  apply top_unique
  intro X _
  refine peel E exc finite (P.extensionProduct (orbit E).rightOrthogonal)
    (le_extensionProduct_right P) ?_ X
  intro W Z i f g h ht _ _ hz
  have hx : P.extensionProduct (P.extensionProduct (orbit E).rightOrthogonal) W :=
    ⟨_, _, _, _, _, ht, mem i, hz⟩
  rw [← extensionProduct_assoc] at hx
  exact monotone_extensionProduct_left _ (extensionProduct_le_of_isTriangulatedClosed₂
    (le_refl P) (le_refl P)) _ hx

-- 在 P 内，平移族检测态射是否为零。因此上述连接映射为零，分解三角分裂。
omit [IsTriangulated C] in
private lemma classify (E : C)
    (exc : ∀ i j : ℤ, ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f ≠ 0 → IsIso f)
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (mem : ∀ i : ℤ, P (E⟦i⟧)) (orth : P ≤ (orbit E).rightOrthogonal.leftOrthogonal)
    (finite : ∀ X : C, ∃ s : Finset ℤ, ∀ n ∉ s, ∀ f : E⟦n⟧ ⟶ X, f = 0) :
    ∀ X, P X → Indecomposable X → ∃ n : ℤ, Nonempty (X ≅ E⟦n⟧) := by
  let detects (X : C) := ∀ (T : C) (k : X ⟶ T),
    (∀ n : ℤ, ∀ l : E⟦n⟧ ⟶ X, l ≫ k = 0) → k = 0
  let U (X : C) := P X → detects X ∧ (Indecomposable X → ∃ n : ℤ, Nonempty (X ≅ E⟦n⟧))
  suffices all : ∀ X, U X from fun X hX => (all X hX).2
  refine peel E exc finite U ?_ ?_
  · intro X ha hp
    have hx : IsZero X := (IsZero.iff_id_eq_zero _).mpr (orth _ hp (𝟙 X) ha)
    exact ⟨fun _ _ _ => hx.eq_of_src _ _, fun h => (h.1 hx).elim⟩
  · intro W Z i f g h ht hf van ih hw
    have hz : P Z := P.ext_of_isTriangulatedClosed₃ _ ht (mem i) hw
    have hh : h = 0 := (ih hz).1 _ h van
    constructor
    · intro T k hk
      obtain ⟨u : Z ⟶ T, hu⟩ := Triangle.yoneda_exact₂ _ ht k (hk i f)
      change k = g ≫ u at hu
      have uz : u = 0 := by
        apply (ih hz).1
        intro n l
        obtain ⟨m : E⟦n⟧ ⟶ W, hm⟩ := Triangle.coyoneda_exact₃ _ ht l (van n l)
        change l = m ≫ g at hm
        rw [hm, Category.assoc, ← hu, hk n m]
      rw [hu, uz, comp_zero]
    · intro hind
      obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ ht hh
      rcases hind.2 _ _ e with hE | hZ
      · exact (hf (hE.eq_of_src _ _)).elim
      · have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ ht).mp hZ
        exact ⟨i, ⟨(asIso f).symm⟩⟩

-- 对偶地消去射向 E 各平移的态射。
private lemma toOrbit (E : C)
    (exc : ∀ i j : ℤ, ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f ≠ 0 → IsIso f)
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (mem : ∀ i : ℤ, P (E⟦i⟧))
    (finite : ∀ X : C, ∃ s : Finset ℤ, ∀ n ∉ s, ∀ f : X ⟶ E⟦n⟧, f = 0) :
    (orbit E).leftOrthogonal.extensionProduct P = ⊤ := by
  apply top_unique
  intro X _
  obtain ⟨s, hs⟩ := finite X
  refine eliminate (fun Z n => Z ⟶ E⟦n⟧) ((orbit E).leftOrthogonal.extensionProduct P)
    (fun Z hz => le_extensionProduct_left P Z ((left_iff E Z).mpr hz)) ?_ X s hs
  intro W i f hf
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle₁ f
  refine ⟨Z, ?_, fun n => Linear.leftComp ℂ (E⟦n⟧) g, ?_, comp_distTriang_mor_zero₁₂ _ ht⟩
  · intro hz
    have hx : ((orbit E).leftOrthogonal.extensionProduct P).extensionProduct P W :=
      ⟨_, _, _, _, _, ht, hz, mem i⟩
    rw [extensionProduct_assoc] at hx
    exact monotone_extensionProduct_right _ (extensionProduct_le_of_isTriangulatedClosed₂
      (le_refl P) (le_refl P)) _ hx
  · intro n k
    have van : h ≫ k⟦(1 : ℤ)⟧' = 0 := by
      by_contra hn
      let e : E⟦n + 1⟧ ≅ (E⟦n⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd C n 1).app E
      have hiso := exc i (n+1) ((h ≫ k⟦(1 : ℤ)⟧') ≫ e.inv)
        (fun eq => hn ((Preadditive.IsIso.comp_right_eq_zero _ _).mp eq))
      have : IsIso (h ≫ k⟦(1 : ℤ)⟧') := (isIso_comp_right_iff _ e.inv).mp hiso
      have zero : f ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ ht
      apply hf
      apply (Preadditive.IsIso.comp_right_eq_zero f (h ≫ k⟦(1 : ℤ)⟧')).mp
      rw [← Category.assoc, zero, zero_comp]
    obtain ⟨l : W⟦(1 : ℤ)⟧ ⟶ E⟦n⟧⟦(1 : ℤ)⟧, hl⟩ :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ ht) (k⟦(1 : ℤ)⟧') van
    change k⟦(1 : ℤ)⟧' = (-g⟦(1 : ℤ)⟧') ≫ l at hl
    obtain ⟨u, hu⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (-l)
    refine ⟨u, ?_⟩
    change g ≫ u = k
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, hu, hl, Preadditive.comp_neg, Preadditive.neg_comp]

-- Serre 对偶把 E 的右正交识别为 S(E) 的左正交。
section
omit [IsTriangulated C] [Linear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]

private lemma transport (S : C ≌ C) [S.functor.CommShift ℤ] (E : C)
    (exc : ∀ i j : ℤ, ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f ≠ 0 → IsIso f) :
    ∀ i j : ℤ, ∀ f : (S.functor.obj E)⟦i⟧ ⟶ (S.functor.obj E)⟦j⟧, f ≠ 0 → IsIso f := by
  intro i j f hf
  let a : S.functor.obj (E⟦i⟧) ≅ (S.functor.obj E)⟦i⟧ := (S.functor.commShiftIso i).app E
  let b : S.functor.obj (E⟦j⟧) ≅ (S.functor.obj E)⟦j⟧ := (S.functor.commShiftIso j).app E
  obtain ⟨g, hg⟩ := S.functor.map_surjective (a.hom ≫ f ≫ b.inv)
  have ng : g ≠ 0 := by
    intro eq
    rw [eq, Functor.map_zero] at hg
    have h := (Preadditive.IsIso.comp_left_eq_zero _ _).mp hg.symm
    exact hf ((Preadditive.IsIso.comp_right_eq_zero _ _).mp h)
  have := exc i j g ng
  have h : IsIso (a.hom ≫ f ≫ b.inv) := by rw [← hg]; infer_instance
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h)

private lemma serre (S : C ≌ C) [S.functor.CommShift ℤ]
    (dual : ∀ X Y : C, (∀ f : X ⟶ Y, f = 0) ↔ (∀ g : Y ⟶ S.functor.obj X, g = 0))
    (E : C) : (orbit E).rightOrthogonal = (orbit (S.functor.obj E)).leftOrthogonal := by
  ext X
  rw [right_iff, left_iff]
  apply forall_congr'
  intro n
  rw [dual]
  let e : S.functor.obj (E⟦n⟧) ≅ (S.functor.obj E)⟦n⟧ := (S.functor.commShiftIso n).app E
  exact ⟨fun h f => (Preadditive.IsIso.comp_right_eq_zero f e.inv).mp (h _),
    fun h g => (Preadditive.IsIso.comp_right_eq_zero g e.hom).mp (h _)⟩
end

end OMA.S_ko2018_derived_indecomposable_nef_canonical

open OMA.S_ko2018_derived_indecomposable_nef_canonical

theorem OMA.solution : type_of% @OMA.S_ko2018_derived_indecomposable_nef_canonical.main := by
  intro C _ _ _ _ _ _ _ _ _ finite S _ dual E Y ne ind exc different
  let A := (orbit E).rightOrthogonal
  let L := (orbit E).leftOrthogonal
  let B := A.leftOrthogonal ⊓ L.rightOrthogonal
  have incl : orbit E ≤ B := by
    intro X hX
    exact ⟨fun _ f h => h f hX, fun _ f h => h f hX⟩
  have mem : ∀ n : ℤ, B (E⟦n⟧) := fun n => incl _ (inOrbit E n)
  have hE : B E := incl E ((ObjectProperty.singleton E).le_shiftClosure _ (by simp))
  have orth : B ≤ A.leftOrthogonal := inf_le_left
  have finFrom (X : C) : ∃ s : Finset ℤ, ∀ n ∉ s, ∀ f : E⟦n⟧ ⟶ X, f = 0 := by
    obtain ⟨s, hs⟩ := finite E X
    exact ⟨s, fun n hn => (hs n hn).1⟩
  have finTo (T X : C) : ∃ s : Finset ℤ, ∀ n ∉ s, ∀ f : X ⟶ T⟦n⟧, f = 0 := by
    obtain ⟨s, hs⟩ := finite X T
    exact ⟨s, fun n hn => (hs n hn).2⟩
  -- 三个相邻的分解给出所需的四个伴随。
  have ba : B.extensionProduct A = ⊤ := fromOrbit E exc B mem finFrom
  have lb : L.extensionProduct B = ⊤ := toOrbit E exc B mem (finTo E)
  have ar : A.extensionProduct A.rightOrthogonal = ⊤ := by
    have eq : A = (orbit (S.functor.obj E)).leftOrthogonal := serre S dual E
    rw [eq]
    apply toOrbit _ (transport S E exc) _ _ (finTo _)
    intro n X f hX
    exact hX f (inOrbit _ n)
  have adBA := adjoints B A orth ba
  have adLB := adjoints L B (fun _ h _ f k => k.2 f h) lb
  have adAR := adjoints A A.rightOrthogonal (fun _ h _ f k => k f h) ar
  have cls := classify E exc B mem orth finFrom
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance,
    adAR.1, adBA.2, adBA.1, adLB.2, hE, ?_, ⟨E, hE, ne⟩,
    right_iff E, cls, orth, ba⟩
  -- Y 的 A 分量若为零，Y 就是 B 中的不可分解对象。
  have hy : B.extensionProduct A Y := by rw [ba]; trivial
  obtain ⟨U, V, u, v, w, ht, hu, hv⟩ := hy
  refine ⟨V, hv, ?_⟩
  intro zero
  have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ ht).mp zero
  obtain ⟨n, hn⟩ := cls Y (B.prop_of_iso (asIso u) hu) ind
  exact different n hn
