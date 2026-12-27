import OMAStatements.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Category

namespace OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

section
variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

-- 两个正合函子间的自然变换在生成元上可逆，便在整个厚包络上可逆。
private lemma iso_on_envelope {F H : C ⥤ D} [F.CommShift ℤ] [H.CommShift ℤ]
    [F.IsTriangulated] [H.IsTriangulated] (τ : F ⟶ H) [NatTrans.CommShift τ ℤ]
    (G : ObjectProperty C) [G.Nonempty] (h : ∀ X, G X → IsIso (τ.app X)) :
    ∀ X, G.triangEnvelope X → IsIso (τ.app X) := by
  let P : ObjectProperty C := fun X => IsIso (τ.app X)
  have : P.IsStableUnderRetracts := {
    of_retract r hY := MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
      (τ.retractArrowApp r) hY }
  have : P.Nonempty := ObjectProperty.nonempty_of_prop (P := P) (h _ G.prop_arbitrary)
  have : P.IsStableUnderShift ℤ := {
    isStableUnderShiftBy n := ⟨by
      intro X hX
      change IsIso (τ.app X) at hX
      change IsIso (τ.app (X⟦n⟧))
      rw [τ.app_shift]
      infer_instance⟩ }
  have : P.IsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    let φ : F.mapTriangle.obj T ⟶ H.mapTriangle.obj T :=
      { hom₁ := τ.app T.obj₁
        hom₂ := τ.app T.obj₂
        hom₃ := τ.app T.obj₃
        comm₁ := τ.naturality T.mor₁
        comm₂ := τ.naturality T.mor₂
        comm₃ := by
          change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
            (τ.app T.obj₁)⟦(1 : ℤ)⟧' = τ.app T.obj₃ ≫
              H.map T.mor₃ ≫ (H.commShiftIso (1 : ℤ)).hom.app T.obj₁
          rw [assoc, τ.shift_app_comm, τ.naturality_assoc] }
    exact isIso₂_of_isIso₁₃ φ (F.map_distinguished T hT) (H.map_distinguished T hT) h₁ h₃)
  have : P.IsTriangulated := {}
  exact (G.triangEnvelope_le_iff (Q := P)).2 h

-- 若预合成在一族移位封闭的目标上是双射，则锥与这族目标左正交。
private lemma cone_orthogonal (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    {U V : C} (f : U ⟶ V)
    (h : ∀ Y, P Y → Function.Bijective (fun g : V ⟶ Y => f ≫ g)) :
    P.leftOrthogonal.trW f := by
  obtain ⟨Z, i, δ, ht⟩ := distinguished_cocone_triangle f
  refine ⟨Z, i, δ, ht, ?_⟩
  intro Y g hY
  have hi : i ≫ g = 0 := by
    apply (h Y hY).injective
    change f ≫ i ≫ g = f ≫ 0
    rw [← assoc, show f ≫ i = 0 from comp_distTriang_mor_zero₁₂ _ ht, zero_comp, comp_zero]
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ ht g hi
  let a := (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨l, hl⟩ := (h _ (P.le_shift (-1) Y hY)).surjective (a.homEquiv U Y k)
  let b : V⟦(1 : ℤ)⟧ ⟶ Y := (a.homEquiv V Y).symm l
  have he : f⟦(1 : ℤ)⟧' ≫ b = k := by
    apply (a.homEquiv U Y).injective
    exact (a.homEquiv_naturality_left f ((a.homEquiv V Y).symm l)).trans
      ((congrArg (fun u => f ≫ u) ((a.homEquiv V Y).apply_symm_apply l)).trans hl)
  change g = δ ≫ k at hk
  rw [hk, ← he, ← assoc, show δ ≫ f⟦(1 : ℤ)⟧' = 0 from
    comp_distTriang_mor_zero₃₁ _ ht, zero_comp]

private lemma shifted_tests (G : ObjectProperty C) {U V : C} (f : U ⟶ V)
    (h : ∀ Y, G Y → ∀ n : ℤ, Function.Bijective (fun g : V ⟶ Y⟦n⟧ => f ≫ g)) :
    (G.shiftClosure ℤ).leftOrthogonal.trW f := by
  apply cone_orthogonal
  rintro Y ⟨Z, n, e, hZ⟩
  constructor
  · intro g k he
    apply (cancel_mono e.hom).mp
    apply (h Z hZ n).injective
    change f ≫ g = f ≫ k at he
    simp only [← assoc, he]
  · intro g
    obtain ⟨k, hk⟩ := (h Z hZ n).surjective (g ≫ e.hom)
    change f ≫ k = g ≫ e.hom at hk
    refine ⟨k ≫ e.inv, ?_⟩
    change f ≫ k ≫ e.inv = g
    rw [← assoc, hk, assoc, Iso.hom_inv_id, comp_id]

private lemma envelope_orthogonal (G : ObjectProperty C) :
    G.triangEnvelope ≤ (G.shiftClosure ℤ).leftOrthogonal.rightOrthogonal := by
  let P := (G.shiftClosure ℤ).leftOrthogonal
  have : P.rightOrthogonal.IsStableUnderRetracts := by
    constructor
    intro X Y r hY Z g hZ
    have hz : g ≫ r.i = 0 := hY _ hZ
    rw [← cancel_mono r.i, hz, zero_comp]
  apply (G.triangEnvelope_le_iff (Q := P.rightOrthogonal)).2
  intro X hX Y g hY
  exact hY g (G.le_shiftClosure X hX)

-- 局部化后可逆的箭头，对右正交子范畴中的目标仍诱导 Hom 双射。
omit [HasZeroObject D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
private lemma precomp_local {P : ObjectProperty C} [P.IsTriangulated] [IsTriangulated C]
    (Q : C ⥤ D) [Q.IsLocalization P.trW] {U V Y : C} (f : U ⟶ V)
    (hf : IsIso (Q.map f)) (hY : P.rightOrthogonal Y) :
    Function.Bijective (fun g : V ⟶ Y => f ≫ g) := by
  have hU := ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated hY Q U
  have hV := ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated hY Q V
  apply (hU.of_comp_iff' _).mp
  have eq : (Q.map : (U ⟶ Y) → _) ∘ (fun g : V ⟶ Y => f ≫ g) =
      (fun g : Q.obj V ⟶ Q.obj Y => Q.map f ≫ g) ∘ Q.map := by
    funext g
    exact Q.map_comp f g
  rw [eq]
  exact ((isIso_iff_coyoneda_map_bijective _).mp hf _).comp hV

-- 在左正交子范畴的 Verdier 商中，余单位在生成元上成为同构。
private lemma extend_tests [IsTriangulated C] {F : C ⥤ C}
    [F.CommShift ℤ] [F.IsTriangulated] (τ : F ⟶ 𝟭 C) [NatTrans.CommShift τ ℤ]
    (G : ObjectProperty C) [G.Nonempty]
    (h : ∀ X Y, G X → G Y → ∀ n : ℤ,
      Function.Bijective (fun g : X ⟶ Y⟦n⟧ => τ.app X ≫ g)) :
    ∀ X Y, G.triangEnvelope X → G.triangEnvelope Y →
      Function.Bijective (fun g : X ⟶ Y => τ.app X ≫ g) := by
  let P := (G.shiftClosure ℤ).leftOrthogonal
  let Q := P.trW.Q
  have hQ : ∀ X, G X → IsIso ((Functor.whiskerRight τ Q).app X) := by
    intro X hX
    exact Localization.inverts Q P.trW (τ.app X)
      (shifted_tests G (τ.app X) (fun Y hY => h X Y hX hY))
  have henv := iso_on_envelope (Functor.whiskerRight τ Q) G hQ
  intro X Y hX hY
  exact precomp_local (P := P) Q (τ.app X) (henv X hX) (envelope_orthogonal G Y hY)

end

section
variable {C D : Type*} [Category* C] [Category* D]

-- 全忠实函子的源若幂等完备，本质像就对收缩封闭。
private lemma retract_image [IsIdempotentComplete C] {F : C ⥤ D}
    (ff : F.FullyFaithful) : F.essImage.IsStableUnderRetracts := by
  constructor
  rintro X Y r ⟨A, ⟨e⟩⟩
  let s : Retract X (F.obj A) := r.trans (Retract.ofIso e.symm)
  let p := ff.preimage (s.r ≫ s.i)
  have hp : F.map p = s.r ≫ s.i := ff.map_preimage _
  have idem : p ≫ p = p := by
    apply ff.map_injective
    rw [F.map_comp, hp, assoc, s.retract_assoc]
  obtain ⟨B, i, q, hi, hq⟩ := IsIdempotentComplete.idempotents_split A p idem
  have h₁ : F.map i ≫ F.map q = 𝟙 _ := by rw [← F.map_comp, hi, F.map_id]
  have h₂ : F.map q ≫ F.map i = s.r ≫ s.i := by rw [← F.map_comp, hq, hp]
  refine ⟨B, ⟨⟨F.map i ≫ s.r, s.i ≫ F.map q, ?_, ?_⟩⟩⟩
  · rw [assoc, ← assoc s.r, ← h₂, ← assoc, ← assoc, h₁, id_comp, h₁]
  · rw [assoc, ← assoc (F.map q), h₂, ← assoc, ← assoc, s.retract, id_comp, s.retract]

-- 伴随同构将 R 在 Hom 上的作用识别为与余单位预合成。
private lemma test_iff_map {W : D ⥤ C} {R : C ⥤ D} (adj : W ⊣ R) (X Y : C) :
    Function.Bijective (fun f : X ⟶ Y => adj.counit.app X ≫ f) ↔
      Function.Bijective (R.map : (X ⟶ Y) → _) := by
  rw [← (adj.homEquiv (R.obj X) Y).bijective.of_comp_iff']
  have e : (adj.homEquiv (R.obj X) Y) ∘ (fun f : X ⟶ Y => adj.counit.app X ≫ f) =
      (R.map : (X ⟶ Y) → _) := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [e]

end

section
variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [IsTriangulated D]

-- 正合性给出一个包含方向。反向利用全性提升三角形，再用幂等分裂提升收缩。
private lemma image_envelope (G : ObjectProperty C) [G.Nonempty]
    [IsIdempotentComplete G.triangEnvelope.FullSubcategory]
    (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated]
    (ff : (G.triangEnvelope.ι ⋙ R).FullyFaithful) :
    G.triangEnvelope.map R = (G.map R).triangEnvelope := by
  apply le_antisymm
  · let T := (G.map R).triangEnvelope
    have : (T.inverseImage R).IsStableUnderRetracts := {
      of_retract r h := T.prop_of_retract (r.map R) h }
    have inc : G.triangEnvelope ≤ T.inverseImage R := by
      apply (G.triangEnvelope_le_iff (Q := T.inverseImage R)).2
      intro X hX
      exact (G.map R).le_triangEnvelope _ (G.prop_map_obj R hX)
    rintro Y ⟨X, hX, ⟨e⟩⟩
    exact T.prop_of_iso e (inc _ hX)
  · have : (G.triangEnvelope.ι ⋙ R).Full := ff.full
    have : (G.triangEnvelope.map R).IsTriangulated := by
      rw [← R.essImage_ι_comp]
      infer_instance
    have : (G.triangEnvelope.map R).IsStableUnderRetracts := by
      rw [← R.essImage_ι_comp]
      exact retract_image ff
    exact ((G.map R).triangEnvelope_le_iff).2 (ObjectProperty.map_monotone G.le_triangEnvelope R)

end

end OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

open OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

theorem OMA.solution : type_of% @OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065.main := by
  intro S A cS cA zS zA cop addS addA shS shA aS aA pS pA tS tA split W R w r adj ha G ne gen
  rw [← gen] at split ⊢
  have : W.IsTriangulated := ha.leftAdjoint_isTriangulated
  have : R.IsTriangulated := ha.rightAdjoint_isTriangulated
  have : adj.CommShift ℤ := ha.commShift
  constructor
  · intro tests
    have ht := extend_tests adj.counit G tests
    have ff : Nonempty (G.triangEnvelope.ι ⋙ R).FullyFaithful := by
      apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).2
      intro X Y
      exact ((test_iff_map adj X.obj Y.obj).1 (ht _ _ X.property Y.property)).comp
        (G.triangEnvelope.fullyFaithfulι.map_bijective X Y)
    obtain ⟨f⟩ := ff
    exact ⟨⟨f⟩, image_envelope G R f⟩
  · rintro ⟨⟨ff⟩, _⟩ X Y hX hY n
    apply (test_iff_map adj X (Y⟦n⟧)).2
    let X' : G.triangEnvelope.FullSubcategory := ⟨X, G.le_triangEnvelope _ hX⟩
    let Y' : G.triangEnvelope.FullSubcategory :=
      ⟨Y⟦n⟧, G.triangEnvelope.le_shift n Y (G.le_triangEnvelope _ hY)⟩
    exact (Function.Bijective.of_comp_iff (R.map : (X ⟶ Y⟦n⟧) → _)
      (G.triangEnvelope.fullyFaithfulι.map_bijective X' Y')).1 (ff.map_bijective X' Y')
