import OMAReductions.R_mo_280351_R1_H1_R1

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty Opposite

noncomputable section
namespace Tilting

variable {C : Type} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {T A B D X Y : C}

def Bound (T A : C) (b : ℤ) : Prop :=
  ∀ X : C, (∀ i : ℤ, 0 < i → Subsingleton (X ⟶ T⟦i⟧)) →
    ∀ i : ℤ, b < i → Subsingleton (X ⟶ A⟦i⟧)

def bounded (T : C) : ObjectProperty C := fun A ↦ ∃ b : ℕ, Bound T A b

lemma sub_zero {G : Type} [Zero G] (h : ∀ f : G, f = 0) : Subsingleton G :=
  ⟨fun a b ↦ (h a).trans (h b).symm⟩

lemma mid_vanish (U : Triangle C) (hU : U ∈ distTriang C)
    (h₁ : Subsingleton (X ⟶ U.obj₁)) (h₃ : Subsingleton (X ⟶ U.obj₃)) :
    Subsingleton (X ⟶ U.obj₂) := by
  apply sub_zero
  intro f
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ U hU f (h₃.elim _ _)
  rw [h₁.elim g 0, zero_comp]

lemma mid_shift (U : Triangle C) (hU : U ∈ distTriang C) (i : ℤ)
    (h₁ : Subsingleton (X ⟶ U.obj₁⟦i⟧)) (h₃ : Subsingleton (X ⟶ U.obj₃⟦i⟧)) :
    Subsingleton (X ⟶ U.obj₂⟦i⟧) :=
  mid_vanish _ (Triangle.shift_distinguished U hU i) h₁ h₃

lemma double (i j k : ℤ) (e : i + j = k) (h : Subsingleton (X ⟶ A⟦k⟧)) :
    Subsingleton (X ⟶ A⟦i⟧⟦j⟧) :=
  (Iso.homCongr (Iso.refl X) ((shiftFunctorAdd' C i j k e).app A).symm).subsingleton

lemma sub_retract (r : Retract A B) (h : Subsingleton (X ⟶ B)) : Subsingleton (X ⟶ A) := by
  apply sub_zero
  intro f
  have e := congrArg (fun g ↦ g ≫ r.r) (h.elim (f ≫ r.i) 0)
  simpa using e

instance (T : C) : (bounded T).IsStableUnderRetracts where
  of_retract r h := by
    obtain ⟨n, hn⟩ := h
    refine ⟨n, fun X hX i hi ↦ ?_⟩
    exact sub_retract (r.map (shiftFunctor C i)) (hn X hX i hi)

instance (T : C) : (bounded T).IsTriangulated where
  exists_zero := by
    refine ⟨_, isZero_zero C, 0, fun X _ i _ ↦ ?_⟩
    exact ⟨fun _ _ ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt _ _⟩
  isStableUnderShiftBy j := by
    constructor
    intro A hA
    obtain ⟨n, hn⟩ := hA
    refine ⟨n + j.natAbs, fun X hX i hi ↦ ?_⟩
    exact double j i (j+i) rfl (hn X hX (j+i) (by omega))
  ext₂' U hU h₁ h₃ := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₃
    refine ⟨U.obj₂, ⟨a+b, fun X hX i hi ↦ ?_⟩, ⟨Iso.refl _⟩⟩
    exact mid_shift _ hU i (ha X hX i (by omega)) (hb X hX i (by omega))

lemma exists_bound (h : (ObjectProperty.singleton T).triangEnvelope A) :
    ∃ b : ℕ, Bound T A b := by
  have e : ObjectProperty.singleton T ≤ bounded T :=
    singleton_le_iff.mpr ⟨0, fun X hX i hi ↦ hX i hi⟩
  exact ((triangEnvelope_le_iff _).mpr e) A h

structure Heart (T A : C) : Prop where
  fin : Finite (A ⟶ T)
  van : ∀ i : ℤ, i ≠ 0 → Subsingleton (A ⟶ T⟦i⟧)

abbrev F (T A : C) : ModuleCat.{0} (End T) := (preadditiveYonedaObj T).obj (op A)

abbrev pull (T : C) (f : A ⟶ B) : F T B ⟶ F T A := (preadditiveYonedaObj T).map f.op

lemma pull_apply (f : A ⟶ B) (x : B ⟶ T) : (pull T f).hom x = f ≫ x := rfl

lemma pull_id (T A : C) : pull T (𝟙 A) = 𝟙 (F T A) :=
  (preadditiveYonedaObj T).map_id (op A)

lemma pull_comp (T : C) (f : A ⟶ B) (g : B ⟶ D) :
    pull T (f ≫ g) = pull T g ≫ pull T f :=
  (preadditiveYonedaObj T).map_comp g.op f.op

lemma pull_zero (T A B : C) : pull T (0 : A ⟶ B) = 0 := by
  change (preadditiveYonedaObj T).map (0 : op B ⟶ op A) = 0
  exact (preadditiveYonedaObj T).map_zero _ _

lemma regular (T : C) : F T T = ModuleCat.of (End T) (End T) := rfl

lemma shift_out (i j : ℤ) (h : Subsingleton (A ⟶ T⟦j-i⟧)) :
    Subsingleton (A⟦i⟧ ⟶ T⟦j⟧) := by
  have : Subsingleton (A⟦i⟧ ⟶ T⟦j-i⟧⟦i⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C i)).homEquiv
      (X := A) (Y := T⟦j-i⟧)).symm.subsingleton
  exact @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl _)
    ((shiftFunctorAdd' C (j-i) i j (by omega)).app T)) this

lemma Heart.left (h : Heart T A) (i : ℤ) (hi : i ≠ 0) : Subsingleton (A⟦i⟧ ⟶ T) := by
  have := shift_out i 0 (h.van (0-i) (by omega))
  exact (Iso.homCongr (Iso.refl _) ((shiftFunctorZero C ℤ).app T).symm).subsingleton

lemma short_pull (U : Triangle C) (hU : U ∈ distTriang C)
    (hm : Mono (pull T U.mor₂)) (he : Epi (pull T U.mor₁)) :
    ∃ e, (ShortComplex.mk (pull T U.mor₂) (pull T U.mor₁) e).ShortExact := by
  have e : pull T U.mor₂ ≫ pull T U.mor₁ = 0 := by
    rw [← pull_comp, comp_distTriang_mor_zero₁₂ _ hU, pull_zero]
  refine ⟨e, { mono_f := hm, epi_g := he, exact := ?_ }⟩
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hU x hx
  exact ⟨g, hg.symm⟩

lemma mono_pull (U : Triangle C) (hU : U ∈ distTriang C) (hA : Heart T U.obj₁) :
    Mono (pull T U.mor₂) := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (fun x : U.obj₃ ⟶ T ↦ U.mor₂ ≫ x)
  intro x y h
  apply sub_eq_zero.mp
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ U hU (x - y)
    (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr h)
  rw [(hA.left 1 (by decide)).elim g 0, comp_zero] at hg
  exact hg

lemma epi_pull (U : Triangle C) (hU : U ∈ distTriang C) (hB : Heart T U.obj₃) :
    Epi (pull T U.mor₁) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang U hU) x
    ((hB.left (-1) (by decide)).elim _ _)
  exact ⟨g, hg.symm⟩

lemma heart_cone (U : Triangle C) (hU : U ∈ distTriang C)
    (hA : Heart T U.obj₁) (hB : Heart T U.obj₂) (he : Epi (pull T U.mor₁)) :
    Heart T U.obj₃ := by
  constructor
  · have : Finite (F T U.obj₂) := hB.fin
    exact Finite.of_injective _ ((ModuleCat.mono_iff_injective _).mp (mono_pull U hU hA))
  intro i hi
  apply sub_zero
  intro f
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ U hU f ((hB.van i hi).elim _ _)
  by_cases e : i = 1
  · subst i
    obtain ⟨g, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
    have sur : Function.Surjective (fun x : U.obj₂ ⟶ T ↦ U.mor₁ ≫ x) :=
      (ModuleCat.epi_iff_surjective _).mp he
    obtain ⟨k, hk⟩ := sur g
    change U.mor₁ ≫ k = g at hk
    subst g
    rw [Functor.map_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hU, zero_comp]
  · rw [(shift_out 1 i (hA.van (i-1) (by omega))).elim g 0, comp_zero]

lemma heart_fiber (U : Triangle C) (hU : U ∈ distTriang C)
    (hA : Heart T U.obj₃) (hB : Heart T U.obj₂) (hm : Mono (pull T U.mor₂)) :
    Heart T U.obj₁ := by
  constructor
  · have : Finite (F T U.obj₂) := hB.fin
    exact Finite.of_surjective _ ((ModuleCat.epi_iff_surjective _).mp (epi_pull U hU hA))
  intro i hi
  by_cases e : i = -1
  · subst i
    have s : Subsingleton (U.obj₁⟦(1 : ℤ)⟧ ⟶ T) := by
      apply sub_zero
      intro f
      have h : U.mor₃ ≫ f = 0 := by
        apply (ModuleCat.mono_iff_injective _).mp hm
        change U.mor₂ ≫ U.mor₃ ≫ f = U.mor₂ ≫ (0 : U.obj₃ ⟶ T)
        rw [← Category.assoc, comp_distTriang_mor_zero₂₃ _ hU, zero_comp, comp_zero]
      obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang U hU) f h
      rw [(hB.left 1 (by decide)).elim k 0] at hk
      exact hk.trans comp_zero
    have s' : Subsingleton (U.obj₁⟦(1 : ℤ)⟧ ⟶ T⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧) :=
      @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl _)
        ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by decide)).app T)) s
    exact (shiftFunctor C (1 : ℤ)).map_injective.subsingleton
  · apply sub_zero
    intro f
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang U hU) f
      ((shift_out (-1) i (hA.van (i - (-1)) (by omega))).elim _ _)
    rw [(hB.van i hi).elim k 0] at hk
    exact hk.trans comp_zero

lemma finite_copies (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderFiniteCoproducts := by
  have : P.IsClosedUnderBinaryCoproducts := by
    constructor
    rintro X ⟨q⟩
    let A := q.diag.obj ⟨WalkingPair.left⟩
    let B := q.diag.obj ⟨WalkingPair.right⟩
    have e : A ⨿ B ≅ X :=
      (HasColimit.isoOfNatIso (diagramIsoPair q.diag)).symm ≪≫
        colimit.isoColimitCocone (F := q.diag) ⟨_, q.isColimit⟩
    apply P.prop_of_iso ((biprod.isoCoprod A B) ≪≫ e)
    exact P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished A B)
      (q.prop_diag_obj _) (q.prop_diag_obj _)
  exact IsClosedUnderFiniteCoproducts.mk'

variable {I : Type} [Finite I]

abbrev copies (A : C) (I : Type) [Finite I] : C := ⨁ fun _ : I ↦ A

lemma prop_copies (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : P A) (I : Type) [Finite I] : P (copies A I) := by
  have := finite_copies P
  exact P.prop_of_iso (biproduct.isoCoproduct (fun _ : I ↦ A)).symm
    (P.prop_coproduct (fun _ ↦ h))

def fCopies (T A : C) (I : Type) [Finite I] :
    F T (copies A I) ≅ ModuleCat.of (End T) (I → (A ⟶ T)) :=
  LinearEquiv.toModuleIso
    (show (copies A I ⟶ T) ≃ₗ[End T] (I → (A ⟶ T)) from
      { toFun := fun f i ↦ biproduct.ι (fun _ : I ↦ A) i ≫ f
        invFun := fun g ↦ biproduct.desc (f := fun _ : I ↦ A) g
        left_inv := fun f ↦ by
          apply biproduct.hom_ext'
          intro i
          rw [biproduct.ι_desc]
        right_inv := fun g ↦ funext (biproduct.ι_desc (f := fun _ : I ↦ A) g)
        map_add' := fun f g ↦ funext fun i ↦ Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun r f ↦ funext fun i ↦ (Category.assoc _ f r).symm })

lemma Heart.copies (h : Heart T A) (I : Type) [Finite I] : Heart T (Tilting.copies A I) := by
  constructor
  · have : Finite (A ⟶ T) := h.fin
    exact Finite.of_injective (fun f : Tilting.copies A I ⟶ T ↦
      fun i ↦ biproduct.ι (fun _ : I ↦ A) i ≫ f)
      (fun f g he ↦ biproduct.hom_ext' f g (congrFun he))
  intro i hi
  exact ⟨fun f g ↦ biproduct.hom_ext' f g fun _ ↦ (h.van i hi).elim _ _⟩

lemma projective_copies (T : C) (I : Type) [Finite I] : Projective (F T (copies T I)) := by
  apply Projective.of_iso (fCopies T T I).symm
  exact (IsProjective.iff_projective _).mp
    (inferInstanceAs (Module.Projective (End T) (I → End T)))

lemma injective_copies (h : Injective (F T A)) (I : Type) [Finite I] :
    Injective (F T (copies A I)) := by
  apply Injective.of_iso (fCopies T A I).symm
  have : Module.Injective (End T) (A ⟶ T) :=
    (Module.injective_iff_injective_object (End T) (A ⟶ T)).mpr h
  exact (Module.injective_iff_injective_object _ _).mp
    (Module.Injective.pi (End T) (fun _ : I ↦ (A ⟶ T)))

lemma copies_shift (i : ℤ) (h : Subsingleton (D ⟶ T⟦i⟧)) :
    Subsingleton (D ⟶ (copies T I)⟦i⟧) := by
  let e := (shiftFunctor C i).mapBiproduct (fun _ : I ↦ T)
  have : Subsingleton (D ⟶ ⨁ ((shiftFunctor C i).obj ∘ (fun _ : I ↦ T))) :=
    ⟨fun f g ↦ biproduct.hom_ext f g fun _ ↦ h.elim _ _⟩
  exact @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl _) e) this

lemma copies_ext {p q : F T (copies T I) ⟶ F T D}
    (h : ∀ i, p.hom (biproduct.π (fun _ : I ↦ T) i) =
      q.hom (biproduct.π (fun _ : I ↦ T) i)) : p = q := by
  let _ := Fintype.ofFinite I
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let t := fun _ : I ↦ T
  have e : x = ∑ i, (show End T from biproduct.ι t i ≫ (x : copies T I ⟶ T)) •
      (show F T (copies T I) from biproduct.π t i) := by
    have d (y : ⨁ t ⟶ T) : y = ∑ i, biproduct.π t i ≫ biproduct.ι t i ≫ y := by
      simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    exact d x
  rw [e, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [map_smul, map_smul, h i])

lemma copies_bijective (T D : C) (I : Type) [Finite I] :
    Function.Bijective (fun f : D ⟶ copies T I ↦ pull T f) := by
  let t := fun _ : I ↦ T
  constructor
  · intro f g h
    exact biproduct.hom_ext f g fun i ↦ congrArg
      (fun p : F T (copies T I) ⟶ F T D ↦ p.hom (biproduct.π t i)) h
  intro p
  refine ⟨biproduct.lift (f := t) (fun i ↦ p.hom (biproduct.π t i)), ?_⟩
  apply copies_ext
  intro i
  exact biproduct.lift_π (f := t) (fun i ↦ p.hom (biproduct.π t i)) i

structure Resolved (T A : C) : Prop where
  neg : ∀ D : C, Heart T D → ∀ i : ℤ, i < 0 → Subsingleton (D ⟶ A⟦i⟧)
  lift : ∀ D : C, Heart T D → Function.Bijective (fun f : D ⟶ A ↦ pull T f)

lemma resolved_copies (T : C) (I : Type) [Finite I] : Resolved T (copies T I) :=
  ⟨fun _ hD i hi ↦ copies_shift i (hD.van i hi.ne), fun D _ ↦ copies_bijective T D I⟩

lemma Resolved.retract (hB : Resolved T B) (r : Retract A B) : Resolved T A := by
  constructor
  · intro D hD i hi
    exact sub_retract (r.map _) (hB.neg D hD i hi)
  intro D hD
  constructor
  · intro f g e
    change pull T f = pull T g at e
    have h : f ≫ r.i = g ≫ r.i := by
      apply (hB.lift D hD).1
      simp only [pull_comp, e]
    simpa using congrArg (fun k ↦ k ≫ r.r) h
  intro p
  obtain ⟨f, hf⟩ := (hB.lift D hD).2 (pull T r.i ≫ p)
  change pull T f = _ at hf
  refine ⟨f ≫ r.r, ?_⟩
  change pull T (f ≫ r.r) = p
  rw [pull_comp, hf, ← Category.assoc, ← pull_comp, r.retract, pull_id, Category.id_comp]

lemma pull_retract (T : C) (r : Retract A B) : Nonempty (Retract (F T A) (F T B)) :=
  ⟨pull T r.r, pull T r.i, by rw [← pull_comp, r.retract, pull_id]⟩

lemma zero_retract (U : Triangle C) (hU : U ∈ distTriang C) (h : U.mor₃ = 0) :
    Nonempty (Retract U.obj₁ U.obj₂) := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang U hU) (𝟙 U.obj₁)
    (by simp [Triangle.invRotate_mor₁, h]; exact zero_comp)
  exact ⟨U.mor₁, g, hg.symm⟩

lemma resolved_step (U : Triangle C) (hU : U ∈ distTriang C)
    (hB : Resolved T U.obj₂) (hX : Resolved T U.obj₃) (he : Epi (pull T U.mor₁)) :
    Resolved T U.obj₁ := by
  constructor
  · intro D hD i hi
    apply mid_shift _ (inv_rot_of_distTriang U hU) i _ (hB.neg D hD i hi)
    exact double (-1) i (-1+i) rfl (hX.neg D hD _ (by omega))
  intro D hD
  constructor
  · intro f g e
    change pull T f = pull T g at e
    have h : f ≫ U.mor₁ = g ≫ U.mor₁ := by
      apply (hB.lift D hD).1
      simp only [pull_comp, e]
    have hz : (f - g) ≫ U.mor₁ = 0 := by
      rw [Preadditive.sub_comp, h, sub_self]
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang U hU) (f - g) hz
    rw [(hX.neg D hD (-1) (by decide)).elim a 0] at ha
    exact sub_eq_zero.mp (ha.trans zero_comp)
  intro p
  obtain ⟨f, hf⟩ := (hB.lift D hD).2 (pull T U.mor₁ ≫ p)
  change pull T f = _ at hf
  have h : f ≫ U.mor₂ = 0 := by
    apply (hX.lift D hD).1
    change pull T (f ≫ U.mor₂) = pull T 0
    rw [pull_comp, hf, ← Category.assoc, ← pull_comp, comp_distTriang_mor_zero₁₂ U hU,
      pull_zero, zero_comp, pull_zero]
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ U hU f h
  rw [pull_comp] at hf
  exact ⟨g, (cancel_epi (pull T U.mor₁)).mp hf⟩

lemma resolve {n : ℕ} (hT : Heart T T) (hA : Heart T A) (hb : Bound T A n) :
    HasProjectiveDimensionLE (F T A) n ∧ Resolved T A := by
  induction n generalizing A
  all_goals
    have : Finite (A ⟶ T) := hA.fin
    let J := A ⟶ T
    let P := copies T J
    let f : A ⟶ P := biproduct.lift (f := fun _ : J ↦ T) (fun x ↦ x)
    have he : Epi (pull T f) := by
      rw [ModuleCat.epi_iff_surjective]
      intro x
      exact ⟨biproduct.π (fun _ : J ↦ T) x,
        biproduct.lift_π (f := fun _ : J ↦ T) (fun x ↦ x) x⟩
    obtain ⟨X, g, h, ht⟩ := Pretriangulated.distinguished_cocone_triangle f
    let U := Triangle.mk f g h
    have hX : Heart T X := heart_cone U ht hA (hT.copies J) he
    have pp : Projective (F T P) := projective_copies T J
    have rp : Resolved T P := resolved_copies T J
  case zero =>
    have hz : Subsingleton (X ⟶ A⟦(1 : ℤ)⟧) :=
      hb X (fun i hi ↦ hX.van i hi.ne') 1 (by decide)
    obtain ⟨r⟩ := zero_retract U ht (hz.elim _ _)
    obtain ⟨s⟩ := pull_retract T r
    have : HasProjectiveDimensionLE (F T P) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp pp
    exact ⟨@Retract.hasProjectiveDimensionLT _ _ _ _ _ s 1 this, rp.retract r⟩
  case succ n ih =>
    have bx : Bound T X n := by
      intro D hD i hi
      apply mid_shift _ (rot_of_distTriang U ht) i
      · exact copies_shift i (hD i (by omega))
      · exact double 1 i (1+i) rfl (hb D hD (1+i) (by omega))
    obtain ⟨px, rx⟩ := ih hX bx
    obtain ⟨_, hs⟩ := short_pull U ht (mono_pull U ht hA) he
    exact ⟨(hs.hasProjectiveDimensionLT_X₃_iff n pp).mpr px, resolved_step U ht rp rx he⟩

abbrev dual (R : Type) [Ring R] [Algebra (ZMod 2) R] : ModuleCat.{0} R :=
  (ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj (ModuleCat.of (ZMod 2) (ZMod 2))

section

variable {R S : Type} [Ring R] [Ring S]

lemma coind_injective (f : R →+* S) (I : ModuleCat.{0} R) [hi : Injective I] :
    Injective ((ModuleCat.coextendScalars f).obj I) := by
  have : (ModuleCat.restrictScalars.{0} f).PreservesMonomorphisms := by
    constructor
    intro X Y g h
    exact (ModuleCat.mono_iff_injective _).2 ((ModuleCat.mono_iff_injective g).1 h)
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (ModuleCat.restrictCoextendScalarsAdj.{0,0,0} f)
  exact (ModuleCat.coextendScalars f).injective_obj_of_injective hi

lemma dual_injective [Algebra (ZMod 2) R] : Injective (dual R) := by
  have : Injective (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    (Module.injective_iff_injective_object _ _).mp (Module.injective_of_isSemisimpleRing _ _)
  exact coind_injective _ _

lemma dual_detect [Algebra (ZMod 2) R] (M N : ModuleCat.{0} R) [Finite M] (e : N ≅ dual R) :
    ∃ (J : Type) (_ : Finite J) (p : M ⟶ ModuleCat.of R (J → N)), Mono p := by
  let k := algebraMap (ZMod 2) R
  let K := ModuleCat.of (ZMod 2) (ZMod 2)
  let Z := (ModuleCat.restrictScalars k).obj M
  let a := ModuleCat.restrictCoextendScalarsAdj.{0,0,0} k
  let J := Module.Dual (ZMod 2) Z
  have : Finite Z := inferInstanceAs (Finite M)
  have fj : Finite J := Finite.of_injective (fun φ : J ↦ (φ : Z → ZMod 2)) DFunLike.coe_injective
  let h (φ : J) : Z ⟶ K := ModuleCat.ofHom (X := Z) (Y := K) φ
  let f (φ : J) : M ⟶ dual R := a.homEquiv M K (h φ)
  let i : M ⟶ ModuleCat.of R (J → N) := ModuleCat.ofHom
    (LinearMap.pi fun φ ↦ (f φ ≫ e.inv).hom)
  refine ⟨J, fj, i, (ModuleCat.mono_iff_injective _).mpr ?_⟩
  intro x y he
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (show Z from x - y)).mp
  intro φ
  have ee : (f φ).hom x = (f φ).hom y :=
    (ModuleCat.mono_iff_injective e.inv).mp inferInstance (congrFun he φ)
  have ee' : ((a.homEquiv M K).symm (f φ)).hom x = ((a.homEquiv M K).symm (f φ)).hom y :=
    congrArg (a.counit.app K).hom ee
  rw [show (a.homEquiv M K).symm (f φ) = h φ from (a.homEquiv M K).symm_apply_apply _] at ee'
  change φ ((x : Z) - (y : Z)) = 0
  exact (map_sub φ (x : Z) (y : Z)).trans (sub_eq_zero.mpr ee')

end

abbrev thick (T : C) := (ObjectProperty.singleton T).triangEnvelope

lemma thick_self (T : C) : thick T T :=
  (ObjectProperty.singleton T).le_triangEnvelope _ (by simp)

lemma resolved_of_thick (hT : Heart T T) (hA : Heart T A) (h : thick T A) :
    Resolved T A := by
  obtain ⟨n, hn⟩ := exists_bound h
  exact (resolve hT hA hn).2

lemma injective_retract (hA : Heart T A) (rA : Resolved T A)
    (rB : Resolved T B) (f : B ⟶ A) (hm : Mono (pull T f)) (hi : Injective (F T A)) :
    Nonempty (Retract A B) := by
  obtain ⟨g, hg⟩ := (rB.lift A hA).2 (Injective.factorThru (𝟙 (F T A)) (pull T f))
  change pull T g = _ at hg
  refine ⟨g, f, ?_⟩
  apply (rA.lift A hA).1
  change pull T (g ≫ f) = pull T (𝟙 A)
  rw [pull_comp, hg, Injective.comp_factorThru, pull_id]

variable [Linear (ZMod 2) C]

lemma approximation (hY : Heart T Y) (hA : Heart T A) (rA : Resolved T A)
    (e : F T Y ≅ dual (End T)) :
    ∃ (J : Type) (_ : Finite J) (f : copies Y J ⟶ A), Mono (pull T f) := by
  have : Finite (F T A) := hA.fin
  obtain ⟨J, fj, p, hp⟩ := dual_detect (F T A) (ModuleCat.of (End T) (Y ⟶ T)) e
  let q : F T A ⟶ F T (copies Y J) := p ≫ (fCopies T Y J).inv
  obtain ⟨f, hf⟩ := (rA.lift _ (hY.copies J)).2 q
  change pull T f = q at hf
  exact ⟨J, fj, f, hf.symm ▸ mono_comp p (fCopies T Y J).inv⟩

lemma recover [IsTriangulated C] {d : ℕ} (hT : Heart T T) (hy : Heart T Y) (hY : thick T Y)
    (e : F T Y ≅ dual (End T)) (hA : Heart T A) (ha : thick T A)
    (hi : HasInjectiveDimensionLT (F T A) (d+1)) : thick Y A := by
  induction d generalizing A
  all_goals
    have rA := resolved_of_thick hT hA ha
    obtain ⟨J, fj, f, hm⟩ := approximation hy hA rA e
    have hB : Heart T (copies Y J) := hy.copies J
    have bt : thick T (copies Y J) := prop_copies (thick T) hY J
    have by' : thick Y (copies Y J) := prop_copies (thick Y) (thick_self Y) J
  case zero =>
    obtain ⟨r⟩ := injective_retract hA rA (resolved_of_thick hT hB bt) f hm
      (injective_iff_hasInjectiveDimensionLT_one.mpr hi)
    exact (thick Y).prop_of_retract r by'
  case succ d ih =>
    obtain ⟨X, g, k, ht⟩ := Pretriangulated.distinguished_cocone_triangle₁ f
    let U := Triangle.mk g f k
    have hX : Heart T X := heart_fiber U ht hA hB hm
    have xt : thick T X := (thick T).ext_of_isTriangulatedClosed₁ U ht bt ha
    obtain ⟨_, hs⟩ := short_pull U ht hm (epi_pull U ht hA)
    have ib : Injective (F T (copies Y J)) :=
      injective_copies (Injective.of_iso e.symm dual_injective) J
    have ix : HasInjectiveDimensionLT (F T X) (d+1) :=
      (hs.hasInjectiveDimensionLT_X₃_iff d ib).mpr hi
    exact (thick Y).ext_of_isTriangulatedClosed₃ U ht (ih hX xt ix) by'

lemma trace_iso {R : Type} [Ring R] [Algebra (ZMod 2) R] [Finite R] (M : ModuleCat.{0} R)
    (t : M →+ ZMod 2) (h₁ : ∀ x : M, x ≠ 0 → ∃ r : R, t (r • x) ≠ 0)
    (h₂ : ∀ r : R, r ≠ 0 → ∃ x : M, t (r • x) ≠ 0) :
    Nonempty (M ≅ dual R) := by
  let k := algebraMap (ZMod 2) R
  let L := (ModuleCat.restrictScalars k).obj (ModuleCat.of R R)
  let Z := (ModuleCat.restrictScalars k).obj M
  let K := ModuleCat.of (ZMod 2) (ZMod 2)
  let e := ModuleCat.CoextendScalars.equiv k K
  let toR : L → R := fun x ↦ x
  let f (x : M) : Module.Dual (ZMod 2) L := AddMonoidHom.toZModLinearMap 2
    { toFun := fun r ↦ t ((toR r) • x)
      map_zero' := by change t ((0 : R) • x) = 0; rw [zero_smul, map_zero]
      map_add' := fun r s ↦ by
        change t (((toR r) + (toR s)) • x) = _
        erw [add_smul, map_add] }
  have fa (x y : M) : f (x+y) = f x + f y := by
    apply LinearMap.ext
    intro r
    change t ((toR r) • (x+y)) = t ((toR r) • x) + t ((toR r) • y)
    erw [smul_add, map_add]
  let q : Z →ₗ[ZMod 2] Module.Dual (ZMod 2) L := AddMonoidHom.toZModLinearMap 2
    { toFun := f
      map_zero' := by
        apply LinearMap.ext
        intro r
        change t ((toR r) • (0 : M)) = 0
        erw [smul_zero, map_zero]
      map_add' := fa }
  have b : Function.Bijective q := by
    constructor
    · apply (injective_iff_map_eq_zero q).mpr
      intro x hx
      by_contra hn
      obtain ⟨r, hr⟩ := h₁ x hn
      exact hr (congrArg (fun g : Module.Dual (ZMod 2) L ↦ g r) hx)
    rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro u hu
    have : Finite L := inferInstanceAs (Finite R)
    have : Module.Finite (ZMod 2) L := Module.Finite.of_finite
    obtain ⟨r, rfl⟩ := (Module.bijective_dual_eval (ZMod 2) L).2 u
    have hz : r = 0 := by
      by_contra hn
      obtain ⟨x, hx⟩ := h₂ r hn
      exact hx ((Submodule.mem_dualAnnihilator _).mp hu _ ⟨x, rfl⟩)
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  let p : M →ₗ[R] dual R :=
    { toFun := fun x ↦ e.symm (f x)
      map_add' := fun x y ↦ by rw [fa x y]; exact map_add e.symm (f x) (f y)
      map_smul' := fun r x ↦ by
        apply e.injective
        rw [map_smul, e.apply_symm_apply (f (r • x)), e.apply_symm_apply (f x)]
        apply LinearMap.ext
        intro s
        exact congrArg t (mul_smul (toR s) r x).symm }
  have bp : Function.Bijective p := e.symm.bijective.comp b
  exact ⟨LinearEquiv.toModuleIso (LinearEquiv.ofBijective p bp)⟩

lemma pair_to_iso [Finite (End T)] (t : (Y ⟶ T) →ₗ[ZMod 2] ZMod 2)
    (h₁ : ∀ f : Y ⟶ T⟦(0 : ℤ)⟧, f ≠ 0 → ∃ g : T⟦(0 : ℤ)⟧ ⟶ T, t (f ≫ g) ≠ 0)
    (h₂ : ∀ g : T⟦(0 : ℤ)⟧ ⟶ T, g ≠ 0 → ∃ f : Y ⟶ T⟦(0 : ℤ)⟧, t (f ≫ g) ≠ 0) :
    Nonempty (F T Y ≅ dual (End T)) := by
  let e := (shiftFunctorZero C ℤ).app T
  apply trace_iso (F T Y) t.toAddMonoidHom
  · change ∀ x : Y ⟶ T, x ≠ 0 → ∃ r : T ⟶ T, t (x ≫ r) ≠ 0
    intro x hx
    obtain ⟨g, hg⟩ := h₁ (x ≫ e.inv) (by
      intro h
      exact hx ((cancel_mono e.inv).mp (h.trans zero_comp.symm)))
    exact ⟨e.inv ≫ g, by rwa [← Category.assoc]⟩
  · change ∀ r : T ⟶ T, r ≠ 0 → ∃ x : Y ⟶ T, t (x ≫ r) ≠ 0
    intro r hr
    obtain ⟨f, hf⟩ := h₂ (e.hom ≫ r) (by
      intro h
      exact hr ((cancel_epi e.hom).mp (h.trans comp_zero.symm)))
    exact ⟨f ≫ e.hom, by rwa [Category.assoc]⟩

theorem extract [IsTriangulated C] [Finite (End T)] (hy : thick T Y) (hn : ¬ thick Y T)
    (hv : ∀ i : ℤ, i ≠ 0 → Subsingleton (T ⟶ T⟦i⟧))
    (t : (Y ⟶ T) →ₗ[ZMod 2] ZMod 2)
    (ht : ∀ i : ℤ,
      (∀ f : Y ⟶ T⟦i⟧, f ≠ 0 → ∃ g : T⟦i⟧ ⟶ T, t (f ≫ g) ≠ 0) ∧
      (∀ g : T⟦i⟧ ⟶ T, g ≠ 0 → ∃ f : Y ⟶ T⟦i⟧, t (f ≫ g) ≠ 0)) :
    ∃ d : ℕ, HasProjectiveDimensionLE (dual (End T)) d ∧
      ¬ HasInjectiveDimensionLT (ModuleCat.of (End T) (End T)) (d+1) := by
  have hT : Heart T T := ⟨inferInstanceAs (Finite (End T)), hv⟩
  obtain ⟨e⟩ := pair_to_iso t (ht 0).1 (ht 0).2
  have hY : Heart T Y := by
    constructor
    · let k := algebraMap (ZMod 2) (End T)
      let L := (ModuleCat.restrictScalars k).obj (ModuleCat.of (End T) (End T))
      let K := ModuleCat.of (ZMod 2) (ZMod 2)
      let E := ModuleCat.CoextendScalars.equiv k K
      have : Finite L := inferInstanceAs (Finite (End T))
      have : Finite K := inferInstanceAs (Finite (ZMod 2))
      have : Finite (L →ₗ[ZMod 2] K) := Finite.of_injective
        (fun g : L →ₗ[ZMod 2] K ↦ (g : L → K)) DFunLike.coe_injective
      have : Finite (dual (End T)) := Finite.of_injective E E.injective
      exact Finite.of_injective _ ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
    intro i hi
    apply sub_zero
    intro f
    by_contra h
    obtain ⟨g, hg⟩ := (ht i).1 f h
    rw [(hT.left i hi).elim g 0, comp_zero, map_zero] at hg
    exact hg rfl
  obtain ⟨d, hd⟩ := exists_bound hy
  obtain ⟨hp, _⟩ := resolve hT hY hd
  refine ⟨d, ?_, fun hi ↦ hn (recover hT hY hy e hT (thick_self T) hi)⟩
  have r : Retract (dual (End T)) (F T Y) := ⟨e.inv, e.hom, e.inv_hom_id⟩
  exact r.hasProjectiveDimensionLT (d+1)

end Tilting
end

theorem OMA.solution : OMA.R_mo_280351_R1_H1_R1.H3 := by
  rintro ⟨C, c, p, l, z, b, T, Y, h, _, hy, hn, hv, t, ht⟩
  obtain ⟨d, hd, hi⟩ := Tilting.extract hy hn (fun i e ↦ hv i (by omega)) t ht
  exact ⟨End T, inferInstance, inferInstance, h, d, hd, hi⟩
