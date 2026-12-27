import OMAReductions.R_mo_280351_R1_H1_R1

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty Opposite

noncomputable section
namespace Ampl

variable {C : Type} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {T A B D X Y : C}


abbrev k := ZMod 2

variable [Linear k C]

abbrev Tr (Y T : C) := Module.Dual k (Y ⟶ T)

def paired (t : Tr Y T) (X : C) : (Y ⟶ X) →ₗ[k] Module.Dual k (X ⟶ T) :=
  (LinearMap.compRight k t).comp (Linear.comp Y X T)

def Perfect (t : Tr Y T) (X : C) : Prop := Function.Bijective (paired t X)

variable {t : Tr Y T}

lemma paired_app (t : Tr Y T) (f : Y ⟶ X) (g : X ⟶ T) :
    paired t X f g = t (f ≫ g) := rfl

lemma perfect_of_nonzero [Finite (X ⟶ T)]
    (h₁ : ∀ f : Y ⟶ X, f ≠ 0 → ∃ g : X ⟶ T, t (f ≫ g) ≠ 0)
    (h₂ : ∀ g : X ⟶ T, g ≠ 0 → ∃ f : Y ⟶ X, t (f ≫ g) ≠ 0) :
    Perfect t X := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    obtain ⟨g, hg⟩ := h₁ f hn
    exact hg (congrArg (fun u : Module.Dual k (X ⟶ T) ↦ u g) hf)
  rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro u hu
  have : Module.Finite k (X ⟶ T) := Module.Finite.of_finite
  obtain ⟨g, rfl⟩ := (Module.bijective_dual_eval k (X ⟶ T)).2 u
  have hz : g = 0 := by
    by_contra hn
    obtain ⟨f, hf⟩ := h₂ g hn
    exact hf ((Submodule.mem_dualAnnihilator _).mp hu _ ⟨f, rfl⟩)
  rw [hz, map_zero]
  exact Submodule.zero_mem _

lemma Perfect.left (h : Perfect t X) (f : Y ⟶ X) (hf : ∀ g, t (f ≫ g) = 0) : f = 0 := by
  apply h.1
  rw [map_zero]
  exact LinearMap.ext hf

lemma Perfect.right (h : Perfect t X) (g : X ⟶ T) (hg : ∀ f, t (f ≫ g) = 0) : g = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k g).mp
  intro φ
  obtain ⟨f, rfl⟩ := h.2 φ
  exact hg f

abbrev l (g : A ⟶ B) (X : C) : (B ⟶ X) →ₗ[k] (A ⟶ X) := Linear.leftComp k X g
abbrev r (g : A ⟶ B) (X : C) : (X ⟶ A) →ₗ[k] (X ⟶ B) := Linear.rightComp k X g

lemma lex (U : Triangle C) (h : U ∈ distTriang C) (X : C) :
    Function.Exact (l U.mor₂ X) (l U.mor₁ X) := by
  intro f
  exact ⟨fun hf ↦ (Triangle.yoneda_exact₂ U h f hf).imp fun _ e ↦ e.symm,
    by rintro ⟨g, rfl⟩; exact (Category.assoc _ _ g).symm.trans (by rw [comp_distTriang_mor_zero₁₂ U h, zero_comp])⟩

lemma rex (U : Triangle C) (h : U ∈ distTriang C) (X : C) :
    Function.Exact (r U.mor₁ X) (r U.mor₂ X) := by
  intro f
  exact ⟨fun hf ↦ (Triangle.coyoneda_exact₂ U h f hf).imp fun _ e ↦ e.symm,
    by rintro ⟨g, rfl⟩; exact (Category.assoc g _ _).trans (by rw [comp_distTriang_mor_zero₁₂ U h, comp_zero])⟩

lemma dex {M N O : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
    [Module k M] [Module k N] [Module k O] {f : M →ₗ[k] N} {g : N →ₗ[k] O}
    (h : Function.Exact f g) : Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.exact_iff.mp h]

lemma pnat (t : Tr Y T) (f : A ⟶ B) :
    (l f T).dualMap.comp (paired t A) = (paired t B).comp (r f Y) := by
  exact LinearMap.ext (fun z ↦ LinearMap.ext fun w ↦ congrArg t (Category.assoc z f w).symm)

lemma test_mid (U : Triangle C) (h : U ∈ distTriang C)
    (h₀ : Perfect t U.invRotate.obj₁) (h₁ : Perfect t U.obj₁)
    (h₃ : Perfect t U.obj₃) (h₄ : Perfect t U.rotate.obj₃) : Perfect t U.obj₂ := by
  have h' := inv_rot_of_distTriang U h
  have h'' := rot_of_distTriang U h
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _ (pnat t U.invRotate.mor₁) (pnat t U.mor₁) (pnat t U.mor₂)
    (pnat t U.mor₃) (rex _ h' Y) (rex _ h Y) (rex _ h'' Y)
    (dex (lex _ h' T)) (dex (lex _ h T)) (dex (lex _ h'' T)) h₀.2 h₁ h₃ h₄.1

lemma Perfect.retract (h : Perfect t B) (s : Retract A B) : Perfect t A := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have eq : f ≫ s.i = 0 := by
      apply h.left
      intro g
      rw [Category.assoc]
      exact congrArg (fun u : Module.Dual k (A ⟶ T) ↦ u (s.i ≫ g)) hf
    simpa using congrArg (fun v ↦ v ≫ s.r) eq
  intro z
  obtain ⟨f, hf⟩ := h.2 (z.comp (l s.i T))
  refine ⟨f ≫ s.r, LinearMap.ext fun g ↦ ?_⟩
  rw [paired_app, Category.assoc, ← paired_app, hf]
  change z (s.i ≫ s.r ≫ g) = z g
  simp

lemma Perfect.iso (h : Perfect t A) (e : A ≅ B) : Perfect t B :=
  h.retract (Retract.ofIso e.symm)

lemma perfect_zero (t : Tr Y T) (h : IsZero X) : Perfect t X := by
  constructor
  · exact fun _ _ _ ↦ h.eq_of_tgt _ _
  intro z
  refine ⟨0, LinearMap.ext fun g ↦ ?_⟩
  rw [h.eq_of_src g 0, map_zero, map_zero]

def tests (t : Tr Y T) : ObjectProperty C := fun X ↦ ∀ i : ℤ, Perfect t (X⟦i⟧)

instance (t : Tr Y T) : (tests t).IsStableUnderRetracts where
  of_retract s h := fun i ↦ (h i).retract (s.map (shiftFunctor C i))

instance (t : Tr Y T) : (tests t).IsTriangulated where
  exists_zero := ⟨_, isZero_zero C, fun i ↦ perfect_zero t
    ((shiftFunctor C i).map_isZero (isZero_zero C))⟩
  isStableUnderShiftBy j := by
    constructor
    exact fun A h i ↦ (h (j+i)).iso ((shiftFunctorAdd C j i).app A)
  ext₂' U hU h₁ h₃ := by
    refine ⟨U.obj₂, fun i ↦ ?_, ⟨Iso.refl _⟩⟩
    exact test_mid _ (Triangle.shift_distinguished U hU i)
      ((h₃ (i + (-1))).iso ((shiftFunctorAdd C i (-1)).app _)) (h₁ i) (h₃ i)
      ((h₁ (i + 1)).iso ((shiftFunctorAdd C i 1).app _))

lemma tests_at (h : tests t X) : Perfect t X :=
  (h 0).iso ((shiftFunctorZero C ℤ).app X)

section

variable {E : Type} [SmallCategory E] [Preadditive E] [Linear k E]
variable (G : C ⥤ E) [G.Additive] [G.Full] [G.Faithful]

def transport (G : C ⥤ E) [G.Additive] [G.Full] [G.Faithful] (X Y : C) :
    (X ⟶ Y) ≃ₗ[k] (G.obj X ⟶ G.obj Y) :=
  LinearEquiv.ofBijective (AddMonoidHom.toZModLinearMap 2 G.mapAddHom)
    ⟨G.map_injective, G.map_surjective⟩

def move (t : Tr Y T) : Tr (G.obj Y) (G.obj T) :=
  t.comp (transport G Y T).symm.toLinearMap

lemma move_map (t : Tr Y T) (f : Y ⟶ T) : move G t (G.map f) = t f :=
  congrArg t ((transport G Y T).symm_apply_apply f)

variable [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]

lemma Perfect.move (h : Perfect t X) : Perfect (Ampl.move G t) (G.obj X) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    obtain ⟨f, rfl⟩ := G.map_surjective f
    suffices f = 0 by rw [this, G.map_zero]
    apply h.left
    intro g
    rw [← move_map G, G.map_comp]
    exact congrArg (fun u : Tr (G.obj X) (G.obj T) ↦ u (G.map g)) hf
  intro z
  obtain ⟨f, hf⟩ := h.2 (z.comp (transport G X T).toLinearMap)
  refine ⟨G.map f, LinearMap.ext fun g ↦ ?_⟩
  obtain ⟨g, rfl⟩ := G.map_surjective g
  rw [paired_app, ← G.map_comp, move_map, ← paired_app, hf]
  rfl

end

abbrev trShift (t : Tr Y T) (i : ℤ) : Tr (Y⟦i⟧) (T⟦i⟧) :=
  move (shiftFunctor C i) t

variable {A' B' D' : C}

def Compat (a : Tr A' A) (b : Tr B' B) (f : A ⟶ B) (f' : A' ⟶ B') : Prop :=
  ∀ z : B' ⟶ A, b (z ≫ f) = a (f' ≫ z)

lemma Compat.sq {a : Tr A' A} {b : Tr B' B} {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : Compat a b f f') (X : C) :
    (r f X).dualMap.comp (paired b X) = (paired a X).comp (l f' X) := by
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro w
  change b (z ≫ w ≫ f) = a ((f' ≫ z) ≫ w)
  rw [← Category.assoc, h, Category.assoc]

lemma inv_compat {a : Tr A' A} {c : Tr D' D} {δ : D ⟶ A⟦(1 : ℤ)⟧}
    {δ' : D' ⟶ A'⟦(1 : ℤ)⟧} (h : Compat c (trShift a 1) δ δ') :
    Compat (trShift c (-1)) a
      (-δ⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app _)
      (-δ'⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app _) := by
  intro z
  let η (V : C) : V⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ ≅ V :=
    ((shiftEquiv C (1 : ℤ)).unitIso.app V).symm
  change a (z ≫ (-δ⟦(-1 : ℤ)⟧' ≫ (η A).hom)) =
    move (shiftFunctor C (-1 : ℤ)) c ((-δ'⟦(-1 : ℤ)⟧' ≫ (η A').hom) ≫ z)
  obtain ⟨g, hg⟩ := (shiftFunctor C (-1 : ℤ)).map_surjective ((η A').hom ≫ z)
      (X := A'⟦(1 : ℤ)⟧) (Y := D)
  have hg' : z = (η A').inv ≫ g⟦(-1 : ℤ)⟧' := by
    rw [hg, Iso.inv_hom_id_assoc]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, map_neg]
  rw [ Category.assoc _ _ z, ← hg,
    ← Functor.map_comp, move_map, hg', Category.assoc, ← Category.assoc _ _ (η A).hom,
    ← Functor.map_comp]
  obtain ⟨x, hx⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (g ≫ δ) (X := A') (Y := A)
  have e : (g ≫ δ)⟦(-1 : ℤ)⟧' = (η A').hom ≫ x ≫ (η A).inv := by
    rw [← hx, shift_shift_neg']
    rfl
  have h' := h g
  rw [← hx, move_map] at h'
  rw [e, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, h']

lemma compatibility (U V : Triangle C) (h : U ∈ distTriang C) (h' : V ∈ distTriang C)
    {a : Tr V.obj₁ U.obj₁} {c : Tr V.obj₃ U.obj₃}
    (hc : Compat c (trShift a 1) U.mor₃ V.mor₃) :
    ∃ b : Tr V.obj₂ U.obj₂, Compat a b U.mor₁ V.mor₁ ∧ Compat b c U.mor₂ V.mor₂ := by
  let f := (r U.mor₁ V.obj₂).coprod (-(l V.mor₂ U.obj₂))
  let g := (a.comp (l V.mor₁ U.obj₁)).coprod (-(c.comp (r U.mor₂ V.obj₃)))
  have hfg : g ∈ f.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨z, w⟩ hz
    change z ≫ U.mor₁ + -(V.mor₂ ≫ w) = 0 at hz
    change a (V.mor₁ ≫ z) + -c (w ≫ U.mor₂) = 0
    obtain ⟨y, e, d⟩ := Pretriangulated.complete_distinguished_triangle_morphism
      V.rotate U (rot_of_distTriang V h') h z w (eq_of_sub_eq_zero (by
        rw [sub_eq_add_neg]; exact hz)).symm
    change V.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃ at y
    change V.mor₃ ≫ y = w ≫ U.mor₂ at e
    change (-V.mor₁⟦(1 : ℤ)⟧') ≫ z⟦(1 : ℤ)⟧' = y ≫ U.mor₃ at d
    rw [← e, ← hc y, ← d, Preadditive.neg_comp, ← Functor.map_comp, map_neg, move_map,
      ZMod.neg_eq_self_mod_two (a _), add_neg_cancel]
  obtain ⟨b, hb⟩ := hfg
  refine ⟨b, fun z ↦ ?_, fun w ↦ ?_⟩
  · have e := DFunLike.congr_fun hb (z, 0)
    change b (z ≫ U.mor₁ + -(V.mor₂ ≫ 0)) = a (V.mor₁ ≫ z) + -c (0 ≫ U.mor₂) at e
    simpa using e
  · have e := DFunLike.congr_fun hb (0, w)
    change b (0 ≫ U.mor₁ + -(V.mor₂ ≫ w)) = a (V.mor₁ ≫ 0) + -c (w ≫ U.mor₂) at e
    simpa using e.symm

lemma perfect_target (U V : Triangle C) (h : U ∈ distTriang C) (h' : V ∈ distTriang C)
    {a : Tr V.obj₁ U.obj₁} {c : Tr V.obj₃ U.obj₃} {b : Tr V.obj₂ U.obj₂}
    (h₁ : Compat a b U.mor₁ V.mor₁) (h₂ : Compat b c U.mor₂ V.mor₂)
    (h₃ : Compat c (trShift a 1) U.mor₃ V.mor₃)
    (p₀ : Perfect (trShift a 1) X) (p₁ : Perfect c X) (p₃ : Perfect a X)
    (p₄ : Perfect (trShift c (-1)) X) : Perfect b X := by
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _ (h₃.sq X) (h₂.sq X) (h₁.sq X) ((inv_compat h₃).sq X)
    (lex _ (rot_of_distTriang V h') X) (lex _ h' X) (lex _ (inv_rot_of_distTriang V h') X)
    (dex (rex _ (rot_of_distTriang U h) X)) (dex (rex _ h X))
    (dex (rex _ (inv_rot_of_distTriang U h) X)) p₀.2 p₁ p₃ p₄.1

variable {P Q : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

def On (P : ObjectProperty C) (t : Tr Y T) := ∀ X : C, P X → Perfect t X

lemma On.shift (h : On P t) (i : ℤ) : On P (trShift t i) := by
  intro X hX
  have h' : P (X⟦-i⟧) := P.le_shift (-i) X hX
  exact ((h _ h').move (shiftFunctor C i)).iso ((shiftEquiv C i).counitIso.app X)

def Represents (P Q : ObjectProperty C) : ObjectProperty C := fun T ↦
  ∃ Y : C, Q Y ∧ ∃ t : Tr Y T, On P t

variable [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

lemma Represents.shift (h : Represents P Q T) (i : ℤ) : Represents P Q (T⟦i⟧) := by
  obtain ⟨Y, hY, t, ht⟩ := h
  exact ⟨_, Q.le_shift i Y hY, trShift t i, ht.shift i⟩

lemma traces_mid (pq : Q ≤ P) (U : Triangle C) (h : U ∈ distTriang C)
    (h₁ : Represents P Q U.obj₁) (h₃ : Represents P Q U.obj₃) :
    Represents P Q U.obj₂ := by
  obtain ⟨A', hA, a, ha⟩ := h₁
  obtain ⟨D', hD, c, hc⟩ := h₃
  have hz : P (A'⟦(1 : ℤ)⟧) := P.le_shift (1 : ℤ) A' (pq _ hA)
  obtain ⟨δ', hδ⟩ := (hc _ hz).2 ((trShift a 1).comp (r U.mor₃ (A'⟦(1 : ℤ)⟧)))
  have he : Compat c (trShift a 1) U.mor₃ δ' := fun z ↦ (DFunLike.congr_fun hδ z).symm
  obtain ⟨B', f, g, hv⟩ := Pretriangulated.distinguished_cocone_triangle₂ δ'
  let V := Triangle.mk f g δ'
  obtain ⟨b, h₁, h₂⟩ := compatibility U V h hv he
  refine ⟨B', Q.ext_of_isTriangulatedClosed₂ V hv hA hD, b, fun X hX ↦ ?_⟩
  exact perfect_target U V h hv h₁ h₂ he (ha.shift 1 X hX) (hc X hX) (ha X hX)
    (hc.shift (-1) X hX)

instance : (Represents P Q).IsClosedUnderIsomorphisms where
  of_iso {A B} e h := by
    obtain ⟨D, hd, a, ha⟩ := h
    refine ⟨D, hd, a.comp (r e.inv D), fun X hx ↦ ?_⟩
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro f hf
      apply (ha X hx).left
      intro g
      have hz := DFunLike.congr_fun hf (g ≫ e.hom)
      change a ((f ≫ g ≫ e.hom) ≫ e.inv) = 0 at hz
      simpa using hz
    intro z
    obtain ⟨f, hf⟩ := (ha X hx).2 (z.comp (r e.hom X))
    refine ⟨f, LinearMap.ext fun g ↦ ?_⟩
    change a ((f ≫ g) ≫ e.inv) = z g
    rw [Category.assoc, ← paired_app, hf]
    change z ((g ≫ e.inv) ≫ e.hom) = z g
    simp

lemma rep_tri (pq : Q ≤ P) : (Represents P Q).IsTriangulated where
  exists_zero := by
    refine ⟨_, isZero_zero C, _, Q.prop_zero, 0, fun X _ ↦ ?_⟩
    constructor
    · exact fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _
    intro z
    refine ⟨0, LinearMap.ext fun g ↦ ?_⟩
    rw [(isZero_zero C).eq_of_tgt g 0, map_zero, map_zero]
  isStableUnderShiftBy i := ⟨fun _ h ↦ Represents.shift h i⟩
  ext₂' U h h₁ h₃ := ⟨_, traces_mid pq U h h₁ h₃, ⟨Iso.refl _⟩⟩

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

lemma prop_sum {f : I → C} (h : ∀ i, P (f i)) : P (⨁ f) := by
  have := finite_copies P
  exact P.prop_of_iso (biproduct.isoCoproduct f).symm (P.prop_coproduct h)

lemma prop_pair (ha : P A) (hb : P B) : P (A ⊞ B) :=
  P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished A B) ha hb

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


lemma finite_ex {M N O : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
    [Module k M] [Module k N] [Module k O] {f : M →ₗ[k] N} {g : N →ₗ[k] O}
    (h : Function.Exact f g) [Finite M] [Finite O] : Finite N := by
  have : Module.Finite k M := Module.Finite.of_finite
  have : Module.Finite k g.range := Module.Finite.of_finite
  have ex : Function.Exact f g.rangeRestrict := by
    intro x
    rw [← h x, Subtype.ext_iff]
    rfl
  have := Module.Finite.of_exact ex g.surjective_rangeRestrict
  exact Module.finite_of_finite k

def asLeft (Y : C) : ObjectProperty C := fun X ↦ ∀ i : ℤ, Finite (X ⟶ Y⟦i⟧)
def asRight (X : C) : ObjectProperty C := fun Y ↦ ∀ i : ℤ, Finite (X ⟶ Y⟦i⟧)

def shl (X Y : C) (i : ℤ) : (X⟦i⟧ ⟶ Y) ≃ (X ⟶ Y⟦-i⟧) :=
  (shiftEquiv C i).toAdjunction.homEquiv X Y

def lr (X Y : C) (i j : ℤ) : (X⟦i⟧ ⟶ Y⟦j⟧) ≃ (X ⟶ Y⟦j-i⟧) :=
  (shl X _ i).trans (Iso.homCongr (Iso.refl X)
    ((shiftFunctorAdd' C j (-i) (j-i) (by omega)).app Y).symm)

instance (Y : C) : (asLeft Y).IsStableUnderRetracts where
  of_retract s h := by
    intro i
    have := h i
    apply Finite.of_injective (l s.r (Y⟦i⟧))
    intro f g e
    have he := congrArg (fun v ↦ s.i ≫ v) e
    change s.i ≫ s.r ≫ f = s.i ≫ s.r ≫ g at he
    simpa using he

instance (X : C) : (asRight X).IsStableUnderRetracts where
  of_retract s h := by
    intro i
    have := h i
    let a := s.map (shiftFunctor C i)
    apply Finite.of_injective (r a.i X)
    intro f g e
    have he := congrArg (fun v ↦ v ≫ a.r) e
    change (f ≫ a.i) ≫ a.r = (g ≫ a.i) ≫ a.r at he
    simpa only [Category.assoc, a.retract, Category.comp_id] using he

open scoped ZeroObject

instance (Y : C) : (asLeft Y).IsTriangulated where
  exists_zero := by
    refine ⟨_, isZero_zero C, fun i ↦ ?_⟩
    have : Subsingleton ((0 : C) ⟶ Y⟦i⟧) := ⟨(isZero_zero C).eq_of_src⟩
    infer_instance
  isStableUnderShiftBy j := by
    constructor
    exact fun X h i ↦ @Finite.of_injective _ _ (h (i-j)) _ (lr X Y j i).injective
  ext₂' U h h₁ h₃ := by
    refine ⟨U.obj₂, fun i ↦ ?_, ⟨Iso.refl _⟩⟩
    have := h₁ i
    have := h₃ i
    exact finite_ex (lex U h (Y⟦i⟧))

instance (X : C) : (asRight X).IsTriangulated where
  exists_zero := by
    refine ⟨_, isZero_zero C, fun i ↦ ?_⟩
    have : Subsingleton (X ⟶ (0 : C)⟦i⟧) :=
      ⟨((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt⟩
    infer_instance
  isStableUnderShiftBy j := by
    constructor
    intro Y h i
    have := h (j+i)
    exact Finite.of_injective _ (Iso.homCongr (Iso.refl X)
      ((shiftFunctorAdd C j i).app Y).symm).injective
  ext₂' U h h₁ h₃ := by
    refine ⟨U.obj₂, fun i ↦ ?_, ⟨Iso.refl _⟩⟩
    have : Finite (X ⟶ (U⟦i⟧).obj₁) := h₁ i
    have : Finite (X ⟶ (U⟦i⟧).obj₃) := h₃ i
    exact finite_ex (rex _ (Triangle.shift_distinguished U h i) X)

lemma finite_thick {S : ObjectProperty C}
    (h : ∀ X, S X → ∀ Y, S Y → ∀ i : ℤ, Finite (X ⟶ Y⟦i⟧))
    (hx : S.triangEnvelope X) (hy : S.triangEnvelope Y) (i : ℤ) : Finite (X ⟶ Y⟦i⟧) := by
  have p (D : C) (hd : S D) : asRight D Y :=
    ((triangEnvelope_le_iff S (Q := asRight D)).mpr (h D hd)) Y hy
  exact ((triangEnvelope_le_iff S (Q := asLeft Y)).mpr p X hx) i

def trPull {D : C} {u : D ⟶ Y} (hu : Function.Bijective (l u T)) (t : Tr Y T) : Tr D T :=
  t.comp (LinearEquiv.ofBijective (l u T) hu).symm.toLinearMap

lemma Perfect.precompose {u : A ⟶ Y} (h : Perfect t X)
    (hu : Function.Bijective (l u T)) (hx : Function.Bijective (l u X)) :
    Perfect (trPull hu t) X := by
  apply (Function.Bijective.of_comp_iff _ hx).mp
  have e : paired (trPull hu t) X ∘ (l u X) = ⇑(paired t X) := by
    funext f
    apply LinearMap.ext
    intro g
    change t ((LinearEquiv.ofBijective (l u T) hu).symm ((u ≫ f) ≫ g)) = t (f ≫ g)
    rw [Category.assoc]
    exact congrArg t (LinearEquiv.ofBijective_symm_apply_apply (f := l u T) (f ≫ g))
  rw [e]
  exact h

lemma Perfect.restrict {u : A ⟶ X} (h : Perfect t X)
    (hu : Function.Bijective (l u T)) (hy : Function.Bijective (r u Y)) : Perfect t A := by
  have b : Function.Bijective (l u T).dualMap :=
    ⟨LinearMap.dualMap_injective_iff.mpr hu.2, LinearMap.dualMap_surjective_iff.mpr hu.1⟩
  apply (Function.Bijective.of_comp_iff' b _).mp
  change Function.Bijective ((l u T).dualMap.comp (paired t A))
  rw [pnat]
  change Function.Bijective (paired t X ∘ r u Y)
  exact Function.Bijective.comp h hy

lemma surj_fiber (U : Triangle C) (h : U ∈ distTriang C)
    (hi : Function.Injective (l U.mor₂ (X⟦(1 : ℤ)⟧))) : Function.Surjective (l U.mor₁ X) := by
  intro z
  have he : U.mor₃ ≫ z⟦(1 : ℤ)⟧' = 0 := by
    apply hi
    rw [map_zero]
    exact (Category.assoc U.mor₂ U.mor₃ _).symm.trans (by
      rw [comp_distTriang_mor_zero₂₃ U h, zero_comp])
  obtain ⟨q, hq⟩ := Triangle.yoneda_exact₃ U.rotate (rot_of_distTriang U h) (z⟦(1 : ℤ)⟧') he
  change U.obj₂⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧ at q
  change z⟦(1 : ℤ)⟧' = (-U.mor₁⟦(1 : ℤ)⟧') ≫ q at hq
  obtain ⟨f, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective q (X := U.obj₂) (Y := X)
  refine ⟨f, (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
  change (U.mor₁ ≫ f)⟦(1 : ℤ)⟧' = z⟦(1 : ℤ)⟧'
  rw [Functor.map_comp, hq, ZModModule.neg_eq_self]

lemma fiber_vanish (U : Triangle C) (h : U ∈ distTriang C)
    (hp : Function.Surjective (l U.mor₂ X))
    (hi : Function.Injective (l U.mor₂ (X⟦(1 : ℤ)⟧))) : Subsingleton (U.obj₁ ⟶ X) := by
  apply sub_zero
  intro f
  obtain ⟨g, rfl⟩ := surj_fiber U h hi f
  obtain ⟨u, hu⟩ := hp g
  exact (lex U h X _).mpr ⟨u, hu⟩

lemma fiber_bij (U : Triangle C) (h : U ∈ distTriang C)
    (hp : Subsingleton (U.obj₃ ⟶ X)) (hi : Subsingleton (U.obj₃ ⟶ X⟦(1 : ℤ)⟧)) :
    Function.Bijective (l U.mor₁ X) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, surj_fiber U h (fun _ _ _ ↦ hi.elim _ _)⟩
  intro f hf
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ U h f hf
  rw [hp.elim g 0, comp_zero]

lemma l_sum {F G : I → C} {q : ∀ j, F j ⟶ G j}
    (h : ∀ j, Function.Bijective (l (q j) X)) :
    Function.Bijective (l (biproduct.map q) X) := by
  constructor
  · intro f g e
    apply biproduct.hom_ext'
    intro j
    apply (h j).1
    change q j ≫ biproduct.ι G j ≫ f = q j ≫ biproduct.ι G j ≫ g
    rw [← biproduct.ι_map_assoc, ← biproduct.ι_map_assoc]
    exact congrArg (fun v ↦ biproduct.ι F j ≫ v) e
  intro z
  choose a ha using fun j ↦ (h j).2 (biproduct.ι F j ≫ z)
  refine ⟨biproduct.desc a, biproduct.hom_ext' _ _ fun j ↦ ?_⟩
  change biproduct.ι F j ≫ biproduct.map q ≫ biproduct.desc a = _
  rw [biproduct.ι_map_assoc, biproduct.ι_desc]
  exact ha j

lemma sum_sub {F : I → C} (h : ∀ j, Subsingleton (F j ⟶ X)) :
    Subsingleton ((⨁ F) ⟶ X) :=
  ⟨fun f g ↦ biproduct.hom_ext' f g fun j ↦ (h j).elim _ _⟩

section

variable {z : D ⟶ Y ⊞ A} {p : Y ⟶ B} {q : A ⟶ B} {δ : B ⟶ D⟦(1 : ℤ)⟧}
variable (h : Triangle.mk z (biprod.desc p q) δ ∈ distTriang C)

include h in
lemma square_fst (h₀ : Function.Bijective (l q X))
    (h₁ : Function.Injective (l q (X⟦(1 : ℤ)⟧))) :
    Function.Bijective (l (z ≫ biprod.fst) X) := by
  let U := Triangle.mk z (biprod.desc p q) δ
  have ze : z ≫ biprod.desc p q = 0 := comp_distTriang_mor_zero₁₂ U h
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    change (z ≫ biprod.fst) ≫ f = 0 at hf
    rw [Category.assoc] at hf
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ U h (biprod.fst ≫ f) hf
    change B ⟶ X at g
    change biprod.fst ≫ f = biprod.desc p q ≫ g at hg
    have eg : g = 0 := by
      apply h₀.1
      rw [map_zero]
      change q ≫ g = 0
      simpa using (congrArg (fun v ↦ biprod.inr ≫ v) hg).symm
    rw [eg, comp_zero] at hg
    simpa using congrArg (fun v ↦ biprod.inl ≫ v) hg
  intro f
  have hi : Function.Injective (l (biprod.desc p q) (X⟦(1 : ℤ)⟧)) := by
    intro g u e
    apply h₁
    change biprod.desc p q ≫ g = biprod.desc p q ≫ u at e
    change q ≫ g = q ≫ u
    simpa using congrArg (fun v ↦ biprod.inr ≫ v) e
  obtain ⟨g, hg⟩ := surj_fiber U h hi f
  change Y ⊞ A ⟶ X at g
  change z ≫ g = f at hg
  obtain ⟨u, hu⟩ := h₀.2 (biprod.inr ≫ g)
  change q ≫ u = biprod.inr ≫ g at hu
  have ev : biprod.fst ≫ (biprod.inl ≫ g - p ≫ u) = g - biprod.desc p q ≫ u := by
    apply biprod.hom_ext' <;> simp [Preadditive.comp_sub, hu]
  refine ⟨biprod.inl ≫ g - p ≫ u, ?_⟩
  change (z ≫ biprod.fst) ≫ _ = f
  rw [Category.assoc, ev, Preadditive.comp_sub, ← Category.assoc z (biprod.desc p q),
    ze, zero_comp, _root_.sub_zero, hg]

include h in
lemma square_snd (h₀ : Subsingleton (B ⟶ X)) (h₁ : Subsingleton (B ⟶ X⟦(1 : ℤ)⟧))
    (hy : Subsingleton (Y ⟶ X)) :
    Function.Bijective (l (z ≫ biprod.snd) X) := by
  have b := fiber_bij _ h h₀ h₁
  have c : Function.Bijective (l (biprod.snd : Y ⊞ A ⟶ A) X) := by
    constructor
    · intro f g e
      change biprod.snd ≫ f = biprod.snd ≫ g at e
      simpa using congrArg (fun v ↦ biprod.inr ≫ v) e
    intro f
    refine ⟨biprod.inr ≫ f, biprod.hom_ext' _ _ (hy.elim _ _) ?_⟩
    change biprod.inr ≫ biprod.snd ≫ _ = _
    simp
  have e : ⇑(l (z ≫ biprod.snd) X) =
      l z X ∘ (l (biprod.snd : Y ⊞ A ⟶ A) X) := funext fun f ↦ Category.assoc _ _ _
  rw [e]
  exact Function.Bijective.comp b c

include h in
lemma square_rel : (z ≫ biprod.fst) ≫ p = (z ≫ biprod.snd) ≫ q := by
  have e : biprod.desc p q = biprod.fst ≫ p + biprod.snd ≫ q :=
    biprod.hom_ext' _ _ (by simp [Preadditive.comp_add]) (by simp [Preadditive.comp_add])
  have ze : z ≫ biprod.desc p q = 0 := comp_distTriang_mor_zero₁₂ _ h
  rw [e, Preadditive.comp_add] at ze
  rw [Category.assoc, Category.assoc, ← ZModModule.neg_eq_self (z ≫ biprod.snd ≫ q)]
  exact eq_neg_of_add_eq_zero_left ze

end

section

abbrev idx (Y : C) (G : ℤ → C) (i : ℤ) := Fin (Module.finrank k (Y ⟶ G i))
abbrev ind (Y : C) (G : ℤ → C) := Σ i : ℤ, idx Y G i

variable {G S : ℤ → C}

lemma ind_finite {m n : ℤ} (h : ∀ i : ℤ, i < m ∨ n < i → Subsingleton (Y ⟶ G i)) :
    Finite (ind Y G) := by
  apply Finite.of_surjective
    (fun p : Σ i : Set.Icc m n, idx Y G i.1 ↦ (⟨p.1.1, p.2⟩ : ind Y G))
  rintro ⟨i, j⟩
  have hi : i ∈ Set.Icc m n := by
    by_contra hn
    rw [Set.mem_Icc] at hn
    have := h i (by omega)
    have hz : Module.finrank k (Y ⟶ G i) = 0 := Module.finrank_zero_of_subsingleton
    have := j.isLt
    omega
  exact ⟨⟨⟨i, hi⟩, j⟩, rfl⟩

variable [Finite (ind Y G)]
abbrev many (Y : C) (G S : ℤ → C) [Finite (ind Y G)] := ⨁ fun j : ind Y G ↦ S j.1

lemma many_inj (i : ℤ) (h : ∀ j, j ≠ i → Subsingleton (S j ⟶ S i))
    (e : (S i ⟶ S i) ≃ k) (b : Module.Basis (idx Y G i) k (Y ⟶ G i)) :
    ∃ w : (many Y G S ⟶ S i) → (Y ⟶ G i), Function.Injective w := by
  let w := fun (f : many Y G S ⟶ S i) (a : idx Y G i) ↦
    e (biproduct.ι (fun j : ind Y G ↦ S j.1) ⟨i,a⟩ ≫ f)
  refine ⟨b.equivFun.symm ∘ w, b.equivFun.symm.injective.comp ?_⟩
  intro f g hf
  apply biproduct.hom_ext'
  rintro ⟨j, a⟩
  by_cases he : j = i
  · subst j
    exact e.injective (congrFun hf a)
  · exact (h j he).elim _ _

variable (q : ∀ i : ℤ, S i ⟶ G i) (b : ∀ i, Module.Basis (idx Y G i) k (Y ⟶ G i))
def coeff : Y ⟶ many Y G G :=
  biproduct.lift (f := fun j : ind Y G ↦ G j.1) fun j ↦ b j.1 j.2

def manyMap (Y : C) [Finite (ind Y G)] : many Y G S ⟶ many Y G G :=
  biproduct.map (f := fun j : ind Y G ↦ S j.1) (g := fun j : ind Y G ↦ G j.1)
    fun j ↦ q j.1

lemma many_bij (i : ℤ) (h : ∀ j, j ≠ i → Subsingleton (S j ⟶ S i))
    (e : (S i ⟶ S i) ≃ k) [Finite (Y ⟶ G i)]
    (a : D ⟶ Y) (z : D ⟶ many Y G S)
    (hrel : a ≫ coeff b = z ≫ manyMap q Y)
    (ha : Function.Bijective (l a (G i))) (hz : Function.Bijective (l z (S i))) :
    Function.Bijective (r (q i) D) := by
  obtain ⟨w, hw⟩ := many_inj i h e (b i)
  have : Finite (D ⟶ S i) := Finite.of_injective _ (hw.comp (Equiv.ofBijective _ hz).symm.injective)
  have : Finite (D ⟶ G i) := Finite.of_surjective _ ha.2
  apply Function.Surjective.bijective_of_nat_card_le
  · have hle : LinearMap.range (l a (G i)) ≤ LinearMap.range (r (q i) D) := by
      rw [LinearMap.range_le_iff_comap]
      apply top_unique
      rw [← (b i).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      let p : ind Y G := ⟨i, j⟩
      refine ⟨z ≫ biproduct.π (fun u : ind Y G ↦ S u.1) p, ?_⟩
      have he := congrArg (fun f ↦ f ≫ biproduct.π (fun u : ind Y G ↦ G u.1) p) hrel
      dsimp only [coeff, manyMap] at he
      rw [Category.assoc, biproduct.lift_π, Category.assoc, biproduct.map_π,
        ← Category.assoc z] at he
      exact he.symm
    rw [← LinearMap.range_eq_top]
    exact top_unique ((LinearMap.range_eq_top.mpr ha.2).symm.le.trans hle)
  · exact Nat.card_le_card_of_injective _
      (ha.1.comp (hw.comp (Equiv.ofBijective _ hz).symm.injective))

end

variable [IsTriangulated C]


abbrev thick (T : C) := (ObjectProperty.singleton T).triangEnvelope

lemma thick_self (T : C) : thick T T :=
  (ObjectProperty.singleton T).le_triangEnvelope _ (by simp)


abbrev hull (T V : C) := (ObjectProperty.singleton T ⊔ ObjectProperty.singleton V).triangEnvelope

lemma hull_first (T V : C) : hull T V T :=
  (singleton_le_iff.mp (show ObjectProperty.singleton T ≤ hull T V from
    le_sup_left.trans (le_triangEnvelope _)))

lemma hull_second (T V : C) : hull T V V :=
  (singleton_le_iff.mp (show ObjectProperty.singleton V ≤ hull T V from
    le_sup_right.trans (le_triangEnvelope _)))

lemma hull_le [P.IsStableUnderRetracts] (ht : P T) (hy : P Y) : hull T Y ≤ P :=
  (triangEnvelope_le_iff _).mpr (sup_le (singleton_le_iff.mpr ht) (singleton_le_iff.mpr hy))

lemma perfect_on_hull (h : tests t A) (h' : tests t B) : On (hull A B) t :=
  fun _ hx ↦ tests_at (hull_le h h' _ hx)

structure Glue (O : ObjectProperty C) (T Y V : C) (u : V ⟶ Y) : Prop where
  ot : O T
  oy : O Y
  scalar : Nonempty ((V ⟶ V) ≃ₗ[k] k)
  exceptional : ∀ i : ℤ, i ≠ 0 → Subsingleton (V ⟶ V⟦i⟧)
  orth : ∀ X, O X → ∀ i : ℤ, Subsingleton (X ⟶ V⟦i⟧)
  lift : ∀ X, O X → ∀ i : ℤ, Function.Bijective (l (u⟦i⟧') X)

variable {V : C} {O : ObjectProperty C} [O.IsStableUnderShift ℤ] {u : V ⟶ Y}

lemma Glue.unshift (g : Glue O T Y V u) (h : O X) : Function.Bijective (l u X) := by
  have b := g.lift X h 0
  let e := shiftFunctorZero C ℤ
  have eu : u⟦(0 : ℤ)⟧' ≫ e.hom.app Y = e.hom.app V ≫ u := e.hom.naturality u
  constructor
  · intro x y hxy
    change u ≫ x = u ≫ y at hxy
    have hq : e.hom.app Y ≫ x = e.hom.app Y ≫ y := by
      apply b.1
      change u⟦(0 : ℤ)⟧' ≫ _ = u⟦(0 : ℤ)⟧' ≫ _
      rw [← Category.assoc, ← Category.assoc, eu, Category.assoc, Category.assoc, hxy]
    exact (cancel_epi _).mp hq
  intro z
  obtain ⟨q, hq⟩ := b.2 (e.hom.app V ≫ z)
  refine ⟨e.inv.app Y ≫ q, (cancel_epi (e.hom.app V)).mp ?_⟩
  change e.hom.app V ≫ u ≫ e.inv.app Y ≫ q = _
  rw [← Category.assoc, ← eu, Category.assoc, e.hom_inv_id_app_assoc]
  exact hq

lemma Glue.none (g : Glue O T Y V u) (i j : ℤ) (h : i ≠ j) :
    Subsingleton (V⟦i⟧ ⟶ V⟦j⟧) := by
  have := g.exceptional (j-i) (by omega)
  exact (lr V V i j).subsingleton

lemma Glue.stages (g : Glue O T Y V u) (h : O X) (i : ℤ) :
    Subsingleton (X ⟶ V⟦i⟧⟦(1 : ℤ)⟧) := double _ _ _ rfl (g.orth X h (i+1))

lemma perfect_empty (t : Tr Y T) (h₁ : Subsingleton (Y ⟶ X)) (h₂ : Subsingleton (X ⟶ T)) :
    Perfect t X := by
  constructor
  · exact fun _ _ _ ↦ h₁.elim _ _
  intro z
  refine ⟨0, LinearMap.ext fun g ↦ ?_⟩
  rw [h₂.elim g 0, map_zero, map_zero]

lemma exceptional_trace (g : Glue O T Y V u) : ∃ s : Tr V V, tests s V := by
  obtain ⟨e⟩ := g.scalar
  have : Finite (V ⟶ V) := Finite.of_injective _ e.injective
  have h : Perfect e.toLinearMap V := by
    apply perfect_of_nonzero
    · intro f hf
      exact ⟨𝟙 _, by rw [Category.comp_id]; exact fun he ↦ hf (e.injective (he.trans (map_zero e).symm))⟩
    intro f hf
    exact ⟨𝟙 _, by rw [Category.id_comp]; exact fun he ↦ hf (e.injective (he.trans (map_zero e).symm))⟩
  refine ⟨e.toLinearMap, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst i
    exact h.iso ((shiftFunctorZero C ℤ).app _).symm
  have := g.exceptional (-i) (by omega)
  exact perfect_empty _ (g.exceptional _ hi) (shl V V i).subsingleton

lemma rep_vertex (g : Glue O T Y V u) : Represents (hull T V) (hull Y V) V := by
  obtain ⟨D, f, δ, h⟩ := Pretriangulated.distinguished_cocone_triangle₁ u
  let U := Triangle.mk f u δ
  obtain ⟨s, hs⟩ := exceptional_trace g
  have hv : Function.Bijective (l f V) :=
    fiber_bij U h (@Equiv.subsingleton _ _
      (Iso.homCongr (Iso.refl _) ((shiftFunctorZero C ℤ).app V).symm) (g.orth Y g.oy 0))
      (g.orth _ g.oy 1)
  let s' := trPull hv s
  refine ⟨D, (hull Y V).ext_of_isTriangulatedClosed₁ U h (hull_second _ _)
    (hull_first _ _), s', perfect_on_hull (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · exact perfect_empty _
      (fiber_vanish U h (g.unshift (O.le_shift i T g.ot)).2
        (g.unshift (O.le_shift 1 _ (O.le_shift i T g.ot))).1)
      (g.orth _ (O.le_shift i T g.ot) 0 |> fun z ↦
        @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl _) ((shiftFunctorZero C ℤ).app V).symm) z)
  · exact (hs i).precompose hv (fiber_bij U h (g.orth Y g.oy i) (g.stages g.oy i))

abbrev family (Y : C) := fun i : ℤ ↦ Y⟦i⟧

set_option maxHeartbeats 800000 in
lemma rep_old (g : Glue O T Y V u) (ht : tests t T) (hy : tests t Y)
    (fin : ∀ i : ℤ, Finite (Y ⟶ Y⟦i⟧)) (fi : Finite (ind Y (family Y))) :
    Represents (hull T V) (hull Y V) T := by
  let G := family Y
  let S := family V
  let q : ∀ i, S i ⟶ G i := fun i ↦ u⟦i⟧'
  let b : ∀ i, Module.Basis (idx Y G i) k (Y ⟶ G i) := fun i ↦ by
    have : Finite (Y ⟶ G i) := fin i
    have : Module.Finite k (Y ⟶ G i) := Module.Finite.of_finite
    exact Module.finBasis k _
  let p := coeff b
  let a := manyMap q Y
  obtain ⟨D, f, δ, h⟩ := Pretriangulated.distinguished_cocone_triangle₁ (biprod.desc p a)
  let U := Triangle.mk f (biprod.desc p a) δ
  have hD : hull Y V D := by
    have hV : hull Y V (many Y G S) :=
      prop_sum fun j ↦ (hull Y V).le_shift j.1 _ (hull_second _ _)
    have hY : hull Y V (many Y G G) :=
      prop_sum fun j ↦ (hull Y V).le_shift j.1 _ (hull_first _ _)
    exact (hull Y V).ext_of_isTriangulatedClosed₁ U h (prop_pair (hull_first _ _) hV) hY
  have ha (X : C) (hX : O X) : Function.Bijective (l a X) :=
    l_sum (q := fun j : ind Y G ↦ q j.1) fun j ↦ g.lift X hX j.1
  have hf (X : C) (hX : O X) : Function.Bijective (l (f ≫ biprod.fst) X) :=
    square_fst h (ha X hX) (ha _ (O.le_shift (1 : ℤ) X hX)).1
  have hT := hf T g.ot
  let t' := trPull hT t
  refine ⟨D, hD, t', perfect_on_hull (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · exact (ht i).precompose hT (hf _ (O.le_shift i T g.ot))
  · have hY := hf (G i) (O.le_shift i Y g.oy)
    have hs : Function.Bijective (l (f ≫ biprod.snd) (S i)) :=
      square_snd h (sum_sub fun j ↦ g.orth _ (O.le_shift j.1 Y g.oy) i)
        (sum_sub fun j ↦ g.stages (O.le_shift j.1 Y g.oy) i) (g.orth Y g.oy i)
    have : Finite (Y ⟶ G i) := fin i
    obtain ⟨e⟩ := g.scalar
    have eq : (S i ⟶ S i) ≃ k :=
      (transport (shiftFunctor C i) V V).toEquiv.symm.trans e.toEquiv
    have hb := many_bij q b i (fun j ↦ g.none j i) eq _ _ (square_rel h) hY hs
    exact ((hy i).precompose hT hY).restrict (g.lift T g.ot i) hb

lemma Perfect.sub (h : Perfect t X) (hz : Subsingleton (X ⟶ T)) :
    Subsingleton (Y ⟶ X) := by
  apply sub_zero
  intro f
  apply h.left
  intro g
  rw [hz.elim g 0, comp_zero, map_zero]

lemma Perfect.finite (h : Perfect t X) (hz : Finite (X ⟶ T)) : Finite (Y ⟶ X) := by
  have : Finite (Module.Dual k (X ⟶ T)) := Finite.of_injective
    (fun z : Module.Dual k (X ⟶ T) ↦ (z : (X ⟶ T) → k)) DFunLike.coe_injective
  exact Finite.of_injective _ h.1

lemma sub_of_inj {M N : Type} {f : M → N} (h : Function.Injective f) (hs : Subsingleton N) :
    Subsingleton M := ⟨fun _ _ ↦ h (hs.elim _ _)⟩

lemma sub_of_surj {M N : Type} {f : M → N} (h : Function.Surjective f) (hs : Subsingleton M) :
    Subsingleton N :=
  ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := h a
    obtain ⟨y, rfl⟩ := h b
    rw [hs.elim x y]⟩

def Amp (T : C) (n : ℕ) :=
  ∀ i : ℤ, (0 < i ∨ i < -(n : ℤ)) → Subsingleton (T ⟶ T⟦i⟧)

lemma dual_sub {n : ℕ} (ht : tests t T) (hv : Amp T n) (i : ℤ) (hi : i < 0 ∨ (n : ℤ) < i) :
    Subsingleton (Y ⟶ T⟦i⟧) := by
  have := hv (-i) (by omega)
  exact (ht i).sub (shl T T i).subsingleton

lemma dual_finite (ht : tests t T) (fin : ∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) (i : ℤ) :
    Finite (Y ⟶ T⟦i⟧) := by
  have := fin (-i)
  exact (ht i).finite (Finite.of_injective _ (shl T T i).injective)

lemma dual_end_sub {n : ℕ} (ht : tests t T) (hy : tests t Y) (hv : Amp T n) : Amp Y n := by
  intro i hi
  have := dual_sub ht hv (-i) (by omega)
  exact (hy i).sub (shl Y T i).subsingleton

lemma dual_tests (ht : tests t T) : On (thick T) t :=
  fun X hX ↦ tests_at (((triangEnvelope_le_iff _ (Q := tests t)).mpr (singleton_le_iff.mpr ht)) X hX)

lemma Glue.early (g : Glue O T Y V u) {n : ℕ} (ht : tests t T) (hv : Amp T (n+1))
    (i : ℤ) (hi : i < -(n : ℤ) ∨ 1 < i) : Subsingleton (V⟦-(n : ℤ)⟧ ⟶ T⟦i⟧) := by
  have := dual_sub ht hv (i - -(n : ℤ)) (by omega)
  exact sub_of_surj (g.lift _ (O.le_shift i T g.ot) (-(n : ℤ))).2
    (lr Y T (-(n : ℤ)) i).subsingleton

lemma Glue.all_finite {Y' : C} (g : Glue O T Y V u) (ht : tests t T)
    (fin : ∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) (hx : hull T V X) (hy : hull T V Y') (i : ℤ) :
    Finite (X ⟶ Y'⟦i⟧) := by
  apply finite_thick _ hx hy i
  refine fun A hA B hB j ↦ ?_
  have hs {Z : C} (hZ : (ObjectProperty.singleton T ⊔ ObjectProperty.singleton V) Z) :
      Z = T ∨ Z = V := by
    change ObjectProperty.singleton T Z ∨ ObjectProperty.singleton V Z at hZ
    simpa [eq_comm] using hZ
  rcases hs hA with rfl | rfl <;> rcases hs hB with rfl | rfl
  · exact fin j
  · have := g.orth _ g.ot j
    infer_instance
  · have := dual_finite ht fin j
    exact Finite.of_surjective _ (g.unshift (O.le_shift j _ g.ot)).2
  · by_cases hj : j = 0
    · subst j
      obtain ⟨e⟩ := g.scalar
      have := Finite.of_injective _ e.injective
      exact @Finite.of_injective _ _ this _ (Iso.homCongr (Iso.refl B)
        ((shiftFunctorZero C ℤ).app B)).injective
    have := g.exceptional j hj
    infer_instance

lemma morph_one (U : Triangle C) (i : ℤ) : (U⟦i⟧).mor₁ = U.mor₁⟦i⟧' := by
  change i.negOnePow • (U.mor₁⟦i⟧') = _
  rcases Int.even_or_odd i with h | h
  · rw [Int.negOnePow_even _ h, one_smul]
  rw [Int.negOnePow_odd _ h, Units.neg_smul, one_smul, ZModModule.neg_eq_self]

lemma surj_one (U : Triangle C) (h : U ∈ distTriang C) (i : ℤ)
    (hz : Subsingleton (X ⟶ U.obj₃⟦i⟧)) :
    Function.Surjective (r (U.mor₁⟦i⟧') X) := by
  intro f
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished U h i) f
    (hz.elim _ _)
  rw [morph_one] at hg
  exact ⟨g, hg.symm⟩

lemma inj_one (U : Triangle C) (h : U ∈ distTriang C) (i : ℤ)
    (hz : Subsingleton (X ⟶ U.obj₃⟦i-1⟧)) :
    Function.Injective (r (U.mor₁⟦i⟧') X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let V := U⟦i⟧
  have hv := Triangle.shift_distinguished U h i
  change f ≫ U.mor₁⟦i⟧' = 0 at hf
  rw [← morph_one] at hf
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang V hv) f hf
  have hs : Subsingleton (X ⟶ V.invRotate.obj₁) := double i (-1) (i-1) (by omega) hz
  exact hg.trans ((congrArg (fun y ↦ y ≫ V.invRotate.mor₁) (hs.elim g 0)).trans zero_comp)

lemma inj_from (U : Triangle C) (h : U ∈ distTriang C) (i : ℤ)
    (hz : Subsingleton (U.obj₃⟦i⟧ ⟶ X)) :
    Function.Injective (l (U.mor₁⟦i⟧') X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  change U.mor₁⟦i⟧' ≫ f = 0 at hf
  rw [← morph_one] at hf
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (Triangle.shift_distinguished U h i) f hf
  have h₀ : Subsingleton ((U⟦i⟧).obj₃ ⟶ X) := hz
  exact hg.trans ((congrArg (fun y ↦ (U⟦i⟧).mor₂ ≫ y) (h₀.elim g 0)).trans comp_zero)
lemma copies_shift (i : ℤ) (h : Subsingleton (D ⟶ T⟦i⟧)) :
    Subsingleton (D ⟶ (copies T I)⟦i⟧) := by
  let e := (shiftFunctor C i).mapBiproduct (fun _ : I ↦ T)
  have : Subsingleton (D ⟶ ⨁ ((shiftFunctor C i).obj ∘ (fun _ : I ↦ T))) :=
    ⟨fun f g ↦ biproduct.hom_ext f g fun _ ↦ h.elim _ _⟩
  exact @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl _) e) this


lemma mid_vanish' (U : Triangle C) (h : U ∈ distTriang C)
    (ha : Subsingleton (U.obj₁ ⟶ X)) (hb : Subsingleton (U.obj₃ ⟶ X)) :
    Subsingleton (U.obj₂ ⟶ X) := by
  apply sub_zero
  intro f
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ U h f (ha.elim _ _)
  rw [hb.elim g 0, comp_zero]

lemma sub_pair (h₁ : Subsingleton (X ⟶ A)) (h₂ : Subsingleton (X ⟶ B)) :
    Subsingleton (X ⟶ A ⊞ B) :=
  ⟨fun f g ↦ biprod.hom_ext _ _ (h₁.elim _ _) (h₂.elim _ _)⟩

lemma sub_pair' (h₁ : Subsingleton (A ⟶ X)) (h₂ : Subsingleton (B ⟶ X)) :
    Subsingleton (A ⊞ B ⟶ X) :=
  ⟨fun f g ↦ biprod.hom_ext' _ _ (h₁.elim _ _) (h₂.elim _ _)⟩

lemma sub_pair_shift (i : ℤ) (h₁ : Subsingleton (X ⟶ A⟦i⟧))
    (h₂ : Subsingleton (X ⟶ B⟦i⟧)) : Subsingleton (X ⟶ (A ⊞ B)⟦i⟧) := by
  exact mid_shift _ (binaryBiproductTriangle_distinguished A B) i h₁ h₂

section

variable {w W : C} {n : ℕ} {α : T ⟶ W} {β : W ⟶ copies w I} {ε : copies w I ⟶ T⟦(1 : ℤ)⟧}

def Universal (α : T ⟶ W) (w : C) :=
  ∀ z : w ⟶ T⟦(1 : ℤ)⟧, z ≫ α⟦(1 : ℤ)⟧' = 0

lemma make_univ [Finite (w ⟶ T⟦(1 : ℤ)⟧)] (α : T ⟶ W)
    (β : W ⟶ copies w (w ⟶ T⟦(1 : ℤ)⟧))
    (h : Triangle.mk α β (biproduct.desc (fun z : w ⟶ T⟦(1 : ℤ)⟧ ↦ z)) ∈ distTriang C) :
    Universal α w := by
  intro z
  let p := biproduct.ι (fun _ : w ⟶ T⟦(1 : ℤ)⟧ ↦ w) z
  let q := biproduct.desc (f := fun _ : w ⟶ T⟦(1 : ℤ)⟧ ↦ w) (fun z ↦ z)
  have e : q ≫ α⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ h
  calc
    _ = (p ≫ q) ≫ α⟦(1 : ℤ)⟧' := by simp [p, q]
    _ = 0 := by rw [Category.assoc, e, comp_zero]

lemma hom_wW (h : Triangle.mk α β ε ∈ distTriang C) (hu : Universal α w)
    (hw : ∀ i : ℤ, i ≠ 0 → Subsingleton (w ⟶ w⟦i⟧))
    (he : ∀ i : ℤ, i < -(n : ℤ) ∨ 1 < i → Subsingleton (w ⟶ T⟦i⟧))
    (i : ℤ) (hi : 0 < i ∨ i < -(n : ℤ)) : Subsingleton (w ⟶ W⟦i⟧) := by
  have hz : Subsingleton (w ⟶ (copies w I)⟦i⟧) := copies_shift _ (hw i (by omega))
  by_cases h1 : i = 1
  · subst i
    apply sub_zero
    intro f
    obtain ⟨z, rfl⟩ := surj_one _ h _ hz f
    exact hu z
  exact mid_shift _ h i (he i (by omega)) hz

def Detect (w T : C) (n : ℕ) :=
  ∀ f : T⟦(1 : ℤ)⟧ ⟶ T⟦-(n : ℤ)⟧, (∀ z : w ⟶ T⟦(1 : ℤ)⟧, z ≫ f = 0) → f = 0

lemma bottom (h : Triangle.mk α β ε ∈ distTriang C) (hu : Universal α w)
    (hw : ∀ i : ℤ, i ≠ 0 → Subsingleton (w ⟶ w⟦i⟧))
    (ho : ∀ i : ℤ, Subsingleton (T ⟶ w⟦i⟧))
    (he : ∀ i : ℤ, i < -(n : ℤ) ∨ 1 < i → Subsingleton (w ⟶ T⟦i⟧))
    (hd : Detect w T n) : Subsingleton (W ⟶ W⟦-(n : ℤ)-1⟧) := by
  let U := Triangle.mk α β ε
  have h₁ : Subsingleton (T⟦(1 : ℤ)⟧ ⟶ (copies w I)⟦-(n : ℤ)⟧) :=
    sub_of_inj (lr T (copies w I) 1 (-(n : ℤ))).injective (copies_shift _ (ho _))
  have h₂ : Subsingleton (w ⟶ (copies w I)⟦-(n : ℤ)-1⟧) :=
    copies_shift _ (hw _ (by omega))
  have h₃ : Subsingleton ((copies w I)⟦(1 : ℤ)⟧ ⟶ W⟦-(n : ℤ)⟧) :=
    sub_of_inj (lr (copies w I) W 1 (-(n : ℤ))).injective
      (sum_sub (fun _ ↦ hom_wW h hu hw he _ (by omega)))
  apply sub_of_surj (lr W W 1 (-(n : ℤ))).surjective
  apply sub_zero
  intro f
  obtain ⟨b, hb⟩ := surj_one U h _ h₁ (α⟦(1 : ℤ)⟧' ≫ f)
  change T⟦(1 : ℤ)⟧ ⟶ T⟦-(n : ℤ)⟧ at b
  change b ≫ α⟦-(n : ℤ)⟧' = α⟦(1 : ℤ)⟧' ≫ f at hb
  have hz : b = 0 := by
    apply hd
    intro z
    apply inj_one U h _ h₂
    change (z ≫ b) ≫ α⟦-(n : ℤ)⟧' = 0 ≫ α⟦-(n : ℤ)⟧'
    rw [zero_comp, Category.assoc, hb, ← Category.assoc, hu z, zero_comp]
  apply inj_from U h _ h₃
  change α⟦(1 : ℤ)⟧' ≫ f = α⟦(1 : ℤ)⟧' ≫ 0
  rw [comp_zero]
  exact hb.symm.trans (by rw [hz, zero_comp])

lemma amp_drop (h : Triangle.mk α β ε ∈ distTriang C) (hu : Universal α w)
    (hw : ∀ i : ℤ, i ≠ 0 → Subsingleton (w ⟶ w⟦i⟧))
    (ho : ∀ i : ℤ, Subsingleton (T ⟶ w⟦i⟧))
    (he : ∀ i : ℤ, i < -(n : ℤ) ∨ 1 < i → Subsingleton (w ⟶ T⟦i⟧))
    (hd : Detect w T n) (hv : Amp T (n+1)) : Amp (W ⊞ w) n := by
  intro i hi
  have hw' := hw i (by omega)
  have ww := hom_wW h hu hw he i hi
  refine sub_pair' (sub_pair_shift _ ?_ ?_) (sub_pair_shift _ ww hw')
  · by_cases e : i = -(n : ℤ)-1
    · rw [e]
      exact bottom h hu hw ho he hd
    exact mid_vanish' _ h
      (mid_shift _ h i (hv i (by omega)) (copies_shift _ (ho i)))
      (sum_sub (fun _ ↦ ww))
  · exact mid_vanish' _ h (ho i) (sum_sub (fun _ ↦ hw'))

end

lemma Glue.detect (g : Glue O T Y V u) (ht : tests t T) (n : ℕ) :
    Detect (V⟦-(n : ℤ)⟧) T n := by
  intro b hb
  have h := (dual_tests ht).shift (-(n : ℤ)) _ ((thick T).le_shift (1 : ℤ) T (thick_self T))
  apply h.right
  intro f
  have e : f ≫ b = 0 := by
    apply (g.lift _ (O.le_shift (-(n : ℤ)) T g.ot) (-(n : ℤ))).1
    rw [map_zero]
    exact (Category.assoc _ _ _).symm.trans (hb _)
  rw [e, map_zero]

lemma Glue.exceptional_shift (g : Glue O T Y V u) (j i : ℤ) (hi : i ≠ 0) :
    Subsingleton (V⟦j⟧ ⟶ V⟦j⟧⟦i⟧) :=
  double _ _ _ rfl (g.none _ _ (by omega))

lemma concentrated {n : ℕ} (ht : tests t T) (hy : thick T Y)
    (fin : ∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) (hv : Amp T n) :
    tests t Y ∧ (∀ i : ℤ, Finite (Y ⟶ Y⟦i⟧)) ∧ Finite (ind Y (family Y)) := by
  have hY : tests t Y := ((triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr ht)) Y hy
  refine ⟨hY, fun i ↦ ?_, ind_finite (m := -(n : ℤ)) (n := 0)
    (fun i hi ↦ dual_end_sub ht hY hv i hi.symm)⟩
  have := dual_finite ht fin (-i)
  exact (hY i).finite (Finite.of_injective _ (shl Y T i).injective)

lemma Thick_sum {W w : C} {i : ℤ} {α : T ⟶ W} {β : W ⟶ copies w I}
    {ε : copies w I ⟶ T⟦(1 : ℤ)⟧}
    (h : Triangle.mk α β ε ∈ distTriang C) (e : w = V⟦i⟧) :
    thick (W ⊞ w) = hull T V := by
  have hW : thick (W ⊞ w) W := (thick (W ⊞ w)).prop_of_retract
    ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ (thick_self _)
  have hw : thick (W ⊞ w) w := (thick (W ⊞ w)).prop_of_retract
    ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ (thick_self _)
  have hw' : hull T V w := e.symm ▸ (hull T V).le_shift i V (hull_second _ _)
  apply le_antisymm
  · apply (triangEnvelope_le_iff (ObjectProperty.singleton (W ⊞ w)) (Q := hull T V)).mpr
    apply (singleton_le_iff (P := hull T V)).mpr
    exact prop_pair ((hull T V).ext_of_isTriangulatedClosed₂ _ h
      (hull_first _ _) (prop_copies _ hw' _)) hw'
  · apply hull_le
    · exact (thick (W ⊞ w)).ext_of_isTriangulatedClosed₁ _ h hW (prop_copies _ hw _)
    · exact ((thick (W ⊞ w)).prop_shift_iff_of_isStableUnderShift V i).mp (by rw [← e]; exact hw)

def Witness (A B : C) (n : ℕ) :=
  (∀ i : ℤ, Finite (A ⟶ A⟦i⟧)) ∧ thick A B ∧ ¬ thick B A ∧ Amp A n ∧ ∃ s : Tr B A, tests s A

set_option maxHeartbeats 800000 in
lemma lower {n : ℕ} (g : Glue O T Y V u) (ht : tests t T)
    (hy : thick T Y) (hn : ¬ hull Y V T)
    (fin : ∀ i : ℤ, Finite (T ⟶ T⟦i⟧)) (van : Amp T (n+1)) :
    ∃ A B : C, Witness A B n := by
  let w := V⟦-(n : ℤ)⟧
  have hw : hull T V w := (hull T V).le_shift _ V (hull_second _ _)
  have : Finite (w ⟶ T⟦(1 : ℤ)⟧) := g.all_finite ht fin hw (hull_first _ _) 1
  let J := w ⟶ T⟦(1 : ℤ)⟧
  let ε : copies w J ⟶ T⟦(1 : ℤ)⟧ := biproduct.desc (fun z : J ↦ z)
  obtain ⟨W, α, β, h⟩ := Pretriangulated.distinguished_cocone_triangle₂ ε
  have eq : thick (W ⊞ w) = hull T V := Thick_sum (i := -(n : ℤ)) h rfl
  have hA : hull T V (W ⊞ w) := eq ▸ thick_self (W ⊞ w)
  have va : Amp (W ⊞ w) n :=
    amp_drop h (make_univ α β h) (g.exceptional_shift _)
      (fun i ↦ double _ i _ rfl (g.orth _ g.ot _)) (g.early ht van) (g.detect ht n) van
  have inc : hull Y V ≤ hull T V := hull_le
    (((triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr (hull_first T V))) _ hy)
    (hull_second _ _)
  obtain ⟨hY, fy, fi⟩ := concentrated ht hy fin van
  have := rep_tri inc
  have rW : Represents (hull T V) (hull Y V) w := (rep_vertex g).shift _
  have rA : Represents (hull T V) (hull Y V) (W ⊞ w) :=
    prop_pair (traces_mid inc _ h (rep_old g ht hY fy fi) (prop_copies _ rW J)) rW
  obtain ⟨B, hB, s, hs⟩ := rA
  refine ⟨W ⊞ w, B, g.all_finite ht fin hA hA, by rw [eq]; exact inc _ hB, ?_, va,
    s, fun i ↦ hs _ ((hull T V).le_shift i _ hA)⟩
  intro h'
  have p : thick B ≤ hull Y V := (triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr hB)
  have q : thick (W ⊞ w) ≤ hull Y V := (triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr (p _ h'))
  rw [eq] at q
  exact hn (q _ (hull_first _ _))

end Ampl

end

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section
namespace Cells

abbrev k := ZMod 2

variable {C : Type} [SmallCategory C] [Preadditive C] [Linear k C]
variable {Y : CochainComplex C ℤ}

inductive Cell (Y : CochainComplex C ℤ)
  | old (x : C)
  | vert (i : ℤ)

open Cell

abbrev val : Cell Y → C
  | old x => x
  | vert i => Y.X i

def diag (Y : CochainComplex C ℤ) (i j : ℤ) : Y.X i ⟶ Y.X j :=
  if h : i = j then eqToHom (by rw [h]) else 0

def Accept : (P Q : Cell Y) → ((val P ⟶ val Q) × k × k) → Prop
  | _, old _, (_, a, b) => a = 0 ∧ b = 0
  | old _, vert _, (f, a, b) => f = 0 ∧ a = 0 ∧ b = 0
  | vert i, vert j, (f, a, b) =>
      (i ≠ j → a = 0) ∧ (i+1 ≠ j → b = 0) ∧
      f = a • diag Y i j + b • Y.d i j

def arrows (P Q : Cell Y) : Submodule k ((val P ⟶ val Q) × k × k) where
  carrier := { x | Accept P Q x }
  zero_mem' := by cases P <;> cases Q <;> simp [Accept]
  add_mem' := by
    rintro ⟨f, a, b⟩ ⟨g, c, d⟩ h h'
    cases P <;> cases Q <;> simp [Accept] at *
    all_goals try simp [h, h']
    refine ⟨fun e ↦ by rw [h.1 e, h'.1 e, zero_add],
      fun e ↦ by rw [h.2.1 e, h'.2.1 e, zero_add], ?_⟩
    rw [add_smul, add_smul]
    abel
  smul_mem' := by
    rintro r ⟨f, a, b⟩ h
    cases P <;> cases Q <;> simp [Accept] at *
    all_goals try simp [h]
    refine ⟨fun e ↦ Or.inr (h.1 e), fun e ↦ Or.inr (h.2.1 e), ?_⟩
    rw [smul_smul, smul_smul]

def flag : Cell Y → k
  | old _ => 0
  | vert _ => 1

def ident (P : Cell Y) : arrows P P :=
  ⟨(𝟙 (val P), flag P, 0), by
    change Accept _ _ _
    cases P <;> simp [Accept, flag, diag, val]⟩

variable {P Q R S : Cell Y}

lemma accept_comp {f : val P ⟶ val Q} {g : val Q ⟶ val R} {a b c d : k}
    (h : Accept P Q (f,a,b)) (h' : Accept Q R (g,c,d)) :
    Accept P R (f ≫ g, a*c, a*d + b*c) := by
  cases P <;> cases Q <;> cases R <;> simp [Accept] at *
  all_goals try solve | simp [h, h']
  rename_i i j l
  by_cases e : i = j
  · subst j
    have z := h.2.1 (by omega)
    simp [h, z, h', diag, Linear.smul_comp, mul_smul, smul_add]
    exact ⟨fun x ↦ Or.inr (h'.1 x), fun x ↦ Or.inr (h'.2.1 x), smul_comm _ _ _⟩
  by_cases e' : j = l
  · subst l
    have z := h'.2.1 (by omega)
    simp [h, h', h.1 e, z, diag, Linear.comp_smul, Linear.smul_comp, mul_smul]
    exact ⟨fun x ↦ Or.inl (h.2.1 x), smul_comm _ _ _⟩
  simp [h, h', h.1 e, h'.1 e', Linear.smul_comp, Linear.comp_smul]

def comp (f : arrows P Q) (g : arrows Q R) : arrows P R :=
  ⟨(f.val.1 ≫ g.val.1, f.val.2.1 * g.val.2.1, f.val.2.1 * g.val.2.2 + f.val.2.2 * g.val.2.1),
    accept_comp f.property g.property⟩

instance : SmallCategory (Cell Y) where
  Hom P Q := arrows P Q
  id := ident
  comp := @comp C _ _ _ Y
  id_comp := by
    rintro P Q ⟨⟨f,a,b⟩,h⟩
    change Accept P Q _ at h
    apply Subtype.ext
    cases P <;> cases Q <;> simp [Accept, ident, flag, comp] at * <;> simp [Accept] at h <;> simp [h]
  comp_id := by
    rintro P Q ⟨⟨f,a,b⟩,h⟩
    change Accept P Q _ at h
    apply Subtype.ext
    cases P <;> cases Q <;> simp [Accept, ident, flag, comp] at * <;> simp [Accept] at h <;> simp [h]
  assoc := by
    intro P Q R S f g h
    apply Subtype.ext
    simp [comp, mul_assoc, mul_add, add_mul, add_assoc]

lemma hom_ext {f g : P ⟶ Q} (hf : f.val.1 = g.val.1) (ha : f.val.2.1 = g.val.2.1)
    (hb : f.val.2.2 = g.val.2.2) : f = g := Subtype.ext (Prod.ext hf (Prod.ext ha hb))

instance : Preadditive (Cell Y) where
  homGroup P Q := inferInstanceAs (AddCommGroup (arrows P Q))
  add_comp := by
    intro P Q R f g h
    apply hom_ext
    · exact Preadditive.add_comp _ _ _ _ _ _
    · exact add_mul _ _ _
    · change (f.val.2.1 + g.val.2.1) * h.val.2.2 + (f.val.2.2 + g.val.2.2) * h.val.2.1 =
        (f.val.2.1 * h.val.2.2 + f.val.2.2 * h.val.2.1) +
        (g.val.2.1 * h.val.2.2 + g.val.2.2 * h.val.2.1)
      ring
  comp_add := by
    intro P Q R f g h
    apply hom_ext
    · exact Preadditive.comp_add _ _ _ _ _ _
    · exact mul_add _ _ _
    · change f.val.2.1 * (g.val.2.2 + h.val.2.2) + f.val.2.2 * (g.val.2.1 + h.val.2.1) =
        (f.val.2.1 * g.val.2.2 + f.val.2.2 * g.val.2.1) +
        (f.val.2.1 * h.val.2.2 + f.val.2.2 * h.val.2.1)
      ring

instance : Linear k (Cell Y) where
  homModule P Q := inferInstanceAs (Module k (arrows P Q))
  smul_comp := by
    intro P Q R a f g
    apply hom_ext
    · exact Linear.smul_comp _ _ _ _ _ _
    · exact mul_assoc _ _ _
    · change a * f.val.2.1 * g.val.2.2 + a * f.val.2.2 * g.val.2.1 =
        a * (f.val.2.1 * g.val.2.2 + f.val.2.2 * g.val.2.1)
      ring
  comp_smul := by
    intro P Q R f a g
    apply hom_ext
    · exact Linear.comp_smul _ _ _ _ _ _
    · exact mul_left_comm _ _ _
    · change f.val.2.1 * (a * g.val.2.2) + f.val.2.2 * (a * g.val.2.1) =
        a * (f.val.2.1 * g.val.2.2 + f.val.2.2 * g.val.2.1)
      ring

def into (Y : CochainComplex C ℤ) : C ⥤ Cell Y where
  obj := old
  map f := ⟨(f,0,0), rfl, rfl⟩
  map_id _ := rfl
  map_comp _ _ := by
    apply hom_ext
    · rfl
    · exact (zero_mul _).symm
    · change (0 : k) = 0 * 0 + 0 * 0
      simp

instance : (into Y).Additive where
  map_add := by
    intro P Q f g
    apply hom_ext
    · rfl
    all_goals exact (zero_add (0 : k)).symm

def toOld {x : C} (f : val P ⟶ x) : P ⟶ old x := ⟨(f,0,0), by
  cases P <;> exact ⟨rfl, rfl⟩⟩

lemma old_ext {x : C} {f g : P ⟶ old x} (e : f.val.1 = g.val.1) : f = g := by
  have h (u : P ⟶ old x) : u.val.2.1 = 0 ∧ u.val.2.2 = 0 := by
    cases P <;> exact u.property
  exact hom_ext e ((h f).1.trans (h g).1.symm) ((h f).2.trans (h g).2.symm)

instance : (into Y).Full where
  map_surjective f := ⟨f.val.1, old_ext rfl⟩

instance : (into Y).Faithful where
  map_injective h := congrArg (fun f ↦ f.val.1) h

lemma old_vert (x : C) (i : ℤ) (f : old (Y := Y) x ⟶ vert i) : f = 0 :=
  hom_ext f.property.1 f.property.2.1 f.property.2.2

section
variable [HasZeroObject C]

abbrev cutObj : Cell Y → C
  | old x => x
  | vert _ => 0

def cutMap : ∀ {P Q : Cell Y}, (P ⟶ Q) → (cutObj P ⟶ cutObj Q)
  | old _, old _, f => f.val.1
  | old _, vert _, _ => 0
  | vert _, _, _ => 0

def cut (Y : CochainComplex C ℤ) : Cell Y ⥤ C where
  obj := cutObj
  map := cutMap
  map_id := by
    rintro (P|i)
    · rfl
    · exact (isZero_zero C).eq_of_src _ _
  map_comp := by
    rintro (P|i) (Q|j) (R|l) f g
    · rfl
    · exact (isZero_zero C).eq_of_tgt _ _
    · rw [old_vert P j f, zero_comp]
      change (0 : P ⟶ R) = 0 ≫ _
      rw [zero_comp]
    · exact (isZero_zero C).eq_of_tgt _ _
    all_goals exact (isZero_zero C).eq_of_src _ _

instance : (cut Y).Additive where
  map_add := by
    rintro (P|i) (Q|j) f g
    · rfl
    · exact (isZero_zero C).eq_of_tgt _ _
    all_goals exact (isZero_zero C).eq_of_src _ _

end

def delta (Y : CochainComplex C ℤ) (i j : ℤ) : vert (Y := Y) i ⟶ vert j :=
  ⟨(Y.d i j, 0, if i + 1 = j then 1 else 0), by
    change Accept (vert (Y := Y) i) (vert j) (Y.d i j, 0, if i + 1 = j then 1 else 0)
    by_cases h : i + 1 = j
    · simp [Accept, h]
    · simp [Accept, h, Y.shape _ _ h]⟩

lemma delta_delta (Y : CochainComplex C ℤ) (i j l : ℤ) :
    delta Y i j ≫ delta Y j l = 0 := by
  apply hom_ext
  · exact Y.d_comp_d i j l
  · exact zero_mul _
  · exact (congrArg₂ (· + ·) (zero_mul _) (mul_zero _)).trans (zero_add _)

def spine (Y : CochainComplex C ℤ) : CochainComplex (Cell Y) ℤ where
  X := vert
  d := delta Y
  shape := by
    intro i j e
    apply hom_ext
    · exact Y.shape i j e
    · rfl
    · exact if_neg e
  d_comp_d' := by intros; exact delta_delta _ _ _ _

def push (Y : CochainComplex C ℤ) := (into Y).mapHomologicalComplex (ComplexShape.up ℤ)

def tip (Y : CochainComplex C ℤ) : spine Y ⟶ (push Y).obj Y where
  f i := toOld (𝟙 (Y.X i))
  comm' i j _ := by
    apply old_ext
    exact (Category.id_comp (Y.d i j)).trans (Category.comp_id _).symm

def realize (Y : CochainComplex C ℤ) : Cell Y ⥤ C where
  obj := val
  map f := f.val.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (realize Y).Additive where
  map_add := by intros; rfl

abbrev quot (Y : CochainComplex C ℤ) := HomotopyCategory.quotient (Cell Y) (ComplexShape.up ℤ)
abbrev v (Y : CochainComplex C ℤ) := (quot Y).obj (spine Y)
abbrev incl (Y : CochainComplex C ℤ) := (into Y).mapHomotopyCategory (ComplexShape.up ℤ)

lemma lift (Y A : CochainComplex C ℤ) : Function.Bijective
    (fun f : (quot Y).obj ((push Y).obj Y) ⟶ (quot Y).obj ((push Y).obj A) ↦ (quot Y).map (tip Y) ≫ f) := by
  let F := realize Y ⋙ into Y
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let H := F.mapHomotopyCategory (ComplexShape.up ℤ)
  constructor
  · intro f g h
    obtain ⟨f, rfl⟩ := (quot Y).map_surjective f
    obtain ⟨g, rfl⟩ := (quot Y).map_surjective g
    dsimp only at h
    rw [← Functor.map_comp, ← Functor.map_comp] at h
    have h' := congrArg H.map h
    rw [Functor.mapHomotopyCategory_map, Functor.mapHomotopyCategory_map] at h'
    have e (b : (push Y).obj Y ⟶ (push Y).obj A) : G.map (tip Y ≫ b) = b := by
      ext i
      apply old_ext
      exact Category.id_comp _
    change (quot Y).map (G.map (tip Y ≫ f)) = (quot Y).map (G.map (tip Y ≫ g)) at h'
    rw [e, e] at h'
    exact h'
  · intro f
    obtain ⟨f, rfl⟩ := (quot Y).map_surjective f
    let b : (push Y).obj Y ⟶ (push Y).obj A := G.map f
    refine ⟨(quot Y).map b, ?_⟩
    dsimp only
    rw [← Functor.map_comp]
    congr 1
    ext i
    apply old_ext
    exact Category.id_comp _

lemma orth (Y A : CochainComplex C ℤ) :
    Subsingleton ((quot Y).obj ((push Y).obj A) ⟶ v Y) := by
  have e (f : (quot Y).obj ((push Y).obj A) ⟶ v Y) : f = 0 := by
    obtain ⟨f, rfl⟩ := (quot Y).map_surjective f
    have h : f = 0 := by ext i; exact old_vert _ _ _
    rw [h, Functor.map_zero]
  exact ⟨fun f g ↦ (e f).trans (e g).symm⟩

lemma vert_ext {i j : ℤ} {f g : vert (Y := Y) i ⟶ vert j}
    (a : f.val.2.1 = g.val.2.1) (b : f.val.2.2 = g.val.2.2) : f = g := by
  refine hom_ext ?_ a b
  exact f.property.2.2.trans (by rw [a, b]; exact g.property.2.2.symm)

lemma vert_far {i j : ℤ} (e : i ≠ j) (e' : i + 1 ≠ j)
    (f : vert (Y := Y) i ⟶ vert j) : f = 0 :=
  vert_ext (f.property.1 e) (f.property.2.1 e')

lemma vert_diag {i : ℤ} (f : vert (Y := Y) i ⟶ vert i) :
    f = f.val.2.1 • 𝟙 (vert (Y := Y) i) :=
  vert_ext (mul_one _).symm ((f.property.2.1 (by omega)).trans (mul_zero _).symm)

lemma constant {u : ℤ → k} (h : ∀ i, u i = u (i + 1)) (i : ℤ) : u i = u 0 := by
  refine Int.inductionOn' i 0 rfl (fun j _ e ↦ (h j).symm.trans e) ?_
  intro j _ e
  exact (h (j - 1)).trans (by simpa using e)

lemma end_spine (f : spine Y ⟶ spine Y) : f = (f.f 0).val.2.1 • 𝟙 (spine Y) := by
  let u := fun i ↦ (f.f i).val.2.1
  have step (i : ℤ) : u i = u (i + 1) := by
    have h := congrArg (fun x ↦ x.val.2.2) (f.comm i (i+1))
    change u i * (if i+1 = i+1 then 1 else 0) + (f.f i).val.2.2 * 0 =
      0 * (f.f (i+1)).val.2.2 + (if i+1 = i+1 then 1 else 0) * u (i+1) at h
    simpa using h
  ext i
  change f.f i = u 0 • 𝟙 ((spine Y).X i)
  rw [← constant step i]
  exact vert_diag (f.f i)

lemma id_nonzero (Y : CochainComplex C ℤ) : 𝟙 (v Y) ≠ 0 := by
  intro h
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff (𝟙 (spine Y))).mp
    ((quot Y).map_id _ |>.trans h)
  have e := H.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
    vert_far (Y := Y) (i := 1) (j := 0) (by decide) (by decide) (H.hom 1 0),
    vert_far (Y := Y) (i := 0) (j := -1) (by decide) (by decide) (H.hom 0 (-1)),
    HomologicalComplex.zero_f_apply] at e
  simp [spine] at e
  exact one_ne_zero (α := k) (congrArg (fun x ↦ x.val.2.1) e)

lemma scalar (Y : CochainComplex C ℤ) : Nonempty ((v Y ⟶ v Y) ≃ₗ[k] k) := by
  let f := LinearMap.toSpanSingleton k (v Y ⟶ v Y) (𝟙 (v Y))
  have h : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      exact (smul_eq_zero.mp (show a • 𝟙 (v Y) = 0 from ha)).resolve_right (id_nonzero Y)
    · intro g
      obtain ⟨g, rfl⟩ := (quot Y).map_surjective g
      refine ⟨(g.f 0).val.2.1, ?_⟩
      change (g.f 0).val.2.1 • 𝟙 (v Y) = (quot Y).map g
      conv => rhs; rw [end_spine g, Functor.map_smul, (quot Y).map_id]
  exact ⟨(LinearEquiv.ofBijective f h).symm⟩

def integral (b : ℤ → k) (i : ℤ) : k :=
  Int.inductionOn' (motive := fun _ ↦ k) i 0 0
    (fun j _ a ↦ b j - a) (fun j _ a ↦ b (j-1) - a)

lemma integral_step (b : ℤ → k) (i : ℤ) :
    b i = integral b (i+1) + integral b i := by
  by_cases e : 0 ≤ i
  · unfold integral
    rw [Int.inductionOn'_add_one e]
    exact (sub_add_cancel _ _).symm
  have h : integral b i = b i - integral b (i+1) := by
    have r (j : ℤ) (hj : j ≤ 0) : integral b (j-1) = b (j-1) - integral b j := by
      unfold integral
      rw [Int.inductionOn'_sub_one hj]
    simpa using r (i+1) (by omega)
  rw [h, add_sub_cancel]

def prim (Y : CochainComplex C ℤ) (a : ℤ → k) (i j : ℤ) :
    (spine Y).X i ⟶ ((spine Y)⟦(1 : ℤ)⟧).X j :=
  if e : j + 1 = i then a i • eqToHom (by rw [← e]; rfl) else 0

lemma null_step (f : spine Y ⟶ (spine Y)⟦(1 : ℤ)⟧) :
    Nonempty (Homotopy f 0) := by
  let b : ℤ → k := fun i ↦ (f.f i).val.2.2
  let a := integral b
  refine ⟨⟨prim Y a, fun i j h ↦ by unfold prim; rw [dif_neg (show j+1 ≠ i from h)], ?_⟩⟩
  intro i
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i-1, by omega⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (j+1) (j+1+1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel j (j+1) from rfl),
    HomologicalComplex.zero_f_apply, add_zero]
  have h (i : ℤ) : prim Y a (i+1) i = a (i+1) • 𝟙 (vert (Y := Y) (i+1)) := by
    unfold prim
    rw [dif_pos rfl]
    rfl
  rw [h, h, CochainComplex.shiftFunctor_obj_d']
  simp [spine, Linear.comp_smul, Linear.smul_comp]
  have neg (x : vert (Y := Y) (j+1) ⟶ vert (j+1+1)) : (-1 : ℤˣ) • x = x := by
    rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, ZModModule.neg_eq_self]
  erw [neg]
  apply vert_ext
  · exact (f.f (j+1)).property.1 (show j+1 ≠ j+1+1 by omega) |>.trans (by
      change (0 : k) = a (j+1+1) * 0 + a (j+1) * 0
      simp)
  · change b (j+1) = a (j+1+1) * (if j+1+1 = j+1+1 then 1 else 0) +
      a (j+1) * (if j+1+1 = j+1+1 then 1 else 0)
    simpa only [if_true, mul_one] using integral_step b (j+1)

lemma exceptional (Y : CochainComplex C ℤ) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (v Y ⟶ (v Y)⟦n⟧) := by
  unfold v quot
  rw [HomotopyCategory.shift_quotient_obj]
  change Subsingleton ((quot Y).obj (spine Y) ⟶ (quot Y).obj ((spine Y)⟦n⟧))
  have e (f : (quot Y).obj (spine Y) ⟶ (quot Y).obj ((spine Y)⟦n⟧)) : f = 0 := by
    obtain ⟨f, rfl⟩ := (quot Y).map_surjective f
    by_cases h : n = 1
    · subst n
      exact (HomotopyCategory.quotient_map_eq_zero_iff f).mpr (null_step f)
    have z : f = 0 := by
      ext i
      exact vert_far (Y := Y) (i := i) (j := i+n) (by omega) (by omega) _
    rw [z, Functor.map_zero]
  exact ⟨fun f g ↦ (e f).trans (e g).symm⟩

end Cells

end

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section
namespace Envelope

abbrev k := ZMod 2
variable {D : Type} [SmallCategory D] [Preadditive D]

local instance : HasBinaryBiproducts (Mat_ D) :=
  hasBinaryBiproducts_of_finite_biproducts _

inductive Form (D : Type)
  | null
  | atom (x : D)
  | plus (a b : Form D)

def obj : Form D → Mat_ D
  | .null => 0
  | .atom x => (Mat_.embedding D).obj x
  | .plus a b => obj a ⊞ obj b

abbrev Cat (D : Type) [SmallCategory D] [Preadditive D] :=
  InducedCategory (Mat_ D) (@obj D _ _)

abbrev proj (D : Type) [SmallCategory D] [Preadditive D] : Cat D ⥤ Mat_ D :=
  inducedFunctor obj

instance : HasZeroObject (Cat D) := by
  refine ⟨Form.null, (IsZero.iff_id_eq_zero _).mpr ?_⟩
  apply InducedCategory.hom_ext
  exact (isZero_zero (Mat_ D)).eq_of_src _ _

def pair (P Q : Cat D) : BinaryBicone P Q where
  pt := Form.plus P Q
  fst := InducedCategory.homMk (biprod.fst (X := obj P) (Y := obj Q))
  snd := InducedCategory.homMk (biprod.snd (X := obj P) (Y := obj Q))
  inl := InducedCategory.homMk (biprod.inl (X := obj P) (Y := obj Q))
  inr := InducedCategory.homMk (biprod.inr (X := obj P) (Y := obj Q))
  inl_fst := InducedCategory.hom_ext (biprod.inl_fst (X := obj P) (Y := obj Q))
  inl_snd := InducedCategory.hom_ext (biprod.inl_snd (X := obj P) (Y := obj Q))
  inr_fst := InducedCategory.hom_ext (biprod.inr_fst (X := obj P) (Y := obj Q))
  inr_snd := InducedCategory.hom_ext (biprod.inr_snd (X := obj P) (Y := obj Q))

instance : HasBinaryBiproducts (Cat D) where
  has_binary_biproduct P Q := HasBinaryBiproduct.mk ⟨pair P Q,
    isBinaryBilimitOfTotal _ (InducedCategory.hom_ext
      (biprod.total (X := obj P) (Y := obj Q)))⟩

def embed (D : Type) [SmallCategory D] [Preadditive D] : D ⥤ Cat D where
  obj := Form.atom
  map f := InducedCategory.homMk ((Mat_.embedding D).map f)
  map_id P := InducedCategory.hom_ext ((Mat_.embedding D).map_id P)
  map_comp f g := InducedCategory.hom_ext ((Mat_.embedding D).map_comp f g)

instance : (embed D).Additive where
  map_add := by
    intro P Q f g
    exact InducedCategory.hom_ext ((Mat_.embedding D).map_add (f := f) (g := g))

instance : (embed D).Full where
  map_surjective := by
    intro X Y f
    obtain ⟨g, h⟩ := (Mat_.embedding D).map_surjective (X := X) (Y := Y) f.hom
    exact ⟨g, InducedCategory.hom_ext h⟩

instance : (embed D).Faithful where
  map_injective := by
    intro X Y f g h
    exact (Mat_.embedding D).map_injective (congrArg (fun x ↦ x.hom) h)

variable [Linear k D]

local instance matModule (X Y : Mat_ D) : Module k (X ⟶ Y) := AddCommGroup.zmodModule (by
    intro f
    rw [two_smul]
    ext i j
    exact (neg_eq_iff_add_eq_zero.mp (ZModModule.neg_eq_self (f i j))))

local instance : Linear k (Mat_ D) where
  homModule := matModule
  smul_comp := by
    intro X Y Z a f g
    exact ((Preadditive.rightComp X g).toZModLinearMap 2).map_smul a f
  comp_smul := by
    intro X Y Z f a g
    exact ((Preadditive.leftComp Z f).toZModLinearMap 2).map_smul a g

instance : Linear k (Cat D) := Linear.inducedCategory obj

variable {C : Type} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

local instance : HasFiniteBiproducts C := by
  have : HasBinaryProducts C := hasBinaryProducts_of_hasBinaryBiproducts
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

abbrev restrict (G : D ⥤ C) [G.Additive] : Cat D ⥤ C := proj D ⋙ Mat_.lift G

def retract (G : D ⥤ C) [G.Additive] : embed D ⋙ restrict G ≅ G :=
  Mat_.embeddingLiftIso G

end Envelope

end

noncomputable section
namespace Assembly

open Ampl Cells
open scoped ZeroObject

variable {C : Type} [SmallCategory C] [Preadditive C] [Linear Ampl.k C]
  [HasZeroObject C] [HasBinaryBiproducts C]

abbrev K (C : Type) [SmallCategory C] [Preadditive C] :=
  HomotopyCategory C (ComplexShape.up ℤ)

variable (Y : CochainComplex C ℤ)

abbrev Big := Envelope.Cat (Cell Y)

abbrev J : K (Cell Y) ⥤ K (Big Y) :=
  (Envelope.embed (Cell Y)).mapHomotopyCategory (ComplexShape.up ℤ)

abbrev F : K C ⥤ K (Big Y) :=
  (into Y ⋙ Envelope.embed (Cell Y)).mapHomotopyCategory (ComplexShape.up ℤ)

abbrev G : K (Big Y) ⥤ K C :=
  (Envelope.restrict (cut Y)).mapHomotopyCategory (ComplexShape.up ℤ)

abbrev V : K (Big Y) := (J Y).obj (v Y)

abbrev oldY : K C := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj Y

abbrev u : V Y ⟶ (F Y).obj (oldY Y) := (J Y).map ((quot Y).map (tip Y))

def retract (X : K C) : (G Y).obj ((F Y).obj X) ≅ X := by
  let h := CategoryTheory.Functor.mapHomotopyCategoryCompIso (Envelope.retract (cut Y))
    (ComplexShape.up ℤ)
  exact h.app ((incl Y).obj X)

lemma killed : IsZero ((G Y).obj (V Y)) := by
  let h := CategoryTheory.Functor.mapHomotopyCategoryCompIso (Envelope.retract (cut Y))
    (ComplexShape.up ℤ)
  apply IsZero.of_iso _ (h.app (v Y))
  apply (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  ext i
  exact (isZero_zero C).eq_of_src _ _

lemma thick_map {T : K C} (h : thick T (oldY Y)) :
    thick ((F Y).obj T) ((F Y).obj (oldY Y)) := by
  let P := (thick ((F Y).obj T)).inverseImage (F Y)
  have : P.IsStableUnderRetracts := ⟨fun r ↦ (thick _).prop_of_retract (r.map (F Y))⟩
  have q : thick T ≤ P :=
    (triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr (show P T from thick_self _))
  exact q _ h

lemma avoids {T : K C} (h : ¬ thick (oldY Y) T) :
    ¬ hull ((F Y).obj (oldY Y)) (V Y) ((F Y).obj T) := by
  let P := (thick (oldY Y)).inverseImage (G Y)
  have : P.IsStableUnderRetracts := ⟨fun r ↦ (thick _).prop_of_retract (r.map (G Y))⟩
  have q : hull ((F Y).obj (oldY Y)) (V Y) ≤ P := by
    apply hull_le
    · exact (thick (oldY Y)).prop_of_iso (retract Y _).symm (thick_self _)
    · exact (thick (oldY Y)).prop_of_isZero (killed Y)
  exact fun he ↦ h ((thick (oldY Y)).prop_of_iso (retract Y _) (q _ he))

lemma orth' (X : K (Big Y)) (hx : (F Y).essImage X) : Subsingleton (X ⟶ V Y) := by
  obtain ⟨x, ⟨e⟩⟩ := hx
  apply sub_of_surj (Iso.homCongr e (Iso.refl (V Y))).surjective
  obtain ⟨A, rfl⟩ := HomotopyCategory.quotient_obj_surjective x
  exact sub_of_surj (transport (J Y) ((quot Y).obj ((push Y).obj A)) (v Y)).surjective (orth Y A)

lemma exc (i : ℤ) (hi : i ≠ 0) : Subsingleton (V Y ⟶ (V Y)⟦i⟧) :=
  sub_of_surj (Iso.homCongr (Iso.refl (V Y)) (((J Y).commShiftIso i).app (v Y))).surjective
    (sub_of_surj (transport (J Y) (v Y) ((v Y)⟦i⟧)).surjective (exceptional Y i hi))

lemma sca : Nonempty ((V Y ⟶ V Y) ≃ₗ[Ampl.k] Ampl.k) := by
  obtain ⟨e⟩ := scalar Y
  exact ⟨(transport (J Y) (v Y) (v Y)).symm.trans e⟩

lemma square {A B D E : Type} {f : A → B} {g : D → E} {x : A → D} {y : B → E}
    (hf : Function.Bijective f) (hx : Function.Bijective x) (hy : Function.Bijective y)
    (h : ∀ a, g (x a) = y (f a)) : Function.Bijective g := by
  apply (Function.Bijective.of_comp_iff _ hx).mp
  rw [show g ∘ x = y ∘ f from funext h]
  exact hy.comp hf

lemma liftA (A : CochainComplex C ℤ) :
    Function.Bijective (l (u Y) ((F Y).obj (oldY A))) := by
  apply square (Cells.lift Y A)
    (transport (J Y) ((quot Y).obj ((push Y).obj Y)) ((quot Y).obj ((push Y).obj A))).bijective
    (transport (J Y) (v Y) ((quot Y).obj ((push Y).obj A))).bijective
  intro f
  exact ((J Y).map_comp ((quot Y).map (tip Y)) f).symm

lemma lifts (X : K (Big Y)) (hx : (F Y).essImage X) : Function.Bijective (l (u Y) X) := by
  obtain ⟨x, ⟨e⟩⟩ := hx
  obtain ⟨A, rfl⟩ := HomotopyCategory.quotient_obj_surjective x
  apply square (liftA Y A)
    (Iso.homCongr (Iso.refl ((F Y).obj (oldY Y))) e).bijective
    (Iso.homCongr (Iso.refl (V Y)) e).bijective
  intro f
  change u Y ≫ (𝟙 _ ≫ f ≫ e.hom) = 𝟙 _ ≫ (u Y ≫ f) ≫ e.hom
  rw [Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).symm

lemma glue (T : K C) :
    Glue (F Y).essImage ((F Y).obj T) ((F Y).obj (oldY Y)) (V Y) (u Y) := by
  refine ⟨⟨T, ⟨Iso.refl _⟩⟩, ⟨oldY Y, ⟨Iso.refl _⟩⟩, sca Y, exc Y, ?_, ?_⟩
  · intro X hx i
    exact sub_of_surj ((shiftEquiv _ i).symm.toAdjunction.homEquiv X (V Y)).surjective
      (orth' Y _ ((F Y).essImage.le_shift (-i) X hx))
  · intro X hx i
    let e := (shiftEquiv (K (Big Y)) i).toAdjunction
    apply (Function.Bijective.of_comp_iff' (e.homEquiv (V Y) X).bijective _).mp
    have h := lifts Y _ ((F Y).essImage.le_shift (-i) X hx)
    have t := h.comp (e.homEquiv ((F Y).obj (oldY Y)) X).bijective
    apply (congrArg (@Function.Bijective _ _) _).mpr t
    exact funext (e.homEquiv_naturality_left (u Y) (Y := X))

def oldHom (T : K C) (i : ℤ) :
    (T ⟶ T⟦i⟧) ≃ ((F Y).obj T ⟶ ((F Y).obj T)⟦i⟧) :=
  (transport (F Y) T (T⟦i⟧)).toEquiv.trans
    (Iso.homCongr (Iso.refl _) (((F Y).commShiftIso i).app T))

lemma step (n : ℕ) (T : K C) (h : Witness T (oldY Y) (n+1)) :
    ∃ A B : K (Big Y), Witness A B n := by
  obtain ⟨fin, hy, hn, va, t, ht⟩ := h
  refine lower (t := move (F Y) t) (glue Y T) ?_ (thick_map Y hy) (avoids Y hn)
    (fun i ↦ Finite.of_surjective _ (oldHom Y T i).surjective)
    (fun i e ↦ sub_of_surj (oldHom Y T i).surjective (va i e))
  intro i
  exact ((ht i).move (F Y)).iso (((F Y).commShiftIso i).app T)

end Assembly

open Assembly Ampl

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_280351_R1_H1_R1.H2 := by
  intro n h
  obtain ⟨C, cat, pre, lin, z, bp, T, Y, _, fin, hy, hn, va, t, ht⟩ := h
  have p : tests t T := by
    intro i
    have : Finite (T⟦i⟧ ⟶ T) := by
      have := fin (-i)
      exact Finite.of_injective _ (shl T T i).injective
    exact perfect_of_nonzero (ht i).1 (ht i).2
  obtain ⟨A, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  obtain ⟨B, D, fb, hb, hd, vb, s, hs⟩ := step A n T ⟨fin, hy, hn, va, t, p⟩
  refine ⟨Big A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    B, D, ?_, fb, hb, hd, vb, s, ?_⟩
  · have := fb 0
    exact Finite.of_surjective _
      (Iso.homCongr (Iso.refl B) ((shiftFunctorZero _ ℤ).app B)).surjective
  · intro i
    constructor
    · intro f hf
      by_contra! h
      exact hf ((hs i).left f h)
    · intro g hg
      by_contra! h
      exact hg ((hs i).right g h)
