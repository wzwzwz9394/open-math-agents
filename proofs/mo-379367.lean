import OMAStatements.S_mo_379367

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_379367
universe u

namespace OMA.S_mo_379367.Proof
noncomputable section

-- 在 Spec B 旁附加可数对 Spec C，函数在尾部由给定的两个映射决定。
namespace Seq
variable {B C : CommRingCat.{u}} (p : Bool → (B ⟶ C))

def ring : Subring (B × ((ℕ × Bool) → C)) where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, ∀ b, x.2 (n,b) = (p b).hom x.1}
  zero_mem' := ⟨0, fun _ _ b => (map_zero (p b).hom).symm⟩
  one_mem' := ⟨0, fun _ _ b => (map_one (p b).hom).symm⟩
  add_mem' := by
    rintro x y ⟨N,h⟩ ⟨M,k⟩
    exact ⟨max N M, fun n hn b => (congrArg₂ (· + ·) (h n (le_of_max_le_left hn) b)
      (k n (le_of_max_le_right hn) b)).trans (map_add _ _ _).symm⟩
  mul_mem' := by
    rintro x y ⟨N,h⟩ ⟨M,k⟩
    exact ⟨max N M, fun n hn b => (congrArg₂ (· * ·) (h n (le_of_max_le_left hn) b)
      (k n (le_of_max_le_right hn) b)).trans (map_mul _ _ _).symm⟩
  neg_mem' := by
    rintro x ⟨N,h⟩
    exact ⟨N, fun n hn b => (congrArg Neg.neg (h n hn b)).trans (map_neg _ _).symm⟩

def lim : ring p →+* B := (RingHom.fst _ _).comp (ring p).subtype
def ev (i : ℕ × Bool) : ring p →+* C :=
  (Pi.evalRingHom (fun _ : ℕ × Bool => C) i).comp ((RingHom.snd _ _).comp (ring p).subtype)

def const : B →+* ring p where
  toFun x := ⟨(x, fun i => (p i.2).hom x), 0, fun _ _ _ => rfl⟩
  map_one' := Subtype.ext (Prod.ext rfl (funext fun i => map_one (p i.2).hom))
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun i => map_zero (p i.2).hom))
  map_add' x y := Subtype.ext (Prod.ext rfl (funext fun i => map_add (p i.2).hom x y))
  map_mul' x y := Subtype.ext (Prod.ext rfl (funext fun i => map_mul (p i.2).hom x y))

def single (i : ℕ × Bool) (x : C) : ring p :=
  ⟨(0, fun j => if j = i then x else 0), i.1+1, by
    intro n hn b
    have h : (n,b) ≠ i := fun e => by have := congrArg Prod.fst e; simp at this; omega
    simp [h]⟩

abbrev T := Spec (CommRingCat.of (ring p))
def proj : T p ⟶ Spec B := Spec.map (CommRingCat.ofHom (const p))
def atInf : Spec B ⟶ T p := Spec.map (CommRingCat.ofHom (lim p))
def inc (i : ℕ × Bool) : Spec C ⟶ T p := Spec.map (CommRingCat.ofHom (ev p i))

@[simp] lemma atInf_proj : atInf p ≫ proj p = 𝟙 _ := by
  rw [atInf, proj, ← Spec.map_comp]
  exact Spec.map_id _
@[simp] lemma inc_proj (i) : inc p i ≫ proj p = Spec.map (p i.2) := by
  rw [inc, proj, ← Spec.map_comp]; rfl

instance (i) : IsOpenImmersion (inc p i) := by
  let := (ev p i).toAlgebra
  have : IsLocalization.Away (single p i 1) C := by
    refine IsLocalization.Away.mk _ ?_ (fun x => ⟨0, single p i x, ?_⟩) ?_
    · change IsUnit (if i = i then (1 : C) else 0)
      simp
    · rw [pow_zero, mul_one]
      change x = if i = i then x else 0
      simp
    · intro x y h
      change x.val.2 i = y.val.2 i at h
      refine ⟨1, ?_⟩
      rw [pow_one]
      apply Subtype.ext
      refine Prod.ext (show (0 : B) * x.val.1 = 0 * y.val.1 by simp) (funext fun j => ?_)
      change (if j = i then (1 : C) else 0) * x.val.2 j =
        (if j = i then (1 : C) else 0) * y.val.2 j
      by_cases e : j = i <;> simp [e, h]
  exact IsOpenImmersion.of_isLocalization (S := C) (single p i 1)

def incl := Sigma.desc (f := fun _ : ℕ × Bool => Spec C) (inc p)

instance : IsOpenImmersion (incl p) := by
  apply isOpenImmersion_sigmaDesc
  intro i j hij
  refine Set.disjoint_iff_forall_ne.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
  have h : single p j 1 ∈ (inc p i x).asIdeal := by
    change (if i = j then (1 : C) else 0) ∈ x.asIdeal
    simp [hij]
  rw [e] at h
  change (if j = j then (1 : C) else 0) ∈ y.asIdeal at h
  simp [← Ideal.eq_top_iff_one, y.2.ne_top] at h

open PrimeSpectrum in
lemma tail (U : (T p).Opens) (h : Set.range (atInf p) ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b, Set.range (inc p (n,b)) ⊆ U := by
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal
    (R := ring p) (U : Set (T p))ᶜ).mp U.isOpen.isClosed_compl
  have hs : Function.Surjective (lim p) := fun x => ⟨const p x, rfl⟩
  have ht : Ideal.map (lim p) I = ⊤ := by
    rw [← zeroLocus_empty_iff_eq_top]
    have e : (↑(Ideal.map (lim p) I) : Set B) = lim p '' (I : Set (ring p)) :=
      Set.ext fun _ => Ideal.mem_map_iff_of_surjective _ hs
    rw [e, ← preimage_comap_zeroLocus, ← hI]
    exact Set.eq_empty_of_forall_notMem fun x hx => hx (h ⟨x,rfl⟩)
  obtain ⟨a,ha,ea⟩ := (Ideal.mem_map_iff_of_surjective (lim p) hs).mp
    ((Ideal.eq_top_iff_one _).mp ht)
  obtain ⟨N,hN⟩ := a.property
  refine ⟨N, fun n hn b => ?_⟩
  rintro _ ⟨x,rfl⟩
  by_contra he
  have hx := ((mem_zeroLocus _ _).mp (hI ▸ (show inc p (n,b) x ∈ (U : Set (T p))ᶜ from he) :
    inc p (n,b) x ∈ zeroLocus (I : Set (ring p)))) ha
  change a.val.2 (n,b) ∈ x.asIdeal at hx
  change a.val.1 = 1 at ea
  simp [hN n hn b, ea, ← Ideal.eq_top_iff_one, x.2.ne_top] at hx

end Seq

variable {F : Scheme.{u}ᵒᵖ ⥤ Type u} {Y S : Scheme.{u}}

-- 单射的局部原像相容，因而能粘合。
lemma glueImage (hF : Presheaf.IsSheaf Scheme.zariskiTopology F)
    (j : F ⟶ yoneda.obj S) [Mono j] {X : Scheme.{u}} (s : X ⟶ S)
    (h : Presheaf.imageSieve j s ∈ Scheme.zariskiTopology X) :
    ∃ t, j.app (op X) t = s := by
  have H := (isSheaf_iff_isSheaf_of_type _ F).mp hF _ h
  let t : Presieve.FamilyOfElements F (Presheaf.imageSieve j s).arrows :=
    fun Z g hg => hg.choose
  have he {Z : Scheme} (g : Z ⟶ X) (hg : Presheaf.imageSieve j s g) :
      j.app _ (t g hg) = g ≫ s := hg.choose_spec
  have ht : t.Compatible := by
    intro Z₁ Z₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ w
    apply (mono_iff_injective (j.app _)).mp inferInstance
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he, he]
    change g₁ ≫ f₁ ≫ s = g₂ ≫ f₂ ≫ s
    rw [← Category.assoc, w, Category.assoc]
  refine ⟨H.amalgamate t ht, ?_⟩
  have hS : Presieve.IsSheaf Scheme.zariskiTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  apply (hS.isSeparated _ h).ext
  intro Z g hg
  rw [← NatTrans.naturality_apply, H.valid_glue ht]
  exact he g hg

def CanGlue (f : Y ⟶ S) : Prop :=
  ∀ {W X Z : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Z) [IsOpenImmersion a]
    [IsOpenImmersion b] (x : X ⟶ Y) (z : Z ⟶ Y), a ≫ x ≫ f = b ≫ z ≫ f →
    ∃ (x' : X ⟶ Y) (z' : Z ⟶ Y), x' ≫ f = x ≫ f ∧ z' ≫ f = z ≫ f ∧ a ≫ x' = b ≫ z'

lemma canGlue (hF : Presheaf.IsSheaf Scheme.zariskiTopology F)
    (π : yoneda.obj Y ⟶ F) [Epi π] (j : F ⟶ yoneda.obj S) [Mono j]
    (f : Y ⟶ S) (hf : yoneda.map f = π ≫ j) : CanGlue f := by
  intro W X Z a b ha hb x z h
  let s := pushout.desc (x ≫ f) (z ≫ f) h
  have sl : pushout.inl a b ≫ s = x ≫ f := pushout.inl_desc _ _ h
  have sr : pushout.inr a b ≫ s = z ≫ f := pushout.inr_desc _ _ h
  have hs (V : Scheme.{u}) (l : V ⟶ pushout a b) (v : V ⟶ Y) (e : l ≫ s = v ≫ f) :
      Presheaf.imageSieve j s l := by
    refine ⟨π.app (op V) v, ?_⟩
    change (π ≫ j).app _ v = l ≫ s
    rw [← hf, e]; rfl
  have hc : Presheaf.imageSieve j s ∈ Scheme.zariskiTopology (pushout a b) := by
    have hc' := ofArrows_ι_mem_zariskiTopology_of_isColimit (span a b) _ (pushoutIsPushout a b)
    refine Scheme.zariskiTopology.superset_covering ?_ hc'
    erw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    obtain _ | (_ | _) := i
    · exact hs _ (a ≫ pushout.inl a b) (a ≫ x) (by rw [Category.assoc, sl, Category.assoc])
    · exact hs _ (pushout.inl a b) x sl
    · exact hs _ (pushout.inr a b) z sr
  obtain ⟨t,ht⟩ := glueImage hF j s hc
  obtain ⟨u,hu⟩ := (epi_iff_surjective (π.app (op (pushout a b)))).mp inferInstance t
  change pushout a b ⟶ Y at u
  have e : u ≫ f = s := by
    change (yoneda.map f).app (op (pushout a b)) u = s
    rw [hf, NatTrans.comp_app_apply, hu, ht]
  exact ⟨pushout.inl a b ≫ u, pushout.inr a b ≫ u, by rw [Category.assoc, e, sl],
    by rw [Category.assoc, e, sr], by simp only [← Category.assoc, pushout.condition]⟩

lemma tail_eq {B C : CommRingCat.{u}} (p : Bool → (B ⟶ C)) (f : Y ⟶ S)
    [IsOpenImmersion (pullback.diagonal f)] (x : Seq.T p ⟶ Y)
    (h : x ≫ f = Seq.proj p ≫ Seq.atInf p ≫ x ≫ f) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b, Seq.inc p (n,b) ≫ x = Spec.map (p b) ≫ Seq.atInf p ≫ x := by
  let y := Seq.proj p ≫ Seq.atInf p ≫ x
  let d := pullback.diagonal f
  let l := pullback.lift x y (show x ≫ f = y ≫ f by simpa [y] using h)
  have e : Seq.atInf p ≫ l = Seq.atInf p ≫ x ≫ d := by
    have lf : l ≫ pullback.fst f f = x := pullback.lift_fst _ _ _
    have ls : l ≫ pullback.snd f f = y := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · simp only [Category.assoc, lf, d, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, ls, d, pullback.diagonal_snd, Category.comp_id]
      rw [show y = Seq.proj p ≫ Seq.atInf p ≫ x from rfl, ← Category.assoc, Seq.atInf_proj,
        Category.id_comp]
  have he : Set.range (Seq.atInf p) ⊆ (l ⁻¹ᵁ d.opensRange : (Seq.T p).Opens) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨x (Seq.atInf p a), by simp only [← Scheme.Hom.comp_apply, e, Category.assoc]⟩
  obtain ⟨N,hN⟩ := Seq.tail p _ he
  refine ⟨N, fun n hn b => ?_⟩
  let i := Seq.inc p (n,b)
  have hi : Set.range (i ≫ l) ⊆ Set.range d := by
    rintro _ ⟨a,rfl⟩
    exact hN n hn b ⟨a,rfl⟩
  have H := IsOpenImmersion.lift_fac d (i ≫ l) hi
  have h₁ := congrArg (· ≫ pullback.fst f f) H
  have h₂ := congrArg (· ≫ pullback.snd f f) H
  simp only [Category.assoc, d, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    l, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact (h₁.symm.trans h₂).trans (by simp [i,y,← Category.assoc])


-- 一边的两支使用两个不同投影，另一边都使用第一个投影。
lemma coequalizePair {B C : CommRingCat.{u}} (f : Y ⟶ S)
    [IsOpenImmersion (pullback.diagonal f)] (hg : CanGlue f)
    (a : Spec B ⟶ Y) (r s : Spec C ⟶ Spec B) (e : r ≫ a ≫ f = s ≫ a ≫ f) :
    ∃ v : Spec B ⟶ Y, v ≫ f = a ≫ f ∧ r ≫ v = s ≫ v := by
  let p : Bool → (B ⟶ C) := fun b => Spec.preimage (if b then s else r)
  let q : Bool → (B ⟶ C) := fun _ => Spec.preimage r
  have h : Seq.incl p ≫ (Seq.proj p ≫ a) ≫ f = Seq.incl q ≫ (Seq.proj q ≫ a) ≫ f := by
    apply Sigma.hom_ext
    rintro ⟨n,b⟩
    simp only [Seq.incl, Sigma.ι_desc_assoc, Category.assoc,
      ← Category.assoc (Seq.inc _ _) (Seq.proj _), Seq.inc_proj]
    cases b <;> simp [p,q,e]
  obtain ⟨x,z,hx,hz,hw⟩ := hg _ _ _ _ h
  have ex : x ≫ f = Seq.proj p ≫ Seq.atInf p ≫ x ≫ f := by
    rw [hx, Category.assoc, ← Category.assoc (Seq.atInf p) (Seq.proj p)]
    simp
  have ez : z ≫ f = Seq.proj q ≫ Seq.atInf q ≫ z ≫ f := by
    rw [hz, Category.assoc, ← Category.assoc (Seq.atInf q) (Seq.proj q)]
    simp
  obtain ⟨N,hN⟩ := tail_eq p f x ex
  obtain ⟨M,hM⟩ := tail_eq q f z ez
  have eq (b : Bool) : Spec.map (p b) ≫ Seq.atInf p ≫ x = Spec.map (q b) ≫ Seq.atInf q ≫ z := by
    rw [← hN (max N M) (le_max_left ..) b, ← hM (max N M) (le_max_right ..) b]
    simpa only [Seq.incl, Sigma.ι_desc_assoc] using
      congrArg (Sigma.ι (fun _ : ℕ × Bool => Spec C) (max N M,b) ≫ ·) hw
  refine ⟨Seq.atInf p ≫ x, ?_, ?_⟩
  · rw [Category.assoc, hx, ← Category.assoc, ← Category.assoc, Seq.atInf_proj, Category.id_comp]
  · simpa [p,q] using (eq false).trans (eq true).symm

lemma coequalize (f : Y ⟶ S) [IsAffine S] [IsOpenImmersion (pullback.diagonal f)]
    (hg : CanGlue f) {B : CommRingCat.{u}} (a : Spec B ⟶ Y) :
    ∃ v : Spec B ⟶ Y, v ≫ f = a ≫ f ∧ ∀ {Z : Scheme.{u}} (r s : Z ⟶ Spec B),
      r ≫ v ≫ f = s ≫ v ≫ f → r ≫ v = s ≫ v := by
  let g := a ≫ f
  let t := (pullback g g).isoSpec.inv
  obtain ⟨v,hv,he⟩ := coequalizePair f hg a (t ≫ pullback.fst g g) (t ≫ pullback.snd g g)
    (by simp only [Category.assoc]; exact congrArg (t ≫ ·) pullback.condition)
  refine ⟨v,hv,?_⟩
  intro Z r s h
  rw [hv] at h
  have w : pullback.fst g g ≫ v = pullback.snd g g ≫ v := by
    apply (cancel_epi t).mp
    simpa only [Category.assoc] using he
  have H := congrArg (pullback.lift r s (show r ≫ g = s ≫ g from h) ≫ ·) w
  rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at H
  exact H

lemma etaleCover [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)]
    (hr : HasRepresentableSchemePullbacks F) (hc : HasEtaleSchemeCover F) :
    ∃ (Y : Scheme.{u}) (π : yoneda.obj Y ⟶ F), Epi π ∧ MorphismProperty.presheaf (@Etale) π := by
  obtain ⟨Y,π,hπ,h⟩ := hc
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) := by
    apply MorphismProperty.RespectsIso.mk <;> intros <;> infer_instance
  refine ⟨Y,π,hπ,MorphismProperty.relative.of_exists (P := @Etale) (F := yoneda) ?_⟩
  intro T t
  obtain ⟨P,⟨e⟩⟩ := hr Y T π t
  refine ⟨P,e.hom ≫ pullback.fst π t,schemeHomOfYoneda (e.hom ≫ pullback.snd π t),?_,h T t P e⟩
  rw [schemeHomOfYoneda, Functor.FullyFaithful.map_preimage]
  exact IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl

lemma etaleKernel (π : yoneda.obj Y ⟶ F) (hπ : MorphismProperty.presheaf (@Etale) π)
    (j : F ⟶ yoneda.obj S) [Mono j] (f : Y ⟶ S) (hf : yoneda.map f = π ≫ j) :
    Etale (pullback.snd f f) ∧ Etale (pullback.fst f f) := by
  have H := (IsPullback.of_hasPullback f f).map yoneda
  rw [hf] at H
  have w : yoneda.map (pullback.fst f f) ≫ π = yoneda.map (pullback.snd f f) ≫ π := by
    apply (cancel_mono j).mp
    simpa only [Category.assoc] using H.w
  have sq : IsPullback (𝟙 _) π (π ≫ j) j :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have K := IsPullback.of_right (by rw [Category.comp_id]; exact H) w sq
  exact ⟨hπ.property _ _ _ K, hπ.property _ _ _ K.flip⟩

lemma diagonalOpen (f : Y ⟶ S) [Etale (pullback.snd f f)] :
    IsOpenImmersion (pullback.diagonal f) := by
  have : Etale (pullback.diagonal f ≫ pullback.snd f f) := by
    rw [pullback.diagonal_snd]; infer_instance
  have := Etale.of_comp (pullback.diagonal f) (pullback.snd f f)
  exact IsOpenImmersion.of_flat_of_mono _

lemma etaleLift (f : Y ⟶ S) [Etale (pullback.snd f f)] [Etale (pullback.fst f f)]
    {X : Scheme.{u}} (a v : X ⟶ Y) [Etale a] (h : v ≫ f = a ≫ f) : Etale v := by
  let l := pullback.lift v a h
  have : Etale (l ≫ pullback.snd f f) := by rw [show l ≫ pullback.snd f f = a from pullback.lift_snd v a h]; infer_instance
  have := Etale.of_comp l (pullback.snd f f)
  rw [← pullback.lift_fst v a h]
  exact Etale.etale_comp l _

lemma imageMono {X V : Scheme.{u}} (w : X ⟶ V) [Etale w] [Surjective w] (g : V ⟶ S)
    (h : ∀ {Z : Scheme.{u}} (r s : Z ⟶ X), r ≫ w ≫ g = s ≫ w ≫ g → r ≫ w = s ≫ w) :
    Mono g := by
  constructor
  intro Z a b e
  let u := pullback.snd w a
  let v := pullback.snd w (u ≫ b)
  have : Epi u := Flat.epi_of_flat_of_surjective _
  have : Epi v := Flat.epi_of_flat_of_surjective _
  apply (cancel_epi u).mp
  apply (cancel_epi v).mp
  have ha : (v ≫ pullback.fst w a) ≫ w = v ≫ u ≫ a := by
    rw [Category.assoc, pullback.condition]
  have hb : pullback.fst w (u ≫ b) ≫ w = v ≫ u ≫ b := pullback.condition
  rw [← ha, ← hb]
  apply h
  rw [← Category.assoc, ← Category.assoc _ w g, ha, hb]
  simp only [Category.assoc, e]

lemma chart [IsAffine S] (f : Y ⟶ S) [Etale (pullback.snd f f)]
    [Etale (pullback.fst f f)] (hg : CanGlue f)
    {X : Scheme.{u}} [IsAffine X] (a : X ⟶ Y) [IsOpenImmersion a] :
    ∃ (U : Y.Opens) (b : X ⟶ U.toScheme), Mono (U.ι ≫ f) ∧ b ≫ U.ι ≫ f = a ≫ f := by
  have := diagonalOpen f
  obtain ⟨v,hv,he⟩ := coequalize f hg (X.isoSpec.inv ≫ a)
  have := etaleLift f _ v hv
  let U : Y.Opens := ⟨Set.range v, v.isOpenMap.isOpen_range⟩
  let w := IsOpenImmersion.lift U.ι v (by simp [U])
  have hw : w ≫ U.ι = v := IsOpenImmersion.lift_fac ..
  have : Etale (w ≫ U.ι) := by rw [hw]; infer_instance
  have := Etale.of_comp w U.ι
  have : Surjective w := ⟨fun ⟨x, ⟨y, hy⟩⟩ =>
    ⟨y, by apply U.ι.injective; rw [← Scheme.Hom.comp_apply, hw]; exact hy⟩⟩
  refine ⟨U, X.isoSpec.hom ≫ w, imageMono w (U.ι ≫ f) ?_, ?_⟩
  · intro Z r s h
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, Category.assoc, hw]
    apply he
    simpa only [← Category.assoc w U.ι, hw] using h
  · rw [Category.assoc, ← Category.assoc w U.ι, hw, hv]
    simp

lemma openChart (π : yoneda.obj Y ⟶ F) (hπ : MorphismProperty.presheaf (@Etale) π)
    (j : F ⟶ yoneda.obj S) (f : Y ⟶ S) (hf : yoneda.map f = π ≫ j)
    (U : Y.Opens) (hm : Mono (U.ι ≫ f)) :
    IsOpenImmersion.presheaf (yoneda.map U.ι ≫ π) := by
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) := by
    apply MorphismProperty.RespectsIso.mk <;> intros <;> infer_instance
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun g k hg hk => Etale.etale_comp g k⟩
  have hh := MorphismProperty.relative_isStableUnderComposition
    (F := yoneda) (@Etale : MorphismProperty Scheme.{u})
  have hu : MorphismProperty.presheaf (@Etale) (yoneda.map U.ι) :=
    MorphismProperty.relative_map (P := @Etale) (F := yoneda) (show Etale U.ι by infer_instance)
  have h : MorphismProperty.presheaf (@Etale) (yoneda.map U.ι ≫ π) :=
    @MorphismProperty.comp_mem _ _ _ hh _ _ _ _ _ hu hπ
  have : Mono (yoneda.map U.ι ≫ π) := mono_of_mono_fac
    (show (yoneda.map U.ι ≫ π) ≫ j = yoneda.map (U.ι ≫ f) by
      rw [Functor.map_comp, hf, Category.assoc])
  refine ⟨h.rep, ?_⟩
  intro T P g r s sq
  have : Mono s := yoneda.mono_of_mono_map sq.mono_snd_of_mono
  have : Etale s := h.property g r s sq
  exact IsOpenImmersion.of_flat_of_mono _

lemma locallySurjective (π : yoneda.obj Y ⟶ F) [Epi π]
    {V : Y.affineCover.I₀ → Scheme.{u}} (q : ∀ i, yoneda.obj (V i) ⟶ F)
    (b : ∀ i, Y.affineCover.X i ⟶ V i)
    (h : ∀ i, yoneda.map (b i) ≫ q i = yoneda.map (Y.affineCover.f i) ≫ π) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc q) := by
  constructor
  intro X x
  obtain ⟨a,rfl⟩ := (epi_iff_surjective (π.app (op X))).mp inferInstance x
  change X ⟶ Y at a
  refine Scheme.zariskiTopology.superset_covering ?_
    (Scheme.zariskiTopology.pullback_stable a Y.affineCover.mem_grothendieckTopology)
  rintro Z g ⟨W,l,_,⟨i⟩,e⟩
  refine ⟨(Sigma.ι (fun i => yoneda.obj (V i)) i).app (op Z) (l ≫ b i), ?_⟩
  rw [← NatTrans.comp_app_apply, Sigma.ι_desc, ← NatTrans.naturality_apply]
  change (yoneda.map (b i) ≫ q i).app (op Z) l = π.app (op Z) (g ≫ a)
  rw [h, NatTrans.comp_app_apply]
  exact congrArg (π.app (op Z)) e

lemma representable [IsAffine S] (hF : Presheaf.IsSheaf Scheme.zariskiTopology F)
    (π : yoneda.obj Y ⟶ F) [Epi π] (hπ : MorphismProperty.presheaf (@Etale) π)
    (j : F ⟶ yoneda.obj S) [Mono j] (f : Y ⟶ S) (hf : yoneda.map f = π ≫ j) :
    IsRepresentableByScheme F := by
  obtain ⟨h₁,h₂⟩ := etaleKernel π hπ j f hf
  have hg : CanGlue f := canGlue hF π j f hf
  choose U b hm he using fun i => chart f hg (Y.affineCover.f i)
  let q := fun i => yoneda.map (U i).ι ≫ π
  have ho : ∀ i, IsOpenImmersion.presheaf (q i) :=
    fun i => openChart π hπ j f hf (U i) (hm i)
  have hl : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc q) := by
    refine locallySurjective π q b ?_
    intro i
    apply (cancel_mono j).mp
    simp only [q, Category.assoc, ← hf, ← Functor.map_comp, he]
  let G : Sheaf Scheme.zariskiTopology (Type u) := ⟨F,hF⟩
  exact ⟨_, ⟨(Functor.representableByEquiv
    (Scheme.LocalRepresentability.representableBy (F := G) (f := q) ho)).symm⟩⟩

end
end OMA.S_mo_379367.Proof

open OMA.S_mo_379367.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_379367.main := by
  intro F _ hF hj
  obtain ⟨hs,hr,hc⟩ := hF
  obtain ⟨A,j,hj⟩ := hj
  obtain ⟨Y,π,hep,hπ⟩ := etaleCover hr hc
  exact representable (.of_le Scheme.zariskiTopology_le_etaleTopology hs) π hπ j
    (schemeHomOfYoneda (π ≫ j)) (Yoneda.fullyFaithful.map_preimage _)

