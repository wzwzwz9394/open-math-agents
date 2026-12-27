import OMAStatements.S_mo_313279

/-!
# Proof of MO 313279: Localization at the left edge of a coherent left horn inclusion

Source: https://mathoverflow.net/questions/313279

We construct an explicit model `HornCat n hn` of the rigidification `C(Λ[n, 0])` as a wide
simplicial subcategory of `CDelta n` omitting only chains in the `(0, n)` and `(1, n)` Hom spaces
whose maximum path contains `{1, ..., n}` and whose minimum path is contained in `{0, 1, n}`,
prove its universal property via atomic simplex evaluation and 2-piece splitting, construct
pushouts along `[1]_{Δ^0} → WalkIso` for `{0, 1}`-initial simplicial categories via object
collapse `col01`, prove uniqueness up to `EnrichedIso`, and establish the Dwyer–Kan equivalence
and exact pairwise Hom-space descriptions (contracting `(hornHom0n n).ι` via `drop1Path`).
-/

namespace OMA.P_mo_313279

open CategoryTheory Simplicial MonoidalCategory Opposite Classical
open OMA.S_mo_313279

-- ============================================================
-- Section 1: EnrichedFunctor & SimplicialNerve helpers
-- ============================================================

lemma enrichedFunctor_id_comp
    {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) :
    (EnrichedFunctor.id SSet.{0} C).comp SSet.{0} F = F := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun _ _ => ?_
  simp [EnrichedFunctor.comp, EnrichedFunctor.id]

lemma enrichedFunctor_comp_id
    {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) :
    F.comp SSet.{0} (EnrichedFunctor.id SSet.{0} D) = F := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun _ _ => ?_
  simp [EnrichedFunctor.comp, EnrichedFunctor.id]

lemma enrichedFunctor_comp_assoc
    {A B C D : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D]
    [SimplicialCategory A] [SimplicialCategory B] [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} A B)
    (G : EnrichedFunctor SSet.{0} B C)
    (H : EnrichedFunctor SSet.{0} C D) :
    (F.comp SSet.{0} G).comp SSet.{0} H = F.comp SSet.{0} (G.comp SSet.{0} H) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun _ _ => ?_
  simp [EnrichedFunctor.comp]

lemma simplicialNerveMap_id (C : Type) [Category.{0} C] [SimplicialCategory C] :
    simplicialNerveMap (EnrichedFunctor.id SSet.{0} C) = 𝟙 (SimplicialNerve C) := by
  ext m G
  exact enrichedFunctor_comp_id G

lemma simplicialNerveMap_comp
    {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [SimplicialCategory A] [SimplicialCategory B] [SimplicialCategory C]
    (F : EnrichedFunctor SSet.{0} A B) (G : EnrichedFunctor SSet.{0} B C) :
    simplicialNerveMap (F.comp SSet.{0} G) =
      simplicialNerveMap F ≫ simplicialNerveMap G := by
  ext m H
  exact (enrichedFunctor_comp_assoc H F G).symm

lemma etaDelta_comp_simplicialNerveMap (n : ℕ)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (F : EnrichedFunctor SSet.{0} (CDelta n) E) :
    etaDelta n ≫ simplicialNerveMap F = SSet.yonedaEquiv.symm F := by
  apply SSet.yonedaEquiv.injective
  dsimp only [etaDelta]
  rw [SSet.yonedaEquiv_comp]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact enrichedFunctor_id_comp F

lemma isRigidification_CDelta (n : ℕ) :
    IsRigidification (Δ[n] : SSet.{0}) (CDelta n) (etaDelta n) := by
  intro E _ _
  have h : (fun F : EnrichedFunctor SSet.{0} (CDelta n) E =>
      etaDelta n ≫ simplicialNerveMap F) =
      (SSet.yonedaEquiv (X := SimplicialNerve E) (n := ⦋n⦌)).symm := by
    funext F
    exact etaDelta_comp_simplicialNerveMap n F
  rw [h]
  exact (SSet.yonedaEquiv (X := SimplicialNerve E) (n := ⦋n⦌)).symm.bijective

lemma enrichedFunctor_map_congr
    {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    {F G : EnrichedFunctor SSet.{0} C D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h
  simp

structure EnrichedIso (C D : Type) [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D] where
  hom : EnrichedFunctor SSet.{0} C D
  inv : EnrichedFunctor SSet.{0} D C
  hom_inv : hom.comp SSet.{0} inv = EnrichedFunctor.id SSet.{0} C
  inv_hom : inv.comp SSet.{0} hom = EnrichedFunctor.id SSet.{0} D

lemma EnrichedIso.obj_bijective
    {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D] (e : EnrichedIso C D) :
    Function.Bijective e.hom.obj := by
  refine ⟨fun x y h => ?_, fun y => ⟨e.inv.obj y, ?_⟩⟩
  · have hx : e.inv.obj (e.hom.obj x) = x :=
      congrArg (fun F => F.obj x) e.hom_inv
    have hy : e.inv.obj (e.hom.obj y) = y :=
      congrArg (fun F => F.obj y) e.hom_inv
    rw [← hx, ← hy, h]
  · exact congrArg (fun F => F.obj y) e.inv_hom

def EnrichedIso.sHomIso
    {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (e : EnrichedIso C D) (x y : C) :
    SimplicialCategory.sHom x y ≅ SimplicialCategory.sHom (e.hom.obj x) (e.hom.obj y) where
  hom := e.hom.map x y
  inv := e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
    eqToHom (by
      have hx : e.inv.obj (e.hom.obj x) = x := congrArg (fun F => F.obj x) e.hom_inv
      have hy : e.inv.obj (e.hom.obj y) = y := congrArg (fun F => F.obj y) e.hom_inv
      rw [hx, hy])
  hom_inv_id := by
    have hm := enrichedFunctor_map_congr e.hom_inv x y
    simpa [EnrichedFunctor.comp, EnrichedFunctor.id, Category.assoc] using hm
  inv_hom_id := by
    have hx : e.inv.obj (e.hom.obj x) = x := congrArg (fun F => F.obj x) e.hom_inv
    have hy : e.inv.obj (e.hom.obj y) = y := congrArg (fun F => F.obj y) e.hom_inv
    have hm := enrichedFunctor_map_congr e.inv_hom (e.hom.obj x) (e.hom.obj y)
    have hnat : eqToHom (by rw [hx, hy] :
        (e.inv.obj (e.hom.obj x) ⟶[SSet.{0}] e.inv.obj (e.hom.obj y)) = (x ⟶[SSet.{0}] y)) ≫
        e.hom.map x y =
        e.hom.map (e.inv.obj (e.hom.obj x)) (e.inv.obj (e.hom.obj y)) ≫
          eqToHom (by rw [hx, hy]) := by
      generalize_proofs p1 p2
      revert p1 p2
      rw [hx, hy]
      intro p1 p2
      simp
    rw [Category.assoc, hnat, ← Category.assoc]
    simpa [EnrichedFunctor.comp, EnrichedFunctor.id] using hm

-- ============================================================
-- Section 2: Simplicial Homotopy Equivalence & hornHom0n
-- ============================================================

def homotopyPostcomp {X Y Z : SSet.{0}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) (k : Y ⟶ Z) : SSet.Homotopy (f ≫ k) (g ≫ k) where
  h := H.h ≫ k
  h₀ := by
    change SSet.ι₀ ≫ (H.h ≫ k) = f ≫ k
    rw [← Category.assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ (H.h ≫ k) = g ≫ k
    rw [← Category.assoc, H.h₁]
  rel := by
    ext m x
    exact x.1.2.elim

def homotopyPrecomp {W X Y : SSet.{0}} (u : W ⟶ X) {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy (u ≫ f) (u ≫ g) where
  h := (u ▷ (Δ[1] : SSet.{0})) ≫ H.h
  h₀ := by
    have hι : SSet.ι₀ ≫ (u ▷ (Δ[1] : SSet.{0})) = u ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    change SSet.ι₀ ≫ ((u ▷ (Δ[1] : SSet.{0})) ≫ H.h) = u ≫ f
    rw [← Category.assoc, hι, Category.assoc, H.h₀]
  h₁ := by
    have hι : SSet.ι₁ ≫ (u ▷ (Δ[1] : SSet.{0})) = u ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    change SSet.ι₁ ≫ ((u ▷ (Δ[1] : SSet.{0})) ≫ H.h) = u ≫ g
    rw [← Category.assoc, hι, Category.assoc, H.h₁]
  rel := by
    ext m x
    exact x.1.2.elim

lemma simplicialHomotopyRel_postcomp {X Y Z : SSet.{0}} {f g : X ⟶ Y}
    (h : SimplicialHomotopyRel f g) (k : Y ⟶ Z) :
    SimplicialHomotopyRel (f ≫ k) (g ≫ k) := by
  induction h with
  | rel _ _ hfg => exact Relation.EqvGen.rel _ _ ⟨homotopyPostcomp hfg.some k⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma simplicialHomotopyRel_precomp {W X Y : SSet.{0}} (u : W ⟶ X) {f g : X ⟶ Y}
    (h : SimplicialHomotopyRel f g) :
    SimplicialHomotopyRel (u ≫ f) (u ≫ g) := by
  induction h with
  | rel _ _ hfg => exact Relation.EqvGen.rel _ _ ⟨homotopyPrecomp u hfg.some⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma isSimplicialHomotopyEquiv_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    IsSimplicialHomotopyEquiv f :=
  ⟨inv f, by simp [SimplicialHomotopyRel]; exact Relation.EqvGen.refl _,
    by simp [SimplicialHomotopyRel]; exact Relation.EqvGen.refl _⟩

lemma isSimplicialHomotopyEquiv_comp {X Y Z : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSimplicialHomotopyEquiv f) (hg : IsSimplicialHomotopyEquiv g) :
    IsSimplicialHomotopyEquiv (f ≫ g) := by
  rcases hf with ⟨f', hf1, hf2⟩
  rcases hg with ⟨g', hg1, hg2⟩
  refine ⟨g' ≫ f', ?_, ?_⟩
  · have h1 : SimplicialHomotopyRel (f ≫ (g ≫ g') ≫ f') (f ≫ 𝟙 Y ≫ f') :=
      simplicialHomotopyRel_precomp f (simplicialHomotopyRel_postcomp hg1 f')
    rw [Category.id_comp] at h1
    have htr : SimplicialHomotopyRel (f ≫ (g ≫ g') ≫ f') (𝟙 X) :=
      Relation.EqvGen.trans _ _ _ h1 hf1
    simpa [Category.assoc] using htr
  · have h2 : SimplicialHomotopyRel (g' ≫ (f' ≫ f) ≫ g) (g' ≫ 𝟙 Y ≫ g) :=
      simplicialHomotopyRel_precomp g' (simplicialHomotopyRel_postcomp hf2 g)
    rw [Category.id_comp] at h2
    have htr : SimplicialHomotopyRel (g' ≫ (f' ≫ f) ≫ g) (𝟙 Z) :=
      Relation.EqvGen.trans _ _ _ h2 hg2
    simpa [Category.assoc] using htr

lemma mapπ₀_eq_of_homotopy {X Y : SSet.{0}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.mapπ₀ f = SSet.mapπ₀ g := by
  funext c
  induction c using SSet.π₀.rec with
  | mk x =>
    simp only [SSet.mapπ₀_mk]
    let s0 : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0 :=
      SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    let p1 : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
      (X.map s0.op x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    let e : Y _⦋1⦌ := H.h.app (op ⦋1⦌) p1
    have hsrc : Y.δ 1 e = f.app (op ⦋0⦌) x := by
      have hnat : Y.map (SimplexCategory.δ (1 : Fin 2)).op e =
          H.h.app (op ⦋0⦌)
            ((X ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (1 : Fin 2)).op p1) :=
        (ConcreteCategory.congr_hom
          (H.h.naturality (SimplexCategory.δ (1 : Fin 2)).op) p1).symm
      have hh0 : H.h.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) x) = f.app (op ⦋0⦌) x :=
        ConcreteCategory.congr_hom (congr_app H.h₀ (op ⦋0⦌)) x
      change Y.map (SimplexCategory.δ (1 : Fin 2)).op e = f.app (op ⦋0⦌) x
      rw [hnat, ← hh0]
      congr 1
      change (X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map s0.op x),
        (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (SSet.ι₀.app (op ⦋0⦌) x)
      apply Prod.ext
      · rw [← CategoryTheory.Functor.map_comp_apply]
        have hcomp : SimplexCategory.δ (1 : Fin 2) ≫ s0 = 𝟙 ⦋0⦌ := by
          ext i; fin_cases i; rfl
        rw [← op_comp, hcomp, op_id, CategoryTheory.Functor.map_id_apply]
        rfl
      · apply SSet.stdSimplex.ext
        intro i
        fin_cases i
        rfl
    have htgt : Y.δ 0 e = g.app (op ⦋0⦌) x := by
      have hnat : Y.map (SimplexCategory.δ (0 : Fin 2)).op e =
          H.h.app (op ⦋0⦌)
            ((X ⊗ (Δ[1] : SSet.{0})).map (SimplexCategory.δ (0 : Fin 2)).op p1) :=
        (ConcreteCategory.congr_hom
          (H.h.naturality (SimplexCategory.δ (0 : Fin 2)).op) p1).symm
      have hh1 : H.h.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) x :=
        ConcreteCategory.congr_hom (congr_app H.h₁ (op ⦋0⦌)) x
      change Y.map (SimplexCategory.δ (0 : Fin 2)).op e = g.app (op ⦋0⦌) x
      rw [hnat, ← hh1]
      congr 1
      change (X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map s0.op x),
        (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (SSet.ι₁.app (op ⦋0⦌) x)
      apply Prod.ext
      · rw [← CategoryTheory.Functor.map_comp_apply]
        have hcomp : SimplexCategory.δ (0 : Fin 2) ≫ s0 = 𝟙 ⦋0⦌ := by
          ext i; fin_cases i; rfl
        rw [← op_comp, hcomp, op_id, CategoryTheory.Functor.map_id_apply]
        rfl
      · apply SSet.stdSimplex.ext
        intro i
        fin_cases i
        rfl
    exact SSet.π₀.sound ⟨e, hsrc, htgt⟩

lemma mapπ₀_eq_of_simplicialHomotopyRel {X Y : SSet.{0}} {f g : X ⟶ Y}
    (h : SimplicialHomotopyRel f g) : SSet.mapπ₀ f = SSet.mapπ₀ g := by
  induction h with
  | rel _ _ hfg => exact mapπ₀_eq_of_homotopy hfg.some
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma bijective_mapπ₀_of_isSimplicialHomotopyEquiv {X Y : SSet.{0}} {f : X ⟶ Y}
    (hf : IsSimplicialHomotopyEquiv f) : Function.Bijective (SSet.mapπ₀ f) := by
  rcases hf with ⟨g, hfg, hgf⟩
  have h1 := mapπ₀_eq_of_simplicialHomotopyRel hfg
  have h2 := mapπ₀_eq_of_simplicialHomotopyRel hgf
  refine ⟨fun a b hab => ?_, fun y => ⟨SSet.mapπ₀ g y, ?_⟩⟩
  · have ha : SSet.mapπ₀ g (SSet.mapπ₀ f a) = a := by
      rw [← SSet.mapπ₀_comp_apply, h1, SSet.mapπ₀_id_apply]
    have hb : SSet.mapπ₀ g (SSet.mapπ₀ f b) = b := by
      rw [← SSet.mapπ₀_comp_apply, h1, SSet.mapπ₀_id_apply]
    rw [← ha, ← hb, hab]
  · rw [← SSet.mapπ₀_comp_apply, h2, SSet.mapπ₀_id_apply]

-- Contractibility of hornHom0n n and CDelta(0, n)

def drop1Path (n : ℕ) (hn : 1 < n)
    (p : SimplicialThickening.Path (ULift.up (0 : Fin (n + 1))) (ULift.up (Fin.last n))) :
    SimplicialThickening.Path (ULift.up (0 : Fin (n + 1))) (ULift.up (Fin.last n)) where
  I := {t | t ∈ p.I ∧ t.down.val ≠ 1}
  left := ⟨p.left, by simp⟩
  right := ⟨p.right, by simp; omega⟩
  left_le _ ht := p.left_le _ ht.1
  le_right _ ht := p.le_right _ ht.1

def midPath (n : ℕ) (hn : 1 < n) :
    SimplicialThickening.Path (ULift.up (0 : Fin (n + 1))) (ULift.up (Fin.last n)) where
  I := {t | t.down.val ≠ 1}
  left := by simp
  right := by simp; omega
  left_le t _ := Fin.zero_le t.down
  le_right t _ := Fin.le_last t.down

def topPath (n : ℕ) :
    SimplicialThickening.Path (ULift.up (0 : Fin (n + 1))) (ULift.up (Fin.last n)) where
  I := Set.univ
  left := trivial
  right := trivial
  left_le t _ := Fin.zero_le t.down
  le_right t _ := Fin.le_last t.down

lemma isSimplicialHomotopyEquiv_hornHom0n_ι (n : ℕ) (hn : 1 < n) :
    IsSimplicialHomotopyEquiv (hornHom0n n).ι := by
  let Y : SSet.{0} :=
    SimplicialCategory.sHom
      (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))))
      (SimplicialThickening.mk (ULift.up (Fin.last n)))
  let K : SSet.{0} := ((hornHom0n n : Y.Subcomplex) : SSet.{0})
  let M0Y : Y _⦋0⦌ := (CategoryTheory.Functor.const _).obj (midPath n hn)
  have hM0 : M0Y ∈ (hornHom0n n).obj (op ⦋0⦌) := by
    intro hbad
    have h1 := hbad.1 ⟨1, by omega⟩ (by simp)
    exact h1 rfl
  let M0 : K _⦋0⦌ := ⟨M0Y, hM0⟩
  let top0 : Y _⦋0⦌ := (CategoryTheory.Functor.const _).obj (topPath n)
  let r1 : K ⟶ K :=
    { app := fun m => TypeCat.ofHom fun φ =>
        ⟨{ obj := fun s => drop1Path n hn (φ.1.obj s)
           map := fun {s t} h => ⟨⟨⟨fun x hx => ⟨(φ.1.map h).1.1.1 hx.1, hx.2⟩⟩⟩⟩ },
         by
           intro hbad
           exact (hbad.1 ⟨1, by omega⟩ (by simp)).2 rfl⟩
      naturality := fun m k α => by
        ext φ
        apply Subtype.ext
        exact CategoryTheory.Functor.ext (fun _ => rfl) }
  have hH1 : SSet.Homotopy r1 (𝟙 K) :=
    { h :=
        { app := fun m => TypeCat.ofHom fun p =>
            ⟨{ obj := fun s =>
                 if (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0 then
                   drop1Path n hn (p.1.1.obj s)
                 else p.1.1.obj s
               map := fun {s t} h => ⟨⟨⟨fun x hx => by
                 have hle : (SSet.stdSimplex.objEquiv p.2).toOrderHom s ≤
                     (SSet.stdSimplex.objEquiv p.2).toOrderHom t :=
                   (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h)
                 by_cases hs : (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0
                 · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                   · simp only [hs, ht, ↓reduceIte] at hx ⊢
                     exact ⟨(p.1.1.map h).1.1.1 hx.1, hx.2⟩
                   · simp only [hs, ht, ↓reduceIte] at hx ⊢
                     exact (p.1.1.map h).1.1.1 hx.1
                 · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                   · exfalso
                     exact hs (Fin.ext (Nat.eq_zero_of_le_zero (by simpa [ht] using hle)))
                   · simp only [hs, ht, ↓reduceIte] at hx ⊢
                     exact (p.1.1.map h).1.1.1 hx⟩⟩⟩ },
             by
               intro hbad
               by_cases hlast : (SSet.stdSimplex.objEquiv p.2).toOrderHom
                   (Fin.last m.unop.len) = 0
               · have h1 := hbad.1 ⟨1, by omega⟩ (by simp)
                 simp [hlast, drop1Path] at h1
               · apply p.1.2
                 refine ⟨fun t ht => ?_, fun t ht => ?_⟩
                 · have h1 := hbad.1 t ht
                   simpa [hlast] using h1
                 · by_cases h0 : (SSet.stdSimplex.objEquiv p.2).toOrderHom 0 = 0
                   · by_cases ht1 : t.val = 1
                     · left; omega
                     · exact hbad.2 t (by simp [h0, drop1Path, ht, ht1])
                   · exact hbad.2 t (by simpa [h0] using ht)⟩
          naturality := fun m k α => by
            ext p
            apply Subtype.ext
            exact CategoryTheory.Functor.ext (fun _ => rfl) }
      h₀ := by
        ext m φ
        apply Subtype.ext
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (0 : Fin 2) = 0 then drop1Path n hn (φ.1.obj s) else φ.1.obj s) =
          drop1Path n hn (φ.1.obj s)
        simp
      h₁ := by
        ext m φ
        apply Subtype.ext
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (1 : Fin 2) = 0 then drop1Path n hn (φ.1.obj s) else φ.1.obj s) = φ.1.obj s
        simp
      rel := by ext m x; exact x.1.2.elim }
  have hH2 : SSet.Homotopy r1 (SSet.const M0) :=
    { h :=
        { app := fun m => TypeCat.ofHom fun p =>
            ⟨{ obj := fun s =>
                 if (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0 then
                   drop1Path n hn (p.1.1.obj s)
                 else midPath n hn
               map := fun {s t} h => ⟨⟨⟨fun x hx => by
                 have hle : (SSet.stdSimplex.objEquiv p.2).toOrderHom s ≤
                     (SSet.stdSimplex.objEquiv p.2).toOrderHom t :=
                   (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h)
                 by_cases hs : (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0
                 · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                   · simp only [hs, ht, ↓reduceIte] at hx ⊢
                     exact ⟨(p.1.1.map h).1.1.1 hx.1, hx.2⟩
                   · simp only [hs, ht, ↓reduceIte] at hx ⊢
                     exact hx.2
                 · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                   · exfalso
                     exact hs (Fin.ext (Nat.eq_zero_of_le_zero (by simpa [ht] using hle)))
                   · simp only [hs, ht, ↓reduceIte] at hx ⊢
                     exact hx⟩⟩⟩ },
             by
               intro hbad
               have h1 := hbad.1 ⟨1, by omega⟩ (by simp)
               by_cases hlast : (SSet.stdSimplex.objEquiv p.2).toOrderHom
                   (Fin.last m.unop.len) = 0 <;>
                 simp [hlast, drop1Path, midPath] at h1⟩
          naturality := fun m k α => by
            ext p
            apply Subtype.ext
            exact CategoryTheory.Functor.ext (fun _ => rfl) }
      h₀ := by
        ext m φ
        apply Subtype.ext
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (0 : Fin 2) = 0 then drop1Path n hn (φ.1.obj s) else midPath n hn) =
          drop1Path n hn (φ.1.obj s)
        simp
      h₁ := by
        ext m φ
        apply Subtype.ext
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (1 : Fin 2) = 0 then drop1Path n hn (φ.1.obj s) else midPath n hn) =
          midPath n hn
        simp
      rel := by ext m x; exact x.1.2.elim }
  have hH3 : SSet.Homotopy (𝟙 Y) (SSet.const top0) :=
    { h :=
        { app := fun m => TypeCat.ofHom fun p =>
            { obj := fun s =>
                if (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0 then
                  p.1.obj s
                else topPath n
              map := fun {s t} h => ⟨⟨⟨fun x hx => by
                have hle : (SSet.stdSimplex.objEquiv p.2).toOrderHom s ≤
                    (SSet.stdSimplex.objEquiv p.2).toOrderHom t :=
                  (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h)
                by_cases hs : (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0
                · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                  · simp only [hs, ht, ↓reduceIte] at hx ⊢
                    exact (p.1.map h).1.1.1 hx
                  · simp only [hs, ht, ↓reduceIte] at hx ⊢
                    exact trivial
                · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                  · exfalso
                    exact hs (Fin.ext (Nat.eq_zero_of_le_zero (by simpa [ht] using hle)))
                  · simp only [hs, ht, ↓reduceIte] at hx ⊢
                    exact trivial⟩⟩⟩ }
          naturality := fun m k α => by
            ext p
            exact CategoryTheory.Functor.ext (fun _ => rfl) }
      h₀ := by
        ext m φ
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (0 : Fin 2) = 0 then φ.obj s else topPath n) = φ.obj s
        simp
      h₁ := by
        ext m φ
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (1 : Fin 2) = 0 then φ.obj s else topPath n) = topPath n
        simp
      rel := by ext m x; exact x.1.2.elim }
  have hH4 : SSet.Homotopy (SSet.const M0Y : Y ⟶ Y) (SSet.const top0) :=
    { h :=
        { app := fun m => TypeCat.ofHom fun p =>
            { obj := fun s =>
                if (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0 then
                  midPath n hn
                else topPath n
              map := fun {s t} h => ⟨⟨⟨fun x hx => by
                have hle : (SSet.stdSimplex.objEquiv p.2).toOrderHom s ≤
                    (SSet.stdSimplex.objEquiv p.2).toOrderHom t :=
                  (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h)
                by_cases hs : (SSet.stdSimplex.objEquiv p.2).toOrderHom s = 0
                · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                  · simp only [hs, ht, ↓reduceIte] at hx ⊢
                    exact hx
                  · simp only [hs, ht, ↓reduceIte] at hx ⊢
                    exact trivial
                · by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
                  · exfalso
                    exact hs (Fin.ext (Nat.eq_zero_of_le_zero (by simpa [ht] using hle)))
                  · simp only [hs, ht, ↓reduceIte] at hx ⊢
                    exact trivial⟩⟩⟩ }
          naturality := fun m k α => by
            ext p
            exact CategoryTheory.Functor.ext (fun _ => rfl) }
      h₀ := by
        ext m φ
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (0 : Fin 2) = 0 then midPath n hn else topPath n) = midPath n hn
        simp
      h₁ := by
        ext m φ
        refine CategoryTheory.Functor.ext fun s => ?_
        change (if (1 : Fin 2) = 0 then midPath n hn else topPath n) = topPath n
        simp
      rel := by ext m x; exact x.1.2.elim }
  refine ⟨SSet.const M0, ?_, ?_⟩
  · have hcomp : (hornHom0n n).ι ≫ SSet.const M0 = SSet.const M0 := by
      ext m φ; rfl
    rw [hcomp]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hH2⟩))
      (Relation.EqvGen.rel _ _ ⟨hH1⟩)
  · have hcomp : (SSet.const M0 : Y ⟶ K) ≫ (hornHom0n n).ι = (SSet.const M0Y : Y ⟶ Y) := by
      ext m φ; rfl
    rw [hcomp]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨hH4⟩)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hH3⟩))

-- ============================================================
-- Section 3: Explicit Rigidification HornCat of Λ[n, 0]
-- ============================================================

def sHomCast {E : Type} [Category.{0} E] [SimplicialCategory E]
    {a a' b b' : E} (ha : a = a') (hb : b = b') :
    (a ⟶[SSet.{0}] b) ⟶ (a' ⟶[SSet.{0}] b') :=
  eqToHom (by subst ha; subst hb; rfl)

instance isIso_sHomCast {E : Type} [Category.{0} E] [SimplicialCategory E]
    {a a' b b' : E} (ha : a = a') (hb : b = b') :
    IsIso (sHomCast ha hb) := by
  subst ha; subst hb; dsimp only [sHomCast]; infer_instance

lemma sHomCast_app_comp {E : Type} [Category.{0} E] [SimplicialCategory E]
    {a₁ a₂ a₃ b₁ b₂ b₃ : E} (ha1 : a₁ = a₂) (ha2 : a₂ = a₃) (hb1 : b₁ = b₂) (hb2 : b₂ = b₃)
    (m : SimplexCategoryᵒᵖ) (z : (a₁ ⟶[SSet.{0}] b₁).obj m) :
    (sHomCast ha2 hb2).app m ((sHomCast ha1 hb1).app m z) =
      (sHomCast (ha1.trans ha2) (hb1.trans hb2)).app m z := by
  subst ha1; subst ha2; subst hb1; subst hb2; rfl

lemma sHomCast_rfl {E : Type} [Category.{0} E] [SimplicialCategory E] (a b : E) :
    sHomCast (rfl : a = a) (rfl : b = b) = 𝟙 (a ⟶[SSet.{0}] b) := rfl

lemma sHomCast_comp {E : Type} [Category.{0} E] [SimplicialCategory E]
    {a₁ a₂ a₃ b₁ b₂ b₃ : E} (ha1 : a₁ = a₂) (ha2 : a₂ = a₃) (hb1 : b₁ = b₂) (hb2 : b₂ = b₃) :
    sHomCast ha1 hb1 ≫ sHomCast ha2 hb2 = sHomCast (ha1.trans ha2) (hb1.trans hb2) := by
  subst ha1; subst ha2; subst hb1; subst hb2; simp [sHomCast]

lemma sHomCast_eId {E : Type} [Category.{0} E] [SimplicialCategory E]
    {a a' : E} (ha : a = a') :
    eId SSet.{0} a ≫ sHomCast ha ha = eId SSet.{0} a' := by
  subst ha; simp [sHomCast]

lemma sHomCast_eComp {E : Type} [Category.{0} E] [SimplicialCategory E]
    {a a' b b' c c' : E} (ha : a = a') (hb : b = b') (hc : c = c') :
    (sHomCast ha hb ⊗ₘ sHomCast hb hc) ≫ eComp SSet.{0} a' b' c' =
      eComp SSet.{0} a b c ≫ sHomCast ha hc := by
  subst ha; subst hb; subst hc; simp [sHomCast]

lemma eComp_assoc_apply {E : Type} [Category.{0} E] [SimplicialCategory E]
    {w x y z : E} {m : SimplexCategoryᵒᵖ}
    (a : (w ⟶[SSet.{0}] x).obj m) (b : (x ⟶[SSet.{0}] y).obj m) (c : (y ⟶[SSet.{0}] z).obj m) :
    (eComp SSet.{0} w y z).app m ((eComp SSet.{0} w x y).app m (a, b), c) =
      (eComp SSet.{0} w x z).app m (a, (eComp SSet.{0} x y z).app m (b, c)) := by
  exact ConcreteCategory.congr_hom (congr_app (e_assoc SSet.{0} w x y z) m) ⟨a, ⟨b, c⟩⟩

def hornPathPred (n : ℕ) {a b : ULift.{0} (Fin (n + 1))}
    (p : SimplicialThickening.Path a b) : Prop :=
  ¬ ((∀ t : Fin (n + 1), 1 ≤ t.val → ULift.up t ∈ p.I) ∧
     (∀ t : Fin (n + 1), ULift.up t ∈ p.I → t.val ≤ 1 ∨ t.val = n))

def hornChainPred (n : ℕ) {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m) : Prop :=
  ¬ ((∀ t : Fin (n + 1), 1 ≤ t.val → ULift.up t ∈ (φ.obj (Fin.last m.unop.len)).I) ∧
     (∀ t : Fin (n + 1), ULift.up t ∈ (φ.obj 0).I → t.val ≤ 1 ∨ t.val = n))

lemma hornChainPred_id (n : ℕ) (hn : 1 < n) (a : ULift.{0} (Fin (n + 1))) (m : SimplexCategoryᵒᵖ) :
    hornChainPred n ((CategoryTheory.Functor.const _).obj (𝟙 (SimplicialThickening.mk a)) :
      (nerve (SimplicialThickening.Path a a)).obj m) := by
  intro hbad
  have h1 := hbad.1 ⟨1, by omega⟩ (by simp)
  have h2 := hbad.1 (Fin.last n) (by simp; omega)
  change ULift.up ⟨1, by omega⟩ = a at h1
  change ULift.up (Fin.last n) = a at h2
  have heq : (1 : ℕ) = n := congrArg (fun u : ULift (Fin (n + 1)) => u.down.val) (h1.trans h2.symm)
  omega

lemma hornChainPred_comp (n : ℕ) (hn : 1 < n)
    {a b c : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    {φ : (nerve (SimplicialThickening.Path a b)).obj m}
    {ψ : (nerve (SimplicialThickening.Path b c)).obj m}
    (hφ : hornChainPred n φ) (hψ : hornChainPred n ψ) :
    hornChainPred n
      (φ.prod' ψ ⋙ SimplicialThickening.compFunctor
        (SimplicialThickening.mk a) (SimplicialThickening.mk b) (SimplicialThickening.mk c)) := by
  intro hbad
  have hb0 : ULift.up b.down ∈ ((φ.obj 0).I ∪ (ψ.obj 0).I) := Or.inl (φ.obj 0).right
  have hbcase : b.down.val ≤ 1 ∨ b.down.val = n := hbad.2 b.down hb0
  rcases hbcase with hble1 | hbn
  · apply hψ
    refine ⟨fun t ht => ?_, fun t ht => hbad.2 t (Or.inr ht)⟩
    by_cases ht1 : t.val = 1
    · by_cases hb1 : b.down.val = 1
      · have htb : ULift.up t = b := ULift.ext _ _ (Fin.ext (ht1.trans hb1.symm))
        rw [htb]
        exact (ψ.obj (Fin.last m.unop.len)).left
      · rcases hbad.1 t ht with hL | hR
        · have hle := (φ.obj (Fin.last m.unop.len)).le_right _ hL
          have : t.val ≤ b.down.val := hle
          omega
        · exact hR
    · rcases hbad.1 t ht with hL | hR
      · have hle := (φ.obj (Fin.last m.unop.len)).le_right _ hL
        have : t.val ≤ b.down.val := hle
        omega
      · exact hR
  · apply hφ
    refine ⟨fun t ht => ?_, fun t ht => hbad.2 t (Or.inl ht)⟩
    by_cases htn : t.val = n
    · have htb : ULift.up t = b := ULift.ext _ _ (Fin.ext (htn.trans hbn.symm))
      rw [htb]
      exact (φ.obj (Fin.last m.unop.len)).right
    · rcases hbad.1 t ht with hL | hR
      · exact hL
      · have hle := (ψ.obj (Fin.last m.unop.len)).left_le _ hR
        have : b.down.val ≤ t.val := hle
        omega

lemma hornPathPred_id (n : ℕ) (hn : 1 < n) (a : ULift.{0} (Fin (n + 1))) :
    hornPathPred n (𝟙 (SimplicialThickening.mk a) : SimplicialThickening.Path a a) :=
  hornChainPred_id n hn a (op ⦋0⦌)

def pathComp {J : Type*} [LinearOrder J] {a b c : J}
    (p : SimplicialThickening.Path a b) (q : SimplicialThickening.Path b c) :
    SimplicialThickening.Path a c :=
  { I := p.I ∪ q.I
    left := Or.inl p.left
    right := Or.inr q.right
    left_le := fun l hl => by
      rcases hl with h | h
      · exact p.left_le l h
      · exact (SimplicialThickening.Path.le p).trans (q.left_le l h)
    le_right := fun l hl => by
      rcases hl with h | h
      · exact (p.le_right l h).trans (SimplicialThickening.Path.le q)
      · exact q.le_right l h }

lemma hornPathPred_comp (n : ℕ) (hn : 1 < n)
    {a b c : ULift.{0} (Fin (n + 1))}
    {p : SimplicialThickening.Path a b} {q : SimplicialThickening.Path b c}
    (hp : hornPathPred n p) (hq : hornPathPred n q) :
    hornPathPred n (pathComp p q) :=
  hornChainPred_comp n hn (m := op ⦋0⦌)
    (φ := (CategoryTheory.Functor.const _).obj p)
    (ψ := (CategoryTheory.Functor.const _).obj q) hp hq

structure HornCat (n : ℕ) (hn : 1 < n) where
  as : ULift.{0} (Fin (n + 1))

lemma HornCat.ext {n : ℕ} {hn : 1 < n} {x y : HornCat n hn} (h : x.as = y.as) : x = y := by
  cases x; cases y; congr

instance (n : ℕ) (hn : 1 < n) : DecidableEq (HornCat n hn) :=
  fun x y => decidable_of_iff (x.as.down = y.as.down)
    ⟨fun h => HornCat.ext (ULift.ext _ _ h), fun h => by rw [h]⟩

def hornHom (n : ℕ) {hn : 1 < n} (x y : HornCat n hn) :
    (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex where
  obj m := Set.ofPred (hornChainPred n)
  map α φ hφ hbad :=
    hφ ⟨fun t ht =>
          (φ.map (homOfLE (Fin.le_last (α.unop.toOrderHom (Fin.last _))))).1.1.1 (hbad.1 t ht),
        fun t ht =>
          hbad.2 t ((φ.map (homOfLE (Fin.zero_le (α.unop.toOrderHom 0)))).1.1.1 ht)⟩

instance (n : ℕ) (hn : 1 < n) : Category.{0} (HornCat n hn) where
  Hom x y := { p : SimplicialThickening.Path x.as y.as // hornPathPred n p }
  id x := ⟨𝟙 (SimplicialThickening.mk x.as), hornPathPred_id n hn x.as⟩
  comp p q := ⟨pathComp p.1 q.1, hornPathPred_comp n hn p.2 q.2⟩
  id_comp p := by
    apply Subtype.ext; apply SimplicialThickening.Path.ext; ext t
    simp only [pathComp, SimplicialThickening.id_I, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | h); exact p.1.left; exact h, Or.inr⟩
  comp_id p := by
    apply Subtype.ext; apply SimplicialThickening.Path.ext; ext t
    simp only [pathComp, SimplicialThickening.id_I, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨by rintro (h | rfl); exact h; exact p.1.right, Or.inl⟩
  assoc p q r := by
    apply Subtype.ext; apply SimplicialThickening.Path.ext; ext t
    simp [pathComp, Set.union_assoc]

instance (n : ℕ) (hn : 1 < n) : SimplicialCategory (HornCat n hn) where
  Hom x y := ((hornHom n x y : (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex) :
    SSet.{0})
  id x :=
    { app := fun m => TypeCat.ofHom fun _ =>
        ⟨(CategoryTheory.Functor.const _).obj (𝟙 (SimplicialThickening.mk x.as)),
          hornChainPred_id n hn x.as m⟩
      naturality := fun _ _ _ => by ext; apply Subtype.ext; rfl }
  comp x y z :=
    { app := fun m => TypeCat.ofHom fun p =>
        ⟨p.1.1.prod' p.2.1 ⋙ SimplicialThickening.compFunctor
            (SimplicialThickening.mk x.as) (SimplicialThickening.mk y.as)
            (SimplicialThickening.mk z.as),
          hornChainPred_comp n hn p.1.2 p.2.2⟩
      naturality := fun _ _ _ => by ext p; apply Subtype.ext; rfl }
  id_comp x y := by
    ext m p
    apply Subtype.ext
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext; ext t
    change t ∈ ({x.as} : Set _) ∪ (p.1.obj s).I ↔ t ∈ (p.1.obj s).I
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | h); exact (p.1.obj s).left; exact h, Or.inr⟩
  comp_id x y := by
    ext m p
    apply Subtype.ext
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext; ext t
    change t ∈ (p.1.obj s).I ∪ ({y.as} : Set _) ↔ t ∈ (p.1.obj s).I
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact ⟨by rintro (h | rfl); exact h; exact (p.1.obj s).right, Or.inl⟩
  assoc w x y z := by
    ext m p
    apply Subtype.ext
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext; ext t
    change t ∈ ((p.1.1.obj s).I ∪ (p.2.1.1.obj s).I) ∪ (p.2.2.1.obj s).I ↔
      t ∈ (p.1.1.obj s).I ∪ ((p.2.1.1.obj s).I ∪ (p.2.2.1.obj s).I)
    simp [Set.union_assoc]
  homEquiv {x y} :=
    { toFun := fun p =>
        let p' : { q : SimplicialThickening.Path x.as y.as // hornPathPred n q } := p
        (SSet.unitHomEquiv _).symm ⟨nerveEquiv.symm p'.1, p'.2⟩
      invFun := fun f =>
        let s := SSet.unitHomEquiv _ f
        show x ⟶ y from
          show { q : SimplicialThickening.Path x.as y.as // hornPathPred n q } from
            ⟨nerveEquiv s.1, s.2⟩
      left_inv := fun p => by
        let p' : { q : SimplicialThickening.Path x.as y.as // hornPathPred n q } := p
        exact Subtype.ext (nerveEquiv.apply_symm_apply p'.1)
      right_inv := fun f => by
        apply (SSet.unitHomEquiv _).injective
        simp only [Equiv.apply_symm_apply]
        exact Subtype.ext (nerveEquiv.symm_apply_apply _) }
  homEquiv_id x := by
    ext m ⟨⟩
    apply Subtype.ext
    exact CategoryTheory.Functor.ext fun _ => rfl
  homEquiv_comp f g := by
    ext m ⟨⟩
    apply Subtype.ext
    exact CategoryTheory.Functor.ext fun _ => rfl

def jHorn (n : ℕ) (hn : 1 < n) : EnrichedFunctor SSet.{0} (HornCat n hn) (CDelta n) where
  obj x := SimplicialThickening.mk x.as
  map x y := (hornHom n x y).ι
  map_id _ := by ext m ⟨⟩; rfl
  map_comp _ _ _ := by ext m p; rfl

lemma horn_mem_exists_missing {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}).obj m) :
    ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ∀ i : Fin (m.unop.len + 1), (SSet.stdSimplex.objEquiv σ.1).toOrderHom i ≠ r := by
  have hne : Set.range (SSet.stdSimplex.objEquiv σ.1).toOrderHom ∪ {(0 : Fin (n + 1))} ≠
      Set.univ := σ.2
  rw [Set.ne_univ_iff_exists_notMem] at hne
  rcases hne with ⟨r, hr⟩
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hr
  refine ⟨r, ?_, hr.1⟩
  have h0 : r.val ≠ 0 := fun h => hr.2 (Fin.ext h)
  omega

def liftHornFunctor (n : ℕ) (hn : 1 < n) {d : ℕ}
    (σ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋d⦌) :
    EnrichedFunctor SSet.{0} (CDelta d) (HornCat n hn) where
  obj i := ⟨(SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap i.as⟩
  map a b :=
    { app := fun m => TypeCat.ofHom fun ψ =>
        ⟨((SimplicialThickening.functor
            (SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap).map a b).app m ψ,
          by
            rcases horn_mem_exists_missing σ with ⟨r, hr1, hrnot⟩
            intro hbad
            rcases hbad.1 r hr1 with ⟨u, _, hu⟩
            exact hrnot u.down (congrArg ULift.down hu)⟩
      naturality := fun _ _ _ => by ext ψ; apply Subtype.ext; rfl }
  map_id i := by
    ext m ⟨⟩
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congr_app ((SimplicialThickening.functor
        (SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap).map_id i) m) PUnit.unit
  map_comp a b c := by
    ext m p
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congr_app ((SimplicialThickening.functor
        (SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap).map_comp a b c) m) p

def etaHorn (n : ℕ) (hn : 1 < n) :
    ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶
      SimplicialNerve (HornCat n hn) where
  app m := TypeCat.ofHom fun σ => liftHornFunctor n hn (d := m.unop.len) σ
  naturality m k α := by
    ext σ
    refine EnrichedFunctor.ext SSet.{0} (fun i => rfl) fun a b => ?_
    ext l ψ
    apply Subtype.ext
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext
    ext t
    simp only [SimplicialNerve, SimplicialThickening.functor, EnrichedFunctor.comp,
      liftHornFunctor, nerveMap_app, SimplicialThickening.functorMap, Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨ULift.up (α.unop.toOrderHom v.down), ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩

lemma etaHorn_comp_jHorn (n : ℕ) (hn : 1 < n) :
    etaHorn n hn ≫ simplicialNerveMap (jHorn n hn) = (SSet.horn n 0).ι ≫ etaDelta n := by
  ext m σ
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun a b => ?_
  ext l ψ
  refine CategoryTheory.Functor.ext fun s => ?_
  ext t
  change t ∈ ((SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap '' (ψ.obj s).I) ↔ _
  have heq : (etaDelta n).app m σ.1 =
      SimplicialThickening.functor (SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap := by
    dsimp only [etaDelta]
    change (SimplicialThickening.functor (SSet.stdSimplex.objEquiv σ.1).toOrderHom.uliftMap).comp
      SSet.{0} (EnrichedFunctor.id SSet.{0} (CDelta n)) = _
    exact enrichedFunctor_comp_id _
  change _ ↔ t ∈ (((((etaDelta n).app m σ.1).map a b).app l ψ).obj s).I
  rw [heq]
  rfl

def eHorn (n : ℕ) (hn : 1 < n) : EnrichedFunctor SSet.{0} (CDelta 1) (HornCat n hn) :=
  (etaHorn n hn).app (op ⦋1⦌)
    ((edge01Simplex n hn).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

lemma etaDelta_comp_eHorn (n : ℕ) (hn : 1 < n) :
    etaDelta 1 ≫ simplicialNerveMap (eHorn n hn) = edge01Simplex n hn ≫ etaHorn n hn := by
  apply SSet.yonedaEquiv.injective
  rw [etaDelta_comp_simplicialNerveMap, SSet.yonedaEquiv_comp]
  erw [Equiv.apply_symm_apply]
  rfl

lemma eHorn_comp_jHorn (n : ℕ) (hn : 1 < n) :
    (eHorn n hn).comp SSet.{0} (jHorn n hn) = edge01Delta n hn := by
  refine EnrichedFunctor.ext SSet.{0} (fun i => rfl) fun a b => ?_
  ext m ψ
  refine CategoryTheory.Functor.ext fun s => ?_
  ext t
  rfl

-- Helper simplices in Λ[n, 0]

def hornVertex (n : ℕ) (hn : 1 < n) (x : Fin (n + 1)) :
    ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ => x, fun _ _ _ => le_rfl⟩),
    by
      intro hEq
      let r : Fin (n + 1) := if x.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hmem := Set.eq_univ_iff_forall.mp hEq r
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨i, hi⟩ | hr0
      · simp only [SSet.stdSimplex.asOrderHom, Equiv.apply_symm_apply] at hi
        have hval : x.val = r.val := congrArg Fin.val hi
        by_cases hx : x.val = 1 <;> simp [r, hx] at hval <;> omega
      · have hval : r.val = 0 := congrArg Fin.val hr0
        by_cases hx : x.val = 1 <;> simp [r, hx] at hval <;> omega⟩

def hornObjOfPhi {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    (x : HornCat n hn) : E :=
  (Φ.app (op ⦋0⦌) (hornVertex n hn x.as.down)).obj (SimplicialThickening.mk (ULift.up 0))

lemma phi_obj_eq {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {d : ℕ} (σ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋d⦌)
    (i : Fin (d + 1)) :
    (Φ.app (op ⦋d⦌) σ).obj (SimplicialThickening.mk (ULift.up i)) =
      hornObjOfPhi hn Φ ⟨ULift.up ((SSet.stdSimplex.objEquiv σ.1).toOrderHom i)⟩ := by
  let c : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk ⟨fun _ => i, fun _ _ _ => le_rfl⟩
  have hnat := ConcreteCategory.congr_hom (Φ.naturality c.op) σ
  have hσ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}).map c.op σ =
      hornVertex n hn ((SSet.stdSimplex.objEquiv σ.1).toOrderHom i) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    rfl
  have hobj := congrArg (fun G => G.obj (SimplicialThickening.mk (ULift.up 0))) hnat
  simp only [types_comp_apply, hσ] at hobj
  exact hobj.symm

def hornSimplexOfFinset (n : ℕ) (T : Finset (Fin (n + 1))) {d : ℕ} (hd : T.card = d + 1)
    (hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ r ∉ T) :
    ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋d⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (T.orderEmbOfFin hd).toOrderHom),
    by
      rcases hMiss with ⟨r, hr1, hrT⟩
      intro hEq
      have hmem := Set.eq_univ_iff_forall.mp hEq r
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨i, hi⟩ | hr0
      · simp only [SSet.stdSimplex.asOrderHom, Equiv.apply_symm_apply] at hi
        have hmemT : r ∈ T := by
          rw [← hi]
          exact Finset.orderEmbOfFin_mem T hd i
        exact hrT hmemT
      · have : r.val = 0 := congrArg Fin.val hr0
        omega⟩

noncomputable def topFinset {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun t => ULift.up t ∈ (φ.obj (Fin.last m.unop.len)).I

lemma left_mem_topFinset {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m) : a.down ∈ topFinset φ := by
  simp [topFinset, (φ.obj (Fin.last m.unop.len)).left]

lemma right_mem_topFinset {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m) : b.down ∈ topFinset φ := by
  simp [topFinset, (φ.obj (Fin.last m.unop.len)).right]

lemma topFinset_card_pos {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m) : 0 < (topFinset φ).card :=
  Finset.card_pos.mpr ⟨a.down, left_mem_topFinset φ⟩

noncomputable def liftToTopFinset {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m) :
    let T := topFinset φ
    let d := T.card - 1
    let hd : T.card = d + 1 := (Nat.sub_add_cancel (topFinset_card_pos φ)).symm
    let isoT := T.orderIsoOfFin hd
    let ia : Fin (d + 1) := isoT.symm ⟨a.down, left_mem_topFinset φ⟩
    let ib : Fin (d + 1) := isoT.symm ⟨b.down, right_mem_topFinset φ⟩
    (nerve (SimplicialThickening.Path (ULift.up ia) (ULift.up ib))).obj m :=
  let T := topFinset φ
  let d := T.card - 1
  let hd : T.card = d + 1 := (Nat.sub_add_cancel (topFinset_card_pos φ)).symm
  let isoT := T.orderIsoOfFin hd
  let embT := T.orderEmbOfFin hd
  let ia : Fin (d + 1) := isoT.symm ⟨a.down, left_mem_topFinset φ⟩
  let ib : Fin (d + 1) := isoT.symm ⟨b.down, right_mem_topFinset φ⟩
  have hia : embT ia = a.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hib : embT ib = b.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  { obj := fun s =>
      { I := { u | ULift.up (embT u.down) ∈ (φ.obj s).I }
        left := by change ULift.up (embT ia) ∈ (φ.obj s).I; rw [hia]; exact (φ.obj s).left
        right := by change ULift.up (embT ib) ∈ (φ.obj s).I; rw [hib]; exact (φ.obj s).right
        left_le := fun u hu => by
          change ia ≤ u.down
          exact embT.le_iff_le.mp (by rw [hia]; exact (φ.obj s).left_le _ hu)
        le_right := fun u hu => by
          change u.down ≤ ib
          exact embT.le_iff_le.mp (by rw [hib]; exact (φ.obj s).le_right _ hu) }
    map := fun {s t} h => ⟨⟨⟨fun u hu => (φ.map h).1.1.1 hu⟩⟩⟩ }

noncomputable def evalAtomic {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path x.as y.as)).obj m)
    (hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.obj (Fin.last m.unop.len)).I) :
    (hornObjOfPhi hn Φ x ⟶[SSet.{0}] hornObjOfPhi hn Φ y).obj m :=
  let T := topFinset φ
  let d := T.card - 1
  let hd : T.card = d + 1 := (Nat.sub_add_cancel (topFinset_card_pos φ)).symm
  let isoT := T.orderIsoOfFin hd
  let embT := T.orderEmbOfFin hd
  let ix : Fin (d + 1) := isoT.symm ⟨x.as.down, left_mem_topFinset φ⟩
  let iy : Fin (d + 1) := isoT.symm ⟨y.as.down, right_mem_topFinset φ⟩
  let σT := hornSimplexOfFinset n T hd (by
    rcases hMiss with ⟨r, hr1, hr⟩
    exact ⟨r, hr1, by simp [T, topFinset, hr]⟩)
  have hix_emb : embT ix = x.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hiy_emb : embT iy = y.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hix : (SSet.stdSimplex.objEquiv σT.1).toOrderHom ix = x.as.down := by
    simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hix_emb
  have hiy : (SSet.stdSimplex.objEquiv σT.1).toOrderHom iy = y.as.down := by
    simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hiy_emb
  have hox : (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up ix)) =
      hornObjOfPhi hn Φ x := by
    rw [phi_obj_eq hn Φ σT ix, hix]
  have hoy : (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iy)) =
      hornObjOfPhi hn Φ y := by
    rw [phi_obj_eq hn Φ σT iy, hiy]
  (sHomCast hox hoy).app m
    (((Φ.app (op ⦋d⦌) σT).map
      (SimplicialThickening.mk (ULift.up ix))
      (SimplicialThickening.mk (ULift.up iy))).app m (liftToTopFinset φ))

lemma evalAtomic_eq {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    {φ₁ φ₂ : (nerve (SimplicialThickening.Path x.as y.as)).obj m}
    (h₁ : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ₁.obj (Fin.last m.unop.len)).I)
    (h₂ : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ₂.obj (Fin.last m.unop.len)).I)
    (hφ : φ₁ = φ₂) :
    evalAtomic hn Φ φ₁ h₁ = evalAtomic hn Φ φ₂ h₂ := by
  subst hφ; rfl

lemma evalAtomic_congr {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x₁ x₂ y₁ y₂ : HornCat n hn} (hx : x₁ = x₂) (hy : y₁ = y₂) {m : SimplexCategoryᵒᵖ}
    {φ₁ : (nerve (SimplicialThickening.Path x₁.as y₁.as)).obj m}
    {φ₂ : (nerve (SimplicialThickening.Path x₂.as y₂.as)).obj m}
    (h₁ : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ₁.obj (Fin.last m.unop.len)).I)
    (h₂ : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ₂.obj (Fin.last m.unop.len)).I)
    (hmem : ∀ s t, t ∈ (φ₁.obj s).I ↔ t ∈ (φ₂.obj s).I) :
    (sHomCast (congrArg (hornObjOfPhi hn Φ) hx) (congrArg (hornObjOfPhi hn Φ) hy)).app m
      (evalAtomic hn Φ φ₁ h₁) = evalAtomic hn Φ φ₂ h₂ := by
  subst hx; subst hy
  have heq : φ₁ = φ₂ := CategoryTheory.Functor.ext fun s =>
    SimplicialThickening.Path.ext (Set.ext (hmem s))
  subst heq; rfl

lemma evalAtomic_of_simplex {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {d' : ℕ} (σ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋d'⦌)
    {a b : Fin (d' + 1)} {m : SimplexCategoryᵒᵖ}
    (ψ : (nerve (SimplicialThickening.Path (ULift.up a) (ULift.up b))).obj m) :
    let g := (SSet.stdSimplex.objEquiv σ.1).toOrderHom
    let x : HornCat n hn := ⟨ULift.up (g a)⟩
    let y : HornCat n hn := ⟨ULift.up (g b)⟩
    let φ : (nerve (SimplicialThickening.Path x.as y.as)).obj m :=
      ((SimplicialThickening.functor g.uliftMap).map
        (SimplicialThickening.mk (ULift.up a))
        (SimplicialThickening.mk (ULift.up b))).app m ψ
    ∀ (hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.obj (Fin.last m.unop.len)).I),
      (sHomCast (phi_obj_eq hn Φ σ a) (phi_obj_eq hn Φ σ b)).app m
        (((Φ.app (op ⦋d'⦌) σ).map
          (SimplicialThickening.mk (ULift.up a))
          (SimplicialThickening.mk (ULift.up b))).app m ψ) =
        evalAtomic hn Φ φ hMiss := by
  intro g x y φ hMiss
  let S : Finset (Fin (d' + 1)) := topFinset ψ
  let dS := S.card - 1
  have hdS : S.card = dS + 1 := (Nat.sub_add_cancel (topFinset_card_pos ψ)).symm
  let isoS := S.orderIsoOfFin hdS
  let embS := S.orderEmbOfFin hdS
  let aS : Fin (dS + 1) := isoS.symm ⟨a, left_mem_topFinset ψ⟩
  let bS : Fin (dS + 1) := isoS.symm ⟨b, right_mem_topFinset ψ⟩
  have haS : embS aS = a := congrArg Subtype.val (isoS.apply_symm_apply _)
  have hbS : embS bS = b := congrArg Subtype.val (isoS.apply_symm_apply _)
  let T : Finset (Fin (n + 1)) := topFinset φ
  let dT := T.card - 1
  have hdT : T.card = dT + 1 := (Nat.sub_add_cancel (topFinset_card_pos φ)).symm
  let isoT := T.orderIsoOfFin hdT
  let embT := T.orderEmbOfFin hdT
  let ix : Fin (dT + 1) := isoT.symm ⟨x.as.down, left_mem_topFinset φ⟩
  let iy : Fin (dT + 1) := isoT.symm ⟨y.as.down, right_mem_topFinset φ⟩
  let σT := hornSimplexOfFinset n T hdT (by
    rcases hMiss with ⟨r, hr1, hr⟩
    exact ⟨r, hr1, by simp [T, topFinset, hr]⟩)
  have hgmem : ∀ u : Fin (dS + 1), g (embS u) ∈ T := by
    intro u
    have huS : embS u ∈ S := Finset.orderEmbOfFin_mem S hdS u
    have huI : ULift.up (embS u) ∈ (ψ.obj (Fin.last m.unop.len)).I := (Finset.mem_filter.mp huS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ULift.up (embS u), huI, rfl⟩⟩
  let qHom : Fin (dS + 1) →o Fin (dT + 1) :=
    { toFun := fun u => isoT.symm ⟨g (embS u), hgmem u⟩
      monotone' := fun u v huv => by
        apply isoT.symm.monotone
        exact g.monotone (embS.monotone huv) }
  have hq_comp : ∀ u : Fin (dS + 1), embT (qHom u) = g (embS u) := fun u =>
    congrArg Subtype.val (isoT.apply_symm_apply ⟨g (embS u), hgmem u⟩)
  let α : ⦋dS⦌ ⟶ ⦋d'⦌ := SimplexCategory.Hom.mk embS.toOrderHom
  let β : ⦋dS⦌ ⟶ ⦋dT⦌ := SimplexCategory.Hom.mk qHom
  have hσ_eq : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}).map α.op σ =
      ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}).map β.op σT := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro u
    change g (embS u) = (SSet.stdSimplex.objEquiv σT.1).toOrderHom (qHom u)
    simpa [σT, hornSimplexOfFinset, embT] using (hq_comp u).symm
  have hnatα := ConcreteCategory.congr_hom (Φ.naturality α.op) σ
  have hnatβ := ConcreteCategory.congr_hom (Φ.naturality β.op) σT
  simp only [types_comp_apply] at hnatα hnatβ
  have hfunEq : (SimplicialNerve E).map α.op (Φ.app (op ⦋d'⦌) σ) =
      (SimplicialNerve E).map β.op (Φ.app (op ⦋dT⦌) σT) :=
    hnatα.symm.trans ((congrArg (Φ.app (op ⦋dS⦌)) hσ_eq).trans hnatβ)
  have hψ_img : ((SimplicialThickening.functor embS.toOrderHom.uliftMap).map
      (SimplicialThickening.mk (ULift.up aS))
      (SimplicialThickening.mk (ULift.up bS))).app m (liftToTopFinset ψ) =
      (eqToHom (by rw [haS, hbS]) :
        (SimplicialThickening.mk (ULift.up a) ⟶[SSet.{0}] SimplicialThickening.mk (ULift.up b)) ⟶
        (SimplicialThickening.mk (ULift.up (embS aS)) ⟶[SSet.{0}]
          SimplicialThickening.mk (ULift.up (embS bS)))).app m ψ := by
    -- Compare via `Functor.ext` after substituting `haS`, `hbS`
    generalize hψ' : liftToTopFinset ψ = ψ'
    revert hψ'
    have hmem : ∀ s t, t ∈ (embS.toOrderHom.uliftMap '' ((liftToTopFinset ψ).obj s).I) ↔
        t ∈ (ψ.obj s).I := by
      intro s t
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro ht
        have htS : t.down ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (ψ.map (homOfLE (Fin.le_last s))).1.1.1 ht⟩
        refine ⟨ULift.up (isoS.symm ⟨t.down, htS⟩), ?_, ?_⟩
        · change ULift.up (embS (isoS.symm ⟨t.down, htS⟩)) ∈ (ψ.obj s).I
          have heq : embS (isoS.symm ⟨t.down, htS⟩) = t.down :=
            congrArg Subtype.val (isoS.apply_symm_apply _)
          rw [heq]; exact ht
        · exact ULift.ext _ _ (congrArg Subtype.val (isoS.apply_symm_apply _))
    intro hψ'
    subst hψ'
    generalize_proofs hp
    revert hp
    have h1 : ∀ (a' b' : Fin (d' + 1)) (ea : embS aS = a') (eb : embS bS = b')
        (ψ₀ : (nerve (SimplicialThickening.Path (ULift.up a') (ULift.up b'))).obj m)
        (ψ₁ : (nerve (SimplicialThickening.Path (ULift.up (embS aS))
          (ULift.up (embS bS)))).obj m),
        (∀ s t, t ∈ (ψ₁.obj s).I ↔ t ∈ (ψ₀.obj s).I) →
        ψ₁ = (eqToHom (by rw [ea, eb]) :
          (SimplicialThickening.mk (ULift.up a') ⟶[SSet.{0}]
            SimplicialThickening.mk (ULift.up b')) ⟶
          (SimplicialThickening.mk (ULift.up (embS aS)) ⟶[SSet.{0}]
            SimplicialThickening.mk (ULift.up (embS bS)))).app m ψ₀ := by
      intro a' b' ea eb ψ₀ ψ₁ h
      subst ea; subst eb
      simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
      refine CategoryTheory.Functor.ext fun s => ?_
      apply SimplicialThickening.Path.ext
      ext t
      exact h s t
    intro hp
    exact h1 a b haS hbS ψ _ hmem
  have hqa : qHom aS = ix := by
    apply isoT.injective
    apply Subtype.ext
    have h1 : (isoT (qHom aS)).1 = g (embS aS) := hq_comp aS
    have h2 : (isoT ix).1 = x.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
    rw [h1, h2, haS]
  have hqb : qHom bS = iy := by
    apply isoT.injective
    apply Subtype.ext
    have h1 : (isoT (qHom bS)).1 = g (embS bS) := hq_comp bS
    have h2 : (isoT iy).1 = y.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
    rw [h1, h2, hbS]
  have hφ_img : ((SimplicialThickening.functor qHom.uliftMap).map
      (SimplicialThickening.mk (ULift.up aS))
      (SimplicialThickening.mk (ULift.up bS))).app m (liftToTopFinset ψ) =
      (eqToHom (by rw [hqa, hqb]) :
        (SimplicialThickening.mk (ULift.up ix) ⟶[SSet.{0}] SimplicialThickening.mk (ULift.up iy)) ⟶
        (SimplicialThickening.mk (ULift.up (qHom aS)) ⟶[SSet.{0}]
          SimplicialThickening.mk (ULift.up (qHom bS)))).app m (liftToTopFinset φ) := by
    have hmem : ∀ s t, t ∈ (qHom.uliftMap '' ((liftToTopFinset ψ).obj s).I) ↔
        t ∈ ((liftToTopFinset φ).obj s).I := by
      intro s t
      constructor
      · rintro ⟨u, hu, rfl⟩
        change ULift.up (embT (qHom u.down)) ∈ (φ.obj s).I
        rw [hq_comp u.down]
        exact ⟨ULift.up (embS u.down), hu, rfl⟩
      · intro ht
        rcases ht with ⟨v, hv, hvt⟩
        have hvS : v.down ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (ψ.map (homOfLE (Fin.le_last s))).1.1.1 hv⟩
        let u : Fin (dS + 1) := isoS.symm ⟨v.down, hvS⟩
        have hu : embS u = v.down := congrArg Subtype.val (isoS.apply_symm_apply _)
        refine ⟨ULift.up u, ?_, ?_⟩
        · change ULift.up (embS u) ∈ (ψ.obj s).I
          rw [hu]; exact hv
        · apply ULift.ext
          apply embT.injective
          change embT (qHom u) = embT t.down
          rw [hq_comp u, hu]
          exact congrArg ULift.down hvt
    have h1 : ∀ (ix' iy' : Fin (dT + 1)) (ea : qHom aS = ix') (eb : qHom bS = iy')
        (φ₀ : (nerve (SimplicialThickening.Path (ULift.up ix') (ULift.up iy'))).obj m)
        (φ₁ : (nerve (SimplicialThickening.Path (ULift.up (qHom aS))
          (ULift.up (qHom bS)))).obj m),
        (∀ s t, t ∈ (φ₁.obj s).I ↔ t ∈ (φ₀.obj s).I) →
        φ₁ = (eqToHom (by rw [ea, eb]) :
          (SimplicialThickening.mk (ULift.up ix') ⟶[SSet.{0}]
            SimplicialThickening.mk (ULift.up iy')) ⟶
          (SimplicialThickening.mk (ULift.up (qHom aS)) ⟶[SSet.{0}]
            SimplicialThickening.mk (ULift.up (qHom bS)))).app m φ₀ := by
      intro ix' iy' ea eb φ₀ φ₁ h
      subst ea; subst eb
      simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
      refine CategoryTheory.Functor.ext fun s => ?_
      apply SimplicialThickening.Path.ext
      ext t
      exact h s t
    exact h1 ix iy hqa hqb (liftToTopFinset φ) _ hmem
  have hmEq := enrichedFunctor_map_congr hfunEq
    (SimplicialThickening.mk (ULift.up aS)) (SimplicialThickening.mk (ULift.up bS))
  have hmApp := ConcreteCategory.congr_hom (congr_app hmEq m) (liftToTopFinset ψ)
  have hfa : (Φ.app (op ⦋d'⦌) σ).obj (SimplicialThickening.mk (ULift.up (embS aS))) =
      (Φ.app (op ⦋dT⦌) σT).obj (SimplicialThickening.mk (ULift.up (qHom aS))) :=
    congrArg (fun F => F.obj (SimplicialThickening.mk (ULift.up aS))) hfunEq
  have hfb : (Φ.app (op ⦋d'⦌) σ).obj (SimplicialThickening.mk (ULift.up (embS bS))) =
      (Φ.app (op ⦋dT⦌) σT).obj (SimplicialThickening.mk (ULift.up (qHom bS))) :=
    congrArg (fun F => F.obj (SimplicialThickening.mk (ULift.up bS))) hfunEq
  change (sHomCast hfa hfb).app m
      (((Φ.app (op ⦋d'⦌) σ).map _ _).app m
        (((SimplicialThickening.functor embS.toOrderHom.uliftMap).map _ _).app m
          (liftToTopFinset ψ))) =
    ((Φ.app (op ⦋dT⦌) σT).map _ _).app m
      (((SimplicialThickening.functor qHom.uliftMap).map _ _).app m (liftToTopFinset ψ)) at hmApp
  rw [hψ_img, hφ_img] at hmApp
  -- Transport `hmApp` along `sHomCast`
  have htr1 : ∀ {F : EnrichedFunctor SSet.{0} (CDelta d') E} {u₁ u₂ v₁ v₂ : CDelta d'}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (z : (u₁ ⟶[SSet.{0}] v₁).obj m),
      (F.map u₂ v₂).app m ((eqToHom (by rw [hu, hv]) :
          (u₁ ⟶[SSet.{0}] v₁) ⟶ (u₂ ⟶[SSet.{0}] v₂)).app m z) =
        (sHomCast (congrArg F.obj hu) (congrArg F.obj hv)).app m ((F.map u₁ v₁).app m z) := by
    intro F u₁ u₂ v₁ v₂ hu hv z
    subst hu; subst hv
    simp [sHomCast]
  have htr2 : ∀ {F : EnrichedFunctor SSet.{0} (CDelta dT) E} {u₁ u₂ v₁ v₂ : CDelta dT}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (z : (u₁ ⟶[SSet.{0}] v₁).obj m),
      (F.map u₂ v₂).app m ((eqToHom (by rw [hu, hv]) :
          (u₁ ⟶[SSet.{0}] v₁) ⟶ (u₂ ⟶[SSet.{0}] v₂)).app m z) =
        (sHomCast (congrArg F.obj hu) (congrArg F.obj hv)).app m ((F.map u₁ v₁).app m z) := by
    intro F u₁ u₂ v₁ v₂ hu hv z
    subst hu; subst hv
    simp [sHomCast]
  erw [htr1 (congrArg (fun k => SimplicialThickening.mk (ULift.up k)) haS.symm)
    (congrArg (fun k => SimplicialThickening.mk (ULift.up k)) hbS.symm),
    htr2 (congrArg (fun k => SimplicialThickening.mk (ULift.up k)) hqa.symm)
    (congrArg (fun k => SimplicialThickening.mk (ULift.up k)) hqb.symm)] at hmApp
  -- Apply `sHomCast` to both sides of `hmApp` to land in `hornObjOfPhi x ⟶[SSet] hornObjOfPhi y`
  have hix_emb : embT ix = x.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hiy_emb : embT iy = y.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hix_eq : (SSet.stdSimplex.objEquiv σT.1).toOrderHom ix = x.as.down := by
    simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hix_emb
  have hiy_eq : (SSet.stdSimplex.objEquiv σT.1).toOrderHom iy = y.as.down := by
    simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hiy_emb
  have hox : (Φ.app (op ⦋dT⦌) σT).obj (SimplicialThickening.mk (ULift.up ix)) =
      hornObjOfPhi hn Φ x := by rw [phi_obj_eq hn Φ σT ix, hix_eq]
  have hoy : (Φ.app (op ⦋dT⦌) σT).obj (SimplicialThickening.mk (ULift.up iy)) =
      hornObjOfPhi hn Φ y := by rw [phi_obj_eq hn Φ σT iy, hiy_eq]
  have hoxq : (Φ.app (op ⦋dT⦌) σT).obj (SimplicialThickening.mk (ULift.up (qHom aS))) =
      hornObjOfPhi hn Φ x := by rw [hqa, hox]
  have hoyq : (Φ.app (op ⦋dT⦌) σT).obj (SimplicialThickening.mk (ULift.up (qHom bS))) =
      hornObjOfPhi hn Φ y := by rw [hqb, hoy]
  have hboth := congrArg ((sHomCast hoxq hoyq).app m) hmApp
  rw [sHomCast_app_comp, sHomCast_app_comp, sHomCast_app_comp] at hboth
  exact hboth

lemma evalAtomic_map {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m k : SimplexCategoryᵒᵖ} (α : m ⟶ k)
    (φ : (nerve (SimplicialThickening.Path x.as y.as)).obj m)
    (hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.obj (Fin.last m.unop.len)).I) :
    let φ' := (nerve (SimplicialThickening.Path x.as y.as)).map α φ
    have hMiss' : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ'.obj (Fin.last k.unop.len)).I := by
      rcases hMiss with ⟨r, hr1, hr⟩
      exact ⟨r, hr1, fun h => hr ((φ.map (homOfLE (Fin.le_last _))).1.1.1 h)⟩
    evalAtomic hn Φ φ' hMiss' =
      (hornObjOfPhi hn Φ x ⟶[SSet.{0}] hornObjOfPhi hn Φ y).map α (evalAtomic hn Φ φ hMiss) := by
  intro φ' hMiss'
  let T := topFinset φ
  let d := T.card - 1
  have hd : T.card = d + 1 := (Nat.sub_add_cancel (topFinset_card_pos φ)).symm
  let isoT := T.orderIsoOfFin hd
  let embT := T.orderEmbOfFin hd
  let ix : Fin (d + 1) := isoT.symm ⟨x.as.down, left_mem_topFinset φ⟩
  let iy : Fin (d + 1) := isoT.symm ⟨y.as.down, right_mem_topFinset φ⟩
  let σT := hornSimplexOfFinset n T hd (by
    rcases hMiss with ⟨r, hr1, hr⟩
    exact ⟨r, hr1, by simp [T, topFinset, hr]⟩)
  have hix_emb : embT ix = x.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hiy_emb : embT iy = y.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hix : (SSet.stdSimplex.objEquiv σT.1).toOrderHom ix = x.as.down := by
    simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hix_emb
  have hiy : (SSet.stdSimplex.objEquiv σT.1).toOrderHom iy = y.as.down := by
    simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hiy_emb
  let ψ' := (nerve (SimplicialThickening.Path (ULift.up ix) (ULift.up iy))).map α
    (liftToTopFinset φ)
  have hsimp := evalAtomic_of_simplex hn Φ σT ψ'
  -- The image of `liftToTopFinset φ` under `embT` equals `φ` (modulo `hix`, `hiy`)
  have himg_eq : ∀ {a' b' : ULift.{0} (Fin (n + 1))} (ea : a' = x.as) (eb : b' = y.as)
      (φ₁ : (nerve (SimplicialThickening.Path a' b')).obj k)
      (h1 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ₁.obj (Fin.last k.unop.len)).I),
      (∀ s t, t ∈ (φ₁.obj s).I ↔ t ∈ (φ'.obj s).I) →
      (sHomCast (by rw [ea]) (by rw [eb])).app k (evalAtomic hn Φ φ₁ h1) =
        evalAtomic hn Φ φ' hMiss' := by
    intro a' b' ea eb φ₁ h1 hmem
    subst ea; subst eb
    have hφeq : φ₁ = φ' := by
      refine CategoryTheory.Functor.ext fun s => ?_
      apply SimplicialThickening.Path.ext; ext t; exact hmem s t
    subst hφeq
    simp [sHomCast]
  have hmem : ∀ s t, t ∈ (((SimplicialThickening.functor
        (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap).map
        (SimplicialThickening.mk (ULift.up ix))
        (SimplicialThickening.mk (ULift.up iy))).app k ψ' |>.obj s).I ↔
      t ∈ (φ'.obj s).I := by
    intro s t
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : ULift.up (embT u.down) ∈ (φ'.obj s).I := hu
      have heq : (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap u =
          ULift.up (embT u.down) := by
        apply ULift.ext
        simp [OrderHom.uliftMap, σT, hornSimplexOfFinset, embT]
      rw [heq]; exact hu'
    · intro ht
      have htT : t.down ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (φ.map (homOfLE (Fin.le_last _))).1.1.1 ht⟩
      have heq : embT (isoT.symm ⟨t.down, htT⟩) = t.down :=
        congrArg Subtype.val (isoT.apply_symm_apply _)
      refine ⟨ULift.up (isoT.symm ⟨t.down, htT⟩), ?_, ?_⟩
      · change ULift.up (embT (isoT.symm ⟨t.down, htT⟩)) ∈ (φ'.obj s).I
        rw [heq]; exact ht
      · apply ULift.ext
        simp only [OrderHom.uliftMap, σT, hornSimplexOfFinset, Equiv.apply_symm_apply]
        exact heq
  have h1 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉
      ((((SimplicialThickening.functor
        (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap).map
        (SimplicialThickening.mk (ULift.up ix))
        (SimplicialThickening.mk (ULift.up iy))).app k ψ').obj (Fin.last k.unop.len)).I := by
    rcases hMiss' with ⟨r, hr1, hr⟩
    exact ⟨r, hr1, fun h => hr ((hmem _ _).mp h)⟩
  rw [← himg_eq (ULift.ext _ _ hix) (ULift.ext _ _ hiy) _ h1 hmem, ← hsimp h1]
  rw [← types_comp_apply, ← NatTrans.comp_app, sHomCast_comp]
  have hnat1 := ConcreteCategory.congr_hom
    (((Φ.app (op ⦋d⦌) σT).map (SimplicialThickening.mk (ULift.up ix))
      (SimplicialThickening.mk (ULift.up iy))).naturality α) (liftToTopFinset φ)
  have hnat2 := ConcreteCategory.congr_hom
    ((sHomCast (by rw [phi_obj_eq hn Φ σT ix, hix] :
        (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up ix)) = hornObjOfPhi hn Φ x)
      (by rw [phi_obj_eq hn Φ σT iy, hiy] :
        (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iy)) =
          hornObjOfPhi hn Φ y)).naturality α)
    (((Φ.app (op ⦋d⦌) σT).map _ _).app m (liftToTopFinset φ))
  simp only [types_comp_apply] at hnat1 hnat2
  dsimp only [ψ', evalAtomic]
  erw [hnat1]
  exact hnat2

lemma evalAtomic_comp {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y z : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path x.as y.as)).obj m)
    (ψ : (nerve (SimplicialThickening.Path y.as z.as)).obj m)
    (hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ULift.up r ∉ ((φ.obj (Fin.last m.unop.len)).I ∪ (ψ.obj (Fin.last m.unop.len)).I)) :
    let compφψ : (nerve (SimplicialThickening.Path x.as z.as)).obj m :=
      φ.prod' ψ ⋙ SimplicialThickening.compFunctor
        (SimplicialThickening.mk x.as) (SimplicialThickening.mk y.as) (SimplicialThickening.mk z.as)
    have hMissL : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.obj (Fin.last m.unop.len)).I := by
      rcases hMiss with ⟨r, hr1, hr⟩; exact ⟨r, hr1, fun h => hr (Or.inl h)⟩
    have hMissR : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (ψ.obj (Fin.last m.unop.len)).I := by
      rcases hMiss with ⟨r, hr1, hr⟩; exact ⟨r, hr1, fun h => hr (Or.inr h)⟩
    evalAtomic hn Φ compφψ hMiss =
      (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ y) (hornObjOfPhi hn Φ z)).app m
        (evalAtomic hn Φ φ hMissL, evalAtomic hn Φ ψ hMissR) := by
  intro compφψ hMissL hMissR
  let T := topFinset compφψ
  let d := T.card - 1
  have hd : T.card = d + 1 := (Nat.sub_add_cancel (topFinset_card_pos compφψ)).symm
  let isoT := T.orderIsoOfFin hd
  let embT := T.orderEmbOfFin hd
  have hyT : y.as.down ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inl (φ.obj (Fin.last m.unop.len)).right⟩
  let ix : Fin (d + 1) := isoT.symm ⟨x.as.down, left_mem_topFinset compφψ⟩
  let iy : Fin (d + 1) := isoT.symm ⟨y.as.down, hyT⟩
  let iz : Fin (d + 1) := isoT.symm ⟨z.as.down, right_mem_topFinset compφψ⟩
  have hix : embT ix = x.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hiy : embT iy = y.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  have hiz : embT iz = z.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
  let σT := hornSimplexOfFinset n T hd (by
    rcases hMiss with ⟨r, hr1, hr⟩
    exact ⟨r, hr1, fun hmem => hr (Finset.mem_filter.mp hmem).2⟩)
  let φL : (nerve (SimplicialThickening.Path (ULift.up ix) (ULift.up iy))).obj m :=
    { obj := fun s =>
        { I := { u | ULift.up (embT u.down) ∈ (φ.obj s).I }
          left := by change ULift.up (embT ix) ∈ (φ.obj s).I; rw [hix]; exact (φ.obj s).left
          right := by change ULift.up (embT iy) ∈ (φ.obj s).I; rw [hiy]; exact (φ.obj s).right
          left_le := fun u hu => embT.le_iff_le.mp (by rw [hix]; exact (φ.obj s).left_le _ hu)
          le_right := fun u hu => embT.le_iff_le.mp (by rw [hiy]; exact (φ.obj s).le_right _ hu) }
      map := fun {s t} h => ⟨⟨⟨fun u hu => (φ.map h).1.1.1 hu⟩⟩⟩ }
  let ψR : (nerve (SimplicialThickening.Path (ULift.up iy) (ULift.up iz))).obj m :=
    { obj := fun s =>
        { I := { u | ULift.up (embT u.down) ∈ (ψ.obj s).I }
          left := by change ULift.up (embT iy) ∈ (ψ.obj s).I; rw [hiy]; exact (ψ.obj s).left
          right := by change ULift.up (embT iz) ∈ (ψ.obj s).I; rw [hiz]; exact (ψ.obj s).right
          left_le := fun u hu => embT.le_iff_le.mp (by rw [hiy]; exact (ψ.obj s).left_le _ hu)
          le_right := fun u hu => embT.le_iff_le.mp (by rw [hiz]; exact (ψ.obj s).le_right _ hu) }
      map := fun {s t} h => ⟨⟨⟨fun u hu => (ψ.map h).1.1.1 hu⟩⟩⟩ }
  have hcompLift : φL.prod' ψR ⋙ SimplicialThickening.compFunctor
      (SimplicialThickening.mk (ULift.up ix))
      (SimplicialThickening.mk (ULift.up iy))
      (SimplicialThickening.mk (ULift.up iz)) = liftToTopFinset compφψ := by
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext
    ext u
    rfl
  have hox : (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up ix)) =
      hornObjOfPhi hn Φ x := by
    rw [phi_obj_eq hn Φ σT ix]
    congr 1; apply HornCat.ext; apply ULift.ext
    simpa [σT, hornSimplexOfFinset, embT] using hix
  have hoy : (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iy)) =
      hornObjOfPhi hn Φ y := by
    rw [phi_obj_eq hn Φ σT iy]
    congr 1; apply HornCat.ext; apply ULift.ext
    simpa [σT, hornSimplexOfFinset, embT] using hiy
  have hoz : (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iz)) =
      hornObjOfPhi hn Φ z := by
    rw [phi_obj_eq hn Φ σT iz]
    congr 1; apply HornCat.ext; apply ULift.ext
    simpa [σT, hornSimplexOfFinset, embT] using hiz
  let pairLR : ((SimplicialThickening.mk (ULift.up ix) ⟶[SSet.{0}]
        SimplicialThickening.mk (ULift.up iy)) ⊗
      (SimplicialThickening.mk (ULift.up iy) ⟶[SSet.{0}]
        SimplicialThickening.mk (ULift.up iz))).obj m := ⟨φL, ψR⟩
  have hmap_comp := ConcreteCategory.congr_hom
    (congr_app ((Φ.app (op ⦋d⦌) σT).map_comp
      (SimplicialThickening.mk (ULift.up ix))
      (SimplicialThickening.mk (ULift.up iy))
      (SimplicialThickening.mk (ULift.up iz))) m) pairLR
  let pairE : (((Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up ix)) ⟶[SSet.{0}]
        (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iy))) ⊗
      ((Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iy)) ⟶[SSet.{0}]
        (Φ.app (op ⦋d⦌) σT).obj (SimplicialThickening.mk (ULift.up iz)))).obj m :=
    ⟨((Φ.app (op ⦋d⦌) σT).map _ _).app m φL, ((Φ.app (op ⦋d⦌) σT).map _ _).app m ψR⟩
  have hcast_comp := ConcreteCategory.congr_hom
    (congr_app (sHomCast_eComp hox hoy hoz) m) pairE
  have hL_eq : (sHomCast hox hoy).app m
      (((Φ.app (op ⦋d⦌) σT).map
        (SimplicialThickening.mk (ULift.up ix))
        (SimplicialThickening.mk (ULift.up iy))).app m φL) =
      evalAtomic hn Φ φ hMissL := by
    have hs := evalAtomic_of_simplex hn Φ σT φL
    have himg : ∀ s t, t ∈ ((((SimplicialThickening.functor
        (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap).map
        (SimplicialThickening.mk (ULift.up ix))
        (SimplicialThickening.mk (ULift.up iy))).app m φL).obj s).I ↔ t ∈ (φ.obj s).I := by
      intro s t
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : ULift.up (embT u.down) ∈ (φ.obj s).I := hu
        have heq : (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap u =
            ULift.up (embT u.down) :=
          ULift.ext _ _ (by simp [OrderHom.uliftMap, σT, hornSimplexOfFinset, embT])
        rw [heq]; exact hu'
      · intro ht
        have htT : t.down ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl ((φ.map (homOfLE (Fin.le_last s))).1.1.1 ht)⟩
        have heq : embT (isoT.symm ⟨t.down, htT⟩) = t.down :=
          congrArg Subtype.val (isoT.apply_symm_apply _)
        refine ⟨ULift.up (isoT.symm ⟨t.down, htT⟩), ?_, ?_⟩
        · change ULift.up (embT (isoT.symm ⟨t.down, htT⟩)) ∈ (φ.obj s).I
          rw [heq]; exact ht
        · apply ULift.ext
          simp only [OrderHom.uliftMap, σT, hornSimplexOfFinset, Equiv.apply_symm_apply]
          exact heq
    have h1 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉
        ((((SimplicialThickening.functor
          (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap).map
          (SimplicialThickening.mk (ULift.up ix))
          (SimplicialThickening.mk (ULift.up iy))).app m φL).obj (Fin.last m.unop.len)).I := by
      rcases hMissL with ⟨r, hr1, hr⟩; exact ⟨r, hr1, fun h => hr ((himg _ _).mp h)⟩
    have htr : ∀ {a' b' : ULift.{0} (Fin (n + 1))} (ea : a' = x.as) (eb : b' = y.as)
        (φ₁ : (nerve (SimplicialThickening.Path a' b')).obj m)
        (h1' : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ₁.obj (Fin.last m.unop.len)).I),
        (∀ s t, t ∈ (φ₁.obj s).I ↔ t ∈ (φ.obj s).I) →
        (sHomCast (by rw [ea]) (by rw [eb])).app m (evalAtomic hn Φ φ₁ h1') =
          evalAtomic hn Φ φ hMissL := by
      intro a' b' ea eb φ₁ h1' hm; subst ea; subst eb
      have heq : φ₁ = φ := CategoryTheory.Functor.ext fun s =>
        SimplicialThickening.Path.ext (Set.ext (hm s))
      subst heq; simp [sHomCast]
    have hex : (SSet.stdSimplex.objEquiv σT.1).toOrderHom ix = x.as.down := by
      simpa [σT, hornSimplexOfFinset, embT] using hix
    have hey : (SSet.stdSimplex.objEquiv σT.1).toOrderHom iy = y.as.down := by
      simpa [σT, hornSimplexOfFinset, embT] using hiy
    rw [← htr (ULift.ext _ _ hex) (ULift.ext _ _ hey) _ h1 himg, ← hs h1]
    change (sHomCast hox hoy).app m _ =
      ((sHomCast (phi_obj_eq hn Φ σT ix) (phi_obj_eq hn Φ σT iy) ≫ sHomCast _ _).app m) _
    rw [sHomCast_comp]
  have hR_eq : (sHomCast hoy hoz).app m
      (((Φ.app (op ⦋d⦌) σT).map
        (SimplicialThickening.mk (ULift.up iy))
        (SimplicialThickening.mk (ULift.up iz))).app m ψR) =
      evalAtomic hn Φ ψ hMissR := by
    have hs := evalAtomic_of_simplex hn Φ σT ψR
    have himg : ∀ s t, t ∈ ((((SimplicialThickening.functor
        (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap).map
        (SimplicialThickening.mk (ULift.up iy))
        (SimplicialThickening.mk (ULift.up iz))).app m ψR).obj s).I ↔ t ∈ (ψ.obj s).I := by
      intro s t
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : ULift.up (embT u.down) ∈ (ψ.obj s).I := hu
        have heq : (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap u =
            ULift.up (embT u.down) :=
          ULift.ext _ _ (by simp [OrderHom.uliftMap, σT, hornSimplexOfFinset, embT])
        rw [heq]; exact hu'
      · intro ht
        have htT : t.down ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr ((ψ.map (homOfLE (Fin.le_last s))).1.1.1 ht)⟩
        have heq : embT (isoT.symm ⟨t.down, htT⟩) = t.down :=
          congrArg Subtype.val (isoT.apply_symm_apply _)
        refine ⟨ULift.up (isoT.symm ⟨t.down, htT⟩), ?_, ?_⟩
        · change ULift.up (embT (isoT.symm ⟨t.down, htT⟩)) ∈ (ψ.obj s).I
          rw [heq]; exact ht
        · apply ULift.ext
          simp only [OrderHom.uliftMap, σT, hornSimplexOfFinset, Equiv.apply_symm_apply]
          exact heq
    have h1 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉
        ((((SimplicialThickening.functor
          (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap).map
          (SimplicialThickening.mk (ULift.up iy))
          (SimplicialThickening.mk (ULift.up iz))).app m ψR).obj (Fin.last m.unop.len)).I := by
      rcases hMissR with ⟨r, hr1, hr⟩; exact ⟨r, hr1, fun h => hr ((himg _ _).mp h)⟩
    have htr : ∀ {a' b' : ULift.{0} (Fin (n + 1))} (ea : a' = y.as) (eb : b' = z.as)
        (ψ₁ : (nerve (SimplicialThickening.Path a' b')).obj m)
        (h1' : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (ψ₁.obj (Fin.last m.unop.len)).I),
        (∀ s t, t ∈ (ψ₁.obj s).I ↔ t ∈ (ψ.obj s).I) →
        (sHomCast (by rw [ea]) (by rw [eb])).app m (evalAtomic hn Φ ψ₁ h1') =
          evalAtomic hn Φ ψ hMissR := by
      intro a' b' ea eb ψ₁ h1' hm; subst ea; subst eb
      have heq : ψ₁ = ψ := CategoryTheory.Functor.ext fun s =>
        SimplicialThickening.Path.ext (Set.ext (hm s))
      subst heq; simp [sHomCast]
    have hey : (SSet.stdSimplex.objEquiv σT.1).toOrderHom iy = y.as.down := by
      simpa [σT, hornSimplexOfFinset, embT] using hiy
    have hez : (SSet.stdSimplex.objEquiv σT.1).toOrderHom iz = z.as.down := by
      simpa [σT, hornSimplexOfFinset, embT] using hiz
    rw [← htr (ULift.ext _ _ hey) (ULift.ext _ _ hez) _ h1 himg, ← hs h1]
    change (sHomCast hoy hoz).app m _ =
      ((sHomCast (phi_obj_eq hn Φ σT iy) (phi_obj_eq hn Φ σT iz) ≫ sHomCast _ _).app m) _
    rw [sHomCast_comp]
  rw [← hL_eq, ← hR_eq]
  change evalAtomic hn Φ compφψ hMiss =
    ((sHomCast hox hoy ⊗ₘ sHomCast hoy hoz) ≫ eComp SSet.{0} _ _ _).app m pairE
  rw [hcast_comp]
  change evalAtomic hn Φ compφψ hMiss =
    (sHomCast hox hoz).app m ((eComp SSet.{0} _ _ _).app m pairE)
  dsimp only [evalAtomic]
  rw [← hcompLift]
  exact congrArg ((sHomCast hox hoz).app m) hmap_comp

lemma evalAtomic_id {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    (x : HornCat n hn) (m : SimplexCategoryᵒᵖ) :
    let idφ : (nerve (SimplicialThickening.Path x.as x.as)).obj m :=
      (CategoryTheory.Functor.const _).obj (𝟙 (SimplicialThickening.mk x.as))
    have hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (idφ.obj (Fin.last m.unop.len)).I := by
      refine ⟨if x.as.down.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩, ?_, ?_⟩
      · split_ifs <;> simp
      · intro h
        change ULift.up _ = x.as at h
        have hval := congrArg (fun u : ULift (Fin (n + 1)) => u.down.val) h
        by_cases hx : x.as.down.val = 1 <;> simp [hx] at hval <;> omega
    evalAtomic hn Φ idφ hMiss = (eId SSet.{0} (hornObjOfPhi hn Φ x)).app m PUnit.unit := by
  intro idφ hMiss
  let σ0 := hornVertex n hn x.as.down
  let id0 : (nerve (SimplicialThickening.Path (ULift.up (0 : Fin 1)) (ULift.up 0))).obj m :=
    (CategoryTheory.Functor.const _).obj (𝟙 (SimplicialThickening.mk (ULift.up (0 : Fin 1))))
  have hs := evalAtomic_of_simplex hn Φ σ0 id0
  let g0 := (SSet.stdSimplex.objEquiv σ0.1).toOrderHom
  have hg0 : g0 0 = x.as.down := by
    simp only [g0, σ0, hornVertex, Equiv.apply_symm_apply]
    rfl
  have himg_mem : ∀ s t, t ∈ ((((SimplicialThickening.functor g0.uliftMap).map
      (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
      (SimplicialThickening.mk (ULift.up 0))).app m id0).obj s).I ↔ t ∈ (idφ.obj s).I := by
    intro s t
    change t ∈ (g0.uliftMap '' ({ULift.up (0 : Fin 1)} : Set _)) ↔ t ∈ ({x.as} : Set _)
    simp only [Set.image_singleton, Set.mem_singleton_iff]
    constructor
    · intro h; rw [h]; exact ULift.ext _ _ hg0
    · intro h; rw [h]; exact (ULift.ext _ _ hg0).symm
  have hmap_id := ConcreteCategory.congr_hom
    (congr_app ((Φ.app (op ⦋0⦌) σ0).map_id (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) m)
    PUnit.unit
  have hid_eq : (eId SSet.{0} (SimplicialThickening.mk (ULift.up (0 : Fin 1)))).app m PUnit.unit =
      id0 := rfl
  have hMiss0 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉
      ((((SimplicialThickening.functor g0.uliftMap).map
        (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
        (SimplicialThickening.mk (ULift.up 0))).app m id0).obj (Fin.last m.unop.len)).I := by
    rcases hMiss with ⟨r, hr1, hr⟩
    exact ⟨r, hr1, fun h => hr ((himg_mem _ _).mp h)⟩
  have hx_eq : (⟨ULift.up (g0 0)⟩ : HornCat n hn) = x := HornCat.ext (ULift.ext _ _ hg0)
  rw [← evalAtomic_congr hn Φ hx_eq hx_eq hMiss0 hMiss himg_mem, ← hs hMiss0]
  rw [← types_comp_apply, ← NatTrans.comp_app, sHomCast_comp]
  have hmap_id' : (((Φ.app (op ⦋0⦌) σ0).map
      (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
      (SimplicialThickening.mk (ULift.up 0))).app m id0) =
      (eId SSet.{0} ((Φ.app (op ⦋0⦌) σ0).obj (SimplicialThickening.mk (ULift.up 0)))).app m
        PUnit.unit := hmap_id
  rw [hmap_id']
  exact ConcreteCategory.congr_hom
    (congr_app (sHomCast_eId ((phi_obj_eq hn Φ σ0 0).trans (congrArg (hornObjOfPhi hn Φ) hx_eq))) m)
    PUnit.unit

-- Splitting a path chain at an intermediate vertex `v ∈ (φ.obj 0).I`

def splitLeft {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m)
    (v : Fin (n + 1)) (hv : ULift.up v ∈ (φ.obj 0).I) :
    (nerve (SimplicialThickening.Path a (ULift.up v))).obj m where
  obj s :=
    { I := { t | t ∈ (φ.obj s).I ∧ t.down ≤ v }
      left := ⟨(φ.obj s).left, (φ.obj 0).left_le _ hv⟩
      right := ⟨(φ.map (homOfLE (Fin.zero_le s))).1.1.1 hv, le_rfl⟩
      left_le := fun t ht => (φ.obj s).left_le _ ht.1
      le_right := fun _ ht => ht.2 }
  map {s t} h := ⟨⟨⟨fun u hu => ⟨(φ.map h).1.1.1 hu.1, hu.2⟩⟩⟩⟩

def splitRight {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m)
    (v : Fin (n + 1)) (hv : ULift.up v ∈ (φ.obj 0).I) :
    (nerve (SimplicialThickening.Path (ULift.up v) b)).obj m where
  obj s :=
    { I := { t | t ∈ (φ.obj s).I ∧ v ≤ t.down }
      left := ⟨(φ.map (homOfLE (Fin.zero_le s))).1.1.1 hv, le_rfl⟩
      right := ⟨(φ.obj s).right, (φ.obj 0).le_right _ hv⟩
      left_le := fun _ ht => ht.2
      le_right := fun t ht => (φ.obj s).le_right _ ht.1 }
  map {s t} h := ⟨⟨⟨fun u hu => ⟨(φ.map h).1.1.1 hu.1, hu.2⟩⟩⟩⟩

lemma splitLeft_comp_splitRight {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path a b)).obj m)
    (v : Fin (n + 1)) (hv : ULift.up v ∈ (φ.obj 0).I) :
    (splitLeft φ v hv).prod' (splitRight φ v hv) ⋙
      SimplicialThickening.compFunctor
        (SimplicialThickening.mk a)
        (SimplicialThickening.mk (ULift.up v))
        (SimplicialThickening.mk b) = φ := by
  refine CategoryTheory.Functor.ext fun s => ?_
  apply SimplicialThickening.Path.ext
  ext t
  simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
    SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I, Set.mem_union,
    splitLeft, splitRight, Set.mem_setOf_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro ht
    rcases le_total t.down v with hle | hge
    · exact Or.inl ⟨ht, hle⟩
    · exact Or.inr ⟨ht, hge⟩

lemma splitLeft_misses_n {n : ℕ} (hn : 1 < n) {a b : ULift.{0} (Fin (n + 1))}
    {m : SimplexCategoryᵒᵖ} (φ : (nerve (SimplicialThickening.Path a b)).obj m)
    (v : Fin (n + 1)) (hv : ULift.up v ∈ (φ.obj 0).I) (hvn : v.val < n) :
    ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ULift.up r ∉ ((splitLeft φ v hv).obj (Fin.last m.unop.len)).I :=
  ⟨Fin.last n, by simp; omega, fun h => by
    have : n ≤ v.val := h.2
    omega⟩

lemma splitRight_misses_1 {n : ℕ} (hn : 1 < n) {a b : ULift.{0} (Fin (n + 1))}
    {m : SimplexCategoryᵒᵖ} (φ : (nerve (SimplicialThickening.Path a b)).obj m)
    (v : Fin (n + 1)) (hv : ULift.up v ∈ (φ.obj 0).I) (hv1 : 1 < v.val) :
    ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ULift.up r ∉ ((splitRight φ v hv).obj (Fin.last m.unop.len)).I :=
  ⟨⟨1, by omega⟩, by simp, fun h => by
    have : v.val ≤ 1 := h.2
    omega⟩

lemma evalSplit_eq {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : (nerve (SimplicialThickening.Path x.as y.as)).obj m)
    (v₁ v₂ : Fin (n + 1))
    (hv₁ : ULift.up v₁ ∈ (φ.obj 0).I) (hv₁_gt : 1 < v₁.val) (hv₁_lt : v₁.val < n)
    (hv₂ : ULift.up v₂ ∈ (φ.obj 0).I) (hv₂_gt : 1 < v₂.val) (hv₂_lt : v₂.val < n) :
    (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up v₁⟩)
      (hornObjOfPhi hn Φ y)).app m
      (evalAtomic hn Φ (splitLeft φ v₁ hv₁) (splitLeft_misses_n hn φ v₁ hv₁ hv₁_lt),
       evalAtomic hn Φ (splitRight φ v₁ hv₁) (splitRight_misses_1 hn φ v₁ hv₁ hv₁_gt)) =
    (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up v₂⟩)
      (hornObjOfPhi hn Φ y)).app m
      (evalAtomic hn Φ (splitLeft φ v₂ hv₂) (splitLeft_misses_n hn φ v₂ hv₂ hv₂_lt),
       evalAtomic hn Φ (splitRight φ v₂ hv₂) (splitRight_misses_1 hn φ v₂ hv₂ hv₂_gt)) := by
  suffices hle : ∀ (u₁ u₂ : Fin (n + 1))
      (hu₁ : ULift.up u₁ ∈ (φ.obj 0).I) (hu₁_gt : 1 < u₁.val) (hu₁_lt : u₁.val < n)
      (hu₂ : ULift.up u₂ ∈ (φ.obj 0).I) (hu₂_gt : 1 < u₂.val) (hu₂_lt : u₂.val < n),
      u₁ ≤ u₂ →
      (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up u₁⟩)
        (hornObjOfPhi hn Φ y)).app m
        (evalAtomic hn Φ (splitLeft φ u₁ hu₁) (splitLeft_misses_n hn φ u₁ hu₁ hu₁_lt),
         evalAtomic hn Φ (splitRight φ u₁ hu₁) (splitRight_misses_1 hn φ u₁ hu₁ hu₁_gt)) =
      (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up u₂⟩)
        (hornObjOfPhi hn Φ y)).app m
        (evalAtomic hn Φ (splitLeft φ u₂ hu₂) (splitLeft_misses_n hn φ u₂ hu₂ hu₂_lt),
         evalAtomic hn Φ (splitRight φ u₂ hu₂) (splitRight_misses_1 hn φ u₂ hu₂ hu₂_gt)) by
    rcases le_total v₁ v₂ with h | h
    · exact hle v₁ v₂ hv₁ hv₁_gt hv₁_lt hv₂ hv₂_gt hv₂_lt h
    · exact (hle v₂ v₁ hv₂ hv₂_gt hv₂_lt hv₁ hv₁_gt hv₁_lt h).symm
  intro u₁ u₂ hu₁ hu₁_gt hu₁_lt hu₂ hu₂_gt hu₂_lt h12
  have hu₂R : ULift.up u₂ ∈ ((splitRight φ u₁ hu₁).obj 0).I := ⟨hu₂, h12⟩
  have hu₁L : ULift.up u₁ ∈ ((splitLeft φ u₂ hu₂).obj 0).I := ⟨hu₁, h12⟩
  let φ₁ := splitLeft φ u₁ hu₁
  let φ₂ := splitLeft (splitRight φ u₁ hu₁) u₂ hu₂R
  let φ₃ := splitRight φ u₂ hu₂
  have h12_eq : φ₁.prod' φ₂ ⋙ SimplicialThickening.compFunctor
      (SimplicialThickening.mk x.as)
      (SimplicialThickening.mk (ULift.up u₁))
      (SimplicialThickening.mk (ULift.up u₂)) = splitLeft φ u₂ hu₂ := by
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext; ext t
    simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
      SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I, Set.mem_union,
      φ₁, φ₂, splitLeft, splitRight, Set.mem_setOf_eq]
    constructor
    · rintro (⟨ht, ht1⟩ | ⟨⟨ht, _⟩, ht2⟩)
      · exact ⟨ht, ht1.trans h12⟩
      · exact ⟨ht, ht2⟩
    · rintro ⟨ht, ht2⟩
      rcases le_total t.down u₁ with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨⟨ht, h⟩, ht2⟩
  have h23_eq : φ₂.prod' φ₃ ⋙ SimplicialThickening.compFunctor
      (SimplicialThickening.mk (ULift.up u₁))
      (SimplicialThickening.mk (ULift.up u₂))
      (SimplicialThickening.mk y.as) = splitRight φ u₁ hu₁ := by
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext; ext t
    simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
      SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I, Set.mem_union,
      φ₂, φ₃, splitLeft, splitRight, Set.mem_setOf_eq]
    constructor
    · rintro (⟨⟨ht, ht1⟩, _⟩ | ⟨ht, ht2⟩)
      · exact ⟨ht, ht1⟩
      · exact ⟨ht, h12.trans ht2⟩
    · rintro ⟨ht, ht1⟩
      rcases le_total t.down u₂ with h | h
      · exact Or.inl ⟨⟨ht, ht1⟩, h⟩
      · exact Or.inr ⟨ht, h⟩
  have hm12 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ULift.up r ∉ ((φ₁.obj (Fin.last m.unop.len)).I ∪ (φ₂.obj (Fin.last m.unop.len)).I) := by
    refine ⟨Fin.last n, by simp; omega, ?_⟩
    rintro (h | h)
    · have : n ≤ u₁.val := h.2; omega
    · have : n ≤ u₂.val := h.2; omega
  have hm23 : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ULift.up r ∉ ((φ₂.obj (Fin.last m.unop.len)).I ∪ (φ₃.obj (Fin.last m.unop.len)).I) := by
    refine ⟨⟨1, by omega⟩, by simp, ?_⟩
    rintro (h | h)
    · have : u₁.val ≤ 1 := h.1.2; omega
    · have : u₂.val ≤ 1 := h.2; omega
  have hc12 := (evalAtomic_eq hn Φ _ (splitLeft_misses_n hn φ u₂ hu₂ hu₂_lt) h12_eq).symm.trans
    (evalAtomic_comp hn Φ φ₁ φ₂ hm12)
  have hc23 := (evalAtomic_eq hn Φ _ (splitRight_misses_1 hn φ u₁ hu₁ hu₁_gt) h23_eq).symm.trans
    (evalAtomic_comp hn Φ φ₂ φ₃ hm23)
  rw [hc12, hc23]
  exact (eComp_assoc_apply
    (evalAtomic hn Φ φ₁ (splitLeft_misses_n hn φ u₁ hu₁ hu₁_lt))
    (evalAtomic hn Φ φ₂ (splitLeft_misses_n hn _ u₂ hu₂R hu₂_lt))
    (evalAtomic hn Φ φ₃ (splitRight_misses_1 hn φ u₂ hu₂ hu₂_gt))).symm

lemma hornChainPred_miss_or_split {n : ℕ} {a b : ULift.{0} (Fin (n + 1))} {m : SimplexCategoryᵒᵖ}
    {φ : (nerve (SimplicialThickening.Path a b)).obj m} (hφ : hornChainPred n φ) :
    (∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.obj (Fin.last m.unop.len)).I) ∨
    (∃ v : Fin (n + 1), ULift.up v ∈ (φ.obj 0).I ∧ 1 < v.val ∧ v.val < n) := by
  by_cases h1 : ∀ t : Fin (n + 1), 1 ≤ t.val → ULift.up t ∈ (φ.obj (Fin.last m.unop.len)).I
  · right
    have h2 : ¬ ∀ t : Fin (n + 1), ULift.up t ∈ (φ.obj 0).I → t.val ≤ 1 ∨ t.val = n :=
      fun h => hφ ⟨h1, h⟩
    push_neg at h2
    rcases h2 with ⟨v, hv, hv1, hvn⟩
    exact ⟨v, hv, by omega, by omega⟩
  · left
    push_neg at h1
    exact h1

noncomputable def evalHorn {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : ((hornHom n x y : (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex) :
      SSet.{0}).obj m) :
    (hornObjOfPhi hn Φ x ⟶[SSet.{0}] hornObjOfPhi hn Φ y).obj m :=
  if hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.1.obj (Fin.last m.unop.len)).I then
    evalAtomic hn Φ φ.1 hMiss
  else
    have hex : ∃ v : Fin (n + 1), ULift.up v ∈ (φ.1.obj 0).I ∧ 1 < v.val ∧ v.val < n :=
      (hornChainPred_miss_or_split φ.2).resolve_left hMiss
    let v := Classical.choose hex
    let hv := Classical.choose_spec hex
    (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up v⟩)
      (hornObjOfPhi hn Φ y)).app m
      (evalAtomic hn Φ (splitLeft φ.1 v hv.1) (splitLeft_misses_n hn φ.1 v hv.1 hv.2.2),
       evalAtomic hn Φ (splitRight φ.1 v hv.1) (splitRight_misses_1 hn φ.1 v hv.1 hv.2.1))

lemma evalHorn_of_miss {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : ((hornHom n x y : (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex) :
      SSet.{0}).obj m)
    (hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.1.obj (Fin.last m.unop.len)).I) :
    evalHorn hn Φ φ = evalAtomic hn Φ φ.1 hMiss := by
  dsimp only [evalHorn]
  exact dif_pos hMiss

lemma evalHorn_of_split {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : ((hornHom n x y : (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex) :
      SSet.{0}).obj m)
    (v : Fin (n + 1)) (hv : ULift.up v ∈ (φ.1.obj 0).I) (hv1 : 1 < v.val) (hvn : v.val < n) :
    evalHorn hn Φ φ =
      (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up v⟩)
        (hornObjOfPhi hn Φ y)).app m
        (evalAtomic hn Φ (splitLeft φ.1 v hv) (splitLeft_misses_n hn φ.1 v hv hvn),
         evalAtomic hn Φ (splitRight φ.1 v hv) (splitRight_misses_1 hn φ.1 v hv hv1)) := by
  by_cases hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (φ.1.obj (Fin.last m.unop.len)).I
  · rw [evalHorn_of_miss hn Φ φ hMiss]
    have hcomp := evalAtomic_comp hn Φ (splitLeft φ.1 v hv) (splitRight φ.1 v hv) (by
      rcases hMiss with ⟨r, hr1, hr⟩
      refine ⟨r, hr1, ?_⟩
      rintro (h | h) <;> exact hr h.1)
    exact (evalAtomic_eq hn Φ _ hMiss (splitLeft_comp_splitRight φ.1 v hv)).symm.trans hcomp
  · simp only [evalHorn, hMiss, ↓reduceDIte]
    have hex : ∃ w : Fin (n + 1), ULift.up w ∈ (φ.1.obj 0).I ∧ 1 < w.val ∧ w.val < n :=
      (hornChainPred_miss_or_split φ.2).resolve_left hMiss
    let hw := Classical.choose_spec hex
    exact evalSplit_eq hn Φ φ.1 (Classical.choose hex) v hw.1 hw.2.1 hw.2.2 hv hv1 hvn

lemma evalHorn_map {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y : HornCat n hn} {m k : SimplexCategoryᵒᵖ} (α : m ⟶ k)
    (φ : ((hornHom n x y : (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex) :
      SSet.{0}).obj m) :
    evalHorn hn Φ
      (((hornHom n x y : (nerve (SimplicialThickening.Path x.as y.as)).Subcomplex) :
        SSet.{0}).map α φ) =
      (hornObjOfPhi hn Φ x ⟶[SSet.{0}] hornObjOfPhi hn Φ y).map α (evalHorn hn Φ φ) := by
  rcases hornChainPred_miss_or_split φ.2 with hMiss | ⟨v, hv, hv1, hvn⟩
  · have hMiss' : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
        ULift.up r ∉ (((nerve _).map α φ.1).obj (Fin.last k.unop.len)).I := by
      rcases hMiss with ⟨r, hr1, hr⟩
      exact ⟨r, hr1, fun h => hr ((φ.1.map (homOfLE (Fin.le_last _))).1.1.1 h)⟩
    rw [evalHorn_of_miss hn Φ _ hMiss', evalHorn_of_miss hn Φ _ hMiss]
    exact evalAtomic_map hn Φ α φ.1 hMiss
  · have hv' : ULift.up v ∈ (((nerve _).map α φ.1).obj 0).I :=
      (φ.1.map (homOfLE (Fin.zero_le _))).1.1.1 hv
    rw [evalHorn_of_split hn Φ _ v hv' hv1 hvn, evalHorn_of_split hn Φ _ v hv hv1 hvn]
    have hL : splitLeft ((nerve _).map α φ.1) v hv' =
        (nerve _).map α (splitLeft φ.1 v hv) :=
      CategoryTheory.Functor.ext fun _ => SimplicialThickening.Path.ext rfl
    have hR : splitRight ((nerve _).map α φ.1) v hv' =
        (nerve _).map α (splitRight φ.1 v hv) :=
      CategoryTheory.Functor.ext fun _ => SimplicialThickening.Path.ext rfl
    let pairE : ((hornObjOfPhi hn Φ x ⟶[SSet.{0}] hornObjOfPhi hn Φ ⟨ULift.up v⟩) ⊗
        (hornObjOfPhi hn Φ ⟨ULift.up v⟩ ⟶[SSet.{0}] hornObjOfPhi hn Φ y)).obj m :=
      ⟨evalAtomic hn Φ (splitLeft φ.1 v hv) (splitLeft_misses_n hn φ.1 v hv hvn),
       evalAtomic hn Φ (splitRight φ.1 v hv) (splitRight_misses_1 hn φ.1 v hv hv1)⟩
    have hnat := ConcreteCategory.congr_hom
      ((eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ ⟨ULift.up v⟩)
        (hornObjOfPhi hn Φ y)).naturality α) pairE
    have hL' : evalAtomic hn Φ (splitLeft ((nerve _).map α φ.1) v hv')
          (splitLeft_misses_n hn _ v hv' hvn) =
        (hornObjOfPhi hn Φ x ⟶[SSet.{0}] hornObjOfPhi hn Φ ⟨ULift.up v⟩).map α
          (evalAtomic hn Φ (splitLeft φ.1 v hv) (splitLeft_misses_n hn φ.1 v hv hvn)) :=
      (evalAtomic_eq hn Φ _ _ hL).trans
        (evalAtomic_map hn Φ α (splitLeft φ.1 v hv) (splitLeft_misses_n hn φ.1 v hv hvn))
    have hR' : evalAtomic hn Φ (splitRight ((nerve _).map α φ.1) v hv')
          (splitRight_misses_1 hn _ v hv' hv1) =
        (hornObjOfPhi hn Φ ⟨ULift.up v⟩ ⟶[SSet.{0}] hornObjOfPhi hn Φ y).map α
          (evalAtomic hn Φ (splitRight φ.1 v hv) (splitRight_misses_1 hn φ.1 v hv hv1)) :=
      (evalAtomic_eq hn Φ _ _ hR).trans
        (evalAtomic_map hn Φ α (splitRight φ.1 v hv) (splitRight_misses_1 hn φ.1 v hv hv1))
    erw [hL', hR']
    exact hnat

lemma evalHorn_comp {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E)
    {x y z : HornCat n hn} {m : SimplexCategoryᵒᵖ}
    (φ : (x ⟶[SSet.{0}] y).obj m) (ψ : (y ⟶[SSet.{0}] z).obj m) :
    evalHorn hn Φ ((eComp SSet.{0} x y z).app m (φ, ψ)) =
      (eComp SSet.{0} (hornObjOfPhi hn Φ x) (hornObjOfPhi hn Φ y) (hornObjOfPhi hn Φ z)).app m
        (evalHorn hn Φ φ, evalHorn hn Φ ψ) := by
  let compφψ := (eComp SSet.{0} x y z).app m (φ, ψ)
  by_cases hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
      ULift.up r ∉ (compφψ.1.obj (Fin.last m.unop.len)).I
  · have hMissL : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
        ULift.up r ∉ (φ.1.obj (Fin.last m.unop.len)).I := by
      rcases hMiss with ⟨r, hr1, hr⟩; exact ⟨r, hr1, fun h => hr (Or.inl h)⟩
    have hMissR : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
        ULift.up r ∉ (ψ.1.obj (Fin.last m.unop.len)).I := by
      rcases hMiss with ⟨r, hr1, hr⟩; exact ⟨r, hr1, fun h => hr (Or.inr h)⟩
    rw [evalHorn_of_miss hn Φ compφψ hMiss, evalHorn_of_miss hn Φ φ hMissL,
      evalHorn_of_miss hn Φ ψ hMissR]
    exact evalAtomic_comp hn Φ φ.1 ψ.1 hMiss
  · have hy0 : ULift.up y.as.down ∈ (compφψ.1.obj 0).I := Or.inl (φ.1.obj 0).right
    by_cases hy_mid : 1 < y.as.down.val ∧ y.as.down.val < n
    · rw [evalHorn_of_split hn Φ compφψ y.as.down hy0 hy_mid.1 hy_mid.2]
      have hL : splitLeft compφψ.1 y.as.down hy0 = φ.1 := by
        refine CategoryTheory.Functor.ext fun s => ?_
        apply SimplicialThickening.Path.ext; ext t
        simp only [splitLeft, compφψ, EnrichedCategory.comp, eComp,
          CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
          SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I,
          Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro ⟨h | h, hle⟩
          · exact h
          · have hge := (ψ.1.obj s).left_le _ h
            have heq : t = y.as := ULift.ext _ _ (le_antisymm hle hge)
            rw [heq]; exact (φ.1.obj s).right
        · intro ht; exact ⟨Or.inl ht, (φ.1.obj s).le_right _ ht⟩
      have hR : splitRight compφψ.1 y.as.down hy0 = ψ.1 := by
        refine CategoryTheory.Functor.ext fun s => ?_
        apply SimplicialThickening.Path.ext; ext t
        simp only [splitRight, compφψ, EnrichedCategory.comp, eComp,
          CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
          SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I,
          Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro ⟨h | h, hge⟩
          · have hle := (φ.1.obj s).le_right _ h
            have heq : t = y.as := ULift.ext _ _ (le_antisymm hle hge)
            rw [heq]; exact (ψ.1.obj s).left
          · exact h
        · intro ht; exact ⟨Or.inr ht, (ψ.1.obj s).left_le _ ht⟩
      have hMissL : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
          ULift.up r ∉ (φ.1.obj (Fin.last m.unop.len)).I :=
        ⟨Fin.last n, by simp; omega, fun h => by
          have : n ≤ y.as.down.val := (φ.1.obj (Fin.last m.unop.len)).le_right _ h
          omega⟩
      have hMissR : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
          ULift.up r ∉ (ψ.1.obj (Fin.last m.unop.len)).I :=
        ⟨⟨1, by omega⟩, by simp, fun h => by
          have : y.as.down.val ≤ 1 := (ψ.1.obj (Fin.last m.unop.len)).left_le _ h
          omega⟩
      rw [evalHorn_of_miss hn Φ φ hMissL, evalHorn_of_miss hn Φ ψ hMissR]
      rw [evalAtomic_eq hn Φ _ hMissL hL, evalAtomic_eq hn Φ _ hMissR hR]
    · have hAll : ∀ t : Fin (n + 1), 1 ≤ t.val →
          ULift.up t ∈ (compφψ.1.obj (Fin.last m.unop.len)).I := by
        push_neg at hMiss; exact hMiss
      by_cases hyle1 : y.as.down.val ≤ 1
      · have hMissL : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
            ULift.up r ∉ (φ.1.obj (Fin.last m.unop.len)).I :=
          ⟨Fin.last n, by simp; omega, fun h => by
            have : n ≤ y.as.down.val := (φ.1.obj (Fin.last m.unop.len)).le_right _ h
            omega⟩
        have hAllR : ∀ t : Fin (n + 1), 1 ≤ t.val →
            ULift.up t ∈ (ψ.1.obj (Fin.last m.unop.len)).I := by
          intro t ht
          by_cases ht1 : t.val = 1
          · by_cases hy1 : y.as.down.val = 1
            · have heq : ULift.up t = y.as := ULift.ext _ _ (Fin.ext (ht1.trans hy1.symm))
              rw [heq]; exact (ψ.1.obj (Fin.last m.unop.len)).left
            · rcases hAll t ht with hL | hR
              · have : t.val ≤ y.as.down.val := (φ.1.obj (Fin.last m.unop.len)).le_right _ hL
                omega
              · exact hR
          · rcases hAll t ht with hL | hR
            · have : t.val ≤ y.as.down.val := (φ.1.obj (Fin.last m.unop.len)).le_right _ hL
              omega
            · exact hR
        have hexR : ∃ v : Fin (n + 1), ULift.up v ∈ (ψ.1.obj 0).I ∧ 1 < v.val ∧ v.val < n :=
          (hornChainPred_miss_or_split ψ.2).resolve_left (by push_neg; exact hAllR)
        rcases hexR with ⟨v, hv, hv1, hvn⟩
        have hvC : ULift.up v ∈ (compφψ.1.obj 0).I := Or.inr hv
        rw [evalHorn_of_split hn Φ compφψ v hvC hv1 hvn,
          evalHorn_of_miss hn Φ φ hMissL, evalHorn_of_split hn Φ ψ v hv hv1 hvn]
        have hcompL : φ.1.prod' (splitLeft ψ.1 v hv) ⋙
            SimplicialThickening.compFunctor
              (SimplicialThickening.mk x.as) (SimplicialThickening.mk y.as)
              (SimplicialThickening.mk (ULift.up v)) = splitLeft compφψ.1 v hvC := by
          refine CategoryTheory.Functor.ext fun s => ?_
          apply SimplicialThickening.Path.ext; ext t
          simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
            SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I, Set.mem_union,
            splitLeft, compφψ, EnrichedCategory.comp, eComp, Set.mem_setOf_eq]
          constructor
          · rintro (ht | ⟨ht, htv⟩)
            · exact ⟨Or.inl ht, le_trans ((φ.1.obj s).le_right _ ht)
                (show y.as.down ≤ v from Fin.le_def.mpr (by omega))⟩
            · exact ⟨Or.inr ht, htv⟩
          · rintro ⟨ht | ht, htv⟩
            · exact Or.inl ht
            · exact Or.inr ⟨ht, htv⟩
        have hR : splitRight compφψ.1 v hvC = splitRight ψ.1 v hv := by
          refine CategoryTheory.Functor.ext fun s => ?_
          apply SimplicialThickening.Path.ext; ext t
          simp only [splitRight, compφψ, EnrichedCategory.comp, eComp,
            CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
            SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I,
            Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro ⟨ht | ht, hvt⟩
            · have : t.down.val ≤ y.as.down.val := (φ.1.obj s).le_right _ ht
              have : v.val ≤ t.down.val := hvt
              omega
            · exact ⟨ht, hvt⟩
          · rintro ⟨ht, hvt⟩; exact ⟨Or.inr ht, hvt⟩
        have hmL : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
            ULift.up r ∉ ((φ.1.obj (Fin.last m.unop.len)).I ∪
              ((splitLeft ψ.1 v hv).obj (Fin.last m.unop.len)).I) := by
          refine ⟨Fin.last n, by simp; omega, ?_⟩
          rintro (h | h)
          · have : n ≤ y.as.down.val := (φ.1.obj (Fin.last m.unop.len)).le_right _ h; omega
          · have : n ≤ v.val := h.2; omega
        have hcL := evalAtomic_comp hn Φ φ.1 (splitLeft ψ.1 v hv) hmL
        rw [(evalAtomic_eq hn Φ _ _ hcompL).symm.trans hcL,
          evalAtomic_eq hn Φ _ (splitRight_misses_1 hn ψ.1 v hv hv1) hR]
        exact eComp_assoc_apply
          (evalAtomic hn Φ φ.1 hMissL)
          (evalAtomic hn Φ (splitLeft ψ.1 v hv) (splitLeft_misses_n hn ψ.1 v hv hvn))
          (evalAtomic hn Φ (splitRight ψ.1 v hv) (splitRight_misses_1 hn ψ.1 v hv hv1))
      · have hyn : y.as.down.val = n := by omega
        have hMissR : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
            ULift.up r ∉ (ψ.1.obj (Fin.last m.unop.len)).I :=
          ⟨⟨1, by omega⟩, by simp, fun h => by
            have : y.as.down.val ≤ 1 := (ψ.1.obj (Fin.last m.unop.len)).left_le _ h
            omega⟩
        have hAllL : ∀ t : Fin (n + 1), 1 ≤ t.val →
            ULift.up t ∈ (φ.1.obj (Fin.last m.unop.len)).I := by
          intro t ht
          by_cases htn : t.val = n
          · have heq : ULift.up t = y.as := ULift.ext _ _ (Fin.ext (htn.trans hyn.symm))
            rw [heq]; exact (φ.1.obj (Fin.last m.unop.len)).right
          · rcases hAll t ht with hL | hR
            · exact hL
            · have : y.as.down.val ≤ t.val := (ψ.1.obj (Fin.last m.unop.len)).left_le _ hR
              omega
        have hexL : ∃ v : Fin (n + 1), ULift.up v ∈ (φ.1.obj 0).I ∧ 1 < v.val ∧ v.val < n :=
          (hornChainPred_miss_or_split φ.2).resolve_left (by push_neg; exact hAllL)
        rcases hexL with ⟨v, hv, hv1, hvn⟩
        have hvC : ULift.up v ∈ (compφψ.1.obj 0).I := Or.inl hv
        rw [evalHorn_of_split hn Φ compφψ v hvC hv1 hvn,
          evalHorn_of_split hn Φ φ v hv hv1 hvn, evalHorn_of_miss hn Φ ψ hMissR]
        have hL : splitLeft compφψ.1 v hvC = splitLeft φ.1 v hv := by
          refine CategoryTheory.Functor.ext fun s => ?_
          apply SimplicialThickening.Path.ext; ext t
          simp only [splitLeft, compφψ, EnrichedCategory.comp, eComp,
            CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
            SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I,
            Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro ⟨ht | ht, htv⟩
            · exact ⟨ht, htv⟩
            · have : y.as.down.val ≤ t.down.val := (ψ.1.obj s).left_le _ ht
              have : t.down.val ≤ v.val := htv
              omega
          · rintro ⟨ht, htv⟩; exact ⟨Or.inl ht, htv⟩
        have hcompR : (splitRight φ.1 v hv).prod' ψ.1 ⋙
            SimplicialThickening.compFunctor
              (SimplicialThickening.mk (ULift.up v)) (SimplicialThickening.mk y.as)
              (SimplicialThickening.mk z.as) = splitRight compφψ.1 v hvC := by
          refine CategoryTheory.Functor.ext fun s => ?_
          apply SimplicialThickening.Path.ext; ext t
          simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.prod'_obj,
            SimplicialThickening.compFunctor_obj, SimplicialThickening.comp_I, Set.mem_union,
            splitRight, compφψ, EnrichedCategory.comp, eComp, Set.mem_setOf_eq]
          constructor
          · rintro (⟨ht, hvt⟩ | ht)
            · exact ⟨Or.inl ht, hvt⟩
            · exact ⟨Or.inr ht, le_trans
                (show v ≤ y.as.down from Fin.le_def.mpr (by omega))
                ((ψ.1.obj s).left_le _ ht)⟩
          · rintro ⟨ht | ht, hvt⟩
            · exact Or.inl ⟨ht, hvt⟩
            · exact Or.inr ht
        have hmR : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
            ULift.up r ∉ (((splitRight φ.1 v hv).obj (Fin.last m.unop.len)).I ∪
              (ψ.1.obj (Fin.last m.unop.len)).I) := by
          refine ⟨⟨1, by omega⟩, by simp, ?_⟩
          rintro (h | h)
          · have : v.val ≤ 1 := h.2; omega
          · have : y.as.down.val ≤ 1 := (ψ.1.obj (Fin.last m.unop.len)).left_le _ h; omega
        have hcR := evalAtomic_comp hn Φ (splitRight φ.1 v hv) ψ.1 hmR
        rw [(evalAtomic_eq hn Φ _ _ hcompR).symm.trans hcR,
          evalAtomic_eq hn Φ _ (splitLeft_misses_n hn φ.1 v hv hvn) hL]
        exact (eComp_assoc_apply
          (evalAtomic hn Φ (splitLeft φ.1 v hv) (splitLeft_misses_n hn φ.1 v hv hvn))
          (evalAtomic hn Φ (splitRight φ.1 v hv) (splitRight_misses_1 hn φ.1 v hv hv1))
          (evalAtomic hn Φ ψ.1 hMissR)).symm

noncomputable def hornFunctorOfPhi {n : ℕ} (hn : 1 < n)
    {E : Type} [Category.{0} E] [SimplicialCategory E]
    (Φ : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ SimplicialNerve E) :
    EnrichedFunctor SSet.{0} (HornCat n hn) E where
  obj := hornObjOfPhi hn Φ
  map x y :=
    { app := fun m => TypeCat.ofHom fun φ => evalHorn hn Φ φ
      naturality := fun _ _ α => by
        ext φ
        exact evalHorn_map hn Φ α φ }
  map_id x := by
    ext m ⟨⟩
    have hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
        ULift.up r ∉ ((((eId SSet.{0} x).app m PUnit.unit).1).obj (Fin.last m.unop.len)).I := by
      refine ⟨if x.as.down.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩, ?_, ?_⟩
      · split_ifs <;> simp
      · intro h
        change ULift.up _ = x.as at h
        have hval := congrArg (fun u : ULift (Fin (n + 1)) => u.down.val) h
        by_cases hx : x.as.down.val = 1 <;> simp [hx] at hval <;> omega
    change evalHorn hn Φ ((eId SSet.{0} x).app m PUnit.unit) = _
    rw [evalHorn_of_miss hn Φ _ hMiss]
    exact evalAtomic_id hn Φ x m
  map_comp x y z := by
    ext m p
    exact evalHorn_comp hn Φ p.1 p.2

lemma isRigidification_hornCat (n : ℕ) (hn : 1 < n) :
    IsRigidification ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0})
      (HornCat n hn) (etaHorn n hn) := by
  intro E _ _
  refine ⟨?_, ?_⟩
  · -- Injectivity
    intro F₁ F₂ hEq
    have hobj : ∀ x : HornCat n hn, F₁.obj x = F₂.obj x := fun x => by
      have h := ConcreteCategory.congr_hom (congr_app hEq (op ⦋0⦌)) (hornVertex n hn x.as.down)
      have ho := congrArg (fun G => G.obj (SimplicialThickening.mk (ULift.up 0))) h
      exact ho
    refine EnrichedFunctor.ext SSet.{0} hobj fun x y => ?_
    ext m φ
    have hatom : ∀ {a b : HornCat n hn} (ψ : (a ⟶[SSet.{0}] b).obj m),
        (∃ r : Fin (n + 1), 1 ≤ r.val ∧ ULift.up r ∉ (ψ.1.obj (Fin.last m.unop.len)).I) →
        (sHomCast (hobj a) (hobj b)).app m ((F₁.map a b).app m ψ) = (F₂.map a b).app m ψ := by
      intro a b ψ hMiss
      let T := topFinset ψ.1
      let d := T.card - 1
      have hd : T.card = d + 1 := (Nat.sub_add_cancel (topFinset_card_pos ψ.1)).symm
      let isoT := T.orderIsoOfFin hd
      let embT := T.orderEmbOfFin hd
      let ia : Fin (d + 1) := isoT.symm ⟨a.as.down, left_mem_topFinset ψ.1⟩
      let ib : Fin (d + 1) := isoT.symm ⟨b.as.down, right_mem_topFinset ψ.1⟩
      let σT := hornSimplexOfFinset n T hd (by
        rcases hMiss with ⟨r, hr1, hr⟩; exact ⟨r, hr1, by simp [T, topFinset, hr]⟩)
      have hia_emb : embT ia = a.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
      have hib_emb : embT ib = b.as.down := congrArg Subtype.val (isoT.apply_symm_apply _)
      have hia : (SSet.stdSimplex.objEquiv σT.1).toOrderHom ia = a.as.down := by
        simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hia_emb
      have hib : (SSet.stdSimplex.objEquiv σT.1).toOrderHom ib = b.as.down := by
        simp only [σT, hornSimplexOfFinset, Equiv.apply_symm_apply]; exact hib_emb
      have hfun := ConcreteCategory.congr_hom (congr_app hEq (op ⦋d⦌)) σT
      have hmap := enrichedFunctor_map_congr hfun
        (SimplicialThickening.mk (ULift.up ia)) (SimplicialThickening.mk (ULift.up ib))
      have happ := ConcreteCategory.congr_hom (congr_app hmap m) (liftToTopFinset ψ.1)
      have hf1a : F₁.obj ((liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ia))) =
          F₂.obj ((liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ia))) :=
        congrArg (fun G => G.obj (SimplicialThickening.mk (ULift.up ia))) hfun
      have hf1b : F₁.obj ((liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ib))) =
          F₂.obj ((liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ib))) :=
        congrArg (fun G => G.obj (SimplicialThickening.mk (ULift.up ib))) hfun
      change (sHomCast hf1a hf1b).app m
          ((F₁.map _ _).app m (((liftHornFunctor n hn σT).map
            (SimplicialThickening.mk (ULift.up ia))
            (SimplicialThickening.mk (ULift.up ib))).app m (liftToTopFinset ψ.1))) =
        (F₂.map _ _).app m (((liftHornFunctor n hn σT).map
          (SimplicialThickening.mk (ULift.up ia))
          (SimplicialThickening.mk (ULift.up ib))).app m (liftToTopFinset ψ.1)) at happ
      have hlift : (((liftHornFunctor n hn σT).map
          (SimplicialThickening.mk (ULift.up ia))
          (SimplicialThickening.mk (ULift.up ib))).app m (liftToTopFinset ψ.1)) =
          (eqToHom (by
            have ha' : (liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ia)) = a :=
              HornCat.ext (ULift.ext _ _ hia)
            have hb' : (liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ib)) = b :=
              HornCat.ext (ULift.ext _ _ hib)
            rw [ha', hb']) : (a ⟶[SSet.{0}] b) ⟶ _).app m ψ := by
        have hmem : ∀ s t, t ∈ ((((liftHornFunctor n hn σT).map
            (SimplicialThickening.mk (ULift.up ia))
            (SimplicialThickening.mk (ULift.up ib))).app m (liftToTopFinset ψ.1)).1.obj s).I ↔
            t ∈ (ψ.1.obj s).I := by
          intro s t
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hu' : ULift.up (embT u.down) ∈ (ψ.1.obj s).I := hu
            have heq : (SSet.stdSimplex.objEquiv σT.1).toOrderHom.uliftMap u =
                ULift.up (embT u.down) :=
              ULift.ext _ _ (by simp [OrderHom.uliftMap, σT, hornSimplexOfFinset, embT])
            rw [heq]; exact hu'
          · intro ht
            have htT : t.down ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (ψ.1.map (homOfLE (Fin.le_last s))).1.1.1 ht⟩
            have heq : embT (isoT.symm ⟨t.down, htT⟩) = t.down :=
              congrArg Subtype.val (isoT.apply_symm_apply _)
            refine ⟨ULift.up (isoT.symm ⟨t.down, htT⟩), ?_, ?_⟩
            · change ULift.up (embT (isoT.symm ⟨t.down, htT⟩)) ∈ (ψ.1.obj s).I
              rw [heq]; exact ht
            · apply ULift.ext
              simp only [OrderHom.uliftMap, σT, hornSimplexOfFinset, Equiv.apply_symm_apply]
              exact heq
        have ha' : (liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ia)) = a :=
          HornCat.ext (ULift.ext _ _ hia)
        have hb' : (liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ib)) = b :=
          HornCat.ext (ULift.ext _ _ hib)
        have h1 : ∀ (a₁ b₁ : HornCat n hn) (ea : a₁ = a) (eb : b₁ = b)
            (z : (a₁ ⟶[SSet.{0}] b₁).obj m),
            (∀ s t, t ∈ (z.1.obj s).I ↔ t ∈ (ψ.1.obj s).I) →
            z = (eqToHom (by rw [ea, eb]) : (a ⟶[SSet.{0}] b) ⟶ (a₁ ⟶[SSet.{0}] b₁)).app m ψ := by
          intro a₁ b₁ ea eb z hm; subst ea; subst eb
          simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
          apply Subtype.ext
          exact CategoryTheory.Functor.ext fun s =>
            SimplicialThickening.Path.ext (Set.ext (hm s))
        exact h1 _ _ ha' hb' _ hmem
      have ha' : (liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ia)) = a :=
        HornCat.ext (ULift.ext _ _ hia)
      have hb' : (liftHornFunctor n hn σT).obj (SimplicialThickening.mk (ULift.up ib)) = b :=
        HornCat.ext (ULift.ext _ _ hib)
      rw [hlift] at happ
      have htr : ∀ (F : EnrichedFunctor SSet.{0} (HornCat n hn) E) {a₁ b₁ : HornCat n hn}
          (ea : a₁ = a) (eb : b₁ = b),
          (F.map a₁ b₁).app m ((eqToHom (by rw [ea, eb]) :
              (a ⟶[SSet.{0}] b) ⟶ (a₁ ⟶[SSet.{0}] b₁)).app m ψ) =
            (sHomCast (congrArg F.obj ea.symm) (congrArg F.obj eb.symm)).app m
              ((F.map a b).app m ψ) := by
        intro F a₁ b₁ ea eb; subst ea; subst eb; simp [sHomCast]
      rw [htr F₁ ha' hb', htr F₂ ha' hb'] at happ
      have hboth := congrArg
        ((sHomCast (congrArg F₂.obj ha') (congrArg F₂.obj hb')).app m) happ
      rw [sHomCast_app_comp, sHomCast_app_comp, sHomCast_app_comp, sHomCast_rfl] at hboth
      exact hboth
    rcases hornChainPred_miss_or_split φ.2 with hMiss | ⟨v, hv, hv1, hvn⟩
    · exact hatom φ hMiss
    · let φL : (x ⟶[SSet.{0}] (⟨ULift.up v⟩ : HornCat n hn)).obj m :=
        ⟨splitLeft φ.1 v hv, fun hbad => by
          rcases splitLeft_misses_n hn φ.1 v hv hvn with ⟨r, hr1, hr⟩
          exact hr (hbad.1 r hr1)⟩
      let φR : ((⟨ULift.up v⟩ : HornCat n hn) ⟶[SSet.{0}] y).obj m :=
        ⟨splitRight φ.1 v hv, fun hbad => by
          rcases splitRight_misses_1 hn φ.1 v hv hv1 with ⟨r, hr1, hr⟩
          exact hr (hbad.1 r hr1)⟩
      have hφeq : (eComp SSet.{0} x ⟨ULift.up v⟩ y).app m (φL, φR) = φ :=
        Subtype.ext (splitLeft_comp_splitRight φ.1 v hv)
      rw [← hφeq]
      let pairLR : ((x ⟶[SSet.{0}] (⟨ULift.up v⟩ : HornCat n hn)) ⊗
          ((⟨ULift.up v⟩ : HornCat n hn) ⟶[SSet.{0}] y)).obj m := ⟨φL, φR⟩
      have hm1 := ConcreteCategory.congr_hom (congr_app (F₁.map_comp x ⟨ULift.up v⟩ y) m) pairLR
      have hm2 := ConcreteCategory.congr_hom (congr_app (F₂.map_comp x ⟨ULift.up v⟩ y) m) pairLR
      change (sHomCast (hobj x) (hobj y)).app m ((F₁.map x y).app m
          ((eComp SSet.{0} x ⟨ULift.up v⟩ y).app m pairLR)) =
        (F₂.map x y).app m ((eComp SSet.{0} x ⟨ULift.up v⟩ y).app m pairLR)
      have hm1' : (F₁.map x y).app m ((eComp SSet.{0} x ⟨ULift.up v⟩ y).app m pairLR) =
          (eComp SSet.{0} (F₁.obj x) (F₁.obj ⟨ULift.up v⟩) (F₁.obj y)).app m
            ((F₁.map x ⟨ULift.up v⟩).app m φL, (F₁.map ⟨ULift.up v⟩ y).app m φR) := hm1
      have hm2' : (F₂.map x y).app m ((eComp SSet.{0} x ⟨ULift.up v⟩ y).app m pairLR) =
          (eComp SSet.{0} (F₂.obj x) (F₂.obj ⟨ULift.up v⟩) (F₂.obj y)).app m
            ((F₂.map x ⟨ULift.up v⟩).app m φL, (F₂.map ⟨ULift.up v⟩ y).app m φR) := hm2
      rw [hm1', hm2']
      let pairE1 : ((F₁.obj x ⟶[SSet.{0}] F₁.obj ⟨ULift.up v⟩) ⊗
          (F₁.obj ⟨ULift.up v⟩ ⟶[SSet.{0}] F₁.obj y)).obj m :=
        ⟨(F₁.map x ⟨ULift.up v⟩).app m φL, (F₁.map ⟨ULift.up v⟩ y).app m φR⟩
      have hcc := ConcreteCategory.congr_hom
        (congr_app (sHomCast_eComp (hobj x) (hobj ⟨ULift.up v⟩) (hobj y)) m) pairE1
      change (eComp SSet.{0} (F₁.obj x) (F₁.obj ⟨ULift.up v⟩) (F₁.obj y) ≫
          sHomCast (hobj x) (hobj y)).app m pairE1 = _
      rw [← hcc]
      change (eComp SSet.{0} (F₂.obj x) (F₂.obj ⟨ULift.up v⟩) (F₂.obj y)).app m
          ((sHomCast (hobj x) (hobj ⟨ULift.up v⟩)).app m ((F₁.map x ⟨ULift.up v⟩).app m φL),
           (sHomCast (hobj ⟨ULift.up v⟩) (hobj y)).app m ((F₁.map ⟨ULift.up v⟩ y).app m φR)) = _
      rw [hatom φL (splitLeft_misses_n hn φ.1 v hv hvn),
        hatom φR (splitRight_misses_1 hn φ.1 v hv hv1)]
  · -- Surjectivity
    intro Φ
    refine ⟨hornFunctorOfPhi hn Φ, ?_⟩
    ext m σ
    refine EnrichedFunctor.ext SSet.{0}
      (fun i => (phi_obj_eq hn Φ (d := m.unop.len) σ i.as.down).symm) fun a b => ?_
    ext k ψ
    change (sHomCast (phi_obj_eq hn Φ (d := m.unop.len) σ a.as.down).symm
        (phi_obj_eq hn Φ (d := m.unop.len) σ b.as.down).symm).app k
        (evalHorn hn Φ (((liftHornFunctor n hn (d := m.unop.len) σ).map a b).app k ψ)) = _
    have hMiss : ∃ r : Fin (n + 1), 1 ≤ r.val ∧
        ULift.up r ∉ ((((liftHornFunctor n hn (d := m.unop.len) σ).map a b).app k ψ).1.obj
          (Fin.last k.unop.len)).I := by
      rcases horn_mem_exists_missing σ with ⟨r, hr1, hrnot⟩
      exact ⟨r, hr1, fun ⟨u, _, hu⟩ => hrnot u.down (congrArg ULift.down hu)⟩
    have hev : evalHorn hn Φ (((liftHornFunctor n hn (d := m.unop.len) σ).map a b).app k ψ) =
        evalAtomic hn Φ ((((liftHornFunctor n hn (d := m.unop.len) σ).map a b).app k ψ).1) hMiss :=
      evalHorn_of_miss hn Φ _ hMiss
    erw [hev]
    have hs := evalAtomic_of_simplex hn Φ (d' := m.unop.len) σ ψ hMiss
    erw [← hs]
    rw [sHomCast_app_comp, sHomCast_rfl]
    rfl

-- ============================================================
-- Section 4: Localization Pushout LocObj, Transfer, and Main
-- ============================================================

def enrichedMapHom {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) {x y : C} (f : x ⟶ y) : F.obj x ⟶ F.obj y :=
  (eHomEquiv SSet.{0}).symm (eHomEquiv SSet.{0} f ≫ F.map x y)

lemma eHomEquiv_enrichedMapHom {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) {x y : C} (f : x ⟶ y) :
    eHomEquiv SSet.{0} (enrichedMapHom F f) = eHomEquiv SSet.{0} f ≫ F.map x y :=
  (eHomEquiv SSet.{0}).apply_symm_apply _

lemma enrichedMapHom_id {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) (x : C) :
    enrichedMapHom F (𝟙 x) = 𝟙 (F.obj x) := by
  apply (eHomEquiv SSet.{0}).injective
  rw [eHomEquiv_enrichedMapHom, eHomEquiv_id, eHomEquiv_id, F.map_id]

lemma enrichedMapHom_comp {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    enrichedMapHom F (f ≫ g) = enrichedMapHom F f ≫ enrichedMapHom F g := by
  apply (eHomEquiv SSet.{0}).injective
  rw [eHomEquiv_enrichedMapHom, eHomEquiv_comp, eHomEquiv_comp, Category.assoc, Category.assoc,
    F.map_comp, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    eHomEquiv_enrichedMapHom, eHomEquiv_enrichedMapHom]

lemma enrichedMapHom_functor_comp {A B C : Type}
    [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [SimplicialCategory A] [SimplicialCategory B] [SimplicialCategory C]
    (F : EnrichedFunctor SSet.{0} A B) (G : EnrichedFunctor SSet.{0} B C)
    {x y : A} (f : x ⟶ y) :
    enrichedMapHom (F.comp SSet.{0} G) f = enrichedMapHom G (enrichedMapHom F f) := by
  apply (eHomEquiv SSet.{0}).injective
  have h1 : eHomEquiv SSet.{0} (enrichedMapHom (F.comp SSet.{0} G) f) =
      eHomEquiv SSet.{0} f ≫ F.map x y ≫ G.map (F.obj x) (F.obj y) :=
    eHomEquiv_enrichedMapHom (F.comp SSet.{0} G) f
  have h2 : eHomEquiv SSet.{0} (enrichedMapHom G (enrichedMapHom F f)) =
      (eHomEquiv SSet.{0} f ≫ F.map x y) ≫ G.map (F.obj x) (F.obj y) := by
    rw [eHomEquiv_enrichedMapHom G, eHomEquiv_enrichedMapHom F]
  exact h1.trans ((Category.assoc _ _ _).symm.trans h2.symm)

lemma enrichedMapHom_eqToHom {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) {a b : C} (h : a = b) :
    enrichedMapHom F (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp [enrichedMapHom_id]

lemma enrichedMapHom_congr {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    {F G : EnrichedFunctor SSet.{0} C D} (h : F = G) {x y : C} (f : x ⟶ y) :
    enrichedMapHom F f ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ enrichedMapHom G f := by
  subst h; simp

lemma eHomEquiv_whiskerRight {C : Type} [Category.{0} C] [SimplicialCategory C]
    {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv SSet.{0} g ≫ eHomWhiskerRight SSet.{0} f z = eHomEquiv SSet.{0} (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, ← Category.assoc,
    MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
    ← MonoidalCategory.tensorHom_def'_assoc]

lemma eHomEquiv_whiskerLeft {C : Type} [Category.{0} C] [SimplicialCategory C]
    {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv SSet.{0} f ≫ eHomWhiskerLeft SSet.{0} x g = eHomEquiv SSet.{0} (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, ← Category.assoc,
    MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
    ← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.unitors_inv_equal]

lemma eHomWhiskerRight_enrichedMapHom {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) {x x' : C} (f : x ⟶ x') (y : C) :
    eHomWhiskerRight SSet.{0} f y ≫ F.map x y =
      F.map x' y ≫ eHomWhiskerRight SSet.{0} (enrichedMapHom F f) (F.obj y) := by
  dsimp only [eHomWhiskerRight]
  rw [Category.assoc, Category.assoc, F.map_comp,
    ← Category.assoc (eHomEquiv SSet.{0} f ▷ _),
    MonoidalCategory.tensorHom_def,
    ← MonoidalCategory.comp_whiskerRight_assoc,
    ← eHomEquiv_enrichedMapHom F f,
    Category.assoc,
    ← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc]

lemma eHomWhiskerLeft_enrichedMapHom {C D : Type} [Category.{0} C] [Category.{0} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D) (x : C) {y y' : C} (g : y ⟶ y') :
    eHomWhiskerLeft SSet.{0} x g ≫ F.map x y' =
      F.map x y ≫ eHomWhiskerLeft SSet.{0} (F.obj x) (enrichedMapHom F g) := by
  dsimp only [eHomWhiskerLeft]
  rw [Category.assoc, Category.assoc, F.map_comp,
    ← Category.assoc (_ ◁ eHomEquiv SSet.{0} g),
    MonoidalCategory.tensorHom_def',
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← eHomEquiv_enrichedMapHom F g,
    Category.assoc,
    MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc]

-- SSet helpers for terminal/empty/subsingleton Hom objects

def toUnitSSet (X : SSet.{0}) : X ⟶ (𝟙_ SSet.{0}) where
  app _ := TypeCat.ofHom fun _ => PUnit.unit
  naturality _ _ _ := rfl

lemma toUnitSSet_comp {X Y : SSet.{0}} (f : X ⟶ Y) :
    f ≫ toUnitSSet Y = toUnitSSet X := rfl

lemma sHom_subsingleton_ext {X Y : SSet.{0}} (hY : ∀ m, Subsingleton (Y.obj m))
    (f g : X ⟶ Y) : f = g := by
  ext m a
  exact (hY m).elim _ _

lemma sHom_isEmpty_ext {X Y : SSet.{0}} (hX : ∀ m, IsEmpty (X.obj m))
    (f g : X ⟶ Y) : f = g := by
  ext m a
  exact (hX m).elim a

def emptySSetHom {X Y : SSet.{0}} (hX : ∀ m, IsEmpty (X.obj m)) : X ⟶ Y where
  app m := TypeCat.ofHom fun a => (hX m).elim a
  naturality m _ _ := by ext a; exact (hX m).elim a

lemma isIso_of_isEmpty {X Y : SSet.{0}} (hX : ∀ m, IsEmpty (X.obj m))
    (hY : ∀ m, IsEmpty (Y.obj m)) (f : X ⟶ Y) : IsIso f :=
  ⟨⟨emptySSetHom hY, sHom_isEmpty_ext hX _ _, sHom_isEmpty_ext hY _ _⟩⟩

def isoPt0OfSubsingleton {X : SSet.{0}} (hX : ∀ m, Subsingleton (X.obj m))
    (x0 : X _⦋0⦌) : X ≅ (Δ[0] : SSet.{0}) where
  hom := toPt0 X
  inv := SSet.const x0
  hom_inv_id := sHom_subsingleton_ext hX _ _
  inv_hom_id := SSet.stdSimplex.ext₀

lemma pt0_toUnit_comp : toPt0 (𝟙_ SSet.{0}) ≫ toUnitSSet (Δ[0] : SSet.{0}) = 𝟙 (𝟙_ SSet.{0}) := by
  ext m ⟨⟩; rfl

lemma toUnit_pt0_comp : toUnitSSet (Δ[0] : SSet.{0}) ≫ toPt0 (𝟙_ SSet.{0}) = 𝟙 (Δ[0] : SSet.{0}) :=
  SSet.stdSimplex.ext₀

lemma hom_from_pt0_eq {Y : SSet.{0}} (f g : (Δ[0] : SSet.{0}) ⟶ Y)
    (h : toPt0 (𝟙_ SSet.{0}) ≫ f = toPt0 (𝟙_ SSet.{0}) ≫ g) : f = g := by
  calc f = (toUnitSSet (Δ[0] : SSet.{0}) ≫ toPt0 (𝟙_ SSet.{0})) ≫ f := by
          rw [toUnit_pt0_comp, Category.id_comp]
    _ = toUnitSSet (Δ[0] : SSet.{0}) ≫ (toPt0 (𝟙_ SSet.{0}) ≫ f) := Category.assoc _ _ _
    _ = toUnitSSet (Δ[0] : SSet.{0}) ≫ (toPt0 (𝟙_ SSet.{0}) ≫ g) := by rw [h]
    _ = (toUnitSSet (Δ[0] : SSet.{0}) ≫ toPt0 (𝟙_ SSet.{0})) ≫ g := (Category.assoc _ _ _).symm
    _ = g := by rw [toUnit_pt0_comp, Category.id_comp]

-- General localization pushout along `[1]_{Δ^0} → WalkIso` for `{0, 1}`-initial `C`

def col01 {C : Type} [DecidableEq C] (c0 c1 : C) (x : C) : C :=
  if x = c1 then c0 else x

structure LocObj (C : Type) [DecidableEq C] (c0 c1 : C) where
  as : C

lemma LocObj.ext {C : Type} [DecidableEq C] {c0 c1 : C} {x y : LocObj C c0 c1}
    (h : x.as = y.as) : x = y := by
  cases x; cases y; congr

instance {C : Type} [Category.{0} C] [DecidableEq C] (c0 c1 : C) :
    Category.{0} (LocObj C c0 c1) where
  Hom x y := col01 c0 c1 x.as ⟶ col01 c0 c1 y.as
  id x := 𝟙 (col01 c0 c1 x.as)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

instance {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C] (c0 c1 : C) :
    SimplicialCategory (LocObj C c0 c1) where
  Hom x y := col01 c0 c1 x.as ⟶[SSet.{0}] col01 c0 c1 y.as
  id x := eId SSet.{0} (col01 c0 c1 x.as)
  comp x y z := eComp SSet.{0} (col01 c0 c1 x.as) (col01 c0 c1 y.as) (col01 c0 c1 z.as)
  id_comp x y := EnrichedCategory.id_comp (col01 c0 c1 x.as) (col01 c0 c1 y.as)
  comp_id x y := EnrichedCategory.comp_id (col01 c0 c1 x.as) (col01 c0 c1 y.as)
  assoc w x y z := EnrichedCategory.assoc (col01 c0 c1 w.as) (col01 c0 c1 x.as)
    (col01 c0 c1 y.as) (col01 c0 c1 z.as)
  homEquiv {x y} := EnrichedOrdinaryCategory.homEquiv (V := SSet.{0}) (C := C)
    (X := col01 c0 c1 x.as) (Y := col01 c0 c1 y.as)
  homEquiv_id x := EnrichedOrdinaryCategory.homEquiv_id (V := SSet.{0}) (C := C) (col01 c0 c1 x.as)
  homEquiv_comp f g := EnrichedOrdinaryCategory.homEquiv_comp (V := SSet.{0}) (C := C) f g

def cdelta1Arrow : SimplicialThickening.mk (ULift.up (0 : Fin 2)) ⟶
    SimplicialThickening.mk (ULift.up (1 : Fin 2)) :=
  ({ I := Set.univ
     left := trivial
     right := trivial
     left_le := fun _ _ => Fin.zero_le _
     le_right := fun _ _ => Fin.le_last _ } :
    SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)))

structure LocData (C : Type) [Category.{0} C] [SimplicialCategory C] [DecidableEq C] where
  eC : EnrichedFunctor SSet.{0} (CDelta 1) C
  c0 : C
  c1 : C
  hc01 : c0 ≠ c1
  he0 : eC.obj (SimplicialThickening.mk (ULift.up 0)) = c0
  he1 : eC.obj (SimplicialThickening.mk (ULift.up 1)) = c1
  f01 : c0 ⟶ c1
  hf01 : enrichedMapHom eC cdelta1Arrow = eqToHom he0 ≫ f01 ≫ eqToHom he1.symm
  h00 : ∀ m, Subsingleton ((c0 ⟶[SSet.{0}] c0).obj m)
  h01 : ∀ m, Subsingleton ((c0 ⟶[SSet.{0}] c1).obj m)
  h11 : ∀ m, Subsingleton ((c1 ⟶[SSet.{0}] c1).obj m)
  hEmpty0 : ∀ x : C, x ≠ c0 → ∀ m, IsEmpty ((x ⟶[SSet.{0}] c0).obj m)
  hEmpty1 : ∀ x : C, x ≠ c0 → x ≠ c1 → ∀ m, IsEmpty ((x ⟶[SSet.{0}] c1).obj m)

lemma LocData.col_ne_c1 {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) (x : C) : col01 D.c0 D.c1 x ≠ D.c1 := by
  dsimp only [col01]
  split_ifs with h
  · exact D.hc01
  · exact h

lemma LocData.col_c0 {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) : col01 D.c0 D.c1 D.c0 = D.c0 := by
  simp [col01, D.hc01]

lemma LocData.col_c1 {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) : col01 D.c0 D.c1 D.c1 = D.c0 := by
  simp [col01]

lemma LocData.col_of_ne {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) {x : C} (hx : x ≠ D.c1) : col01 D.c0 D.c1 x = x := by
  simp [col01, hx]

lemma LocData.col_idem {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) (x : C) : col01 D.c0 D.c1 (col01 D.c0 D.c1 x) = col01 D.c0 D.c1 x :=
  D.col_of_ne (D.col_ne_c1 x)

lemma LocData.subsingleton_col0 {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) {x y : C} (hx : col01 D.c0 D.c1 x = D.c0) (hy : col01 D.c0 D.c1 y = D.c0) :
    ∀ m, Subsingleton ((col01 D.c0 D.c1 x ⟶[SSet.{0}] col01 D.c0 D.c1 y).obj m) := by
  rw [hx, hy]; exact D.h00

def locInlMap {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) (x y : C) :
    (x ⟶[SSet.{0}] y) ⟶ (col01 D.c0 D.c1 x ⟶[SSet.{0}] col01 D.c0 D.c1 y) :=
  if hy : y = D.c1 then
    if hx : x = D.c0 ∨ x = D.c1 then
      toUnitSSet (x ⟶[SSet.{0}] y) ≫ eId SSet.{0} D.c0 ≫
        sHomCast (by rcases hx with rfl | rfl <;> simp [col01, D.hc01]) (by simp [col01, hy])
    else
      emptySSetHom (D.hEmpty1 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) |> fun hE =>
        by subst hy; exact hE)
  else
    if hx : x = D.c1 then
      sHomCast (by rw [hx]) rfl ≫ eHomWhiskerRight SSet.{0} D.f01 y ≫
        sHomCast (by simp [col01, hx]) (by simp [col01, hy])
    else
      sHomCast (by simp [col01, hx]) (by simp [col01, hy])

lemma locInlMap_ne_ne {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) {x y : C} (hx : x ≠ D.c1) (hy : y ≠ D.c1) :
    locInlMap D x y = sHomCast (D.col_of_ne hx).symm (D.col_of_ne hy).symm := by
  simp [locInlMap, hx, hy]

lemma locInlMap_c1_ne {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) {y : C} (hy : y ≠ D.c1) :
    locInlMap D D.c1 y =
      eHomWhiskerRight SSet.{0} D.f01 y ≫ sHomCast D.col_c1.symm (D.col_of_ne hy).symm := by
  simp [locInlMap, hy, sHomCast_rfl]

lemma locInlMap_c0_c1 {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) :
    locInlMap D D.c0 D.c1 =
      toUnitSSet (D.c0 ⟶[SSet.{0}] D.c1) ≫ eId SSet.{0} D.c0 ≫
        sHomCast D.col_c0.symm D.col_c1.symm := by
  simp [locInlMap]

lemma locInlMap_c1_c1 {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) :
    locInlMap D D.c1 D.c1 =
      toUnitSSet (D.c1 ⟶[SSet.{0}] D.c1) ≫ eId SSet.{0} D.c0 ≫
        sHomCast D.col_c1.symm D.col_c1.symm := by
  simp [locInlMap]

def locInl {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) : EnrichedFunctor SSet.{0} C (LocObj C D.c0 D.c1) where
  obj x := ⟨x⟩
  map x y := locInlMap D x y
  map_id x := by
    by_cases hx : x = D.c1
    · subst hx
      exact sHom_subsingleton_ext (D.subsingleton_col0 D.col_c1 D.col_c1) _ _
    · rw [locInlMap_ne_ne D hx hx]
      exact sHomCast_eId (D.col_of_ne hx).symm
  map_comp x y z := by
    by_cases hz : z = D.c1
    · subst hz
      by_cases hx : x = D.c0 ∨ x = D.c1
      · have hcolx : col01 D.c0 D.c1 x = D.c0 := by
          rcases hx with rfl | rfl; exact D.col_c0; exact D.col_c1
        exact sHom_subsingleton_ext (D.subsingleton_col0 hcolx D.col_c1) _ _
      · have hx0 : x ≠ D.c0 := fun h => hx (Or.inl h)
        have hx1 : x ≠ D.c1 := fun h => hx (Or.inr h)
        refine sHom_isEmpty_ext (fun m => ⟨fun p => ?_⟩) _ _
        by_cases hy0 : y = D.c0
        · subst hy0; exact (D.hEmpty0 x hx0 m).false p.1
        · by_cases hy1 : y = D.c1
          · subst hy1; exact (D.hEmpty1 x hx0 hx1 m).false p.1
          · exact (D.hEmpty1 y hy0 hy1 m).false p.2
    · by_cases hy : y = D.c1
      · subst hy
        by_cases hx0 : x = D.c0
        · subst hx0
          rw [locInlMap_ne_ne D D.hc01 hz, locInlMap_c0_c1 D, locInlMap_c1_ne D hz]
          have hsub : toUnitSSet (D.c0 ⟶[SSet.{0}] D.c1) ≫ eHomEquiv SSet.{0} D.f01 =
              𝟙 (D.c0 ⟶[SSet.{0}] D.c1) := sHom_subsingleton_ext D.h01 _ _
          have heid : eId SSet.{0} D.c0 ▷ (D.c0 ⟶[SSet.{0}] z) ≫ eComp SSet.{0} D.c0 D.c0 z =
              (λ_ (D.c0 ⟶[SSet.{0}] z)).hom := by
            have h := e_id_comp SSet.{0} D.c0 z
            calc eId SSet.{0} D.c0 ▷ (D.c0 ⟶[SSet.{0}] z) ≫ eComp SSet.{0} D.c0 D.c0 z
                = (λ_ _).hom ≫ (λ_ _).inv ≫ eId SSet.{0} D.c0 ▷ _ ≫ eComp SSet.{0} D.c0 D.c0 z := by
                    rw [Iso.hom_inv_id_assoc]
              _ = (λ_ _).hom ≫ 𝟙 _ := by rw [h]
              _ = (λ_ _).hom := Category.comp_id _
          calc eComp SSet.{0} D.c0 D.c1 z ≫ sHomCast D.col_c0.symm (D.col_of_ne hz).symm
              = (𝟙 _ ▷ _) ≫ eComp SSet.{0} D.c0 D.c1 z ≫
                  sHomCast D.col_c0.symm (D.col_of_ne hz).symm := by simp
            _ = ((toUnitSSet _ ≫ eHomEquiv SSet.{0} D.f01) ▷ _) ≫ eComp SSet.{0} D.c0 D.c1 z ≫
                  sHomCast D.col_c0.symm (D.col_of_ne hz).symm := by rw [hsub]
            _ = (toUnitSSet _ ▷ _) ≫ (λ_ _).hom ≫
                  ((λ_ _).inv ≫ eHomEquiv SSet.{0} D.f01 ▷ _ ≫ eComp SSet.{0} D.c0 D.c1 z) ≫
                  sHomCast D.col_c0.symm (D.col_of_ne hz).symm := by
                  simp [MonoidalCategory.comp_whiskerRight]
            _ = (toUnitSSet _ ▷ _) ≫ (λ_ _).hom ≫ eHomWhiskerRight SSet.{0} D.f01 z ≫
                  sHomCast D.col_c0.symm (D.col_of_ne hz).symm := rfl
            _ = (toUnitSSet _ ⊗ₘ eHomWhiskerRight SSet.{0} D.f01 z) ≫ (λ_ _).hom ≫
                  sHomCast D.col_c0.symm (D.col_of_ne hz).symm := by
                  rw [MonoidalCategory.tensorHom_def, Category.assoc,
                    MonoidalCategory.leftUnitor_naturality_assoc]
            _ = (toUnitSSet _ ⊗ₘ eHomWhiskerRight SSet.{0} D.f01 z) ≫
                  (eId SSet.{0} D.c0 ▷ _ ≫ eComp SSet.{0} D.c0 D.c0 z) ≫
                  sHomCast D.col_c0.symm (D.col_of_ne hz).symm := by rw [heid]
            _ = ((toUnitSSet _ ≫ eId SSet.{0} D.c0) ⊗ₘ eHomWhiskerRight SSet.{0} D.f01 z) ≫
                  eComp SSet.{0} D.c0 D.c0 z ≫ sHomCast D.col_c0.symm (D.col_of_ne hz).symm := by
                  rw [← MonoidalCategory.tensorHom_id, Category.assoc,
                    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
            _ = ((toUnitSSet _ ≫ eId SSet.{0} D.c0 ≫ sHomCast D.col_c0.symm D.col_c1.symm) ⊗ₘ
                  (eHomWhiskerRight SSet.{0} D.f01 z ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm)) ≫
                  eComp SSet.{0} (col01 D.c0 D.c1 D.c0) (col01 D.c0 D.c1 D.c1)
                    (col01 D.c0 D.c1 z) := by
                  rw [← sHomCast_eComp D.col_c0.symm D.col_c1.symm (D.col_of_ne hz).symm,
                    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc]
        · by_cases hx1 : x = D.c1
          · subst hx1
            rw [locInlMap_c1_ne D hz, locInlMap_c1_c1 D]
            have hsub : eHomWhiskerRight SSet.{0} D.f01 D.c1 =
                toUnitSSet (D.c1 ⟶[SSet.{0}] D.c1) ≫ eHomEquiv SSet.{0} D.f01 :=
              sHom_subsingleton_ext D.h01 _ _
            have heid : eId SSet.{0} D.c0 ▷ (D.c0 ⟶[SSet.{0}] z) ≫ eComp SSet.{0} D.c0 D.c0 z =
                (λ_ (D.c0 ⟶[SSet.{0}] z)).hom := by
              have h := e_id_comp SSet.{0} D.c0 z
              calc eId SSet.{0} D.c0 ▷ (D.c0 ⟶[SSet.{0}] z) ≫ eComp SSet.{0} D.c0 D.c0 z
                  = (λ_ _).hom ≫ (λ_ _).inv ≫ eId SSet.{0} D.c0 ▷ _ ≫
                      eComp SSet.{0} D.c0 D.c0 z := by
                      rw [Iso.hom_inv_id_assoc]
                _ = (λ_ _).hom ≫ 𝟙 _ := by rw [h]
                _ = (λ_ _).hom := Category.comp_id _
            calc eComp SSet.{0} D.c1 D.c1 z ≫ eHomWhiskerRight SSet.{0} D.f01 z ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm
                = (eComp SSet.{0} D.c1 D.c1 z ≫ eHomWhiskerRight SSet.{0} D.f01 z) ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm := (Category.assoc _ _ _).symm
              _ = (eHomWhiskerRight SSet.{0} D.f01 D.c1 ▷ _) ≫ eComp SSet.{0} D.c0 D.c1 z ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by
                    rw [eComp_eHomWhiskerRight, Category.assoc]
              _ = ((toUnitSSet _ ≫ eHomEquiv SSet.{0} D.f01) ▷ _) ≫ eComp SSet.{0} D.c0 D.c1 z ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by rw [hsub]
              _ = (toUnitSSet _ ▷ _) ≫ (λ_ _).hom ≫ eHomWhiskerRight SSet.{0} D.f01 z ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by
                    simp [eHomWhiskerRight, MonoidalCategory.comp_whiskerRight]
              _ = (toUnitSSet _ ⊗ₘ eHomWhiskerRight SSet.{0} D.f01 z) ≫ (λ_ _).hom ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by
                    rw [MonoidalCategory.tensorHom_def, Category.assoc,
                      MonoidalCategory.leftUnitor_naturality_assoc]
              _ = (toUnitSSet _ ⊗ₘ eHomWhiskerRight SSet.{0} D.f01 z) ≫
                    (eId SSet.{0} D.c0 ▷ _ ≫ eComp SSet.{0} D.c0 D.c0 z) ≫
                    sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by rw [heid]
              _ = ((toUnitSSet _ ≫ eId SSet.{0} D.c0) ⊗ₘ eHomWhiskerRight SSet.{0} D.f01 z) ≫
                    eComp SSet.{0} D.c0 D.c0 z ≫ sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by
                    rw [← MonoidalCategory.tensorHom_id, Category.assoc,
                      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
              _ = ((toUnitSSet _ ≫ eId SSet.{0} D.c0 ≫ sHomCast D.col_c1.symm D.col_c1.symm) ⊗ₘ
                    (eHomWhiskerRight SSet.{0} D.f01 z ≫
                      sHomCast D.col_c1.symm (D.col_of_ne hz).symm)) ≫
                    eComp SSet.{0} (col01 D.c0 D.c1 D.c1) (col01 D.c0 D.c1 D.c1)
                      (col01 D.c0 D.c1 z) := by
                    rw [← sHomCast_eComp D.col_c1.symm D.col_c1.symm (D.col_of_ne hz).symm,
                      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc]
          · refine sHom_isEmpty_ext (fun m =>
              ⟨fun (p : ((x ⟶[SSet.{0}] D.c1) ⊗ (D.c1 ⟶[SSet.{0}] z)).obj m) =>
                (D.hEmpty1 x hx0 hx1 m).false p.1⟩) _ _
      · by_cases hx : x = D.c1
        · subst hx
          rw [locInlMap_c1_ne D hz, locInlMap_c1_ne D hy, locInlMap_ne_ne D hy hz]
          calc eComp SSet.{0} D.c1 y z ≫ eHomWhiskerRight SSet.{0} D.f01 z ≫
                  sHomCast D.col_c1.symm (D.col_of_ne hz).symm
              = (eComp SSet.{0} D.c1 y z ≫ eHomWhiskerRight SSet.{0} D.f01 z) ≫
                  sHomCast D.col_c1.symm (D.col_of_ne hz).symm := (Category.assoc _ _ _).symm
            _ = (eHomWhiskerRight SSet.{0} D.f01 y ▷ _) ≫ eComp SSet.{0} D.c0 y z ≫
                  sHomCast D.col_c1.symm (D.col_of_ne hz).symm := by
                  rw [eComp_eHomWhiskerRight, Category.assoc]
            _ = (eHomWhiskerRight SSet.{0} D.f01 y ⊗ₘ 𝟙 _) ≫
                  (sHomCast D.col_c1.symm (D.col_of_ne hy).symm ⊗ₘ
                    sHomCast (D.col_of_ne hy).symm (D.col_of_ne hz).symm) ≫
                  eComp SSet.{0} (col01 D.c0 D.c1 D.c1) (col01 D.c0 D.c1 y)
                    (col01 D.c0 D.c1 z) := by
                  rw [← sHomCast_eComp, ← MonoidalCategory.tensorHom_id]
            _ = _ := by
                  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]; rfl
        · rw [locInlMap_ne_ne D hx hz, locInlMap_ne_ne D hx hy, locInlMap_ne_ne D hy hz]
          exact (sHomCast_eComp (D.col_of_ne hx).symm (D.col_of_ne hy).symm
            (D.col_of_ne hz).symm).symm

def locInrObj {C : Type} [DecidableEq C] (c0 c1 : C) (a : WalkIso) : LocObj C c0 c1 :=
  match a with
  | .obj0 => ⟨c0⟩
  | .obj1 => ⟨c1⟩

lemma LocData.col_locInrObj {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) (a : WalkIso) : col01 D.c0 D.c1 (locInrObj D.c0 D.c1 a).as = D.c0 := by
  cases a
  · exact D.col_c0
  · exact D.col_c1

def locInr {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) : EnrichedFunctor SSet.{0} WalkIso (LocObj C D.c0 D.c1) where
  obj := locInrObj D.c0 D.c1
  map a b := toUnitSSet (Δ[0] : SSet.{0}) ≫ eId SSet.{0} D.c0 ≫
    sHomCast (D.col_locInrObj a).symm (D.col_locInrObj b).symm
  map_id a :=
    sHom_subsingleton_ext (D.subsingleton_col0 (D.col_locInrObj a) (D.col_locInrObj a)) _ _
  map_comp a _ c :=
    sHom_subsingleton_ext (D.subsingleton_col0 (D.col_locInrObj a) (D.col_locInrObj c)) _ _

lemma isSimplicialPushout_locObj {C : Type} [Category.{0} C] [SimplicialCategory C] [DecidableEq C]
    (D : LocData C) :
    IsSimplicialPushout D.eC arrowToIso (locInl D) (locInr D) := by
  refine ⟨?_, ?_⟩
  · -- Commutativity of pushout square
    have hobj : ∀ x : CDelta 1,
        (D.eC.comp SSet.{0} (locInl D)).obj x = (arrowToIso.comp SSet.{0} (locInr D)).obj x := by
      intro x
      rcases x with ⟨⟨i⟩⟩
      fin_cases i
      · apply LocObj.ext; exact D.he0
      · apply LocObj.ext; exact D.he1
    refine EnrichedFunctor.ext SSet.{0} hobj fun x y => ?_
    exact sHom_subsingleton_ext (D.subsingleton_col0 (D.col_locInrObj _) (D.col_locInrObj _)) _ _
  · -- Universal property
    intro E _ _ u v huv
    have hu0 : u.obj D.c0 = v.obj .obj0 := by
      have h := congrArg (fun F => F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 2)))) huv
      change u.obj (D.eC.obj (SimplicialThickening.mk (ULift.up (0 : Fin 2)))) = v.obj .obj0 at h
      rw [← D.he0]; exact h
    have hu1 : u.obj D.c1 = v.obj .obj1 := by
      have h := congrArg (fun F => F.obj (SimplicialThickening.mk (ULift.up (1 : Fin 2)))) huv
      change u.obj (D.eC.obj (SimplicialThickening.mk (ULift.up (1 : Fin 2)))) = v.obj .obj1 at h
      rw [← D.he1]; exact h
    have hf01_eq : enrichedMapHom u D.f01 =
        eqToHom hu0 ≫ enrichedMapHom v (PUnit.unit : WalkIso.obj0 ⟶ WalkIso.obj1) ≫
          eqToHom hu1.symm := by
      have h1 := enrichedMapHom_congr huv cdelta1Arrow
      rw [enrichedMapHom_functor_comp, enrichedMapHom_functor_comp] at h1
      have ha : enrichedMapHom arrowToIso cdelta1Arrow =
          (PUnit.unit : WalkIso.obj0 ⟶ WalkIso.obj1) := rfl
      rw [D.hf01, ha, enrichedMapHom_comp, enrichedMapHom_comp] at h1
      rw [enrichedMapHom_eqToHom u D.he0, enrichedMapHom_eqToHom u D.he1.symm] at h1
      have h2 := congrArg (fun k => eqToHom (congrArg u.obj D.he0.symm) ≫ k ≫
        eqToHom hu1.symm) h1
      change eqToHom (congrArg u.obj D.he0.symm) ≫
          ((eqToHom (congrArg u.obj D.he0) ≫ enrichedMapHom u D.f01 ≫
            eqToHom (congrArg u.obj D.he1.symm)) ≫ eqToHom _) ≫ eqToHom hu1.symm =
        eqToHom (congrArg u.obj D.he0.symm) ≫
          (eqToHom _ ≫ enrichedMapHom v (PUnit.unit : WalkIso.obj0 ⟶ WalkIso.obj1)) ≫
          eqToHom hu1.symm at h2
      have hclean : ∀ {e₁ e₂ e₃ e₄ e₅ e₆ : E}
          (p1 : e₁ = e₂) (p2 : e₂ = e₁) (p3 : e₃ = e₄) (p4 : e₄ = e₅) (p5 : e₅ = e₃)
          (q2 : e₂ = e₆) (f : e₁ ⟶ e₃) (g : e₆ ⟶ e₅),
          eqToHom p1 ≫ eqToHom p2 ≫ f ≫ eqToHom p3 ≫ eqToHom p4 ≫ eqToHom p5 =
            eqToHom p1 ≫ eqToHom q2 ≫ g ≫ eqToHom p5 →
          f = eqToHom (p1.trans q2) ≫ g ≫ eqToHom p5 := by
        intro _ _ _ _ _ _ p1 p2 p3 p4 p5 q2 f g h
        subst p1; subst p3; subst p4; subst q2
        simpa using h
      simp only [Category.assoc] at h2
      exact hclean (congrArg u.obj D.he0.symm) (congrArg u.obj D.he0)
        (congrArg u.obj D.he1.symm) _ hu1.symm _ _ _ h2
    let gE : u.obj D.c1 ⟶ u.obj D.c0 :=
      eqToHom hu1 ≫ enrichedMapHom v (PUnit.unit : WalkIso.obj1 ⟶ WalkIso.obj0) ≫ eqToHom hu0.symm
    let iso10 : u.obj D.c1 ≅ u.obj D.c0 :=
      { hom := gE
        inv := enrichedMapHom u D.f01
        hom_inv_id := by
          rw [hf01_eq]
          dsimp only [gE]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (enrichedMapHom v _), ← enrichedMapHom_comp]
          change eqToHom hu1 ≫ enrichedMapHom v (𝟙 WalkIso.obj1) ≫ eqToHom hu1.symm = 𝟙 _
          rw [enrichedMapHom_id]
          simp
        inv_hom_id := by
          rw [hf01_eq]
          dsimp only [gE]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (enrichedMapHom v _), ← enrichedMapHom_comp]
          change eqToHom hu0 ≫ enrichedMapHom v (𝟙 WalkIso.obj0) ≫ eqToHom hu0.symm = 𝟙 _
          rw [enrichedMapHom_id]
          simp }
    let α (x : C) : u.obj x ≅ u.obj (col01 D.c0 D.c1 x) :=
      if hx : x = D.c1 then
        eqToIso (congrArg u.obj hx) ≪≫ iso10 ≪≫ eqToIso (congrArg u.obj (by simp [col01, hx]))
      else
        eqToIso (congrArg u.obj (D.col_of_ne hx).symm)
    have hα_c1 : α D.c1 = iso10 ≪≫ eqToIso (congrArg u.obj D.col_c1.symm) := by
      simp [α]
    have hα_ne : ∀ {x : C} (hx : x ≠ D.c1),
        α x = eqToIso (congrArg u.obj (D.col_of_ne hx).symm) := by
      intro x hx; simp [α, hx]
    let h : EnrichedFunctor SSet.{0} (LocObj C D.c0 D.c1) E :=
      { obj := fun x => u.obj x.as
        map := fun x y =>
          u.map (col01 D.c0 D.c1 x.as) (col01 D.c0 D.c1 y.as) ≫
            eHomWhiskerRight SSet.{0} (α x.as).hom (u.obj (col01 D.c0 D.c1 y.as)) ≫
            eHomWhiskerLeft SSet.{0} (u.obj x.as) (α y.as).inv
        map_id := fun x => by
          change eId SSet.{0} (col01 D.c0 D.c1 x.as) ≫ _ = eId SSet.{0} (u.obj x.as)
          rw [← Category.assoc, u.map_id, ← eHomEquiv_id, ← Category.assoc,
            eHomEquiv_whiskerRight, eHomEquiv_whiskerLeft, Category.comp_id,
            Iso.hom_inv_id, eHomEquiv_id]
        map_comp := fun x y z => by
          change eComp SSet.{0} (col01 D.c0 D.c1 x.as) (col01 D.c0 D.c1 y.as)
              (col01 D.c0 D.c1 z.as) ≫ _ = _
          have hmid :
              (eHomWhiskerRight SSet.{0} (α x.as).hom (u.obj (col01 D.c0 D.c1 y.as)) ▷ _) ≫
              (_ ◁ eHomWhiskerLeft SSet.{0} (u.obj (col01 D.c0 D.c1 y.as)) (α z.as).inv) ≫
              (eHomWhiskerLeft SSet.{0} (u.obj x.as) (α y.as).inv ▷ _) ≫
              (_ ◁ eHomWhiskerRight SSet.{0} (α y.as).hom (u.obj z.as)) =
              (eHomWhiskerRight SSet.{0} (α x.as).hom _ ≫
                eHomWhiskerLeft SSet.{0} (u.obj x.as) (α y.as).inv) ⊗ₘ
              (eHomWhiskerRight SSet.{0} (α y.as).hom _ ≫
                eHomWhiskerLeft SSet.{0} (u.obj y.as) (α z.as).inv) := by
            rw [MonoidalCategory.whisker_exchange_assoc,
              ← MonoidalCategory.whiskerLeft_comp,
              eHom_whisker_exchange,
              ← MonoidalCategory.comp_whiskerRight_assoc,
              ← MonoidalCategory.tensorHom_def]
          calc eComp SSet.{0} (col01 D.c0 D.c1 x.as) (col01 D.c0 D.c1 y.as) (col01 D.c0 D.c1 z.as) ≫
                u.map _ _ ≫
                eHomWhiskerRight SSet.{0} (α x.as).hom _ ≫
                eHomWhiskerLeft SSet.{0} (u.obj x.as) (α z.as).inv
              = (u.map _ _ ⊗ₘ u.map _ _) ≫
                  (eComp SSet.{0} _ _ _ ≫ eHomWhiskerRight SSet.{0} (α x.as).hom _) ≫
                  eHomWhiskerLeft SSet.{0} (u.obj x.as) (α z.as).inv := by
                  rw [← Category.assoc, u.map_comp, Category.assoc, Category.assoc]
            _ = (u.map _ _ ⊗ₘ u.map _ _) ≫
                  eHomWhiskerRight SSet.{0} (α x.as).hom _ ▷ _ ≫
                  (eComp SSet.{0} _ _ _ ≫ eHomWhiskerLeft SSet.{0} (u.obj x.as) (α z.as).inv) := by
                  rw [eComp_eHomWhiskerRight, Category.assoc]
            _ = (u.map _ _ ⊗ₘ u.map _ _) ≫
                  ((eHomWhiskerRight SSet.{0} (α x.as).hom _ ▷ _) ≫
                    (_ ◁ eHomWhiskerLeft SSet.{0} _ (α z.as).inv) ≫
                    (eHomWhiskerLeft SSet.{0} (u.obj x.as) (α y.as).inv ▷ _) ≫
                    (_ ◁ eHomWhiskerRight SSet.{0} (α y.as).hom (u.obj z.as))) ≫
                  eComp SSet.{0} (u.obj x.as) (u.obj y.as) (u.obj z.as) := by
                  rw [eComp_eHomWhiskerLeft, ← eHom_whisker_cancel_inv SSet.{0} (α y.as)]
                  simp only [Category.assoc]
            _ = ((u.map _ _ ≫ eHomWhiskerRight SSet.{0} (α x.as).hom _ ≫
                    eHomWhiskerLeft SSet.{0} (u.obj x.as) (α y.as).inv) ⊗ₘ
                  (u.map _ _ ≫ eHomWhiskerRight SSet.{0} (α y.as).hom _ ≫
                    eHomWhiskerLeft SSet.{0} (u.obj y.as) (α z.as).inv)) ≫
                  eComp SSet.{0} (u.obj x.as) (u.obj y.as) (u.obj z.as) := by
                  rw [hmid, MonoidalCategory.tensorHom_comp_tensorHom_assoc] }
    have h_inl : (locInl D).comp SSet.{0} h = u := by
      refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun x y => ?_
      change locInlMap D x y ≫ h.map ⟨x⟩ ⟨y⟩ = u.map x y
      by_cases hy : y = D.c1
      · subst hy
        by_cases hx0 : x = D.c0
        · subst hx0
          rw [locInlMap_c0_c1 D]
          dsimp only [h]
          rw [hα_ne D.hc01, hα_c1]
          have hsub : toUnitSSet (D.c0 ⟶[SSet.{0}] D.c1) ≫ eHomEquiv SSet.{0} D.f01 =
              𝟙 (D.c0 ⟶[SSet.{0}] D.c1) := sHom_subsingleton_ext D.h01 _ _
          have h1 : eId SSet.{0} D.c0 ≫ sHomCast D.col_c0.symm D.col_c1.symm ≫
              u.map (col01 D.c0 D.c1 D.c0) (col01 D.c0 D.c1 D.c1) =
              eId SSet.{0} (u.obj D.c0) ≫
                sHomCast (congrArg u.obj D.col_c0.symm) (congrArg u.obj D.col_c1.symm) := by
            have hc : ∀ {a b : C} (ha : D.c0 = a) (hb : D.c0 = b),
                eId SSet.{0} D.c0 ≫ sHomCast ha hb ≫ u.map a b =
                eId SSet.{0} (u.obj D.c0) ≫ sHomCast (congrArg u.obj ha) (congrArg u.obj hb) := by
              intro a b ha hb; subst ha; subst hb; simp [sHomCast, u.map_id]
            exact hc D.col_c0.symm D.col_c1.symm
          have h2 : sHomCast (congrArg u.obj D.col_c0.symm) (congrArg u.obj D.col_c1.symm) ≫
              eHomWhiskerRight SSet.{0} (eqToIso (congrArg u.obj D.col_c0.symm)).hom _ ≫
              eHomWhiskerLeft SSet.{0} (u.obj D.c0)
                (iso10 ≪≫ eqToIso (congrArg u.obj D.col_c1.symm)).inv =
              eHomWhiskerLeft SSet.{0} (u.obj D.c0) iso10.inv := by
            have hc : ∀ {a b : E} (ha : u.obj D.c0 = a) (hb : u.obj D.c0 = b),
                sHomCast ha hb ≫
                eHomWhiskerRight SSet.{0} (eqToIso ha).hom b ≫
                eHomWhiskerLeft SSet.{0} (u.obj D.c0) (iso10 ≪≫ eqToIso hb).inv =
                eHomWhiskerLeft SSet.{0} (u.obj D.c0) iso10.inv := by
              intro a b ha hb; subst ha; subst hb; simp [sHomCast]
            exact hc _ _
          rw [Category.assoc, Category.assoc, ← Category.assoc (sHomCast _ _),
            ← Category.assoc (eId SSet.{0} D.c0), h1, Category.assoc (eId SSet.{0} (u.obj D.c0)),
            h2, ← eHomEquiv_id, eHomEquiv_whiskerLeft, Category.id_comp]
          change toUnitSSet _ ≫ eHomEquiv SSet.{0} (enrichedMapHom u D.f01) = u.map D.c0 D.c1
          rw [eHomEquiv_enrichedMapHom, ← Category.assoc, hsub, Category.id_comp]
        · by_cases hx1 : x = D.c1
          · subst hx1
            rw [locInlMap_c1_c1 D]
            dsimp only [h]
            rw [hα_c1]
            have hsub : toUnitSSet (D.c1 ⟶[SSet.{0}] D.c1) ≫ eId SSet.{0} D.c1 =
                𝟙 (D.c1 ⟶[SSet.{0}] D.c1) := sHom_subsingleton_ext D.h11 _ _
            have h1 : eId SSet.{0} D.c0 ≫ sHomCast D.col_c1.symm D.col_c1.symm ≫
                u.map (col01 D.c0 D.c1 D.c1) (col01 D.c0 D.c1 D.c1) =
                eId SSet.{0} (u.obj D.c0) ≫
                  sHomCast (congrArg u.obj D.col_c1.symm) (congrArg u.obj D.col_c1.symm) := by
              have hc : ∀ {a : C} (ha : D.c0 = a),
                  eId SSet.{0} D.c0 ≫ sHomCast ha ha ≫ u.map a a =
                  eId SSet.{0} (u.obj D.c0) ≫ sHomCast (congrArg u.obj ha) (congrArg u.obj ha) := by
                intro a ha; subst ha; simp [sHomCast, u.map_id]
              exact hc D.col_c1.symm
            have h2 : sHomCast (congrArg u.obj D.col_c1.symm) (congrArg u.obj D.col_c1.symm) ≫
                eHomWhiskerRight SSet.{0} (iso10 ≪≫ eqToIso (congrArg u.obj D.col_c1.symm)).hom _ ≫
                eHomWhiskerLeft SSet.{0} (u.obj D.c1)
                  (iso10 ≪≫ eqToIso (congrArg u.obj D.col_c1.symm)).inv =
                eHomWhiskerRight SSet.{0} iso10.hom (u.obj D.c0) ≫
                  eHomWhiskerLeft SSet.{0} (u.obj D.c1) iso10.inv := by
              have hc : ∀ {a : E} (ha : u.obj D.c0 = a),
                  sHomCast ha ha ≫
                  eHomWhiskerRight SSet.{0} (iso10 ≪≫ eqToIso ha).hom a ≫
                  eHomWhiskerLeft SSet.{0} (u.obj D.c1) (iso10 ≪≫ eqToIso ha).inv =
                  eHomWhiskerRight SSet.{0} iso10.hom (u.obj D.c0) ≫
                    eHomWhiskerLeft SSet.{0} (u.obj D.c1) iso10.inv := by
                intro a ha; subst ha; simp [sHomCast]
              exact hc _
            rw [Category.assoc, Category.assoc, ← Category.assoc (sHomCast _ _),
              ← Category.assoc (eId SSet.{0} D.c0), h1, Category.assoc (eId SSet.{0} (u.obj D.c0)),
              h2, ← eHomEquiv_id,
              ← Category.assoc (eHomEquiv SSet.{0} (𝟙 (u.obj D.c0))),
              eHomEquiv_whiskerRight, eHomEquiv_whiskerLeft,
              Category.comp_id, Iso.hom_inv_id, eHomEquiv_id, ← u.map_id, ← Category.assoc,
              hsub, Category.id_comp]
          · exact sHom_isEmpty_ext (D.hEmpty1 x hx0 hx1) _ _
      · by_cases hx : x = D.c1
        · subst hx
          rw [locInlMap_c1_ne D hy]
          dsimp only [h]
          rw [hα_c1, hα_ne hy]
          have h1 : sHomCast D.col_c1.symm (D.col_of_ne hy).symm ≫
              u.map (col01 D.c0 D.c1 D.c1) (col01 D.c0 D.c1 y) ≫
              eHomWhiskerRight SSet.{0} (iso10 ≪≫ eqToIso (congrArg u.obj D.col_c1.symm)).hom _ ≫
              eHomWhiskerLeft SSet.{0} (u.obj D.c1)
                (eqToIso (congrArg u.obj (D.col_of_ne hy).symm)).inv =
              u.map D.c0 y ≫ eHomWhiskerRight SSet.{0} iso10.hom (u.obj y) := by
            have hc : ∀ {a b : C} (ha : D.c0 = a) (hb : y = b),
                sHomCast ha hb ≫ u.map a b ≫
                eHomWhiskerRight SSet.{0} (iso10 ≪≫ eqToIso (congrArg u.obj ha)).hom (u.obj b) ≫
                eHomWhiskerLeft SSet.{0} (u.obj D.c1) (eqToIso (congrArg u.obj hb)).inv =
                u.map D.c0 y ≫ eHomWhiskerRight SSet.{0} iso10.hom (u.obj y) := by
              intro a b ha hb; subst ha; subst hb; simp [sHomCast]
            exact hc _ _
          rw [Category.assoc, h1, ← Category.assoc, eHomWhiskerRight_enrichedMapHom,
            Category.assoc, ← eHomWhiskerRight_comp]
          change u.map D.c1 y ≫ eHomWhiskerRight SSet.{0} (iso10.hom ≫ iso10.inv) (u.obj y) = _
          rw [Iso.hom_inv_id, eHomWhiskerRight_id, Category.comp_id]
        · rw [locInlMap_ne_ne D hx hy]
          dsimp only [h]
          rw [hα_ne hx, hα_ne hy]
          have hc : ∀ {a b : C} (ha : x = a) (hb : y = b),
              sHomCast ha hb ≫ u.map a b ≫
              eHomWhiskerRight SSet.{0} (eqToIso (congrArg u.obj ha)).hom (u.obj b) ≫
              eHomWhiskerLeft SSet.{0} (u.obj x) (eqToIso (congrArg u.obj hb)).inv =
              u.map x y := by
            intro a b ha hb; subst ha; subst hb; simp [sHomCast]
          exact hc _ _
    have h_inr : (locInr D).comp SSet.{0} h = v := by
      have hobj : ∀ a : WalkIso, ((locInr D).comp SSet.{0} h).obj a = v.obj a := by
        intro a; cases a; exact hu0; exact hu1
      refine EnrichedFunctor.ext SSet.{0} hobj fun a b => ?_
      apply hom_from_pt0_eq
      change toPt0 (𝟙_ SSet.{0}) ≫ ((locInr D).map a b ≫ h.map _ _) ≫
          sHomCast (hobj a) (hobj b) =
        toPt0 (𝟙_ SSet.{0}) ≫ v.map a b
      have hRHS : toPt0 (𝟙_ SSet.{0}) ≫ v.map a b =
          eHomEquiv SSet.{0} (enrichedMapHom v (PUnit.unit : a ⟶ b)) := by
        rw [eHomEquiv_enrichedMapHom]; rfl
      rw [hRHS]
      have hLHS : toPt0 (𝟙_ SSet.{0}) ≫ ((locInr D).map a b ≫ h.map _ _) ≫
          sHomCast (hobj a) (hobj b) =
          eHomEquiv SSet.{0}
            (eqToHom (hobj a).symm ≫ (α (locInrObj D.c0 D.c1 a).as).hom ≫
              eqToHom (by rw [D.col_locInrObj a, D.col_locInrObj b]) ≫
              (α (locInrObj D.c0 D.c1 b).as).inv ≫ eqToHom (hobj b)) := by
        have hstep : ∀ {c₁ c₂ : C} (hc1 : D.c0 = c₁) (hc2 : D.c0 = c₂)
            (k1 : u.obj (locInrObj D.c0 D.c1 a).as ⟶ u.obj c₁)
            (k2 : u.obj c₂ ⟶ u.obj (locInrObj D.c0 D.c1 b).as),
            eId SSet.{0} D.c0 ≫ sHomCast hc1 hc2 ≫ u.map c₁ c₂ ≫
              eHomWhiskerRight SSet.{0} k1 (u.obj c₂) ≫
              eHomWhiskerLeft SSet.{0} (u.obj (locInrObj D.c0 D.c1 a).as) k2 ≫
              sHomCast (show u.obj (locInrObj D.c0 D.c1 a).as = v.obj a from hobj a)
                (show u.obj (locInrObj D.c0 D.c1 b).as = v.obj b from hobj b) =
            eHomEquiv SSet.{0}
              (eqToHom (show u.obj (locInrObj D.c0 D.c1 a).as = v.obj a from hobj a).symm ≫
                k1 ≫ eqToHom (by rw [← hc1, ← hc2]) ≫ k2 ≫
                eqToHom (show u.obj (locInrObj D.c0 D.c1 b).as = v.obj b from hobj b)) := by
          intro c₁ c₂ hc1 hc2 k1 k2
          subst hc1; subst hc2
          have hcast : ∀ {e₁ e₂ e₁' e₂' : E} (he1 : e₁ = e₁') (he2 : e₂ = e₂') (m : e₁ ⟶ e₂),
              eHomEquiv SSet.{0} m ≫ sHomCast he1 he2 =
                eHomEquiv SSet.{0} (eqToHom he1.symm ≫ m ≫ eqToHom he2) := by
            intro e₁ e₂ e₁' e₂' he1 he2 m; subst he1; subst he2; simp [sHomCast]
          calc eId SSet.{0} D.c0 ≫ sHomCast rfl rfl ≫ u.map D.c0 D.c0 ≫
                eHomWhiskerRight SSet.{0} k1 (u.obj D.c0) ≫
                eHomWhiskerLeft SSet.{0} (u.obj (locInrObj D.c0 D.c1 a).as) k2 ≫
                sHomCast (show u.obj (locInrObj D.c0 D.c1 a).as = v.obj a from hobj a)
                  (show u.obj (locInrObj D.c0 D.c1 b).as = v.obj b from hobj b)
              = (eId SSet.{0} D.c0 ≫ u.map D.c0 D.c0) ≫
                  eHomWhiskerRight SSet.{0} k1 (u.obj D.c0) ≫
                  eHomWhiskerLeft SSet.{0} (u.obj (locInrObj D.c0 D.c1 a).as) k2 ≫
                  sHomCast (show u.obj (locInrObj D.c0 D.c1 a).as = v.obj a from hobj a)
                    (show u.obj (locInrObj D.c0 D.c1 b).as = v.obj b from hobj b) := by
                  simp [sHomCast_rfl, Category.assoc]
            _ = eHomEquiv SSet.{0} (k1 ≫ k2) ≫
                  sHomCast (show u.obj (locInrObj D.c0 D.c1 a).as = v.obj a from hobj a)
                    (show u.obj (locInrObj D.c0 D.c1 b).as = v.obj b from hobj b) := by
                  rw [u.map_id, ← eHomEquiv_id, ← Category.assoc, eHomEquiv_whiskerRight,
                    Category.comp_id, ← Category.assoc, eHomEquiv_whiskerLeft]
            _ = eHomEquiv SSet.{0}
                  (eqToHom (show u.obj (locInrObj D.c0 D.c1 a).as = v.obj a from hobj a).symm ≫
                    k1 ≫ eqToHom rfl ≫ k2 ≫
                    eqToHom (show u.obj (locInrObj D.c0 D.c1 b).as = v.obj b from hobj b)) := by
                  rw [hcast, eqToHom_refl, Category.id_comp, Category.assoc]
        dsimp only [locInr, h]
        simp only [Category.assoc]
        rw [← Category.assoc (toPt0 (𝟙_ SSet.{0})) (toUnitSSet _), pt0_toUnit_comp,
          Category.id_comp]
        exact hstep (D.col_locInrObj a).symm (D.col_locInrObj b).symm _ _
      rw [hLHS]
      congr 1
      cases a <;> cases b
      · dsimp only [locInrObj]
        rw [hα_ne D.hc01]
        change eqToHom hu0.symm ≫ eqToHom (congrArg u.obj (D.col_of_ne D.hc01).symm) ≫
          eqToHom rfl ≫ eqToHom (congrArg u.obj (D.col_of_ne D.hc01).symm).symm ≫ eqToHom hu0 =
          enrichedMapHom v (𝟙 WalkIso.obj0)
        rw [enrichedMapHom_id]
        have hc00 : ∀ {e₁ e₂ e₃ : E} (p1 : e₁ = e₂) (p2 : e₂ = e₃) (p3 : e₃ = e₃) (p4 : e₃ = e₂)
            (p5 : e₂ = e₁),
            eqToHom p1 ≫ eqToHom p2 ≫ eqToHom p3 ≫ eqToHom p4 ≫ eqToHom p5 = 𝟙 e₁ := by
          intro _ _ _ p1 p2 p3 p4 p5; subst p1; subst p2; simp
        exact hc00 _ _ _ _ _
      · dsimp only [locInrObj]
        rw [hα_ne D.hc01, hα_c1]
        have hc01 : ∀ {e₁ e₂ e₃ e₃' e₄ e₅ : E} (p1 : e₁ = e₂) (p2 : e₂ = e₃) (p3 : e₃ = e₃')
            (p4 : e₃' = e₂) (p5 : e₄ = e₅) (m : e₂ ⟶ e₄),
            eqToHom p1 ≫ eqToHom p2 ≫ eqToHom p3 ≫ (eqToHom p4 ≫ m) ≫ eqToHom p5 =
            eqToHom p1 ≫ m ≫ eqToHom p5 := by
          intro _ _ _ _ _ _ p1 p2 p3 p4 p5 m; subst p1; subst p2; subst p3; subst p5; simp
        change eqToHom hu0.symm ≫ eqToHom (congrArg u.obj (D.col_of_ne D.hc01).symm) ≫
          eqToHom (congrArg u.obj (D.col_c0.trans D.col_c1.symm)) ≫
          (eqToHom (congrArg u.obj D.col_c1) ≫ iso10.inv) ≫ eqToHom hu1 = _
        rw [hc01]
        change eqToHom hu0.symm ≫ enrichedMapHom u D.f01 ≫ eqToHom hu1 = _
        rw [hf01_eq]; simp
      · dsimp only [locInrObj]
        rw [hα_c1, hα_ne D.hc01]
        have hc10 : ∀ {e₁ e₂ e₃ e₄ e₄' e₅ : E} (p1 : e₁ = e₂) (p2 : e₃ = e₄) (p3 : e₄ = e₄')
            (p4 : e₄' = e₃) (p5 : e₃ = e₅) (m : e₂ ⟶ e₃),
            eqToHom p1 ≫ (m ≫ eqToHom p2) ≫ eqToHom p3 ≫ eqToHom p4 ≫ eqToHom p5 =
            eqToHom p1 ≫ m ≫ eqToHom p5 := by
          intro _ _ _ _ _ _ p1 p2 p3 p4 p5 m; subst p1; subst p2; subst p3; subst p5; simp
        change eqToHom hu1.symm ≫ (iso10.hom ≫ eqToHom (congrArg u.obj D.col_c1.symm)) ≫
          eqToHom (congrArg u.obj (D.col_c1.trans D.col_c0.symm)) ≫
          eqToHom (congrArg u.obj (D.col_of_ne D.hc01)) ≫ eqToHom hu0 = _
        rw [hc10]
        change eqToHom hu1.symm ≫ gE ≫ eqToHom hu0 = _
        dsimp only [gE]; simp
      · dsimp only [locInrObj]
        rw [hα_c1]
        have hc11 : ∀ {e₁ e₂ e₃ e₄ : E} (p1 : e₁ = e₂) (p2 : e₃ = e₄) (p3 : e₄ = e₄)
            (p4 : e₄ = e₃) (p5 : e₂ = e₁) (m₁ : e₂ ⟶ e₃) (m₂ : e₃ ⟶ e₂),
            eqToHom p1 ≫ (m₁ ≫ eqToHom p2) ≫ eqToHom p3 ≫ (eqToHom p4 ≫ m₂) ≫ eqToHom p5 =
            eqToHom p1 ≫ (m₁ ≫ m₂) ≫ eqToHom p5 := by
          intro _ _ _ _ p1 p2 p3 p4 p5 m₁ m₂; subst p1; subst p2; simp
        change eqToHom hu1.symm ≫ (iso10.hom ≫ eqToHom (congrArg u.obj D.col_c1.symm)) ≫
          eqToHom rfl ≫ (eqToHom (congrArg u.obj D.col_c1) ≫ iso10.inv) ≫ eqToHom hu1 =
          enrichedMapHom v (𝟙 WalkIso.obj1)
        rw [hc11, Iso.hom_inv_id, enrichedMapHom_id]; simp
    refine ⟨h, ⟨h_inl, h_inr⟩, ?_⟩
    -- Uniqueness of `h'`
    intro h' ⟨h'_inl, h'_inr⟩
    have hobj : ∀ x : LocObj C D.c0 D.c1, h'.obj x = h.obj x := fun x =>
      congrArg (fun F => F.obj x.as) h'_inl
    refine EnrichedFunctor.ext SSet.{0} hobj fun x y => ?_
    -- Canonical isomorphism `β x : x ≅ ⟨col01 D.c0 D.c1 x.as⟩` in `LocObj` with identity whiskers
    let β (w : LocObj C D.c0 D.c1) : w ≅ ⟨col01 D.c0 D.c1 w.as⟩ :=
      { hom := (eqToHom (D.col_idem w.as).symm :
          col01 D.c0 D.c1 w.as ⟶ col01 D.c0 D.c1 (col01 D.c0 D.c1 w.as))
        inv := (eqToHom (D.col_idem w.as) :
          col01 D.c0 D.c1 (col01 D.c0 D.c1 w.as) ⟶ col01 D.c0 D.c1 w.as)
        hom_inv_id := (eqToHom_trans (D.col_idem w.as).symm (D.col_idem w.as)).trans
          (eqToHom_refl (col01 D.c0 D.c1 w.as) _)
        inv_hom_id := (eqToHom_trans (D.col_idem w.as) (D.col_idem w.as).symm).trans
          (eqToHom_refl (col01 D.c0 D.c1 (col01 D.c0 D.c1 w.as)) _) }
    have hβ_whiskerR : ∀ (w z : LocObj C D.c0 D.c1),
        eHomWhiskerRight SSet.{0} (β w).hom z = sHomCast (D.col_idem w.as) rfl := by
      intro w z
      have hc : ∀ {a b : C} (hab : a = b),
          eHomWhiskerRight SSet.{0} (eqToHom hab.symm : b ⟶ a) (col01 D.c0 D.c1 z.as) =
            sHomCast hab rfl := by
        intro a b hab; subst hab; simp [sHomCast]
      exact hc (D.col_idem w.as)
    have hβ_whiskerL : ∀ (w z : LocObj C D.c0 D.c1),
        eHomWhiskerLeft SSet.{0} w (β z).inv = sHomCast rfl (D.col_idem z.as) := by
      intro w z
      have hc : ∀ {a b : C} (hab : a = b),
          eHomWhiskerLeft SSet.{0} (col01 D.c0 D.c1 w.as) (eqToHom hab : a ⟶ b) =
            sHomCast rfl hab := by
        intro a b hab; subst hab; simp [sHomCast]
      exact hc (D.col_idem z.as)
    have hβ_map : ∀ (w : LocObj C D.c0 D.c1),
        enrichedMapHom h' (β w).hom =
          eqToHom (hobj w) ≫ (α w.as).hom ≫ eqToHom (hobj ⟨col01 D.c0 D.c1 w.as⟩).symm := by
      intro w
      by_cases hw : w.as = D.c1
      · rcases w with ⟨w_as⟩; dsimp only at hw; subst hw
        rw [hα_c1]
        let f10 : WalkIso.obj1 ⟶ WalkIso.obj0 := PUnit.unit
        let g0 : (locInr D).obj WalkIso.obj0 ⟶ ⟨col01 D.c0 D.c1 D.c1⟩ :=
          @eqToHom (LocObj C D.c0 D.c1) _ (locInr D |>.obj WalkIso.obj0) ⟨col01 D.c0 D.c1 D.c1⟩
            (LocObj.ext D.col_c1.symm)
        have hβ1' : (β ⟨D.c1⟩).hom = enrichedMapHom (locInr D) f10 ≫ g0 := by
          apply (eHomEquiv SSet.{0}).injective
          exact sHom_subsingleton_ext (D.subsingleton_col0 D.col_c1 (by rw [D.col_c1, D.col_c0]))
            _ _
        have hmap1 : enrichedMapHom h' (β ⟨D.c1⟩).hom =
            enrichedMapHom ((locInr D).comp SSet.{0} h') f10 ≫ enrichedMapHom h' g0 := by
          have h1 : enrichedMapHom h' (β ⟨D.c1⟩).hom =
              enrichedMapHom h' (enrichedMapHom (locInr D) f10 ≫ g0) :=
            congrArg (enrichedMapHom h') hβ1'
          have h2 : enrichedMapHom h' (enrichedMapHom (locInr D) f10 ≫ g0) =
              enrichedMapHom h' (enrichedMapHom (locInr D) f10) ≫ enrichedMapHom h' g0 :=
            enrichedMapHom_comp h' (enrichedMapHom (locInr D) f10) g0
          have h3 : enrichedMapHom h' (enrichedMapHom (locInr D) f10) =
              enrichedMapHom ((locInr D).comp SSet.{0} h') f10 :=
            (enrichedMapHom_functor_comp (locInr D) h' f10).symm
          exact h1.trans (h2.trans (congrArg (· ≫ enrichedMapHom h' g0) h3))
        have h0' : ((locInr D).comp SSet.{0} h').obj WalkIso.obj0 = v.obj WalkIso.obj0 :=
          congrArg (fun F => F.obj WalkIso.obj0) h'_inr
        have h1' : ((locInr D).comp SSet.{0} h').obj WalkIso.obj1 = v.obj WalkIso.obj1 :=
          congrArg (fun F => F.obj WalkIso.obj1) h'_inr
        have hm := enrichedMapHom_congr h'_inr f10
        have hmv : enrichedMapHom ((locInr D).comp SSet.{0} h') f10 =
            eqToHom h1' ≫ enrichedMapHom v f10 ≫ eqToHom h0'.symm := by
          have h1 := congrArg (fun k => k ≫ eqToHom h0'.symm) hm
          simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h1
        have heq_c1 : enrichedMapHom h' g0 =
            eqToHom (congrArg h'.obj (LocObj.ext D.col_c1.symm)) :=
          enrichedMapHom_eqToHom h' (LocObj.ext D.col_c1.symm)
        rw [hmap1, hmv, heq_c1]
        dsimp only [iso10, gE]
        have hc : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ b₄ b₅ : E}
            (p1 : a₁ = a₃) (p2 : a₁ = a₂) (p3 : a₂ = a₃)
            (q1 : b₁ = b₂) (q2 : b₂ = b₅)
            (r1 : b₁ = b₃) (r2 : b₃ = b₄) (r3 : b₄ = b₅)
            (m : a₃ ⟶ b₁),
            (eqToHom p1 ≫ m ≫ eqToHom q1) ≫ eqToHom q2 =
              eqToHom p2 ≫ ((eqToHom p3 ≫ m ≫ eqToHom r1) ≫ eqToHom r2) ≫ eqToHom r3 := by
          intro _ _ _ _ _ _ _ _ p1 p2 p3 q1 q2 r1 r2 r3 m
          subst p2; subst p3; subst q1; subst q2; subst r1; subst r2; simp
        exact hc h1' (hobj ⟨D.c1⟩) hu1 h0'.symm (congrArg h'.obj (LocObj.ext D.col_c1.symm))
          hu0.symm (congrArg u.obj D.col_c1.symm) (hobj ⟨col01 D.c0 D.c1 D.c1⟩).symm
          (enrichedMapHom v f10)
      · rw [hα_ne hw]
        have hβne : (β w).hom =
            @eqToHom (LocObj C D.c0 D.c1) _ w ⟨col01 D.c0 D.c1 w.as⟩
              (LocObj.ext (D.col_of_ne hw).symm) := by
          have hc : ∀ {w' : LocObj C D.c0 D.c1} {a : C} (ha : w'.as = a),
              (@eqToHom C _ (col01 D.c0 D.c1 w'.as) (col01 D.c0 D.c1 a)
                (congrArg (col01 D.c0 D.c1) ha) : w' ⟶ ⟨a⟩) =
              @eqToHom (LocObj C D.c0 D.c1) _ w' ⟨a⟩ (LocObj.ext ha) := by
            intro w' a ha; rcases w' with ⟨w_as⟩; dsimp only at ha; subst ha; rfl
          exact hc (D.col_of_ne hw).symm
        have hmap : enrichedMapHom h' (β w).hom =
            eqToHom (congrArg h'.obj (LocObj.ext (D.col_of_ne hw).symm)) :=
          (congrArg (enrichedMapHom h') hβne).trans
            (enrichedMapHom_eqToHom h' (LocObj.ext (D.col_of_ne hw).symm))
        rw [hmap]
        simp only [eqToIso.hom, eqToHom_trans]
        rfl
    have hβ_map_inv : ∀ (w : LocObj C D.c0 D.c1),
        enrichedMapHom h' (β w).inv =
          eqToHom (hobj ⟨col01 D.c0 D.c1 w.as⟩) ≫ (α w.as).inv ≫ eqToHom (hobj w).symm := by
      intro w
      have h1 : enrichedMapHom h' (β w).hom ≫ enrichedMapHom h' (β w).inv = 𝟙 _ := by
        rw [← enrichedMapHom_comp, Iso.hom_inv_id, enrichedMapHom_id]
      rw [hβ_map w] at h1
      have h2 := congrArg (fun k => eqToHom (hobj ⟨col01 D.c0 D.c1 w.as⟩) ≫ (α w.as).inv ≫
        eqToHom (hobj w).symm ≫ k) h1
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Category.comp_id, Iso.inv_hom_id_assoc] at h2
      exact h2
    have hcol_map : h'.map ⟨col01 D.c0 D.c1 x.as⟩ ⟨col01 D.c0 D.c1 y.as⟩ ≫
        sHomCast (hobj _) (hobj _) =
        sHomCast (D.col_idem x.as) (D.col_idem y.as) ≫
          u.map (col01 D.c0 D.c1 x.as) (col01 D.c0 D.c1 y.as) := by
      have hm := enrichedFunctor_map_congr h'_inl (col01 D.c0 D.c1 x.as) (col01 D.c0 D.c1 y.as)
      change locInlMap D _ _ ≫ h'.map ⟨col01 D.c0 D.c1 x.as⟩ ⟨col01 D.c0 D.c1 y.as⟩ ≫
          sHomCast (hobj _) (hobj _) = u.map (col01 D.c0 D.c1 x.as) (col01 D.c0 D.c1 y.as) at hm
      rw [locInlMap_ne_ne D (D.col_ne_c1 x.as) (D.col_ne_c1 y.as)] at hm
      have hm2 := congrArg (fun k => sHomCast (D.col_idem x.as) (D.col_idem y.as) ≫ k) hm
      rw [← Category.assoc, ← Category.assoc, sHomCast_comp, sHomCast_rfl, Category.id_comp] at hm2
      exact hm2
    have hwR := eHomWhiskerRight_enrichedMapHom h' (β x).hom ⟨col01 D.c0 D.c1 y.as⟩
    have hwL := eHomWhiskerLeft_enrichedMapHom h' x (β y).inv
    rw [hβ_whiskerR] at hwR
    rw [hβ_whiskerL] at hwL
    have hcomb : h'.map x y =
        sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm ≫
          h'.map ⟨col01 D.c0 D.c1 x.as⟩ ⟨col01 D.c0 D.c1 y.as⟩ ≫
          eHomWhiskerRight SSet.{0} (enrichedMapHom h' (β x).hom) _ ≫
          eHomWhiskerLeft SSet.{0} (h'.obj x) (enrichedMapHom h' (β y).inv) := by
      calc h'.map x y
          = (sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm ≫
              sHomCast (D.col_idem x.as) rfl ≫ sHomCast rfl (D.col_idem y.as)) ≫ h'.map x y := by
              rw [sHomCast_comp, sHomCast_comp, sHomCast_rfl, Category.id_comp]
        _ = sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm ≫
              sHomCast (D.col_idem x.as) rfl ≫
              (sHomCast rfl (D.col_idem y.as) ≫ h'.map x y) := by simp [Category.assoc]
        _ = sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm ≫
              (sHomCast (D.col_idem x.as) rfl ≫ h'.map x ⟨col01 D.c0 D.c1 y.as⟩) ≫
              eHomWhiskerLeft SSet.{0} (h'.obj x) (enrichedMapHom h' (β y).inv) := by
              rw [hwL, Category.assoc]
        _ = sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm ≫
              h'.map ⟨col01 D.c0 D.c1 x.as⟩ ⟨col01 D.c0 D.c1 y.as⟩ ≫
              eHomWhiskerRight SSet.{0} (enrichedMapHom h' (β x).hom) _ ≫
              eHomWhiskerLeft SSet.{0} (h'.obj x) (enrichedMapHom h' (β y).inv) := by
              simp only [hwR, Category.assoc]
    change h'.map x y ≫ sHomCast (hobj x) (hobj y) = h.map x y
    rw [hcomb, hβ_map x, hβ_map_inv y]
    have hwhisker_cast : ∀ {e₁ e₂ e₃ e₄ e₁' e₂' e₃' e₄' : E}
        (h1 : e₁ = e₁') (h2 : e₂ = e₂') (h3 : e₃ = e₃') (h4 : e₄ = e₄')
        (f : e₁' ⟶ e₂') (g : e₃' ⟶ e₄'),
        eHomWhiskerRight SSet.{0} (eqToHom h1 ≫ f ≫ eqToHom h2.symm) e₃ ≫
          eHomWhiskerLeft SSet.{0} e₁ (eqToHom h3 ≫ g ≫ eqToHom h4.symm) ≫
          sHomCast h1 h4 =
        sHomCast h2 h3 ≫ eHomWhiskerRight SSet.{0} f e₃' ≫ eHomWhiskerLeft SSet.{0} e₁' g := by
      intro _ _ _ _ _ _ _ _ h1 h2 h3 h4 f g
      subst h1; subst h2; subst h3; subst h4; simp [sHomCast]
    rw [Category.assoc, Category.assoc, Category.assoc,
      hwhisker_cast (hobj x) (hobj ⟨col01 D.c0 D.c1 x.as⟩) (hobj ⟨col01 D.c0 D.c1 y.as⟩) (hobj y),
      ← Category.assoc (h'.map _ _), hcol_map,
      ← Category.assoc (sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm),
      ← Category.assoc (sHomCast (D.col_idem x.as).symm (D.col_idem y.as).symm),
      sHomCast_comp, sHomCast_rfl, Category.id_comp]

-- Instantiate `LocData` on `CDelta n` and `HornCat n hn`

instance (n : ℕ) : DecidableEq (CDelta n) :=
  fun x y => decidable_of_iff (x.as.down = y.as.down)
    ⟨fun h => by rcases x with ⟨⟨a⟩⟩; rcases y with ⟨⟨b⟩⟩; dsimp at h; subst h; rfl,
     fun h => by rw [h]⟩

lemma cdelta_sHom_subsingleton {n : ℕ} {a b : Fin (n + 1)} (hab : b.val ≤ a.val + 1)
    (m : SimplexCategoryᵒᵖ) :
    Subsingleton ((SimplicialThickening.mk (ULift.up a) ⟶[SSet.{0}]
      SimplicialThickening.mk (ULift.up b)).obj m) where
  allEq φ ψ := by
    refine CategoryTheory.Functor.ext fun s => ?_
    apply SimplicialThickening.Path.ext; ext t
    have hmem : ∀ (p : SimplicialThickening.Path (ULift.up a) (ULift.up b)),
        t ∈ p.I ↔ t.down = a ∨ t.down = b := fun p => by
      constructor
      · intro ht
        have h1 : a.val ≤ t.down.val := p.left_le _ ht
        have h2 : t.down.val ≤ b.val := p.le_right _ ht
        by_cases hta : t.down.val = a.val
        · exact Or.inl (Fin.ext hta)
        · exact Or.inr (Fin.ext (by omega))
      · rintro (h | h)
        · have : t = ULift.up a := ULift.ext _ _ h; rw [this]; exact p.left
        · have : t = ULift.up b := ULift.ext _ _ h; rw [this]; exact p.right
    rw [hmem (φ.obj s), hmem (ψ.obj s)]

lemma cdelta_sHom_isEmpty {n : ℕ} {a b : Fin (n + 1)} (hab : b < a) (m : SimplexCategoryᵒᵖ) :
    IsEmpty ((SimplicialThickening.mk (ULift.up a) ⟶[SSet.{0}]
      SimplicialThickening.mk (ULift.up b)).obj m) :=
  ⟨fun φ => not_le_of_gt hab ((φ.obj 0).left_le _ (φ.obj 0).right)⟩

lemma hornCat_sHom_subsingleton {n : ℕ} {hn : 1 < n} {a b : Fin (n + 1)} (hab : b.val ≤ a.val + 1)
    (m : SimplexCategoryᵒᵖ) :
    Subsingleton (((⟨ULift.up a⟩ : HornCat n hn) ⟶[SSet.{0}] ⟨ULift.up b⟩).obj m) where
  allEq φ ψ := Subtype.ext ((cdelta_sHom_subsingleton hab m).allEq φ.1 ψ.1)

lemma hornCat_sHom_isEmpty {n : ℕ} {hn : 1 < n} {a b : Fin (n + 1)} (hab : b < a)
    (m : SimplexCategoryᵒᵖ) :
    IsEmpty (((⟨ULift.up a⟩ : HornCat n hn) ⟶[SSet.{0}] ⟨ULift.up b⟩).obj m) :=
  ⟨fun φ => (cdelta_sHom_isEmpty hab m).false φ.1⟩

def delta01Path (n : ℕ) (hn : 1 < n) :
    SimplicialThickening.Path (ULift.up (0 : Fin (n + 1)))
      (ULift.up ⟨1, Nat.lt_succ_of_lt hn⟩) where
  I := { ULift.up (0 : Fin (n + 1)), ULift.up ⟨1, Nat.lt_succ_of_lt hn⟩ }
  left := Set.mem_insert _ _
  right := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  left_le t _ := Fin.zero_le t.down
  le_right t ht := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact Fin.zero_le _
    · exact le_rfl

def deltaLocData (n : ℕ) (hn : 1 < n) : LocData (CDelta n) where
  eC := edge01Delta n hn
  c0 := SimplicialThickening.mk (ULift.up 0)
  c1 := SimplicialThickening.mk (ULift.up ⟨1, by omega⟩)
  hc01 := fun h => by
    have h0 := congrArg (fun w : CDelta n => w.as.down.val) h
    simp at h0
  he0 := by apply congrArg SimplicialThickening.mk; apply ULift.ext; exact Fin.ext rfl
  he1 := by apply congrArg SimplicialThickening.mk; apply ULift.ext; exact Fin.ext rfl
  f01 := delta01Path n hn
  hf01 := by
    apply (eHomEquiv SSet.{0}).injective
    exact sHom_subsingleton_ext (fun m => by
      have hsub := cdelta_sHom_subsingleton (n := n) (a := 0) (b := ⟨1, by omega⟩) (by simp) m
      exact hsub) _ _
  h00 := cdelta_sHom_subsingleton (by simp)
  h01 := cdelta_sHom_subsingleton (by simp)
  h11 := cdelta_sHom_subsingleton (by simp)
  hEmpty0 := fun x hx => cdelta_sHom_isEmpty (by
    have h0 : x.as.down.val ≠ 0 := fun h => by
      apply hx; rcases x with ⟨⟨v⟩⟩
      exact congrArg SimplicialThickening.mk (ULift.ext _ _ (Fin.ext h))
    exact Fin.lt_def.mpr (by change 0 < x.as.down.val; omega))
  hEmpty1 := fun x hx0 hx1 => cdelta_sHom_isEmpty (by
    have h0 : x.as.down.val ≠ 0 := fun h => by
      apply hx0; rcases x with ⟨⟨v⟩⟩
      exact congrArg SimplicialThickening.mk (ULift.ext _ _ (Fin.ext h))
    have h1 : x.as.down.val ≠ 1 := fun h => by
      apply hx1; rcases x with ⟨⟨v⟩⟩
      exact congrArg SimplicialThickening.mk (ULift.ext _ _ (Fin.ext h))
    exact Fin.lt_def.mpr (by change 1 < x.as.down.val; omega))

def hornLocData (n : ℕ) (hn : 1 < n) : LocData (HornCat n hn) where
  eC := eHorn n hn
  c0 := ⟨ULift.up 0⟩
  c1 := ⟨ULift.up ⟨1, by omega⟩⟩
  hc01 := fun h => by
    have h0 := congrArg (fun w : HornCat n hn => w.as.down.val) h
    simp at h0
  he0 := HornCat.ext (ULift.ext _ _ (Fin.ext rfl))
  he1 := HornCat.ext (ULift.ext _ _ (Fin.ext rfl))
  f01 := ⟨delta01Path n hn, fun hbad => by
    rcases hbad.1 (Fin.last n) (by simp; omega) with h | h
    · have := congrArg (fun u : ULift (Fin (n + 1)) => u.down.val) h; simp at this; omega
    · have := congrArg (fun u : ULift (Fin (n + 1)) => u.down.val) h; simp at this; omega⟩
  hf01 := by
    apply (eHomEquiv SSet.{0}).injective
    have he0' : (eHorn n hn).obj (SimplicialThickening.mk (ULift.up (0 : Fin 2))) = ⟨ULift.up 0⟩ :=
      HornCat.ext (ULift.ext _ _ (Fin.ext rfl))
    have he1' : (eHorn n hn).obj (SimplicialThickening.mk (ULift.up (1 : Fin 2))) =
        ⟨ULift.up ⟨1, by omega⟩⟩ :=
      HornCat.ext (ULift.ext _ _ (Fin.ext rfl))
    exact sHom_subsingleton_ext (fun m => by
      rw [he0', he1']; exact hornCat_sHom_subsingleton (by simp) m) _ _
  h00 := hornCat_sHom_subsingleton (by simp)
  h01 := hornCat_sHom_subsingleton (by simp)
  h11 := hornCat_sHom_subsingleton (by simp)
  hEmpty0 := fun x hx => hornCat_sHom_isEmpty (by
    have h0 : x.as.down.val ≠ 0 := fun h => hx (HornCat.ext (ULift.ext _ _ (Fin.ext h)))
    exact Fin.lt_def.mpr (by change 0 < x.as.down.val; omega))
  hEmpty1 := fun x hx0 hx1 => hornCat_sHom_isEmpty (by
    have h0 : x.as.down.val ≠ 0 := fun h => hx0 (HornCat.ext (ULift.ext _ _ (Fin.ext h)))
    have h1 : x.as.down.val ≠ 1 := fun h => hx1 (HornCat.ext (ULift.ext _ _ (Fin.ext h)))
    exact Fin.lt_def.mpr (by change 1 < x.as.down.val; omega))

abbrev PLamModel (n : ℕ) (hn : 1 < n) : Type :=
  LocObj (HornCat n hn) (hornLocData n hn).c0 (hornLocData n hn).c1

abbrev PDeltaModel (n : ℕ) (hn : 1 < n) : Type :=
  LocObj (CDelta n) (deltaLocData n hn).c0 (deltaLocData n hn).c1

lemma col01_jHorn (n : ℕ) (hn : 1 < n) (x : HornCat n hn) :
    (jHorn n hn).obj (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x) =
      col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x) := by
  dsimp only [col01, hornLocData, deltaLocData, jHorn]
  by_cases h : x.as.down.val = 1
  · have h1 : x = ⟨ULift.up ⟨1, by omega⟩⟩ := HornCat.ext (ULift.ext _ _ (Fin.ext h))
    have h2 : SimplicialThickening.mk x.as =
        SimplicialThickening.mk (ULift.up ⟨1, by omega⟩) := by rw [h1]
    simp [h1, h2]
  · have h1 : x ≠ ⟨ULift.up ⟨1, by omega⟩⟩ := fun he =>
      h (congrArg (fun w : HornCat n hn => w.as.down.val) he)
    have h2 : SimplicialThickening.mk x.as ≠
        SimplicialThickening.mk (ULift.up ⟨1, by omega⟩) := fun he =>
      h (congrArg (fun w : CDelta n => w.as.down.val) he)
    simp [h1, h2]

def jTildeModel (n : ℕ) (hn : 1 < n) :
    EnrichedFunctor SSet.{0} (PLamModel n hn) (PDeltaModel n hn) where
  obj x := ⟨(jHorn n hn).obj x.as⟩
  map x y :=
    (jHorn n hn).map (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x.as)
      (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y.as) ≫
      sHomCast (col01_jHorn n hn x.as) (col01_jHorn n hn y.as)
  map_id x := by
    change eId SSet.{0} (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x.as) ≫ _ =
      eId SSet.{0} (col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x.as))
    rw [← Category.assoc, (jHorn n hn).map_id, sHomCast_eId]
  map_comp x y z := by
    change eComp SSet.{0} (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x.as)
        (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y.as)
        (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 z.as) ≫ _ = _
    rw [← Category.assoc, (jHorn n hn).map_comp, Category.assoc, ← sHomCast_eComp,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    rfl

lemma jTildeModel_inl (n : ℕ) (hn : 1 < n) :
    (locInl (hornLocData n hn)).comp SSet.{0} (jTildeModel n hn) =
      (jHorn n hn).comp SSet.{0} (locInl (deltaLocData n hn)) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun x y => ?_
  change locInlMap (hornLocData n hn) x y ≫ (jTildeModel n hn).map ⟨x⟩ ⟨y⟩ =
    (jHorn n hn).map x y ≫ locInlMap (deltaLocData n hn) ((jHorn n hn).obj x) ((jHorn n hn).obj y)
  by_cases hy : y = (hornLocData n hn).c1
  · subst hy
    have hjy : (jHorn n hn).obj (hornLocData n hn).c1 = (deltaLocData n hn).c1 := rfl
    by_cases hx : x = (hornLocData n hn).c0 ∨ x = (hornLocData n hn).c1
    · have hcolx : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x) =
          (deltaLocData n hn).c0 := by
        rcases hx with rfl | rfl
        · exact (deltaLocData n hn).col_c0
        · exact (deltaLocData n hn).col_c1
      exact sHom_subsingleton_ext
        ((deltaLocData n hn).subsingleton_col0 hcolx (deltaLocData n hn).col_c1) _ _
    · have hx0 : x ≠ (hornLocData n hn).c0 := fun h => hx (Or.inl h)
      have hx1 : x ≠ (hornLocData n hn).c1 := fun h => hx (Or.inr h)
      exact sHom_isEmpty_ext ((hornLocData n hn).hEmpty1 x hx0 hx1) _ _
  · have hjy : (jHorn n hn).obj y ≠ (deltaLocData n hn).c1 := fun h =>
      hy (HornCat.ext (congrArg SimplicialThickening.as h))
    by_cases hx : x = (hornLocData n hn).c1
    · subst hx
      change locInlMap (hornLocData n hn) (hornLocData n hn).c1 y ≫ _ =
        (jHorn n hn).map (hornLocData n hn).c1 y ≫
          locInlMap (deltaLocData n hn) (deltaLocData n hn).c1 ((jHorn n hn).obj y)
      rw [locInlMap_c1_ne (hornLocData n hn) hy, locInlMap_c1_ne (deltaLocData n hn) hjy]
      dsimp only [jTildeModel]
      have hf : enrichedMapHom (jHorn n hn) (hornLocData n hn).f01 = (deltaLocData n hn).f01 := by
        apply (eHomEquiv SSet.{0}).injective
        exact sHom_subsingleton_ext (deltaLocData n hn).h01 _ _
      have hcomm : sHomCast (hornLocData n hn).col_c1.symm ((hornLocData n hn).col_of_ne hy).symm ≫
          (jHorn n hn).map (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 (hornLocData n hn).c1)
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y) ≫
            sHomCast (col01_jHorn n hn (hornLocData n hn).c1) (col01_jHorn n hn y) =
          (jHorn n hn).map (hornLocData n hn).c0 y ≫
            sHomCast (deltaLocData n hn).col_c1.symm ((deltaLocData n hn).col_of_ne hjy).symm := by
        have hc : ∀ {a b : HornCat n hn} {c d : CDelta n}
            (ha : (hornLocData n hn).c0 = a) (hb : y = b)
            (hac : (jHorn n hn).obj a = c) (hbd : (jHorn n hn).obj b = d)
            (hc0 : (deltaLocData n hn).c0 = c) (hd0 : (jHorn n hn).obj y = d),
            sHomCast ha hb ≫ (jHorn n hn).map a b ≫ sHomCast hac hbd =
            (jHorn n hn).map (hornLocData n hn).c0 y ≫ sHomCast hc0 hd0 := by
          intro a b c d ha hb hac hbd hc0 hd0
          subst ha; subst hb; subst hac; subst hbd; simp [sHomCast]
        exact hc (hornLocData n hn).col_c1.symm ((hornLocData n hn).col_of_ne hy).symm
          (col01_jHorn n hn (hornLocData n hn).c1) (col01_jHorn n hn y)
          (deltaLocData n hn).col_c1.symm ((deltaLocData n hn).col_of_ne hjy).symm
      erw [Category.assoc, hcomm, ← Category.assoc, eHomWhiskerRight_enrichedMapHom, hf,
        Category.assoc]
    · have hjx : (jHorn n hn).obj x ≠ (deltaLocData n hn).c1 := fun h =>
        hx (HornCat.ext (congrArg SimplicialThickening.as h))
      rw [locInlMap_ne_ne (hornLocData n hn) hx hy, locInlMap_ne_ne (deltaLocData n hn) hjx hjy]
      dsimp only [jTildeModel]
      have hc : ∀ {a b : HornCat n hn} (ha : x = a) (hb : y = b),
          sHomCast ha hb ≫ (jHorn n hn).map a b ≫
            sHomCast (congrArg (jHorn n hn).obj ha.symm) (congrArg (jHorn n hn).obj hb.symm) =
          (jHorn n hn).map x y := by
        intro a b ha hb; subst ha; subst hb; simp [sHomCast]
      have h1 := congrArg (fun k => k ≫ sHomCast ((deltaLocData n hn).col_of_ne hjx).symm
        ((deltaLocData n hn).col_of_ne hjy).symm)
        (hc ((hornLocData n hn).col_of_ne hx).symm ((hornLocData n hn).col_of_ne hy).symm)
      simpa [Category.assoc, sHomCast_comp] using h1

lemma jTildeModel_inr (n : ℕ) (hn : 1 < n) :
    (locInr (hornLocData n hn)).comp SSet.{0} (jTildeModel n hn) =
      locInr (deltaLocData n hn) := by
  have hobj : ∀ a : WalkIso,
      ((locInr (hornLocData n hn)).comp SSet.{0} (jTildeModel n hn)).obj a =
      (locInr (deltaLocData n hn)).obj a := by
    intro a; cases a <;> apply LocObj.ext <;> rfl
  refine EnrichedFunctor.ext SSet.{0} hobj fun a b =>
    sHom_subsingleton_ext
      ((deltaLocData n hn).subsingleton_col0
        ((deltaLocData n hn).col_locInrObj a) ((deltaLocData n hn).col_locInrObj b)) _ _

lemma isIso_hornHom_iota_of_not_01n (n : ℕ) (hn : 1 < n) (x y : HornCat n hn)
    (hxy : ¬ (x.as.down.val ≤ 1 ∧ y.as.down.val = n)) :
    IsIso (hornHom n x y).ι := by
  have hall : ∀ (m : SimplexCategoryᵒᵖ)
      (φ : (nerve (SimplicialThickening.Path x.as y.as)).obj m), hornChainPred n φ := by
    intro m φ hbad
    apply hxy
    have h1 : x.as.down.val ≤ 1 :=
      (φ.obj (Fin.last m.unop.len)).left_le _ (hbad.1 ⟨1, by omega⟩ (by simp))
    have h2 : n ≤ y.as.down.val :=
      (φ.obj (Fin.last m.unop.len)).le_right _ (hbad.1 (Fin.last n) (by simp; omega))
    have hlt := y.as.down.isLt
    exact ⟨h1, by omega⟩
  refine ⟨⟨{ app := fun m => TypeCat.ofHom fun φ => ⟨φ, hall m φ⟩
             naturality := fun _ _ _ => by ext φ; apply Subtype.ext; rfl }, ?_, ?_⟩⟩
  · ext m φ; apply Subtype.ext; rfl
  · ext m φ; rfl

-- Uniqueness of rigidifications and pushouts up to `EnrichedIso`

def EnrichedIso.refl (C : Type) [Category.{0} C] [SimplicialCategory C] : EnrichedIso C C where
  hom := EnrichedFunctor.id SSet.{0} C
  inv := EnrichedFunctor.id SSet.{0} C
  hom_inv := enrichedFunctor_id_comp _
  inv_hom := enrichedFunctor_id_comp _

lemma rigidification_iso {X : SSet.{0}}
    {C₁ C₂ : Type} [Category.{0} C₁] [Category.{0} C₂]
    [SimplicialCategory C₁] [SimplicialCategory C₂]
    {η₁ : X ⟶ SimplicialNerve C₁} {η₂ : X ⟶ SimplicialNerve C₂}
    (h₁ : IsRigidification X C₁ η₁) (h₂ : IsRigidification X C₂ η₂) :
    ∃ e : EnrichedIso C₁ C₂,
      η₁ ≫ simplicialNerveMap e.hom = η₂ ∧ η₂ ≫ simplicialNerveMap e.inv = η₁ := by
  rcases (h₁ C₂).2 η₂ with ⟨F, hF⟩
  rcases (h₂ C₁).2 η₁ with ⟨G, hG⟩
  dsimp only at hF hG
  have hFG : F.comp SSet.{0} G = EnrichedFunctor.id SSet.{0} C₁ := by
    apply (h₁ C₁).1
    dsimp only
    rw [simplicialNerveMap_comp, ← Category.assoc, hF, hG, simplicialNerveMap_id, Category.comp_id]
  have hGF : G.comp SSet.{0} F = EnrichedFunctor.id SSet.{0} C₂ := by
    apply (h₂ C₂).1
    dsimp only
    rw [simplicialNerveMap_comp, ← Category.assoc, hG, hF, simplicialNerveMap_id, Category.comp_id]
  exact ⟨⟨F, G, hFG, hGF⟩, hF, hG⟩

lemma pushout_iso {A B₁ B₂ C P₁ P₂ : Type}
    [Category.{0} A] [Category.{0} B₁] [Category.{0} B₂]
    [Category.{0} C] [Category.{0} P₁] [Category.{0} P₂]
    [SimplicialCategory A] [SimplicialCategory B₁] [SimplicialCategory B₂]
    [SimplicialCategory C] [SimplicialCategory P₁] [SimplicialCategory P₂]
    {f₁ : EnrichedFunctor SSet.{0} A B₁} {f₂ : EnrichedFunctor SSet.{0} A B₂}
    {g : EnrichedFunctor SSet.{0} A C}
    {inl₁ : EnrichedFunctor SSet.{0} B₁ P₁} {inr₁ : EnrichedFunctor SSet.{0} C P₁}
    {inl₂ : EnrichedFunctor SSet.{0} B₂ P₂} {inr₂ : EnrichedFunctor SSet.{0} C P₂}
    (h₁ : IsSimplicialPushout f₁ g inl₁ inr₁) (h₂ : IsSimplicialPushout f₂ g inl₂ inr₂)
    (eB : EnrichedIso B₁ B₂) (hf : f₁.comp SSet.{0} eB.hom = f₂) :
    ∃ eP : EnrichedIso P₁ P₂,
      inl₁.comp SSet.{0} eP.hom = eB.hom.comp SSet.{0} inl₂ ∧
      inr₁.comp SSet.{0} eP.hom = inr₂ := by
  have hsq1 : f₁.comp SSet.{0} (eB.hom.comp SSet.{0} inl₂) = g.comp SSet.{0} inr₂ := by
    rw [← enrichedFunctor_comp_assoc, hf, h₂.1]
  rcases h₁.2 P₂ (eB.hom.comp SSet.{0} inl₂) inr₂ hsq1 with ⟨F, ⟨hF1, hF2⟩, _⟩
  have hf_inv : f₂.comp SSet.{0} eB.inv = f₁ := by
    rw [← hf, enrichedFunctor_comp_assoc, eB.hom_inv, enrichedFunctor_comp_id]
  have hsq2 : f₂.comp SSet.{0} (eB.inv.comp SSet.{0} inl₁) = g.comp SSet.{0} inr₁ := by
    rw [← enrichedFunctor_comp_assoc, hf_inv, h₁.1]
  rcases h₂.2 P₁ (eB.inv.comp SSet.{0} inl₁) inr₁ hsq2 with ⟨G, ⟨hG1, hG2⟩, _⟩
  have hFG : F.comp SSet.{0} G = EnrichedFunctor.id SSet.{0} P₁ := by
    rcases h₁.2 P₁ inl₁ inr₁ h₁.1 with ⟨_, _, huniq⟩
    have h1 : F.comp SSet.{0} G = _ := huniq (F.comp SSet.{0} G) ⟨by
      rw [← enrichedFunctor_comp_assoc, hF1, enrichedFunctor_comp_assoc, hG1,
        ← enrichedFunctor_comp_assoc, eB.hom_inv, enrichedFunctor_id_comp], by
      rw [← enrichedFunctor_comp_assoc, hF2, hG2]⟩
    have h2 : EnrichedFunctor.id SSet.{0} P₁ = _ := huniq (EnrichedFunctor.id SSet.{0} P₁)
      ⟨enrichedFunctor_comp_id _, enrichedFunctor_comp_id _⟩
    exact h1.trans h2.symm
  have hGF : G.comp SSet.{0} F = EnrichedFunctor.id SSet.{0} P₂ := by
    rcases h₂.2 P₂ inl₂ inr₂ h₂.1 with ⟨_, _, huniq⟩
    have h1 : G.comp SSet.{0} F = _ := huniq (G.comp SSet.{0} F) ⟨by
      rw [← enrichedFunctor_comp_assoc, hG1, enrichedFunctor_comp_assoc, hF1,
        ← enrichedFunctor_comp_assoc, eB.inv_hom, enrichedFunctor_id_comp], by
      rw [← enrichedFunctor_comp_assoc, hG2, hF2]⟩
    have h2 : EnrichedFunctor.id SSet.{0} P₂ = _ := huniq (EnrichedFunctor.id SSet.{0} P₂)
      ⟨enrichedFunctor_comp_id _, enrichedFunctor_comp_id _⟩
    exact h1.trans h2.symm
  exact ⟨⟨F, G, hFG, hGF⟩, hF1, hF2⟩

-- Final proof of main theorem

theorem main_proof :
    ∀ (n : ℕ) (hn : 1 < n),
      (∃ (CLam : Type) (_ : Category.{0} CLam) (_ : SimplicialCategory CLam)
          (ηLam : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶
            SimplicialNerve CLam)
          (j : EnrichedFunctor SSet.{0} CLam (CDelta n))
          (eLam : EnrichedFunctor SSet.{0} (CDelta 1) CLam)
          (PLam : Type) (_ : Category.{0} PLam) (_ : SimplicialCategory PLam)
          (inlLam : EnrichedFunctor SSet.{0} CLam PLam)
          (inrLam : EnrichedFunctor SSet.{0} WalkIso PLam)
          (PDelta : Type) (_ : Category.{0} PDelta) (_ : SimplicialCategory PDelta)
          (inlDelta : EnrichedFunctor SSet.{0} (CDelta n) PDelta)
          (inrDelta : EnrichedFunctor SSet.{0} WalkIso PDelta),
        IsRigidification ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) CLam ηLam ∧
        ηLam ≫ simplicialNerveMap j = (SSet.horn n 0).ι ≫ etaDelta n ∧
        etaDelta 1 ≫ simplicialNerveMap eLam = edge01Simplex n hn ≫ ηLam ∧
        IsSimplicialPushout eLam arrowToIso inlLam inrLam ∧
        IsSimplicialPushout (edge01Delta n hn) arrowToIso inlDelta inrDelta) ∧
      (∀ (CLam : Type) [Category.{0} CLam] [SimplicialCategory CLam]
          (ηLam : ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶
            SimplicialNerve CLam)
          (j : EnrichedFunctor SSet.{0} CLam (CDelta n))
          (eLam : EnrichedFunctor SSet.{0} (CDelta 1) CLam)
          (PLam : Type) [Category.{0} PLam] [SimplicialCategory PLam]
          (inlLam : EnrichedFunctor SSet.{0} CLam PLam)
          (inrLam : EnrichedFunctor SSet.{0} WalkIso PLam)
          (PDelta : Type) [Category.{0} PDelta] [SimplicialCategory PDelta]
          (inlDelta : EnrichedFunctor SSet.{0} (CDelta n) PDelta)
          (inrDelta : EnrichedFunctor SSet.{0} WalkIso PDelta)
          (jTilde : EnrichedFunctor SSet.{0} PLam PDelta),
        IsRigidification ((SSet.horn n 0 : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) CLam ηLam →
        ηLam ≫ simplicialNerveMap j = (SSet.horn n 0).ι ≫ etaDelta n →
        etaDelta 1 ≫ simplicialNerveMap eLam = edge01Simplex n hn ≫ ηLam →
        IsSimplicialPushout eLam arrowToIso inlLam inrLam →
        IsSimplicialPushout (edge01Delta n hn) arrowToIso inlDelta inrDelta →
        inlLam.comp SSet.{0} jTilde = j.comp SSet.{0} inlDelta →
        inrLam.comp SSet.{0} jTilde = inrDelta →
        Function.Bijective j.obj ∧
        Function.Bijective inlLam.obj ∧
        Function.Bijective inlDelta.obj ∧
        Function.Bijective jTilde.obj ∧
        (∀ x y : PLam,
          IsSimplicialHomotopyEquiv (jTilde.map x y) ∧
          Function.Bijective (SSet.mapπ₀ (jTilde.map x y))) ∧
        (∀ x y : CLam,
          let a : Fin (n + 1) := (j.obj x).as.down
          let b : Fin (n + 1) := (j.obj y).as.down
          let p : PLam := inlLam.obj x
          let q : PLam := inlLam.obj y
          (a.val ≤ 1 ∧ b.val ≤ 1 →
            Nonempty (SimplicialCategory.sHom p q ≅ (Δ[0] : SSet.{0})) ∧
            Nonempty (SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅ (Δ[0] : SSet.{0})) ∧
            IsIso (jTilde.map p q)) ∧
          (2 ≤ a.val ∧ b.val ≤ 1 →
            (∀ m, IsEmpty ((SimplicialCategory.sHom p q).obj m)) ∧
            (∀ m, IsEmpty ((SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q)).obj m)) ∧
            IsIso (jTilde.map p q)) ∧
          (2 ≤ a.val ∧ 2 ≤ b.val →
            Nonempty (SimplicialCategory.sHom p q ≅
              SimplicialCategory.sHom (j.obj x) (j.obj y)) ∧
            Nonempty (SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅
              SimplicialCategory.sHom (j.obj x) (j.obj y)) ∧
            IsIso (jTilde.map p q)) ∧
          (a.val ≤ 1 ∧ 2 ≤ b.val ∧ b.val < n →
            Nonempty (SimplicialCategory.sHom p q ≅
              SimplicialCategory.sHom
                (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1)))) (j.obj y)) ∧
            Nonempty (SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅
              SimplicialCategory.sHom
                (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1)))) (j.obj y)) ∧
            IsIso (jTilde.map p q)) ∧
          (a.val ≤ 1 ∧ b.val = n →
            ∃ (eL : SimplicialCategory.sHom p q ≅ ((hornHom0n n : SSet.{0})))
              (eD : SimplicialCategory.sHom (jTilde.obj p) (jTilde.obj q) ≅
                SimplicialCategory.sHom
                  (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))))
                  (SimplicialThickening.mk (ULift.up (Fin.last n)))),
              eL.inv ≫ jTilde.map p q ≫ eD.hom = (hornHom0n n).ι))) := by
  intro n hn
  constructor
  · -- Part 1: Existence
    exact ⟨HornCat n hn, inferInstance, inferInstance, etaHorn n hn, jHorn n hn, eHorn n hn,
      PLamModel n hn, inferInstance, inferInstance,
      locInl (hornLocData n hn), locInr (hornLocData n hn),
      PDeltaModel n hn, inferInstance, inferInstance,
      locInl (deltaLocData n hn), locInr (deltaLocData n hn),
      isRigidification_hornCat n hn,
      etaHorn_comp_jHorn n hn,
      etaDelta_comp_eHorn n hn,
      isSimplicialPushout_locObj (hornLocData n hn),
      isSimplicialPushout_locObj (deltaLocData n hn)⟩
  · -- Part 2: Characterization & Dwyer–Kan equivalence for any universal models
    intro CLam _ _ ηLam j eLam PLam _ _ inlLam inrLam PDelta _ _ inlDelta inrDelta jTilde
      hRig hj he hPLam hPDelta hjInl hjInr
    rcases rigidification_iso (isRigidification_hornCat n hn) hRig with ⟨eC, heC_hom, _⟩
    have hj_compat : eC.hom.comp SSet.{0} j = jHorn n hn := by
      apply (isRigidification_hornCat n hn (CDelta n)).1
      dsimp only
      rw [simplicialNerveMap_comp, ← Category.assoc, heC_hom, hj, etaHorn_comp_jHorn]
    have he_compat : (eHorn n hn).comp SSet.{0} eC.hom = eLam := by
      apply (isRigidification_CDelta 1 CLam).1
      dsimp only
      rw [simplicialNerveMap_comp, ← Category.assoc, etaDelta_comp_eHorn, Category.assoc,
        heC_hom, he]
    rcases pushout_iso (isSimplicialPushout_locObj (hornLocData n hn)) hPLam eC he_compat with
      ⟨ePL, hePL_inl, hePL_inr⟩
    rcases pushout_iso (isSimplicialPushout_locObj (deltaLocData n hn)) hPDelta
        (EnrichedIso.refl (CDelta n)) (enrichedFunctor_comp_id _) with
      ⟨ePD, hePD_inl, hePD_inr⟩
    change (locInl (deltaLocData n hn)).comp SSet.{0} ePD.hom =
      (EnrichedFunctor.id SSet.{0} (CDelta n)).comp SSet.{0} inlDelta at hePD_inl
    rw [enrichedFunctor_id_comp] at hePD_inl
    have hjT_compat : ePL.hom.comp SSet.{0} jTilde = (jTildeModel n hn).comp SSet.{0} ePD.hom := by
      have hsq : (eHorn n hn).comp SSet.{0} ((jHorn n hn).comp SSet.{0} inlDelta) =
          arrowToIso.comp SSet.{0} inrDelta := by
        rw [← enrichedFunctor_comp_assoc, eHorn_comp_jHorn, hPDelta.1]
      rcases (isSimplicialPushout_locObj (hornLocData n hn)).2 PDelta
          ((jHorn n hn).comp SSet.{0} inlDelta) inrDelta hsq with ⟨_, _, huniq⟩
      have h1 : ePL.hom.comp SSet.{0} jTilde = _ := huniq _ ⟨by
        rw [← enrichedFunctor_comp_assoc, hePL_inl, enrichedFunctor_comp_assoc, hjInl,
          ← enrichedFunctor_comp_assoc, hj_compat], by
        rw [← enrichedFunctor_comp_assoc, hePL_inr, hjInr]⟩
      have h2 : (jTildeModel n hn).comp SSet.{0} ePD.hom = _ := huniq _ ⟨by
        rw [← enrichedFunctor_comp_assoc, jTildeModel_inl, enrichedFunctor_comp_assoc, hePD_inl], by
        rw [← enrichedFunctor_comp_assoc, jTildeModel_inr, hePD_inr]⟩
      exact h1.trans h2.symm
    -- Object bijectivity
    have hbij_jHorn : Function.Bijective (jHorn n hn).obj :=
      ⟨fun x y h => HornCat.ext (congrArg SimplicialThickening.as h),
       fun y => ⟨⟨y.as⟩, rfl⟩⟩
    have hbij_inlHorn : Function.Bijective (locInl (hornLocData n hn)).obj :=
      ⟨fun x y h => congrArg LocObj.as h, fun y => ⟨y.as, rfl⟩⟩
    have hbij_inlDelta : Function.Bijective (locInl (deltaLocData n hn)).obj :=
      ⟨fun x y h => congrArg LocObj.as h, fun y => ⟨y.as, rfl⟩⟩
    have hbij_jTM : Function.Bijective (jTildeModel n hn).obj :=
      ⟨fun x y h => LocObj.ext (hbij_jHorn.1 (congrArg LocObj.as h)),
       fun y => ⟨⟨⟨y.as.as⟩⟩, rfl⟩⟩
    have hbij_j : Function.Bijective j.obj := by
      have hcomp : j.obj ∘ eC.hom.obj = (jHorn n hn).obj := funext fun x =>
        congrArg (fun F => F.obj x) hj_compat
      have hcomp' : (j.obj ∘ eC.hom.obj) ∘ eC.inv.obj = (jHorn n hn).obj ∘ eC.inv.obj := by
        rw [hcomp]
      have hid : (j.obj ∘ eC.hom.obj) ∘ eC.inv.obj = j.obj := funext fun x => by
        change j.obj ((eC.inv.comp SSet.{0} eC.hom).obj x) = j.obj x
        rw [eC.inv_hom]; rfl
      rw [← hid, hcomp']
      exact hbij_jHorn.comp (EnrichedIso.obj_bijective ⟨eC.inv, eC.hom, eC.inv_hom, eC.hom_inv⟩)
    have hbij_inlLam : Function.Bijective inlLam.obj := by
      have hcomp : inlLam.obj ∘ eC.hom.obj = ePL.hom.obj ∘ (locInl (hornLocData n hn)).obj :=
        funext fun x => (congrArg (fun F => F.obj x) hePL_inl).symm
      have hid : (inlLam.obj ∘ eC.hom.obj) ∘ eC.inv.obj = inlLam.obj := funext fun x => by
        change inlLam.obj ((eC.inv.comp SSet.{0} eC.hom).obj x) = inlLam.obj x
        rw [eC.inv_hom]; rfl
      rw [← hid, hcomp]
      exact (ePL.obj_bijective.comp hbij_inlHorn).comp
        (EnrichedIso.obj_bijective ⟨eC.inv, eC.hom, eC.inv_hom, eC.hom_inv⟩)
    have hbij_inlD : Function.Bijective inlDelta.obj := by
      have hcomp : inlDelta.obj = ePD.hom.obj ∘ (locInl (deltaLocData n hn)).obj :=
        funext fun x => (congrArg (fun F => F.obj x) hePD_inl).symm
      rw [hcomp]
      exact ePD.obj_bijective.comp hbij_inlDelta
    have hbij_jTilde : Function.Bijective jTilde.obj := by
      have hcomp : jTilde.obj ∘ ePL.hom.obj = ePD.hom.obj ∘ (jTildeModel n hn).obj :=
        funext fun x => congrArg (fun F => F.obj x) hjT_compat
      have hid : (jTilde.obj ∘ ePL.hom.obj) ∘ ePL.inv.obj = jTilde.obj := funext fun x => by
        change jTilde.obj ((ePL.inv.comp SSet.{0} ePL.hom).obj x) = jTilde.obj x
        rw [ePL.inv_hom]; rfl
      rw [← hid, hcomp]
      exact (ePD.obj_bijective.comp hbij_jTM).comp
        (EnrichedIso.obj_bijective ⟨ePL.inv, ePL.hom, ePL.inv_hom, ePL.hom_inv⟩)
    -- Conjugation of `jTilde.map` with `jTildeModel.map`
    have hmap_conj : ∀ (p₀ q₀ : PLamModel n hn),
        (ePL.sHomIso p₀ q₀).hom ≫
          jTilde.map (ePL.hom.obj p₀) (ePL.hom.obj q₀) ≫
          sHomCast (congrArg (fun F => F.obj p₀) hjT_compat)
            (congrArg (fun F => F.obj q₀) hjT_compat) =
        (jTildeModel n hn).map p₀ q₀ ≫
          (ePD.sHomIso ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀)).hom := by
      intro p₀ q₀
      have hm := enrichedFunctor_map_congr hjT_compat p₀ q₀
      simpa [EnrichedFunctor.comp, EnrichedIso.sHomIso, sHomCast, Category.assoc] using hm
    -- Equivalence of `jTildeModel.map p₀ q₀`
    have hjTM_equiv : ∀ (p₀ q₀ : PLamModel n hn),
        IsSimplicialHomotopyEquiv ((jTildeModel n hn).map p₀ q₀) := by
      intro p₀ q₀
      let a₀ := col01 (hornLocData n hn).c0 (hornLocData n hn).c1 p₀.as
      let b₀ := col01 (hornLocData n hn).c0 (hornLocData n hn).c1 q₀.as
      by_cases h0n : a₀.as.down.val ≤ 1 ∧ b₀.as.down.val = n
      · have ha0 : a₀ = ⟨ULift.up (0 : Fin (n + 1))⟩ := by
          have hne1 : a₀ ≠ (hornLocData n hn).c1 := (hornLocData n hn).col_ne_c1 p₀.as
          have hne1' : a₀.as.down.val ≠ 1 := fun h => hne1 (HornCat.ext (ULift.ext _ _ (Fin.ext h)))
          exact HornCat.ext (ULift.ext _ _ (Fin.ext (show a₀.as.down.val = 0 by omega)))
        have hb0 : b₀ = ⟨ULift.up (Fin.last n)⟩ :=
          HornCat.ext (ULift.ext _ _ (Fin.ext h0n.2))
        have hEqMap : (jTildeModel n hn).map p₀ q₀ =
            sHomCast (E := HornCat n hn) ha0 hb0 ≫
            (hornHom0n n).ι ≫
            sHomCast (E := CDelta n)
              (by change SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))) =
                    col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj p₀.as)
                  rw [← col01_jHorn n hn p₀.as]; exact congrArg (jHorn n hn).obj ha0.symm)
              (by change SimplicialThickening.mk (ULift.up (Fin.last n)) =
                    col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj q₀.as)
                  rw [← col01_jHorn n hn q₀.as]; exact congrArg (jHorn n hn).obj hb0.symm) := by
          have hc : ∀ {x' y' : HornCat n hn} {u' v' : CDelta n}
              (hx' : x' = ⟨ULift.up (0 : Fin (n + 1))⟩)
              (hy' : y' = ⟨ULift.up (Fin.last n)⟩)
              (hxu : (jHorn n hn).obj x' = u')
              (hyv : (jHorn n hn).obj y' = v')
              (hu0 : SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))) = u')
              (hv0 : SimplicialThickening.mk (ULift.up (Fin.last n)) = v'),
              (hornHom n x' y').ι ≫ sHomCast hxu hyv =
              sHomCast (E := HornCat n hn) hx' hy' ≫ (hornHom0n n).ι ≫
                sHomCast (E := CDelta n) hu0 hv0 := by
            intro x' y' u' v' hx' hy' hxu hyv hu0 hv0
            subst hx'; subst hy'; subst hxu; subst hyv; simp [sHomCast]; rfl
          exact hc ha0 hb0 (col01_jHorn n hn p₀.as) (col01_jHorn n hn q₀.as) _ _
        rw [hEqMap]
        exact isSimplicialHomotopyEquiv_comp
          (@isSimplicialHomotopyEquiv_of_isIso _ _ _ (isIso_sHomCast _ _))
          (isSimplicialHomotopyEquiv_comp (isSimplicialHomotopyEquiv_hornHom0n_ι n hn)
            (@isSimplicialHomotopyEquiv_of_isIso _ _ _ (isIso_sHomCast _ _)))
      · haveI : IsIso (hornHom n a₀ b₀).ι := isIso_hornHom_iota_of_not_01n n hn a₀ b₀ h0n
        haveI : IsIso ((jTildeModel n hn).map p₀ q₀) := by
          dsimp only [jTildeModel, jHorn, sHomCast, a₀, b₀] at *
          infer_instance
        exact isSimplicialHomotopyEquiv_of_isIso _
    refine ⟨hbij_j, hbij_inlLam, hbij_inlD, hbij_jTilde, ?_, ?_⟩
    · -- Dwyer–Kan equivalence on all pairs `(p, q)` in `PLam`
      intro p q
      let p₀ := ePL.inv.obj p
      let q₀ := ePL.inv.obj q
      have hp : ePL.hom.obj p₀ = p := congrArg (fun F => F.obj p) ePL.inv_hom
      have hq : ePL.hom.obj q₀ = q := congrArg (fun F => F.obj q) ePL.inv_hom
      have hconj := hmap_conj p₀ q₀
      have hjm : jTilde.map (ePL.hom.obj p₀) (ePL.hom.obj q₀) =
          (ePL.sHomIso p₀ q₀).inv ≫
          (jTildeModel n hn).map p₀ q₀ ≫
          (ePD.sHomIso ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀)).hom ≫
          sHomCast (congrArg (fun F => F.obj p₀) hjT_compat).symm
            (congrArg (fun F => F.obj q₀) hjT_compat).symm := by
        have h1 := congrArg (fun k => (ePL.sHomIso p₀ q₀).inv ≫ k ≫
          sHomCast (congrArg (fun F => F.obj p₀) hjT_compat).symm
            (congrArg (fun F => F.obj q₀) hjT_compat).symm) hconj
        simp only [Iso.inv_hom_id_assoc, Category.assoc, sHomCast, eqToHom_trans,
          eqToHom_refl, Category.comp_id] at h1
        exact h1
      have heq0 : IsSimplicialHomotopyEquiv (jTilde.map (ePL.hom.obj p₀) (ePL.hom.obj q₀)) := by
        rw [hjm]
        exact isSimplicialHomotopyEquiv_comp (isSimplicialHomotopyEquiv_of_isIso _)
          (isSimplicialHomotopyEquiv_comp (hjTM_equiv p₀ q₀)
            (isSimplicialHomotopyEquiv_comp (isSimplicialHomotopyEquiv_of_isIso _)
              (@isSimplicialHomotopyEquiv_of_isIso _ _ _ (isIso_sHomCast _ _))))
      have heq : IsSimplicialHomotopyEquiv (jTilde.map p q) := by
        have htr : ∀ {p₁ p₂ q₁ q₂ : PLam} (ep : p₁ = p₂) (eq : q₁ = q₂),
            IsSimplicialHomotopyEquiv (jTilde.map p₁ q₁) →
            IsSimplicialHomotopyEquiv (jTilde.map p₂ q₂) := fun ep eq h => by
          subst ep; subst eq; exact h
        exact htr hp hq heq0
      exact ⟨heq, bijective_mapπ₀_of_isSimplicialHomotopyEquiv heq⟩
    · -- Explicit pairwise Hom-space characterization for all `x, y : CLam`
      intro x y
      dsimp only
      let x₀ : HornCat n hn := eC.inv.obj x
      let y₀ : HornCat n hn := eC.inv.obj y
      have hx : eC.hom.obj x₀ = x := congrArg (fun F => F.obj x) eC.inv_hom
      have hy : eC.hom.obj y₀ = y := congrArg (fun F => F.obj y) eC.inv_hom
      have hjx : j.obj x = SimplicialThickening.mk x₀.as := by
        rw [← hx]; exact congrArg (fun F => F.obj x₀) hj_compat
      have hjy : j.obj y = SimplicialThickening.mk y₀.as := by
        rw [← hy]; exact congrArg (fun F => F.obj y₀) hj_compat
      have ha_eq : (j.obj x).as.down = x₀.as.down := by rw [hjx]
      have hb_eq : (j.obj y).as.down = y₀.as.down := by rw [hjy]
      let p₀ : PLamModel n hn := ⟨x₀⟩
      let q₀ : PLamModel n hn := ⟨y₀⟩
      have hp : ePL.hom.obj p₀ = inlLam.obj x := by
        rw [← hx]; exact congrArg (fun F => F.obj x₀) hePL_inl
      have hq : ePL.hom.obj q₀ = inlLam.obj y := by
        rw [← hy]; exact congrArg (fun F => F.obj y₀) hePL_inl
      have hjp : ePD.hom.obj ((jTildeModel n hn).obj p₀) = jTilde.obj (inlLam.obj x) := by
        rw [← hp]; exact (congrArg (fun F => F.obj p₀) hjT_compat).symm
      have hjq : ePD.hom.obj ((jTildeModel n hn).obj q₀) = jTilde.obj (inlLam.obj y) := by
        rw [← hq]; exact (congrArg (fun F => F.obj q₀) hjT_compat).symm
      -- Isomorphisms `isoL : sHom (inlLam x) (inlLam y) ≅ sHom p₀ q₀`
      -- and `isoD : sHom (jTilde (inlLam x)) (jTilde (inlLam y)) ≅ sHom (jTM p₀) (jTM q₀)`
      let isoL : SimplicialCategory.sHom (inlLam.obj x) (inlLam.obj y) ≅
          SimplicialCategory.sHom p₀ q₀ :=
        eqToIso (by rw [hp, hq]) ≪≫ (ePL.sHomIso p₀ q₀).symm
      let isoD : SimplicialCategory.sHom (jTilde.obj (inlLam.obj x)) (jTilde.obj (inlLam.obj y)) ≅
          SimplicialCategory.sHom ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀) :=
        eqToIso (by rw [hjp, hjq]) ≪≫
          (ePD.sHomIso ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀)).symm
      have hdiag : isoL.inv ≫ jTilde.map (inlLam.obj x) (inlLam.obj y) ≫ isoD.hom =
          (jTildeModel n hn).map p₀ q₀ := by
        have hconj := hmap_conj p₀ q₀
        have hc : ∀ {u₁ u₂ : PLam}
            (hu1 : ePL.hom.obj p₀ = u₁) (hu2 : ePL.hom.obj q₀ = u₂)
            (hv1 : jTilde.obj u₁ = ePD.hom.obj ((jTildeModel n hn).obj p₀))
            (hv2 : jTilde.obj u₂ = ePD.hom.obj ((jTildeModel n hn).obj q₀)),
            (ePL.sHomIso p₀ q₀).hom ≫ eqToHom (by rw [hu1, hu2]) ≫ jTilde.map u₁ u₂ ≫
              eqToHom (by rw [hv1, hv2]) ≫
              (ePD.sHomIso ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀)).inv =
            (jTildeModel n hn).map p₀ q₀ := by
          intro u₁ u₂ hu1 hu2 hv1 hv2
          subst hu1; subst hu2
          have h1 := congrArg (fun k => k ≫
            (ePD.sHomIso ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀)).inv) hconj
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
          have h2 : (ePL.sHomIso p₀ q₀).hom ≫ jTilde.map (ePL.hom.obj p₀) (ePL.hom.obj q₀) ≫
              eqToHom (by rw [hv1, hv2]) ≫
              (ePD.sHomIso ((jTildeModel n hn).obj p₀) ((jTildeModel n hn).obj q₀)).inv =
            (jTildeModel n hn).map p₀ q₀ := by
            dsimp only [sHomCast] at h1
            erw [Category.assoc, Category.assoc] at h1
            exact h1
          simpa only [eqToHom_refl, Category.id_comp] using h2
        dsimp only [isoL, isoD]
        simpa [Category.assoc] using hc hp hq hjp.symm hjq.symm
      have hiso_of_model : IsIso ((jTildeModel n hn).map p₀ q₀) →
          IsIso (jTilde.map (inlLam.obj x) (inlLam.obj y)) := by
        intro hI
        have hEq : jTilde.map (inlLam.obj x) (inlLam.obj y) =
            isoL.hom ≫ (jTildeModel n hn).map p₀ q₀ ≫ isoD.inv := by
          rw [← hdiag]; simp [Category.assoc]
        rw [hEq]; infer_instance
      have hcol_x_0 : x₀.as.down.val ≤ 1 →
          col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x₀ = (hornLocData n hn).c0 := by
        intro hle
        by_cases hx1 : x₀.as.down.val = 1
        · have : x₀ = (hornLocData n hn).c1 := HornCat.ext (ULift.ext _ _ (Fin.ext hx1))
          rw [this]; exact (hornLocData n hn).col_c1
        · have : x₀ = (hornLocData n hn).c0 :=
            HornCat.ext (ULift.ext _ _ (Fin.ext (show x₀.as.down.val = 0 by omega)))
          rw [this]; exact (hornLocData n hn).col_c0
      have hcol_y_0 : y₀.as.down.val ≤ 1 →
          col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y₀ = (hornLocData n hn).c0 := by
        intro hle
        by_cases hy1 : y₀.as.down.val = 1
        · have : y₀ = (hornLocData n hn).c1 := HornCat.ext (ULift.ext _ _ (Fin.ext hy1))
          rw [this]; exact (hornLocData n hn).col_c1
        · have : y₀ = (hornLocData n hn).c0 :=
            HornCat.ext (ULift.ext _ _ (Fin.ext (show y₀.as.down.val = 0 by omega)))
          rw [this]; exact (hornLocData n hn).col_c0
      have hcol_x_ge2 : 2 ≤ x₀.as.down.val →
          col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x₀ = x₀ := fun hge =>
        (hornLocData n hn).col_of_ne (fun h => by
          have := congrArg (fun w : HornCat n hn => w.as.down.val) h
          simp [hornLocData] at this; omega)
      have hcol_y_ge2 : 2 ≤ y₀.as.down.val →
          col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y₀ = y₀ := fun hge =>
        (hornLocData n hn).col_of_ne (fun h => by
          have := congrArg (fun w : HornCat n hn => w.as.down.val) h
          simp [hornLocData] at this; omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- Case 1: `a ≤ 1 ∧ b ≤ 1`
        rintro ⟨ha, hb⟩
        rw [ha_eq] at ha; rw [hb_eq] at hb
        have hcx := hcol_x_0 ha
        have hcy := hcol_y_0 hb
        haveI : IsIso (hornHom n
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x₀)
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y₀)).ι :=
          isIso_hornHom_iota_of_not_01n n hn _ _
            (by rw [hcy]; rintro ⟨_, h2⟩; simp [hornLocData] at h2; omega)
        haveI : IsIso ((jTildeModel n hn).map p₀ q₀) := by
          dsimp only [jTildeModel, jHorn, sHomCast, p₀, q₀]; infer_instance
        have hsubL : ∀ m, Subsingleton ((SimplicialCategory.sHom p₀ q₀).obj m) :=
          (hornLocData n hn).subsingleton_col0 hcx hcy
        have hsubD : ∀ m, Subsingleton
            ((SimplicialCategory.sHom ((jTildeModel n hn).obj p₀)
              ((jTildeModel n hn).obj q₀)).obj m) := by
          have hdx : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀) =
              (deltaLocData n hn).c0 := by rw [← col01_jHorn, hcx]; rfl
          have hdy : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀) =
              (deltaLocData n hn).c0 := by rw [← col01_jHorn, hcy]; rfl
          exact (deltaLocData n hn).subsingleton_col0 hdx hdy
        let xL0 : (SimplicialCategory.sHom p₀ q₀) _⦋0⦌ :=
          (sHomCast hcx.symm hcy.symm).app (op ⦋0⦌)
            ((eId SSet.{0} (hornLocData n hn).c0).app (op ⦋0⦌) PUnit.unit)
        let xD0 : (SimplicialCategory.sHom ((jTildeModel n hn).obj p₀)
            ((jTildeModel n hn).obj q₀)) _⦋0⦌ :=
          ((jTildeModel n hn).map p₀ q₀).app (op ⦋0⦌) xL0
        exact ⟨⟨isoL ≪≫ isoPt0OfSubsingleton hsubL xL0⟩,
          ⟨isoD ≪≫ isoPt0OfSubsingleton hsubD xD0⟩, hiso_of_model inferInstance⟩
      · -- Case 2: `2 ≤ a ∧ b ≤ 1`
        rintro ⟨ha, hb⟩
        rw [ha_eq] at ha; rw [hb_eq] at hb
        have hcx := hcol_x_ge2 ha
        have hcy := hcol_y_0 hb
        have hne0 : x₀ ≠ (hornLocData n hn).c0 := fun h => by
          have hval : x₀.as.down.val = 0 := congrArg (fun w : HornCat n hn => w.as.down.val) h
          omega
        have hEL : ∀ m, IsEmpty ((SimplicialCategory.sHom p₀ q₀).obj m) := fun m => by
          change IsEmpty ((col01 _ _ x₀ ⟶[SSet.{0}] col01 _ _ y₀).obj m)
          rw [hcx, hcy]; exact (hornLocData n hn).hEmpty0 x₀ hne0 m
        have hED : ∀ m, IsEmpty
            ((SimplicialCategory.sHom ((jTildeModel n hn).obj p₀)
              ((jTildeModel n hn).obj q₀)).obj m) := fun m => by
          have hdx : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀) =
              (jHorn n hn).obj x₀ := by rw [← col01_jHorn, hcx]
          have hdy : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀) =
              (deltaLocData n hn).c0 := by rw [← col01_jHorn, hcy]; rfl
          change IsEmpty ((col01 _ _ ((jHorn n hn).obj x₀) ⟶[SSet.{0}]
            col01 _ _ ((jHorn n hn).obj y₀)).obj m)
          rw [hdx, hdy]
          exact (deltaLocData n hn).hEmpty0 ((jHorn n hn).obj x₀)
            (fun h => hne0 (HornCat.ext (congrArg SimplicialThickening.as h))) m
        have hEL' : ∀ m, IsEmpty ((SimplicialCategory.sHom (inlLam.obj x) (inlLam.obj y)).obj m) :=
          fun m => ⟨fun s => (hEL m).false (isoL.hom.app m s)⟩
        have hED' : ∀ m, IsEmpty
            ((SimplicialCategory.sHom (jTilde.obj (inlLam.obj x))
              (jTilde.obj (inlLam.obj y))).obj m) :=
          fun m => ⟨fun s => (hED m).false (isoD.hom.app m s)⟩
        exact ⟨hEL', hED', isIso_of_isEmpty hEL' hED' _⟩
      · -- Case 3: `2 ≤ a ∧ 2 ≤ b`
        rintro ⟨ha, hb⟩
        rw [ha_eq] at ha; rw [hb_eq] at hb
        have hcx := hcol_x_ge2 ha
        have hcy := hcol_y_ge2 hb
        haveI : IsIso (hornHom n
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x₀)
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y₀)).ι :=
          isIso_hornHom_iota_of_not_01n n hn _ _ (by rw [hcx]; rintro ⟨h1, _⟩; omega)
        haveI : IsIso ((jTildeModel n hn).map p₀ q₀) := by
          dsimp only [jTildeModel, jHorn, sHomCast, p₀, q₀]; infer_instance
        have hdx : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀) =
            j.obj x := by rw [← col01_jHorn, hcx, hjx]; rfl
        have hdy : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀) =
            j.obj y := by rw [← col01_jHorn, hcy, hjy]; rfl
        let isoDM : SimplicialCategory.sHom ((jTildeModel n hn).obj p₀)
            ((jTildeModel n hn).obj q₀) ≅ SimplicialCategory.sHom (j.obj x) (j.obj y) :=
          eqToIso (by
            change (col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀)
              ⟶[SSet.{0}]
              col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀)) = _
            rw [hdx, hdy])
        exact ⟨⟨isoL ≪≫ asIso ((jTildeModel n hn).map p₀ q₀) ≪≫ isoDM⟩,
          ⟨isoD ≪≫ isoDM⟩, hiso_of_model inferInstance⟩
      · -- Case 4: `a ≤ 1 ∧ 2 ≤ b ∧ b < n`
        rintro ⟨ha, hb2, hbn⟩
        rw [ha_eq] at ha; rw [hb_eq] at hb2; rw [hb_eq] at hbn
        have hcx := hcol_x_0 ha
        have hcy := hcol_y_ge2 hb2
        haveI : IsIso (hornHom n
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x₀)
            (col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y₀)).ι :=
          isIso_hornHom_iota_of_not_01n n hn _ _ (by rw [hcy]; rintro ⟨_, h2⟩; omega)
        haveI : IsIso ((jTildeModel n hn).map p₀ q₀) := by
          dsimp only [jTildeModel, jHorn, sHomCast, p₀, q₀]; infer_instance
        have hdx : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀) =
            SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))) := by rw [← col01_jHorn, hcx]; rfl
        have hdy : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀) =
            j.obj y := by rw [← col01_jHorn, hcy, hjy]; rfl
        let isoDM : SimplicialCategory.sHom ((jTildeModel n hn).obj p₀)
            ((jTildeModel n hn).obj q₀) ≅
            SimplicialCategory.sHom
              (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1)))) (j.obj y) :=
          eqToIso (by
            change (col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀)
              ⟶[SSet.{0}]
              col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀)) = _
            rw [hdx, hdy])
        exact ⟨⟨isoL ≪≫ asIso ((jTildeModel n hn).map p₀ q₀) ≪≫ isoDM⟩,
          ⟨isoD ≪≫ isoDM⟩, hiso_of_model inferInstance⟩
      · -- Case 5: `a ≤ 1 ∧ b = n`
        rintro ⟨ha, hbn⟩
        rw [ha_eq] at ha; rw [hb_eq] at hbn
        have hcx : col01 (hornLocData n hn).c0 (hornLocData n hn).c1 x₀ =
            ⟨ULift.up (0 : Fin (n + 1))⟩ := hcol_x_0 ha
        have hcy : col01 (hornLocData n hn).c0 (hornLocData n hn).c1 y₀ =
            ⟨ULift.up (Fin.last n)⟩ := by
          rw [hcol_y_ge2 (by omega)]
          exact HornCat.ext (ULift.ext _ _ (Fin.ext hbn))
        have hdx : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀) =
            SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))) := by rw [← col01_jHorn, hcx]; rfl
        have hdy : col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀) =
            SimplicialThickening.mk (ULift.up (Fin.last n)) := by rw [← col01_jHorn, hcy]; rfl
        let eLM : SimplicialCategory.sHom p₀ q₀ ≅ ((hornHom0n n : SSet.{0})) :=
          eqToIso (by
            change ((hornHom n (col01 _ _ x₀) (col01 _ _ y₀) :
              (nerve _).Subcomplex) : SSet.{0}) = _
            rw [hcx, hcy]; rfl)
        let eDM : SimplicialCategory.sHom ((jTildeModel n hn).obj p₀)
            ((jTildeModel n hn).obj q₀) ≅
            SimplicialCategory.sHom
              (SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))))
              (SimplicialThickening.mk (ULift.up (Fin.last n))) :=
          eqToIso (by
            change (col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj x₀)
              ⟶[SSet.{0}]
              col01 (deltaLocData n hn).c0 (deltaLocData n hn).c1 ((jHorn n hn).obj y₀)) = _
            rw [hdx, hdy])
        refine ⟨isoL ≪≫ eLM, isoD ≪≫ eDM, ?_⟩
        calc (isoL ≪≫ eLM).inv ≫ jTilde.map (inlLam.obj x) (inlLam.obj y) ≫ (isoD ≪≫ eDM).hom
            = eLM.inv ≫ (isoL.inv ≫ jTilde.map (inlLam.obj x) (inlLam.obj y) ≫ isoD.hom) ≫
                eDM.hom := by simp [Category.assoc]
          _ = eLM.inv ≫ (jTildeModel n hn).map p₀ q₀ ≫ eDM.hom := by rw [hdiag]
          _ = (hornHom0n n).ι := by
              have hc : ∀ {x' y' : HornCat n hn} {u' v' : CDelta n}
                  (hx' : x' = ⟨ULift.up (0 : Fin (n + 1))⟩)
                  (hy' : y' = ⟨ULift.up (Fin.last n)⟩)
                  (hxu : (jHorn n hn).obj x' = u')
                  (hyv : (jHorn n hn).obj y' = v')
                  (hu0 : u' = SimplicialThickening.mk (ULift.up (0 : Fin (n + 1))))
                  (hv0 : v' = SimplicialThickening.mk (ULift.up (Fin.last n))),
                  (eqToIso (by
                    change ((hornHom n x' y' : (nerve _).Subcomplex) : SSet.{0}) = _
                    rw [hx', hy']; rfl)).inv ≫
                  ((hornHom n x' y').ι ≫ sHomCast hxu hyv) ≫
                  (eqToIso (by change (u' ⟶[SSet.{0}] v') = _; rw [hu0, hv0])).hom =
                  (hornHom0n n).ι := by
                intro x' y' u' v' hx' hy' hxu hyv hu0 hv0
                subst hx'; subst hy'; subst hxu; subst hyv; simp [sHomCast]; rfl
              exact hc hcx hcy (col01_jHorn n hn x₀) (col01_jHorn n hn y₀) hdx hdy

end OMA.P_mo_313279

theorem OMA.solution : type_of% @OMA.S_mo_313279.main :=
  OMA.P_mo_313279.main_proof
