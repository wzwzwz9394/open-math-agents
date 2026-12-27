import OMAStatements.S_mo_430222
import Mathlib

/-!
# Disproof of MO 430222 (Morally free toposes are free?)

Source: https://mathoverflow.net/questions/430222

We construct an explicit Grothendieck topos `ETopos := Sheaf JQ Type` on the small linear-order
site `(WithTop ℚ, JQ)` (where `⊤` is only covered by `⊤` and each `q : ℚ` is covered by `{r < q}`)
and prove:
1. `IsGrothendieckTopos ETopos` (by definition).
2. `¬ IsFreeTopos ETopos` via the equivalence-invariant property `HasCJPUnderNonInitial`
   (every non-initial subterminal object dominates a completely join-prime non-initial
   subterminal object), which holds in every presheaf topos `Cᵒᵖ ⥤ Type` but fails in `ETopos`
   at the representable subterminal `U (0 : ℚ)`.
3. `IsMorallyFree ETopos`: for every small site `(D, K)` and every finite-limit-preserving
   functor `G : ETopos ⥤ Sheaf K Type`, we construct an explicit left adjoint `RG K G` to
   `RG_right K G` (via the filtered quotient `PreR K G` over the subterminal sheaves
   `HSheaf K G x` followed by `K`-sheafification), prove `RG K G` preserves finite limits,
   establish `Subsingleton (f.inv ⟶ G.functor)` for all geometric morphisms `f`, and lift every
   natural transformation `f.inv ⟶ G.functor` through `counitNat : RG K G ⟶ G.functor`, giving
   a left adjoint to `forgetGeom (Sheaf K Type) ETopos`, then transport along category
   equivalence to every Grothendieck topos `F`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_430222

namespace MO430222Proof

noncomputable section

open OMA.S_mo_430222

private lemma sheaf_hom_ext {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    {X Y : Sheaf J Type} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  InducedCategory.hom_ext h

/-! ### Section 1: The site `(WithTop ℚ, JQ)` and its subterminal representables -/

private def JQProp (x : WithTop ℚ) (S : Sieve x) : Prop :=
  ∀ y : WithTop ℚ, (y < x ∨ x = ⊤) → ∀ h : y ≤ x, S.arrows (homOfLE h)

private def JQ : GrothendieckTopology (WithTop ℚ) where
  sieves x := {S : Sieve x | JQProp x S}
  top_mem' _ _ _ _ := trivial
  pullback_stable' {X Y} S f hS := by
    intro Z hZ hZY
    have hYX : Y ≤ X := leOfHom f
    have hZX : Z ≤ X := le_trans hZY hYX
    have hZ' : Z < X ∨ X = ⊤ := by
      rcases hZ with hlt | htop
      · exact Or.inl (lt_of_lt_of_le hlt hYX)
      · subst htop
        exact Or.inr (top_le_iff.mp hYX)
    have hmem := hS Z hZ' hZX
    have heq : homOfLE hZY ≫ f = homOfLE hZX := Subsingleton.elim _ _
    simpa [Sieve.pullback_apply, heq] using hmem
  transitive' {X} S hS R hR := by
    intro Z hZ hZX
    rcases hZ with hlt | htop
    · cases X with
      | top =>
        have hS1 : S.arrows (𝟙 (⊤ : WithTop ℚ)) := by
          have := hS ⊤ (Or.inr rfl) le_rfl
          simpa using this
        have hR1 := hR hS1 Z (Or.inr rfl) hZX
        simpa [Sieve.pullback_apply] using hR1
      | coe q =>
        cases Z with
        | top => exact (not_lt_of_ge le_top hlt).elim
        | coe r =>
          have hrq : r < q := WithTop.coe_lt_coe.mp hlt
          let m : ℚ := (r + q) / 2
          have hrm : r < m := by dsimp [m]; linarith
          have hmq : m < q := by dsimp [m]; linarith
          have hSm : S.arrows (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hmq))) :=
            hS (m : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hmq)) _
          have hRm := hR hSm (r : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hrm))
            (WithTop.coe_le_coe.mpr (le_of_lt hrm))
          have heq : homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hrm)) ≫
              homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hmq)) = homOfLE hZX :=
            Subsingleton.elim _ _
          simpa [Sieve.pullback_apply, heq] using hRm
    · subst htop
      have hS1 : S.arrows (𝟙 (⊤ : WithTop ℚ)) := by
        have := hS ⊤ (Or.inr rfl) le_rfl
        simpa using this
      have hR1 := hR hS1 Z (Or.inr rfl) hZX
      simpa [Sieve.pullback_apply] using hR1

private abbrev ETopos : Type 1 := Sheaf JQ Type

private def subSheafPsh (x : WithTop ℚ) : (WithTop ℚ)ᵒᵖ ⥤ Type where
  obj y := PLift (y.unop ≤ x)
  map f := TypeCat.ofHom fun h => PLift.up (le_trans (leOfHom f.unop) h.down)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma isSheaf_subSheafPsh (x : WithTop ℚ) : Presheaf.IsSheaf JQ (subSheafPsh x) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro y S hS fam _hfam
  have hyx : y ≤ x := by
    cases y with
    | top =>
      have h1 : S.arrows (𝟙 (⊤ : WithTop ℚ)) := by
        have := hS ⊤ (Or.inr rfl) le_rfl
        simpa using this
      exact (fam (𝟙 ⊤) h1).down
    | coe q =>
      cases x with
      | top => exact le_top
      | coe p =>
        apply WithTop.coe_le_coe.mpr
        by_contra hlt
        push Not at hlt
        let m : ℚ := (p + q) / 2
        have hpm : p < m := by dsimp [m]; linarith
        have hmq : m < q := by dsimp [m]; linarith
        have hSm : S.arrows (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hmq))) :=
          hS (m : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hmq)) _
        have hmp : m ≤ p := WithTop.coe_le_coe.mp (fam _ hSm).down
        linarith
  refine ⟨PLift.up hyx, ?_, ?_⟩
  · intro z _ _
    exact Subsingleton.elim (α := PLift (z ≤ x)) _ _
  · intro _ _
    exact Subsingleton.elim (α := PLift (y ≤ x)) _ _

private def U (x : WithTop ℚ) : ETopos :=
  ⟨subSheafPsh x, isSheaf_subSheafPsh x⟩

private def U_le {x y : WithTop ℚ} (h : x ≤ y) : U x ⟶ U y :=
  ⟨{ app := fun _ => TypeCat.ofHom fun a => PLift.up (le_trans a.down h)
     naturality := fun _ _ _ => rfl }⟩

private def sectionMap {X : ETopos} {x : WithTop ℚ} (s : X.obj.obj (op x)) : U x ⟶ X :=
  ⟨{ app := fun _ => TypeCat.ofHom fun a => X.obj.map (homOfLE a.down).op s
     naturality := fun _ _ f => by
       ext a
       change X.obj.map (homOfLE (le_trans (leOfHom f.unop) a.down)).op s =
         X.obj.map f (X.obj.map (homOfLE a.down).op s)
       have heq : (homOfLE (le_trans (leOfHom f.unop) a.down) : _ ⟶ x).op =
           (homOfLE a.down).op ≫ f :=
         Quiver.Hom.unop_inj (Subsingleton.elim _ _)
       rw [heq, Functor.map_comp_apply] }⟩

private lemma sectionMap_app_self {X : ETopos} {x : WithTop ℚ} (s : X.obj.obj (op x)) :
    (sectionMap s).hom.app (op x) ⟨le_rfl⟩ = s := by
  change X.obj.map (homOfLE (le_rfl : x ≤ x)).op s = s
  have heq : (homOfLE (le_rfl : x ≤ x)).op = 𝟙 (op x) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [heq, Functor.map_id_apply]

private lemma sectionMap_eq_of_hom {X : ETopos} {x : WithTop ℚ} (g : U x ⟶ X) :
    g = sectionMap (g.hom.app (op x) ⟨le_rfl⟩) := by
  apply sheaf_hom_ext
  ext y a
  rcases a with ⟨ha⟩
  exact NatTrans.naturality_apply g.hom (homOfLE ha).op (⟨le_rfl⟩ : (U x).obj.obj (op x))

private lemma sectionMap_comp {X Y : ETopos} {x : WithTop ℚ}
    (s : X.obj.obj (op x)) (g : X ⟶ Y) :
    sectionMap s ≫ g = sectionMap (g.hom.app (op x) s) := by
  rw [sectionMap_eq_of_hom (sectionMap s ≫ g)]
  congr 1
  change g.hom.app (op x) ((sectionMap s).hom.app (op x) ⟨le_rfl⟩) = g.hom.app (op x) s
  rw [sectionMap_app_self]

private lemma U_le_comp_sectionMap {X : ETopos} {x y : WithTop ℚ}
    (h : x ≤ y) (s : X.obj.obj (op y)) :
    U_le h ≫ sectionMap s = sectionMap (X.obj.map (homOfLE h).op s) := by
  rw [sectionMap_eq_of_hom (U_le h ≫ sectionMap s)]
  congr 1

/-! ### Section 2: `ETopos` is not a free topos -/

private def IsSubterminal {A : Type 1} [Category.{0} A] (X : A) : Prop :=
  ∀ (Y : A) (f g : Y ⟶ X), f = g

private def IsSubLub {A : Type 1} [Category.{0} A] (I : Type) (V : I → A) (W : A) : Prop :=
  IsSubterminal W ∧ (∀ i, IsSubterminal (V i)) ∧ (∀ i, Nonempty (V i ⟶ W)) ∧
    ∀ Z : A, IsSubterminal Z → (∀ i, Nonempty (V i ⟶ Z)) → Nonempty (W ⟶ Z)

private def IsCJP {A : Type 1} [Category.{0} A] (P : A) : Prop :=
  IsSubterminal P ∧ ¬ Nonempty (IsInitial P) ∧
    ∀ (I : Type) (V : I → A) (W : A), IsSubLub I V W →
      Nonempty (P ⟶ W) → ∃ i : I, Nonempty (P ⟶ V i)

private def HasCJPUnderNonInitial (A : Type 1) [Category.{0} A] : Prop :=
  ∀ W : A, IsSubterminal W → ¬ Nonempty (IsInitial W) →
    ∃ P : A, IsCJP P ∧ Nonempty (P ⟶ W)

private lemma isSubterminal_map_equiv {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (e : A ≌ B) {X : A} (hX : IsSubterminal X) : IsSubterminal (e.functor.obj X) := by
  intro Y f g
  have h1 : e.counitInv.app Y ≫ e.functor.map (e.inverse.map f ≫ e.unitInv.app X) = f := by
    simp [Functor.map_comp]
  have h2 : e.counitInv.app Y ≫ e.functor.map (e.inverse.map g ≫ e.unitInv.app X) = g := by
    simp [Functor.map_comp]
  rw [← h1, ← h2]
  exact congrArg (e.counitInv.app Y ≫ ·) (congrArg e.functor.map
    (hX (e.inverse.obj Y) (e.inverse.map f ≫ e.unitInv.app X)
      (e.inverse.map g ≫ e.unitInv.app X)))

private lemma not_isInitial_map_equiv {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (e : A ≌ B) {X : A} (hX : ¬ Nonempty (IsInitial X)) :
    ¬ Nonempty (IsInitial (e.functor.obj X)) := by
  rintro ⟨h⟩
  apply hX
  exact ⟨(IsInitial.isInitialObj e.inverse _ h).ofIso (e.unitIso.app X).symm⟩

private lemma hasCJPUnderNonInitial_of_equiv {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (e : A ≌ B) (hB : HasCJPUnderNonInitial B) : HasCJPUnderNonInitial A := by
  intro W hW hWni
  obtain ⟨Q, ⟨hQsub, hQni, hQcjp⟩, ⟨hQW⟩⟩ :=
    hB (e.functor.obj W) (isSubterminal_map_equiv e hW) (not_isInitial_map_equiv e hWni)
  refine ⟨e.inverse.obj Q, ⟨isSubterminal_map_equiv e.symm hQsub,
    not_isInitial_map_equiv e.symm hQni, ?_⟩, ⟨e.inverse.map hQW ≫ e.unitInv.app W⟩⟩
  intro I V W' ⟨hW'sub, hVsub, hVW', hW'lub⟩ ⟨hPW'⟩
  have hlubB : IsSubLub I (fun i => e.functor.obj (V i)) (e.functor.obj W') := by
    refine ⟨isSubterminal_map_equiv e hW'sub, fun i => isSubterminal_map_equiv e (hVsub i),
      fun i => ⟨e.functor.map (hVW' i).some⟩, ?_⟩
    intro Z hZ hVZ
    have hA : Nonempty (W' ⟶ e.inverse.obj Z) :=
      hW'lub (e.inverse.obj Z) (isSubterminal_map_equiv e.symm hZ)
        (fun i => ⟨e.unit.app (V i) ≫ e.inverse.map (hVZ i).some⟩)
    exact ⟨e.functor.map hA.some ≫ e.counit.app Z⟩
  have hQB : Nonempty (Q ⟶ e.functor.obj W') := ⟨e.counitInv.app Q ≫ e.functor.map hPW'⟩
  obtain ⟨i, ⟨hQV⟩⟩ := hQcjp I (fun i => e.functor.obj (V i)) (e.functor.obj W') hlubB hQB
  exact ⟨i, ⟨e.inverse.map hQV ≫ e.unitInv.app (V i)⟩⟩

private lemma psh_subsingleton_of_subterminal {D : Type} [SmallCategory D]
    {P : Dᵒᵖ ⥤ Type} (hP : IsSubterminal P) (d : D) : Subsingleton (P.obj (op d)) := by
  refine ⟨fun a b => ?_⟩
  have := hP (yoneda.obj d) (yonedaEquiv.symm a) (yonedaEquiv.symm b)
  exact yonedaEquiv.symm.injective this

private def pshPrincipal {D : Type} [SmallCategory D] (d : D) : Dᵒᵖ ⥤ Type where
  obj c := PLift (Nonempty (c.unop ⟶ d))
  map f := TypeCat.ofHom fun h => PLift.up ⟨f.unop ≫ h.down.some⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def pshEmpty (D : Type) [SmallCategory D] : Dᵒᵖ ⥤ Type where
  obj _ := PEmpty
  map _ := TypeCat.ofHom fun x => x.elim
  map_id _ := by ext x; exact x.elim
  map_comp _ _ := by ext x; exact x.elim

private lemma hasCJPUnderNonInitial_psh (D : Type) [SmallCategory D] :
    HasCJPUnderNonInitial (Dᵒᵖ ⥤ Type) := by
  intro W hW hWni
  have hex : ∃ d : D, Nonempty (W.obj (op d)) := by
    by_contra h
    push Not at h
    apply hWni
    refine ⟨IsInitial.ofUniqueHom (fun _ => {
      app := fun c => TypeCat.ofHom fun x => ((h c.unop).false x).elim
      naturality := fun c₁ _ _ => by ext x; exact ((h c₁.unop).false x).elim }) ?_⟩
    intro _ _
    ext c x
    exact ((h c.unop).false x).elim
  obtain ⟨d, ⟨wd⟩⟩ := hex
  have hPd_sub : IsSubterminal (pshPrincipal d) := by
    intro _ _ _
    ext c _
    exact Subsingleton.elim (α := PLift (Nonempty (c.unop ⟶ d))) _ _
  have hPd_ni : ¬ Nonempty (IsInitial (pshPrincipal d)) := by
    rintro ⟨hinit⟩
    have f : pshPrincipal d ⟶ pshEmpty D := hinit.to (pshEmpty D)
    exact (f.app (op d) (PLift.up ⟨𝟙 d⟩)).elim
  refine ⟨pshPrincipal d, ⟨hPd_sub, hPd_ni, ?_⟩, ⟨{
    app := fun _ => TypeCat.ofHom fun a => W.map a.down.some.op wd
    naturality := fun _ c₂ _ => by
      ext _
      have := psh_subsingleton_of_subterminal hW c₂.unop
      exact Subsingleton.elim _ _ }⟩⟩
  intro I V W' ⟨_hW'sub, hVsub, _hVW', hW'lub⟩ ⟨hPW'⟩
  let Un : Dᵒᵖ ⥤ Type := {
    obj := fun c => PLift (∃ i : I, Nonempty ((V i).obj c))
    map := fun f => TypeCat.ofHom fun h => PLift.up (by
      obtain ⟨i, ⟨v⟩⟩ := h.down
      exact ⟨i, ⟨(V i).map f v⟩⟩)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  have hUn_sub : IsSubterminal Un := by
    intro _ _ _
    ext _ _
    exact Subsingleton.elim _ _
  have hW'Un : Nonempty (W' ⟶ Un) :=
    hW'lub Un hUn_sub (fun i => ⟨{
      app := fun _ => TypeCat.ofHom fun v => PLift.up ⟨i, ⟨v⟩⟩
      naturality := fun _ _ _ => rfl }⟩)
  obtain ⟨i, ⟨vd⟩⟩ := ((hPW' ≫ hW'Un.some).app (op d) (PLift.up ⟨𝟙 d⟩)).down
  refine ⟨i, ⟨{
    app := fun _ => TypeCat.ofHom fun a => (V i).map a.down.some.op vd
    naturality := fun _ c₂ _ => by
      ext _
      have := psh_subsingleton_of_subterminal (hVsub i) c₂.unop
      exact Subsingleton.elim _ _ }⟩⟩

private lemma sheaf_subsingleton_of_subterminal {C : Type} [SmallCategory C]
    {J : GrothendieckTopology C} {P : Sheaf J Type} (hP : IsSubterminal P) (c : C) :
    Subsingleton (P.obj.obj (op c)) := by
  refine ⟨fun a b => ?_⟩
  let adj := sheafificationAdjunction J Type
  let fa : (presheafToSheaf J Type).obj (yoneda.obj c) ⟶ P :=
    (adj.homEquiv (yoneda.obj c) P).symm (yonedaEquiv.symm a)
  let fb : (presheafToSheaf J Type).obj (yoneda.obj c) ⟶ P :=
    (adj.homEquiv (yoneda.obj c) P).symm (yonedaEquiv.symm b)
  have hfab : fa = fb := hP _ fa fb
  have h1 : yonedaEquiv.symm a = yonedaEquiv.symm b :=
    (adj.homEquiv (yoneda.obj c) P).symm.injective hfab
  exact yonedaEquiv.symm.injective h1

private def emptySheaf : ETopos := by
  refine ⟨{
    obj := fun _ => PEmpty
    map := fun _ => TypeCat.ofHom fun x => x.elim
    map_id := fun _ => by ext x; exact x.elim
    map_comp := fun _ _ => by ext x; exact x.elim }, ?_⟩
  rw [isSheaf_iff_isSheaf_of_type]
  intro x S hS fam _
  cases x with
  | top =>
    have h1 : S.arrows (𝟙 (⊤ : WithTop ℚ)) := by
      have := hS ⊤ (Or.inr rfl) le_rfl
      simpa using this
    exact (fam (𝟙 ⊤) h1).elim
  | coe q =>
    have h1 : S.arrows (homOfLE (WithTop.coe_le_coe.mpr (show q - 1 ≤ q by linarith))) :=
      hS ((q - 1 : ℚ) : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr (by linarith))) _
    exact (fam _ h1).elim

private lemma U_isSubterminal (x : WithTop ℚ) : IsSubterminal (U x) := by
  intro _ _ _
  apply sheaf_hom_ext
  ext z _
  exact Subsingleton.elim (α := PLift (z.unop ≤ x)) _ _

private lemma not_hasCJPUnderNonInitial_ETopos : ¬ HasCJPUnderNonInitial ETopos := by
  intro hCJP
  have hU0_ni : ¬ Nonempty (IsInitial (U (0 : ℚ))) := by
    rintro ⟨hinit⟩
    have f : U (0 : ℚ) ⟶ emptySheaf := hinit.to emptySheaf
    exact (f.hom.app (op ((0 : ℚ) : WithTop ℚ)) ⟨le_rfl⟩).elim
  obtain ⟨P, ⟨hPsub, _hPni, hPcjp⟩, ⟨hPU0⟩⟩ := hCJP (U (0 : ℚ)) (U_isSubterminal _) hU0_ni
  have hPtop : IsEmpty (P.obj.obj (op (⊤ : WithTop ℚ))) := by
    refine ⟨fun p => ?_⟩
    have hle : (⊤ : WithTop ℚ) ≤ (0 : ℚ) := (hPU0.hom.app (op ⊤) p).down
    exact not_lt_of_ge hle (WithTop.coe_lt_top (0 : ℚ))
  let I : Type := {r : ℚ // ∃ q : ℚ, r < q ∧ Nonempty (P.obj.obj (op (q : WithTop ℚ)))}
  let V : I → ETopos := fun i => U (i.1 : WithTop ℚ)
  have hlub : IsSubLub I V P := by
    refine ⟨hPsub, fun _ => U_isSubterminal _, ?_, ?_⟩
    · rintro ⟨r, q, hrq, ⟨pq⟩⟩
      exact ⟨sectionMap (P.obj.map (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hrq))).op pq)⟩
    · intro Z hZ hVZ
      have hZ_at : ∀ q : ℚ, Nonempty (P.obj.obj (op (q : WithTop ℚ))) →
          Nonempty (Z.obj.obj (op (q : WithTop ℚ))) := by
        intro q ⟨pq⟩
        let S : Sieve (q : WithTop ℚ) := {
          arrows := fun {y} _ => y < (q : WithTop ℚ)
          downward_closed := fun hlt g => lt_of_le_of_lt (leOfHom g) hlt }
        have hSin : S ∈ JQ (q : WithTop ℚ) := by
          intro y hy _
          rcases hy with hlt | htop
          · exact hlt
          · exact (WithTop.coe_ne_top htop).elim
        have hfam_ex : ∀ ⦃y : WithTop ℚ⦄ (f : y ⟶ (q : WithTop ℚ)), S.arrows f →
            Nonempty (Z.obj.obj (op y)) := by
          intro y _ hy
          cases y with
          | top => exact (not_lt_of_ge le_top hy).elim
          | coe r =>
            have hrq : r < q := WithTop.coe_lt_coe.mp hy
            let idx : I := ⟨r, q, hrq, ⟨pq⟩⟩
            exact ⟨(hVZ idx).some.hom.app (op (r : WithTop ℚ)) ⟨le_rfl⟩⟩
        let fam : Presieve.FamilyOfElements Z.obj S.arrows :=
          fun _ f hf => (hfam_ex f hf).some
        have hcomp : fam.Compatible := by
          intro _ _ z _ _ _ _ _ _ _
          have := sheaf_subsingleton_of_subterminal hZ z
          exact Subsingleton.elim _ _
        exact ⟨(Z.property.isSheafFor S hSin).amalgamate fam hcomp⟩
      refine ⟨⟨{
        app := fun x => TypeCat.ofHom fun p => by
          cases x with
          | op x =>
            cases x with
            | top => exact (hPtop.false p).elim
            | coe q => exact (hZ_at q ⟨p⟩).some
        naturality := fun _ y _ => by
          ext _
          have := sheaf_subsingleton_of_subterminal hZ y.unop
          exact Subsingleton.elim _ _ }⟩⟩
  obtain ⟨⟨r, q, hrq, ⟨pq⟩⟩, ⟨hPr⟩⟩ := hPcjp I V P hlub ⟨𝟙 P⟩
  have hqr : (q : WithTop ℚ) ≤ (r : WithTop ℚ) := (hPr.hom.app (op (q : WithTop ℚ)) pq).down
  exact not_lt_of_ge (WithTop.coe_le_coe.mp hqr) hrq

private lemma not_isFreeTopos_ETopos : ¬ IsFreeTopos ETopos := by
  rintro ⟨D, _, _, ⟨e⟩⟩
  exact not_hasCJPUnderNonInitial_ETopos
    (hasCJPUnderNonInitial_of_equiv e (hasCJPUnderNonInitial_psh D))

/-! ### Section 3: `ETopos` is morally free -/

private lemma preserves_subterminal {E F : Type 1} [Category.{0} E] [Category.{0} F]
    [HasBinaryProducts E] (G : E ⥤ F) [PreservesFiniteLimits G]
    {X : E} (hX : IsSubterminal X) : IsSubterminal (G.obj X) := by
  have : PreservesLimit (pair X X) G := inferInstance
  have hlim : IsLimit (G.mapCone (limit.cone (pair X X))) :=
    isLimitOfPreserves G (limit.isLimit (pair X X))
  have hproj : prod.fst = (prod.snd : X ⨯ X ⟶ X) := hX (X ⨯ X) prod.fst prod.snd
  intro Y f g
  let coneY : Cone (pair X X ⋙ G) :=
    { pt := Y
      π := {
        app := fun j => match j with
          | ⟨WalkingPair.left⟩ => f
          | ⟨WalkingPair.right⟩ => g
        naturality := fun j₁ j₂ u => by
          cases j₁ with
          | mk j₁ =>
            cases j₂ with
            | mk j₂ =>
              have h := Discrete.eq_of_hom u
              subst h
              have hu : u = 𝟙 _ := Subsingleton.elim _ _
              subst hu
              simp } }
  let w : Y ⟶ G.obj (X ⨯ X) := hlim.lift coneY
  have hw1 : w ≫ G.map prod.fst = f := hlim.fac coneY ⟨WalkingPair.left⟩
  have hw2 : w ≫ G.map prod.snd = g := hlim.fac coneY ⟨WalkingPair.right⟩
  rw [← hw1, ← hw2, hproj]

private lemma preserves_terminal_nonempty {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    (G : ETopos ⥤ Sheaf K Type) [PreservesFiniteLimits G] (d : D) :
    Nonempty ((G.obj (U ⊤)).obj.obj (op d)) := by
  have hUtop : IsTerminal (U ⊤) := IsTerminal.ofUniqueHom
    (fun _ => ⟨{ app := fun _ => TypeCat.ofHom fun _ => PLift.up le_top,
                 naturality := fun _ _ _ => rfl }⟩)
    (fun _ _ => by
      apply sheaf_hom_ext
      ext x _
      exact Subsingleton.elim (α := PLift (x.unop ≤ ⊤)) _ _)
  have hGU : IsTerminal (G.obj (U ⊤)) := IsTerminal.isTerminalObj G (U ⊤) hUtop
  let Y : Sheaf K Type := (presheafToSheaf K Type).obj (yoneda.obj d)
  let m : Y ⟶ G.obj (U ⊤) := hGU.from Y
  let adj := sheafificationAdjunction K Type
  exact ⟨yonedaEquiv (adj.homEquiv (yoneda.obj d) (G.obj (U ⊤)) m)⟩

section SiteMorallyFree

variable {D : Type} [SmallCategory D] (K : GrothendieckTopology D)

private abbrev FTopos (K : GrothendieckTopology D) : Type 1 := Sheaf K Type

private def HProp (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) (d : D) : Prop :=
  x = ⊤ ∨ ∃ (S : Sieve d), S ∈ K d ∧ ∀ ⦃c : D⦄ (u : c ⟶ d), S.arrows u →
    ∃ r : ℚ, (r : WithTop ℚ) < x ∧
      Nonempty ((G.functor.obj (U (r : WithTop ℚ))).obj.obj (op c))

private lemma HProp_mono {G : LexOp ETopos (FTopos K)} {x y : WithTop ℚ} {d : D}
    (hxy : x ≤ y) (hx : HProp K G x d) : HProp K G y d := by
  rcases hx with rfl | ⟨S, hS, hcov⟩
  · exact Or.inl (top_le_iff.mp hxy)
  · exact Or.inr ⟨S, hS, fun _ u hu => by
      obtain ⟨r, hrx, hr⟩ := hcov u hu
      exact ⟨r, lt_of_lt_of_le hrx hxy, hr⟩⟩

private lemma HProp_pullback {G : LexOp ETopos (FTopos K)} {x : WithTop ℚ} {c d : D}
    (u : c ⟶ d) (hx : HProp K G x d) : HProp K G x c := by
  rcases hx with rfl | ⟨S, hS, hcov⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨S.pullback u, K.pullback_stable u hS, fun _ v hv => hcov (v ≫ u) hv⟩

private def HPsh (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) : Dᵒᵖ ⥤ Type where
  obj d := PLift (HProp K G x d.unop)
  map u := TypeCat.ofHom fun h => PLift.up (HProp_pullback K u.unop h.down)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma isSheaf_HPsh (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) :
    Presheaf.IsSheaf K (HPsh K G x) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro d T hT fam _
  have hd : HProp K G x d := by
    by_cases hx : x = ⊤
    · exact Or.inl hx
    · right
      let R : Sieve d := {
        arrows := fun {c} _ => ∃ r : ℚ, (r : WithTop ℚ) < x ∧
          Nonempty ((G.functor.obj (U (r : WithTop ℚ))).obj.obj (op c))
        downward_closed := fun ⟨r, hrx, ⟨v⟩⟩ w =>
          ⟨r, hrx, ⟨(G.functor.obj (U (r : WithTop ℚ))).obj.map w.op v⟩⟩ }
      refine ⟨R, K.transitive hT _ ?_, fun _ _ h => h⟩
      intro c u hu
      rcases (fam u hu).down with hx' | ⟨S, hS, hcov⟩
      · exact (hx hx').elim
      · exact K.superset_covering (fun {_} v hv => hcov v hv) hS
  refine ⟨PLift.up hd, ?_, ?_⟩
  · intro c _ _
    exact Subsingleton.elim (α := PLift (HProp K G x c)) _ _
  · intro _ _
    exact Subsingleton.elim (α := PLift (HProp K G x d)) _ _

private def HSheaf (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) : FTopos K :=
  ⟨HPsh K G x, isSheaf_HPsh K G x⟩

private def HSheaf_le (G : LexOp ETopos (FTopos K)) {x y : WithTop ℚ} (h : x ≤ y) :
    HSheaf K G x ⟶ HSheaf K G y :=
  ⟨{ app := fun _ => TypeCat.ofHom fun a => PLift.up (HProp_mono K h a.down)
     naturality := fun _ _ _ => rfl }⟩

private lemma GU_subterminal (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) :
    IsSubterminal (G.functor.obj (U x)) := by
  have := G.preservesFiniteLimits
  exact preserves_subterminal G.functor (U_isSubterminal x)

private lemma GU_subsingleton (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) (d : D) :
    Subsingleton ((G.functor.obj (U x)).obj.obj (op d)) :=
  sheaf_subsingleton_of_subterminal (GU_subterminal K G x) d

private def HSheaf_to_GU (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) :
    HSheaf K G x ⟶ G.functor.obj (U x) := by
  haveI := G.preservesFiniteLimits
  refine ⟨{
    app := fun d => TypeCat.ofHom fun h => by
      by_cases hx : x = ⊤
      · subst hx
        exact (preserves_terminal_nonempty G.functor d.unop).some
      · have hex : ∃ (S : Sieve d.unop), S ∈ K d.unop ∧ ∀ ⦃c : D⦄ (u : c ⟶ d.unop), S.arrows u →
            ∃ r : ℚ, (r : WithTop ℚ) < x ∧
              Nonempty ((G.functor.obj (U (r : WithTop ℚ))).obj.obj (op c)) :=
          h.down.resolve_left hx
        let S := hex.choose
        have hS : S ∈ K d.unop := hex.choose_spec.1
        have hcov := hex.choose_spec.2
        let fam : Presieve.FamilyOfElements (G.functor.obj (U x)).obj S.arrows :=
          fun c u hu =>
            let hrx := (hcov u hu).choose_spec.1
            let v := (hcov u hu).choose_spec.2.some
            (G.functor.map (U_le (le_of_lt hrx))).hom.app (op c) v
        have hcomp : fam.Compatible := by
          intro _ _ z _ _ _ _ _ _ _
          have := GU_subsingleton K G x z
          exact Subsingleton.elim _ _
        exact ((G.functor.obj (U x)).property.isSheafFor S hS).amalgamate fam hcomp
    naturality := fun _ d₂ _ => by
      ext _
      have := GU_subsingleton K G x d₂.unop
      exact Subsingleton.elim _ _ }⟩

private def GU_to_HSheaf (G : LexOp ETopos (FTopos K)) {r : ℚ} {x : WithTop ℚ}
    (hrx : (r : WithTop ℚ) < x) :
    G.functor.obj (U (r : WithTop ℚ)) ⟶ HSheaf K G x :=
  ⟨{ app := fun d => TypeCat.ofHom fun v =>
       PLift.up (Or.inr ⟨⊤, K.top_mem d.unop, fun _ u _ =>
         ⟨r, hrx, ⟨(G.functor.obj (U (r : WithTop ℚ))).obj.map u.op v⟩⟩⟩)
     naturality := fun _ _ _ => rfl }⟩

/-! #### Explicit left-exact filtered-colimit presheaf `PreR` and sheafification `RG` -/

private structure PreRData (G : LexOp ETopos (FTopos K)) (X : ETopos) (d : D) where
  x : WithTop ℚ
  hx : HProp K G x d
  s : X.obj.obj (op x)

private def PreRRel {G : LexOp ETopos (FTopos K)} {X : ETopos} {d : D}
    (a b : PreRData K G X d) : Prop :=
  ∃ (z : WithTop ℚ) (_hz : HProp K G z d) (hza : z ≤ a.x) (hzb : z ≤ b.x),
    X.obj.map (homOfLE hza).op a.s = X.obj.map (homOfLE hzb).op b.s

private lemma preRRel_equivalence (G : LexOp ETopos (FTopos K)) (X : ETopos) (d : D) :
    Equivalence (PreRRel (K := K) (G := G) (X := X) (d := d)) where
  refl a := ⟨a.x, a.hx, le_rfl, le_rfl, rfl⟩
  symm := by
    rintro a b ⟨z, hz, hza, hzb, h⟩
    exact ⟨z, hz, hzb, hza, h.symm⟩
  trans := by
    rintro a b c ⟨z₁, hz₁, hz₁a, hz₁b, h₁⟩ ⟨z₂, hz₂, hz₂b, hz₂c, h₂⟩
    let z : WithTop ℚ := min z₁ z₂
    have hz : HProp K G z d := by
      rcases min_cases z₁ z₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simpa [z, hm]
    have hzz₁ : z ≤ z₁ := min_le_left _ _
    have hzz₂ : z ≤ z₂ := min_le_right _ _
    refine ⟨z, hz, le_trans hzz₁ hz₁a, le_trans hzz₂ hz₂c, ?_⟩
    have e1 : (homOfLE (le_trans hzz₁ hz₁a)).op = (homOfLE hz₁a).op ≫ (homOfLE hzz₁).op :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have e2 : (homOfLE (le_trans hzz₁ hz₁b)).op = (homOfLE hz₁b).op ≫ (homOfLE hzz₁).op :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have e3 : (homOfLE (le_trans hzz₂ hz₂b)).op = (homOfLE hz₂b).op ≫ (homOfLE hzz₂).op :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have e4 : (homOfLE (le_trans hzz₂ hz₂c)).op = (homOfLE hz₂c).op ≫ (homOfLE hzz₂).op :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have e23 : (homOfLE (le_trans hzz₁ hz₁b) : z ⟶ b.x).op =
        (homOfLE (le_trans hzz₂ hz₂b)).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [e1, Functor.map_comp_apply, h₁, ← Functor.map_comp_apply, ← e2, e23, e3,
      Functor.map_comp_apply, h₂, ← Functor.map_comp_apply, ← e4]

private abbrev preRSetoid (G : LexOp ETopos (FTopos K)) (X : ETopos) (d : D) :
    Setoid (PreRData K G X d) :=
  ⟨PreRRel (K := K), preRRel_equivalence K G X d⟩

private abbrev PreRObj (G : LexOp ETopos (FTopos K)) (X : ETopos) (d : D) : Type :=
  Quotient (preRSetoid K G X d)

private def PreR (G : LexOp ETopos (FTopos K)) : ETopos ⥤ (Dᵒᵖ ⥤ Type) where
  obj X := {
    obj := fun d => PreRObj K G X d.unop
    map := fun {_ d₂} u => TypeCat.ofHom <| Quotient.lift
      (fun a => Quotient.mk (preRSetoid K G X d₂.unop)
        ⟨a.x, HProp_pullback K u.unop a.hx, a.s⟩)
      (by
        rintro a b ⟨z, hz, hza, hzb, h⟩
        exact Quotient.sound ⟨z, HProp_pullback K u.unop hz, hza, hzb, h⟩)
    map_id := fun _ => by
      ext q
      induction q using Quotient.ind with
      | _ a => rfl
    map_comp := fun _ _ => by
      ext q
      induction q using Quotient.ind with
      | _ a => rfl }
  map {_ Y} f := {
    app := fun d => TypeCat.ofHom <| Quotient.lift
      (fun a => Quotient.mk (preRSetoid K G Y d.unop)
        ⟨a.x, a.hx, f.hom.app (op a.x) a.s⟩)
      (by
        rintro a b ⟨z, hz, hza, hzb, h⟩
        apply Quotient.sound
        refine ⟨z, hz, hza, hzb, ?_⟩
        have h1 := NatTrans.naturality_apply f.hom (homOfLE hza).op a.s
        have h2 := NatTrans.naturality_apply f.hom (homOfLE hzb).op b.s
        rw [← h1, ← h2, h])
    naturality := fun _ _ _ => by
      ext q
      induction q using Quotient.ind with
      | _ a => rfl }
  map_id _ := by
    ext _ q
    induction q using Quotient.ind with
    | _ a => rfl
  map_comp _ _ := by
    ext _ q
    induction q using Quotient.ind with
    | _ a => rfl

private lemma preR_preservesFiniteLimits (G : LexOp ETopos (FTopos K)) :
    PreservesFiniteLimits (PreR K G) := by
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (PreR K G) := by
    refine ⟨fun {J} => ?_⟩
    apply preservesLimit_of_preserves_limit_cone (limit.isLimit J)
    have hterm : IsTerminal (limit J) :=
      IsTerminal.ofUniqueHom (fun X => limit.lift J ⟨X, ⟨fun j => j.as.elim, fun j => j.as.elim⟩⟩)
        (fun _ _ => limit.hom_ext (fun j => j.as.elim))
    have huniq : ∀ x : WithTop ℚ, Unique ((limit J).obj.obj (op x)) := by
      intro x
      have htermP : IsTerminal ((sheafToPresheaf JQ Type).obj (limit J)) :=
        IsTerminal.isTerminalObj (sheafToPresheaf JQ Type) (limit J) hterm
      have htermX : IsTerminal ((limit J).obj.obj (op x)) :=
        IsTerminal.isTerminalObj ((evaluation (WithTop ℚ)ᵒᵖ Type).obj (op x)) _ htermP
      exact ⟨⟨htermX.from PUnit PUnit.unit⟩, fun a => by
        have h1 : TypeCat.ofHom (fun _ : PUnit => a) = htermX.from PUnit := htermX.hom_ext _ _
        exact congr_arg (fun f => f PUnit.unit) h1⟩
    have huniqPre : ∀ d : D, Unique (PreRObj K G (limit J) d) := by
      intro d
      refine ⟨⟨Quotient.mk (preRSetoid K G (limit J) d)
        ⟨⊤, Or.inl rfl, (huniq ⊤).default⟩⟩, fun q => ?_⟩
      induction q using Quotient.ind with
      | _ a =>
        apply Quotient.sound
        refine ⟨a.x, a.hx, le_rfl, le_top, ?_⟩
        exact ((huniq a.x).uniq _).trans ((huniq a.x).uniq _).symm
    have htermPre : IsTerminal ((PreR K G).obj (limit J)) :=
      IsTerminal.ofUniqueHom
        (fun _ => {
          app := fun d => TypeCat.ofHom fun _ => (huniqPre d.unop).default
          naturality := fun _ d₂ _ => by
            ext _
            exact ((huniqPre d₂.unop).uniq _).trans ((huniqPre d₂.unop).uniq _).symm })
        (fun _ _ => by
          ext d _
          exact (huniqPre d.unop).uniq _)
    exact {
      lift := fun s => htermPre.from s.pt
      fac := fun _ j => j.as.elim
      uniq := fun _ m _ => htermPre.hom_ext m _ }
  have : PreservesLimitsOfShape WalkingCospan (PreR K G) := by
    refine ⟨fun {J} => ?_⟩
    apply preservesLimit_of_preserves_limit_cone (limit.isLimit J)
    let P := limit J
    let X₁ := J.obj WalkingCospan.left
    let X₂ := J.obj WalkingCospan.right
    let X₃ := J.obj WalkingCospan.one
    let f : X₁ ⟶ X₃ := J.map WalkingCospan.Hom.inl
    let g : X₂ ⟶ X₃ := J.map WalkingCospan.Hom.inr
    let π₁ : P ⟶ X₁ := limit.π J WalkingCospan.left
    let π₂ : P ⟶ X₂ := limit.π J WalkingCospan.right
    have hptLim : ∀ x : WithTop ℚ,
        IsLimit (((evaluation (WithTop ℚ)ᵒᵖ Type).obj (op x)).mapCone
          ((sheafToPresheaf JQ Type).mapCone (limit.cone J))) :=
      fun x => isLimitOfPreserves ((evaluation (WithTop ℚ)ᵒᵖ Type).obj (op x))
        (isLimitOfPreserves (sheafToPresheaf JQ Type) (limit.isLimit J))
    have hpb_ex : ∀ (x : WithTop ℚ) (a₁ : X₁.obj.obj (op x)) (a₂ : X₂.obj.obj (op x)),
        f.hom.app (op x) a₁ = g.hom.app (op x) a₂ →
        ∃! c : P.obj.obj (op x), π₁.hom.app (op x) c = a₁ ∧ π₂.hom.app (op x) c = a₂ := by
      intro x a₁ a₂ hfg
      let cCone : Cone (J ⋙ sheafToPresheaf JQ Type ⋙
          (evaluation (WithTop ℚ)ᵒᵖ Type).obj (op x)) := {
        pt := PUnit
        π := {
          app := fun j => match j with
            | WalkingCospan.left => TypeCat.ofHom fun _ => a₁
            | WalkingCospan.right => TypeCat.ofHom fun _ => a₂
            | WalkingCospan.one => TypeCat.ofHom fun _ => f.hom.app (op x) a₁
          naturality := fun j₁ j₂ u => by
            ext _
            rcases u with ⟨⟩ | ⟨⟩ | ⟨⟩
            · cases j₁ with
              | none => simp
              | some p => cases p <;> simp
            · simp [f]
            · simpa [g] using hfg } }
      let c : P.obj.obj (op x) := ((hptLim x).lift cCone) PUnit.unit
      have hc1 : π₁.hom.app (op x) c = a₁ := by
        have := congr_arg (fun φ => φ PUnit.unit) ((hptLim x).fac cCone WalkingCospan.left)
        exact this
      have hc2 : π₂.hom.app (op x) c = a₂ := by
        have := congr_arg (fun φ => φ PUnit.unit) ((hptLim x).fac cCone WalkingCospan.right)
        exact this
      refine ⟨c, ⟨hc1, hc2⟩, fun c' ⟨hc'1, hc'2⟩ => ?_⟩
      have hu := (hptLim x).uniq cCone (TypeCat.ofHom fun _ => c') (fun j => by
        ext _
        cases j with
        | none =>
          have hπ3 : (limit.π J WalkingCospan.one).hom.app (op x) c' =
              f.hom.app (op x) (π₁.hom.app (op x) c') := by
            have := congr_arg (fun m : P ⟶ X₃ => m.hom.app (op x) c')
              (limit.w J WalkingCospan.Hom.inl)
            exact this.symm
          change (limit.π J WalkingCospan.one).hom.app (op x) c' = f.hom.app (op x) a₁
          rw [hπ3, hc'1]
        | some p =>
          cases p with
          | left => exact hc'1
          | right => exact hc'2)
      exact congr_arg (fun φ => φ PUnit.unit) hu
    have hinj : ∀ (d : Dᵒᵖ) (p₁ p₂ : PreRObj K G P d.unop),
        ((PreR K G).map π₁).app d p₁ = ((PreR K G).map π₁).app d p₂ →
        ((PreR K G).map π₂).app d p₁ = ((PreR K G).map π₂).app d p₂ → p₁ = p₂ := by
      intro d p₁ p₂ hp1 hp2
      induction p₁ using Quotient.ind with
      | _ b₁ =>
        induction p₂ using Quotient.ind with
        | _ b₂ =>
          obtain ⟨z₁, hz₁, hz₁1, hz₁2, he1⟩ := Quotient.exact hp1
          obtain ⟨z₂, hz₂, hz₂1, hz₂2, he2⟩ := Quotient.exact hp2
          let z := min z₁ z₂
          have hz : HProp K G z d.unop := by
            rcases min_cases z₁ z₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simpa [z, hm]
          have hzb1 : z ≤ b₁.x := le_trans (min_le_left _ _) hz₁1
          have hzb2 : z ≤ b₂.x := le_trans (min_le_left _ _) hz₁2
          apply Quotient.sound
          refine ⟨z, hz, hzb1, hzb2, ?_⟩
          have hπ1_eq : π₁.hom.app (op z) (P.obj.map (homOfLE hzb1).op b₁.s) =
              π₁.hom.app (op z) (P.obj.map (homOfLE hzb2).op b₂.s) := by
            have n1 := NatTrans.naturality_apply π₁.hom (homOfLE hzb1).op b₁.s
            have n2 := NatTrans.naturality_apply π₁.hom (homOfLE hzb2).op b₂.s
            rw [n1, n2]
            have e1 : (homOfLE hzb1).op =
                (homOfLE hz₁1).op ≫ (homOfLE (min_le_left z₁ z₂)).op :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            have e2 : (homOfLE hzb2).op =
                (homOfLE hz₁2).op ≫ (homOfLE (min_le_left z₁ z₂)).op :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            rw [e1, e2, Functor.map_comp_apply, Functor.map_comp_apply, he1]
          have hπ2_eq : π₂.hom.app (op z) (P.obj.map (homOfLE hzb1).op b₁.s) =
              π₂.hom.app (op z) (P.obj.map (homOfLE hzb2).op b₂.s) := by
            have n1 := NatTrans.naturality_apply π₂.hom (homOfLE hzb1).op b₁.s
            have n2 := NatTrans.naturality_apply π₂.hom (homOfLE hzb2).op b₂.s
            rw [n1, n2]
            have e1 : (homOfLE hzb1).op =
                (homOfLE hz₂1).op ≫ (homOfLE (min_le_right z₁ z₂)).op :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            have e2 : (homOfLE hzb2).op =
                (homOfLE hz₂2).op ≫ (homOfLE (min_le_right z₁ z₂)).op :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            rw [e1, e2, Functor.map_comp_apply, Functor.map_comp_apply, he2]
          have hfg_z : f.hom.app (op z) (π₁.hom.app (op z) (P.obj.map (homOfLE hzb1).op b₁.s)) =
              g.hom.app (op z) (π₂.hom.app (op z) (P.obj.map (homOfLE hzb1).op b₁.s)) :=
            congr_arg (fun m : P ⟶ X₃ => m.hom.app (op z) _)
              ((limit.w J WalkingCospan.Hom.inl).trans (limit.w J WalkingCospan.Hom.inr).symm)
          exact (hpb_ex z _ _ hfg_z).unique ⟨rfl, rfl⟩ ⟨hπ1_eq.symm, hπ2_eq.symm⟩
    have hex_pt : ∀ (d : Dᵒᵖ) (q₁ : PreRObj K G X₁ d.unop) (q₂ : PreRObj K G X₂ d.unop),
        ((PreR K G).map f).app d q₁ = ((PreR K G).map g).app d q₂ →
        ∃ p : PreRObj K G P d.unop,
          ((PreR K G).map π₁).app d p = q₁ ∧ ((PreR K G).map π₂).app d p = q₂ := by
      intro d q₁ q₂ hq
      induction q₁ using Quotient.ind with
      | _ a₁ =>
        induction q₂ using Quotient.ind with
        | _ a₂ =>
          obtain ⟨x₀, hx₀H, hle₁, hle₂, heq3⟩ := Quotient.exact hq
          have heq3' : f.hom.app (op x₀) (X₁.obj.map (homOfLE hle₁).op a₁.s) =
              g.hom.app (op x₀) (X₂.obj.map (homOfLE hle₂).op a₂.s) := by
            have hf1 := NatTrans.naturality_apply f.hom (homOfLE hle₁).op a₁.s
            have hg2 := NatTrans.naturality_apply g.hom (homOfLE hle₂).op a₂.s
            rw [hf1, hg2, heq3]
          obtain ⟨c, ⟨hc1, hc2⟩, _⟩ := hpb_ex x₀ _ _ heq3'
          refine ⟨Quotient.mk (preRSetoid K G P d.unop) ⟨x₀, hx₀H, c⟩, ?_, ?_⟩
          · apply Quotient.sound
            refine ⟨x₀, hx₀H, le_rfl, hle₁, ?_⟩
            have hid : (homOfLE (le_rfl : x₀ ≤ x₀)).op = 𝟙 (op x₀) :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            rw [hid, Functor.map_id_apply]
            exact hc1
          · apply Quotient.sound
            refine ⟨x₀, hx₀H, le_rfl, hle₂, ?_⟩
            have hid : (homOfLE (le_rfl : x₀ ≤ x₀)).op = 𝟙 (op x₀) :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            rw [hid, Functor.map_id_apply]
            exact hc2
    have hcompat : ∀ (s : Cone (J ⋙ PreR K G)) (d : Dᵒᵖ) (y : s.pt.obj d),
        ((PreR K G).map f).app d ((s.π.app WalkingCospan.left).app d y) =
        ((PreR K G).map g).app d ((s.π.app WalkingCospan.right).app d y) := by
      intro s d y
      have h1 := congr_arg (fun η => η.app d y) (s.w WalkingCospan.Hom.inl)
      have h2 := congr_arg (fun η => η.app d y) (s.w WalkingCospan.Hom.inr)
      exact h1.trans h2.symm
    let liftFun : ∀ (s : Cone (J ⋙ PreR K G)) (d : Dᵒᵖ) (y : s.pt.obj d),
        PreRObj K G P d.unop := fun s d y =>
      (hex_pt d ((s.π.app WalkingCospan.left).app d y)
        ((s.π.app WalkingCospan.right).app d y) (hcompat s d y)).choose
    have hlift_spec : ∀ (s : Cone (J ⋙ PreR K G)) (d : Dᵒᵖ) (y : s.pt.obj d),
        ((PreR K G).map π₁).app d (liftFun s d y) = (s.π.app WalkingCospan.left).app d y ∧
        ((PreR K G).map π₂).app d (liftFun s d y) = (s.π.app WalkingCospan.right).app d y :=
      fun s d y => (hex_pt d _ _ (hcompat s d y)).choose_spec
    refine {
      lift := fun s => {
        app := fun d => TypeCat.ofHom fun y => liftFun s d y
        naturality := fun d₁ d₂ u => by
          ext y
          apply hinj d₂
          · have h1 := (hlift_spec s d₁ y).1
            have h2 := (hlift_spec s d₂ (s.pt.map u y)).1
            have hn1 := NatTrans.naturality_apply ((PreR K G).map π₁) u (liftFun s d₁ y)
            have hn2 : (s.π.app WalkingCospan.left).app d₂ (s.pt.map u y) =
                ((PreR K G).obj X₁).map u ((s.π.app WalkingCospan.left).app d₁ y) :=
              NatTrans.naturality_apply (s.π.app WalkingCospan.left) u y
            change ((PreR K G).map π₁).app d₂ (liftFun s d₂ (s.pt.map u y)) =
              ((PreR K G).map π₁).app d₂ (((PreR K G).obj P).map u (liftFun s d₁ y))
            rw [h2, hn2, ← h1, ← hn1]
          · have h1 := (hlift_spec s d₁ y).2
            have h2 := (hlift_spec s d₂ (s.pt.map u y)).2
            have hn1 := NatTrans.naturality_apply ((PreR K G).map π₂) u (liftFun s d₁ y)
            have hn2 : (s.π.app WalkingCospan.right).app d₂ (s.pt.map u y) =
                ((PreR K G).obj X₂).map u ((s.π.app WalkingCospan.right).app d₁ y) :=
              NatTrans.naturality_apply (s.π.app WalkingCospan.right) u y
            change ((PreR K G).map π₂).app d₂ (liftFun s d₂ (s.pt.map u y)) =
              ((PreR K G).map π₂).app d₂ (((PreR K G).obj P).map u (liftFun s d₁ y))
            rw [h2, hn2, ← h1, ← hn1] }
      fac := fun s j => by
        cases j with
        | none =>
          have hw := limit.w J WalkingCospan.Hom.inl
          have h1 : (PreR K G).map (limit.π J WalkingCospan.one) =
              (PreR K G).map π₁ ≫ (PreR K G).map f := by
            rw [← (PreR K G).map_comp]; exact congrArg (PreR K G).map hw.symm
          ext d y
          have hl := (hlift_spec s d y).1
          have hsw := congr_arg (fun η => η.app d y) (s.w WalkingCospan.Hom.inl)
          change ((PreR K G).map (limit.π J WalkingCospan.one)).app d (liftFun s d y) = _
          rw [h1]
          change ((PreR K G).map f).app d (((PreR K G).map π₁).app d (liftFun s d y)) = _
          rw [hl]
          exact hsw
        | some p =>
          cases p with
          | left => ext d y; exact (hlift_spec s d y).1
          | right => ext d y; exact (hlift_spec s d y).2
      uniq := fun s m hm => by
        ext d y
        apply hinj d
        · have hm1 := congr_arg (fun η => η.app d y) (hm WalkingCospan.left)
          exact hm1.trans (hlift_spec s d y).1.symm
        · have hm2 := congr_arg (fun η => η.app d y) (hm WalkingCospan.right)
          exact hm2.trans (hlift_spec s d y).2.symm }
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks (PreR K G)

private def RG (G : LexOp ETopos (FTopos K)) : ETopos ⥤ FTopos K :=
  PreR K G ⋙ presheafToSheaf K Type

private lemma rg_preservesFiniteLimits (G : LexOp ETopos (FTopos K)) :
    PreservesFiniteLimits (RG K G) := by
  have := preR_preservesFiniteLimits K G
  exact comp_preservesFiniteLimits (PreR K G) (presheafToSheaf K Type)

private def RG_right_psh (G : LexOp ETopos (FTopos K)) (Y : FTopos K) :
    (WithTop ℚ)ᵒᵖ ⥤ Type where
  obj x := HSheaf K G x.unop ⟶ Y
  map f := TypeCat.ofHom fun φ => HSheaf_le K G (leOfHom f.unop) ≫ φ
  map_id _ := by ext φ; rfl
  map_comp _ _ := by ext φ; rfl

private lemma sheaf_ext_of_cover {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    {Y : Sheaf J Type} {d : C} {T : Sieve d} (hT : T ∈ J d)
    {a b : Y.obj.obj (op d)}
    (h : ∀ ⦃c : C⦄ (u : c ⟶ d), T.arrows u → Y.obj.map u.op a = Y.obj.map u.op b) :
    a = b :=
  (Y.property.isSheafFor T hT).isSeparatedFor (fun _ u _ => Y.obj.map u.op a) a b
    (fun _ _ _ => rfl) (fun _ u hu => (h u hu).symm)

private lemma rgRight_fam_eq {G : LexOp ETopos (FTopos K)} {Y : FTopos K} {q : ℚ}
    {S : Sieve (q : WithTop ℚ)} (hS : S ∈ JQ (q : WithTop ℚ))
    {fam : Presieve.FamilyOfElements (RG_right_psh K G Y) S.arrows}
    (hcomp : fam.Compatible) {r₁ r₂ : ℚ} (hr₁ : r₁ < q) (hr₂ : r₂ < q) {c : D}
    (h₁ : HProp K G (r₁ : WithTop ℚ) c) (h₂ : HProp K G (r₂ : WithTop ℚ) c) :
    (fam (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hr₁)))
      (hS (r₁ : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hr₁))
        (WithTop.coe_le_coe.mpr (le_of_lt hr₁)))).hom.app (op c) ⟨h₁⟩ =
    (fam (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hr₂)))
      (hS (r₂ : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hr₂))
        (WithTop.coe_le_coe.mpr (le_of_lt hr₂)))).hom.app (op c) ⟨h₂⟩ := by
  let m : ℚ := max r₁ r₂
  have hmq : m < q := max_lt hr₁ hr₂
  have hr₁m : (r₁ : WithTop ℚ) ≤ m := WithTop.coe_le_coe.mpr (le_max_left _ _)
  have hr₂m : (r₂ : WithTop ℚ) ≤ m := WithTop.coe_le_coe.mpr (le_max_right _ _)
  have hS₁ := hS (r₁ : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hr₁))
    (WithTop.coe_le_coe.mpr (le_of_lt hr₁))
  have hS₂ := hS (r₂ : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hr₂))
    (WithTop.coe_le_coe.mpr (le_of_lt hr₂))
  have hSm := hS (m : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hmq))
    (WithTop.coe_le_coe.mpr (le_of_lt hmq))
  have hc1 : fam _ hS₁ = HSheaf_le K G hr₁m ≫ fam _ hSm := by
    have hc := hcomp (𝟙 _) (homOfLE hr₁m) hS₁ hSm (Subsingleton.elim _ _)
    rw [op_id, Functor.map_id_apply] at hc
    exact hc
  have hc2 : fam _ hS₂ = HSheaf_le K G hr₂m ≫ fam _ hSm := by
    have hc := hcomp (𝟙 _) (homOfLE hr₂m) hS₂ hSm (Subsingleton.elim _ _)
    rw [op_id, Functor.map_id_apply] at hc
    exact hc
  rw [hc1, hc2]
  rfl

private def rgRight_famOn {G : LexOp ETopos (FTopos K)} {Y : FTopos K} {q : ℚ}
    {S : Sieve (q : WithTop ℚ)} (hS : S ∈ JQ (q : WithTop ℚ))
    (fam : Presieve.FamilyOfElements (RG_right_psh K G Y) S.arrows)
    (d : D) (T : Sieve d)
    (hcov : ∀ ⦃c : D⦄ (u : c ⟶ d), T.arrows u →
      ∃ r : ℚ, (r : WithTop ℚ) < q ∧
        Nonempty ((G.functor.obj (U (r : WithTop ℚ))).obj.obj (op c))) :
    Presieve.FamilyOfElements Y.obj T.arrows := fun c u hu =>
  let r := (hcov u hu).choose
  have hrq : r < q := WithTop.coe_lt_coe.mp (hcov u hu).choose_spec.1
  let m : ℚ := (r + q) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  have hSm := hS (m : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hmq))
    (WithTop.coe_le_coe.mpr (le_of_lt hmq))
  have hmH : HProp K G (m : WithTop ℚ) c :=
    Or.inr ⟨⊤, K.top_mem c, fun _ w _ =>
      ⟨r, WithTop.coe_lt_coe.mpr hrm,
        ⟨(G.functor.obj (U (r : WithTop ℚ))).obj.map w.op
          (hcov u hu).choose_spec.2.some⟩⟩⟩
  (fam _ hSm).hom.app (op c) ⟨hmH⟩

private lemma rgRight_famOn_eq {G : LexOp ETopos (FTopos K)} {Y : FTopos K} {q : ℚ}
    {S : Sieve (q : WithTop ℚ)} (hS : S ∈ JQ (q : WithTop ℚ))
    {fam : Presieve.FamilyOfElements (RG_right_psh K G Y) S.arrows}
    (hcomp : fam.Compatible) {d : D} {T : Sieve d}
    {hcov : ∀ ⦃c : D⦄ (u : c ⟶ d), T.arrows u →
      ∃ r : ℚ, (r : WithTop ℚ) < q ∧
        Nonempty ((G.functor.obj (U (r : WithTop ℚ))).obj.obj (op c))}
    {c : D} (u : c ⟶ d) (hu : T.arrows u)
    {r : ℚ} (hrq : r < q) (hr : HProp K G (r : WithTop ℚ) c) :
    rgRight_famOn K hS fam d T hcov u hu =
      (fam (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hrq)))
        (hS (r : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hrq))
          (WithTop.coe_le_coe.mpr (le_of_lt hrq)))).hom.app (op c) ⟨hr⟩ := by
  have hmq : ((hcov u hu).choose + q) / 2 < q := by
    have := WithTop.coe_lt_coe.mp (hcov u hu).choose_spec.1
    linarith
  exact rgRight_fam_eq K hS hcomp hmq hrq _ hr

private lemma rgRight_famOn_compat {G : LexOp ETopos (FTopos K)} {Y : FTopos K} {q : ℚ}
    {S : Sieve (q : WithTop ℚ)} (hS : S ∈ JQ (q : WithTop ℚ))
    {fam : Presieve.FamilyOfElements (RG_right_psh K G Y) S.arrows}
    (hcomp : fam.Compatible) (d : D) (T : Sieve d)
    (hcov : ∀ ⦃c : D⦄ (u : c ⟶ d), T.arrows u →
      ∃ r : ℚ, (r : WithTop ℚ) < q ∧
        Nonempty ((G.functor.obj (U (r : WithTop ℚ))).obj.obj (op c))) :
    (rgRight_famOn K hS fam d T hcov).Compatible := by
  intro c₁ c₂ b w₁ w₂ u₁ u₂ hu₁ hu₂ _
  let r₁ := (hcov u₁ hu₁).choose
  let r₂ := (hcov u₂ hu₂).choose
  have hr₁q : r₁ < q := WithTop.coe_lt_coe.mp (hcov u₁ hu₁).choose_spec.1
  have hr₂q : r₂ < q := WithTop.coe_lt_coe.mp (hcov u₂ hu₂).choose_spec.1
  let m₁ : ℚ := (r₁ + q) / 2
  let m₂ : ℚ := (r₂ + q) / 2
  have hm₁q : m₁ < q := by dsimp [m₁]; linarith
  have hm₂q : m₂ < q := by dsimp [m₂]; linarith
  have hm₁H : HProp K G (m₁ : WithTop ℚ) c₁ :=
    Or.inr ⟨⊤, K.top_mem c₁, fun _ w _ =>
      ⟨r₁, WithTop.coe_lt_coe.mpr (by dsimp [m₁]; linarith),
        ⟨(G.functor.obj (U (r₁ : WithTop ℚ))).obj.map w.op
          (hcov u₁ hu₁).choose_spec.2.some⟩⟩⟩
  have hm₂H : HProp K G (m₂ : WithTop ℚ) c₂ :=
    Or.inr ⟨⊤, K.top_mem c₂, fun _ w _ =>
      ⟨r₂, WithTop.coe_lt_coe.mpr (by dsimp [m₂]; linarith),
        ⟨(G.functor.obj (U (r₂ : WithTop ℚ))).obj.map w.op
          (hcov u₂ hu₂).choose_spec.2.some⟩⟩⟩
  rw [rgRight_famOn_eq K hS hcomp u₁ hu₁ hm₁q hm₁H,
    rgRight_famOn_eq K hS hcomp u₂ hu₂ hm₂q hm₂H]
  have hn1 := NatTrans.naturality_apply
    (fam _ (hS (m₁ : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hm₁q))
      (WithTop.coe_le_coe.mpr (le_of_lt hm₁q)))).hom w₁.op ⟨hm₁H⟩
  have hn2 := NatTrans.naturality_apply
    (fam _ (hS (m₂ : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hm₂q))
      (WithTop.coe_le_coe.mpr (le_of_lt hm₂q)))).hom w₂.op ⟨hm₂H⟩
  rw [← hn1, ← hn2]
  exact rgRight_fam_eq K hS hcomp hm₁q hm₂q _ _

private def rgRight_phiDef {G : LexOp ETopos (FTopos K)} {Y : FTopos K} {q : ℚ}
    {S : Sieve (q : WithTop ℚ)} (hS : S ∈ JQ (q : WithTop ℚ))
    {fam : Presieve.FamilyOfElements (RG_right_psh K G Y) S.arrows}
    (hcomp : fam.Compatible) (d : D) (hd : HProp K G (q : WithTop ℚ) d) : Y.obj.obj (op d) :=
  let hex := hd.resolve_left (WithTop.coe_ne_top)
  (Y.property.isSheafFor hex.choose hex.choose_spec.1).amalgamate
    (rgRight_famOn K hS fam d hex.choose hex.choose_spec.2)
    (rgRight_famOn_compat K hS hcomp d hex.choose hex.choose_spec.2)

private lemma rgRight_phiDef_valid {G : LexOp ETopos (FTopos K)} {Y : FTopos K} {q : ℚ}
    {S : Sieve (q : WithTop ℚ)} (hS : S ∈ JQ (q : WithTop ℚ))
    {fam : Presieve.FamilyOfElements (RG_right_psh K G Y) S.arrows}
    (hcomp : fam.Compatible) (d : D) (hd : HProp K G (q : WithTop ℚ) d) (c : D) (u : c ⟶ d)
    (r : ℚ) (hrq : r < q) (hr : HProp K G (r : WithTop ℚ) c) :
    Y.obj.map u.op (rgRight_phiDef K hS hcomp d hd) =
      (fam (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hrq)))
        (hS (r : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hrq))
          (WithTop.coe_le_coe.mpr (le_of_lt hrq)))).hom.app (op c) ⟨hr⟩ := by
  let hex := hd.resolve_left (WithTop.coe_ne_top)
  have hTu : hex.choose.pullback u ∈ K c := K.pullback_stable u hex.choose_spec.1
  have hSr := hS (r : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hrq))
    (WithTop.coe_le_coe.mpr (le_of_lt hrq))
  apply sheaf_ext_of_cover hTu
  intro b v hv
  have hn1 : Y.obj.map v.op (Y.obj.map u.op (rgRight_phiDef K hS hcomp d hd)) =
      Y.obj.map (v ≫ u).op (rgRight_phiDef K hS hcomp d hd) := by
    rw [← Functor.map_comp_apply]; rfl
  rw [hn1]
  change Y.obj.map (v ≫ u).op
    ((Y.property.isSheafFor hex.choose hex.choose_spec.1).amalgamate
      (rgRight_famOn K hS fam d hex.choose hex.choose_spec.2)
      (rgRight_famOn_compat K hS hcomp d hex.choose hex.choose_spec.2)) = _
  rw [Presieve.IsSheafFor.valid_glue]
  have hn2 := NatTrans.naturality_apply (fam _ hSr).hom v.op ⟨hr⟩
  rw [← hn2]
  exact rgRight_famOn_eq K hS hcomp (v ≫ u) hv hrq (HProp_pullback K v hr)

private lemma isSheaf_RG_right_psh (G : LexOp ETopos (FTopos K)) (Y : FTopos K) :
    Presheaf.IsSheaf JQ (RG_right_psh K G Y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro x S hS fam hcomp
  cases x with
  | top =>
    have h1 : S.arrows (𝟙 (⊤ : WithTop ℚ)) := by
      have := hS ⊤ (Or.inr rfl) le_rfl
      simpa using this
    refine ⟨fam (𝟙 ⊤) h1, ?_, ?_⟩
    · intro y f hf
      have hc := hcomp (𝟙 y) f hf h1 (by simp)
      have hLHS : (RG_right_psh K G Y).map (𝟙 y).op (fam f hf) = fam f hf := by
        rw [op_id, Functor.map_id_apply]
      rw [hLHS] at hc
      exact hc.symm
    · intro φ hφ
      have := hφ (𝟙 ⊤) h1
      simpa [Functor.map_id_apply] using this
  | coe q =>
    let φ : HSheaf K G (q : WithTop ℚ) ⟶ Y := ⟨{
      app := fun d => TypeCat.ofHom fun h => rgRight_phiDef K hS hcomp d.unop h.down
      naturality := fun d₁ d₂ u => by
        ext h
        let hex := h.down.resolve_left (WithTop.coe_ne_top)
        have hTu : hex.choose.pullback u.unop ∈ K d₂.unop :=
          K.pullback_stable u.unop hex.choose_spec.1
        apply sheaf_ext_of_cover hTu
        intro c v hv
        obtain ⟨r, hrq', ⟨vc⟩⟩ := hex.choose_spec.2 (v ≫ u.unop) hv
        have hrq : r < q := WithTop.coe_lt_coe.mp hrq'
        let m : ℚ := (r + q) / 2
        have hrm : r < m := by dsimp [m]; linarith
        have hmq : m < q := by dsimp [m]; linarith
        have hmH : HProp K G (m : WithTop ℚ) c :=
          Or.inr ⟨⊤, K.top_mem c, fun _ w _ =>
            ⟨r, WithTop.coe_lt_coe.mpr hrm,
              ⟨(G.functor.obj (U (r : WithTop ℚ))).obj.map w.op vc⟩⟩⟩
        change Y.obj.map v.op (rgRight_phiDef K hS hcomp d₂.unop (HProp_pullback K u.unop h.down)) =
          Y.obj.map v.op (Y.obj.map u (rgRight_phiDef K hS hcomp d₁.unop h.down))
        have hL := rgRight_phiDef_valid K hS hcomp d₂.unop (HProp_pullback K u.unop h.down)
          c v m hmq hmH
        have hR : Y.obj.map v.op (Y.obj.map u (rgRight_phiDef K hS hcomp d₁.unop h.down)) =
            Y.obj.map (v ≫ u.unop).op (rgRight_phiDef K hS hcomp d₁.unop h.down) := by
          rw [← Functor.map_comp_apply]; rfl
        rw [hL, hR, rgRight_phiDef_valid K hS hcomp d₁.unop h.down c (v ≫ u.unop) m hmq hmH] }⟩
    refine ⟨φ, ?_, ?_⟩
    · intro y f hf
      cases y with
      | top => exact (not_lt_of_ge (leOfHom f) (WithTop.coe_lt_top q)).elim
      | coe r =>
        rcases lt_or_eq_of_le (WithTop.coe_le_coe.mp (leOfHom f)) with hrq | hreq
        · apply sheaf_hom_ext
          ext d hr
          rcases hr with ⟨hr⟩
          have hfeq : f = homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hrq)) := Subsingleton.elim _ _
          subst hfeq
          have heq := rgRight_phiDef_valid K hS hcomp d.unop
            (HProp_mono K (WithTop.coe_le_coe.mpr (le_of_lt hrq)) hr)
            d.unop (𝟙 d.unop) r hrq hr
          rw [op_id, Functor.map_id_apply] at heq
          exact heq
        · subst r
          apply sheaf_hom_ext
          ext d hd
          let hex := hd.down.resolve_left (WithTop.coe_ne_top)
          apply sheaf_ext_of_cover hex.choose_spec.1
          intro c u hu
          obtain ⟨r, hrq', ⟨vc⟩⟩ := hex.choose_spec.2 u hu
          have hrq : r < q := WithTop.coe_lt_coe.mp hrq'
          let m : ℚ := (r + q) / 2
          have hrm : r < m := by dsimp [m]; linarith
          have hmq : m < q := by dsimp [m]; linarith
          have hmH : HProp K G (m : WithTop ℚ) c :=
            Or.inr ⟨⊤, K.top_mem c, fun _ w _ =>
              ⟨r, WithTop.coe_lt_coe.mpr hrm,
                ⟨(G.functor.obj (U (r : WithTop ℚ))).obj.map w.op vc⟩⟩⟩
          have hSm := hS (m : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hmq))
            (WithTop.coe_le_coe.mpr (le_of_lt hmq))
          have h1 := rgRight_phiDef_valid K hS hcomp d.unop hd.down c u m hmq hmH
          have h2 := NatTrans.naturality_apply (fam f hf).hom u.op hd
          change Y.obj.map u.op (rgRight_phiDef K hS hcomp d.unop hd.down) =
            Y.obj.map u.op ((fam f hf).hom.app d hd)
          rw [h1, ← h2]
          have hc := hcomp (𝟙 _) (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hmq))) hSm hf
            (Subsingleton.elim _ _)
          rw [op_id, Functor.map_id_apply] at hc
          exact congr_arg (fun ψ : HSheaf K G m ⟶ Y => ψ.hom.app (op c) ⟨hmH⟩) hc
    · intro ψ hψ
      apply sheaf_hom_ext
      ext d hd
      let hex := hd.down.resolve_left (WithTop.coe_ne_top)
      apply sheaf_ext_of_cover hex.choose_spec.1
      intro c u hu
      obtain ⟨r, hrq', ⟨vc⟩⟩ := hex.choose_spec.2 u hu
      have hrq : r < q := WithTop.coe_lt_coe.mp hrq'
      let m : ℚ := (r + q) / 2
      have hrm : r < m := by dsimp [m]; linarith
      have hmq : m < q := by dsimp [m]; linarith
      have hmH : HProp K G (m : WithTop ℚ) c :=
        Or.inr ⟨⊤, K.top_mem c, fun _ w _ =>
          ⟨r, WithTop.coe_lt_coe.mpr hrm,
            ⟨(G.functor.obj (U (r : WithTop ℚ))).obj.map w.op vc⟩⟩⟩
      have hSm := hS (m : WithTop ℚ) (Or.inl (WithTop.coe_lt_coe.mpr hmq))
        (WithTop.coe_le_coe.mpr (le_of_lt hmq))
      have h1 := NatTrans.naturality_apply ψ.hom u.op hd
      change Y.obj.map u.op (ψ.hom.app d hd) =
        Y.obj.map u.op (rgRight_phiDef K hS hcomp d.unop hd.down)
      rw [← h1, rgRight_phiDef_valid K hS hcomp d.unop hd.down c u m hmq hmH]
      have hψm := hψ (homOfLE (WithTop.coe_le_coe.mpr (le_of_lt hmq))) hSm
      exact congr_arg (fun θ : HSheaf K G m ⟶ Y => θ.hom.app (op c) ⟨hmH⟩) hψm

private def RG_right (G : LexOp ETopos (FTopos K)) : FTopos K ⥤ ETopos where
  obj Y := ⟨RG_right_psh K G Y, isSheaf_RG_right_psh K G Y⟩
  map f := ⟨{ app := fun _ => TypeCat.ofHom fun φ => φ ≫ f
              naturality := fun _ _ _ => by
                ext φ
                change (HSheaf_le K G _ ≫ φ) ≫ f = HSheaf_le K G _ ≫ (φ ≫ f)
                exact Category.assoc _ _ _ }⟩
  map_id _ := by apply sheaf_hom_ext; ext _ _; exact Category.comp_id _
  map_comp _ _ := by apply sheaf_hom_ext; ext _ _; exact (Category.assoc _ _ _).symm

private def adjRG_equiv (G : LexOp ETopos (FTopos K)) (X : ETopos) (Y : FTopos K) :
    ((PreR K G).obj X ⟶ Y.obj) ≃ (X ⟶ (RG_right K G).obj Y) where
  toFun α := ⟨{
    app := fun x => TypeCat.ofHom fun s => ⟨{
      app := fun d => TypeCat.ofHom fun h =>
        α.app d (Quotient.mk (preRSetoid K G X d.unop) ⟨x.unop, h.down, s⟩)
      naturality := fun _ _ u => by
        ext h
        exact NatTrans.naturality_apply α u
          (Quotient.mk (preRSetoid K G X _) ⟨x.unop, h.down, s⟩) }⟩
    naturality := fun x₁ x₂ f => by
      ext s
      apply sheaf_hom_ext
      ext d h
      have hq : Quotient.mk (preRSetoid K G X d.unop)
          ⟨x₂.unop, h.down, X.obj.map f s⟩ =
          Quotient.mk (preRSetoid K G X d.unop)
          ⟨x₁.unop, HProp_mono K (leOfHom f.unop) h.down, s⟩ := by
        apply Quotient.sound
        refine ⟨x₂.unop, h.down, le_rfl, leOfHom f.unop, ?_⟩
        have hid : (homOfLE (le_rfl : x₂.unop ≤ x₂.unop)).op = 𝟙 x₂ :=
          Quiver.Hom.unop_inj (Subsingleton.elim _ _)
        have hf : (homOfLE (leOfHom f.unop)).op = f :=
          Quiver.Hom.unop_inj (Subsingleton.elim _ _)
        rw [hid, hf, Functor.map_id_apply]
      exact congr_arg (α.app d) hq }⟩
  invFun β := {
    app := fun d => TypeCat.ofHom <| Quotient.lift
      (fun a => (β.hom.app (op a.x) a.s).hom.app d ⟨a.hx⟩)
      (by
        rintro a b ⟨z, hz, hza, hzb, h⟩
        have n1 := NatTrans.naturality_apply β.hom (homOfLE hza).op a.s
        have n2 := NatTrans.naturality_apply β.hom (homOfLE hzb).op b.s
        have e1 : (β.hom.app (op z) (X.obj.map (homOfLE hza).op a.s)).hom.app d ⟨hz⟩ =
            (β.hom.app (op a.x) a.s).hom.app d ⟨a.hx⟩ :=
          congr_arg (fun θ : HSheaf K G z ⟶ Y => θ.hom.app d ⟨hz⟩) n1
        have e2 : (β.hom.app (op z) (X.obj.map (homOfLE hzb).op b.s)).hom.app d ⟨hz⟩ =
            (β.hom.app (op b.x) b.s).hom.app d ⟨b.hx⟩ :=
          congr_arg (fun θ : HSheaf K G z ⟶ Y => θ.hom.app d ⟨hz⟩) n2
        rw [← e1, ← e2, h])
    naturality := fun _ _ u => by
      ext q
      induction q using Quotient.ind with
      | _ a => exact NatTrans.naturality_apply (β.hom.app (op a.x) a.s).hom u ⟨a.hx⟩ }
  left_inv _ := by
    ext _ q
    induction q using Quotient.ind with
    | _ a => rfl
  right_inv _ := by
    apply sheaf_hom_ext
    ext _ _
    apply sheaf_hom_ext
    ext _ _
    rfl

private def adjRG (G : LexOp ETopos (FTopos K)) : RG K G ⊣ RG_right K G := by
  let shAdj := sheafificationAdjunction K Type
  refine Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => (shAdj.homEquiv ((PreR K G).obj X) Y).trans (adjRG_equiv K G X Y)
    homEquiv_naturality_left_symm := fun {X' X Y} f g => by
      apply (shAdj.homEquiv ((PreR K G).obj X') Y).injective
      change shAdj.homEquiv ((PreR K G).obj X') Y
          ((shAdj.homEquiv ((PreR K G).obj X') Y).symm ((adjRG_equiv K G X' Y).symm (f ≫ g))) =
        shAdj.homEquiv ((PreR K G).obj X') Y
          ((presheafToSheaf K Type).map ((PreR K G).map f) ≫
            (shAdj.homEquiv ((PreR K G).obj X) Y).symm ((adjRG_equiv K G X Y).symm g))
      rw [shAdj.homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      ext _ q
      induction q using Quotient.ind with
      | _ a => rfl
    homEquiv_naturality_right := fun {X Y Y'} f g => by
      let f' : (presheafToSheaf K Type).obj ((PreR K G).obj X) ⟶ Y := f
      change (adjRG_equiv K G X Y') (shAdj.homEquiv ((PreR K G).obj X) Y' (f' ≫ g)) =
        (adjRG_equiv K G X Y) (shAdj.homEquiv ((PreR K G).obj X) Y f') ≫ (RG_right K G).map g
      rw [shAdj.homEquiv_naturality_right f' g]
      apply sheaf_hom_ext
      ext _ _
      apply sheaf_hom_ext
      ext _ _
      rfl }

private def RG_geom (G : LexOp ETopos (FTopos K)) : GeomMor (FTopos K) ETopos :=
  ⟨RG K G, rg_preservesFiniteLimits K G, (adjRG K G).isLeftAdjoint⟩

/-! #### Universal property: `(f.inv ⟶ RG K G) ≃ (f.inv ⟶ G.functor)` -/

private def counitNat (G : LexOp ETopos (FTopos K)) : RG K G ⟶ G.functor :=
  let shAdj := sheafificationAdjunction K Type
  { app := fun X => (shAdj.homEquiv ((PreR K G).obj X) (G.functor.obj X)).symm {
      app := fun d => TypeCat.ofHom <| Quotient.lift
        (fun a => ((HSheaf_to_GU K G a.x ≫ G.functor.map (sectionMap a.s)).hom.app d) ⟨a.hx⟩)
        (by
          rintro a b ⟨z, hz, hza, hzb, h⟩
          have hsub : ∀ {y : WithTop ℚ} (hy : z ≤ y) (s : X.obj.obj (op y)),
              ((HSheaf_to_GU K G y ≫ G.functor.map (sectionMap s)).hom.app d)
                ⟨HProp_mono K hy hz⟩ =
              ((HSheaf_to_GU K G z ≫
                G.functor.map (sectionMap (X.obj.map (homOfLE hy).op s))).hom.app d) ⟨hz⟩ := by
            intro y hy s
            have hcomm : HSheaf_le K G hy ≫ HSheaf_to_GU K G y =
                HSheaf_to_GU K G z ≫ G.functor.map (U_le hy) :=
              GU_subterminal K G y _ _ _
            have hcomm2 :
                (HSheaf_le K G hy ≫ HSheaf_to_GU K G y) ≫ G.functor.map (sectionMap s) =
                HSheaf_to_GU K G z ≫
                  G.functor.map (sectionMap (X.obj.map (homOfLE hy).op s)) := by
              rw [hcomm, Category.assoc, ← G.functor.map_comp, U_le_comp_sectionMap]
            exact congr_arg (fun θ : HSheaf K G z ⟶ G.functor.obj X => θ.hom.app d ⟨hz⟩) hcomm2
          rw [hsub hza a.s, hsub hzb b.s, h])
      naturality := fun _ _ u => by
        ext q
        induction q using Quotient.ind with
        | _ a =>
          exact NatTrans.naturality_apply (HSheaf_to_GU K G a.x ≫
            G.functor.map (sectionMap a.s)).hom u ⟨a.hx⟩ }
    naturality := fun X Y f => by
      apply (shAdj.homEquiv ((PreR K G).obj X) (G.functor.obj Y)).injective
      dsimp only [RG, Functor.comp_map]
      rw [shAdj.homEquiv_naturality_left, shAdj.homEquiv_naturality_right]
      simp only [Equiv.apply_symm_apply]
      ext d q
      induction q using Quotient.ind with
      | _ a =>
        change ((HSheaf_to_GU K G a.x ≫
          G.functor.map (sectionMap (f.hom.app (op a.x) a.s))).hom.app d) ⟨a.hx⟩ =
          (G.functor.map f).hom.app d
            (((HSheaf_to_GU K G a.x ≫ G.functor.map (sectionMap a.s)).hom.app d) ⟨a.hx⟩)
        rw [← sectionMap_comp, G.functor.map_comp]
        rfl }

private lemma natTrans_subsingleton {F : Type 1} [Category.{0} F]
    (f : GeomMor F ETopos) (G : LexOp ETopos F) :
    Subsingleton (f.inv ⟶ G.functor) := by
  have := f.isLeftAdjoint
  have := G.preservesFiniteLimits
  let adj := Adjunction.ofIsLeftAdjoint f.inv
  refine ⟨fun α β => ?_⟩
  ext X
  apply (adj.homEquiv X (G.functor.obj X)).injective
  apply sheaf_hom_ext
  ext x s
  have hU : α.app (U x.unop) = β.app (U x.unop) :=
    preserves_subterminal G.functor (U_isSubterminal x.unop) _ _ _
  have hα : sectionMap s ≫ adj.homEquiv X (G.functor.obj X) (α.app X) =
      adj.homEquiv (U x.unop) (G.functor.obj X)
        (α.app (U x.unop) ≫ G.functor.map (sectionMap s)) := by
    rw [← adj.homEquiv_naturality_left, ← α.naturality (sectionMap s)]
  have hβ : sectionMap s ≫ adj.homEquiv X (G.functor.obj X) (β.app X) =
      adj.homEquiv (U x.unop) (G.functor.obj X)
        (β.app (U x.unop) ≫ G.functor.map (sectionMap s)) := by
    rw [← adj.homEquiv_naturality_left, ← β.naturality (sectionMap s)]
  have hEq : sectionMap s ≫ adj.homEquiv X (G.functor.obj X) (α.app X) =
      sectionMap s ≫ adj.homEquiv X (G.functor.obj X) (β.app X) := by
    rw [hα, hβ, hU]
  have hpt := congr_arg (fun θ => θ.hom.app x ⟨le_rfl⟩) hEq
  change (adj.homEquiv X (G.functor.obj X) (α.app X)).hom.app x
      ((sectionMap s).hom.app x ⟨le_rfl⟩) =
    (adj.homEquiv X (G.functor.obj X) (β.app X)).hom.app x
      ((sectionMap s).hom.app x ⟨le_rfl⟩) at hpt
  rw [sectionMap_app_self] at hpt
  exact hpt

private def buildNatTrans (f : GeomMor (FTopos K) ETopos) (G : LexOp ETopos (FTopos K))
    (φ : ∀ x : WithTop ℚ, f.inv.obj (U x) ⟶ G.functor.obj (U x)) :
    f.inv ⟶ G.functor := by
  haveI := f.isLeftAdjoint
  haveI := G.preservesFiniteLimits
  let adj := Adjunction.ofIsLeftAdjoint f.inv
  refine {
    app := fun X => (adj.homEquiv X (G.functor.obj X)).symm ⟨{
      app := fun x => TypeCat.ofHom fun s =>
        (adj.homEquiv (U x.unop) (G.functor.obj X)
          (φ x.unop ≫ G.functor.map (sectionMap s))).hom.app x ⟨le_rfl⟩
      naturality := fun x₁ x₂ u => by
        ext s
        have hcomm : f.inv.map (U_le (leOfHom u.unop)) ≫ φ x₁.unop =
            φ x₂.unop ≫ G.functor.map (U_le (leOfHom u.unop)) :=
          preserves_subterminal G.functor (U_isSubterminal x₁.unop) _ _ _
        have h1 : adj.homEquiv (U x₂.unop) (G.functor.obj X)
            (φ x₂.unop ≫ G.functor.map (sectionMap (X.obj.map u s))) =
            U_le (leOfHom u.unop) ≫ adj.homEquiv (U x₁.unop) (G.functor.obj X)
              (φ x₁.unop ≫ G.functor.map (sectionMap s)) := by
          rw [← adj.homEquiv_naturality_left, ← Category.assoc, hcomm, Category.assoc,
            ← G.functor.map_comp, U_le_comp_sectionMap]
          have hu : (homOfLE (leOfHom u.unop)).op = u :=
            Quiver.Hom.unop_inj (Subsingleton.elim _ _)
          rw [hu]
        have h2 := congr_arg (fun θ => θ.hom.app x₂ ⟨le_rfl⟩) h1
        have hnat := NatTrans.naturality_apply (adj.homEquiv (U x₁.unop) (G.functor.obj X)
          (φ x₁.unop ≫ G.functor.map (sectionMap s))).hom u ⟨le_rfl⟩
        exact h2.trans hnat }⟩
    naturality := fun X Y g => by
      apply (adj.homEquiv X (G.functor.obj Y)).injective
      rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply sheaf_hom_ext
      ext x s
      have h1 : adj.homEquiv (U x.unop) (G.functor.obj Y)
          (φ x.unop ≫ G.functor.map (sectionMap (g.hom.app x s))) =
          adj.homEquiv (U x.unop) (G.functor.obj X)
            (φ x.unop ≫ G.functor.map (sectionMap s)) ≫
              f.inv.rightAdjoint.map (G.functor.map g) := by
        rw [← adj.homEquiv_naturality_right, Category.assoc, ← G.functor.map_comp, sectionMap_comp]
      exact congr_arg (fun θ => θ.hom.app x ⟨le_rfl⟩) h1 }

private def HSheaf_to_RGU (G : LexOp ETopos (FTopos K)) (x : WithTop ℚ) :
    HSheaf K G x ⟶ (RG K G).obj (U x) := by
  let shAdj := sheafificationAdjunction K Type
  let toPre : (HSheaf K G x).obj ⟶ (PreR K G).obj (U x) := {
    app := fun d => TypeCat.ofHom fun h =>
      Quotient.mk (preRSetoid K G (U x) d.unop) ⟨x, h.down, ⟨le_rfl⟩⟩
    naturality := fun _ _ _ => rfl }
  exact (asIso (shAdj.counit.app (HSheaf K G x))).inv ≫ (presheafToSheaf K Type).map toPre

private lemma exists_lift_to_RG (f : GeomMor (FTopos K) ETopos) (G : LexOp ETopos (FTopos K))
    (γ : f.inv ⟶ G.functor) : Nonempty (f.inv ⟶ RG K G) := by
  have := f.isLeftAdjoint
  let adj := Adjunction.ofIsLeftAdjoint f.inv
  have hφH : ∀ x : WithTop ℚ, Nonempty (f.inv.obj (U x) ⟶ HSheaf K G x) := by
    intro x
    cases x with
    | top =>
      exact ⟨⟨{ app := fun _ => TypeCat.ofHom fun _ => PLift.up (Or.inl rfl)
                naturality := fun _ _ _ => rfl }⟩⟩
    | coe q =>
      let S : Sieve (q : WithTop ℚ) := {
        arrows := fun {y} _ => y < (q : WithTop ℚ)
        downward_closed := fun hlt g => lt_of_le_of_lt (leOfHom g) hlt }
      have hSin : S ∈ JQ (q : WithTop ℚ) := by
        intro y hy _
        rcases hy with hlt | htop
        · exact hlt
        · exact (WithTop.coe_ne_top htop).elim
      have hfam_ex : Presieve.FamilyOfElements
          (f.inv.rightAdjoint.obj (HSheaf K G (q : WithTop ℚ))).obj S.arrows := by
        intro y _ hy
        cases y with
        | top => exact (not_lt_of_ge le_top hy).elim
        | coe r =>
          have hrq : (r : WithTop ℚ) < q := hy
          let ψ : f.inv.obj (U (r : WithTop ℚ)) ⟶ HSheaf K G (q : WithTop ℚ) :=
            γ.app (U (r : WithTop ℚ)) ≫ GU_to_HSheaf K G hrq
          exact (adj.homEquiv (U (r : WithTop ℚ)) (HSheaf K G (q : WithTop ℚ)) ψ).hom.app
            (op (r : WithTop ℚ)) ⟨le_rfl⟩
      have hcomp : hfam_ex.Compatible := by
        intro _ _ z _ _ _ _ _ _ _
        have hHsub : IsSubterminal (HSheaf K G (q : WithTop ℚ)) := by
          intro _ _ _
          apply sheaf_hom_ext
          ext d _
          exact Subsingleton.elim (α := PLift (HProp K G q d.unop)) _ _
        have hRsub : IsSubterminal (f.inv.rightAdjoint.obj (HSheaf K G (q : WithTop ℚ))) := by
          intro Z _ _
          apply (adj.homEquiv Z (HSheaf K G (q : WithTop ℚ))).symm.injective
          exact hHsub _ _ _
        have := sheaf_subsingleton_of_subterminal hRsub z
        exact Subsingleton.elim _ _
      let Robj := f.inv.rightAdjoint.obj (HSheaf K G (q : WithTop ℚ))
      let s := (Robj.property.isSheafFor S hSin).amalgamate hfam_ex hcomp
      exact ⟨(adj.homEquiv (U (q : WithTop ℚ)) (HSheaf K G (q : WithTop ℚ))).symm (sectionMap s)⟩
  let RG_lex : LexOp ETopos (FTopos K) := ⟨RG K G, rg_preservesFiniteLimits K G⟩
  exact ⟨buildNatTrans K f RG_lex (fun x => (hφH x).some ≫ HSheaf_to_RGU K G x)⟩

private def leftAdjointSite : LexOp ETopos (FTopos K) ⥤ GeomMor (FTopos K) ETopos where
  obj G := RG_geom K G
  map {G₁ G₂} α :=
    (exists_lift_to_RG K (RG_geom K G₂) G₁ (counitNat K G₂ ≫ α)).some
  map_id G :=
    (natTrans_subsingleton (RG_geom K G) ⟨RG K G, rg_preservesFiniteLimits K G⟩).elim _ _
  map_comp {G₁ _ G₃} _ _ :=
    (natTrans_subsingleton (RG_geom K G₃) ⟨RG K G₁, rg_preservesFiniteLimits K G₁⟩).elim _ _

private lemma isRightAdjoint_forgetGeom_site :
    (forgetGeom (FTopos K) ETopos).IsRightAdjoint := by
  refine (Adjunction.mkOfHomEquiv (F := leftAdjointSite K) (G := forgetGeom (FTopos K) ETopos) {
    homEquiv := fun G f => {
      toFun := fun (β : f.inv ⟶ RG K G) => (β ≫ counitNat K G : f.inv ⟶ G.functor)
      invFun := fun (γ : f.inv ⟶ G.functor) => (exists_lift_to_RG K f G γ).some
      left_inv := fun _ =>
        (natTrans_subsingleton f ⟨RG K G, rg_preservesFiniteLimits K G⟩).elim _ _
      right_inv := fun _ =>
        (natTrans_subsingleton f G).elim _ _ }
    homEquiv_naturality_left_symm := fun {G' _ f} _ _ =>
      (natTrans_subsingleton f ⟨RG K G', rg_preservesFiniteLimits K G'⟩).elim _ _
    homEquiv_naturality_right := fun {G _ f'} _ _ =>
      (natTrans_subsingleton f' G).elim _ _ }).isRightAdjoint

end SiteMorallyFree

private lemma isRightAdjoint_forgetGeom_of_equiv {F F' : Type 1}
    [Category.{0} F] [Category.{0} F'] (e : F ≌ F')
    (hF' : (forgetGeom F' ETopos).IsRightAdjoint) :
    (forgetGeom F ETopos).IsRightAdjoint := by
  have := hF'
  let adj' := Adjunction.ofIsRightAdjoint (forgetGeom F' ETopos)
  let L' := (forgetGeom F' ETopos).leftAdjoint
  let toLexF' : LexOp ETopos F ⥤ LexOp ETopos F' := {
    obj := fun G => ⟨G.functor ⋙ e.functor, by
      have := G.preservesFiniteLimits
      infer_instance⟩
    map := fun α => Functor.whiskerRight α e.functor
    map_id := fun _ => by change Functor.whiskerRight (𝟙 _) e.functor = 𝟙 _; simp
    map_comp := fun α β => by
      change Functor.whiskerRight (β ≫ α) e.functor =
        Functor.whiskerRight β e.functor ≫ Functor.whiskerRight α e.functor
      simp }
  let fromGeomF' : GeomMor F' ETopos ⥤ GeomMor F ETopos := {
    obj := fun f => ⟨f.inv ⋙ e.inverse, by
      have := f.preservesFiniteLimits
      infer_instance, by
      have := f.isLeftAdjoint
      have : e.inverse.IsLeftAdjoint := e.symm.toAdjunction.isLeftAdjoint
      infer_instance⟩
    map := fun α => Functor.whiskerRight α e.inverse
    map_id := fun _ => by change Functor.whiskerRight (𝟙 _) e.inverse = 𝟙 _; simp
    map_comp := fun α β => by
      change Functor.whiskerRight (β ≫ α) e.inverse =
        Functor.whiskerRight β e.inverse ≫ Functor.whiskerRight α e.inverse
      simp }
  let L : LexOp ETopos F ⥤ GeomMor F ETopos := toLexF' ⋙ L' ⋙ fromGeomF'
  refine (Adjunction.mkOfHomEquiv (F := L) (G := forgetGeom F ETopos) {
    homEquiv := fun G f => by
      let f' : GeomMor F' ETopos := ⟨f.inv ⋙ e.functor, by
        have := f.preservesFiniteLimits; infer_instance, by
        have := f.isLeftAdjoint
        have : e.functor.IsLeftAdjoint := e.toAdjunction.isLeftAdjoint
        infer_instance⟩
      let e1 : (L.obj G ⟶ f) ≃ (L'.obj (toLexF'.obj G) ⟶ f') := {
        toFun := fun (α : f.inv ⟶ (L'.obj (toLexF'.obj G)).inv ⋙ e.inverse) =>
          (Functor.whiskerRight α e.functor ≫
            Functor.whiskerLeft (L'.obj (toLexF'.obj G)).inv e.counit :
            f.inv ⋙ e.functor ⟶ (L'.obj (toLexF'.obj G)).inv)
        invFun := fun (β : f.inv ⋙ e.functor ⟶ (L'.obj (toLexF'.obj G)).inv) =>
          (Functor.whiskerLeft f.inv e.unit ≫ Functor.whiskerRight β e.inverse :
            f.inv ⟶ (L'.obj (toLexF'.obj G)).inv ⋙ e.inverse)
        left_inv := fun _ =>
          (natTrans_subsingleton f ⟨(L.obj G).inv, (L.obj G).preservesFiniteLimits⟩).elim _ _
        right_inv := fun _ =>
          (natTrans_subsingleton f'
            ⟨(L'.obj (toLexF'.obj G)).inv, (L'.obj (toLexF'.obj G)).preservesFiniteLimits⟩).elim
            _ _ }
      let e2 : (L'.obj (toLexF'.obj G) ⟶ f') ≃
          (toLexF'.obj G ⟶ (forgetGeom F' ETopos).obj f') :=
        adj'.homEquiv (toLexF'.obj G) f'
      let e3 : (toLexF'.obj G ⟶ (forgetGeom F' ETopos).obj f') ≃
          (G ⟶ (forgetGeom F ETopos).obj f) := {
        toFun := fun (α : f.inv ⋙ e.functor ⟶ G.functor ⋙ e.functor) =>
          (Functor.whiskerLeft f.inv e.unit ≫
            Functor.whiskerRight α e.inverse ≫ Functor.whiskerLeft G.functor e.unitInv :
            f.inv ⟶ G.functor)
        invFun := fun (β : f.inv ⟶ G.functor) =>
          (Functor.whiskerRight β e.functor : f.inv ⋙ e.functor ⟶ G.functor ⋙ e.functor)
        left_inv := fun _ => (natTrans_subsingleton f' (toLexF'.obj G)).elim _ _
        right_inv := fun _ => (natTrans_subsingleton f G).elim _ _ }
      exact e1.trans (e2.trans e3)
    homEquiv_naturality_left_symm := fun {G' _ f} _ _ =>
      (natTrans_subsingleton f ⟨(L.obj G').inv, (L.obj G').preservesFiniteLimits⟩).elim _ _
    homEquiv_naturality_right := fun {G _ f'} _ _ =>
      (natTrans_subsingleton f' G).elim _ _ }).isRightAdjoint

private lemma isMorallyFree_ETopos : IsMorallyFree ETopos := by
  intro F _ ⟨D, _, K, ⟨e⟩⟩
  exact isRightAdjoint_forgetGeom_of_equiv e (isRightAdjoint_forgetGeom_site K)

private lemma isGrothendieckTopos_ETopos : IsGrothendieckTopos ETopos :=
  ⟨WithTop ℚ, inferInstance, JQ, ⟨CategoryTheory.Equivalence.refl⟩⟩

end

end MO430222Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430222.main) := by
  intro h
  exact MO430222Proof.not_isFreeTopos_ETopos
    (h MO430222Proof.ETopos MO430222Proof.isGrothendieckTopos_ETopos
      MO430222Proof.isMorallyFree_ETopos)
