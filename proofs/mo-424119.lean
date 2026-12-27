import OMAStatements.S_mo_424119

/-!
# Disproof of MO 424119

We construct an explicit counterexample over locally compact Hausdorff spaces with closed-embedding
vertical maps (`A = E = H = PUnit`, `B = C = D = F = G = ℝ`, `b = c = c₀ : PUnit ⟶ ℝ` inserting
`0`, `d = d₀ : ℝ ⟶ ℝ` sending `t ↦ -t`, `e = j = e₀ : ℝ ⟶ PUnit`, and `a, f, g, h, i` identities)
and `K = Q₀` (the constant sheaf `ℚ` on `PUnit`).

The four squares `ABCD`, `DEGH`, `ABFG`, `CEFH` are commutative and Cartesian while `CDFG` fails
to commute (`d₀ ≠ 𝟙 ℝ`). On the non-split extension class `ξ ∈ Ext¹(c₀_* Q₀, ℚ_ℝ) ≅ ℚ` coming
from the Mayer-Vietoris short exact sequence `0 ⟶ ℚ_ℝ ⟶ (i_L)_* ℚ ⊞ (i_R)_* ℚ ⟶ c₀_* Q₀ ⟶ 0`,
`morph2` acts as `+ξ` whereas `morph1` reverses the two half-lines and acts as `-ξ ≠ ξ`.
-/

namespace OMA.P_mo_424119

open CategoryTheory Category Limits TopologicalSpace Topology Opposite Classical
open OMA.S_mo_424119

noncomputable section

local instance instHasDC (X : TopCat.{0}) : HasDerivedCategory.{1} (ShQ X) :=
  HasDerivedCategory.standard (ShQ X)

/-! ### Part A: Counterexample spaces, maps, closed embeddings, and pullbacks -/

abbrev Pt : TopCat.{0} := TopCat.of PUnit.{1}
abbrev R : TopCat.{0} := TopCat.of ℝ

def c₀ : Pt ⟶ R := TopCat.ofHom ⟨fun _ => (0 : ℝ), continuous_const⟩
def d₀ : R ⟶ R := TopCat.ofHom ⟨fun t : ℝ => -t, continuous_neg⟩
def e₀ : R ⟶ Pt := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

lemma d₀_comp_d₀ : d₀ ≫ d₀ = 𝟙 R := by
  ext x
  exact neg_neg x

lemma c₀_comp_d₀ : c₀ ≫ d₀ = c₀ := by
  ext x
  exact neg_zero

lemma d₀_comp_e₀ : d₀ ≫ e₀ = e₀ := rfl

lemma isClosedEmbedding_c₀ : IsClosedEmbedding c₀ := by
  refine (isClosedEmbedding_iff (f := c₀)).2 ⟨?_, ?_⟩
  · refine ⟨?_, fun _ _ _ => Subsingleton.elim _ _⟩
    rw [isInducing_iff]
    exact Subsingleton.elim _ _
  · have hrange : Set.range c₀ = {(0 : ℝ)} := by
      ext x
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro hx; exact ⟨PUnit.unit, hx.symm⟩
    rw [hrange]
    exact isClosed_singleton

lemma hCDFG_noncomm : d₀ ≫ 𝟙 R ≠ 𝟙 R ≫ 𝟙 R := by
  intro h
  have h1 : (d₀ ≫ 𝟙 R) (1 : ℝ) = (𝟙 R ≫ 𝟙 R) (1 : ℝ) := congrArg (fun f => f (1 : ℝ)) h
  change -(1 : ℝ) = (1 : ℝ) at h1
  norm_num at h1

lemma isPullback_ABCD : IsPullback (𝟙 Pt) c₀ c₀ d₀ := by
  refine ⟨⟨by rw [id_comp, c₀_comp_d₀]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro _; exact TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  · intro _; ext x
  · intro s
    ext x
    have hc : (s.fst ≫ c₀) x = (s.snd ≫ d₀) x := congrArg (fun f => f x) s.condition
    change (0 : ℝ) = -(s.snd x) at hc
    have h0 : s.snd x = 0 := by linarith
    change (0 : ℝ) = s.snd x
    exact h0.symm
  · intro _ _ _ _; ext x

lemma isPullback_DEGH : IsPullback e₀ (𝟙 R) (𝟙 Pt) e₀ := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s; exact s.snd
  · intro _; ext x
  · intro _; simp
  · intro _ _ _ hm2; simpa using hm2

lemma isPullback_ABFG : IsPullback (𝟙 Pt) (c₀ ≫ 𝟙 R) (c₀ ≫ 𝟙 R) (𝟙 R) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s; exact s.fst
  · intro _; simp
  · intro s; simpa using s.condition
  · intro _ _ hm1 _; simpa using hm1

lemma isPullback_CEFH : IsPullback (d₀ ≫ e₀) (𝟙 R) (𝟙 Pt) (𝟙 R ≫ e₀) := by
  refine ⟨⟨by ext x⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s; exact s.snd
  · intro _; ext x
  · intro _; simp
  · intro _ _ _ hm2; simpa using hm2

/-! ### Part B: Identity pushforward/pullback, `c0ShriekAb`, and derived adjunctions -/

def presheaf {X : TopCat.{0}} (F : ShQ X) : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℚ := F.obj

def presheafHom {X : TopCat.{0}} {F G : ShQ X} (α : F ⟶ G) : presheaf F ⟶ presheaf G := α.hom

lemma shHom_ext {X : TopCat.{0}} {F G : ShQ X} {α β : F ⟶ G}
    (h : ∀ (W : (Opens X)ᵒᵖ) (x : (presheaf F).obj W),
      ((presheafHom α).app W) x = ((presheafHom β).app W) x) : α = β := by
  apply Sheaf.hom_ext
  ext W : 2
  ext x
  exact h W x

def shPushIdIso (X : TopCat.{0}) : shPush (𝟙 X) ≅ 𝟭 (ShQ X) :=
  NatIso.ofComponents
    (fun F =>
      { hom := ObjectProperty.homMk (NatTrans.id (presheaf F))
        inv := ObjectProperty.homMk (NatTrans.id (presheaf F))
        hom_inv_id := by apply Sheaf.hom_ext; ext _ : 2; exact id_comp _
        inv_hom_id := by apply Sheaf.hom_ext; ext _ : 2; exact id_comp _ })
    (fun f => by apply Sheaf.hom_ext; ext _ : 2; exact (comp_id _).trans (id_comp _).symm)

instance instPreservesFiniteColimitsShPushId (X : TopCat.{0}) :
    PreservesFiniteColimits (shPush (𝟙 X)) :=
  preservesFiniteColimits_of_natIso (shPushIdIso X).symm

def shPullIdIso (X : TopCat.{0}) : shPull (𝟙 X) ≅ 𝟭 (ShQ X) :=
  Adjunction.leftAdjointUniq (shAdj (𝟙 X)) (Adjunction.id.ofNatIsoRight (shPushIdIso X).symm)

lemma shPush_d₀_comp_d₀ : shPush d₀ ⋙ shPush d₀ = 𝟭 (ShQ R) := by
  change shPush (d₀ ≫ d₀) = 𝟭 (ShQ R)
  rw [d₀_comp_d₀]
  rfl

def shPushD0CompIso : shPush d₀ ⋙ shPush d₀ ≅ 𝟭 (ShQ R) :=
  eqToIso shPush_d₀_comp_d₀

lemma eqToHom_app_functor {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (h : F = G) (X : C) :
    (eqToHom h).app X = eqToHom (congrArg (fun H : C ⥤ D => H.obj X) h) := by
  subst h
  rfl

def adjPushD0 : shPush d₀ ⊣ shPush d₀ :=
  Adjunction.mkOfUnitCounit
    { unit := shPushD0CompIso.inv
      counit := shPushD0CompIso.hom
      left_triangle := by
        ext F : 2
        dsimp [shPushD0CompIso]
        rw [id_comp, eqToHom_app_functor, eqToHom_app_functor, eqToHom_map, eqToHom_trans,
          eqToHom_refl]
      right_triangle := by
        ext F : 2
        dsimp [shPushD0CompIso]
        rw [id_comp, eqToHom_app_functor, eqToHom_app_functor, eqToHom_map, eqToHom_trans,
          eqToHom_refl] }

instance instPreservesFiniteColimitsShPushD0 : PreservesFiniteColimits (shPush d₀) :=
  letI := adjPushD0.isLeftAdjoint
  inferInstance

def shPullD0IsoPush : shPull d₀ ≅ shPush d₀ :=
  Adjunction.leftAdjointUniq (shAdj d₀) adjPushD0

/-- Open complement `ℝ \ {0}`. -/
def U0c : Opens R := ⟨{(0 : ℝ)}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Global sections of `G : ShQ R` vanishing on `ℝ \ {0}`. -/
def ker0Functor : ShQ R ⥤ ModuleCat.{0} ℚ where
  obj G := ModuleCat.of ℚ (LinearMap.ker ((presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op).hom)
  map {G H} α :=
    ModuleCat.ofHom
      { toFun := fun x =>
          ⟨((presheafHom α).app (op ⊤)) x.1, by
            have hnat := congrArg (fun f => f x.1)
              ((presheafHom α).naturality (homOfLE (le_top : U0c ≤ ⊤)).op)
            change ((presheaf H).map (homOfLE (le_top : U0c ≤ ⊤)).op)
              (((presheafHom α).app (op ⊤)) x.1) = 0
            rw [show ((presheaf H).map (homOfLE (le_top : U0c ≤ ⊤)).op)
                (((presheafHom α).app (op ⊤)) x.1) =
              ((presheafHom α).app (op U0c))
                (((presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op) x.1) from hnat.symm]
            have hx : ((presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op) x.1 = 0 := x.2
            rw [hx, map_zero]⟩
        map_add' := fun x y => Subtype.ext (((presheafHom α).app (op ⊤)).hom.map_add x.1 y.1)
        map_smul' := fun r x => Subtype.ext (((presheafHom α).app (op ⊤)).hom.map_smul r x.1) }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

def ker0Incl (G : ShQ R) : ker0Functor.obj G ⟶ (presheaf G).obj (op ⊤) :=
  ModuleCat.ofHom (LinearMap.ker ((presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op).hom).subtype
/-- Constant-on-`⊤` / zero-on-`⊥` sheaf on `Pt` via `skyscraperSheafFunctor`. -/
def ptSky : ModuleCat.{0} ℚ ⥤ ShQ Pt :=
  skyscraperSheafFunctor (C := ModuleCat.{0} ℚ) (X := Pt) PUnit.unit

/-- Functor `c₀^!_{ab} : ShQ R ⥤ ShQ Pt`. -/
def c0ShriekAb : ShQ R ⥤ ShQ Pt :=
  ker0Functor ⋙ ptSky

lemma opens_pt_eq_bot_or_top (U : Opens Pt) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : PUnit.unit ∈ U
  · right; ext x; simp [h]
  · left; ext x; simp [h]

lemma shQ_pt_bot_subsingleton (F : ShQ Pt) : Subsingleton (F.1.obj (op ⊥)) := by
  have ht : IsTerminal (F.1.obj (op ⊥)) := TopCat.Sheaf.isTerminalOfEmpty F
  have hz : IsZero (F.1.obj (op ⊥)) :=
    IsZero.of_iso (isZero_zero _) (ht.uniqueUpToIso (isZero_zero _).isTerminal)
  exact ⟨fun x y => by
    have h1 : ∀ a : F.1.obj (op ⊥), a = 0 := fun a => by
      have hid : 𝟙 (F.1.obj (op ⊥)) = 0 := hz.eq_of_src _ _
      simpa using congrArg (fun f => f a) hid
    rw [h1 x, h1 y]⟩

lemma map_c₀_eq_top_iff (W : Opens R) : (Opens.map c₀).obj W = ⊤ ↔ (0 : ℝ) ∈ W := by
  constructor
  · intro h
    have : PUnit.unit ∈ (Opens.map c₀).obj W := h.symm ▸ trivial
    exact this
  · intro h
    ext x
    constructor
    · intro _; trivial
    · intro _; exact h

lemma map_c₀_eq_bot_iff (W : Opens R) : (Opens.map c₀).obj W = ⊥ ↔ (0 : ℝ) ∉ W := by
  constructor
  · intro h h0
    have : PUnit.unit ∈ (Opens.map c₀).obj W := h0
    rw [h] at this
    exact this
  · intro h
    ext x
    constructor
    · intro hx; exact False.elim (h hx)
    · intro hx; exact False.elim hx

/-- Canonical equivalence `ShQ Pt ≌ ModuleCat.{0} ℚ` given by global sections and `ptSky`. -/
def ptGlobalSec : ShQ Pt ⥤ ModuleCat.{0} ℚ where
  obj F := (presheaf F).obj (op ⊤)
  map α := (presheafHom α).app (op ⊤)

lemma ptSky_obj_top (V : ModuleCat.{0} ℚ) : (presheaf (ptSky.obj V)).obj (op ⊤) = V := by
  dsimp [presheaf, ptSky, skyscraperSheafFunctor, skyscraperSheaf, skyscraperPresheaf]
  exact if_pos (Opens.mem_top PUnit.unit)

lemma ptSky_map_top {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) :
    (presheafHom (ptSky.map f)).app (op ⊤) =
      eqToHom (ptSky_obj_top V) ≫ f ≫ eqToHom (ptSky_obj_top W).symm := by
  dsimp [presheafHom, ptSky, skyscraperSheafFunctor, skyscraperPresheafFunctor,
    SkyscraperPresheafFunctor.map']
  exact dif_pos (Opens.mem_top PUnit.unit)

def mkShIso {X : TopCat.{0}} {F G : ShQ X} (e : F.1 ≅ G.1) : F ≅ G where
  hom := ObjectProperty.homMk e.hom
  inv := ObjectProperty.homMk e.inv
  hom_inv_id := Sheaf.hom_ext e.hom_inv_id
  inv_hom_id := Sheaf.hom_ext e.inv_hom_id

def eShQPtUnitApp (F : ShQ Pt) (U : (Opens Pt)ᵒᵖ) :
    (presheaf F).obj U ≅ (presheaf (ptSky.obj (ptGlobalSec.obj F))).obj U :=
  if hU : PUnit.unit ∈ unop U then
    have htop : U = op ⊤ := by
      obtain ⟨U⟩ := U; congr 1
      exact (opens_pt_eq_bot_or_top U).resolve_left (fun hb => by rw [hb] at hU; exact hU)
    eqToIso (show (presheaf F).obj U = (presheaf (ptSky.obj (ptGlobalSec.obj F))).obj U from by
      cases htop
      exact (ptSky_obj_top (ptGlobalSec.obj F)).symm)
  else
    have hbot : U = op ⊥ := by
      obtain ⟨U⟩ := U; congr 1
      exact (opens_pt_eq_bot_or_top U).resolve_right (fun ht => hU (ht.symm ▸ trivial))
    have h1 : IsZero ((presheaf F).obj U) := by
      rw [hbot]
      have ht := TopCat.Sheaf.isTerminalOfEmpty F
      exact IsZero.of_iso (isZero_zero _) (ht.uniqueUpToIso (isZero_zero _).isTerminal)
    have h2 : IsZero ((presheaf (ptSky.obj (ptGlobalSec.obj F))).obj U) := by
      rw [hbot]
      have ht := TopCat.Sheaf.isTerminalOfEmpty (ptSky.obj (ptGlobalSec.obj F))
      exact IsZero.of_iso (isZero_zero _) (ht.uniqueUpToIso (isZero_zero _).isTerminal)
    h1.iso h2

lemma eShQPtUnitApp_top (F : ShQ Pt) :
    (eShQPtUnitApp F (op ⊤)).hom = eqToHom (ptSky_obj_top (ptGlobalSec.obj F)).symm := by
  dsimp only [eShQPtUnitApp]
  rw [dif_pos (Opens.mem_top PUnit.unit)]
  rfl

def eShQPt : ShQ Pt ≌ ModuleCat.{0} ℚ :=
  CategoryTheory.Equivalence.mk ptGlobalSec ptSky
    (NatIso.ofComponents
      (fun F =>
        mkShIso
          (NatIso.ofComponents
            (eShQPtUnitApp F)
            (fun {U V} f => by
              by_cases hV : PUnit.unit ∈ unop V
              · have hU : PUnit.unit ∈ unop U := f.unop.le hV
                have hUt : U = op ⊤ := by
                  obtain ⟨U⟩ := U; congr 1
                  exact (opens_pt_eq_bot_or_top U).resolve_left
                    (fun hb => by rw [hb] at hU; exact hU)
                have hVt : V = op ⊤ := by
                  obtain ⟨V⟩ := V; congr 1
                  exact (opens_pt_eq_bot_or_top V).resolve_left
                    (fun hb => by rw [hb] at hV; exact hV)
                subst hUt; subst hVt
                have hf : f = 𝟙 (op (⊤ : Opens Pt)) := Subsingleton.elim _ _
                subst hf
                simp
              · have hbot : V = op ⊥ := by
                  obtain ⟨V⟩ := V; congr 1
                  exact (opens_pt_eq_bot_or_top V).resolve_right (fun ht => hV (ht.symm ▸ trivial))
                have hsub := shQ_pt_bot_subsingleton (ptSky.obj (ptGlobalSec.obj F))
                subst hbot
                ext x
                exact hsub.elim _ _)))
      (fun {F G} α => by
        apply Sheaf.hom_ext
        ext U : 2
        by_cases hU : PUnit.unit ∈ unop U
        · have hUt : U = op ⊤ := by
            obtain ⟨U⟩ := U; congr 1
            exact (opens_pt_eq_bot_or_top U).resolve_left (fun hb => by rw [hb] at hU; exact hU)
          subst hUt
          change ptGlobalSec.map α ≫ (eShQPtUnitApp G (op ⊤)).hom =
            (eShQPtUnitApp F (op ⊤)).hom ≫ (presheafHom (ptSky.map (ptGlobalSec.map α))).app (op ⊤)
          rw [eShQPtUnitApp_top, eShQPtUnitApp_top]
          have htop : (presheafHom (ptSky.map (ptGlobalSec.map α))).app (op ⊤) =
              eqToHom (ptSky_obj_top (ptGlobalSec.obj F)) ≫ ptGlobalSec.map α ≫
                eqToHom (ptSky_obj_top (ptGlobalSec.obj G)).symm :=
            ptSky_map_top (ptGlobalSec.map α)
          have hcancel : eqToHom (ptSky_obj_top (ptGlobalSec.obj F)).symm ≫
              eqToHom (ptSky_obj_top (ptGlobalSec.obj F)) = 𝟙 (ptGlobalSec.obj F) :=
            (eqToHom_trans _ _).trans (eqToHom_refl _ _)
          rw [htop]
          exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcancel)).trans
            (id_comp _)).symm
        · have hbot : U = op ⊥ := by
            obtain ⟨U⟩ := U; congr 1
            exact (opens_pt_eq_bot_or_top U).resolve_right (fun ht => hU (ht.symm ▸ trivial))
          have hsub := shQ_pt_bot_subsingleton (ptSky.obj (ptGlobalSec.obj G))
          subst hbot
          ext x
          exact hsub.elim _ _))
    (NatIso.ofComponents (fun V => eqToIso (ptSky_obj_top V))
      (fun f => by dsimp [ptGlobalSec]; rw [ptSky_map_top]; simp))

lemma skyPush_obj_eq (V : ModuleCat.{0} ℚ) (W : Opens R) (h0 : (0 : ℝ) ∈ W) :
    (presheaf ((ptSky ⋙ shPush c₀).obj V)).obj (op W) = V := by
  change (presheaf (ptSky.obj V)).obj (op ((Opens.map c₀).obj W)) = V
  rw [(map_c₀_eq_top_iff W).2 h0, ptSky_obj_top]

/-- Explicit inverse map `Hom(V, ker0 G) → Hom((ptSky ⋙ shPush c₀).obj V, G)`. -/
def skyPushInv (V : ModuleCat.{0} ℚ) (G : ShQ R) (β : V ⟶ ker0Functor.obj G) :
    (ptSky ⋙ shPush c₀).obj V ⟶ G :=
  ⟨{ app := fun W =>
      if h0 : (0 : ℝ) ∈ unop W then
        eqToHom (skyPush_obj_eq V (unop W) h0) ≫
          β ≫
          ker0Incl G ≫
          (presheaf G).map (homOfLE (le_top : unop W ≤ ⊤)).op
      else
        0
     naturality := fun W₁ W₂ f => by
      by_cases h2 : (0 : ℝ) ∈ unop W₂
      · have h1 : (0 : ℝ) ∈ unop W₁ := f.unop.le h2
        simp only [h1, h2, dite_true]
        have heq1 : (Opens.map c₀).obj (unop W₁) = ⊤ := (map_c₀_eq_top_iff _).2 h1
        have heq2 : (Opens.map c₀).obj (unop W₂) = ⊤ := (map_c₀_eq_top_iff _).2 h2
        have hF' : (presheaf ((ptSky ⋙ shPush c₀).obj V)).map f ≫
            eqToHom (skyPush_obj_eq V (unop W₂) h2) =
            eqToHom (skyPush_obj_eq V (unop W₁) h1) := by
          change (presheaf (ptSky.obj V)).map ((Opens.map c₀).map f.unop).op ≫ _ = _
          have hmap : ((Opens.map c₀).map f.unop).op =
              eqToHom (by rw [heq1, heq2]) := Subsingleton.elim _ _
          rw [hmap, eqToHom_map]
          exact eqToHom_trans _ _
        have hG : (presheaf G).map (homOfLE (le_top : unop W₁ ≤ ⊤)).op ≫ (presheaf G).map f =
            (presheaf G).map (homOfLE (le_top : unop W₂ ≤ ⊤)).op := by
          rw [← (presheaf G).map_comp]
          rfl
        change (presheaf ((ptSky ⋙ shPush c₀).obj V)).map f ≫
            (eqToHom (skyPush_obj_eq V (unop W₂) h2) ≫
              β ≫ ker0Incl G ≫
              (presheaf G).map (homOfLE (le_top : unop W₂ ≤ ⊤)).op) =
          (eqToHom (skyPush_obj_eq V (unop W₁) h1) ≫
              β ≫ ker0Incl G ≫
              (presheaf G).map (homOfLE (le_top : unop W₁ ≤ ⊤)).op) ≫ (presheaf G).map f
        rw [← hG, ← Category.assoc, ← Category.assoc, ← Category.assoc, hF']
        simp only [Category.assoc]
      · simp only [h2, dite_false, comp_zero]
        by_cases h1 : (0 : ℝ) ∈ unop W₁
        · simp only [h1, dite_true]
          have hsub : unop W₂ ≤ U0c := fun x hx hx0 => h2 (hx0 ▸ hx)
          have hcomp : (homOfLE (le_top : unop W₁ ≤ ⊤)).op ≫ f =
              (homOfLE (le_top : U0c ≤ ⊤)).op ≫ (homOfLE hsub).op :=
            Subsingleton.elim _ _
          have hG : (presheaf G).map (homOfLE (le_top : unop W₁ ≤ ⊤)).op ≫ (presheaf G).map f =
              (presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op ≫
                (presheaf G).map (homOfLE hsub).op := by
            rw [← (presheaf G).map_comp, ← (presheaf G).map_comp, hcomp]
          have hker : ker0Incl G ≫ (presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op = 0 := by
            ext x; exact x.2
          change (0 : (presheaf ((ptSky ⋙ shPush c₀).obj V)).obj W₁ ⟶ (presheaf G).obj W₂) =
            (eqToHom (skyPush_obj_eq V (unop W₁) h1) ≫ β ≫
              ker0Incl G ≫
              (presheaf G).map (homOfLE (le_top : unop W₁ ≤ ⊤)).op) ≫ (presheaf G).map f
          simp only [Category.assoc]
          rw [hG, ← Category.assoc (ker0Incl G), hker, zero_comp, comp_zero, comp_zero]
        · simp only [h1, dite_false, zero_comp] }⟩

/-- Explicit forward map `Hom((ptSky ⋙ shPush c₀).obj V, G) → Hom(V, ker0 G)`. -/
def skyPushToFun (V : ModuleCat.{0} ℚ) (G : ShQ R)
    (α : (ptSky ⋙ shPush c₀).obj V ⟶ G) : V ⟶ ker0Functor.obj G :=
  ModuleCat.ofHom
    { toFun := fun v =>
        ⟨((presheafHom α).app (op ⊤))
            ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) v), by
          have hnat := congrArg
            (fun f => f ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) v))
            ((presheafHom α).naturality (homOfLE (le_top : U0c ≤ ⊤)).op)
          change ((presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op) _ = 0
          rw [show ((presheaf G).map (homOfLE (le_top : U0c ≤ ⊤)).op)
              (((presheafHom α).app (op ⊤)) _) =
              ((presheafHom α).app (op U0c)) (((presheaf ((ptSky ⋙ shPush c₀).obj V)).map
                (homOfLE (le_top : U0c ≤ ⊤)).op)
                ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) v)) from hnat.symm]
          have hbot : (Opens.map c₀).obj U0c = ⊥ :=
            (map_c₀_eq_bot_iff U0c).2 (by simp [U0c])
          have hsub : Subsingleton ((presheaf ((ptSky ⋙ shPush c₀).obj V)).obj (op U0c)) := by
            change Subsingleton ((presheaf (ptSky.obj V)).obj (op ((Opens.map c₀).obj U0c)))
            rw [hbot]
            exact shQ_pt_bot_subsingleton (ptSky.obj V)
          have hz : ((presheaf ((ptSky ⋙ shPush c₀).obj V)).map
              (homOfLE (le_top : U0c ≤ ⊤)).op)
              ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) v) = 0 := hsub.elim _ _
          rw [hz, map_zero]⟩
      map_add' := fun x y => Subtype.ext (by
        change ((presheafHom α).app (op ⊤))
          ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) (x + y)) = _
        rw [map_add, map_add]
        rfl)
      map_smul' := fun r x => Subtype.ext (by
        change ((presheafHom α).app (op ⊤))
          ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) (r • x)) = _
        rw [map_smul, map_smul]
        rfl) }

lemma skyPushInv_app_pos (V : ModuleCat.{0} ℚ) (G : ShQ R) (β : V ⟶ ker0Functor.obj G)
    (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∈ unop W) :
    (presheafHom (skyPushInv V G β)).app W =
      eqToHom (skyPush_obj_eq V (unop W) h0) ≫ β ≫
        ker0Incl G ≫
        (presheaf G).map (homOfLE (le_top : unop W ≤ ⊤)).op :=
  dif_pos h0

lemma skyPushInv_app_neg (V : ModuleCat.{0} ℚ) (G : ShQ R) (β : V ⟶ ker0Functor.obj G)
    (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∉ unop W) :
    (presheafHom (skyPushInv V G β)).app W = 0 :=
  dif_neg h0

/-- Adjunction `ptSky ⋙ shPush c₀ ⊣ ker0Functor` between `ModuleCat ℚ` and `ShQ R`. -/
def adjSkyPushKer0 : (ptSky ⋙ shPush c₀) ⊣ ker0Functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V G =>
        { toFun := skyPushToFun V G
          invFun := skyPushInv V G
          left_inv := fun α => by
            apply Sheaf.hom_ext
            ext W : 2
            change (presheafHom (skyPushInv V G (skyPushToFun V G α))).app W =
              (presheafHom α).app W
            by_cases h0 : (0 : ℝ) ∈ unop W
            · rw [skyPushInv_app_pos V G (skyPushToFun V G α) W h0]
              have htop : (Opens.map c₀).obj (unop W) = ⊤ := (map_c₀_eq_top_iff _).2 h0
              ext x
              have hnat := congrArg
                (fun f => f ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm)
                  ((eqToHom (skyPush_obj_eq V (unop W) h0)) x)))
                ((presheafHom α).naturality (homOfLE (le_top : unop W ≤ ⊤)).op)
              change ((presheaf G).map (homOfLE (le_top : unop W ≤ ⊤)).op)
                (((presheafHom α).app (op ⊤)) ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm)
                  ((eqToHom (skyPush_obj_eq V (unop W) h0)) x))) = ((presheafHom α).app W) x
              rw [show ((presheaf G).map (homOfLE (le_top : unop W ≤ ⊤)).op)
                  (((presheafHom α).app (op ⊤)) _) =
                  ((presheafHom α).app W) (((presheaf ((ptSky ⋙ shPush c₀).obj V)).map
                    (homOfLE (le_top : unop W ≤ ⊤)).op)
                    ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm)
                      ((eqToHom (skyPush_obj_eq V (unop W) h0)) x))) from hnat.symm]
              congr 1
              have h1 : eqToHom (skyPush_obj_eq V (unop W) h0) ≫
                eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm ≫
                (presheaf ((ptSky ⋙ shPush c₀).obj V)).map
                  (homOfLE (le_top : unop W ≤ ⊤)).op = 𝟙 _ := by
                have hm : ((Opens.map c₀).map (homOfLE (le_top : unop W ≤ ⊤))).op =
                    eqToHom (by rw [(map_c₀_eq_top_iff ⊤).2 (Opens.mem_top 0), htop]) :=
                  Subsingleton.elim _ _
                have hmap : (presheaf ((ptSky ⋙ shPush c₀).obj V)).map
                    (homOfLE (le_top : unop W ≤ ⊤)).op =
                    eqToHom (congrArg (fun U => (presheaf (ptSky.obj V)).obj (op U))
                      (by rw [(map_c₀_eq_top_iff ⊤).2 (Opens.mem_top 0), htop])) := by
                  change (presheaf (ptSky.obj V)).map
                    ((Opens.map c₀).map (homOfLE (le_top : unop W ≤ ⊤))).op = _
                  rw [hm, eqToHom_map]
                rw [hmap]
                exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans
                  ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
              exact congrArg (fun f => f x) h1
            · rw [skyPushInv_app_neg V G (skyPushToFun V G α) W h0]
              have hbot : (Opens.map c₀).obj (unop W) = ⊥ := (map_c₀_eq_bot_iff _).2 h0
              have hsub : Subsingleton ((presheaf ((ptSky ⋙ shPush c₀).obj V)).obj W) := by
                change Subsingleton
                  ((presheaf (ptSky.obj V)).obj (op ((Opens.map c₀).obj (unop W))))
                rw [hbot]
                exact shQ_pt_bot_subsingleton (ptSky.obj V)
              ext x
              have hx : x = 0 := hsub.elim _ _
              rw [hx, map_zero, map_zero]
          right_inv := fun β => by
            ext v
            apply Subtype.ext
            change ((presheafHom (skyPushInv V G β)).app (op ⊤)
              ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm) v)) = (β v).1
            rw [skyPushInv_app_pos V G β (op ⊤) (Opens.mem_top 0)]
            have hG : (presheaf G).map (homOfLE (le_top : (⊤ : Opens R) ≤ ⊤)).op = 𝟙 _ := by
              have : (homOfLE (le_top : (⊤ : Opens R) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
              rw [this, (presheaf G).map_id]
            rw [hG, comp_id]
            change (β ((eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0)).symm ≫
              eqToHom (skyPush_obj_eq V ⊤ (Opens.mem_top 0))) v)).1 = (β v).1
            rw [eqToHom_trans, eqToHom_refl]
            rfl }
      homEquiv_naturality_left_symm := fun {V' V G} f β => by
        apply Sheaf.hom_ext
        ext W : 2
        by_cases h0 : (0 : ℝ) ∈ unop W
        · have htop : (Opens.map c₀).obj (unop W) = ⊤ := (map_c₀_eq_top_iff _).2 h0
          have hnat : (presheafHom ((shPush c₀).map (ptSky.map f))).app W ≫
              eqToHom (skyPush_obj_eq V (unop W) h0) =
              eqToHom (skyPush_obj_eq V' (unop W) h0) ≫ f := by
            have h1' : (presheaf (ptSky.obj V')).map (eqToHom (congrArg op htop)) ≫
                  (presheafHom (ptSky.map f)).app (op ⊤) =
                (presheafHom (ptSky.map f)).app (op ((Opens.map c₀).obj (unop W))) ≫
                  (presheaf (ptSky.obj V)).map (eqToHom (congrArg op htop)) := by
              have hn := (presheafHom (ptSky.map f)).naturality (eqToHom (congrArg op htop))
              simpa [eqToHom_map] using hn
            have htop_map : (presheafHom (ptSky.map f)).app (op ⊤) =
                eqToHom (ptSky_obj_top V') ≫ f ≫ eqToHom (ptSky_obj_top V).symm := ptSky_map_top f
            rw [htop_map] at h1'
            simp only [eqToHom_map] at h1'
            change (presheafHom (ptSky.map f)).app (op ((Opens.map c₀).obj (unop W))) ≫
                eqToHom (show (presheaf (ptSky.obj V)).obj (op ((Opens.map c₀).obj (unop W))) = V
                  from skyPush_obj_eq V (unop W) h0) =
              eqToHom (show (presheaf (ptSky.obj V')).obj (op ((Opens.map c₀).obj (unop W))) = V'
                from skyPush_obj_eq V' (unop W) h0) ≫ f
            have h2 : eqToHom (show (presheaf (ptSky.obj V')).obj
                  (op ((Opens.map c₀).obj (unop W))) = V' from skyPush_obj_eq V' (unop W) h0) =
                eqToHom (congrArg (fun U => (presheaf (ptSky.obj V')).obj (op U)) htop) ≫
                  eqToHom (ptSky_obj_top V') := (eqToHom_trans _ _).symm
            have h3 : eqToHom (show (presheaf (ptSky.obj V)).obj
                  (op ((Opens.map c₀).obj (unop W))) = V from skyPush_obj_eq V (unop W) h0) =
                eqToHom (congrArg (fun U => (presheaf (ptSky.obj V)).obj (op U)) htop) ≫
                  eqToHom (ptSky_obj_top V) := (eqToHom_trans _ _).symm
            rw [h2, h3, ← Category.assoc, ← h1']
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, comp_id]
            rw [← Category.assoc, eqToHom_trans]
          change (presheafHom (skyPushInv V' G (f ≫ β))).app W =
            (presheafHom ((shPush c₀).map (ptSky.map f))).app W ≫
              (presheafHom (skyPushInv V G β)).app W
          rw [skyPushInv_app_pos V' G (f ≫ β) W h0, skyPushInv_app_pos V G β W h0]
          simp only [← Category.assoc]
          rw [hnat]
        · change (presheafHom (skyPushInv V' G (f ≫ β))).app W =
            (presheafHom ((shPush c₀).map (ptSky.map f))).app W ≫
              (presheafHom (skyPushInv V G β)).app W
          rw [skyPushInv_app_neg V' G (f ≫ β) W h0, skyPushInv_app_neg V G β W h0, comp_zero]
      homEquiv_naturality_right := fun {V G G'} α g => by
        ext v
        apply Subtype.ext
        rfl }

/-- Adjunction `shPush c₀ ⊣ c0ShriekAb` on `ShQ`. -/
def adjC0Ab : shPush c₀ ⊣ c0ShriekAb :=
  (eShQPt.toAdjunction.comp adjSkyPushKer0).ofNatIsoLeft
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eShQPt.unitIso.symm (shPush c₀) ≪≫
      Functor.leftUnitor (shPush c₀))

instance instPreservesFiniteColimitsShPushC0 : PreservesFiniteColimits (shPush c₀) :=
  letI := adjC0Ab.isLeftAdjoint
  inferInstance

instance instAdditiveC0ShriekAb : c0ShriekAb.Additive :=
  letI := adjC0Ab.isRightAdjoint
  Functor.additive_of_preserves_binary_products c0ShriekAb

/-- Every `ℚ`-vector space is injective in `ModuleCat.{0} ℚ`. -/
instance instInjectiveModuleCatQ (V : ModuleCat.{0} ℚ) : Injective V where
  factors {A B} g i _ := by
    have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).mp inferInstance
    let rng : Submodule ℚ B := LinearMap.range i.hom
    obtain ⟨comp, hcompl⟩ := Submodule.exists_isCompl rng
    let eRng : A ≃ₗ[ℚ] rng := LinearEquiv.ofInjective i.hom hinj
    let proj : B →ₗ[ℚ] rng := Submodule.projectionOnto rng comp hcompl
    refine ⟨ModuleCat.ofHom (g.hom.comp (eRng.symm.toLinearMap.comp proj)), ?_⟩
    ext x
    change g (eRng.symm (proj (i x))) = g x
    have hp : proj (i x) = eRng x := Submodule.projectionOnto_apply_left hcompl (eRng x)
    rw [hp, eRng.symm_apply_apply]

/-- Every sheaf in `ShQ Pt` is injective (via `eShQPt : ShQ Pt ≌ ModuleCat.{0} ℚ`). -/
instance instInjectiveShQPt (F : ShQ Pt) : Injective F :=
  Injective.of_iso (eShQPt.unitIso.app F).symm
    (eShQPt.toAdjunction.map_injective (eShQPt.functor.obj F) inferInstance)

lemma isKInjective_of_pt (K : HomotopyCategory.Plus (ShQ Pt)) :
    CochainComplex.IsKInjective K.1.as := by
  have hK := K.property
  change HomotopyCategory.plus (ShQ Pt) ((HomotopyCategory.quotient _ _).obj K.1.as) at hK
  rw [HomotopyCategory.plus_quotient_obj_iff] at hK
  obtain ⟨n, hn⟩ := hK
  exact CochainComplex.isKInjective_of_injective K.1.as n

instance instFullQhPt : (DerivedCategory.Plus.Qh (C := ShQ Pt)).Full where
  map_surjective {K L} f :=
    (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective K L (isKInjective_of_pt L)).2 f

instance instFaithfulQhPt : (DerivedCategory.Plus.Qh (C := ShQ Pt)).Faithful where
  map_injective {K L} _ _ h :=
    (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective K L (isKInjective_of_pt L)).1 h

instance instIsEquivQhPt : (DerivedCategory.Plus.Qh (C := ShQ Pt)).IsEquivalence where

def ePtD : HomotopyCategory.Plus (ShQ Pt) ≌ DPlus Pt :=
  (DerivedCategory.Plus.Qh (C := ShQ Pt)).asEquivalence

def QhInjR : HomotopyCategory.Plus (InjectiveObject (ShQ R)) ⥤ DPlus R :=
  (InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

lemma isKInjective_injR (I : HomotopyCategory.Plus (InjectiveObject (ShQ R))) :
    CochainComplex.IsKInjective
      (((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I).1.as) := by
  have hI := I.property
  change HomotopyCategory.plus (InjectiveObject (ShQ R))
    ((HomotopyCategory.quotient _ _).obj I.1.as) at hI
  rw [HomotopyCategory.plus_quotient_obj_iff] at hI
  obtain ⟨n, hn⟩ := hI
  let L : CochainComplex (ShQ R) ℤ :=
    (((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I).1.as)
  have : L.IsStrictlyGE n :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι (ShQ R)).mapHomologicalComplex (.up ℤ)).obj I.1.as) n)
  exact CochainComplex.isKInjective_of_injective L n

instance instFullQhInjR : QhInjR.Full where
  map_surjective {I J} f := by
    obtain ⟨g, hg⟩ :=
      (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ (isKInjective_injR J)).2 f
    exact ⟨((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus).preimage g, by
      dsimp [QhInjR]
      rw [Functor.map_preimage, hg]⟩

instance instFaithfulQhInjR : QhInjR.Faithful where
  map_injective {I J} _ _ h := by
    have h1 := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ (isKInjective_injR J)).1 h
    exact ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus).map_injective h1

instance instEssSurjQhInjR : QhInjR.EssSurj where
  mem_essImage Y := by
    obtain ⟨n, hn⟩ := Y.property
    have : Y.IsGE n := (Y.isGE_ι_obj_iff n).1 hn
    obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y n
    exact ⟨(HomotopyCategory.Plus.quotient _).obj L, ⟨e⟩⟩

instance instIsEquivQhInjR : QhInjR.IsEquivalence where

def eInjR : HomotopyCategory.Plus (InjectiveObject (ShQ R)) ≌ DPlus R :=
  QhInjR.asEquivalence

def adjC0CpxUnit (K : CochainComplex (ShQ Pt) ℤ) :
    K ⟶ (c0ShriekAb.mapHomologicalComplex (.up ℤ)).obj
      (((shPush c₀).mapHomologicalComplex (.up ℤ)).obj K) where
  f n := adjC0Ab.unit.app (K.X n)
  comm' _ _ _ := (adjC0Ab.unit.naturality _).symm

def adjC0CpxCounit (K : CochainComplex (ShQ R) ℤ) :
    ((shPush c₀).mapHomologicalComplex (.up ℤ)).obj
      ((c0ShriekAb.mapHomologicalComplex (.up ℤ)).obj K) ⟶ K where
  f n := adjC0Ab.counit.app (K.X n)
  comm' _ _ _ := (adjC0Ab.counit.naturality _).symm

/-- Lift `adjC0Ab` directly to `HomotopyCategory`. -/
def adjC0H :
    (shPush c₀).mapHomotopyCategory (.up ℤ) ⊣ c0ShriekAb.mapHomotopyCategory (.up ℤ) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun K => (HomotopyCategory.quotient _ _).map (adjC0CpxUnit K.as)
          naturality := by
            rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
            change (HomotopyCategory.quotient _ _).map f ≫
                (HomotopyCategory.quotient _ _).map (adjC0CpxUnit L) =
              (HomotopyCategory.quotient _ _).map (adjC0CpxUnit K) ≫
                (HomotopyCategory.quotient _ _).map
                  ((c0ShriekAb.mapHomologicalComplex (.up ℤ)).map
                    (((shPush c₀).mapHomologicalComplex (.up ℤ)).map f))
            rw [← (HomotopyCategory.quotient _ _).map_comp,
              ← (HomotopyCategory.quotient _ _).map_comp]
            apply congrArg (HomotopyCategory.quotient _ _).map
            ext n
            exact adjC0Ab.unit.naturality (f.f n) }
      counit :=
        { app := fun K => (HomotopyCategory.quotient _ _).map (adjC0CpxCounit K.as)
          naturality := by
            rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩
            change (HomotopyCategory.quotient _ _).map
                  (((shPush c₀).mapHomologicalComplex (.up ℤ)).map
                    ((c0ShriekAb.mapHomologicalComplex (.up ℤ)).map f)) ≫
                (HomotopyCategory.quotient _ _).map (adjC0CpxCounit L) =
              (HomotopyCategory.quotient _ _).map (adjC0CpxCounit K) ≫
                (HomotopyCategory.quotient _ _).map f
            rw [← (HomotopyCategory.quotient _ _).map_comp,
              ← (HomotopyCategory.quotient _ _).map_comp]
            apply congrArg (HomotopyCategory.quotient _ _).map
            ext n
            exact adjC0Ab.counit.naturality (f.f n) }
      left_triangle := by
        ext K : 2
        obtain ⟨K⟩ := K
        change (HomotopyCategory.quotient _ _).map
            (((shPush c₀).mapHomologicalComplex (.up ℤ)).map (adjC0CpxUnit K)) ≫
            (HomotopyCategory.quotient _ _).map
              (adjC0CpxCounit (((shPush c₀).mapHomologicalComplex (.up ℤ)).obj K)) =
          (HomotopyCategory.quotient _ _).map (𝟙 _)
        rw [← (HomotopyCategory.quotient _ _).map_comp]
        apply congrArg (HomotopyCategory.quotient _ _).map
        ext n
        exact adjC0Ab.left_triangle_components (K.X n)
      right_triangle := by
        ext K : 2
        obtain ⟨K⟩ := K
        change (HomotopyCategory.quotient _ _).map
            (adjC0CpxUnit ((c0ShriekAb.mapHomologicalComplex (.up ℤ)).obj K)) ≫
            (HomotopyCategory.quotient _ _).map
              ((c0ShriekAb.mapHomologicalComplex (.up ℤ)).map (adjC0CpxCounit K)) =
          (HomotopyCategory.quotient _ _).map (𝟙 _)
        rw [← (HomotopyCategory.quotient _ _).map_comp]
        apply congrArg (HomotopyCategory.quotient _ _).map
        ext n
        exact adjC0Ab.right_triangle_components (K.X n) }

/-- Restrict `adjC0H` to `HomotopyCategory.Plus`. -/
def adjC0HPlus : (shPush c₀).mapHomotopyCategoryPlus ⊣ c0ShriekAb.mapHomotopyCategoryPlus :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => ObjectProperty.homMk ((adjC0H.homEquiv X.obj Y.obj) f.hom)
          invFun := fun g => ObjectProperty.homMk ((adjC0H.homEquiv X.obj Y.obj).symm g.hom)
          left_inv := fun f => by
            apply (HomotopyCategory.Plus.ι (ShQ R)).map_injective
            exact (adjC0H.homEquiv X.obj Y.obj).left_inv f.hom
          right_inv := fun g => by
            apply (HomotopyCategory.Plus.ι (ShQ Pt)).map_injective
            exact (adjC0H.homEquiv X.obj Y.obj).right_inv g.hom }
      homEquiv_naturality_left_symm := fun f g => by
        apply (HomotopyCategory.Plus.ι (ShQ R)).map_injective
        exact adjC0H.homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := fun f g => by
        apply (HomotopyCategory.Plus.ι (ShQ Pt)).map_injective
        exact adjC0H.homEquiv_naturality_right f.hom g.hom }

abbrev c0ShriekH :
    HomotopyCategory.Plus (InjectiveObject (ShQ R)) ⥤ HomotopyCategory.Plus (ShQ Pt) :=
  (InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus ⋙ c0ShriekAb.mapHomotopyCategoryPlus

def adjC0OnKEq1 (X : HomotopyCategory.Plus (ShQ Pt))
    (I : HomotopyCategory.Plus (InjectiveObject (ShQ R))) :
    (eInjR.inverse.obj (DerivedCategory.Plus.Qh.obj
        ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ⟶ I) ≃
    (DerivedCategory.Plus.Qh.obj ((shPush c₀).mapHomotopyCategoryPlus.obj X) ⟶
      eInjR.functor.obj I) where
  toFun f :=
    eInjR.counitIso.inv.app (DerivedCategory.Plus.Qh.obj
      ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ≫ eInjR.functor.map f
  invFun g :=
    eInjR.fullyFaithfulFunctor.preimage
      (eInjR.counitIso.hom.app (DerivedCategory.Plus.Qh.obj
        ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ≫ g)
  left_inv f := by
    apply eInjR.functor.map_injective
    dsimp only
    rw [Functor.FullyFaithful.map_preimage, ← Category.assoc, Iso.hom_inv_id_app]
    exact id_comp _
  right_inv g := by
    dsimp only
    rw [Functor.FullyFaithful.map_preimage, ← Category.assoc, Iso.inv_hom_id_app]
    exact id_comp _

def adjC0OnKEq2 (X : HomotopyCategory.Plus (ShQ Pt))
    (I : HomotopyCategory.Plus (InjectiveObject (ShQ R))) :
    (DerivedCategory.Plus.Qh.obj ((shPush c₀).mapHomotopyCategoryPlus.obj X) ⟶
      eInjR.functor.obj I) ≃
    ((shPush c₀).mapHomotopyCategoryPlus.obj X ⟶
      (InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I) :=
  (Equiv.ofBijective DerivedCategory.Plus.Qh.map
    (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
      ((shPush c₀).mapHomotopyCategoryPlus.obj X)
      ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I)
      (isKInjective_injR I))).symm

lemma adjC0OnKEq2_symm_apply (X : HomotopyCategory.Plus (ShQ Pt))
    (I : HomotopyCategory.Plus (InjectiveObject (ShQ R)))
    (h : (shPush c₀).mapHomotopyCategoryPlus.obj X ⟶
      (InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I) :
    (adjC0OnKEq2 X I).symm h = DerivedCategory.Plus.Qh.map h := rfl

lemma adjC0OnKEq2_map (X : HomotopyCategory.Plus (ShQ Pt))
    (I : HomotopyCategory.Plus (InjectiveObject (ShQ R)))
    (y : DerivedCategory.Plus.Qh.obj ((shPush c₀).mapHomotopyCategoryPlus.obj X) ⟶
      eInjR.functor.obj I) :
    DerivedCategory.Plus.Qh.map (adjC0OnKEq2 X I y) = y :=
  (adjC0OnKEq2 X I).symm_apply_apply y

lemma eInjR_functor_map {I J : HomotopyCategory.Plus (InjectiveObject (ShQ R))} (g : I ⟶ J) :
    eInjR.functor.map g =
      DerivedCategory.Plus.Qh.map ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.map g) := rfl

lemma adjC0OnKEq1_apply (X : HomotopyCategory.Plus (ShQ Pt))
    (I : HomotopyCategory.Plus (InjectiveObject (ShQ R)))
    (f : eInjR.inverse.obj (DerivedCategory.Plus.Qh.obj
        ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ⟶ I) :
    adjC0OnKEq1 X I f =
      eInjR.counitIso.inv.app (DerivedCategory.Plus.Qh.obj
        ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ≫ eInjR.functor.map f := rfl

lemma adjC0OnKEq1_map_symm (X : HomotopyCategory.Plus (ShQ Pt))
    (I : HomotopyCategory.Plus (InjectiveObject (ShQ R)))
    (g : DerivedCategory.Plus.Qh.obj ((shPush c₀).mapHomotopyCategoryPlus.obj X) ⟶
      eInjR.functor.obj I) :
    eInjR.functor.map ((adjC0OnKEq1 X I).symm g) =
      eInjR.counitIso.hom.app (DerivedCategory.Plus.Qh.obj
        ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ≫ g :=
  eInjR.fullyFaithfulFunctor.map_preimage _

/-- Two-step adjunction on homotopy categories:
`(shPush c₀).mapHomotopyCategoryPlus ⋙ Qh ⋙ eInjR.inverse ⊣ c0ShriekH`. -/
def adjC0OnK :
    ((shPush c₀).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙ eInjR.inverse) ⊣ c0ShriekH :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X I =>
        (adjC0OnKEq1 X I).trans ((adjC0OnKEq2 X I).trans
          (adjC0HPlus.homEquiv X ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I)))
      homEquiv_naturality_left_symm := fun {X' X I} f g => by
        apply eInjR.functor.map_injective
        let g' := (adjC0HPlus.homEquiv X
          ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I)).symm g
        have hfg : (adjC0HPlus.homEquiv X'
            ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I)).symm (f ≫ g) =
            (shPush c₀).mapHomotopyCategoryPlus.map f ≫ g' :=
          adjC0HPlus.homEquiv_naturality_left_symm f g
        have hLHS : eInjR.functor.map ((adjC0OnKEq1 X' I).symm ((adjC0OnKEq2 X' I).symm
            ((adjC0HPlus.homEquiv X'
              ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.obj I)).symm (f ≫ g)))) =
            eInjR.counitIso.hom.app (DerivedCategory.Plus.Qh.obj
              ((shPush c₀).mapHomotopyCategoryPlus.obj X')) ≫
              DerivedCategory.Plus.Qh.map ((shPush c₀).mapHomotopyCategoryPlus.map f) ≫
              DerivedCategory.Plus.Qh.map g' := by
          rw [adjC0OnKEq1_map_symm, adjC0OnKEq2_symm_apply, hfg, DerivedCategory.Plus.Qh.map_comp]
          rfl
        have hRHS : eInjR.functor.map (eInjR.inverse.map
            (DerivedCategory.Plus.Qh.map ((shPush c₀).mapHomotopyCategoryPlus.map f)) ≫
            (adjC0OnKEq1 X I).symm ((adjC0OnKEq2 X I).symm g')) =
            eInjR.functor.map (eInjR.inverse.map
              (DerivedCategory.Plus.Qh.map ((shPush c₀).mapHomotopyCategoryPlus.map f))) ≫
              eInjR.counitIso.hom.app (DerivedCategory.Plus.Qh.obj
                ((shPush c₀).mapHomotopyCategoryPlus.obj X)) ≫
              DerivedCategory.Plus.Qh.map g' := by
          rw [eInjR.functor.map_comp, adjC0OnKEq1_map_symm, adjC0OnKEq2_symm_apply]
          rfl
        have hnat := eInjR.counitIso.hom.naturality
          (DerivedCategory.Plus.Qh.map ((shPush c₀).mapHomotopyCategoryPlus.map f))
        dsimp only [Functor.comp_map, Functor.id_map] at hnat
        exact hLHS.trans (((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ DerivedCategory.Plus.Qh.map g') hnat.symm).trans
            (Category.assoc _ _ _))).trans hRHS.symm)
      homEquiv_naturality_right := fun {X I I'} f g => by
        change (adjC0HPlus.homEquiv X _) (adjC0OnKEq2 X I' ((adjC0OnKEq1 X I') (f ≫ g))) =
          (adjC0HPlus.homEquiv X _) (adjC0OnKEq2 X I ((adjC0OnKEq1 X I) f)) ≫
            c0ShriekAb.mapHomotopyCategoryPlus.map
              ((InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.map g)
        have h1 : adjC0OnKEq2 X I' ((adjC0OnKEq1 X I') (f ≫ g)) =
            adjC0OnKEq2 X I ((adjC0OnKEq1 X I) f) ≫
              (InjectiveObject.ι (ShQ R)).mapHomotopyCategoryPlus.map g := by
          apply (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ (isKInjective_injR I')).1
          exact (adjC0OnKEq2_map X I' ((adjC0OnKEq1 X I') (f ≫ g))).trans
            (((congrArg (eInjR.counitIso.inv.app _ ≫ ·) (eInjR.functor.map_comp f g)).trans
              (Category.assoc _ _ _).symm).trans
              ((congrArg (· ≫ eInjR.functor.map g)
                (adjC0OnKEq2_map X I ((adjC0OnKEq1 X I) f)).symm).trans
                ((congrArg (_ ≫ ·) (eInjR_functor_map g)).trans
                  (DerivedCategory.Plus.Qh.map_comp _ _).symm)))
        rw [h1, adjC0HPlus.homEquiv_naturality_right] }

/-- Compatibility `ePtD.functor ⋙ pushD c₀ ≅ (shPush c₀).mapHomotopyCategoryPlus ⋙ Qh`. -/
def pushDC0QhIso :
    ePtD.functor ⋙ pushD c₀ ≅
      (shPush c₀).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  NatIso.ofComponents
    (fun K =>
      { hom := ObjectProperty.homMk ((shPush c₀).mapDerivedCategoryFactorsh.hom.app K.obj)
        inv := ObjectProperty.homMk ((shPush c₀).mapDerivedCategoryFactorsh.inv.app K.obj)
        hom_inv_id := DerivedCategory.Plus.ι.map_injective
          ((shPush c₀).mapDerivedCategoryFactorsh.hom_inv_id_app K.obj)
        inv_hom_id := DerivedCategory.Plus.ι.map_injective
          ((shPush c₀).mapDerivedCategoryFactorsh.inv_hom_id_app K.obj) })
    (fun f => DerivedCategory.Plus.ι.map_injective
      ((shPush c₀).mapDerivedCategoryFactorsh.hom.naturality f.hom))

/-- Derived right adjoint `c₀^! : DPlus R ⥤ DPlus Pt`. -/
def c0ShriekD : DPlus R ⥤ DPlus Pt :=
  eInjR.inverse ⋙ c0ShriekH ⋙ ePtD.functor

/-- Derived adjunction `pushD c₀ ⊣ c0ShriekD` on `DPlus`. -/
def adjC0D : pushD c₀ ⊣ c0ShriekD :=
  let base := (ePtD.symm.toAdjunction.comp adjC0OnK).comp eInjR.toAdjunction
  let isoL :
      ePtD.inverse ⋙
        ((shPush c₀).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙ eInjR.inverse) ⋙
        eInjR.functor ≅ pushD c₀ :=
    Functor.isoWhiskerLeft ePtD.inverse
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (shPush c₀).mapHomotopyCategoryPlus
          (Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft DerivedCategory.Plus.Qh eInjR.counitIso ≪≫
            Functor.rightUnitor _) ≪≫
        pushDC0QhIso.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ePtD.counitIso (pushD c₀) ≪≫
      Functor.leftUnitor (pushD c₀)
  (base.ofNatIsoLeft isoL).ofNatIsoRight (Functor.associator eInjR.inverse c0ShriekH ePtD.functor)

/-- Exact functor on `DPlus` preserves identity functor up to canonical iso. -/
def exactMapDPlusIdIso (X : TopCat.{0}) : exactMapDPlus (𝟭 (ShQ X)) ≅ 𝟭 (DPlus X) :=
  let eD : (𝟭 (ShQ X)).mapDerivedCategory ≅ 𝟭 (DerivedCategory (ShQ X)) :=
    Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      ((𝟭 (ShQ X)).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      DerivedCategory.Q
      (𝟭 (ShQ X)).mapDerivedCategory (𝟭 (DerivedCategory (ShQ X)))
      (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso (ShQ X) (.up ℤ))
        DerivedCategory.Q ≪≫ (Functor.leftUnitor _))
  NatIso.ofComponents
    (fun K =>
      { hom := ObjectProperty.homMk (eD.hom.app K.obj)
        inv := ObjectProperty.homMk (eD.inv.app K.obj)
        hom_inv_id := DerivedCategory.Plus.ι.map_injective (eD.hom_inv_id_app K.obj)
        inv_hom_id := DerivedCategory.Plus.ι.map_injective (eD.inv_hom_id_app K.obj) })
    (fun f => DerivedCategory.Plus.ι.map_injective (eD.hom.naturality f.hom))

def pushDIdIso (X : TopCat.{0}) : pushD (𝟙 X) ≅ 𝟭 (DPlus X) :=
  exactMapDPlusNatIso (shPushIdIso X) ≪≫ exactMapDPlusIdIso X

def adjIdD (X : TopCat.{0}) : pushD (𝟙 X) ⊣ 𝟭 (DPlus X) :=
  Adjunction.id.ofNatIsoLeft (pushDIdIso X).symm

/-! ### Part C: `IsIso (shPBC)` and `IsIso (pbcD)` for all 4 squares -/

lemma exactMapDPlusNatTrans_eq_natIso_hom {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) :
    exactMapDPlusNatTrans e.hom = (exactMapDPlusNatIso e).hom := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  rfl

lemma isIso_pbcD_of_isIso_shPBC {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z}
    {w : Y ⟶ W} {r : Z ⟶ W}
    [PreservesFiniteColimits (shPush v)] [PreservesFiniteColimits (shPush w)]
    (hsq : u ≫ w = v ≫ r) [IsIso (shPBC hsq)] :
    IsIso (pbcD hsq) := by
  dsimp only [pbcD]
  have h1 : IsIso (exactMapDPlusCompIso (shPush w) (shPull r)).inv := inferInstance
  have h : IsIso (exactMapDPlusNatTrans (shPBC hsq)) := by
    change IsIso (exactMapDPlusNatTrans (asIso (shPBC hsq)).hom)
    rw [exactMapDPlusNatTrans_eq_natIso_hom]
    infer_instance
  have h2 : IsIso (exactMapDPlusCompIso (shPull u) (shPush v)).hom := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h h2)

lemma shPBC_app_eq {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z} {w : Y ⟶ W} {r : Z ⟶ W}
    (hsq : u ≫ w = v ≫ r) (F : ShQ Y) :
    (shPBC hsq).app F =
      ((shAdj r).homEquiv ((shPush w).obj F) ((shPull u ⋙ shPush v).obj F)).symm
        ((shPush w).map ((shAdj u).unit.app F) ≫
          (eqToIso (congrArg shPush hsq)).hom.app ((shPull u).obj F)) := by
  rw [Adjunction.homEquiv_counit]
  dsimp only [shPBC, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_inv_app,
    Functor.rightUnitor_hom_app]
  simp only [id_comp, comp_id]
  exact congrArg (_ ≫ ·) (comp_id _)

lemma shPBC_homEquiv {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z} {w : Y ⟶ W} {r : Z ⟶ W}
    (hsq : u ≫ w = v ≫ r) (F : ShQ Y) :
    (shAdj r).homEquiv ((shPush w).obj F) ((shPull u ⋙ shPush v).obj F) ((shPBC hsq).app F) =
      (shPush w).map ((shAdj u).unit.app F) ≫
        (eqToIso (congrArg shPush hsq)).hom.app ((shPull u).obj F) := by
  rw [shPBC_app_eq]
  exact Equiv.apply_symm_apply _ _

lemma eqToIso_shPush_app_apply {X Y : TopCat.{0}} {p q : X ⟶ Y} (hpq : p = q)
    (G : ShQ X) (U : (Opens Y)ᵒᵖ) (x : (presheaf ((shPush p).obj G)).obj U) :
    ((presheafHom ((eqToIso (congrArg shPush hpq)).hom.app G)).app U) x =
      cast (congrArg (fun k : X ⟶ Y => ((presheaf G).obj (op ((Opens.map k).obj (unop U))) : Type))
        hpq) x := by
  subst hpq
  rfl

lemma eqToIso_shPush_app_id_apply {X Y : TopCat.{0}} {p q : X ⟶ Y} (hpq : p = q)
    (G : ShQ X) (U : (Opens Y)ᵒᵖ)
    (hmap : (Opens.map p).obj (unop U) = (Opens.map q).obj (unop U))
    (x : (presheaf ((shPush p).obj G)).obj U) :
    ((presheafHom ((eqToIso (congrArg shPush hpq)).hom.app G)).app U) x =
      cast (congrArg (fun V => ((presheaf G).obj (op V) : Type)) hmap) x := by
  subst hpq
  rfl

lemma shPBC_id_vert_eq {X Y : TopCat.{0}} (u : X ⟶ Y) (hsq : u ≫ 𝟙 Y = 𝟙 X ≫ u) :
    shPBC hsq =
      Functor.whiskerRight (shPushIdIso Y).hom (shPull u) ≫
        (Functor.leftUnitor (shPull u)).hom ≫
        (Functor.rightUnitor (shPull u)).inv ≫
        Functor.whiskerLeft (shPull u) (shPushIdIso X).inv := by
  ext F : 2
  apply ((shAdj u).homEquiv ((shPush (𝟙 Y)).obj F) ((shPull u ⋙ shPush (𝟙 X)).obj F)).injective
  rw [shPBC_homEquiv]
  have hid1 : (shPull u).map ((shPushIdIso Y).hom.app F) ≫ 𝟙 ((shPull u).obj F) ≫
      𝟙 ((shPull u).obj F) ≫ (shPushIdIso X).inv.app ((shPull u).obj F) =
      (shPull u).map ((shPushIdIso Y).hom.app F) ≫ (shPushIdIso X).inv.app ((shPull u).obj F) := by
    simp
  have hRHS : ((shAdj u).homEquiv ((shPush (𝟙 Y)).obj F) ((shPull u ⋙ shPush (𝟙 X)).obj F))
      (((Functor.whiskerRight (shPushIdIso Y).hom (shPull u) ≫
        (Functor.leftUnitor (shPull u)).hom ≫ (Functor.rightUnitor (shPull u)).inv ≫
        Functor.whiskerLeft (shPull u) (shPushIdIso X).inv).app F)) =
      ((shPushIdIso Y).hom.app F ≫ (shAdj u).unit.app F) ≫
        (shPush u).map ((shPushIdIso X).inv.app ((shPull u).obj F)) := by
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app]
    rw [hid1, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ (shPush u).map ((shPushIdIso X).inv.app ((shPull u).obj F)))
      ((shAdj u).unit.naturality ((shPushIdIso Y).hom.app F)).symm
  refine (shHom_ext fun W x => ?_).trans hRHS.symm
  exact eqToIso_shPush_app_id_apply hsq ((shPull u).obj F) W rfl
    (((presheafHom ((shPush (𝟙 Y)).map ((shAdj u).unit.app F))).app W) x)

lemma isIso_shPBC_of_id_vert {X Y : TopCat.{0}} (u r : X ⟶ Y) (hsq : u ≫ 𝟙 Y = 𝟙 X ≫ r) :
    IsIso (shPBC hsq) := by
  have hur : u = r := by simpa using hsq
  subst hur
  rw [shPBC_id_vert_eq u hsq]
  infer_instance

local instance isIso_shPBC_DEGH : IsIso (shPBC isPullback_DEGH.w) :=
  isIso_shPBC_of_id_vert e₀ e₀ isPullback_DEGH.w

local instance isIso_shPBC_CEFH : IsIso (shPBC isPullback_CEFH.w) :=
  isIso_shPBC_of_id_vert (d₀ ≫ e₀) (𝟙 R ≫ e₀) isPullback_CEFH.w

lemma shPullIdIso_unit (X : TopCat.{0}) (F : ShQ X) :
    (shAdj (𝟙 X)).unit.app F ≫ (shPush (𝟙 X)).map ((shPullIdIso X).hom.app F) =
      (shPushIdIso X).inv.app F := by
  have h := Adjunction.unit_leftAdjointUniq_hom (shAdj (𝟙 X))
    (Adjunction.id.ofNatIsoRight (shPushIdIso X).symm)
  have hF := congrArg (fun τ => τ.app F) h
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Adjunction.ofNatIsoRight,
    Adjunction.id, Functor.whiskerLeft_app, id_comp] at hF
  exact hF

lemma shPullIdIso_inv_eq (X : TopCat.{0}) (F : ShQ X) :
    (shPullIdIso X).inv.app F =
      (shAdj (𝟙 X)).unit.app F ≫ (shPushIdIso X).hom.app ((shPull (𝟙 X)).obj F) := by
  have h := Adjunction.unit_leftAdjointUniq_hom
    (Adjunction.id.ofNatIsoRight (shPushIdIso X).symm) (shAdj (𝟙 X))
  have hF := congrArg (fun τ => τ.app F) h
  have hF' : (shPushIdIso X).inv.app F ≫ (shPush (𝟙 X)).map ((shPullIdIso X).inv.app F) =
      (shAdj (𝟙 X)).unit.app F := by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Adjunction.ofNatIsoRight,
      Adjunction.id, Functor.whiskerLeft_app, id_comp] at hF
    exact hF
  have hnat := ((shPushIdIso X).hom.naturality ((shPullIdIso X).inv.app F)).symm
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  calc (shPullIdIso X).inv.app F
      = 𝟙 F ≫ (shPullIdIso X).inv.app F := (id_comp _).symm
    _ = ((shPushIdIso X).inv.app F ≫ (shPushIdIso X).hom.app F) ≫ (shPullIdIso X).inv.app F := by
        rw [Iso.inv_hom_id_app]; rfl
    _ = (shPushIdIso X).inv.app F ≫
          ((shPush (𝟙 X)).map ((shPullIdIso X).inv.app F) ≫
            (shPushIdIso X).hom.app ((shPull (𝟙 X)).obj F)) := by
        rw [Category.assoc, hnat]
    _ = ((shPushIdIso X).inv.app F ≫ (shPush (𝟙 X)).map ((shPullIdIso X).inv.app F)) ≫
          (shPushIdIso X).hom.app ((shPull (𝟙 X)).obj F) := by
        rw [← Category.assoc]
    _ = (shAdj (𝟙 X)).unit.app F ≫ (shPushIdIso X).hom.app ((shPull (𝟙 X)).obj F) := by
        rw [hF']

lemma shPBC_ABFG_eq :
    shPBC isPullback_ABFG.w =
      Functor.whiskerLeft (shPush (c₀ ≫ 𝟙 R)) (shPullIdIso R).hom ≫
        (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv ≫
        Functor.whiskerRight (shPullIdIso Pt).inv (shPush (c₀ ≫ 𝟙 R)) := by
  ext F : 2
  apply ((shAdj (𝟙 R)).homEquiv _ _).injective
  rw [shPBC_homEquiv]
  have hRHS : ((shAdj (𝟙 R)).homEquiv _ _)
      (((shPush (c₀ ≫ 𝟙 R)).whiskerLeft (shPullIdIso R).hom ≫
        (shPush (c₀ ≫ 𝟙 R)).rightUnitor.hom ≫ (shPush (c₀ ≫ 𝟙 R)).leftUnitor.inv ≫
        Functor.whiskerRight (shPullIdIso Pt).inv (shPush (c₀ ≫ 𝟙 R))).app F) =
      (shPushIdIso R).inv.app ((shPush (c₀ ≫ 𝟙 R)).obj F) ≫
        (shPush (𝟙 R)).map ((shPush (c₀ ≫ 𝟙 R)).map ((shAdj (𝟙 Pt)).unit.app F)) ≫
        (shPush (𝟙 R)).map ((shPush (c₀ ≫ 𝟙 R)).map
          ((shPushIdIso Pt).hom.app ((shPull (𝟙 Pt)).obj F))) := by
    rw [Adjunction.homEquiv_unit]
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.comp_obj, Functor.id_obj]
    rw [id_comp, id_comp, shPullIdIso_inv_eq, (shPush (c₀ ≫ 𝟙 R)).map_comp,
      (shPush (𝟙 R)).map_comp, (shPush (𝟙 R)).map_comp, ← Category.assoc,
      shPullIdIso_unit]
  rw [hRHS]
  apply shHom_ext
  intro W x
  have h1 := eqToIso_shPush_app_id_apply isPullback_ABFG.w ((shPull (𝟙 Pt)).obj F) W rfl
    (((presheafHom ((shPush (c₀ ≫ 𝟙 R)).map ((shAdj (𝟙 Pt)).unit.app F))).app W) x)
  exact h1

local instance isIso_shPBC_ABFG : IsIso (shPBC isPullback_ABFG.w) :=
  shPBC_ABFG_eq.symm ▸ inferInstance

def c0d0Iso : shPush c₀ ⋙ shPush d₀ ≅ shPush c₀ :=
  eqToIso (by change shPush (c₀ ≫ d₀) = shPush c₀; rw [c₀_comp_d₀])

lemma shPullD0IsoPush_unit (G : ShQ R) :
    (shAdj d₀).unit.app G ≫ (shPush d₀).map (shPullD0IsoPush.hom.app G) =
      shPushD0CompIso.inv.app G := by
  have h := Adjunction.unit_leftAdjointUniq_hom (shAdj d₀) adjPushD0
  exact congrArg (fun τ => τ.app G) h

lemma shPBC_ABCD_eq :
    shPBC isPullback_ABCD.w =
      Functor.whiskerLeft (shPush c₀) shPullD0IsoPush.hom ≫
        c0d0Iso.hom ≫
        (Functor.leftUnitor (shPush c₀)).inv ≫
        Functor.whiskerRight (shPullIdIso Pt).inv (shPush c₀) := by
  ext F : 2
  apply ((shAdj d₀).homEquiv _ _).injective
  rw [shPBC_homEquiv]
  have hRHS : ((shAdj d₀).homEquiv _ _)
      (((shPush c₀).whiskerLeft shPullD0IsoPush.hom ≫
        c0d0Iso.hom ≫ (shPush c₀).leftUnitor.inv ≫
        Functor.whiskerRight (shPullIdIso Pt).inv (shPush c₀)).app F) =
      shPushD0CompIso.inv.app ((shPush c₀).obj F) ≫
        (shPush d₀).map (c0d0Iso.hom.app F) ≫
        (shPush d₀).map ((shPush c₀).map ((shAdj (𝟙 Pt)).unit.app F)) ≫
        (shPush d₀).map ((shPush c₀).map ((shPushIdIso Pt).hom.app ((shPull (𝟙 Pt)).obj F))) := by
    rw [Adjunction.homEquiv_unit]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.leftUnitor_inv_app, shPullIdIso_inv_eq,
      Functor.map_comp, comp_id, ← Category.assoc, shPullD0IsoPush_unit]
  rw [hRHS]
  apply shHom_ext
  intro W x
  have hnat := ((eqToIso (congrArg shPush isPullback_ABCD.w)).hom).naturality
    ((shAdj (𝟙 Pt)).unit.app F)
  have hL : ((presheafHom ((shPush c₀).map ((shAdj (𝟙 Pt)).unit.app F) ≫
      (eqToIso (congrArg shPush isPullback_ABCD.w)).hom.app ((shPull (𝟙 Pt)).obj F))).app W) x =
      ((presheafHom ((shPush d₀).map ((shPush c₀).map ((shAdj (𝟙 Pt)).unit.app F)))).app W)
        (((presheafHom ((eqToIso (congrArg shPush isPullback_ABCD.w)).hom.app F)).app W) x) :=
    congrArg (fun (α : (shPush (𝟙 Pt ≫ c₀)).obj F ⟶
        (shPush (c₀ ≫ d₀)).obj ((shPull (𝟙 Pt)).obj F)) => ((presheafHom α).app W) x) hnat
  have hR : ((presheafHom (shPushD0CompIso.inv.app ((shPush c₀).obj F) ≫
      (shPush d₀).map (c0d0Iso.hom.app F) ≫
      (shPush d₀).map ((shPush c₀).map ((shAdj (𝟙 Pt)).unit.app F)) ≫
      (shPush d₀).map ((shPush c₀).map
        ((shPushIdIso Pt).hom.app ((shPull (𝟙 Pt)).obj F))))).app W) x =
      ((presheafHom ((shPush d₀).map ((shPush c₀).map ((shAdj (𝟙 Pt)).unit.app F)))).app W)
        (((presheafHom ((shPush d₀).map (c0d0Iso.hom.app F))).app W)
          (((presheafHom (shPushD0CompIso.inv.app ((shPush c₀).obj F))).app W) x)) := rfl
  refine hL.trans (Eq.trans ?_ hR.symm)
  congr 1
  have hA := eqToIso_shPush_app_apply isPullback_ABCD.w F W x
  have hB : ((presheafHom (shPushD0CompIso.inv.app ((shPush c₀).obj F))).app W) x =
      cast (congrArg (fun k : R ⟶ R =>
          ((presheaf F).obj (op ((Opens.map (c₀ ≫ k)).obj (unop W))) : Type))
        d₀_comp_d₀.symm) x :=
    eqToIso_shPush_app_apply d₀_comp_d₀.symm ((shPush c₀).obj F) W x
  have hC : ∀ y, ((presheafHom ((shPush d₀).map (c0d0Iso.hom.app F))).app W) y =
      cast (congrArg (fun k : Pt ⟶ R =>
          ((presheaf F).obj (op ((Opens.map (k ≫ d₀)).obj (unop W))) : Type))
        c₀_comp_d₀) y := fun y =>
    eqToIso_shPush_app_apply c₀_comp_d₀ F (op ((Opens.map d₀).obj (unop W))) y
  exact hA.trans ((cast_cast _ _ x).symm.trans ((hC _).symm.trans
    (congrArg ((presheafHom ((shPush d₀).map (c0d0Iso.hom.app F))).app W) hB.symm)))

local instance isIso_shPBC_ABCD : IsIso (shPBC isPullback_ABCD.w) :=
  shPBC_ABCD_eq.symm ▸ inferInstance

local instance isIso_pbcD_ABCD : IsIso (pbcD isPullback_ABCD.w) :=
  isIso_pbcD_of_isIso_shPBC isPullback_ABCD.w

local instance isIso_pbcD_DEGH : IsIso (pbcD isPullback_DEGH.w) :=
  isIso_pbcD_of_isIso_shPBC isPullback_DEGH.w

local instance isIso_pbcD_ABFG : IsIso (pbcD isPullback_ABFG.w) :=
  isIso_pbcD_of_isIso_shPBC isPullback_ABFG.w

local instance isIso_pbcD_CEFH : IsIso (pbcD isPullback_CEFH.w) :=
  isIso_pbcD_of_isIso_shPBC isPullback_CEFH.w

/-! ### Part D: Locally constant sheaves, `pullE0Q0Iso`, the short exact sequence, and sign flip -/

lemma shQ_bot_subsingleton {X : TopCat.{0}} (G : ShQ X) :
    Subsingleton ((presheaf G).obj (op ⊥)) := by
  have ht : IsTerminal ((presheaf G).obj (op ⊥)) := TopCat.Sheaf.isTerminalOfEmpty G
  have hz : IsZero ((presheaf G).obj (op ⊥)) :=
    IsZero.of_iso (isZero_zero _) (ht.uniqueUpToIso (isZero_zero _).isTerminal)
  exact ⟨fun x y => by
    have h1 : ∀ a : (presheaf G).obj (op ⊥), a = 0 := fun a => by
      have hid : 𝟙 ((presheaf G).obj (op ⊥)) = 0 := hz.eq_of_src _ _
      simpa using congrArg (fun f => f a) hid
    rw [h1 x, h1 y]⟩

abbrev locConstPresheaf (X : TopCat.{0}) : TopCat.Presheaf (ModuleCat.{0} ℚ) X where
  obj U := ModuleCat.of ℚ (LocallyConstant ↥(unop U) ℚ)
  map {U V} i :=
    ModuleCat.ofHom
      { toFun := fun f =>
          ⟨fun x => f ⟨x.1, i.unop.le x.2⟩,
            f.isLocallyConstant.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_id _ := by ext f x; rfl
  map_comp _ _ := by ext f x; rfl

lemma locConstPresheaf_isSheaf (X : TopCat.{0}) : (locConstPresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let sf' : ∀ i, LocallyConstant ↥(U i) ℚ := sf
  choose idx hidx using fun x : ↥(iSup U) => Opens.mem_iSup.mp x.2
  let sFun : ↥(iSup U) → ℚ := fun x => sf' (idx x) ⟨x.1, hidx x⟩
  have hcomp_pt : ∀ (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      sf' i ⟨x, hi⟩ = sf' j ⟨x, hj⟩ := fun i j x hi hj =>
    congrArg (fun (g : LocallyConstant ↥(U i ⊓ U j) ℚ) => g ⟨x, ⟨hi, hj⟩⟩) (hsf i j)
  have hs_lc : IsLocallyConstant sFun := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hsy : sFun y = sFun x := hy
    let i := idx y
    let S_X : Set X := Subtype.val '' ((sf' i) ⁻¹' {sf' i ⟨y.1, hidx y⟩})
    have hS_open : IsOpen S_X :=
      (U i).isOpen.isOpenMap_subtype_val _
        ((IsLocallyConstant.iff_isOpen_fiber_apply.mp (sf' i).isLocallyConstant) ⟨y.1, hidx y⟩)
    let T : Set ↥(iSup U) := Subtype.val ⁻¹' S_X
    have hT_open : IsOpen T := hS_open.preimage continuous_subtype_val
    have hyT : y ∈ T := ⟨⟨y.1, hidx y⟩, rfl, rfl⟩
    have hTsub : T ⊆ sFun ⁻¹' {sFun x} := by
      rintro z ⟨⟨w, hw⟩, hfw, hzw⟩
      have hzw' : w = z.1 := hzw
      subst hzw'
      show sFun z = sFun x
      rw [← hsy]
      exact (hcomp_pt (idx z) i z.1 (hidx z) hw).trans hfw
    exact Filter.mem_of_superset (hT_open.mem_nhds hyT) hTsub
  refine ⟨(⟨sFun, hs_lc⟩ : LocallyConstant ↥(iSup U) ℚ), ?_, ?_⟩
  · intro i
    apply LocallyConstant.ext
    intro ⟨x, hx⟩
    exact hcomp_pt (idx ⟨x, Opens.mem_iSup.mpr ⟨i, hx⟩⟩) i x _ hx
  · intro t ht
    apply LocallyConstant.ext
    intro x
    exact congrArg (fun (g : LocallyConstant ↥(U (idx x)) ℚ) => g ⟨x.1, hidx x⟩) (ht (idx x))

abbrev locConstSheaf (X : TopCat.{0}) : ShQ X :=
  ⟨locConstPresheaf X, locConstPresheaf_isSheaf X⟩

abbrev Q₀ : ShQ Pt := ptSky.obj (ModuleCat.of ℚ ℚ)
abbrev C_R : ShQ R := locConstSheaf R

def fiberOpen (W : Opens R) (f : LocallyConstant W ℚ) (x : W) : Opens R :=
  ⟨Subtype.val '' (f ⁻¹' {f x}),
    W.isOpen.isOpenMap_subtype_val _
      ((IsLocallyConstant.iff_isOpen_fiber_apply.mp f.isLocallyConstant) x)⟩

lemma fiberOpen_le (W : Opens R) (f : LocallyConstant W ℚ) (x : W) : fiberOpen W f x ≤ W := by
  rintro y ⟨⟨z, hz⟩, _, rfl⟩
  exact hz

lemma mem_fiberOpen_self (W : Opens R) (f : LocallyConstant W ℚ) (x : W) :
    x.1 ∈ fiberOpen W f x :=
  ⟨x, rfl, rfl⟩

lemma iSup_fiberOpen (W : Opens R) (f : LocallyConstant W ℚ) : iSup (fiberOpen W f) = W := by
  apply le_antisymm
  · exact iSup_le (fiberOpen_le W f)
  · intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, mem_fiberOpen_self W f ⟨y, hy⟩⟩

lemma fiberOpen_compat (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤))
    (W : Opens R) (f : LocallyConstant W ℚ) :
    TopCat.Presheaf.IsCompatible (presheaf G) (fiberOpen W f)
      (fun x => (f x) • ((presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op g₀)) := by
  intro x y
  by_cases hne : (fiberOpen W f x ⊓ fiberOpen W f y : Opens R) = ⊥
  · have hsub : Subsingleton ((presheaf G).obj (op (fiberOpen W f x ⊓ fiberOpen W f y))) := by
      rw [hne]; exact shQ_bot_subsingleton G
    exact hsub.elim _ _
  · have hex : ∃ z : ℝ, z ∈ fiberOpen W f x ⊓ fiberOpen W f y := by
      by_contra h
      apply hne
      ext z
      exact ⟨fun hz => False.elim (h ⟨z, hz⟩), False.elim⟩
    obtain ⟨z, ⟨⟨⟨z₁, hz₁⟩, hfz₁, rfl⟩, ⟨⟨z₂, hz₂⟩, hfz₂, hz2eq⟩⟩⟩ := hex
    have hfx : f x = f y := by
      have hz12 : (⟨z₁, hz₁⟩ : W) = ⟨z₂, hz₂⟩ := Subtype.ext hz2eq.symm
      have h1 : f ⟨z₁, hz₁⟩ = f x := hfz₁
      have h2 : f ⟨z₂, hz₂⟩ = f y := hfz₂
      rw [← h1, hz12, h2]
    rw [map_smul, map_smul, hfx]
    congr 1
    have hL : (presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op ≫
        (presheaf G).map (Opens.infLELeft (fiberOpen W f x) (fiberOpen W f y)).op =
        (presheaf G).map (homOfLE (le_top : fiberOpen W f x ⊓ fiberOpen W f y ≤ ⊤)).op := by
      rw [← (presheaf G).map_comp]; rfl
    have hR : (presheaf G).map (homOfLE (le_top : fiberOpen W f y ≤ ⊤)).op ≫
        (presheaf G).map (Opens.infLERight (fiberOpen W f x) (fiberOpen W f y)).op =
        (presheaf G).map (homOfLE (le_top : fiberOpen W f x ⊓ fiberOpen W f y ≤ ⊤)).op := by
      rw [← (presheaf G).map_comp]; rfl
    exact (congrArg (fun m => m g₀) hL).trans (congrArg (fun m => m g₀) hR).symm

def fromCRSec (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤))
    (W : Opens R) (f : LocallyConstant W ℚ) : (presheaf G).obj (op W) :=
  (eqToHom (congrArg (fun V => (presheaf G).obj (op V)) (iSup_fiberOpen W f)))
    (Exists.choose (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing G.property (fiberOpen W f)
      (fun x => (f x) • ((presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op g₀))
      (fiberOpen_compat G g₀ W f)))

lemma fromCRSec_res_fiber (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤))
    (W : Opens R) (f : LocallyConstant W ℚ) (x : W) :
    ((presheaf G).map (homOfLE (fiberOpen_le W f x)).op) (fromCRSec G g₀ W f) =
      (f x) • ((presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op g₀) := by
  let u := Exists.choose (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing G.property
    (fiberOpen W f)
    (fun x => (f x) • ((presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op g₀))
    (fiberOpen_compat G g₀ W f))
  have hspec : ((presheaf G).map (Opens.leSupr (fiberOpen W f) x).op) u =
      (f x) • ((presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op g₀) :=
    (Exists.choose_spec (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing G.property
      (fiberOpen W f)
      (fun x => (f x) • ((presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op g₀))
      (fiberOpen_compat G g₀ W f))).1 x
  have hmap : eqToHom (congrArg (fun V => (presheaf G).obj (op V)) (iSup_fiberOpen W f)) ≫
      (presheaf G).map (homOfLE (fiberOpen_le W f x)).op =
      (presheaf G).map (Opens.leSupr (fiberOpen W f) x).op := by
    have heq : (eqToHom (congrArg op (iSup_fiberOpen W f)) : op (iSup (fiberOpen W f)) ⟶ op W) ≫
        (homOfLE (fiberOpen_le W f x)).op = (Opens.leSupr (fiberOpen W f) x).op :=
      Subsingleton.elim _ _
    rw [← heq, (presheaf G).map_comp, eqToHom_map]
  exact (congrArg (fun m => m u) hmap).trans hspec

lemma fromCRSec_unique_on_cover (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤))
    (W : Opens R) (f : LocallyConstant W ℚ)
    {ι : Type} (V : ι → Opens R) (hVle : ∀ i, V i ≤ W) (hVsup : iSup V = W)
    (s : (presheaf G).obj (op W))
    (hs : ∀ (i : ι) (x : W), x.1 ∈ V i →
      ((presheaf G).map (homOfLE (hVle i)).op) s =
        (f x) • ((presheaf G).map (homOfLE (le_top : V i ≤ ⊤)).op g₀))
    (hfV : ∀ (i : ι) (x y : W), x.1 ∈ V i → y.1 ∈ V i → f x = f y) :
    s = fromCRSec G g₀ W f := by
  have hcompat : TopCat.Presheaf.IsCompatible (presheaf G) V
      (fun i => ((presheaf G).map (homOfLE (hVle i)).op) s) := by
    intro i j
    have h1 : (presheaf G).map (homOfLE (hVle i)).op ≫
        (presheaf G).map (Opens.infLELeft (V i) (V j)).op =
        (presheaf G).map (homOfLE (hVle j)).op ≫
        (presheaf G).map (Opens.infLERight (V i) (V j)).op := by
      rw [← (presheaf G).map_comp, ← (presheaf G).map_comp]; rfl
    exact congrArg (fun m => m s) h1
  let eqV : (presheaf G).obj (op W) ⟶ (presheaf G).obj (op (iSup V)) :=
    eqToHom (congrArg (fun U => (presheaf G).obj (op U)) hVsup.symm)
  have hgl1 : TopCat.Presheaf.IsGluing (presheaf G) V
      (fun i => ((presheaf G).map (homOfLE (hVle i)).op) s) (eqV s) := by
    intro i
    have hm : eqV ≫ (presheaf G).map (Opens.leSupr V i).op =
        (presheaf G).map (homOfLE (hVle i)).op := by
      have heq : (eqToHom (congrArg op hVsup.symm) : op W ⟶ op (iSup V)) ≫ (Opens.leSupr V i).op =
          (homOfLE (hVle i)).op := Subsingleton.elim _ _
      rw [← heq, (presheaf G).map_comp, eqToHom_map]
    exact congrArg (fun m => m s) hm
  have hgl2 : TopCat.Presheaf.IsGluing (presheaf G) V
      (fun i => ((presheaf G).map (homOfLE (hVle i)).op) s) (eqV (fromCRSec G g₀ W f)) := by
    intro i
    have hm : eqV ≫ (presheaf G).map (Opens.leSupr V i).op =
        (presheaf G).map (homOfLE (hVle i)).op := by
      have heq : (eqToHom (congrArg op hVsup.symm) : op W ⟶ op (iSup V)) ≫ (Opens.leSupr V i).op =
          (homOfLE (hVle i)).op := Subsingleton.elim _ _
      rw [← heq, (presheaf G).map_comp, eqToHom_map]
    rw [show ((presheaf G).map (Opens.leSupr V i).op) (eqV (fromCRSec G g₀ W f)) =
        ((presheaf G).map (homOfLE (hVle i)).op) (fromCRSec G g₀ W f)
        from congrArg (fun m => m (fromCRSec G g₀ W f)) hm]
    by_cases hbot : V i = ⊥
    · have hsub : Subsingleton ((presheaf G).obj (op (V i))) := by
        rw [hbot]; exact shQ_bot_subsingleton G
      exact hsub.elim _ _
    · have hex : ∃ z : ℝ, z ∈ V i := by
        by_contra h; apply hbot; ext z; exact ⟨fun hz => False.elim (h ⟨z, hz⟩), False.elim⟩
      obtain ⟨z, hz⟩ := hex
      let x : W := ⟨z, hVle i hz⟩
      have hVsub : V i ≤ fiberOpen W f x := fun w hw =>
        ⟨⟨w, hVle i hw⟩, hfV i ⟨w, hVle i hw⟩ x hw hz, rfl⟩
      have hfac : (presheaf G).map (homOfLE (hVle i)).op =
          (presheaf G).map (homOfLE (fiberOpen_le W f x)).op ≫
            (presheaf G).map (homOfLE hVsub).op := by
        rw [← (presheaf G).map_comp]; rfl
      rw [show ((presheaf G).map (homOfLE (hVle i)).op) (fromCRSec G g₀ W f) =
          ((presheaf G).map (homOfLE hVsub).op)
            (((presheaf G).map (homOfLE (fiberOpen_le W f x)).op) (fromCRSec G g₀ W f))
          from congrArg (fun m => m (fromCRSec G g₀ W f)) hfac,
        fromCRSec_res_fiber, map_smul]
      change _ = ((presheaf G).map (homOfLE (hVle i)).op) s
      rw [hs i x hz]
      congr 1
      have hfac2 : (presheaf G).map (homOfLE (le_top : fiberOpen W f x ≤ ⊤)).op ≫
          (presheaf G).map (homOfLE hVsub).op =
          (presheaf G).map (homOfLE (le_top : V i ≤ ⊤)).op := by
        rw [← (presheaf G).map_comp]; rfl
      exact congrArg (fun m => m g₀) hfac2
  obtain ⟨u, _, hu⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing G.property V _ hcompat
  have heq : eqV s = eqV (fromCRSec G g₀ W f) := (hu _ hgl1).trans (hu _ hgl2).symm
  have hinv := congrArg (eqToHom (congrArg (fun U => (presheaf G).obj (op U)) hVsup)) heq
  have hc : eqV ≫ eqToHom (congrArg (fun U => (presheaf G).obj (op U)) hVsup) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  exact (congrArg (fun m => m s) hc).symm.trans
    (hinv.trans (congrArg (fun m => m (fromCRSec G g₀ W f)) hc))

lemma fromCRSec_add (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤)) (W : Opens R)
    (f₁ f₂ : LocallyConstant ↥W ℚ) :
    fromCRSec G g₀ W (f₁ + f₂) = fromCRSec G g₀ W f₁ + fromCRSec G g₀ W f₂ := by
  let V : ↥W → Opens R := fun x => fiberOpen W f₁ x ⊓ fiberOpen W f₂ x
  have hVle : ∀ x, V x ≤ W := fun x => inf_le_left.trans (fiberOpen_le _ _ x)
  have hVsup : iSup V = W := by
    apply le_antisymm (iSup_le hVle)
    intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩,
      ⟨mem_fiberOpen_self _ _ ⟨y, hy⟩, mem_fiberOpen_self _ _ ⟨y, hy⟩⟩⟩
  symm
  apply fromCRSec_unique_on_cover G g₀ W (f₁ + f₂) V hVle hVsup
  · intro x y hy
    have hy1 : f₁ y = f₁ x := by
      obtain ⟨⟨z, hz⟩, hfz, hzy⟩ := hy.1
      have : y = ⟨z, hz⟩ := Subtype.ext hzy.symm
      rw [this]; exact hfz
    have hy2 : f₂ y = f₂ x := by
      obtain ⟨⟨z, hz⟩, hfz, hzy⟩ := hy.2
      have : y = ⟨z, hz⟩ := Subtype.ext hzy.symm
      rw [this]; exact hfz
    rw [map_add]
    have hfac1 : (presheaf G).map (homOfLE (hVle x)).op =
        (presheaf G).map (homOfLE (fiberOpen_le _ f₁ x)).op ≫
          (presheaf G).map (Opens.infLELeft (fiberOpen _ f₁ x) (fiberOpen _ f₂ x)).op := by
      rw [← (presheaf G).map_comp]; rfl
    have hfac2 : (presheaf G).map (homOfLE (hVle x)).op =
        (presheaf G).map (homOfLE (fiberOpen_le _ f₂ x)).op ≫
          (presheaf G).map (Opens.infLERight (fiberOpen _ f₁ x) (fiberOpen _ f₂ x)).op := by
      rw [← (presheaf G).map_comp]; rfl
    rw [show ((presheaf G).map (homOfLE (hVle x)).op) (fromCRSec G g₀ W f₁) =
          ((presheaf G).map (Opens.infLELeft _ _).op)
            (((presheaf G).map (homOfLE (fiberOpen_le _ f₁ x)).op)
              (fromCRSec G g₀ W f₁)) from
          congrArg (fun (m : (presheaf G).obj (op W) ⟶ (presheaf G).obj (op (V x))) =>
            m (fromCRSec G g₀ W f₁)) hfac1,
        show ((presheaf G).map (homOfLE (hVle x)).op) (fromCRSec G g₀ W f₂) =
          ((presheaf G).map (Opens.infLERight _ _).op)
            (((presheaf G).map (homOfLE (fiberOpen_le _ f₂ x)).op)
              (fromCRSec G g₀ W f₂)) from
          congrArg (fun (m : (presheaf G).obj (op W) ⟶ (presheaf G).obj (op (V x))) =>
            m (fromCRSec G g₀ W f₂)) hfac2,
        fromCRSec_res_fiber, fromCRSec_res_fiber, map_smul, map_smul]
    have hg1 : (presheaf G).map (homOfLE (le_top : fiberOpen _ f₁ x ≤ ⊤)).op ≫
        (presheaf G).map (Opens.infLELeft _ _).op =
        (presheaf G).map (homOfLE (le_top : V x ≤ ⊤)).op := by
      rw [← (presheaf G).map_comp]; rfl
    have hg2 : (presheaf G).map (homOfLE (le_top : fiberOpen _ f₂ x ≤ ⊤)).op ≫
        (presheaf G).map (Opens.infLERight _ _).op =
        (presheaf G).map (homOfLE (le_top : V x ≤ ⊤)).op := by
      rw [← (presheaf G).map_comp]; rfl
    rw [show ((presheaf G).map (Opens.infLELeft _ _).op)
          (((presheaf G).map (homOfLE (le_top : fiberOpen _ f₁ x ≤ ⊤)).op) g₀) =
          ((presheaf G).map (homOfLE (le_top : V x ≤ ⊤)).op) g₀
          from congrArg (fun (m : (presheaf G).obj (op ⊤) ⟶ (presheaf G).obj (op (V x))) =>
            m g₀) hg1,
        show ((presheaf G).map (Opens.infLERight _ _).op)
          (((presheaf G).map (homOfLE (le_top : fiberOpen _ f₂ x ≤ ⊤)).op) g₀) =
          ((presheaf G).map (homOfLE (le_top : V x ≤ ⊤)).op) g₀
          from congrArg (fun (m : (presheaf G).obj (op ⊤) ⟶ (presheaf G).obj (op (V x))) =>
            m g₀) hg2,
        ← add_smul, ← hy1, ← hy2]
    rfl
  · intro x y z hy hz
    have hy1 : f₁ y = f₁ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy.1
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    have hy2 : f₂ y = f₂ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy.2
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    have hz1 : f₁ z = f₁ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwz⟩ := hz.1
      have : z = ⟨w, hw⟩ := Subtype.ext hwz.symm; rw [this]; exact hfw
    have hz2 : f₂ z = f₂ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwz⟩ := hz.2
      have : z = ⟨w, hw⟩ := Subtype.ext hwz.symm; rw [this]; exact hfw
    change f₁ y + f₂ y = f₁ z + f₂ z
    rw [hy1, hy2, hz1, hz2]

lemma fromCRSec_smul (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤)) (W : Opens R)
    (r : ℚ) (f : LocallyConstant ↥W ℚ) :
    fromCRSec G g₀ W (r • f) = r • fromCRSec G g₀ W f := by
  symm
  apply fromCRSec_unique_on_cover G g₀ W (r • f) (fiberOpen W f)
    (fiberOpen_le W f) (iSup_fiberOpen W f)
  · intro x y hy
    have hy1 : f y = f x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    rw [map_smul, fromCRSec_res_fiber, smul_smul, ← hy1]
    rfl
  · intro x y z hy hz
    have hy1 : f y = f x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    have hz1 : f z = f x := by
      obtain ⟨⟨w, hw⟩, hfw, hwz⟩ := hz
      have : z = ⟨w, hw⟩ := Subtype.ext hwz.symm; rw [this]; exact hfw
    change r • f y = r • f z
    rw [hy1, hz1]

lemma fromCRSec_nat (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤)) {W₁ W₂ : (Opens R)ᵒᵖ}
    (i : W₁ ⟶ W₂) (f : LocallyConstant ↥(unop W₁) ℚ) :
    fromCRSec G g₀ (unop W₂) (((presheaf C_R).map i) f) =
      ((presheaf G).map i) (fromCRSec G g₀ (unop W₁) f) := by
  symm
  let f₂ : LocallyConstant ↥(unop W₂) ℚ := ((presheaf C_R).map i) f
  apply fromCRSec_unique_on_cover G g₀ (unop W₂) f₂ (fiberOpen (unop W₂) f₂)
    (fiberOpen_le (unop W₂) f₂) (iSup_fiberOpen (unop W₂) f₂)
  · intro x y hy
    have hy1 : f₂ y = f₂ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    let x₁ : ↥(unop W₁) := ⟨x.1, i.unop.le x.2⟩
    have hsub : fiberOpen (unop W₂) f₂ x ≤ fiberOpen (unop W₁) f x₁ := by
      rintro z ⟨⟨w, hw⟩, hfw, rfl⟩
      exact ⟨⟨w, i.unop.le hw⟩, hfw, rfl⟩
    have hfac : (presheaf G).map i ≫ (presheaf G).map (homOfLE (fiberOpen_le _ f₂ x)).op =
        (presheaf G).map (homOfLE (fiberOpen_le _ f x₁)).op ≫
          (presheaf G).map (homOfLE hsub).op := by
      rw [← (presheaf G).map_comp, ← (presheaf G).map_comp]; rfl
    rw [show ((presheaf G).map (homOfLE (fiberOpen_le _ f₂ x)).op)
          (((presheaf G).map i) (fromCRSec G g₀ (unop W₁) f)) =
          ((presheaf G).map (homOfLE hsub).op)
            (((presheaf G).map (homOfLE (fiberOpen_le _ f x₁)).op)
              (fromCRSec G g₀ (unop W₁) f)) from
          congrArg (fun (m : (presheaf G).obj W₁ ⟶ (presheaf G).obj (op (fiberOpen _ f₂ x))) =>
            m (fromCRSec G g₀ (unop W₁) f)) hfac,
        fromCRSec_res_fiber, map_smul, hy1]
    have hg : (presheaf G).map (homOfLE (le_top : fiberOpen _ f x₁ ≤ ⊤)).op ≫
        (presheaf G).map (homOfLE hsub).op =
        (presheaf G).map (homOfLE (le_top : fiberOpen _ f₂ x ≤ ⊤)).op := by
      rw [← (presheaf G).map_comp]; rfl
    change (f₂ x) • _ = (f₂ x) • _
    rw [show ((presheaf G).map (homOfLE hsub).op)
          (((presheaf G).map (homOfLE (le_top : fiberOpen _ f x₁ ≤ ⊤)).op) g₀) =
          ((presheaf G).map (homOfLE (le_top : fiberOpen _ f₂ x ≤ ⊤)).op) g₀
          from congrArg (fun (m : (presheaf G).obj (op ⊤) ⟶
            (presheaf G).obj (op (fiberOpen _ f₂ x))) => m g₀) hg]
  · intro x y z hy hz
    have hy1 : f₂ y = f₂ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    have hz1 : f₂ z = f₂ x := by
      obtain ⟨⟨w, hw⟩, hfw, hwz⟩ := hz
      have : z = ⟨w, hw⟩ := Subtype.ext hwz.symm; rw [this]; exact hfw
    rw [hy1, hz1]

def fromCR (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤)) : C_R ⟶ G :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fromCRSec G g₀ (unop W)
          map_add' := fromCRSec_add G g₀ (unop W)
          map_smul' := fromCRSec_smul G g₀ (unop W) }
     naturality := fun _ _ i => by
      ext f
      exact fromCRSec_nat G g₀ i f }⟩

lemma fromCR_const_one (G : ShQ R) (g₀ : (presheaf G).obj (op ⊤)) :
    ((presheafHom (fromCR G g₀)).app (op ⊤)) (LocallyConstant.const _ (1 : ℚ)) = g₀ := by
  change fromCRSec G g₀ ⊤ (LocallyConstant.const _ (1 : ℚ)) = g₀
  symm
  let V : Unit → Opens R := fun _ => ⊤
  have hVle : ∀ u, V u ≤ ⊤ := fun _ => le_rfl
  have hVsup : iSup V = ⊤ := le_antisymm le_top (Opens.leSupr V ()).le
  apply fromCRSec_unique_on_cover G g₀ ⊤ (LocallyConstant.const _ (1 : ℚ)) V hVle hVsup
  · intro _ _ _
    change ((presheaf G).map (homOfLE (le_top : (⊤ : Opens R) ≤ ⊤)).op) g₀ =
      (1 : ℚ) • ((presheaf G).map (homOfLE (le_top : (⊤ : Opens R) ≤ ⊤)).op) g₀
    rw [one_smul]
  · intro _ _ _ _ _; rfl

lemma fromCR_unique {G : ShQ R} (α : C_R ⟶ G) :
    α = fromCR G (((presheafHom α).app (op ⊤)) (LocallyConstant.const _ (1 : ℚ))) := by
  apply shHom_ext
  intro W f0
  let f : LocallyConstant ↥(unop W) ℚ := f0
  let g₀ := ((presheafHom α).app (op ⊤)) (LocallyConstant.const _ (1 : ℚ))
  change ((presheafHom α).app W) f = fromCRSec G g₀ (unop W) f
  apply fromCRSec_unique_on_cover G g₀ (unop W) f (fiberOpen (unop W) f)
    (fiberOpen_le (unop W) f) (iSup_fiberOpen (unop W) f)
  · intro x y hy
    have hy1 : f y = f x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    have hnat1 := congrArg (fun m => m f)
      ((presheafHom α).naturality (homOfLE (fiberOpen_le (unop W) f x)).op)
    have hnat2 := congrArg (fun m => m (LocallyConstant.const _ (1 : ℚ)))
      ((presheafHom α).naturality (homOfLE (le_top : fiberOpen (unop W) f x ≤ ⊤)).op)
    have hf_eq : ((presheaf C_R).map (homOfLE (fiberOpen_le (unop W) f x)).op) f =
        (f x) • ((presheaf C_R).map (homOfLE (le_top : fiberOpen (unop W) f x ≤ ⊤)).op)
          (LocallyConstant.const _ (1 : ℚ)) := by
      apply LocallyConstant.ext
      rintro ⟨z, hz⟩
      obtain ⟨⟨w, hw⟩, hfw, hzw⟩ := hz
      have hzw' : w = z := hzw
      subst hzw'
      change f ⟨w, hw⟩ = f x * 1
      rw [mul_one]; exact hfw
    change ((presheaf G).map (homOfLE (fiberOpen_le (unop W) f x)).op)
      (((presheafHom α).app W) f) = _
    rw [show ((presheaf G).map (homOfLE (fiberOpen_le (unop W) f x)).op)
          (((presheafHom α).app W) f) =
          ((presheafHom α).app (op (fiberOpen (unop W) f x)))
            (((presheaf C_R).map (homOfLE (fiberOpen_le (unop W) f x)).op) f) from hnat1.symm,
        hf_eq, map_smul, hy1]
    exact congrArg ((f x) • ·) hnat2
  · intro x y z hy hz
    have hy1 : f y = f x := by
      obtain ⟨⟨w, hw⟩, hfw, hwy⟩ := hy
      have : y = ⟨w, hw⟩ := Subtype.ext hwy.symm; rw [this]; exact hfw
    have hz1 : f z = f x := by
      obtain ⟨⟨w, hw⟩, hfw, hwz⟩ := hz
      have : z = ⟨w, hw⟩ := Subtype.ext hwz.symm; rw [this]; exact hfw
    rw [hy1, hz1]

def u0CRApp (U : (Opens Pt)ᵒᵖ) : (presheaf Q₀).obj U ⟶ (presheaf ((shPush e₀).obj C_R)).obj U :=
  if hU : PUnit.unit ∈ unop U then
    have htop : U = op ⊤ := by
      obtain ⟨U⟩ := U; congr 1
      exact (opens_pt_eq_bot_or_top U).resolve_left (fun hb => by rw [hb] at hU; exact hU)
    eqToHom (show (presheaf Q₀).obj U = ModuleCat.of ℚ ℚ from by
      rw [htop]; exact ptSky_obj_top (ModuleCat.of ℚ ℚ)) ≫
      ModuleCat.ofHom
        { toFun := fun q => LocallyConstant.const _ q
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
  else
    0

def u0CR : Q₀ ⟶ (shPush e₀).obj C_R :=
  ⟨{ app := u0CRApp
     naturality := fun U V i => by
      by_cases hV : PUnit.unit ∈ unop V
      · have hU : PUnit.unit ∈ unop U := i.unop.le hV
        have hUt : U = op ⊤ := by
          obtain ⟨U⟩ := U; congr 1
          exact (opens_pt_eq_bot_or_top U).resolve_left (fun hb => by rw [hb] at hU; exact hU)
        have hVt : V = op ⊤ := by
          obtain ⟨V⟩ := V; congr 1
          exact (opens_pt_eq_bot_or_top V).resolve_left (fun hb => by rw [hb] at hV; exact hV)
        subst hUt; subst hVt
        have hi : i = 𝟙 (op (⊤ : Opens Pt)) := Subsingleton.elim _ _
        subst hi
        change (presheaf Q₀).map (𝟙 _) ≫ u0CRApp (op ⊤) =
          u0CRApp (op ⊤) ≫ (presheaf ((shPush e₀).obj C_R)).map (𝟙 _)
        rw [(presheaf Q₀).map_id, (presheaf ((shPush e₀).obj C_R)).map_id, id_comp, comp_id]
      · have hbot : V = op ⊥ := by
          obtain ⟨V⟩ := V; congr 1
          exact (opens_pt_eq_bot_or_top V).resolve_right (fun ht => hV (ht.symm ▸ trivial))
        subst hbot
        have hsub : Subsingleton ((presheaf ((shPush e₀).obj C_R)).obj (op ⊥)) :=
          shQ_pt_bot_subsingleton ((shPush e₀).obj C_R)
        ext x
        exact hsub.elim _ _ }⟩

lemma u0CR_top (q : ℚ) :
    ((presheafHom u0CR).app (op ⊤)) ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) q) =
      LocallyConstant.const _ q := by
  have h1 : (presheafHom u0CR).app (op ⊤) =
      eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)) ≫
        ModuleCat.ofHom
          { toFun := fun (r : ℚ) => LocallyConstant.const ↥((Opens.map e₀).obj ⊤) r
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl } := by
    change u0CRApp (op ⊤) = _
    dsimp only [u0CRApp]
    rw [dif_pos (Opens.mem_top PUnit.unit)]
    rfl
  rw [h1]
  have hc : eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm ≫
      eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)) = 𝟙 (ModuleCat.of ℚ ℚ) :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hcomp : (eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)))
      ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) q) = q :=
    congrArg (fun (m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) => m q) hc
  exact congrArg (LocallyConstant.const ↥((Opens.map e₀).obj ⊤)) hcomp

def pullE0Q0To : (shPull e₀).obj Q₀ ⟶ C_R :=
  ((shAdj e₀).homEquiv Q₀ C_R).symm u0CR

def pullE0Q0Inv : C_R ⟶ (shPull e₀).obj Q₀ :=
  fromCR ((shPull e₀).obj Q₀)
    (((presheafHom ((shAdj e₀).unit.app Q₀)).app (op ⊤))
      ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ)))

def pullE0Q0Iso : (shPull e₀).obj Q₀ ≅ C_R where
  hom := pullE0Q0To
  inv := pullE0Q0Inv
  hom_inv_id := by
    apply ((shAdj e₀).homEquiv Q₀ ((shPull e₀).obj Q₀)).injective
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hto : (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map pullE0Q0To = u0CR := by
      have := ((shAdj e₀).homEquiv Q₀ C_R).apply_symm_apply u0CR
      rw [Adjunction.homEquiv_unit] at this
      exact this
    have hid : (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map (𝟙 ((shPull e₀).obj Q₀)) =
        (shAdj e₀).unit.app Q₀ := by
      rw [(shPush e₀).map_id]; exact comp_id _
    rw [hto, Adjunction.homEquiv_unit, hid]
    apply shHom_ext
    intro U x
    by_cases hU : PUnit.unit ∈ unop U
    · have hUt : U = op ⊤ := by
        obtain ⟨U⟩ := U; congr 1
        exact (opens_pt_eq_bot_or_top U).resolve_left (fun hb => by rw [hb] at hU; exact hU)
      subst hUt
      let q : ℚ := (eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ))) x
      have hx : x = q • ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ)) := by
        rw [← map_smul, smul_eq_mul, mul_one]
        have hc : eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)) ≫
            eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ _)
        exact (congrArg (fun m => m x) hc).symm
      rw [hx, map_smul, map_smul]
      congr 1
      change ((presheafHom pullE0Q0Inv).app (op ⊤))
        (((presheafHom u0CR).app (op ⊤))
          ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ))) = _
      rw [u0CR_top]
      exact fromCR_const_one ((shPull e₀).obj Q₀) _
    · have hbot : U = op ⊥ := by
        obtain ⟨U⟩ := U; congr 1
        exact (opens_pt_eq_bot_or_top U).resolve_right (fun ht => hU (ht.symm ▸ trivial))
      subst hbot
      exact (shQ_pt_bot_subsingleton ((shPush e₀).obj ((shPull e₀).obj Q₀))).elim _ _
  inv_hom_id := by
    have h1 := fromCR_unique (pullE0Q0Inv ≫ pullE0Q0To)
    have h2 := fromCR_unique (𝟙 C_R)
    rw [h1, h2]
    congr 1
    change ((presheafHom pullE0Q0To).app (op ⊤))
      (((presheafHom pullE0Q0Inv).app (op ⊤)) (LocallyConstant.const _ (1 : ℚ))) =
      LocallyConstant.const _ (1 : ℚ)
    rw [show ((presheafHom pullE0Q0Inv).app (op ⊤)) (LocallyConstant.const _ (1 : ℚ)) =
        ((presheafHom ((shAdj e₀).unit.app Q₀)).app (op ⊤))
          ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ))
        from fromCR_const_one ((shPull e₀).obj Q₀) _]
    have hto : (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map pullE0Q0To = u0CR := by
      have := ((shAdj e₀).homEquiv Q₀ C_R).apply_symm_apply u0CR
      rw [Adjunction.homEquiv_unit] at this
      exact this
    have hto_top := congrArg (fun (α : Q₀ ⟶ (shPush e₀).obj C_R) =>
      ((presheafHom α).app (op ⊤)) ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ))) hto
    exact hto_top.trans (u0CR_top 1)

lemma neg_mem_map_d0 {W : Opens R} {x : ℝ} (hx : x ∈ W) :
    -x ∈ (Opens.map d₀).obj W := by
  change -(-x) ∈ W
  rw [neg_neg]
  exact hx

def swapC_R : (shPush d₀).obj C_R ⟶ C_R :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun (f : LocallyConstant ↥((Opens.map d₀).obj (unop W)) ℚ) =>
            ⟨fun x : ↥(unop W) => f ⟨-x.1, neg_mem_map_d0 x.2⟩,
              f.isLocallyConstant.comp_continuous
                ((continuous_neg.comp continuous_subtype_val).subtype_mk
                  (fun x => neg_mem_map_d0 x.2))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext f; rfl }⟩

def swapC_RInv : C_R ⟶ (shPush d₀).obj C_R :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun (f : LocallyConstant ↥(unop W) ℚ) =>
            ⟨fun x : ↥((Opens.map d₀).obj (unop W)) => f ⟨-x.1, x.2⟩,
              f.isLocallyConstant.comp_continuous
                ((continuous_neg.comp continuous_subtype_val).subtype_mk (fun x => x.2))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext f; rfl }⟩

lemma swapC_RInv_comp_swapC_R : swapC_RInv ≫ swapC_R = 𝟙 C_R := by
  apply shHom_ext
  intro W f0
  let f : LocallyConstant ↥(unop W) ℚ := f0
  apply LocallyConstant.ext
  intro x
  exact congrArg f (Subtype.ext (neg_neg x.1))

lemma swapC_R_comp_swapC_RInv : swapC_R ≫ swapC_RInv = 𝟙 ((shPush d₀).obj C_R) := by
  apply shHom_ext
  intro W f0
  let f : LocallyConstant ↥((Opens.map d₀).obj (unop W)) ℚ := f0
  apply LocallyConstant.ext
  intro x
  exact congrArg f (Subtype.ext (neg_neg x.1))

lemma swapC_R_compat :
    (shPush d₀).map pullE0Q0Iso.inv ≫ shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
      (shPullCompIso d₀ e₀).inv.app Q₀ ≫ pullE0Q0Iso.hom = swapC_R := by
  have hinv : (shPullCompIso d₀ e₀).hom.app Q₀ ≫ shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) ≫
      (shPush d₀).map pullE0Q0Iso.hom = pullE0Q0Iso.hom ≫ swapC_RInv := by
    apply ((shAdj (d₀ ≫ e₀)).homEquiv Q₀ ((shPush d₀).obj C_R)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have hcomp_unit : (shAdj (d₀ ≫ e₀)).unit.app Q₀ ≫
        (shPush (d₀ ≫ e₀)).map ((shPullCompIso d₀ e₀).hom.app Q₀) =
        (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map ((shAdj d₀).unit.app ((shPull e₀).obj Q₀)) := by
      have h := Adjunction.unit_leftAdjointUniq_hom (shAdj (d₀ ≫ e₀)) ((shAdj e₀).comp (shAdj d₀))
      exact congrArg (fun τ => τ.app Q₀) h
    have hL : (shAdj (d₀ ≫ e₀)).unit.app Q₀ ≫
        (shPush (d₀ ≫ e₀)).map ((shPullCompIso d₀ e₀).hom.app Q₀ ≫
          shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) ≫ (shPush d₀).map pullE0Q0Iso.hom) =
        (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map
          (shPushD0CompIso.inv.app ((shPull e₀).obj Q₀) ≫
            (shPush d₀).map ((shPush d₀).map pullE0Q0Iso.hom)) := by
      rw [(shPush (d₀ ≫ e₀)).map_comp, (shPush (d₀ ≫ e₀)).map_comp, ← Category.assoc, hcomp_unit]
      change ((shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map ((shAdj d₀).unit.app ((shPull e₀).obj Q₀))) ≫
          (shPush e₀).map ((shPush d₀).map (shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀))) ≫
          (shPush e₀).map ((shPush d₀).map ((shPush d₀).map pullE0Q0Iso.hom)) = _
      rw [Category.assoc, ← (shPush e₀).map_comp, ← (shPush e₀).map_comp, ← Category.assoc,
        shPullD0IsoPush_unit]
    have hnat := (shPushD0CompIso.inv.naturality pullE0Q0Iso.hom).symm
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    have hto : (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map pullE0Q0Iso.hom = u0CR := by
      have := ((shAdj e₀).homEquiv Q₀ C_R).apply_symm_apply u0CR
      rw [Adjunction.homEquiv_unit] at this
      exact this
    have hL2 : (shAdj (d₀ ≫ e₀)).unit.app Q₀ ≫
        (shPush (d₀ ≫ e₀)).map ((shPullCompIso d₀ e₀).hom.app Q₀ ≫
          shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) ≫ (shPush d₀).map pullE0Q0Iso.hom) =
        u0CR ≫ (shPush e₀).map (shPushD0CompIso.inv.app C_R) := by
      have hmid : (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map
          (shPushD0CompIso.inv.app ((shPull e₀).obj Q₀) ≫
            (shPush d₀).map ((shPush d₀).map pullE0Q0Iso.hom)) =
          u0CR ≫ (shPush e₀).map (shPushD0CompIso.inv.app C_R) := by
        rw [hnat, (shPush e₀).map_comp, ← Category.assoc, hto]
      exact hL.trans hmid
    have hR2 : (shAdj (d₀ ≫ e₀)).unit.app Q₀ ≫
        (shPush (d₀ ≫ e₀)).map (pullE0Q0Iso.hom ≫ swapC_RInv) =
        u0CR ≫ (shPush e₀).map swapC_RInv := by
      change (shAdj e₀).unit.app Q₀ ≫ (shPush e₀).map (pullE0Q0Iso.hom ≫ swapC_RInv) = _
      rw [(shPush e₀).map_comp, ← Category.assoc, hto]
    refine hL2.trans (Eq.trans ?_ hR2.symm)
    apply shHom_ext
    intro U x
    by_cases hU : PUnit.unit ∈ unop U
    · have hUt : U = op ⊤ := by
        obtain ⟨U⟩ := U; congr 1
        exact (opens_pt_eq_bot_or_top U).resolve_left (fun hb => by rw [hb] at hU; exact hU)
      subst hUt
      let q : ℚ := (eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ))) x
      have hx : x = q • ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ)) := by
        rw [← map_smul, smul_eq_mul, mul_one]
        have hc : eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)) ≫
            eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_refl _ _)
        exact (congrArg (fun m => m x) hc).symm
      rw [hx, map_smul, map_smul]
      congr 1
      change ((presheafHom (shPushD0CompIso.inv.app C_R)).app (op ⊤))
          (((presheafHom u0CR).app (op ⊤))
            ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ))) =
        ((presheafHom swapC_RInv).app (op ⊤))
          (((presheafHom u0CR).app (op ⊤))
            ((eqToHom (ptSky_obj_top (ModuleCat.of ℚ ℚ)).symm) (1 : ℚ)))
      rw [u0CR_top]
      have hcast' : ((presheafHom (shPushD0CompIso.inv.app C_R)).app (op ⊤))
          (LocallyConstant.const _ (1 : ℚ)) = LocallyConstant.const _ (1 : ℚ) := by
        have hVeq : (Opens.map (𝟙 R)).obj ⊤ = (Opens.map (d₀ ≫ d₀)).obj ⊤ := by
          ext z; exact ⟨fun _ => trivial, fun _ => trivial⟩
        have hstep := eqToIso_shPush_app_id_apply d₀_comp_d₀.symm C_R (op ⊤) hVeq
          (LocallyConstant.const _ (1 : ℚ))
        have h1 : ∀ (V₁ V₂ : Opens R) (hV : V₁ = V₂),
            cast (congrArg (fun V => ((presheaf C_R).obj (op V) : Type)) hV)
              (LocallyConstant.const ↥V₁ (1 : ℚ)) = LocallyConstant.const ↥V₂ (1 : ℚ) := by
          rintro V _ rfl; rfl
        exact hstep.trans (h1 ((Opens.map (𝟙 R)).obj ⊤) ((Opens.map (d₀ ≫ d₀)).obj ⊤) hVeq)
      exact hcast'
    · have hbot : U = op ⊥ := by
        obtain ⟨U⟩ := U; congr 1
        exact (opens_pt_eq_bot_or_top U).resolve_right (fun ht => hU (ht.symm ▸ trivial))
      subst hbot
      exact (shQ_pt_bot_subsingleton ((shPush e₀).obj ((shPush d₀).obj C_R))).elim _ _
  calc (shPush d₀).map pullE0Q0Iso.inv ≫ shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
        (shPullCompIso d₀ e₀).inv.app Q₀ ≫ pullE0Q0Iso.hom
      = ((shPush d₀).map pullE0Q0Iso.inv ≫ shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
          (shPullCompIso d₀ e₀).inv.app Q₀ ≫ (pullE0Q0Iso.hom ≫ swapC_RInv)) ≫ swapC_R := by
        simp only [Category.assoc, swapC_RInv_comp_swapC_R, comp_id]
    _ = ((shPush d₀).map pullE0Q0Iso.inv ≫ shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
          (shPullCompIso d₀ e₀).inv.app Q₀ ≫ ((shPullCompIso d₀ e₀).hom.app Q₀ ≫
          shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) ≫ (shPush d₀).map pullE0Q0Iso.hom)) ≫
          swapC_R := by
        rw [← hinv]
    _ = 𝟙 ((shPush d₀).obj C_R) ≫ swapC_R := by
        congr 1
        have hc1 : (shPullCompIso d₀ e₀).inv.app Q₀ ≫ (shPullCompIso d₀ e₀).hom.app Q₀ =
            𝟙 ((shPull d₀).obj ((shPull e₀).obj Q₀)) := Iso.inv_hom_id_app _ _
        have hc2 : shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
            shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) =
            𝟙 ((shPush d₀).obj ((shPull e₀).obj Q₀)) := Iso.inv_hom_id_app _ _
        calc (shPush d₀).map pullE0Q0Iso.inv ≫ shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
              (shPullCompIso d₀ e₀).inv.app Q₀ ≫ (shPullCompIso d₀ e₀).hom.app Q₀ ≫
              shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) ≫ (shPush d₀).map pullE0Q0Iso.hom
            = (shPush d₀).map pullE0Q0Iso.inv ≫ shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
              ((shPullCompIso d₀ e₀).inv.app Q₀ ≫ (shPullCompIso d₀ e₀).hom.app Q₀) ≫
              shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀) ≫ (shPush d₀).map pullE0Q0Iso.hom := by
              simp only [Category.assoc]
          _ = (shPush d₀).map pullE0Q0Iso.inv ≫
              (shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀) ≫
                shPullD0IsoPush.hom.app ((shPull e₀).obj Q₀)) ≫
              (shPush d₀).map pullE0Q0Iso.hom := by
              rw [hc1, id_comp, Category.assoc]
          _ = (shPush d₀).map (pullE0Q0Iso.inv ≫ pullE0Q0Iso.hom) := by
              rw [hc2, id_comp, ← (shPush d₀).map_comp]
          _ = 𝟙 ((shPush d₀).obj C_R) := by
              rw [Iso.inv_hom_id, (shPush d₀).map_id]
    _ = swapC_R := id_comp _

abbrev HalfL : TopCat.{0} := TopCat.of {x : ℝ // x ≤ 0}
abbrev HalfR : TopCat.{0} := TopCat.of {x : ℝ // 0 ≤ x}

def iL : HalfL ⟶ R := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
def iR : HalfR ⟶ R := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev L_sh : ShQ R := (shPush iL).obj (locConstSheaf HalfL)
abbrev R_sh : ShQ R := (shPush iR).obj (locConstSheaf HalfR)

def ιL : C_R ⟶ L_sh :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun f =>
            ⟨fun x : ↥((Opens.map iL).obj (unop W)) => f ⟨x.1.1, x.2⟩,
              f.isLocallyConstant.comp_continuous
                (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext f; apply LocallyConstant.ext; intro x; rfl }⟩

def ιR : C_R ⟶ R_sh :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun f =>
            ⟨fun x : ↥((Opens.map iR).obj (unop W)) => f ⟨x.1.1, x.2⟩,
              f.isLocallyConstant.comp_continuous
                (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext f; apply LocallyConstant.ext; intro x; rfl }⟩

def zeroMemL {W : Opens R} (h0 : (0 : ℝ) ∈ W) : ↥((Opens.map iL).obj W) := ⟨⟨0, le_rfl⟩, h0⟩
def zeroMemR {W : Opens R} (h0 : (0 : ℝ) ∈ W) : ↥((Opens.map iR).obj W) := ⟨⟨0, le_rfl⟩, h0⟩
def toLC_L {W : (Opens R)ᵒᵖ} (f : (presheaf L_sh).obj W) :
    LocallyConstant ↥((Opens.map iL).obj (unop W)) ℚ := f
def toLC_R' {W : (Opens R)ᵒᵖ} (f : (presheaf R_sh).obj W) :
    LocallyConstant ↥((Opens.map iR).obj (unop W)) ℚ := f

def πLEval (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∈ unop W) :
    (presheaf L_sh).obj W ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom
    { toFun := fun (f : LocallyConstant ↥((Opens.map iL).obj (unop W)) ℚ) => f (zeroMemL h0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def πLApp (W : (Opens R)ᵒᵖ) : (presheaf L_sh).obj W ⟶ (presheaf ((shPush c₀).obj Q₀)).obj W :=
  if h0 : (0 : ℝ) ∈ unop W then
    πLEval W h0 ≫ eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm
  else
    0

def πL : L_sh ⟶ (shPush c₀).obj Q₀ :=
  ⟨{ app := πLApp
     naturality := fun W₁ W₂ i => by
      change (presheaf L_sh).map i ≫ πLApp W₂ = πLApp W₁ ≫ (presheaf ((shPush c₀).obj Q₀)).map i
      dsimp only [πLApp]
      by_cases h2 : (0 : ℝ) ∈ unop W₂
      · have h1 : (0 : ℝ) ∈ unop W₁ := i.unop.le h2
        rw [dif_pos h1, dif_pos h2]
        have heq1 : (Opens.map c₀).obj (unop W₁) = ⊤ := (map_c₀_eq_top_iff _).2 h1
        have heq2 : (Opens.map c₀).obj (unop W₂) = ⊤ := (map_c₀_eq_top_iff _).2 h2
        have hmap : eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W₁) h1).symm ≫
            (presheaf ((shPush c₀).obj Q₀)).map i =
            eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W₂) h2).symm := by
          have hm : ((Opens.map c₀).map i.unop).op =
              eqToHom (by rw [heq1, heq2]) := Subsingleton.elim _ _
          have hmap' : (presheaf ((shPush c₀).obj Q₀)).map i =
              eqToHom (congrArg (fun U => (presheaf Q₀).obj (op U)) (by rw [heq1, heq2])) := by
            change (presheaf Q₀).map ((Opens.map c₀).map i.unop).op = _
            rw [hm, eqToHom_map]
          rw [hmap']
          exact eqToHom_trans _ _
        have heval : (presheaf L_sh).map i ≫ πLEval W₂ h2 = πLEval W₁ h1 := by
          ext f; rfl
        rw [Category.assoc, hmap, ← Category.assoc, heval]
      · rw [dif_neg h2, comp_zero]
        have hbot : (Opens.map c₀).obj (unop W₂) = ⊥ := (map_c₀_eq_bot_iff _).2 h2
        have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W₂) := by
          change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W₂))))
          rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
        ext f
        exact hsub.elim _ _ }⟩

lemma πL_app_pos (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∈ unop W) (f : (presheaf L_sh).obj W) :
    ((presheafHom πL).app W) f =
      (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
        (toLC_L f (zeroMemL h0)) := by
  change (πLApp W) f = _
  dsimp only [πLApp]
  rw [dif_pos h0]
  rfl

lemma πL_app_neg (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∉ unop W) (f : (presheaf L_sh).obj W) :
    ((presheafHom πL).app W) f = 0 := by
  change (πLApp W) f = _
  dsimp only [πLApp]
  rw [dif_neg h0]
  rfl

def πREval (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∈ unop W) :
    (presheaf R_sh).obj W ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom
    { toFun := fun (f : LocallyConstant ↥((Opens.map iR).obj (unop W)) ℚ) => f (zeroMemR h0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def πRApp (W : (Opens R)ᵒᵖ) : (presheaf R_sh).obj W ⟶ (presheaf ((shPush c₀).obj Q₀)).obj W :=
  if h0 : (0 : ℝ) ∈ unop W then
    πREval W h0 ≫ eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm
  else
    0

def πR : R_sh ⟶ (shPush c₀).obj Q₀ :=
  ⟨{ app := πRApp
     naturality := fun W₁ W₂ i => by
      change (presheaf R_sh).map i ≫ πRApp W₂ = πRApp W₁ ≫ (presheaf ((shPush c₀).obj Q₀)).map i
      dsimp only [πRApp]
      by_cases h2 : (0 : ℝ) ∈ unop W₂
      · have h1 : (0 : ℝ) ∈ unop W₁ := i.unop.le h2
        rw [dif_pos h1, dif_pos h2]
        have heq1 : (Opens.map c₀).obj (unop W₁) = ⊤ := (map_c₀_eq_top_iff _).2 h1
        have heq2 : (Opens.map c₀).obj (unop W₂) = ⊤ := (map_c₀_eq_top_iff _).2 h2
        have hmap : eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W₁) h1).symm ≫
            (presheaf ((shPush c₀).obj Q₀)).map i =
            eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W₂) h2).symm := by
          have hm : ((Opens.map c₀).map i.unop).op =
              eqToHom (by rw [heq1, heq2]) := Subsingleton.elim _ _
          have hmap' : (presheaf ((shPush c₀).obj Q₀)).map i =
              eqToHom (congrArg (fun U => (presheaf Q₀).obj (op U)) (by rw [heq1, heq2])) := by
            change (presheaf Q₀).map ((Opens.map c₀).map i.unop).op = _
            rw [hm, eqToHom_map]
          rw [hmap']
          exact eqToHom_trans _ _
        have heval : (presheaf R_sh).map i ≫ πREval W₂ h2 = πREval W₁ h1 := by
          ext f; rfl
        rw [Category.assoc, hmap, ← Category.assoc, heval]
      · rw [dif_neg h2, comp_zero]
        have hbot : (Opens.map c₀).obj (unop W₂) = ⊥ := (map_c₀_eq_bot_iff _).2 h2
        have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W₂) := by
          change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W₂))))
          rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
        ext f
        exact hsub.elim _ _ }⟩

lemma πR_app_pos (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∈ unop W) (f : (presheaf R_sh).obj W) :
    ((presheafHom πR).app W) f =
      (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
        (toLC_R' f (zeroMemR h0)) := by
  change (πRApp W) f = _
  dsimp only [πRApp]
  rw [dif_pos h0]
  rfl

lemma πR_app_neg (W : (Opens R)ᵒᵖ) (h0 : (0 : ℝ) ∉ unop W) (f : (presheaf R_sh).obj W) :
    ((presheafHom πR).app W) f = 0 := by
  change (πRApp W) f = _
  dsimp only [πRApp]
  rw [dif_neg h0]
  rfl

lemma ιL_comp_πL_eq_ιR_comp_πR : ιL ≫ πL = ιR ≫ πR := by
  apply shHom_ext
  intro W f
  change ((presheafHom πL).app W) (((presheafHom ιL).app W) f) =
    ((presheafHom πR).app W) (((presheafHom ιR).app W) f)
  by_cases h0 : (0 : ℝ) ∈ unop W
  · rw [πL_app_pos W h0, πR_app_pos W h0]; rfl
  · rw [πL_app_neg W h0, πR_app_neg W h0]

abbrev sesR : ShortComplex (ShQ R) :=
  ShortComplex.mk (biprod.lift ιL ιR) (biprod.desc (-πL) πR)
    (by simp [biprod.lift_desc, ιL_comp_πL_eq_ιR_comp_πR])

lemma sesR_glue_lc (W : Opens R)
    (fL : LocallyConstant ((Opens.map iL).obj W) ℚ)
    (fR : LocallyConstant ((Opens.map iR).obj W) ℚ)
    (h0eq : ∀ h0 : (0 : ℝ) ∈ W, fL ⟨⟨0, le_rfl⟩, h0⟩ = fR ⟨⟨0, le_rfl⟩, h0⟩) :
    IsLocallyConstant (fun x : W =>
      if hx : x.1 ≤ 0 then fL ⟨⟨x.1, hx⟩, x.2⟩ else fR ⟨⟨x.1, le_of_not_ge hx⟩, x.2⟩) := by
  let g : W → ℚ := fun x =>
    if hx : x.1 ≤ 0 then fL ⟨⟨x.1, hx⟩, x.2⟩ else fR ⟨⟨x.1, le_of_not_ge hx⟩, x.2⟩
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro x₀
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hgx : g x = g x₀ := hx
  rcases lt_trichotomy x.1 0 with hlt | heq0 | hgt
  · let S₁ : Set W := {y : W | y.1 < 0}
    have hS₁ : IsOpen S₁ := isOpen_lt continuous_subtype_val continuous_const
    let pL : {y : W // y.1 < 0} → (Opens.map iL).obj W := fun y => ⟨⟨y.1.1, le_of_lt y.2⟩, y.1.2⟩
    have hpL : Continuous pL :=
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    have hfibL : IsOpen (fL ⁻¹' {fL ⟨⟨x.1, le_of_lt hlt⟩, x.2⟩}) :=
      (IsLocallyConstant.iff_isOpen_fiber_apply.mp fL.isLocallyConstant) _
    let T : Set W := Subtype.val '' (pL ⁻¹' (fL ⁻¹' {fL ⟨⟨x.1, le_of_lt hlt⟩, x.2⟩}))
    have hT_open : IsOpen T := hS₁.isOpenMap_subtype_val _ (hfibL.preimage hpL)
    have hxT : x ∈ T := ⟨⟨x, hlt⟩, rfl, rfl⟩
    have hTsub : T ⊆ g ⁻¹' {g x₀} := by
      rintro y ⟨⟨y', hy'⟩, hfy, rfl⟩
      show g y' = g x₀
      rw [← hgx]
      change (if h : y'.1 ≤ 0 then _ else _) = (if h : x.1 ≤ 0 then _ else _)
      rw [dif_pos (le_of_lt hy'), dif_pos (le_of_lt hlt)]
      exact hfy
    exact Filter.mem_of_superset (hT_open.mem_nhds hxT) hTsub
  · have h0W : (0 : ℝ) ∈ W := heq0 ▸ x.2
    have hgx_val : g x = fL ⟨⟨0, le_rfl⟩, h0W⟩ := by
      change (if h : x.1 ≤ 0 then _ else _) = _
      rw [dif_pos (le_of_eq heq0)]
      congr 1; exact Subtype.ext (Subtype.ext heq0)
    have hfibL : IsOpen (fL ⁻¹' {fL ⟨⟨0, le_rfl⟩, h0W⟩}) :=
      (IsLocallyConstant.iff_isOpen_fiber_apply.mp fL.isLocallyConstant) _
    have hfibR : IsOpen (fR ⁻¹' {fR ⟨⟨0, le_rfl⟩, h0W⟩}) :=
      (IsLocallyConstant.iff_isOpen_fiber_apply.mp fR.isLocallyConstant) _
    rw [isOpen_induced_iff] at hfibL hfibR
    obtain ⟨UL, hUL_open, hUL_eq⟩ := hfibL
    obtain ⟨UR, hUR_open, hUR_eq⟩ := hfibR
    rw [isOpen_induced_iff] at hUL_open hUR_open
    obtain ⟨UL', hUL'_open, hUL'_eq⟩ := hUL_open
    obtain ⟨UR', hUR'_open, hUR'_eq⟩ := hUR_open
    let T : Set W := Subtype.val ⁻¹' (UL' ∩ UR')
    have hT_open : IsOpen T := (hUL'_open.inter hUR'_open).preimage continuous_subtype_val
    have h0UL' : (0 : ℝ) ∈ UL' := by
      have : (⟨⟨0, le_rfl⟩, h0W⟩ : (Opens.map iL).obj W) ∈
          Subtype.val ⁻¹' UL := hUL_eq.symm ▸ (rfl : fL ⟨⟨0, le_rfl⟩, h0W⟩ = fL ⟨⟨0, le_rfl⟩, h0W⟩)
      have : (⟨0, le_rfl⟩ : HalfL) ∈ Subtype.val ⁻¹' UL' := hUL'_eq.symm ▸ this
      exact this
    have h0UR' : (0 : ℝ) ∈ UR' := by
      have : (⟨⟨0, le_rfl⟩, h0W⟩ : (Opens.map iR).obj W) ∈
          Subtype.val ⁻¹' UR := hUR_eq.symm ▸ (rfl : fR ⟨⟨0, le_rfl⟩, h0W⟩ = fR ⟨⟨0, le_rfl⟩, h0W⟩)
      have : (⟨0, le_rfl⟩ : HalfR) ∈ Subtype.val ⁻¹' UR' := hUR'_eq.symm ▸ this
      exact this
    have hxT : x ∈ T := by change x.1 ∈ UL' ∩ UR'; rw [heq0]; exact ⟨h0UL', h0UR'⟩
    have hTsub : T ⊆ g ⁻¹' {g x₀} := by
      intro y hy
      show g y = g x₀
      rw [← hgx, hgx_val]
      by_cases hy0 : y.1 ≤ 0
      · change (if h : y.1 ≤ 0 then _ else _) = _
        rw [dif_pos hy0]
        have hyUL : (⟨y.1, hy0⟩ : HalfL) ∈ UL := by rw [← hUL'_eq]; exact hy.1
        have : (⟨⟨y.1, hy0⟩, y.2⟩ : (Opens.map iL).obj W) ∈ fL ⁻¹' {fL ⟨⟨0, le_rfl⟩, h0W⟩} := by
          rw [← hUL_eq]; exact hyUL
        exact this
      · change (if h : y.1 ≤ 0 then _ else _) = _
        rw [dif_neg hy0, h0eq h0W]
        have hyUR : (⟨y.1, le_of_not_ge hy0⟩ : HalfR) ∈ UR := by rw [← hUR'_eq]; exact hy.2
        have : (⟨⟨y.1, le_of_not_ge hy0⟩, y.2⟩ : (Opens.map iR).obj W) ∈
            fR ⁻¹' {fR ⟨⟨0, le_rfl⟩, h0W⟩} := by
          rw [← hUR_eq]; exact hyUR
        exact this
    exact Filter.mem_of_superset (hT_open.mem_nhds hxT) hTsub
  · let S₁ : Set W := {y : W | 0 < y.1}
    have hS₁ : IsOpen S₁ := isOpen_lt continuous_const continuous_subtype_val
    let pR : {y : W // 0 < y.1} → (Opens.map iR).obj W := fun y => ⟨⟨y.1.1, le_of_lt y.2⟩, y.1.2⟩
    have hpR : Continuous pR :=
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    have hfibR : IsOpen (fR ⁻¹' {fR ⟨⟨x.1, le_of_lt hgt⟩, x.2⟩}) :=
      (IsLocallyConstant.iff_isOpen_fiber_apply.mp fR.isLocallyConstant) _
    let T : Set W := Subtype.val '' (pR ⁻¹' (fR ⁻¹' {fR ⟨⟨x.1, le_of_lt hgt⟩, x.2⟩}))
    have hT_open : IsOpen T := hS₁.isOpenMap_subtype_val _ (hfibR.preimage hpR)
    have hxT : x ∈ T := ⟨⟨x, hgt⟩, rfl, rfl⟩
    have hTsub : T ⊆ g ⁻¹' {g x₀} := by
      rintro y ⟨⟨y', hy'⟩, hfy, rfl⟩
      show g y' = g x₀
      rw [← hgx]
      change (if h : y'.1 ≤ 0 then _ else _) = (if h : x.1 ≤ 0 then _ else _)
      rw [dif_neg (not_le.mpr hy'), dif_neg (not_le.mpr hgt)]
      exact hfy
    exact Filter.mem_of_superset (hT_open.mem_nhds hxT) hTsub

lemma sesR_g_eq : sesR.g = -(biprod.fst ≫ πL) + biprod.snd ≫ πR := by
  apply biprod.hom_ext' <;> simp [sesR]

lemma sesR_hLR {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0) :
    α ≫ biprod.fst ≫ πL = α ≫ biprod.snd ≫ πR := by
  have h1 : -(α ≫ biprod.fst ≫ πL) + α ≫ biprod.snd ≫ πR = 0 := by
    rw [← Preadditive.comp_neg, ← Preadditive.comp_add, ← sesR_g_eq]
    exact hα
  exact neg_add_eq_zero.mp h1

lemma sesR_ker_match {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0)
    (W : (Opens R)ᵒᵖ) (s : (presheaf F).obj W) (h0 : (0 : ℝ) ∈ unop W) :
    toLC_L (((presheafHom (α ≫ biprod.fst)).app W) s) (zeroMemL h0) =
      toLC_R' (((presheafHom (α ≫ biprod.snd)).app W) s) (zeroMemR h0) := by
  have hW := congrArg (fun (β : F ⟶ (shPush c₀).obj Q₀) =>
    (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0))
      (((presheafHom β).app W) s)) (sesR_hLR α hα)
  have hL' : (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0))
      (((presheafHom (α ≫ biprod.fst ≫ πL)).app W) s) =
      toLC_L (((presheafHom (α ≫ biprod.fst)).app W) s) (zeroMemL h0) := by
    change (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0))
      (((presheafHom πL).app W) (((presheafHom (α ≫ biprod.fst)).app W) s)) = _
    rw [πL_app_pos W h0]
    exact congrArg (fun (m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) => m _)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  have hR' : (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0))
      (((presheafHom (α ≫ biprod.snd ≫ πR)).app W) s) =
      toLC_R' (((presheafHom (α ≫ biprod.snd)).app W) s) (zeroMemR h0) := by
    change (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0))
      (((presheafHom πR).app W) (((presheafHom (α ≫ biprod.snd)).app W) s)) = _
    rw [πR_app_pos W h0]
    exact congrArg (fun (m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) => m _)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  exact hL'.symm.trans (hW.trans hR')

def sesR_kerLiftSec {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0)
    (W : (Opens R)ᵒᵖ) (s : (presheaf F).obj W) : LocallyConstant ↥(unop W) ℚ :=
  ⟨fun x : ↥(unop W) =>
      if hx : x.1 ≤ 0 then
        toLC_L (((presheafHom (α ≫ biprod.fst)).app W) s) ⟨⟨x.1, hx⟩, x.2⟩
      else
        toLC_R' (((presheafHom (α ≫ biprod.snd)).app W) s) ⟨⟨x.1, le_of_not_ge hx⟩, x.2⟩,
    sesR_glue_lc (unop W) (toLC_L (((presheafHom (α ≫ biprod.fst)).app W) s))
      (toLC_R' (((presheafHom (α ≫ biprod.snd)).app W) s))
      (sesR_ker_match α hα W s)⟩

lemma sesR_kerLiftSec_add {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0)
    (W : (Opens R)ᵒᵖ) (s₁ s₂ : (presheaf F).obj W) :
    sesR_kerLiftSec α hα W (s₁ + s₂) =
      sesR_kerLiftSec α hα W s₁ + sesR_kerLiftSec α hα W s₂ := by
  apply LocallyConstant.ext; intro x
  dsimp only [sesR_kerLiftSec, LocallyConstant.coe_add, Pi.add_apply, LocallyConstant.coe_mk]
  by_cases hx : x.1 ≤ 0
  · rw [dif_pos hx, dif_pos hx, dif_pos hx, map_add]; rfl
  · rw [dif_neg hx, dif_neg hx, dif_neg hx, map_add]; rfl

lemma sesR_kerLiftSec_smul {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0)
    (W : (Opens R)ᵒᵖ) (r : ℚ) (s : (presheaf F).obj W) :
    sesR_kerLiftSec α hα W (r • s) = r • sesR_kerLiftSec α hα W s := by
  apply LocallyConstant.ext; intro x
  dsimp only [sesR_kerLiftSec, LocallyConstant.coe_smul, Pi.smul_apply, LocallyConstant.coe_mk]
  by_cases hx : x.1 ≤ 0
  · rw [dif_pos hx, dif_pos hx, map_smul]; rfl
  · rw [dif_neg hx, dif_neg hx, map_smul]; rfl

lemma sesR_kerLiftSec_nat {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0)
    {W₁ W₂ : (Opens R)ᵒᵖ} (i : W₁ ⟶ W₂) (s : (presheaf F).obj W₁) :
    sesR_kerLiftSec α hα W₂ (((presheaf F).map i) s) =
      ((presheaf C_R).map i) (sesR_kerLiftSec α hα W₁ s) := by
  apply LocallyConstant.ext; intro x
  have hnatL := congrArg (fun m => m s) ((presheafHom (α ≫ biprod.fst)).naturality i)
  have hnatR := congrArg (fun m => m s) ((presheafHom (α ≫ biprod.snd)).naturality i)
  by_cases hx : x.1 ≤ 0
  · change (if h : x.1 ≤ 0 then _ else _) = (if h : x.1 ≤ 0 then _ else _)
    rw [dif_pos hx, dif_pos hx]
    exact congrArg (fun g => toLC_L g ⟨⟨x.1, hx⟩, x.2⟩) hnatL
  · change (if h : x.1 ≤ 0 then _ else _) = (if h : x.1 ≤ 0 then _ else _)
    rw [dif_neg hx, dif_neg hx]
    exact congrArg (fun g => toLC_R' g ⟨⟨x.1, le_of_not_ge hx⟩, x.2⟩) hnatR

def sesR_kerLift {F : ShQ R} (α : F ⟶ L_sh ⊞ R_sh) (hα : α ≫ sesR.g = 0) : F ⟶ C_R :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := sesR_kerLiftSec α hα W
          map_add' := sesR_kerLiftSec_add α hα W
          map_smul' := sesR_kerLiftSec_smul α hα W }
     naturality := fun _ _ i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact sesR_kerLiftSec_nat α hα i s }⟩

def sesR_isKernel : IsLimit (KernelFork.ofι sesR.f sesR.zero) :=
  KernelFork.IsLimit.ofι _ _ (fun {F} α hα => sesR_kerLift α hα)
    (fun {F} α hα => by
      apply biprod.hom_ext
      · simp only [Category.assoc, sesR, biprod.lift_fst]
        apply shHom_ext
        intro W s
        apply LocallyConstant.ext
        intro ⟨⟨x, hx⟩, hxW⟩
        change (if h : x ≤ 0 then _ else _) = _
        rw [dif_pos hx]
        rfl
      · simp only [Category.assoc, sesR, biprod.lift_snd]
        apply shHom_ext
        intro W s
        apply LocallyConstant.ext
        intro ⟨⟨x, hx⟩, hxW⟩
        by_cases hx0 : x ≤ 0
        · have hxeq : x = 0 := le_antisymm hx0 hx
          have h0W : (0 : ℝ) ∈ unop W := hxeq ▸ hxW
          change (if h : x ≤ 0 then _ else _) = _
          rw [dif_pos hx0]
          have h0eq := sesR_ker_match α hα W s h0W
          have hptL : (⟨⟨x, hx0⟩, hxW⟩ : ↥((Opens.map iL).obj (unop W))) = zeroMemL h0W :=
            Subtype.ext (Subtype.ext hxeq)
          have hptR : (⟨⟨x, hx⟩, hxW⟩ : ↥((Opens.map iR).obj (unop W))) = zeroMemR h0W :=
            Subtype.ext (Subtype.ext hxeq)
          change toLC_L _ ⟨⟨x, hx0⟩, hxW⟩ = toLC_R' _ ⟨⟨x, hx⟩, hxW⟩
          rw [hptL, hptR]; exact h0eq
        · change (if h : x ≤ 0 then _ else _) = _
          rw [dif_neg hx0]
          rfl)
    (fun {F} α hα m hm => by
      apply shHom_ext
      intro W s
      apply LocallyConstant.ext
      intro x
      by_cases hx : x.1 ≤ 0
      · have hmL := congrArg (fun (β : F ⟶ L_sh ⊞ R_sh) =>
          toLC_L (((presheafHom (β ≫ biprod.fst)).app W) s) ⟨⟨x.1, hx⟩, x.2⟩) hm
        have hmf : m ≫ sesR.f ≫ biprod.fst = m ≫ ιL := by simp [sesR]
        rw [Category.assoc, hmf] at hmL
        change ((toLC_L (((presheafHom (m ≫ ιL)).app W) s)) ⟨⟨x.1, hx⟩, x.2⟩) =
          (if h : x.1 ≤ 0 then _ else _)
        rw [dif_pos hx]
        exact hmL
      · have hmR := congrArg (fun (β : F ⟶ L_sh ⊞ R_sh) =>
          toLC_R' (((presheafHom (β ≫ biprod.snd)).app W) s) ⟨⟨x.1, le_of_not_ge hx⟩, x.2⟩) hm
        have hmf : m ≫ sesR.f ≫ biprod.snd = m ≫ ιR := by simp [sesR]
        rw [Category.assoc, hmf] at hmR
        change ((toLC_R' (((presheafHom (m ≫ ιR)).app W) s)) ⟨⟨x.1, le_of_not_ge hx⟩, x.2⟩) =
          (if h : x.1 ≤ 0 then _ else _)
        rw [dif_neg hx]
        exact hmR)

lemma sesR_epi_g : Epi sesR.g := by
  refine ⟨fun {G} β₁ β₂ hβ => ?_⟩
  have hR : πR ≫ β₁ = πR ≫ β₂ := by
    have := congrArg (biprod.inr ≫ ·) hβ
    simpa only [← Category.assoc, sesR, biprod.inr_desc] using this
  apply shHom_ext
  intro W x
  by_cases h0 : (0 : ℝ) ∈ unop W
  · let q : ℚ := (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0)) x
    let c : (presheaf R_sh).obj W := LocallyConstant.const _ q
    have hpre : ((presheafHom πR).app W) c = x := by
      rw [πR_app_pos W h0 c]
      exact congrArg (fun (m : (presheaf ((shPush c₀).obj Q₀)).obj W ⟶
          (presheaf ((shPush c₀).obj Q₀)).obj W) => m x)
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    rw [← hpre]
    exact congrArg (fun (β : R_sh ⟶ G) => ((presheafHom β).app W) c) hR
  · have hbot : (Opens.map c₀).obj (unop W) = ⊥ := (map_c₀_eq_bot_iff _).2 h0
    have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W) := by
      change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W))))
      rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
    have hx : x = 0 := hsub.elim _ _
    rw [hx, map_zero, map_zero]

lemma hsesR : sesR.ShortExact where
  exact := sesR.exact_of_f_is_kernel sesR_isKernel
  mono_f := mono_of_isLimit_fork sesR_isKernel
  epi_g := sesR_epi_g

lemma hom_c0Q0_L_eq_zero (s : (shPush c₀).obj Q₀ ⟶ L_sh) : s = 0 := by
  let f : (presheaf L_sh).obj (op ⊤) :=
    ((presheafHom s).app (op ⊤))
      ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ))
  have hf_zero : f = 0 := by
    have hnat := congrArg (fun m => m ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤
        (Opens.mem_top 0)).symm) (1 : ℚ)))
      ((presheafHom s).naturality (homOfLE (le_top : U0c ≤ ⊤)).op)
    have hbot : (Opens.map c₀).obj U0c = ⊥ := (map_c₀_eq_bot_iff U0c).2 (by simp [U0c])
    have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj (op U0c)) := by
      change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj U0c)))
      rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
    have hz : ((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : U0c ≤ ⊤)).op)
        ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)) = 0 :=
      hsub.elim _ _
    have hf_U0c : ((presheaf L_sh).map (homOfLE (le_top : U0c ≤ ⊤)).op) f = 0 := by
      change ((presheaf L_sh).map (homOfLE (le_top : U0c ≤ ⊤)).op)
        (((presheafHom s).app (op ⊤)) _) = 0
      rw [show ((presheaf L_sh).map (homOfLE (le_top : U0c ≤ ⊤)).op)
            (((presheafHom s).app (op ⊤)) _) =
          ((presheafHom s).app (op U0c)) (((presheaf ((shPush c₀).obj Q₀)).map
            (homOfLE (le_top : U0c ≤ ⊤)).op) _) from hnat.symm, hz, map_zero]
    have hfm1 : toLC_L f ⟨⟨-1, by norm_num⟩, Opens.mem_top (-1 : ℝ)⟩ = 0 :=
      congrArg (fun g =>
        toLC_L g ⟨⟨-1, by norm_num⟩, by change (-1 : ℝ) ≠ 0; norm_num⟩) hf_U0c
    have hpre : _root_.IsPreconnected (Set.univ : Set ((Opens.map iL).obj ⊤)) := by
      let e : Set.Iic (0 : ℝ) → (Opens.map iL).obj ⊤ := fun x => ⟨x, Opens.mem_top x.1⟩
      have he : Continuous e := continuous_id.subtype_mk _
      have hsurj : Set.range e = Set.univ := by
        ext ⟨x, _⟩; exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
      rw [← hsurj, ← Set.image_univ]
      have hIic : _root_.IsPreconnected (Set.univ : Set (Set.Iic (0 : ℝ))) :=
        (isPreconnected_iff_preconnectedSpace.mp
          (isPreconnected_Iic (a := (0 : ℝ)))).isPreconnected_univ
      exact hIic.image e he.continuousOn
    apply LocallyConstant.ext
    intro x
    exact ((toLC_L f).apply_eq_of_isPreconnected hpre trivial trivial).trans hfm1
  apply shHom_ext
  intro W x
  by_cases h0 : (0 : ℝ) ∈ unop W
  · let q : ℚ := (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0)) x
    have hx : x = q • ((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op)
        ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)) := by
      have htop : (Opens.map c₀).obj (unop W) = ⊤ := (map_c₀_eq_top_iff _).2 h0
      have hm : ((Opens.map c₀).map (homOfLE (le_top : unop W ≤ ⊤))).op =
          eqToHom (by rw [(map_c₀_eq_top_iff ⊤).2 (Opens.mem_top 0), htop]) := Subsingleton.elim _ _
      have hmap : eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm ≫
          (presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op =
          eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm := by
        have hmap' : (presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op =
            eqToHom (congrArg (fun U => (presheaf Q₀).obj (op U))
              (by rw [(map_c₀_eq_top_iff ⊤).2 (Opens.mem_top 0), htop])) := by
          change (presheaf Q₀).map ((Opens.map c₀).map (homOfLE (le_top : unop W ≤ ⊤))).op = _
          rw [hm, eqToHom_map]
        rw [hmap']
        exact eqToHom_trans _ _
      rw [show ((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op)
            ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)) =
            (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm) (1 : ℚ)
            from congrArg (fun m => m (1 : ℚ)) hmap,
          ← map_smul, smul_eq_mul, mul_one]
      exact (congrArg (fun (m : (presheaf ((shPush c₀).obj Q₀)).obj W ⟶
          (presheaf ((shPush c₀).obj Q₀)).obj W) => m x)
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).symm
    have hnat := congrArg (fun m => m ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤
        (Opens.mem_top 0)).symm) (1 : ℚ)))
      ((presheafHom s).naturality (homOfLE (le_top : unop W ≤ ⊤)).op)
    rw [hx, map_smul, show ((presheafHom s).app W)
        (((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op) _) =
        ((presheaf L_sh).map (homOfLE (le_top : unop W ≤ ⊤)).op) f from hnat,
      hf_zero, map_zero, smul_zero]
    rfl
  · have hbot : (Opens.map c₀).obj (unop W) = ⊥ := (map_c₀_eq_bot_iff _).2 h0
    have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W) := by
      change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W))))
      rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
    have hx : x = 0 := hsub.elim _ _
    rw [hx, map_zero, map_zero]

lemma hom_c0Q0_R_eq_zero (s : (shPush c₀).obj Q₀ ⟶ R_sh) : s = 0 := by
  let f : (presheaf R_sh).obj (op ⊤) :=
    ((presheafHom s).app (op ⊤))
      ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ))
  have hf_zero : f = 0 := by
    have hnat := congrArg (fun m => m ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤
        (Opens.mem_top 0)).symm) (1 : ℚ)))
      ((presheafHom s).naturality (homOfLE (le_top : U0c ≤ ⊤)).op)
    have hbot : (Opens.map c₀).obj U0c = ⊥ := (map_c₀_eq_bot_iff U0c).2 (by simp [U0c])
    have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj (op U0c)) := by
      change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj U0c)))
      rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
    have hz : ((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : U0c ≤ ⊤)).op)
        ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)) = 0 :=
      hsub.elim _ _
    have hf_U0c : ((presheaf R_sh).map (homOfLE (le_top : U0c ≤ ⊤)).op) f = 0 := by
      change ((presheaf R_sh).map (homOfLE (le_top : U0c ≤ ⊤)).op)
        (((presheafHom s).app (op ⊤)) _) = 0
      rw [show ((presheaf R_sh).map (homOfLE (le_top : U0c ≤ ⊤)).op)
            (((presheafHom s).app (op ⊤)) _) =
          ((presheafHom s).app (op U0c)) (((presheaf ((shPush c₀).obj Q₀)).map
            (homOfLE (le_top : U0c ≤ ⊤)).op) _) from hnat.symm, hz, map_zero]
    have hfp1 : toLC_R' f ⟨⟨1, by norm_num⟩, Opens.mem_top (1 : ℝ)⟩ = 0 :=
      congrArg (fun g =>
        toLC_R' g ⟨⟨1, by norm_num⟩, by change (1 : ℝ) ≠ 0; norm_num⟩) hf_U0c
    have hpre : _root_.IsPreconnected (Set.univ : Set ((Opens.map iR).obj ⊤)) := by
      let e : Set.Ici (0 : ℝ) → (Opens.map iR).obj ⊤ := fun x => ⟨x, Opens.mem_top x.1⟩
      have he : Continuous e := continuous_id.subtype_mk _
      have hsurj : Set.range e = Set.univ := by
        ext ⟨x, _⟩; exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
      rw [← hsurj, ← Set.image_univ]
      have hIci : _root_.IsPreconnected (Set.univ : Set (Set.Ici (0 : ℝ))) :=
        (isPreconnected_iff_preconnectedSpace.mp
          (isPreconnected_Ici (a := (0 : ℝ)))).isPreconnected_univ
      exact hIci.image e he.continuousOn
    apply LocallyConstant.ext
    intro x
    exact ((toLC_R' f).apply_eq_of_isPreconnected hpre trivial trivial).trans hfp1
  apply shHom_ext
  intro W x
  by_cases h0 : (0 : ℝ) ∈ unop W
  · let q : ℚ := (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0)) x
    have hx : x = q • ((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op)
        ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)) := by
      have htop : (Opens.map c₀).obj (unop W) = ⊤ := (map_c₀_eq_top_iff _).2 h0
      have hm : ((Opens.map c₀).map (homOfLE (le_top : unop W ≤ ⊤))).op =
          eqToHom (by rw [(map_c₀_eq_top_iff ⊤).2 (Opens.mem_top 0), htop]) := Subsingleton.elim _ _
      have hmap : eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm ≫
          (presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op =
          eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm := by
        have hmap' : (presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op =
            eqToHom (congrArg (fun U => (presheaf Q₀).obj (op U))
              (by rw [(map_c₀_eq_top_iff ⊤).2 (Opens.mem_top 0), htop])) := by
          change (presheaf Q₀).map ((Opens.map c₀).map (homOfLE (le_top : unop W ≤ ⊤))).op = _
          rw [hm, eqToHom_map]
        rw [hmap']
        exact eqToHom_trans _ _
      rw [show ((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op)
            ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)) =
            (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm) (1 : ℚ)
            from congrArg (fun m => m (1 : ℚ)) hmap,
          ← map_smul, smul_eq_mul, mul_one]
      exact (congrArg (fun (m : (presheaf ((shPush c₀).obj Q₀)).obj W ⟶
          (presheaf ((shPush c₀).obj Q₀)).obj W) => m x)
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).symm
    have hnat := congrArg (fun m => m ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤
        (Opens.mem_top 0)).symm) (1 : ℚ)))
      ((presheafHom s).naturality (homOfLE (le_top : unop W ≤ ⊤)).op)
    rw [hx, map_smul, show ((presheafHom s).app W)
        (((presheaf ((shPush c₀).obj Q₀)).map (homOfLE (le_top : unop W ≤ ⊤)).op) _) =
        ((presheaf R_sh).map (homOfLE (le_top : unop W ≤ ⊤)).op) f from hnat,
      hf_zero, map_zero, smul_zero]
    rfl
  · have hbot : (Opens.map c₀).obj (unop W) = ⊥ := (map_c₀_eq_bot_iff _).2 h0
    have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W) := by
      change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W))))
      rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
    have hx : x = 0 := hsub.elim _ _
    rw [hx, map_zero, map_zero]

lemma hom_c0Q0_LR_eq_zero (s : (shPush c₀).obj Q₀ ⟶ L_sh ⊞ R_sh) : s = 0 := by
  apply biprod.hom_ext
  · rw [zero_comp]; exact hom_c0Q0_L_eq_zero (s ≫ biprod.fst)
  · rw [zero_comp]; exact hom_c0Q0_R_eq_zero (s ≫ biprod.snd)

lemma singleδ_sesR_ne_zero : hsesR.singleδ ≠ 0 := by
  intro hzero
  obtain ⟨s, hs⟩ := hsesR.singleTriangle.coyoneda_exact₃ hsesR.singleTriangle_distinguished
    (𝟙 _) (by change 𝟙 _ ≫ hsesR.singleδ = 0; rw [hzero, comp_zero])
  let s' : (DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPush c₀).obj Q₀) ⟶
      (DerivedCategory.singleFunctor (ShQ R) 0).obj (L_sh ⊞ R_sh) := s
  let s₀ : (shPush c₀).obj Q₀ ⟶ L_sh ⊞ R_sh :=
    (DerivedCategory.singleFunctor (ShQ R) 0).preimage s'
  have hs₀ : s₀ ≫ sesR.g = 𝟙 ((shPush c₀).obj Q₀) := by
    apply (DerivedCategory.singleFunctor (ShQ R) 0).map_injective
    dsimp only [s₀]
    rw [CategoryTheory.Functor.map_comp, Functor.map_preimage, CategoryTheory.Functor.map_id]
    exact hs.symm
  rw [hom_c0Q0_LR_eq_zero s₀, zero_comp] at hs₀
  have h1 := congrArg (fun (α : (shPush c₀).obj Q₀ ⟶ (shPush c₀).obj Q₀) =>
    (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)))
      (((presheafHom α).app (op ⊤))
        ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ)))) hs₀
  have h01 : (0 : ℚ) = (1 : ℚ) := by
    have hL : (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)))
        (((presheafHom (0 : (shPush c₀).obj Q₀ ⟶ (shPush c₀).obj Q₀)).app (op ⊤))
          ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ))) =
        (0 : ℚ) := by
      change (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)))
        (0 : (presheaf ((shPush c₀).obj Q₀)).obj (op ⊤)) = (0 : ℚ)
      exact map_zero _
    have hR : (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)))
        (((presheafHom (𝟙 ((shPush c₀).obj Q₀))).app (op ⊤))
          ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm) (1 : ℚ))) =
        (1 : ℚ) :=
      congrArg (fun (m : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) => m (1 : ℚ))
        ((eqToHom_trans (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0)).symm
          (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ⊤ (Opens.mem_top 0))).trans (eqToHom_refl _ _))
    exact hL.symm.trans (h1.trans hR)
  norm_num at h01

def swapRL_sh : (shPush d₀).obj R_sh ⟶ L_sh :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun (f : LocallyConstant ↥((Opens.map iR).obj ((Opens.map d₀).obj (unop W)))
            ℚ) =>
            ⟨fun x : ↥((Opens.map iL).obj (unop W)) =>
                f ⟨⟨-x.1.1, neg_nonneg.mpr x.1.2⟩, neg_mem_map_d0 x.2⟩,
              f.isLocallyConstant.comp_continuous
                (((continuous_neg.comp
                    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
                  (fun x => neg_nonneg.mpr x.1.2)).subtype_mk
                  (fun x => neg_mem_map_d0 x.2))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext f; rfl }⟩

def swapLR_sh : (shPush d₀).obj L_sh ⟶ R_sh :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun (f : LocallyConstant ↥((Opens.map iL).obj ((Opens.map d₀).obj (unop W)))
            ℚ) =>
            ⟨fun x : ↥((Opens.map iR).obj (unop W)) =>
                f ⟨⟨-x.1.1, neg_nonpos.mpr x.1.2⟩, neg_mem_map_d0 x.2⟩,
              f.isLocallyConstant.comp_continuous
                (((continuous_neg.comp
                    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
                  (fun x => neg_nonpos.mpr x.1.2)).subtype_mk
                  (fun x => neg_mem_map_d0 x.2))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
     naturality := fun _ _ _ => by ext f; rfl }⟩

def swapLR : (shPush d₀).obj (L_sh ⊞ R_sh) ⟶ L_sh ⊞ R_sh :=
  biprod.lift ((shPush d₀).map biprod.snd ≫ swapRL_sh) ((shPush d₀).map biprod.fst ≫ swapLR_sh)

def psiSES : sesR.map (shPush d₀) ⟶ sesR where
  τ₁ := swapC_R
  τ₂ := swapLR
  τ₃ := -c0d0Iso.hom.app Q₀
  comm₁₂ := by
    apply biprod.hom_ext
    · change (swapC_R ≫ biprod.lift ιL ιR) ≫ biprod.fst =
        ((shPush d₀).map (biprod.lift ιL ιR) ≫ swapLR) ≫ biprod.fst
      rw [Category.assoc, biprod.lift_fst, Category.assoc, swapLR, biprod.lift_fst,
        ← Category.assoc ((shPush d₀).map _), ← (shPush d₀).map_comp, biprod.lift_snd]
      apply shHom_ext; intro W f; apply LocallyConstant.ext; intro x; rfl
    · change (swapC_R ≫ biprod.lift ιL ιR) ≫ biprod.snd =
        ((shPush d₀).map (biprod.lift ιL ιR) ≫ swapLR) ≫ biprod.snd
      rw [Category.assoc, biprod.lift_snd, Category.assoc, swapLR, biprod.lift_snd,
        ← Category.assoc ((shPush d₀).map _), ← (shPush d₀).map_comp, biprod.lift_fst]
      apply shHom_ext; intro W f; apply LocallyConstant.ext; intro x; rfl
  comm₂₃ := by
    have htot : (shPush d₀).map biprod.fst ≫ (shPush d₀).map biprod.inl +
        (shPush d₀).map biprod.snd ≫ (shPush d₀).map biprod.inr =
        𝟙 ((shPush d₀).obj (L_sh ⊞ R_sh)) := by
      rw [← (shPush d₀).map_comp, ← (shPush d₀).map_comp, ← (shPush d₀).map_add,
        biprod.total, (shPush d₀).map_id]
    have hL : (shPush d₀).map biprod.inl ≫ swapLR ≫ sesR.g =
        (shPush d₀).map biprod.inl ≫ (shPush d₀).map sesR.g ≫ (-c0d0Iso.hom.app Q₀) := by
      have hlhs : (shPush d₀).map biprod.inl ≫ swapLR = swapLR_sh ≫ biprod.inr := by
        apply biprod.hom_ext
        · simp only [swapLR, Category.assoc, biprod.lift_fst, biprod.inr_fst, comp_zero]
          rw [← Category.assoc, ← (shPush d₀).map_comp, biprod.inl_snd, (shPush d₀).map_zero,
            zero_comp]
        · simp only [swapLR, Category.assoc, biprod.lift_snd, biprod.inr_snd, comp_id]
          rw [← Category.assoc, ← (shPush d₀).map_comp, biprod.inl_fst, (shPush d₀).map_id,
            id_comp]
      rw [← Category.assoc, hlhs, Category.assoc]
      simp only [sesR, biprod.inr_desc]
      rw [← Category.assoc, ← (shPush d₀).map_comp, biprod.inl_desc, (shPush d₀).map_neg,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
      apply shHom_ext
      intro W f0
      let f : LocallyConstant ↥((Opens.map iL).obj ((Opens.map d₀).obj (unop W))) ℚ := f0
      by_cases h0 : (0 : ℝ) ∈ unop W
      · have h0' : (0 : ℝ) ∈ (Opens.map d₀).obj (unop W) := by
          change -(0 : ℝ) ∈ unop W; rw [neg_zero]; exact h0
        have hLHS : ((presheafHom (swapLR_sh ≫ πR)).app W) f0 =
            (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
              (f (zeroMemL h0')) := by
          change ((presheafHom πR).app W) (((presheafHom swapLR_sh).app W) f0) = _
          rw [πR_app_pos W h0]
          apply congrArg (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
          exact congrArg f (Subtype.ext (Subtype.ext neg_zero))
        have hRHS : ((presheafHom ((shPush d₀).map πL ≫ c0d0Iso.hom.app Q₀)).app W) f0 =
            (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
              (f (zeroMemL h0')) := by
          let f0' : (presheaf L_sh).obj (op ((Opens.map d₀).obj (unop W))) := f0
          change ((presheafHom (c0d0Iso.hom.app Q₀)).app W)
            (((presheafHom πL).app (op ((Opens.map d₀).obj (unop W)))) f0') = _
          rw [πL_app_pos (op ((Opens.map d₀).obj (unop W))) h0' f0']
          have hc := eqToIso_shPush_app_apply c₀_comp_d₀ Q₀ W
            ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ((Opens.map d₀).obj (unop W)) h0').symm)
              (f (zeroMemL h0')))
          have hcast_eq : ∀ {A B : ModuleCat.{0} ℚ} (hA : A = ModuleCat.of ℚ ℚ)
              (hB : B = ModuleCat.of ℚ ℚ) (q : ℚ),
              cast (congrArg (fun M : ModuleCat.{0} ℚ => (M : Type)) (hA.trans hB.symm))
                ((eqToHom hA.symm) q) = (eqToHom hB.symm) q := by
            rintro A B rfl rfl q; rfl
          exact hc.trans (hcast_eq
            (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ((Opens.map d₀).obj (unop W)) h0')
            (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0) _)
        exact hLHS.trans hRHS.symm
      · have hbot : (Opens.map c₀).obj (unop W) = ⊥ := (map_c₀_eq_bot_iff _).2 h0
        have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W) := by
          change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W))))
          rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
        exact hsub.elim _ _
    have hR : (shPush d₀).map biprod.inr ≫ swapLR ≫ sesR.g =
        (shPush d₀).map biprod.inr ≫ (shPush d₀).map sesR.g ≫ (-c0d0Iso.hom.app Q₀) := by
      have hlhs : (shPush d₀).map biprod.inr ≫ swapLR = swapRL_sh ≫ biprod.inl := by
        apply biprod.hom_ext
        · simp only [swapLR, Category.assoc, biprod.lift_fst, biprod.inl_fst, comp_id]
          rw [← Category.assoc, ← (shPush d₀).map_comp, biprod.inr_snd, (shPush d₀).map_id,
            id_comp]
        · simp only [swapLR, Category.assoc, biprod.lift_snd, biprod.inl_snd, comp_zero]
          rw [← Category.assoc, ← (shPush d₀).map_comp, biprod.inr_fst, (shPush d₀).map_zero,
            zero_comp]
      rw [← Category.assoc, hlhs, Category.assoc]
      simp only [sesR, biprod.inl_desc]
      rw [← Category.assoc, ← (shPush d₀).map_comp, biprod.inr_desc,
        Preadditive.comp_neg, Preadditive.comp_neg]
      congr 1
      apply shHom_ext
      intro W f0
      let f : LocallyConstant ↥((Opens.map iR).obj ((Opens.map d₀).obj (unop W))) ℚ := f0
      by_cases h0 : (0 : ℝ) ∈ unop W
      · have h0' : (0 : ℝ) ∈ (Opens.map d₀).obj (unop W) := by
          change -(0 : ℝ) ∈ unop W; rw [neg_zero]; exact h0
        have hLHS : ((presheafHom (swapRL_sh ≫ πL)).app W) f0 =
            (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
              (f (zeroMemR h0')) := by
          change ((presheafHom πL).app W) (((presheafHom swapRL_sh).app W) f0) = _
          rw [πL_app_pos W h0]
          apply congrArg (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
          exact congrArg f (Subtype.ext (Subtype.ext neg_zero))
        have hRHS : ((presheafHom ((shPush d₀).map πR ≫ c0d0Iso.hom.app Q₀)).app W) f0 =
            (eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0).symm)
              (f (zeroMemR h0')) := by
          let f0' : (presheaf R_sh).obj (op ((Opens.map d₀).obj (unop W))) := f0
          change ((presheafHom (c0d0Iso.hom.app Q₀)).app W)
            (((presheafHom πR).app (op ((Opens.map d₀).obj (unop W)))) f0') = _
          rw [πR_app_pos (op ((Opens.map d₀).obj (unop W))) h0' f0']
          have hc := eqToIso_shPush_app_apply c₀_comp_d₀ Q₀ W
            ((eqToHom (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ((Opens.map d₀).obj (unop W)) h0').symm)
              (f (zeroMemR h0')))
          have hcast_eq : ∀ {A B : ModuleCat.{0} ℚ} (hA : A = ModuleCat.of ℚ ℚ)
              (hB : B = ModuleCat.of ℚ ℚ) (q : ℚ),
              cast (congrArg (fun M : ModuleCat.{0} ℚ => (M : Type)) (hA.trans hB.symm))
                ((eqToHom hA.symm) q) = (eqToHom hB.symm) q := by
            rintro A B rfl rfl q; rfl
          exact hc.trans (hcast_eq
            (skyPush_obj_eq (ModuleCat.of ℚ ℚ) ((Opens.map d₀).obj (unop W)) h0')
            (skyPush_obj_eq (ModuleCat.of ℚ ℚ) (unop W) h0) _)
        exact hLHS.trans hRHS.symm
      · have hbot : (Opens.map c₀).obj (unop W) = ⊥ := (map_c₀_eq_bot_iff _).2 h0
        have hsub : Subsingleton ((presheaf ((shPush c₀).obj Q₀)).obj W) := by
          change Subsingleton ((presheaf Q₀).obj (op ((Opens.map c₀).obj (unop W))))
          rw [hbot]; exact shQ_pt_bot_subsingleton Q₀
        exact hsub.elim _ _
    calc swapLR ≫ sesR.g
        = 𝟙 _ ≫ (swapLR ≫ sesR.g) := (id_comp _).symm
      _ = ((shPush d₀).map biprod.fst ≫ (shPush d₀).map biprod.inl +
            (shPush d₀).map biprod.snd ≫ (shPush d₀).map biprod.inr) ≫ (swapLR ≫ sesR.g) := by
          rw [htot]
      _ = (shPush d₀).map biprod.fst ≫ ((shPush d₀).map biprod.inl ≫ swapLR ≫ sesR.g) +
            (shPush d₀).map biprod.snd ≫ ((shPush d₀).map biprod.inr ≫ swapLR ≫ sesR.g) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = (shPush d₀).map biprod.fst ≫
            ((shPush d₀).map biprod.inl ≫ (shPush d₀).map sesR.g ≫ (-c0d0Iso.hom.app Q₀)) +
            (shPush d₀).map biprod.snd ≫
            ((shPush d₀).map biprod.inr ≫ (shPush d₀).map sesR.g ≫ (-c0d0Iso.hom.app Q₀)) := by
          rw [hL, hR]
      _ = ((shPush d₀).map biprod.fst ≫ (shPush d₀).map biprod.inl +
            (shPush d₀).map biprod.snd ≫ (shPush d₀).map biprod.inr) ≫
            ((shPush d₀).map sesR.g ≫ (-c0d0Iso.hom.app Q₀)) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = (shPush d₀).map sesR.g ≫ (-c0d0Iso.hom.app Q₀) := by
          rw [htot, id_comp]

lemma singleδ_sign_flip :
    (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
      ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPush c₀).obj Q₀) ≫
      ShiftedHom.map hsesR.singleδ (shPush d₀).mapDerivedCategory ≫
      (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R)⟦(1 : ℤ)⟧' =
    -hsesR.singleδ := by
  have hmap : ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPush c₀).obj Q₀) ≫
      ShiftedHom.map hsesR.singleδ (shPush d₀).mapDerivedCategory ≫
      (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R)⟦(1 : ℤ)⟧' =
      (hsesR.map_of_exact (shPush d₀)).singleδ :=
    hsesR.mapShiftedHom_singleδ' (shPush d₀)
  have hnat := (ShortComplex.ShortExact.singleTriangle.map (hsesR.map_of_exact (shPush d₀))
    hsesR psiSES).comm₃
  dsimp [ShortComplex.ShortExact.singleTriangle, ShortComplex.ShortExact.singleTriangle.map,
    psiSES] at hnat
  have h1 : (hsesR.map_of_exact (shPush d₀)).singleδ ≫
      ((DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R)⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (ShQ R) 0).map (-c0d0Iso.hom.app Q₀) ≫ hsesR.singleδ :=
    hnat
  have h2 : ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPush c₀).obj Q₀) ≫
      ShiftedHom.map hsesR.singleδ (shPush d₀).mapDerivedCategory ≫
      (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R)⟦(1 : ℤ)⟧' =
      (hsesR.map_of_exact (shPush d₀)).singleδ ≫
        ((DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R)⟦(1 : ℤ)⟧' := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc
      (((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPush c₀).obj Q₀)), hmap]
    rfl
  rw [h2, h1, ← Category.assoc, ← (DerivedCategory.singleFunctor (ShQ R) 0).map_comp,
    Preadditive.comp_neg, Iso.inv_hom_id_app, (DerivedCategory.singleFunctor (ShQ R) 0).map_neg,
    (DerivedCategory.singleFunctor (ShQ R) 0).map_id, Preadditive.neg_comp, id_comp]

/-! ### Part E: Derived base-change evaluation and final contradiction -/

def unShift1 {X : TopCat.{0}} {A B : DerivedCategory (ShQ X)} (h : A ⟶ B⟦(1 : ℤ)⟧) :
    A⟦(-1 : ℤ)⟧ ⟶ B :=
  h⟦(-1 : ℤ)⟧' ≫
    (shiftFunctorCompIsoId (DerivedCategory (ShQ X)) 1 (-1) (add_neg_cancel 1)).hom.app B

lemma unShift1_neg {X : TopCat.{0}} {A B : DerivedCategory (ShQ X)} (h : A ⟶ B⟦(1 : ℤ)⟧) :
    unShift1 (-h) = -unShift1 h := by
  dsimp only [unShift1]
  rw [Functor.map_neg, Preadditive.neg_comp]

lemma unShift1_add {X : TopCat.{0}} {A B : DerivedCategory (ShQ X)} (h₁ h₂ : A ⟶ B⟦(1 : ℤ)⟧) :
    unShift1 (h₁ + h₂) = unShift1 h₁ + unShift1 h₂ := by
  dsimp only [unShift1]
  rw [Functor.map_add, Preadditive.add_comp]

lemma unShift1_zero {X : TopCat.{0}} {A B : DerivedCategory (ShQ X)} :
    unShift1 (0 : A ⟶ B⟦(1 : ℤ)⟧) = 0 := by
  dsimp only [unShift1]
  rw [Functor.map_zero, zero_comp]

lemma unShift1_injective {X : TopCat.{0}} {A B : DerivedCategory (ShQ X)}
    {h₁ h₂ : A ⟶ B⟦(1 : ℤ)⟧} (heq : unShift1 h₁ = unShift1 h₂) : h₁ = h₂ := by
  dsimp only [unShift1] at heq
  rw [cancel_mono] at heq
  exact (shiftFunctor (DerivedCategory (ShQ X)) (-1 : ℤ)).map_injective heq

lemma unShift1_natural {X : TopCat.{0}} {A' A B B' : DerivedCategory (ShQ X)}
    (f : A' ⟶ A) (h : A ⟶ B⟦(1 : ℤ)⟧) (g : B ⟶ B') :
    f⟦(-1 : ℤ)⟧' ≫ unShift1 h ≫ g = unShift1 (f ≫ h ≫ g⟦(1 : ℤ)⟧') := by
  dsimp only [unShift1]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  have hnat := ((shiftFunctorCompIsoId (DerivedCategory (ShQ X)) 1 (-1)
    (add_neg_cancel 1)).hom.naturality g).symm
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  rw [Category.assoc, hnat, ← Category.assoc]

lemma commShift_unShift1 {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B : DerivedCategory (ShQ X)} (h : A ⟶ B⟦(1 : ℤ)⟧) :
    (F.mapDerivedCategory.commShiftIso (-1 : ℤ)).inv.app A ≫
      F.mapDerivedCategory.map (unShift1 h) =
      unShift1 (ShiftedHom.map h F.mapDerivedCategory) := by
  dsimp only [unShift1, ShiftedHom.map]
  rw [Functor.map_comp, ← Category.assoc, ← Functor.commShiftIso_inv_naturality,
    Category.assoc, Functor.map_shiftFunctorCompIsoId_hom_app,
    ← Category.assoc ((F.mapDerivedCategory.commShiftIso (-1 : ℤ)).inv.app _),
    Iso.inv_hom_id_app, id_comp, ← Category.assoc, ← Functor.map_comp]

lemma eq_of_derived_natTrans_ext {X Y : TopCat.{0}}
    {F₁ F₂ : DerivedCategory (ShQ X) ⥤ DerivedCategory (ShQ Y)}
    {τ₁ τ₂ : F₁ ⟶ F₂}
    (h : ∀ L : CochainComplex (ShQ X) ℤ,
      τ₁.app (DerivedCategory.Q.obj L) = τ₂.app (DerivedCategory.Q.obj L))
    (K : DerivedCategory (ShQ X)) :
    τ₁.app K = τ₂.app K := by
  have hτ : τ₁ = τ₂ :=
    Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso (ShQ X) (.up ℤ)) h
  exact congrArg (fun τ => τ.app K) hτ

def exactMapDNatTrans {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) :
    F.mapDerivedCategory ⟶ G.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
    (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.up ℤ)) DerivedCategory.Q)

def exactMapDCompLiftingIso {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅
      (F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) G.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ))
      DerivedCategory.Q

def exactMapDCompIso {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨exactMapDCompLiftingIso F G⟩
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (Iso.refl _)

def exactMapDIdIso (X : TopCat.{0}) :
    (𝟭 (ShQ X)).mapDerivedCategory ≅ 𝟭 (DerivedCategory (ShQ X)) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
    ((𝟭 (ShQ X)).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (𝟭 (ShQ X)).mapDerivedCategory (𝟭 (DerivedCategory (ShQ X)))
    (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso (ShQ X) (.up ℤ))
      DerivedCategory.Q ≪≫ (Functor.leftUnitor _))

lemma exactMapDNatTrans_app_Q {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (L : CochainComplex (ShQ X) ℤ) :
    (exactMapDNatTrans α).app (DerivedCategory.Q.obj L) =
      F.mapDerivedCategoryFactors.hom.app L ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L) ≫
        G.mapDerivedCategoryFactors.inv.app L :=
  Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ)) _ _ _ _ _ L

lemma exactMapDCompIso_hom_app_Q {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (L : CochainComplex (ShQ X) ℤ) :
    (exactMapDCompIso F G).hom.app (DerivedCategory.Q.obj L) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app L ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app L) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L) := by
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨exactMapDCompLiftingIso F G⟩
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ)) _ _ _ _ (𝟙 _)).app (DerivedCategory.Q.obj L) = _
  rw [Localization.liftNatTrans_app]
  dsimp only [Localization.Lifting.iso, exactMapDCompLiftingIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, Functor.associator_hom_app,
    Functor.associator_inv_app, NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  simp only [id_comp, comp_id, Category.assoc]

lemma exactMapDCompIso_inv_app_Q {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (L : CochainComplex (ShQ X) ℤ) :
    (exactMapDCompIso F G).inv.app (DerivedCategory.Q.obj L) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app L) ≫
        (F ⋙ G).mapDerivedCategoryFactors.inv.app L := by
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨exactMapDCompLiftingIso F G⟩
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ)) _ _ _ _ (𝟙 _)).app (DerivedCategory.Q.obj L) = _
  rw [Localization.liftNatTrans_app]
  dsimp only [Localization.Lifting.iso, exactMapDCompLiftingIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, Functor.associator_hom_app,
    Functor.associator_inv_app, NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  simp only [id_comp, Category.assoc]

lemma exactMapDIdIso_hom_app_Q (X : TopCat.{0}) (L : CochainComplex (ShQ X) ℤ) :
    (exactMapDIdIso X).hom.app (DerivedCategory.Q.obj L) =
      (𝟭 (ShQ X)).mapDerivedCategoryFactors.hom.app L ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexIdIso (ShQ X) (.up ℤ)).hom.app L) := by
  change (Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ShQ X) (.up ℤ)) _ _ _ _ _).app (DerivedCategory.Q.obj L) = _
  rw [Localization.liftNatTrans_app]
  simp only [Category.assoc, Iso.trans_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
  rfl

lemma exactMapDPlusNatTrans_id {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    exactMapDPlusNatTrans (𝟙 F) = 𝟙 (exactMapDPlus F) := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  change (exactMapDNatTrans (𝟙 F)).app K.obj = (NatTrans.id F.mapDerivedCategory).app K.obj
  apply eq_of_derived_natTrans_ext
  intro L
  simp [exactMapDNatTrans_app_Q]

lemma exactMapDPlusNatTrans_comp {X Y : TopCat.{0}} {F G H : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (α : F ⟶ G) (β : G ⟶ H) :
    exactMapDPlusNatTrans (α ≫ β) = exactMapDPlusNatTrans α ≫ exactMapDPlusNatTrans β := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  change (exactMapDNatTrans (α ≫ β)).app K.obj =
    (exactMapDNatTrans α ≫ exactMapDNatTrans β).app K.obj
  apply eq_of_derived_natTrans_ext
  intro L
  simp only [NatTrans.comp_app, exactMapDNatTrans_app_Q, Category.assoc,
    Iso.inv_hom_id_app_assoc, NatTrans.mapHomologicalComplex_comp]
  rw [DerivedCategory.Q.map_comp, Category.assoc]

lemma exactMapDPlusNatTrans_eq_natIso_inv {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) :
    exactMapDPlusNatTrans e.inv = (exactMapDPlusNatIso e).inv := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  rfl

lemma exactMapDPlusNatTrans_whiskerLeft {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) {G₁ G₂ : ShQ Y ⥤ ShQ Z}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
    (α : G₁ ⟶ G₂) :
    (exactMapDPlusCompIso F G₁).inv ≫ exactMapDPlusNatTrans (Functor.whiskerLeft F α) ≫
      (exactMapDPlusCompIso F G₂).hom =
      Functor.whiskerLeft (exactMapDPlus F) (exactMapDPlusNatTrans α) := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  change ((exactMapDCompIso F G₁).inv ≫ exactMapDNatTrans (Functor.whiskerLeft F α) ≫
      (exactMapDCompIso F G₂).hom).app K.obj =
    (Functor.whiskerLeft F.mapDerivedCategory (exactMapDNatTrans α)).app K.obj
  apply eq_of_derived_natTrans_ext
  intro L
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, exactMapDCompIso_inv_app_Q,
    exactMapDNatTrans_app_Q, exactMapDCompIso_hom_app_Q, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  have hmid :
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G₁)) (.up ℤ)).hom.app L) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (Functor.whiskerLeft F α) (.up ℤ)).app L) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G₂)) (.up ℤ)).inv.app L) =
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex α (.up ℤ)).app
            ((F.mapHomologicalComplex (.up ℤ)).obj L)) := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    ext n
    simp [Functor.mapHomologicalComplexCompIso, NatTrans.mapHomologicalComplex]
    exact (id_comp _).trans (comp_id _)
  have hmid_assoc : ∀ {W : DerivedCategory (ShQ Z)}
      (g : DerivedCategory.Q.obj
        ((F.mapHomologicalComplex (.up ℤ) ⋙ G₂.mapHomologicalComplex (.up ℤ)).obj L) ⟶ W),
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G₁)) (.up ℤ)).hom.app L) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (Functor.whiskerLeft F α) (.up ℤ)).app L) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G₂)) (.up ℤ)).inv.app L) ≫ g =
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex α (.up ℤ)).app
            ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫ g := by
    intro W g
    calc DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ ≫ g
        = (DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _) ≫ g := by
            simp only [Category.assoc]
      _ = DerivedCategory.Q.map _ ≫ g := congrArg (· ≫ g) hmid
  rw [hmid_assoc]
  have hnat := (exactMapDNatTrans α).naturality (F.mapDerivedCategoryFactors.hom.app L)
  have happ := exactMapDNatTrans_app_Q α ((F.mapHomologicalComplex (.up ℤ)).obj L)
  calc G₁.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
        G₁.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app
          ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
        G₂.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L)
      = G₁.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
          (G₁.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
            DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app
              ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
            G₂.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
          G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L) := by
          simp only [Category.assoc]
    _ = G₁.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
          (exactMapDNatTrans α).app
            (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
          G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L) :=
          congrArg (fun m => G₁.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
            m ≫ G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L)) happ.symm
    _ = (G₁.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
          (exactMapDNatTrans α).app
            (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L))) ≫
          G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L) :=
          (Category.assoc _ _ _).symm
    _ = ((exactMapDNatTrans α).app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) ≫
          G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L)) ≫
          G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L) :=
          congrArg (· ≫ G₂.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L)) hnat
    _ = (exactMapDNatTrans α).app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) := by
          rw [Category.assoc, ← G₂.mapDerivedCategory.map_comp, Iso.hom_inv_id_app]
          dsimp only [Functor.comp_obj]
          rw [G₂.mapDerivedCategory.map_id, comp_id]

lemma exactMapDPlusNatTrans_whiskerRight {X Y Z : TopCat.{0}}
    {F₁ F₂ : ShQ X ⥤ ShQ Y} (G : ShQ Y ⥤ ShQ Z)
    [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F₁ ⟶ F₂) :
    (exactMapDPlusCompIso F₁ G).inv ≫ exactMapDPlusNatTrans (Functor.whiskerRight α G) ≫
      (exactMapDPlusCompIso F₂ G).hom =
      Functor.whiskerRight (exactMapDPlusNatTrans α) (exactMapDPlus G) := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  change ((exactMapDCompIso F₁ G).inv ≫ exactMapDNatTrans (Functor.whiskerRight α G) ≫
      (exactMapDCompIso F₂ G).hom).app K.obj =
    (Functor.whiskerRight (exactMapDNatTrans α) G.mapDerivedCategory).app K.obj
  apply eq_of_derived_natTrans_ext
  intro L
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, exactMapDCompIso_inv_app_Q,
    exactMapDNatTrans_app_Q, exactMapDCompIso_hom_app_Q, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  have hmid :
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ G)) (.up ℤ)).hom.app L) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (Functor.whiskerRight α G) (.up ℤ)).app L) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₂ ⋙ G)) (.up ℤ)).inv.app L) =
        DerivedCategory.Q.map
          ((G.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L)) := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    ext n
    simp [Functor.mapHomologicalComplexCompIso, NatTrans.mapHomologicalComplex]
    exact (id_comp _).trans (comp_id _)
  have hmid_assoc : ∀ {W : DerivedCategory (ShQ Z)}
      (g : DerivedCategory.Q.obj
        ((F₂.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ)).obj L) ⟶ W),
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ G)) (.up ℤ)).hom.app L) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (Functor.whiskerRight α G) (.up ℤ)).app L) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₂ ⋙ G)) (.up ℤ)).inv.app L) ≫ g =
        DerivedCategory.Q.map
          ((G.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L)) ≫ g := by
    intro W g
    calc DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ ≫ g
        = (DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _) ≫ g := by
            simp only [Category.assoc]
      _ = DerivedCategory.Q.map _ ≫ g := congrArg (· ≫ g) hmid
  rw [hmid_assoc,
    ← Category.assoc (G.mapDerivedCategoryFactors.hom.app _),
    ← G.mapDerivedCategoryFactors_hom_naturality, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← G.mapDerivedCategory.map_comp, ← G.mapDerivedCategory.map_comp]

lemma exactMapDPlusCompIso_leftUnitor {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (exactMapDPlusCompIso (𝟭 (ShQ X)) F).inv ≫
      exactMapDPlusNatTrans (Functor.leftUnitor F).hom =
      Functor.whiskerRight (exactMapDPlusIdIso X).hom (exactMapDPlus F) ≫
        (Functor.leftUnitor (exactMapDPlus F)).hom := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  change ((exactMapDCompIso (𝟭 (ShQ X)) F).inv ≫
      exactMapDNatTrans (Functor.leftUnitor F).hom).app K.obj =
    (Functor.whiskerRight (exactMapDIdIso X).hom F.mapDerivedCategory ≫
      (Functor.leftUnitor F.mapDerivedCategory).hom).app K.obj
  apply eq_of_derived_natTrans_ext
  intro L
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    exactMapDCompIso_inv_app_Q, exactMapDNatTrans_app_Q, exactMapDIdIso_hom_app_Q,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  have hmid :
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (𝟭 (ShQ X) ⋙ F)) (.up ℤ)).hom.app L) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (Functor.leftUnitor F).hom (.up ℤ)).app L) =
        DerivedCategory.Q.map
          ((F.mapHomologicalComplex (.up ℤ)).map
            ((Functor.mapHomologicalComplexIdIso (ShQ X) (.up ℤ)).hom.app L)) := by
    rw [← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    ext n
    simp [Functor.mapHomologicalComplexCompIso, Functor.mapHomologicalComplexIdIso,
      NatTrans.mapHomologicalComplex, HomologicalComplex.Hom.isoOfComponents]
    exact (id_comp _).trans (F.map_id (L.X n)).symm
  rw [← Category.assoc (DerivedCategory.Q.map _), hmid,
    ← Category.assoc (F.mapDerivedCategoryFactors.hom.app _),
    ← F.mapDerivedCategoryFactors_hom_naturality, Category.assoc]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Iso.hom_inv_id_app]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ 𝟙 _) (F.mapDerivedCategory.map_comp _ _).symm)

lemma exactMapDPlusCompIso_rightUnitor {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (exactMapDPlusCompIso F (𝟭 (ShQ Y))).inv ≫
      exactMapDPlusNatTrans (Functor.rightUnitor F).hom =
      Functor.whiskerLeft (exactMapDPlus F) (exactMapDPlusIdIso Y).hom ≫
        (Functor.rightUnitor (exactMapDPlus F)).hom := by
  ext K : 2
  apply DerivedCategory.Plus.ι.map_injective
  change ((exactMapDCompIso F (𝟭 (ShQ Y))).inv ≫
      exactMapDNatTrans (Functor.rightUnitor F).hom).app K.obj =
    (Functor.whiskerLeft F.mapDerivedCategory (exactMapDIdIso Y).hom ≫
      (Functor.rightUnitor F.mapDerivedCategory).hom).app K.obj
  apply eq_of_derived_natTrans_ext
  intro L
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    exactMapDCompIso_inv_app_Q, exactMapDNatTrans_app_Q, Category.assoc, Iso.inv_hom_id_app_assoc]
  have hmid :
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ 𝟭 (ShQ Y))) (.up ℤ)).hom.app L) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (Functor.rightUnitor F).hom (.up ℤ)).app L) =
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexIdIso (ShQ Y) (.up ℤ)).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj L)) := by
    rw [← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    ext n
    simp [Functor.mapHomologicalComplexCompIso, Functor.mapHomologicalComplexIdIso,
      NatTrans.mapHomologicalComplex, HomologicalComplex.Hom.isoOfComponents]
    exact id_comp _
  rw [← Category.assoc (DerivedCategory.Q.map _), hmid,
    ← Category.assoc ((𝟭 (ShQ Y)).mapDerivedCategoryFactors.hom.app _)]
  have hid := exactMapDIdIso_hom_app_Q Y ((F.mapHomologicalComplex (.up ℤ)).obj L)
  have hnat := (exactMapDIdIso Y).hom.naturality (F.mapDerivedCategoryFactors.hom.app L)
  dsimp only [Functor.id_map] at hnat
  calc (𝟭 (ShQ Y)).mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
        ((𝟭 (ShQ Y)).mapDerivedCategoryFactors.hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexIdIso (ShQ Y) (.up ℤ)).hom.app
              ((F.mapHomologicalComplex (.up ℤ)).obj L))) ≫
        F.mapDerivedCategoryFactors.inv.app L
      = (𝟭 (ShQ Y)).mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
          (exactMapDIdIso Y).hom.app
            (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
          F.mapDerivedCategoryFactors.inv.app L := by
          exact congrArg (fun m =>
            (𝟭 (ShQ Y)).mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
              m ≫ F.mapDerivedCategoryFactors.inv.app L) hid.symm
    _ = ((𝟭 (ShQ Y)).mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app L) ≫
          (exactMapDIdIso Y).hom.app
            (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L))) ≫
          F.mapDerivedCategoryFactors.inv.app L := (Category.assoc _ _ _).symm
    _ = ((exactMapDIdIso Y).hom.app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) ≫
          F.mapDerivedCategoryFactors.hom.app L) ≫
          F.mapDerivedCategoryFactors.inv.app L :=
          congrArg (· ≫ F.mapDerivedCategoryFactors.inv.app L) hnat
    _ = (exactMapDIdIso Y).hom.app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) ≫
          𝟙 (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) := by
          rw [Category.assoc, Iso.hom_inv_id_app]; rfl

lemma exactMapDPlusCompIso_leftUnitor_inv {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    exactMapDPlusNatTrans (Functor.leftUnitor F).inv ≫
      (exactMapDPlusCompIso (𝟭 (ShQ X)) F).hom =
      (Functor.leftUnitor (exactMapDPlus F)).inv ≫
        Functor.whiskerRight (exactMapDPlusIdIso X).inv (exactMapDPlus F) := by
  have heq := exactMapDPlusCompIso_leftUnitor F
  rw [← cancel_epi (Functor.whiskerRight (exactMapDPlusIdIso X).hom (exactMapDPlus F) ≫
      (Functor.leftUnitor (exactMapDPlus F)).hom)]
  have hRHS : (Functor.whiskerRight (exactMapDPlusIdIso X).hom (exactMapDPlus F) ≫
      (Functor.leftUnitor (exactMapDPlus F)).hom) ≫
      ((Functor.leftUnitor (exactMapDPlus F)).inv ≫
        Functor.whiskerRight (exactMapDPlusIdIso X).inv (exactMapDPlus F)) = 𝟙 _ := by
    ext K : 2; simp
  rw [hRHS, ← heq, Category.assoc, ← Category.assoc (exactMapDPlusNatTrans _),
    ← exactMapDPlusNatTrans_comp, Iso.hom_inv_id, exactMapDPlusNatTrans_id, id_comp,
    Iso.inv_hom_id]

lemma exactMapDPlusCompIso_rightUnitor_inv {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    exactMapDPlusNatTrans (Functor.rightUnitor F).inv ≫
      (exactMapDPlusCompIso F (𝟭 (ShQ Y))).hom =
      (Functor.rightUnitor (exactMapDPlus F)).inv ≫
        Functor.whiskerLeft (exactMapDPlus F) (exactMapDPlusIdIso Y).inv := by
  have heq := exactMapDPlusCompIso_rightUnitor F
  rw [← cancel_epi (Functor.whiskerLeft (exactMapDPlus F) (exactMapDPlusIdIso Y).hom ≫
      (Functor.rightUnitor (exactMapDPlus F)).hom)]
  have hRHS : (Functor.whiskerLeft (exactMapDPlus F) (exactMapDPlusIdIso Y).hom ≫
      (Functor.rightUnitor (exactMapDPlus F)).hom) ≫
      ((Functor.rightUnitor (exactMapDPlus F)).inv ≫
        Functor.whiskerLeft (exactMapDPlus F) (exactMapDPlusIdIso Y).inv) = 𝟙 _ := by
    ext K : 2; simp
  rw [hRHS, ← heq, Category.assoc, ← Category.assoc (exactMapDPlusNatTrans _),
    ← exactMapDPlusNatTrans_comp, Iso.hom_inv_id, exactMapDPlusNatTrans_id, id_comp,
    Iso.inv_hom_id]

def pullDIdIso (X : TopCat.{0}) : pullD (𝟙 X) ≅ 𝟭 (DPlus X) :=
  exactMapDPlusNatIso (shPullIdIso X) ≪≫ exactMapDPlusIdIso X

def c0d0DIso : pushD c₀ ⋙ pushD d₀ ≅ pushD c₀ :=
  (exactMapDPlusCompIso (shPush c₀) (shPush d₀)).symm ≪≫ exactMapDPlusNatIso c0d0Iso

def pullDD0IsoPush : pullD d₀ ≅ pushD d₀ :=
  exactMapDPlusNatIso shPullD0IsoPush

lemma pbcD_id_vert_eq {X Y : TopCat.{0}} (u : X ⟶ Y) (hsq : u ≫ 𝟙 Y = 𝟙 X ≫ u) :
    pbcD hsq =
      Functor.whiskerRight (pushDIdIso Y).hom (pullD u) ≫
        (Functor.leftUnitor (pullD u)).hom ≫
        (Functor.rightUnitor (pullD u)).inv ≫
        Functor.whiskerLeft (pullD u) (pushDIdIso X).inv := by
  dsimp only [pbcD, pullD, pushD, pushDIdIso]
  rw [shPBC_id_vert_eq u hsq, exactMapDPlusNatTrans_comp, exactMapDPlusNatTrans_comp,
    exactMapDPlusNatTrans_comp]
  have h1 := exactMapDPlusNatTrans_whiskerRight (shPull u) (shPushIdIso Y).hom
  have h2 := exactMapDPlusCompIso_leftUnitor (shPull u)
  have h3 := exactMapDPlusCompIso_rightUnitor_inv (shPull u)
  have h4 := exactMapDPlusNatTrans_whiskerLeft (shPull u) (shPushIdIso X).inv
  have hins1 : exactMapDPlusNatTrans (Functor.leftUnitor (shPull u)).hom =
      (exactMapDPlusCompIso (𝟭 (ShQ Y)) (shPull u)).hom ≫
        Functor.whiskerRight (exactMapDPlusIdIso Y).hom (exactMapDPlus (shPull u)) ≫
        (Functor.leftUnitor (exactMapDPlus (shPull u))).hom := by
    rw [← h2, ← Category.assoc, Iso.hom_inv_id, id_comp]
  have hins2 : exactMapDPlusNatTrans (Functor.rightUnitor (shPull u)).inv =
      (Functor.rightUnitor (exactMapDPlus (shPull u))).inv ≫
        Functor.whiskerLeft (exactMapDPlus (shPull u)) (exactMapDPlusIdIso X).inv ≫
        (exactMapDPlusCompIso (shPull u) (𝟭 (ShQ X))).inv := by
    rw [← Category.assoc, ← h3, Category.assoc, Iso.hom_inv_id, comp_id]
  rw [hins1, hins2]
  simp only [← Category.assoc]
  rw [Category.assoc (exactMapDPlusCompIso (shPush (𝟙 Y)) (shPull u)).inv, h1]
  simp only [Category.assoc]
  rw [← Category.assoc (exactMapDPlusCompIso (shPull u) (𝟭 (ShQ X))).inv,
    Category.assoc (exactMapDPlusCompIso (shPull u) (𝟭 (ShQ X))).inv, h4,
    exactMapDPlusNatTrans_eq_natIso_hom, exactMapDPlusNatTrans_eq_natIso_inv]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp, Category.assoc]

lemma baseChange_homEquiv_symm {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z}
    {w : Y ⟶ W} {r : Z ⟶ W}
    [PreservesFiniteColimits (shPush v)] [PreservesFiniteColimits (shPush w)]
    (hsq : u ≫ w = v ≫ r) [IsIso (pbcD hsq)]
    {v_shriek : DPlus Z ⥤ DPlus X} {w_shriek : DPlus W ⥤ DPlus Y}
    (adj_v : pushD v ⊣ v_shriek) (adj_w : pushD w ⊣ w_shriek) (K : DPlus W) :
    (adj_v.homEquiv ((pullD u).obj (w_shriek.obj K)) ((pullD r).obj K)).symm
      ((baseChange hsq adj_v adj_w).app K) =
      (inv (pbcD hsq)).app (w_shriek.obj K) ≫ (pullD r).map (adj_w.counit.app K) := by
  have happ : (baseChange hsq adj_v adj_w).app K =
      adj_v.homEquiv ((pullD u).obj (w_shriek.obj K)) ((pullD r).obj K)
        ((inv (pbcD hsq)).app (w_shriek.obj K) ≫ (pullD r).map (adj_w.counit.app K)) := by
    rw [Adjunction.homEquiv_unit]
    dsimp only [baseChange, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_inv_app,
      Functor.leftUnitor_hom_app, Functor.comp_obj, Functor.id_obj]
    simp only [id_comp, comp_id]
  rw [happ]
  exact (adj_v.homEquiv _ _).symm_apply_apply _

lemma adjIdD_counit_app (X : TopCat.{0}) (K : DPlus X) :
    (adjIdD X).counit.app K = (pushDIdIso X).hom.app K := by
  dsimp only [adjIdD, Adjunction.ofNatIsoLeft, Adjunction.id, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_inv]
  exact comp_id _

lemma adjIdD_homEquiv_symm (X : TopCat.{0}) {A B : DPlus X} (g : A ⟶ B) :
    ((adjIdD X).homEquiv A B).symm g = (pushD (𝟙 X)).map g ≫ (pushDIdIso X).hom.app B := by
  rw [Adjunction.homEquiv_counit, adjIdD_counit_app]

lemma baseChange_id_vert {X Y : TopCat.{0}} (u : X ⟶ Y) (hsq : u ≫ 𝟙 Y = 𝟙 X ≫ u)
    [IsIso (pbcD hsq)] (K : DPlus Y) :
    (baseChange hsq (adjIdD X) (adjIdD Y)).app K = 𝟙 ((pullD u).obj K) := by
  apply ((adjIdD X).homEquiv ((pullD u).obj K) ((pullD u).obj K)).symm.injective
  have hbs := baseChange_homEquiv_symm hsq (adjIdD X) (adjIdD Y) K
  dsimp only [Functor.id_obj] at hbs
  rw [hbs, adjIdD_homEquiv_symm, (pushD (𝟙 X)).map_id, id_comp, adjIdD_counit_app]
  have hpbc : (pbcD hsq).app K =
      (pullD u).map ((pushDIdIso Y).hom.app K) ≫ (pushDIdIso X).inv.app ((pullD u).obj K) := by
    rw [pbcD_id_vert_eq u hsq]
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.comp_obj, Functor.id_obj]
    rw [id_comp, id_comp]
  have hinv : (inv (pbcD hsq)).app K =
      (pushDIdIso X).hom.app ((pullD u).obj K) ≫ (pullD u).map ((pushDIdIso Y).inv.app K) := by
    rw [← cancel_mono ((pbcD hsq).app K), ← NatTrans.comp_app, IsIso.inv_hom_id,
      NatTrans.id_app, hpbc, Category.assoc, ← Category.assoc ((pullD u).map _),
      ← (pullD u).map_comp, Iso.inv_hom_id_app]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [(pullD u).map_id, id_comp, Iso.hom_inv_id_app]
  rw [hinv, Category.assoc, ← (pullD u).map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [(pullD u).map_id, comp_id]

lemma pbcD_ABFG_eq :
    pbcD isPullback_ABFG.w =
      Functor.whiskerLeft (pushD (c₀ ≫ 𝟙 R)) (pullDIdIso R).hom ≫
        (Functor.rightUnitor (pushD (c₀ ≫ 𝟙 R))).hom ≫
        (Functor.leftUnitor (pushD (c₀ ≫ 𝟙 R))).inv ≫
        Functor.whiskerRight (pullDIdIso Pt).inv (pushD (c₀ ≫ 𝟙 R)) := by
  dsimp only [pbcD, pullD, pushD, pullDIdIso]
  rw [shPBC_ABFG_eq, exactMapDPlusNatTrans_comp, exactMapDPlusNatTrans_comp,
    exactMapDPlusNatTrans_comp]
  have h1 := exactMapDPlusNatTrans_whiskerLeft (shPush (c₀ ≫ 𝟙 R)) (shPullIdIso R).hom
  have h2 := exactMapDPlusCompIso_rightUnitor (shPush (c₀ ≫ 𝟙 R))
  have h3 := exactMapDPlusCompIso_leftUnitor_inv (shPush (c₀ ≫ 𝟙 R))
  have h4 := exactMapDPlusNatTrans_whiskerRight (shPush (c₀ ≫ 𝟙 R)) (shPullIdIso Pt).inv
  have hins1 : exactMapDPlusNatTrans (Functor.rightUnitor (shPush (c₀ ≫ 𝟙 R))).hom =
      (exactMapDPlusCompIso (shPush (c₀ ≫ 𝟙 R)) (𝟭 (ShQ R))).hom ≫
        Functor.whiskerLeft (exactMapDPlus (shPush (c₀ ≫ 𝟙 R))) (exactMapDPlusIdIso R).hom ≫
        (Functor.rightUnitor (exactMapDPlus (shPush (c₀ ≫ 𝟙 R)))).hom := by
    rw [← h2, ← Category.assoc, Iso.hom_inv_id, id_comp]
  have hins2 : exactMapDPlusNatTrans (Functor.leftUnitor (shPush (c₀ ≫ 𝟙 R))).inv =
      (Functor.leftUnitor (exactMapDPlus (shPush (c₀ ≫ 𝟙 R)))).inv ≫
        Functor.whiskerRight (exactMapDPlusIdIso Pt).inv (exactMapDPlus (shPush (c₀ ≫ 𝟙 R))) ≫
        (exactMapDPlusCompIso (𝟭 (ShQ Pt)) (shPush (c₀ ≫ 𝟙 R))).inv := by
    rw [← Category.assoc, ← h3, Category.assoc, Iso.hom_inv_id]
    exact (comp_id _).symm
  rw [hins1, hins2]
  simp only [← Category.assoc]
  rw [Category.assoc (exactMapDPlusCompIso (shPush (c₀ ≫ 𝟙 R)) (shPull (𝟙 R))).inv, h1]
  simp only [Category.assoc]
  rw [← Category.assoc (exactMapDPlusCompIso (𝟭 (ShQ Pt)) (shPush (c₀ ≫ 𝟙 R))).inv,
    Category.assoc (exactMapDPlusCompIso (𝟭 (ShQ Pt)) (shPush (c₀ ≫ 𝟙 R))).inv, h4,
    exactMapDPlusNatTrans_eq_natIso_hom, exactMapDPlusNatTrans_eq_natIso_inv]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.whiskerLeft_comp,
    Functor.whiskerRight_comp, Category.assoc]

lemma pbcD_ABCD_eq :
    pbcD isPullback_ABCD.w =
      Functor.whiskerLeft (pushD c₀) pullDD0IsoPush.hom ≫
        c0d0DIso.hom ≫ (Functor.leftUnitor (pushD c₀)).inv ≫
        Functor.whiskerRight (pullDIdIso Pt).inv (pushD c₀) := by
  dsimp only [pbcD, pullD, pushD, pullDD0IsoPush, c0d0DIso, pullDIdIso]
  rw [shPBC_ABCD_eq, exactMapDPlusNatTrans_comp, exactMapDPlusNatTrans_comp,
    exactMapDPlusNatTrans_comp]
  have h1 := exactMapDPlusNatTrans_whiskerLeft (shPush c₀) shPullD0IsoPush.hom
  have h3 := exactMapDPlusCompIso_leftUnitor_inv (shPush c₀)
  have h4 := exactMapDPlusNatTrans_whiskerRight (shPush c₀) (shPullIdIso Pt).inv
  have hins1 : exactMapDPlusNatTrans c0d0Iso.hom =
      (exactMapDPlusCompIso (shPush c₀) (shPush d₀)).hom ≫
        ((exactMapDPlusCompIso (shPush c₀) (shPush d₀)).symm ≪≫
          exactMapDPlusNatIso c0d0Iso).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, Iso.hom_inv_id, id_comp, exactMapDPlusNatTrans_eq_natIso_hom]
  have hins2 : exactMapDPlusNatTrans (Functor.leftUnitor (shPush c₀)).inv =
      (Functor.leftUnitor (exactMapDPlus (shPush c₀))).inv ≫
        Functor.whiskerRight (exactMapDPlusIdIso Pt).inv (exactMapDPlus (shPush c₀)) ≫
        (exactMapDPlusCompIso (𝟭 (ShQ Pt)) (shPush c₀)).inv := by
    rw [← Category.assoc, ← h3, Category.assoc, Iso.hom_inv_id, comp_id]
  rw [hins1, hins2]
  simp only [← Category.assoc]
  rw [Category.assoc (exactMapDPlusCompIso (shPush c₀) (shPull d₀)).inv, h1]
  simp only [Category.assoc]
  rw [← Category.assoc (exactMapDPlusCompIso (𝟭 (ShQ Pt)) (shPush c₀)).inv,
    Category.assoc (exactMapDPlusCompIso (𝟭 (ShQ Pt)) (shPush c₀)).inv, h4,
    exactMapDPlusNatTrans_eq_natIso_hom, exactMapDPlusNatTrans_eq_natIso_inv]
  simp only [Iso.trans_inv, Functor.whiskerRight_comp]

lemma shPullCompIso_id_e₀ :
    (shPullCompIso (𝟙 R) e₀).hom ≫ Functor.whiskerLeft (shPull e₀) (shPullIdIso R).hom =
      (Functor.rightUnitor (shPull e₀)).inv := by
  ext F : 2
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app]
  apply ((shAdj (𝟙 R ≫ e₀)).homEquiv F ((shPull e₀).obj F)).injective
  rw [Adjunction.homEquiv_unit, (shPush (𝟙 R ≫ e₀)).map_comp, ← Category.assoc]
  have hcomp : (shAdj (𝟙 R ≫ e₀)).unit.app F ≫
      (shPush (𝟙 R ≫ e₀)).map ((shPullCompIso (𝟙 R) e₀).hom.app F) =
      (shAdj e₀).unit.app F ≫ (shPush e₀).map ((shAdj (𝟙 R)).unit.app ((shPull e₀).obj F)) := by
    have h := Adjunction.unit_leftAdjointUniq_hom (shAdj (𝟙 R ≫ e₀)) ((shAdj e₀).comp (shAdj (𝟙 R)))
    exact congrArg (fun τ => τ.app F) h
  rw [hcomp]
  change ((shAdj e₀).unit.app F ≫ (shPush e₀).map ((shAdj (𝟙 R)).unit.app ((shPull e₀).obj F))) ≫
      (shPush e₀).map ((shPush (𝟙 R)).map ((shPullIdIso R).hom.app ((shPull e₀).obj F))) =
    (shAdj e₀).unit.app F ≫ (shPush e₀).map (𝟙 ((shPull e₀).obj F))
  rw [Category.assoc, ← (shPush e₀).map_comp, shPullIdIso_unit, (shPush e₀).map_id]
  apply shHom_ext
  intro U x
  rfl

lemma pullDCompIso_id_e₀_app (K : DPlus Pt) :
    (pullDCompIso (𝟙 R) e₀).hom.app K ≫ (pullDIdIso R).hom.app ((pullD e₀).obj K) =
      𝟙 ((pullD e₀).obj K) := by
  have h : (pullDCompIso (𝟙 R) e₀).hom ≫ Functor.whiskerLeft (pullD e₀) (pullDIdIso R).hom =
      (Functor.rightUnitor (pullD e₀)).inv := by
    dsimp only [pullDCompIso, pullDIdIso, pullD, Iso.trans_hom]
    rw [Functor.whiskerLeft_comp, ← exactMapDPlusNatTrans_eq_natIso_hom,
      ← exactMapDPlusNatTrans_eq_natIso_hom]
    have h1 := exactMapDPlusNatTrans_whiskerLeft (shPull e₀) (shPullIdIso R).hom
    have h2 := exactMapDPlusCompIso_rightUnitor_inv (shPull e₀)
    rw [Category.assoc, ← Category.assoc (exactMapDPlusCompIso (shPull e₀) (shPull (𝟙 R))).hom,
      ← h1, ← Category.assoc, ← Category.assoc,
      Category.assoc (exactMapDPlusNatTrans (shPullCompIso (𝟙 R) e₀).hom), Iso.hom_inv_id_assoc,
      ← Category.assoc (exactMapDPlusNatTrans (shPullCompIso (𝟙 R) e₀).hom),
      ← exactMapDPlusNatTrans_comp, shPullCompIso_id_e₀, Category.assoc,
      ← Category.assoc (exactMapDPlusNatTrans _), h2, Category.assoc,
      ← Functor.whiskerLeft_comp, Iso.inv_hom_id, Functor.whiskerLeft_id', comp_id]
  exact congrArg (fun τ => τ.app K) h

abbrev K_D : DPlus Pt := (DerivedCategory.Plus.singleFunctor (ShQ Pt) 0).obj Q₀

abbrev Y_D : DPlus R := (pullD e₀).obj K_D

def X_Q : DPlus Pt :=
  ⟨((DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀)⟦(-1 : ℤ)⟧,
    (DerivedCategory.TStructure.t (C := ShQ Pt)).plus.le_shift (-1 : ℤ) _ K_D.property⟩

lemma morph2_eval (ξ' : (pushD c₀).obj X_Q ⟶ Y_D) :
    let ϕ : X_Q ⟶ (pullD (𝟙 Pt)).obj (c0ShriekD.obj Y_D) :=
      adjC0D.homEquiv X_Q Y_D ξ' ≫ (pullDIdIso Pt).inv.app (c0ShriekD.obj Y_D)
    (adjC0D.homEquiv X_Q ((pullD (𝟙 R)).obj Y_D)).symm
      (ϕ ≫ morph2 isPullback_DEGH.w isPullback_ABFG.w adjC0D adjC0D (adjIdD R) (adjIdD R)
        (adjIdD Pt) K_D) ≫
      (pullDIdIso R).hom.app Y_D = ξ' := by
  intro ϕ
  have hm2 : morph2 isPullback_DEGH.w isPullback_ABFG.w adjC0D adjC0D (adjIdD R) (adjIdD R)
      (adjIdD Pt) K_D =
      (baseChange isPullback_ABFG.w (adjComp adjC0D (adjIdD R))
        (adjComp adjC0D (adjIdD R))).app Y_D := by
    dsimp only [morph2, Functor.comp_obj, Functor.id_obj]
    rw [baseChange_id_vert e₀ isPullback_DEGH.w K_D, c0ShriekD.map_id, (pullD (𝟙 Pt)).map_id,
      id_comp]
  rw [hm2]
  let ePush : pushD (c₀ ≫ 𝟙 R) ≅ pushD c₀ :=
    pushDCompIso c₀ (𝟙 R) ≪≫ Functor.isoWhiskerLeft (pushD c₀) (pushDIdIso R) ≪≫
      Functor.rightUnitor (pushD c₀)
  have hcounit : ∀ Z : DPlus R,
      (adjComp adjC0D (adjIdD R)).counit.app Z =
        ePush.hom.app (c0ShriekD.obj Z) ≫ adjC0D.counit.app Z := by
    intro Z
    dsimp only [adjComp, ePush]
    rw [Adjunction.ofNatIsoLeft_counit]
    dsimp only [Iso.trans_hom, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.id_obj, Functor.comp_obj]
    have hcid : (pushDIdIso R).hom.app ((pushD c₀).obj (c0ShriekD.obj Z)) ≫
        𝟙 ((pushD c₀).obj (c0ShriekD.obj Z)) =
        (pushDIdIso R).hom.app ((pushD c₀).obj (c0ShriekD.obj Z)) := comp_id _
    rw [Adjunction.comp_counit_app, adjIdD_counit_app, hcid, Category.assoc]
    congr 1
    exact (pushDIdIso R).hom.naturality (adjC0D.counit.app Z)
  have hsymm : ∀ {A : DPlus Pt} {Z : DPlus R} (g : A ⟶ c0ShriekD.obj Z),
      ((adjComp adjC0D (adjIdD R)).homEquiv A Z).symm g =
        ePush.hom.app A ≫ (adjC0D.homEquiv A Z).symm g := by
    intro A Z g
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hcounit, ← Category.assoc,
      ePush.hom.naturality g, Category.assoc]
  have hpbc_inv : (inv (pbcD isPullback_ABFG.w)).app (c0ShriekD.obj Y_D) =
      (pushD (c₀ ≫ 𝟙 R)).map ((pullDIdIso Pt).hom.app (c0ShriekD.obj Y_D)) ≫
        (pullDIdIso R).inv.app ((pushD (c₀ ≫ 𝟙 R)).obj (c0ShriekD.obj Y_D)) := by
    rw [← cancel_mono ((pbcD isPullback_ABFG.w).app (c0ShriekD.obj Y_D)), ← NatTrans.comp_app,
      IsIso.inv_hom_id, NatTrans.id_app, pbcD_ABFG_eq]
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.comp_obj, Functor.id_obj]
    rw [id_comp, Category.assoc, ← Category.assoc ((pullDIdIso R).inv.app _),
      Iso.inv_hom_id_app, id_comp, id_comp, ← (pushD (c₀ ≫ 𝟙 R)).map_comp, Iso.hom_inv_id_app,
      (pushD (c₀ ≫ 𝟙 R)).map_id]
  have hbc : (adjC0D.homEquiv ((pullD (𝟙 Pt)).obj (c0ShriekD.obj Y_D))
      ((pullD (𝟙 R)).obj Y_D)).symm
      ((baseChange isPullback_ABFG.w (adjComp adjC0D (adjIdD R))
        (adjComp adjC0D (adjIdD R))).app Y_D) ≫ (pullDIdIso R).hom.app Y_D =
      (pushD c₀).map ((pullDIdIso Pt).hom.app (c0ShriekD.obj Y_D)) ≫ adjC0D.counit.app Y_D := by
    rw [← cancel_epi (ePush.hom.app ((pullD (𝟙 Pt)).obj (c0ShriekD.obj Y_D))),
      ← Category.assoc, ← hsymm, baseChange_homEquiv_symm, hpbc_inv, Category.assoc, Category.assoc]
    have hnatR := (pullDIdIso R).hom.naturality ((adjComp adjC0D (adjIdD R)).counit.app Y_D)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hnatR
    have hne := ePush.hom.naturality ((pullDIdIso Pt).hom.app (c0ShriekD.obj Y_D))
    dsimp only [Functor.id_obj] at hne
    rw [hnatR, ← Category.assoc ((pullDIdIso R).inv.app _), Iso.inv_hom_id_app, id_comp,
      hcounit, ← Category.assoc, hne, Category.assoc]
  rw [adjC0D.homEquiv_naturality_left_symm, Category.assoc, hbc]
  dsimp only [ϕ]
  rw [(pushD c₀).map_comp, Category.assoc,
    ← Category.assoc ((pushD c₀).map ((pullDIdIso Pt).inv.app (c0ShriekD.obj Y_D))),
    ← (pushD c₀).map_comp, Iso.inv_hom_id_app, (pushD c₀).map_id, id_comp]
  exact (adjC0D.homEquiv_counit X_Q Y_D ((adjC0D.homEquiv X_Q Y_D) ξ')).symm.trans
    ((adjC0D.homEquiv X_Q Y_D).symm_apply_apply ξ')

lemma morph1_eval (ξ' : (pushD c₀).obj X_Q ⟶ Y_D) :
    let ϕ : X_Q ⟶ (pullD (𝟙 Pt)).obj (c0ShriekD.obj Y_D) :=
      adjC0D.homEquiv X_Q Y_D ξ' ≫ (pullDIdIso Pt).inv.app (c0ShriekD.obj Y_D)
    (adjC0D.homEquiv X_Q ((pullD (𝟙 R)).obj Y_D)).symm
      (ϕ ≫ morph1 isPullback_ABCD.w isPullback_CEFH.w adjC0D adjC0D (adjIdD R) (adjIdD Pt) K_D) ≫
      (pullDIdIso R).hom.app Y_D =
      c0d0DIso.inv.app X_Q ≫ (pushD d₀).map ξ' ≫ pullDD0IsoPush.inv.app Y_D ≫
        (pullDCompIso d₀ e₀).inv.app K_D := by
  intro ϕ
  have hm1 : morph1 isPullback_ABCD.w isPullback_CEFH.w adjC0D adjC0D (adjIdD R) (adjIdD Pt) K_D =
      (baseChange isPullback_ABCD.w adjC0D adjC0D).app Y_D ≫
        c0ShriekD.map ((pullDCompIso d₀ e₀).inv.app K_D ≫ (pullDCompIso (𝟙 R) e₀).hom.app K_D) := by
    dsimp only [morph1, Functor.id_obj, Functor.id_map, Functor.comp_obj]
    have hcefh : (baseChange isPullback_CEFH.w (adjIdD R) (adjIdD Pt)).app K_D =
        𝟙 ((pullD (𝟙 R ≫ e₀)).obj K_D) :=
      baseChange_id_vert (𝟙 R ≫ e₀) isPullback_CEFH.w K_D
    have hid : c0ShriekD.map (𝟙 ((pullD (𝟙 R ≫ e₀)).obj K_D)) =
        𝟙 (c0ShriekD.obj ((pullD (𝟙 R ≫ e₀)).obj K_D)) :=
      c0ShriekD.map_id _
    rw [hcefh, hid, id_comp (c0ShriekD.map ((pullDCompIso (𝟙 R) e₀).hom.app K_D)),
      c0ShriekD.map_comp]
  rw [hm1, ← Category.assoc ϕ, adjC0D.homEquiv_naturality_right_symm,
    adjC0D.homEquiv_naturality_left_symm, baseChange_homEquiv_symm]
  have hpbc_inv : (inv (pbcD isPullback_ABCD.w)).app (c0ShriekD.obj Y_D) =
      (pushD c₀).map ((pullDIdIso Pt).hom.app (c0ShriekD.obj Y_D)) ≫
        c0d0DIso.inv.app (c0ShriekD.obj Y_D) ≫
        pullDD0IsoPush.inv.app ((pushD c₀).obj (c0ShriekD.obj Y_D)) := by
    rw [← cancel_mono ((pbcD isPullback_ABCD.w).app (c0ShriekD.obj Y_D)), ← NatTrans.comp_app,
      IsIso.inv_hom_id, NatTrans.id_app, pbcD_ABCD_eq]
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.leftUnitor_inv_app]
    rw [id_comp, Category.assoc, Category.assoc,
      ← Category.assoc (pullDD0IsoPush.inv.app _), Iso.inv_hom_id_app, id_comp,
      ← Category.assoc (c0d0DIso.inv.app _), Iso.inv_hom_id_app, id_comp,
      ← (pushD c₀).map_comp, Iso.hom_inv_id_app, (pushD c₀).map_id]
    rfl
  rw [hpbc_inv]
  dsimp only [ϕ]
  rw [(pushD c₀).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((pushD c₀).map ((pullDIdIso Pt).inv.app _)), ← (pushD c₀).map_comp,
    Iso.inv_hom_id_app, (pushD c₀).map_id, id_comp]
  have hcomp_id : (pullDCompIso d₀ e₀).inv.app K_D ≫ (pullDCompIso (𝟙 R) e₀).hom.app K_D ≫
      (pullDIdIso R).hom.app Y_D = (pullDCompIso d₀ e₀).inv.app K_D := by
    rw [pullDCompIso_id_e₀_app K_D]
    exact comp_id _
  rw [hcomp_id]
  have hnatP := pullDD0IsoPush.inv.naturality (adjC0D.counit.app Y_D)
  dsimp only [Functor.comp_obj] at hnatP
  rw [← Category.assoc (pullDD0IsoPush.inv.app _), ← hnatP]
  have hnatC := c0d0DIso.inv.naturality (adjC0D.homEquiv X_Q Y_D ξ')
  dsimp only [Functor.comp_map] at hnatC
  rw [← Category.assoc ((pushD c₀).map _), hnatC, Category.assoc, Category.assoc,
    ← Category.assoc ((pushD d₀).map _), ← (pushD d₀).map_comp]
  have heq_xi : (pushD c₀).map ((adjC0D.homEquiv X_Q Y_D) ξ') ≫ adjC0D.counit.app Y_D = ξ' :=
    (adjC0D.homEquiv_counit X_Q Y_D ((adjC0D.homEquiv X_Q Y_D) ξ')).symm.trans
      ((adjC0D.homEquiv X_Q Y_D).symm_apply_apply ξ')
  rw [heq_xi]
  rfl

lemma mapDerivedCategory_commShiftIso_hom_app_Q {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (a : ℤ) (L : CochainComplex (ShQ X) ℤ) :
    (F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) =
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        DerivedCategory.Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
  have hcomm := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom a L
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Category.assoc] at hcomm
  have hL : F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app L) =
      𝟙 (F.mapDerivedCategory.obj ((DerivedCategory.Q.obj L)⟦a⟧)) := by
    rw [← F.mapDerivedCategory.map_comp, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    exact F.mapDerivedCategory.map_id _
  have hR : (F.mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
      (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧' =
      𝟙 ((F.mapDerivedCategory.obj (DerivedCategory.Q.obj L))⟦a⟧) := by
    rw [← (shiftFunctor (DerivedCategory (ShQ Y)) a).map_comp, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    exact (shiftFunctor (DerivedCategory (ShQ Y)) a).map_id _
  calc (F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L)
      = (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
          F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app L)) ≫
          (F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) ≫
          ((F.mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
          (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧') := by
          rw [hL, hR]
          exact ((id_comp _).trans (comp_id _)).symm
    _ = F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
          (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app L) ≫
            (F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) ≫
            (F.mapDerivedCategoryFactors.hom.app L)⟦a⟧') ≫
          (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
          simp only [Category.assoc]
    _ = F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
          (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
            DerivedCategory.Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
            (DerivedCategory.Q.commShiftIso a).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
          (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
          rw [hcomm.symm]
    _ = _ := by simp only [Category.assoc]

lemma exactMapDNatTrans_commShift_app_Q {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (a : ℤ) (L : CochainComplex (ShQ X) ℤ) :
    (exactMapDNatTrans α).app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
      (G.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) =
    (F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) ≫
      ((exactMapDNatTrans α).app (DerivedCategory.Q.obj L))⟦a⟧' := by
  have hnat := (exactMapDNatTrans α).naturality ((DerivedCategory.Q.commShiftIso a).inv.app L)
  dsimp only [Functor.comp_obj] at hnat
  have hQmid :
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app (L⟦a⟧)) ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) =
      DerivedCategory.Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
        DerivedCategory.Q.map
          (((NatTrans.mapHomologicalComplex α (.up ℤ)).app L)⟦a⟧') := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    ext i
    simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, NatTrans.mapHomologicalComplex]
    exact (comp_id _).trans (id_comp _).symm
  have hLHS :
      (exactMapDNatTrans α).app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
        (G.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) =
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app (L⟦a⟧)) ≫
          DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
        (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
    rw [mapDerivedCategory_commShiftIso_hom_app_Q G a L]
    calc (exactMapDNatTrans α).app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
          G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
          G.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
          DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
          (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
          (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧'
        = ((exactMapDNatTrans α).app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
            G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L)) ≫
            G.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
            DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
            (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
            (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
            simp only [Category.assoc]
      _ = (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
            (exactMapDNatTrans α).app (DerivedCategory.Q.obj (L⟦a⟧))) ≫
            G.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
            DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
            (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
            (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' :=
            congrArg (· ≫ _) hnat.symm
      _ = _ := by
            rw [exactMapDNatTrans_app_Q α (L⟦a⟧)]
            simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hRHS :
      (F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) ≫
        ((exactMapDNatTrans α).app (DerivedCategory.Q.obj L))⟦a⟧' =
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        (DerivedCategory.Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
          DerivedCategory.Q.map
            (((NatTrans.mapHomologicalComplex α (.up ℤ)).app L)⟦a⟧')) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
        (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
    have hsh_cancel :
        (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧' ≫
          (F.mapDerivedCategoryFactors.hom.app L)⟦a⟧' =
        𝟙 ((DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L))⟦a⟧) := by
      rw [← (shiftFunctor (DerivedCategory (ShQ Y)) a).map_comp, Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj]
      exact (shiftFunctor (DerivedCategory (ShQ Y)) a).map_id _
    have hQnat := (DerivedCategory.Q.commShiftIso a).hom.naturality
      ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L)
    dsimp only [Functor.comp_map] at hQnat
    have hsh_alpha :
        ((exactMapDNatTrans α).app (DerivedCategory.Q.obj L))⟦a⟧' =
        (F.mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
          (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L))⟦a⟧' ≫
          (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' := by
      rw [exactMapDNatTrans_app_Q α L,
        (shiftFunctor (DerivedCategory (ShQ Y)) a).map_comp,
        (shiftFunctor (DerivedCategory (ShQ Y)) a).map_comp]
    have h1 := congrArg₂ (· ≫ ·) (mapDerivedCategory_commShiftIso_hom_app_Q F a L) hsh_alpha
    refine h1.trans ?_
    simp only [Category.assoc]
    have h2 :
        (F.mapDerivedCategoryFactors.inv.app L)⟦a⟧' ≫
          (F.mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
          (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L))⟦a⟧' ≫
          (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' =
        (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L))⟦a⟧' ≫
          (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsh_cancel)).trans (id_comp _)
    refine (congrArg (fun m =>
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        DerivedCategory.Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫ m)
      h2).trans ?_
    have h3 :
        (DerivedCategory.Q.commShiftIso a).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
          (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app L))⟦a⟧' ≫
          (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' =
        DerivedCategory.Q.map (((NatTrans.mapHomologicalComplex α (.up ℤ)).app L)⟦a⟧') ≫
          (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
          (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧' :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hQnat.symm)).trans (Category.assoc _ _ _)
    exact congrArg (fun m =>
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        DerivedCategory.Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫ m)
      h3
  exact hLHS.trans ((congrArg (fun m =>
    F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      F.mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫ m ≫
      (DerivedCategory.Q.commShiftIso a).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj L) ≫
      (G.mapDerivedCategoryFactors.inv.app L)⟦a⟧') hQmid).trans hRHS.symm)

lemma exactMapDNatTrans_commShift {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (a : ℤ) (K : DerivedCategory (ShQ X)) :
    (exactMapDNatTrans α).app (K⟦a⟧) ≫ (G.mapDerivedCategory.commShiftIso a).hom.app K =
      (F.mapDerivedCategory.commShiftIso a).hom.app K ≫ ((exactMapDNatTrans α).app K)⟦a⟧' := by
  let τ₁ : shiftFunctor _ a ⋙ F.mapDerivedCategory ⟶ G.mapDerivedCategory ⋙ shiftFunctor _ a :=
    Functor.whiskerLeft (shiftFunctor _ a) (exactMapDNatTrans α) ≫
      (G.mapDerivedCategory.commShiftIso a).hom
  let τ₂ : shiftFunctor _ a ⋙ F.mapDerivedCategory ⟶ G.mapDerivedCategory ⋙ shiftFunctor _ a :=
    (F.mapDerivedCategory.commShiftIso a).hom ≫
      Functor.whiskerRight (exactMapDNatTrans α) (shiftFunctor _ a)
  change τ₁.app K = τ₂.app K
  apply eq_of_derived_natTrans_ext
  intro L
  exact exactMapDNatTrans_commShift_app_Q α a L

lemma exactMapDCompIso_commShift_LHS {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : ℤ) (L : CochainComplex (ShQ X) ℤ) :
    let FL := (F.mapHomologicalComplex (.up ℤ)).obj L
    let GFL := (G.mapHomologicalComplex (.up ℤ)).obj FL
    let cIso (M : CochainComplex (ShQ X) ℤ) :=
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).app M
    (exactMapDCompIso F G).hom.app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
      G.mapDerivedCategory.map
        ((F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L)) ≫
      (G.mapDerivedCategory.commShiftIso a).hom.app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) =
    (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
      (DerivedCategory.Q.map (cIso (L⟦a⟧)).inv ≫
        DerivedCategory.Q.map
          ((G.mapHomologicalComplex (.up ℤ)).map
            (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app FL)) ≫
      (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
      (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' := by
  intro FL GFL cIso
  have hnatC :=
    (exactMapDCompIso F G).hom.naturality ((DerivedCategory.Q.commShiftIso a).inv.app L)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatC
  have hnatGsh := (G.mapDerivedCategory.commShiftIso a).hom.naturality
    (F.mapDerivedCategoryFactors.inv.app L)
  dsimp only [Functor.comp_map] at hnatGsh
  have hG_F_comm :
      G.mapDerivedCategory.map
        ((F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L)) =
      G.mapDerivedCategory.map
        (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app FL) ≫
        G.mapDerivedCategory.map ((F.mapDerivedCategoryFactors.inv.app L)⟦a⟧') := by
    rw [mapDerivedCategory_commShiftIso_hom_app_Q F a L]
    simp only [G.mapDerivedCategory.map_comp]
    rfl
  have hstep1 :
      (exactMapDCompIso F G).hom.app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategory.map
          ((DerivedCategory.Q.commShiftIso a).inv.app L)) =
      (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        DerivedCategory.Q.map (cIso (L⟦a⟧)).inv ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app (L⟦a⟧)) :=
    hnatC.symm.trans (congrArg (_ ≫ ·) (exactMapDCompIso_hom_app_Q F G (L⟦a⟧)))
  have hG_inv_hom :
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) =
      𝟙 (G.mapDerivedCategory.obj (DerivedCategory.Q.obj
        ((F.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧)))) := by
    rw [← G.mapDerivedCategory.map_comp, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    exact G.mapDerivedCategory.map_id _
  have hG_Qinv_hom :
      G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app FL) ≫
        G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app FL) =
      𝟙 (G.mapDerivedCategory.obj (DerivedCategory.Q.obj (FL⟦a⟧))) := by
    rw [← G.mapDerivedCategory.map_comp, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    exact G.mapDerivedCategory.map_id _
  have htail :
      G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app FL) ≫
        G.mapDerivedCategory.map ((F.mapDerivedCategoryFactors.inv.app L)⟦a⟧') ≫
        (G.mapDerivedCategory.commShiftIso a).hom.app
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) =
      G.mapDerivedCategoryFactors.hom.app (FL⟦a⟧) ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app FL) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' := by
    have h1 := congrArg
      (G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app FL) ≫ ·)
      hnatGsh
    refine h1.trans ?_
    have h2 := congrArg (fun m =>
      G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app FL) ≫
        m ≫ (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧')
      (mapDerivedCategory_commShiftIso_hom_app_Q G a FL)
    refine h2.trans ?_
    simp only [Category.assoc]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hG_Qinv_hom)).trans (id_comp _)
  have hmidG :
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        G.mapDerivedCategoryFactors.hom.app (FL⟦a⟧) =
      DerivedCategory.Q.map
        ((G.mapHomologicalComplex (.up ℤ)).map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) := by
    have hcancel :
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app (L⟦a⟧)) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
          G.mapDerivedCategory.map (DerivedCategory.Q.map
            (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
          G.mapDerivedCategoryFactors.hom.app (FL⟦a⟧) =
        G.mapDerivedCategory.map (DerivedCategory.Q.map
            (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
          G.mapDerivedCategoryFactors.hom.app (FL⟦a⟧) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hG_inv_hom)).trans (id_comp _)
    have hnatG := G.mapDerivedCategoryFactors_hom_naturality
      (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)
    refine (congrArg (_ ≫ ·) (hcancel.trans hnatG)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Iso.inv_hom_id_app G.mapDerivedCategoryFactors
        ((F.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧))))).trans (id_comp _)
  have hstart :
      (exactMapDCompIso F G).hom.app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
        G.mapDerivedCategory.map
          ((F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L)) ≫
        (G.mapDerivedCategory.commShiftIso a).hom.app
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) =
      ((exactMapDCompIso F G).hom.app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
          G.mapDerivedCategory.map
            (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L))) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        (G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).hom.app FL) ≫
          G.mapDerivedCategory.map ((F.mapDerivedCategoryFactors.inv.app L)⟦a⟧') ≫
          (G.mapDerivedCategory.commShiftIso a).hom.app
            (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L))) := by
    rw [hG_F_comm]
    simp only [Category.assoc]
  refine hstart.trans ?_
  refine (congrArg₂ (fun u v => u ≫
    G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
    G.mapDerivedCategory.map (DerivedCategory.Q.map
      (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫ v) hstep1 htail).trans ?_
  have hgroup :
      ((F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
          (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
          DerivedCategory.Q.map (cIso (L⟦a⟧)).inv ≫
          G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧)) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app (L⟦a⟧))) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
        G.mapDerivedCategory.map (DerivedCategory.Q.map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        (G.mapDerivedCategoryFactors.hom.app (FL⟦a⟧) ≫
          DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app FL) ≫
          (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
          (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
          (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧') =
      (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        DerivedCategory.Q.map (cIso (L⟦a⟧)).inv ≫
        (G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj (L⟦a⟧)) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app (L⟦a⟧)) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app (L⟦a⟧)) ≫
          G.mapDerivedCategory.map (DerivedCategory.Q.map
            (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
          G.mapDerivedCategoryFactors.hom.app (FL⟦a⟧)) ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app FL) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' := by
    simp only [Category.assoc]
  refine hgroup.trans ?_
  refine (congrArg (fun m =>
    (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
      DerivedCategory.Q.map (cIso (L⟦a⟧)).inv ≫ m ≫
      DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app FL) ≫
      (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
      (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧') hmidG).trans ?_
  simp only [Category.assoc]

lemma exactMapDCompIso_commShift_RHS {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : ℤ) (L : CochainComplex (ShQ X) ℤ) :
    let FL := (F.mapHomologicalComplex (.up ℤ)).obj L
    let GFL := (G.mapHomologicalComplex (.up ℤ)).obj FL
    let cIso (M : CochainComplex (ShQ X) ℤ) :=
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).app M
    ((F ⋙ G).mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) ≫
      ((exactMapDCompIso F G).hom.app (DerivedCategory.Q.obj L))⟦a⟧' =
    (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
      (DerivedCategory.Q.map
          ((((F ⋙ G).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
        DerivedCategory.Q.map ((cIso L).inv⟦a⟧')) ≫
      (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
      (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' := by
  intro FL GFL cIso
  let FGL := ((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj L
  have hsh_cancel :
      ((F ⋙ G).mapDerivedCategoryFactors.inv.app L)⟦a⟧' ≫
        ((F ⋙ G).mapDerivedCategoryFactors.hom.app L)⟦a⟧' =
      𝟙 ((DerivedCategory.Q.obj FGL)⟦a⟧) := by
    rw [← (shiftFunctor (DerivedCategory (ShQ Z)) a).map_comp, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    exact (shiftFunctor (DerivedCategory (ShQ Z)) a).map_id _
  have hQnat := (DerivedCategory.Q.commShiftIso a).hom.naturality (cIso L).inv
  dsimp only [Functor.comp_map] at hQnat
  have hsh_comp :
      ((exactMapDCompIso F G).hom.app (DerivedCategory.Q.obj L))⟦a⟧' =
      ((F ⋙ G).mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
        (DerivedCategory.Q.map (cIso L).inv)⟦a⟧' ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' :=
    (congrArg (shiftFunctor (DerivedCategory (ShQ Z)) a).map
      (exactMapDCompIso_hom_app_Q F G L)).trans
      (((shiftFunctor (DerivedCategory (ShQ Z)) a).map_comp _ _).trans
        (congrArg (_ ≫ ·)
          (((shiftFunctor (DerivedCategory (ShQ Z)) a).map_comp _ _).trans
            (congrArg (_ ≫ ·) ((shiftFunctor (DerivedCategory (ShQ Z)) a).map_comp _ _)))))
  refine (congrArg₂ (· ≫ ·)
    (mapDerivedCategory_commShiftIso_hom_app_Q (F ⋙ G) a L) hsh_comp).trans ?_
  have hassoc :
      ((F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
          (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
          DerivedCategory.Q.map
            ((((F ⋙ G).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
          (DerivedCategory.Q.commShiftIso a).hom.app FGL ≫
          ((F ⋙ G).mapDerivedCategoryFactors.inv.app L)⟦a⟧') ≫
        (((F ⋙ G).mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
          (DerivedCategory.Q.map (cIso L).inv)⟦a⟧' ≫
          (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
          (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧') =
      (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
        (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
        DerivedCategory.Q.map
          ((((F ⋙ G).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso a).hom.app FGL ≫
        ((F ⋙ G).mapDerivedCategoryFactors.inv.app L)⟦a⟧' ≫
        ((F ⋙ G).mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
        (DerivedCategory.Q.map (cIso L).inv)⟦a⟧' ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' := by
    simp only [Category.assoc]
  refine hassoc.trans ?_
  have h2 :
      ((F ⋙ G).mapDerivedCategoryFactors.inv.app L)⟦a⟧' ≫
        ((F ⋙ G).mapDerivedCategoryFactors.hom.app L)⟦a⟧' ≫
        (DerivedCategory.Q.map (cIso L).inv)⟦a⟧' ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' =
      (DerivedCategory.Q.map (cIso L).inv)⟦a⟧' ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsh_cancel)).trans (id_comp _)
  refine (congrArg (fun m =>
    (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
      DerivedCategory.Q.map
        ((((F ⋙ G).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
      (DerivedCategory.Q.commShiftIso a).hom.app FGL ≫ m) h2).trans ?_
  have h3 :
      (DerivedCategory.Q.commShiftIso a).hom.app FGL ≫
        (DerivedCategory.Q.map (cIso L).inv)⟦a⟧' ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' =
      DerivedCategory.Q.map ((cIso L).inv⟦a⟧') ≫
        (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
        (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧' :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hQnat.symm)).trans (Category.assoc _ _ _)
  refine (congrArg (fun m =>
    (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫
      DerivedCategory.Q.map
        ((((F ⋙ G).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫ m) h3).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

lemma exactMapDCompIso_commShift_app_Q {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : ℤ) (L : CochainComplex (ShQ X) ℤ) :
    (exactMapDCompIso F G).hom.app ((DerivedCategory.Q.obj L)⟦a⟧) ≫
      G.mapDerivedCategory.map
        ((F.mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L)) ≫
      (G.mapDerivedCategory.commShiftIso a).hom.app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) =
    ((F ⋙ G).mapDerivedCategory.commShiftIso a).hom.app (DerivedCategory.Q.obj L) ≫
      ((exactMapDCompIso F G).hom.app (DerivedCategory.Q.obj L))⟦a⟧' := by
  let FL := (F.mapHomologicalComplex (.up ℤ)).obj L
  let GFL := (G.mapHomologicalComplex (.up ℤ)).obj FL
  let cIso (M : CochainComplex (ShQ X) ℤ) :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).app M
  have hQmid :
      DerivedCategory.Q.map (cIso (L⟦a⟧)).inv ≫
        DerivedCategory.Q.map
          ((G.mapHomologicalComplex (.up ℤ)).map
            (((F.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)) ≫
        DerivedCategory.Q.map (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app FL) =
      DerivedCategory.Q.map ((((F ⋙ G).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) ≫
        DerivedCategory.Q.map ((cIso L).inv⟦a⟧') := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
      ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    ext i
    simp [cIso, FL, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      Functor.mapHomologicalComplexCompIso]
    exact ((id_comp _).trans ((id_comp _).trans (G.map_id _))).trans (id_comp _).symm
  exact (exactMapDCompIso_commShift_LHS F G a L).trans ((congrArg (fun m =>
    (F ⋙ G).mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app L) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app (L⟦a⟧) ≫ m ≫
      (DerivedCategory.Q.commShiftIso a).hom.app GFL ≫
      (G.mapDerivedCategoryFactors.inv.app FL)⟦a⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app L))⟦a⟧') hQmid).trans
    (exactMapDCompIso_commShift_RHS F G a L).symm)

lemma exactMapDCompIso_commShift {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : ℤ) (K : DerivedCategory (ShQ X)) :
    (exactMapDCompIso F G).hom.app (K⟦a⟧) ≫
      G.mapDerivedCategory.map ((F.mapDerivedCategory.commShiftIso a).hom.app K) ≫
      (G.mapDerivedCategory.commShiftIso a).hom.app (F.mapDerivedCategory.obj K) =
      ((F ⋙ G).mapDerivedCategory.commShiftIso a).hom.app K ≫
        ((exactMapDCompIso F G).hom.app K)⟦a⟧' := by
  let τ₁ : shiftFunctor _ a ⋙ (F ⋙ G).mapDerivedCategory ⟶
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) ⋙ shiftFunctor _ a :=
    Functor.whiskerLeft (shiftFunctor _ a) (exactMapDCompIso F G).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (F.mapDerivedCategory.commShiftIso a).hom G.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapDerivedCategory (G.mapDerivedCategory.commShiftIso a).hom
  let τ₂ : shiftFunctor _ a ⋙ (F ⋙ G).mapDerivedCategory ⟶
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) ⋙ shiftFunctor _ a :=
    ((F ⋙ G).mapDerivedCategory.commShiftIso a).hom ≫
      Functor.whiskerRight (exactMapDCompIso F G).hom (shiftFunctor _ a)
  have hτ : τ₁.app K = τ₂.app K := by
    apply eq_of_derived_natTrans_ext
    intro L
    dsimp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj]
    rw [id_comp, id_comp]
    exact exactMapDCompIso_commShift_app_Q F G a L
  dsimp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj] at hτ
  simpa only [id_comp, Category.assoc] using hτ

lemma exactMapDNatTrans_single {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (A : ShQ X) :
    (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
      (exactMapDNatTrans α).app ((DerivedCategory.singleFunctor (ShQ X) 0).obj A) ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app A =
      (DerivedCategory.singleFunctor (ShQ Y) 0).map (α.app A) := by
  let C0 : CochainComplex (ShQ X) ℤ := (HomologicalComplex.single (ShQ X) (.up ℤ) 0).obj A
  let m1 : (CochainComplex.singleFunctor (ShQ Y) 0).obj (F.obj A) ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj C0 :=
    (F.mapCochainComplexSingleFunctor 0).inv.app A
  let m2 : (F.mapHomologicalComplex (.up ℤ)).obj C0 ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj C0 :=
    (NatTrans.mapHomologicalComplex α (.up ℤ)).app C0
  let m3 : (G.mapHomologicalComplex (.up ℤ)).obj C0 ⟶
      (CochainComplex.singleFunctor (ShQ Y) 0).obj (G.obj A) :=
    (G.mapCochainComplexSingleFunctor 0).hom.app A
  have happ := exactMapDNatTrans_app_Q α C0
  have h1 : (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
      F.mapDerivedCategoryFactors.hom.app C0 = DerivedCategory.Q.map m1 :=
    F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app A
  have h2 : G.mapDerivedCategoryFactors.inv.app C0 ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app A = DerivedCategory.Q.map m3 :=
    G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app A
  have hL : (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
      (exactMapDNatTrans α).app ((DerivedCategory.singleFunctor (ShQ X) 0).obj A) ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app A =
      DerivedCategory.Q.map (m1 ≫ m2 ≫ m3) := by
    have hs1 : (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
        (exactMapDNatTrans α).app (DerivedCategory.Q.obj C0) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app A =
        (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
          (F.mapDerivedCategoryFactors.hom.app C0 ≫
            DerivedCategory.Q.map m2 ≫
            G.mapDerivedCategoryFactors.inv.app C0) ≫
          (G.mapDerivedCategorySingleFunctor 0).hom.app A :=
      congrArg (fun m => (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
        m ≫ (G.mapDerivedCategorySingleFunctor 0).hom.app A) happ
    have hs2 : (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
        (F.mapDerivedCategoryFactors.hom.app C0 ≫
          DerivedCategory.Q.map m2 ≫
          G.mapDerivedCategoryFactors.inv.app C0) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app A =
        ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
          F.mapDerivedCategoryFactors.hom.app C0) ≫
          DerivedCategory.Q.map m2 ≫
          (G.mapDerivedCategoryFactors.inv.app C0 ≫
            (G.mapDerivedCategorySingleFunctor 0).hom.app A) :=
      (congrArg ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
        (Category.assoc _ _ _).symm
    have hs3 : ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
        F.mapDerivedCategoryFactors.hom.app C0) ≫
        DerivedCategory.Q.map m2 ≫
        (G.mapDerivedCategoryFactors.inv.app C0 ≫
          (G.mapDerivedCategorySingleFunctor 0).hom.app A) =
        DerivedCategory.Q.map m1 ≫ DerivedCategory.Q.map m2 ≫ DerivedCategory.Q.map m3 :=
      congrArg₂ (fun u v => u ≫ DerivedCategory.Q.map m2 ≫ v) h1 h2
    have hs4 : DerivedCategory.Q.map m1 ≫ DerivedCategory.Q.map m2 ≫ DerivedCategory.Q.map m3 =
        DerivedCategory.Q.map (m1 ≫ m2 ≫ m3) :=
      ((DerivedCategory.Q.map_comp m1 (m2 ≫ m3)).trans
        (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp m2 m3))).symm
    exact hs1.trans (hs2.trans (hs3.trans hs4))
  refine hL.trans ?_
  change DerivedCategory.Q.map (m1 ≫ m2 ≫ m3) =
    DerivedCategory.Q.map ((HomologicalComplex.single (ShQ Y) (.up ℤ) 0).map (α.app A))
  apply congrArg DerivedCategory.Q.map
  ext i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  dsimp [m1, m2, m3, C0, Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex]
  split_ifs with hi
  · subst hi
    simp only [HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
      HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv]
    have heq : ∀ {B : ShQ X} {P Q : ShQ Y} (hB : B = A)
        (h1 : P = F.obj B) (h2 : G.obj B = Q) (h3 : P = F.obj A) (h4 : G.obj A = Q),
        eqToHom h1 ≫ α.app B ≫ eqToHom h2 = eqToHom h3 ≫ α.app A ≫ eqToHom h4 := by
      rintro B P Q rfl h1 h2 h3 h4; rfl
    have h0A : ((HomologicalComplex.single (ShQ X) (.up ℤ) 0).obj A).X 0 = A := by
      simp [HomologicalComplex.single]
    exact heq h0A _ _ _ _
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (F.obj A) i hi).eq_of_src _ _

lemma exactMapDCompIso_inv_single {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (A : ShQ X) :
    (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
      (exactMapDCompIso F G).inv.app ((DerivedCategory.singleFunctor (ShQ X) 0).obj A) ≫
      ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A =
      𝟙 ((DerivedCategory.singleFunctor (ShQ Z) 0).obj (G.obj (F.obj A))) := by
  let C0 : CochainComplex (ShQ X) ℤ := (HomologicalComplex.single (ShQ X) (.up ℤ) 0).obj A
  let C1 : CochainComplex (ShQ Y) ℤ := (HomologicalComplex.single (ShQ Y) (.up ℤ) 0).obj (F.obj A)
  let m1 : (CochainComplex.singleFunctor (ShQ Z) 0).obj (G.obj (F.obj A)) ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj C1 :=
    (G.mapCochainComplexSingleFunctor 0).inv.app (F.obj A)
  let m2 : (G.mapHomologicalComplex (.up ℤ)).obj C1 ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj C0) :=
    (G.mapHomologicalComplex (.up ℤ)).map ((F.mapCochainComplexSingleFunctor 0).inv.app A)
  let m3 : (G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj C0) ⟶
      ((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj C0 :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app C0
  let m4 : ((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj C0 ⟶
      (CochainComplex.singleFunctor (ShQ Z) 0).obj (G.obj (F.obj A)) :=
    ((F ⋙ G).mapCochainComplexSingleFunctor 0).hom.app A
  have happ := exactMapDCompIso_inv_app_Q F G C0
  have h1 : (F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
      F.mapDerivedCategoryFactors.hom.app C0 =
      DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app A) :=
    F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app A
  have h2 : (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
      G.mapDerivedCategoryFactors.hom.app C1 = DerivedCategory.Q.map m1 :=
    G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app (F.obj A)
  have h3 : (F ⋙ G).mapDerivedCategoryFactors.inv.app C0 ≫
      ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A = DerivedCategory.Q.map m4 :=
    (F ⋙ G).mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app A
  have hnat : G.mapDerivedCategory.map
        (DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app A)) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) =
      G.mapDerivedCategoryFactors.hom.app C1 ≫ DerivedCategory.Q.map m2 :=
    G.mapDerivedCategoryFactors_hom_naturality ((F.mapCochainComplexSingleFunctor 0).inv.app A)
  have hmidG :
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) =
      G.mapDerivedCategoryFactors.hom.app C1 ≫ DerivedCategory.Q.map m2 :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0))
        ((G.mapDerivedCategory.map_comp ((F.mapDerivedCategorySingleFunctor 0).inv.app A)
          (F.mapDerivedCategoryFactors.hom.app C0)).symm.trans
          (congrArg G.mapDerivedCategory.map h1)))).trans hnat
  have hL : (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
      (exactMapDCompIso F G).inv.app ((DerivedCategory.singleFunctor (ShQ X) 0).obj A) ≫
      ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A =
      DerivedCategory.Q.map (m1 ≫ m2 ≫ m3 ≫ m4) := by
    have hs1 : (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
        G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
        (exactMapDCompIso F G).inv.app (DerivedCategory.Q.obj C0) ≫
        ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A =
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
          (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
            G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) ≫
            DerivedCategory.Q.map m3 ≫
            (F ⋙ G).mapDerivedCategoryFactors.inv.app C0) ≫
          ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A :=
      congrArg (fun m =>
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
          m ≫ ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) happ
    have ha1 :
        (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
            G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) ≫
            DerivedCategory.Q.map m3 ≫
            (F ⋙ G).mapDerivedCategoryFactors.inv.app C0) ≫
          ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A =
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) ≫
          DerivedCategory.Q.map m3 ≫
          ((F ⋙ G).mapDerivedCategoryFactors.inv.app C0 ≫
            ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) :=
      (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    have ha2 :
        G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) ≫
          DerivedCategory.Q.map m3 ≫
          ((F ⋙ G).mapDerivedCategoryFactors.inv.app C0 ≫
            ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) =
        (G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0)) ≫
          DerivedCategory.Q.map m3 ≫
          ((F ⋙ G).mapDerivedCategoryFactors.inv.app C0 ≫
            ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) :=
      (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Category.assoc _ _ _)))
    have hs2 :
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
          (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
            G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0) ≫
            DerivedCategory.Q.map m3 ≫
            (F ⋙ G).mapDerivedCategoryFactors.inv.app C0) ≫
          ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A =
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          (G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
            G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
            G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0)) ≫
          DerivedCategory.Q.map m3 ≫
          ((F ⋙ G).mapDerivedCategoryFactors.inv.app C0 ≫
            ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) :=
      congrArg ((G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫ ·)
        ((congrArg (G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫ ·)
          ha1).trans ha2)
    have hs3 :
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          (G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
            G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C0) ≫
            G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj C0)) ≫
          DerivedCategory.Q.map m3 ≫
          ((F ⋙ G).mapDerivedCategoryFactors.inv.app C0 ≫
            ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) =
        ((G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          G.mapDerivedCategoryFactors.hom.app C1) ≫
          DerivedCategory.Q.map m2 ≫ DerivedCategory.Q.map m3 ≫ DerivedCategory.Q.map m4 :=
      (congrArg ((G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫ ·)
        (congrArg₂ (fun u v => u ≫ DerivedCategory.Q.map m3 ≫ v) hmidG h3)).trans
        ((congrArg ((G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫ ·)
          (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)
    have hs4 :
        ((G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj A) ≫
          G.mapDerivedCategoryFactors.hom.app C1) ≫
          DerivedCategory.Q.map m2 ≫ DerivedCategory.Q.map m3 ≫ DerivedCategory.Q.map m4 =
        DerivedCategory.Q.map m1 ≫ DerivedCategory.Q.map m2 ≫
          DerivedCategory.Q.map m3 ≫ DerivedCategory.Q.map m4 :=
      congrArg (· ≫ _) h2
    have hs5 :
        DerivedCategory.Q.map m1 ≫ DerivedCategory.Q.map m2 ≫
          DerivedCategory.Q.map m3 ≫ DerivedCategory.Q.map m4 =
        DerivedCategory.Q.map (m1 ≫ m2 ≫ m3 ≫ m4) :=
      ((DerivedCategory.Q.map_comp m1 (m2 ≫ m3 ≫ m4)).trans
        (congrArg (_ ≫ ·) ((DerivedCategory.Q.map_comp m2 (m3 ≫ m4)).trans
          (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp m3 m4))))).symm
    exact hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))
  have hcomp_id : m1 ≫ m2 ≫ m3 ≫ m4 =
      𝟙 ((CochainComplex.singleFunctor (ShQ Z) 0).obj (G.obj (F.obj A))) := by
    ext i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.id_f]
    dsimp [m1, m2, m3, m4, C0, C1, Functor.mapCochainComplexSingleFunctor,
      HomologicalComplex.singleMapHomologicalComplex, Functor.mapHomologicalComplexCompIso]
    split_ifs with hi
    · subst hi
      have heq : ∀ {P S : ShQ Z} {B₁ B₂ : ShQ Y}
          (p1 : P = G.obj B₁) (p2 : B₁ = B₂) (p3 : G.obj B₂ = S),
          eqToHom p1 ≫ G.map (eqToHom p2) ≫ 𝟙 (G.obj B₂) ≫ eqToHom p3 =
            eqToHom (p1.trans ((congrArg G.obj p2).trans p3)) := by
        rintro P S B₁ B₂ rfl rfl rfl
        simp only [eqToHom_refl, G.map_id, id_comp]
      have h0A : ((HomologicalComplex.single (ShQ X) (.up ℤ) 0).obj A).X 0 = A := by
        simp [HomologicalComplex.single]
      have h0FA :
          ((HomologicalComplex.single (ShQ Y) (.up ℤ) 0).obj (F.obj A)).X 0 = F.obj A := by
        simp [HomologicalComplex.single]
      have h0GFA :
          ((HomologicalComplex.single (ShQ Z) (.up ℤ) 0).obj (G.obj (F.obj A))).X 0 =
            G.obj (F.obj A) := by
        simp [HomologicalComplex.single]
      exact (heq (h0GFA.trans (congrArg G.obj h0FA.symm))
        (h0FA.trans (congrArg F.obj h0A.symm))
        ((congrArg G.obj (congrArg F.obj h0A)).trans h0GFA.symm)).trans (eqToHom_refl _ _)
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (G.obj (F.obj A)) i hi).eq_of_src _ _
  exact hL.trans ((congrArg DerivedCategory.Q.map hcomp_id).trans (DerivedCategory.Q.map_id _))

lemma exactMapDCompIso_hom_single {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (A : ShQ X) :
    (exactMapDCompIso F G).hom.app ((DerivedCategory.singleFunctor (ShQ X) 0).obj A) ≫
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).hom.app A) ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj A) =
    ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A := by
  let eC := (exactMapDCompIso F G).app ((DerivedCategory.singleFunctor (ShQ X) 0).obj A)
  let eF := G.mapDerivedCategory.mapIso ((F.mapDerivedCategorySingleFunctor 0).app A)
  let eG := (G.mapDerivedCategorySingleFunctor 0).app (F.obj A)
  let e1 := eC ≪≫ eF ≪≫ eG
  have hcomp : e1.inv ≫ ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A =
      𝟙 ((DerivedCategory.singleFunctor (ShQ Z) 0).obj (G.obj (F.obj A))) := by
    dsimp only [e1, eC, eF, eG, Iso.trans_inv, Functor.mapIso_inv]
    simp only [Category.assoc]
    exact exactMapDCompIso_inv_single F G A
  change e1.hom = ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A
  calc e1.hom = e1.hom ≫ 𝟙 _ := (comp_id _).symm
    _ = e1.hom ≫ (e1.inv ≫ ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A) :=
        congrArg (e1.hom ≫ ·) hcomp.symm
    _ = (e1.hom ≫ e1.inv) ≫ ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A :=
        (Category.assoc _ _ _).symm
    _ = 𝟙 _ ≫ ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A :=
        congrArg (· ≫ _) e1.hom_inv_id
    _ = ((F ⋙ G).mapDerivedCategorySingleFunctor 0).hom.app A := id_comp _

def ξ_D :
    (shPush c₀).mapDerivedCategory.obj
      (((DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀)⟦(-1 : ℤ)⟧) ⟶
    (shPull e₀).mapDerivedCategory.obj ((DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀) :=
  ((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
      ((DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀) ≫
    (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀)⟦(-1 : ℤ)⟧' ≫
    unShift1 hsesR.singleδ ≫
    (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.inv ≫
    ((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀

def ξ_DPlus : (pushD c₀).obj X_Q ⟶ Y_D := ObjectProperty.homMk ξ_D

lemma morph1_ξ_L_part :
    let S_Pt := (DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀
    ((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
      (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧)) ≫
      (shPush d₀).mapDerivedCategory.map
        (((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt ≫
          (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀)⟦(-1 : ℤ)⟧') =
      ((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt ≫
        (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀)⟦(-1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀))⟦(-1 : ℤ)⟧' ≫
        (((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app
          ((shPush c₀).obj Q₀))⟦(-1 : ℤ)⟧' ≫
        ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).inv.app
          ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPush c₀).obj Q₀)) := by
  intro S_Pt
  rw [← cancel_mono (((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
    ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPush c₀).obj Q₀)))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [comp_id, (shPush d₀).mapDerivedCategory.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality]
  have hcomp_sh := exactMapDCompIso_commShift (shPush c₀) (shPush d₀) (-1) S_Pt
  have hnat_sh := exactMapDNatTrans_commShift c0d0Iso.inv (-1) S_Pt
  have hshift_step :
      (exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
        (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧) ≫
        (shPush d₀).mapDerivedCategory.map
          (((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt) ≫
        ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
          ((shPush c₀).mapDerivedCategory.obj S_Pt) =
      ((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt ≫
        ((exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫
          (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt)⟦(-1 : ℤ)⟧' := by
    calc _ = (exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
            ((exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧) ≫
              (shPush d₀).mapDerivedCategory.map
                (((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt) ≫
              ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
                ((shPush c₀).mapDerivedCategory.obj S_Pt)) := rfl
      _ = ((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
            ((shPush c₀ ⋙ shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt) ≫
            ((exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt)⟦(-1 : ℤ)⟧' := by
            rw [hcomp_sh]; simp only [Category.assoc]
      _ = _ := by
            rw [hnat_sh, (shiftFunctor (DerivedCategory (ShQ R)) (-1 : ℤ)).map_comp, Category.assoc]
  have hLHS_rew :
      (exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
        (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧) ≫
        (shPush d₀).mapDerivedCategory.map
          (((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt) ≫
        ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
          ((shPush c₀).mapDerivedCategory.obj S_Pt) ≫
        (((shPush d₀).mapDerivedCategory.map
          (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀))⟦(-1 : ℤ)⟧') =
      ((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt ≫
        ((exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫
          (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt)⟦(-1 : ℤ)⟧' ≫
        (((shPush d₀).mapDerivedCategory.map
          (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀))⟦(-1 : ℤ)⟧') := by
    calc _ = ((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
              (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧) ≫
              (shPush d₀).mapDerivedCategory.map
                (((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt) ≫
              ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
                ((shPush c₀).mapDerivedCategory.obj S_Pt)) ≫
            (((shPush d₀).mapDerivedCategory.map
              (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀))⟦(-1 : ℤ)⟧') := by
            simp only [Category.assoc]
      _ = _ := by rw [hshift_step]; simp only [Category.assoc]
  rw [hLHS_rew]
  apply congrArg (((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt ≫ ·)
  rw [← (shiftFunctor (DerivedCategory (ShQ R)) (-1 : ℤ)).map_comp,
    ← (shiftFunctor (DerivedCategory (ShQ R)) (-1 : ℤ)).map_comp,
    ← (shiftFunctor (DerivedCategory (ShQ R)) (-1 : ℤ)).map_comp]
  apply congrArg (shiftFunctor (DerivedCategory (ShQ R)) (-1 : ℤ)).map
  have hsingle := exactMapDNatTrans_single c0d0Iso.inv Q₀
  have hcomp_hom := exactMapDCompIso_hom_single (shPush c₀) (shPush d₀) Q₀
  let eL := ((shPush c₀).mapDerivedCategorySingleFunctor 0).app Q₀
  let eR := ((shPush d₀).mapDerivedCategorySingleFunctor 0).app ((shPush c₀).obj Q₀)
  have hgoal_mul :
      eL.inv ≫
        ((exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫
          (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt) ≫
        (shPush d₀).mapDerivedCategory.map eL.hom ≫ eR.hom =
      eL.inv ≫ eL.hom ≫ (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
        eR.inv ≫ eR.hom := by
    have hL' :
        eL.inv ≫
          ((exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫
            (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt) ≫
          (shPush d₀).mapDerivedCategory.map eL.hom ≫ eR.hom =
        eL.inv ≫ (exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫
          ((exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt ≫
            (shPush d₀).mapDerivedCategory.map eL.hom ≫ eR.hom) := by
      simp only [Category.assoc]
    have hR' :
        eL.inv ≫ eL.hom ≫ (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
          eR.inv ≫ eR.hom =
        (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) := by
      have hr1 : eR.inv ≫ eR.hom = 𝟙 _ := eR.inv_hom_id
      have hl1 : eL.inv ≫ eL.hom = 𝟙 _ := eL.inv_hom_id
      calc _ = (eL.inv ≫ eL.hom) ≫
              (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
              (eR.inv ≫ eR.hom) := by simp only [Category.assoc]
        _ = 𝟙 _ ≫ (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫ 𝟙 _ :=
              congrArg₂ (fun u v => u ≫ _ ≫ v) hl1 hr1
        _ = (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) :=
              (id_comp _).trans (comp_id _)
    exact hL'.trans ((congrArg (fun m => eL.inv ≫ (exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫ m)
      hcomp_hom).trans (hsingle.trans hR'.symm))
  have h1 := (cancel_epi eL.inv).mp hgoal_mul
  have h2 :
      (((exactMapDNatTrans c0d0Iso.inv).app S_Pt ≫
          (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app S_Pt) ≫
        (shPush d₀).mapDerivedCategory.map eL.hom) ≫ eR.hom =
      (eL.hom ≫ (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫ eR.inv) ≫
        eR.hom := by
    simpa only [Category.assoc] using h1
  exact (cancel_mono eR.hom).mp h2

lemma morph1_ξ_R_part :
    let S_Pt := (DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀
    (shPush d₀).mapDerivedCategory.map
        ((DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.inv ≫
          ((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀) ≫
      (exactMapDNatTrans shPullD0IsoPush.inv).app ((shPull e₀).mapDerivedCategory.obj S_Pt) ≫
      (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
      (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt =
    ((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R ≫
      (DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R ≫
      (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.inv ≫
      ((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀ := by
  intro S_Pt
  rw [← cancel_epi (((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app C_R),
    ← cancel_mono (((shPull e₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀ ≫
      (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.hom)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ← (DerivedCategory.singleFunctor (ShQ R) 0).map_comp, Iso.inv_hom_id,
    (DerivedCategory.singleFunctor (ShQ R) 0).map_id, comp_id]
  rw [← swapC_R_compat, (DerivedCategory.singleFunctor (ShQ R) 0).map_comp,
    (DerivedCategory.singleFunctor (ShQ R) 0).map_comp,
    (DerivedCategory.singleFunctor (ShQ R) 0).map_comp,
    (shPush d₀).mapDerivedCategory.map_comp]
  simp only [Category.assoc]
  have hnat1 := ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.naturality pullE0Q0Iso.inv
  dsimp only [Functor.comp_map] at hnat1
  rw [← Category.assoc (((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app C_R),
    ← hnat1, Category.assoc]
  congr 1
  have hnat2 := (exactMapDNatTrans shPullD0IsoPush.inv).naturality
    (((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀)
  dsimp only [Functor.comp_obj] at hnat2
  have hsingle1 := exactMapDNatTrans_single shPullD0IsoPush.inv ((shPull e₀).obj Q₀)
  have hcomp := exactMapDCompIso_inv_single (shPull e₀) (shPull d₀) Q₀
  have hsingle2 := exactMapDNatTrans_single (shPullCompIso d₀ e₀).inv Q₀
  have hstep1 :
      ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPull e₀).obj Q₀) ≫
        (exactMapDNatTrans shPullD0IsoPush.inv).app
          ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPull e₀).obj Q₀)) =
      (DerivedCategory.singleFunctor (ShQ R) 0).map
          (shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀)) ≫
        ((shPull d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPull e₀).obj Q₀) := by
    rw [← cancel_mono
          (((shPull d₀).mapDerivedCategorySingleFunctor 0).hom.app ((shPull e₀).obj Q₀)),
      Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [comp_id]
    exact hsingle1
  have hstep2 :
      ((shPull d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPull e₀).obj Q₀) ≫
        (shPull d₀).mapDerivedCategory.map
          (((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀) ≫
        (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt =
      ((shPull e₀ ⋙ shPull d₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀ := by
    rw [← cancel_mono (((shPull e₀ ⋙ shPull d₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀),
      Iso.inv_hom_id_app]
    simp only [Category.assoc]
    exact hcomp
  calc ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPull e₀).obj Q₀) ≫
        (shPush d₀).mapDerivedCategory.map
          (((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀) ≫
        (exactMapDNatTrans shPullD0IsoPush.inv).app ((shPull e₀).mapDerivedCategory.obj S_Pt) ≫
        (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
        (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt ≫
        ((shPull e₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀ ≫
        (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.hom
      = (((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPull e₀).obj Q₀) ≫
          (exactMapDNatTrans shPullD0IsoPush.inv).app
            ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPull e₀).obj Q₀))) ≫
          (shPull d₀).mapDerivedCategory.map
            (((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀) ≫
          (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
          (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt ≫
          ((shPull e₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀ ≫
          (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.hom := by
          rw [← Category.assoc ((shPush d₀).mapDerivedCategory.map _), hnat2]
          simp only [Category.assoc]
    _ = (DerivedCategory.singleFunctor (ShQ R) 0).map
          (shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀)) ≫
          (((shPull d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPull e₀).obj Q₀) ≫
            (shPull d₀).mapDerivedCategory.map
              (((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀) ≫
            (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt) ≫
          (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt ≫
          ((shPull e₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀ ≫
          (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.hom := by
          rw [hstep1]; simp only [Category.assoc]
    _ = (DerivedCategory.singleFunctor (ShQ R) 0).map
          (shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀)) ≫
          (((shPull e₀ ⋙ shPull d₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀ ≫
            (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt ≫
            ((shPull e₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀) ≫
          (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.hom := by
          rw [hstep2]; simp only [Category.assoc]
    _ = _ :=
          congrArg (fun m =>
            (DerivedCategory.singleFunctor (ShQ R) 0).map
              (shPullD0IsoPush.inv.app ((shPull e₀).obj Q₀)) ≫
            m ≫
            (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.hom) hsingle2

lemma morph1_ξ_eq_neg :
    ((c0d0DIso.inv.app X_Q ≫ (pushD d₀).map ξ_DPlus ≫
      pullDD0IsoPush.inv.app Y_D ≫ (pullDCompIso d₀ e₀).inv.app K_D).hom) = -ξ_D := by
  let S_Pt := (DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀
  let isoL :=
    ((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app S_Pt ≫
      (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀)⟦(-1 : ℤ)⟧'
  let isoR :=
    (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.inv ≫
      ((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀
  have hξ_def : ξ_D = isoL ≫ unShift1 hsesR.singleδ ≫ isoR := by
    dsimp only [ξ_D, isoL, isoR, S_Pt]
    simp only [Category.assoc]
  have hmap_xi : (shPush d₀).mapDerivedCategory.map ξ_D =
      (shPush d₀).mapDerivedCategory.map isoL ≫
        (shPush d₀).mapDerivedCategory.map (unShift1 hsesR.singleδ) ≫
        (shPush d₀).mapDerivedCategory.map isoR := by
    rw [hξ_def]
    exact ((shPush d₀).mapDerivedCategory.map_comp isoL _).trans
      (congrArg (_ ≫ ·) ((shPush d₀).mapDerivedCategory.map_comp (unShift1 hsesR.singleδ) isoR))
  have hLpart :
      ((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
          (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧)) ≫
        (shPush d₀).mapDerivedCategory.map isoL =
      isoL ≫
        ((DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
          ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app
            ((shPush c₀).obj Q₀))⟦(-1 : ℤ)⟧' ≫
        ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).inv.app
          ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPush c₀).obj Q₀)) := by
    refine morph1_ξ_L_part.trans ?_
    dsimp only [isoL]
    rw [(shiftFunctor (DerivedCategory (ShQ R)) (-1 : ℤ)).map_comp]
    simp only [Category.assoc]
    rfl
  have hRpart :
      (shPush d₀).mapDerivedCategory.map isoR ≫
        (exactMapDNatTrans shPullD0IsoPush.inv).app ((shPull e₀).mapDerivedCategory.obj S_Pt) ≫
        (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
        (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt =
      ((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R ≫
        (DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R ≫ isoR := by
    refine morph1_ξ_R_part.trans ?_
    dsimp only [isoR]
  have hflip :
      (DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
        ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPush c₀).obj Q₀) ≫
        ShiftedHom.map hsesR.singleδ (shPush d₀).mapDerivedCategory ≫
        (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R ≫
          (DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R)⟦(1 : ℤ)⟧' = -hsesR.singleδ := by
    rw [(shiftFunctor (DerivedCategory (ShQ R)) (1 : ℤ)).map_comp,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    simpa only [Category.assoc] using singleδ_sign_flip
  have hmid_flip :
      ((DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
          ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app ((shPush c₀).obj Q₀))⟦(-1 : ℤ)⟧' ≫
        unShift1 (ShiftedHom.map hsesR.singleδ (shPush d₀).mapDerivedCategory) ≫
        (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R ≫
          (DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R) = -unShift1 hsesR.singleδ := by
    rw [unShift1_natural, Category.assoc, hflip, unShift1_neg]
  change ((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
      (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧)) ≫
      (shPush d₀).mapDerivedCategory.map ξ_D ≫
      (exactMapDNatTrans shPullD0IsoPush.inv).app
        ((shPull e₀).mapDerivedCategory.obj S_Pt) ≫
      ((exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
        (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt) = -ξ_D
  calc ((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
          (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧)) ≫
        (shPush d₀).mapDerivedCategory.map ξ_D ≫
        (exactMapDNatTrans shPullD0IsoPush.inv).app ((shPull e₀).mapDerivedCategory.obj S_Pt) ≫
        ((exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
          (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt)
      = (((exactMapDNatTrans c0d0Iso.inv).app (S_Pt⟦(-1 : ℤ)⟧) ≫
            (exactMapDCompIso (shPush c₀) (shPush d₀)).hom.app (S_Pt⟦(-1 : ℤ)⟧)) ≫
          (shPush d₀).mapDerivedCategory.map isoL) ≫
          (shPush d₀).mapDerivedCategory.map (unShift1 hsesR.singleδ) ≫
          ((shPush d₀).mapDerivedCategory.map isoR ≫
            (exactMapDNatTrans shPullD0IsoPush.inv).app ((shPull e₀).mapDerivedCategory.obj S_Pt) ≫
            (exactMapDCompIso (shPull e₀) (shPull d₀)).inv.app S_Pt ≫
            (exactMapDNatTrans (shPullCompIso d₀ e₀).inv).app S_Pt) := by
          rw [hmap_xi]
          simp only [Category.assoc]
    _ = (isoL ≫
          ((DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
            ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app
              ((shPush c₀).obj Q₀))⟦(-1 : ℤ)⟧' ≫
          ((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).inv.app
            ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPush c₀).obj Q₀))) ≫
          (shPush d₀).mapDerivedCategory.map (unShift1 hsesR.singleδ) ≫
          (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R ≫
            (DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R ≫ isoR) :=
          congrArg₂ (fun m₁ m₂ => m₁ ≫
            (shPush d₀).mapDerivedCategory.map (unShift1 hsesR.singleδ) ≫ m₂) hLpart hRpart
    _ = isoL ≫
          (((DerivedCategory.singleFunctor (ShQ R) 0).map (c0d0Iso.inv.app Q₀) ≫
              ((shPush d₀).mapDerivedCategorySingleFunctor 0).inv.app
                ((shPush c₀).obj Q₀))⟦(-1 : ℤ)⟧' ≫
            (((shPush d₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).inv.app
                ((DerivedCategory.singleFunctor (ShQ R) 0).obj ((shPush c₀).obj Q₀)) ≫
              (shPush d₀).mapDerivedCategory.map (unShift1 hsesR.singleδ)) ≫
            (((shPush d₀).mapDerivedCategorySingleFunctor 0).hom.app C_R ≫
              (DerivedCategory.singleFunctor (ShQ R) 0).map swapC_R)) ≫ isoR := by
          simp only [Category.assoc]
    _ = isoL ≫ (-unShift1 hsesR.singleδ) ≫ isoR := by
          exact congrArg (fun m => isoL ≫ m ≫ isoR)
            ((congrArg (fun k => _ ≫ k ≫ _)
              (commShift_unShift1 (shPush d₀) hsesR.singleδ)).trans hmid_flip)
    _ = -ξ_D := by
          rw [hξ_def, Preadditive.neg_comp, Preadditive.comp_neg]

def halfC_R : C_R ⟶ C_R :=
  ⟨{ app := fun W =>
      ModuleCat.ofHom
        { toFun := fun (f : LocallyConstant ↥(unop W) ℚ) => (2⁻¹ : ℚ) • f
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun r f => by
            apply LocallyConstant.ext; intro x
            change (2⁻¹ : ℚ) * (r * f x) = r * ((2⁻¹ : ℚ) * f x); ring }
     naturality := fun _ _ _ => by ext f; rfl }⟩

lemma halfC_R_add_self : halfC_R + halfC_R = 𝟙 C_R := by
  apply shHom_ext
  intro W f0
  let f : LocallyConstant ↥(unop W) ℚ := f0
  apply LocallyConstant.ext
  intro x
  change (2⁻¹ : ℚ) * f x + (2⁻¹ : ℚ) * f x = f x
  ring

lemma morph1_ne_morph2 :
    morph1 isPullback_ABCD.w isPullback_CEFH.w adjC0D adjC0D (adjIdD R) (adjIdD Pt) K_D ≠
      morph2 isPullback_DEGH.w isPullback_ABFG.w adjC0D adjC0D (adjIdD R) (adjIdD R)
        (adjIdD Pt) K_D := by
  intro heq
  have heval : c0d0DIso.inv.app X_Q ≫ (pushD d₀).map ξ_DPlus ≫ pullDD0IsoPush.inv.app Y_D ≫
      (pullDCompIso d₀ e₀).inv.app K_D = ξ_DPlus := by
    rw [← morph1_eval ξ_DPlus, heq, morph2_eval ξ_DPlus]
  have hneg : -ξ_D = ξ_D :=
    morph1_ξ_eq_neg.symm.trans (congrArg (fun m => m.hom) heval)
  have hsum : ξ_D + ξ_D = 0 :=
    (congrArg (· + ξ_D) hneg.symm).trans (neg_add_cancel ξ_D)
  let isoL :=
    ((shPush c₀).mapDerivedCategory.commShiftIso (-1 : ℤ)).hom.app
        ((DerivedCategory.singleFunctor (ShQ Pt) 0).obj Q₀) ≫
      (((shPush c₀).mapDerivedCategorySingleFunctor 0).hom.app Q₀)⟦(-1 : ℤ)⟧'
  let isoR :=
    (DerivedCategory.singleFunctor (ShQ R) 0).map pullE0Q0Iso.inv ≫
      ((shPull e₀).mapDerivedCategorySingleFunctor 0).inv.app Q₀
  have hξ_eq : ξ_D = isoL ≫ unShift1 hsesR.singleδ ≫ isoR := by
    dsimp only [ξ_D, isoL, isoR]
    simp only [Category.assoc]
  have h2u : unShift1 (hsesR.singleδ + hsesR.singleδ) = unShift1 0 := by
    rw [unShift1_add, unShift1_zero, ← cancel_epi isoL, ← cancel_mono isoR,
      Preadditive.comp_add, Preadditive.add_comp, comp_zero, zero_comp]
    exact (congrArg₂ (· + ·) (Category.assoc isoL (unShift1 hsesR.singleδ) isoR)
        (Category.assoc isoL (unShift1 hsesR.singleδ) isoR)).trans
      ((congrArg₂ (· + ·) hξ_eq.symm hξ_eq.symm).trans hsum)
  have h2δ : hsesR.singleδ + hsesR.singleδ = 0 := unShift1_injective h2u
  let H := ((DerivedCategory.singleFunctor (ShQ R) 0).map halfC_R)⟦(1 : ℤ)⟧'
  have hH : H + H = 𝟙 (((DerivedCategory.singleFunctor (ShQ R) 0).obj C_R)⟦(1 : ℤ)⟧) := by
    dsimp only [H]
    rw [← Functor.map_add, ← Functor.map_add, halfC_R_add_self,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hδ0 : hsesR.singleδ = 0 := by
    calc hsesR.singleδ
        = hsesR.singleδ ≫ 𝟙 _ := (comp_id _).symm
      _ = hsesR.singleδ ≫ (H + H) := by rw [hH]
      _ = (hsesR.singleδ + hsesR.singleδ) ≫ H := by
          rw [Preadditive.comp_add, Preadditive.add_comp]
      _ = 0 ≫ H := by rw [h2δ]
      _ = 0 := zero_comp
  exact singleδ_sesR_ne_zero hδ0

end

end OMA.P_mo_424119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424119.main) := by
  intro hmain
  have := OMA.P_mo_424119.isIso_pbcD_ABCD
  have := OMA.P_mo_424119.isIso_pbcD_DEGH
  have := OMA.P_mo_424119.isIso_pbcD_ABFG
  have := OMA.P_mo_424119.isIso_pbcD_CEFH
  exact OMA.P_mo_424119.morph1_ne_morph2
    (hmain OMA.P_mo_424119.Pt OMA.P_mo_424119.Pt OMA.P_mo_424119.R OMA.P_mo_424119.R
      OMA.P_mo_424119.Pt OMA.P_mo_424119.R OMA.P_mo_424119.R OMA.P_mo_424119.Pt
      (CategoryTheory.CategoryStruct.id OMA.P_mo_424119.Pt)
      OMA.P_mo_424119.c₀ OMA.P_mo_424119.c₀ OMA.P_mo_424119.d₀ OMA.P_mo_424119.e₀
      (CategoryTheory.CategoryStruct.id OMA.P_mo_424119.R)
      (CategoryTheory.CategoryStruct.id OMA.P_mo_424119.R)
      (CategoryTheory.CategoryStruct.id OMA.P_mo_424119.Pt)
      (CategoryTheory.CategoryStruct.id OMA.P_mo_424119.R)
      OMA.P_mo_424119.e₀
      OMA.P_mo_424119.isClosedEmbedding_c₀ OMA.P_mo_424119.isClosedEmbedding_c₀
      Topology.IsClosedEmbedding.id Topology.IsClosedEmbedding.id Topology.IsClosedEmbedding.id
      OMA.P_mo_424119.isPullback_ABCD OMA.P_mo_424119.isPullback_DEGH
      OMA.P_mo_424119.isPullback_ABFG OMA.P_mo_424119.isPullback_CEFH
      OMA.P_mo_424119.hCDFG_noncomm
      OMA.P_mo_424119.c0ShriekD OMA.P_mo_424119.c0ShriekD
      (CategoryTheory.Functor.id _) (CategoryTheory.Functor.id _) (CategoryTheory.Functor.id _)
      OMA.P_mo_424119.adjC0D OMA.P_mo_424119.adjC0D
      (OMA.P_mo_424119.adjIdD OMA.P_mo_424119.R)
      (OMA.P_mo_424119.adjIdD OMA.P_mo_424119.R)
      (OMA.P_mo_424119.adjIdD OMA.P_mo_424119.Pt)
      OMA.P_mo_424119.Q₀)
