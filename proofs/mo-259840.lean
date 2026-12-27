import OMAStatements.S_mo_259840
import Mathlib

universe u

namespace OMA_Helpers
open CategoryTheory TopologicalSpace OMA.S_mo_259840

variable {X : Type u} [TopologicalSpace X]

theorem rr (F : AbShPre X) {A B C : Opens X} (h₁ : A ≤ B) (h₂ : B ≤ C)
    (s : F.obj (Opposite.op C)) :
    F.map (homOfLE h₁).op (F.map (homOfLE h₂).op s) = F.map (homOfLE (h₁.trans h₂)).op s :=
  (F.map_comp_apply _ _ s).symm

theorem r1 (F : AbShPre X) {A : Opens X} (h : A ≤ A) (s : F.obj (Opposite.op A)) :
    F.map (homOfLE h).op s = s :=
  F.map_id_apply _ s

theorem nat {F G : AbShPre X} (α : F ⟶ G) {A B : Opens X} (h : A ≤ B)
    (s : F.obj (Opposite.op B)) :
    α.app (Opposite.op A) (F.map (homOfLE h).op s) =
      G.map (homOfLE h).op (α.app (Opposite.op B) s) :=
  α.naturality_apply _ s

theorem sep {G : AbShPre X} (hG : IsSheaf G) {W : Opens X} (a b : G.obj (Opposite.op W))
    (H : ∀ x ∈ W, ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W,
      G.map (homOfLE h).op a = G.map (homOfLE h).op b) : a = b := by
  choose O hO hle he using H
  exact (hG W W (fun x => O x.1 x.2) (fun x => hle x.1 x.2)
    (fun x hx => ⟨⟨x, hx⟩, hO x hx⟩) (fun x => G.map (homOfLE (hle x.1 x.2)).op b)
    fun i j => by rw [rr, rr]).unique (fun i => he i.1 i.2) fun _ => rfl

theorem glue {G : AbShPre X} (hG : IsSheaf G) (W : Opens X)
    (S : ∀ V : Opens X, G.obj (Opposite.op V) → Prop) (hS : ∀ V s, S V s → V ≤ W)
    (hc : ∀ x ∈ W, ∃ V, x ∈ V ∧ ∃ s, S V s)
    (hs : ∀ V s V' s', S V s → S V' s' →
      G.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op s =
      G.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op s') :
    ∃ t : G.obj (Opposite.op W), ∀ V s (h : S V s), G.map (homOfLE (hS V s h)).op t = s := by
  obtain ⟨t, ht, -⟩ := hG W {p : Σ V : Opens X, G.obj (Opposite.op V) // S p.1 p.2}
    (fun p => p.1.1) (fun p => hS _ _ p.2)
    (fun x hx => let ⟨V, hV, s, h⟩ := hc x hx; ⟨⟨⟨V, s⟩, h⟩, hV⟩)
    (fun p => p.1.2) fun p q => hs _ _ _ _ p.2 q.2
  exact ⟨t, fun V s h => ht ⟨⟨V, s⟩, h⟩⟩

theorem ext_sheaf (U : Opens X) (F : AbShPre U) (hF : IsSheaf F) : IsSheaf (extByZero U F) := by
  intro W ι V hle hc s hs
  obtain ⟨t, ht, hu⟩ := hF (opensPre U W) ι (fun i => opensPre U (V i))
    (fun i => opensPreMono (hle i)) (fun x hx => hc x.1 hx) (fun i => (s i).1)
    fun i j => congrArg Subtype.val (hs i j)
  refine ⟨⟨t, fun x hx hxU => ?_⟩, fun i => Subtype.ext (ht i), fun y hy =>
    Subtype.ext (hu y.1 fun i => congrArg Subtype.val (hy i))⟩
  obtain ⟨i, hi⟩ := hc x hx
  obtain ⟨O, hO, h, hz⟩ := (s i).2 x hi hxU
  rw [← ht i, rr] at hz
  exact ⟨O, hO, h.trans (hle i), hz⟩

theorem isoOfBij {F G : AbShPre X} (α : F ⟶ G)
    (h : ∀ W : Opens X, Function.Bijective (α.app (Opposite.op W))) : IsIso α := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h W.unop

theorem img_le (U W : Opens X) : opensImg U (opensPre U W) ≤ W := by
  rintro _ ⟨z, hz, rfl⟩; exact hz

theorem pre_le (U : Opens X) (V : Opens U) : opensPre U (opensImg U V) ≤ V :=
  fun _ ⟨_, hz, h⟩ => Subtype.ext h ▸ hz

theorem le_pre (U : Opens X) (V : Opens U) : V ≤ opensPre U (opensImg U V) :=
  fun x hx => ⟨x, hx, rfl⟩

theorem img_mono (U : Opens X) {A B : Opens U} (h : A ≤ B) : opensImg U A ≤ opensImg U B :=
  fun _ ⟨z, hz, e⟩ => ⟨z, h hz, e⟩

/-- unit -/
def unit (U : Opens X) (F : AbShPre U) : F ⟶ resU U (extByZero U F) where
  app V := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨F.map (homOfLE (pre_le U V.unop)).op s,
      fun _ ⟨z, _, e⟩ hxU => (hxU (e ▸ z.2)).elim⟩)
    (fun a b => Subtype.ext (map_add _ a b))
  naturality {V₁ V₂} h := by
    ext s; apply Subtype.ext
    exact (rr F (pre_le U V₂.unop) (leOfHom h.unop) s).trans
      (rr F (opensPreMono (img_mono U (leOfHom h.unop))) (pre_le U V₁.unop) s).symm

instance (U : Opens X) (F : AbShPre U) : IsIso (unit U F) :=
  isoOfBij _ fun V => Function.bijective_iff_has_inverse.2
    ⟨fun t => F.map (homOfLE (le_pre U V)).op t.1,
      fun a => (rr F (le_pre U V) (pre_le U V) a).trans (r1 F _ _),
      fun t => Subtype.ext ((rr F (pre_le U V) (le_pre U V) t.1).trans (r1 F _ _))⟩

/-- restriction comparison -/
def theta (U : Opens X) (G : AbShPre X) : subZero U G ⟶ extByZero U (resU U G) where
  app W := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨G.map (homOfLE (img_le U W.unop)).op s.1, fun x hx hxU => by
      obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
      refine ⟨O, hO, h, (rr G (img_mono U (opensPreMono h)) (img_le U W.unop) s.1).trans ?_⟩
      rw [← rr G (img_le U O) h, hz, map_zero]
      rfl⟩)
    (fun a b => Subtype.ext (map_add _ a.1 b.1))
  naturality {V₁ V₂} h := by
    ext s; apply Subtype.ext
    exact (rr G (img_le U V₂.unop) (leOfHom h.unop) s.1).trans
      (rr G (img_mono U (opensPreMono (leOfHom h.unop))) (img_le U V₁.unop) s.1).symm

theorem sepU {G : AbShPre X} (hG : IsSheaf G) (U : Opens X) {W : Opens X}
    (a b : G.obj (Opposite.op W))
    (h : G.map (homOfLE (img_le U W)).op a = G.map (homOfLE (img_le U W)).op b)
    (ha : a ∈ subZeroSub U G W) (hb : b ∈ subZeroSub U G W) : a = b := by
  refine sep hG _ _ fun x hx => ?_
  by_cases hxU : x ∈ U
  · exact ⟨opensImg U (opensPre U W), ⟨⟨x, hxU⟩, hx, rfl⟩, img_le U W, h⟩
  · obtain ⟨O, hO, h, hz⟩ := sub_mem ha hb x hx hxU
    refine ⟨O, hO, h, ?_⟩
    rwa [map_sub, sub_eq_zero] at hz

theorem theta_iso (U : Opens X) (G : AbShPre X) (hG : IsSheaf G) : IsIso (theta U G) := by
  refine isoOfBij _ fun W => ⟨fun a b hab =>
    Subtype.ext (sepU hG U a.1 b.1 (congrArg Subtype.val hab) a.2 b.2), ?_⟩
  rintro ⟨s, hs⟩
  let A := opensImg U (opensPre U W)
  let s' : G.obj (Opposite.op A) := s
  have hz : ∀ (O : Opens X) (h : O ≤ W),
      G.map (homOfLE (img_mono U (opensPreMono h))).op s' = 0 →
      ∀ B (h1 : B ≤ A), B ≤ O → G.map (homOfLE h1).op s' = 0 := by
    intro O h h0 B h1 h2
    have := rr G ((le_inf h1 h2).trans (by rintro _ ⟨⟨z, -, rfl⟩, h⟩; exact ⟨z, h, rfl⟩))
      (img_mono U (opensPreMono h)) s'
    rw [h0, map_zero] at this
    exact this.symm
  obtain ⟨t, ht⟩ := glue hG W
    (fun V v => (∃ h : V = A, v = G.map (homOfLE h.le).op s') ∨
      (v = 0 ∧ ∃ h : V ≤ W, G.map (homOfLE (img_mono U (opensPreMono h))).op s' = 0))
    (by rintro V v (⟨h, -⟩ | ⟨-, h, -⟩); exacts [h.le.trans (img_le U W), h])
    (fun x hx => by
      by_cases hxU : x ∈ U
      · exact ⟨A, ⟨⟨x, hxU⟩, hx, rfl⟩, _, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨O, hO, h, h0⟩ := hs x hx hxU
        exact ⟨O, hO, 0, Or.inr ⟨rfl, h, h0⟩⟩)
    (by
      rintro V v V' v' (⟨h, rfl⟩ | ⟨rfl, h, h0⟩) (⟨h', rfl⟩ | ⟨rfl, h', h0'⟩)
      · rw [rr, rr]
      · rw [rr, map_zero]
        exact hz V' h' h0' _ _ inf_le_right
      · rw [rr, map_zero]
        exact (hz V h h0 _ _ inf_le_left).symm
      · rw [map_zero, map_zero])
  refine ⟨⟨t, fun x hx hxU => ?_⟩, Subtype.ext ((ht A _ (Or.inl ⟨rfl, rfl⟩)).trans (r1 G _ _))⟩
  obtain ⟨O, hO, h, h0⟩ := hs x hx hxU
  exact ⟨O, hO, h, ht O 0 (Or.inr ⟨rfl, h, h0⟩)⟩

/-- functoriality of restriction -/
def resMap (U : Opens X) {G H : AbShPre X} (α : G ⟶ H) : resU U G ⟶ resU U H :=
  ⟨fun _ => α.app _, fun _ _ _ => α.naturality _⟩

/-- inclusion -/
def incl (U : Opens X) (G : AbShPre X) : subZero U G ⟶ G :=
  ⟨fun W => AddCommGrpCat.ofHom (subZeroSub U G W.unop).subtype, fun _ _ _ => rfl⟩

theorem img_mem (U : Opens X) (F : AbShPre U) (G : AbShPre X) (ψ : extByZero U F ⟶ G)
    (W : Opens X) (s : (extByZero U F).obj (Opposite.op W)) :
    ψ.app (Opposite.op W) s ∈ subZeroSub U G W := by
  intro x hx hxU
  obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
  refine ⟨O, hO, h, ?_⟩
  rw [← nat]
  have : (extByZero U F).map (homOfLE h).op s = 0 := Subtype.ext hz
  rw [this, map_zero]

theorem adj (U : Opens X) (F : AbShPre U) (G : AbShPre X) (hG : IsSheaf G) :
    Function.Bijective (fun ψ : extByZero U F ⟶ G => unit U F ≫ resMap U ψ) := by
  have := theta_iso U G hG
  refine ⟨fun ψ₁ ψ₂ h => ?_, fun φ => ⟨extByZeroMap U φ ≫ inv (theta U G) ≫ incl U G, ?_⟩⟩
  · ext ⟨W⟩ s
    refine sepU hG U _ _ ?_ (img_mem U F G ψ₁ W s) (img_mem U F G ψ₂ W s)
    rw [← nat, ← nat]
    exact congrArg (fun φ => φ.app (Opposite.op (opensPre U W)) s.1) h
  · ext ⟨V⟩ s
    refine sep hG _ _ fun x hx => ⟨_, img_mono U (le_pre U V) hx, img_le U _, ?_⟩
    exact (congrArg Subtype.val ((asIso (theta U G)).inv_hom_id_app_apply
      (Opposite.op (opensImg U V)) _)).trans (nat φ (pre_le U V) s)

theorem four (U : Opens X) (G : AbShPre X) (hG : IsSheaf G) :
    Nonempty (extByZero U (resU U G) ≅ subZero U G) :=
  ⟨(@asIso _ _ _ _ _ (theta_iso U G hG)).symm⟩

/-- extension by zero as a functor -/
def Ex (U : Opens X) : AbShPre U ⥤ AbShPre X :=
  ⟨extByZero U, extByZeroMap U, fun _ => rfl, fun _ _ => rfl⟩

end OMA_Helpers

open CategoryTheory TopologicalSpace OMA.S_mo_259840 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_259840.main := by
  intro X _ U
  refine ⟨ext_sheaf U, fun F G hG => ⟨Equiv.ofBijective _ (adj U F G hG)⟩,
    fun F => ⟨(asIso (unit U F)).symm⟩, four U, ?_, ?_⟩
  · intro F₁ F₂ F₃ α β h₁ h₂ hi he hc hl
    refine ⟨fun W s hs => Subtype.ext (hi _ s.1 (congrArg Subtype.val hs)),
      fun W t => Subtype.ext (hc _ t.1), fun W s hs => ?_, fun W s x hx => ?_⟩
    · have hs' : β.app _ s.1 = 0 := congrArg Subtype.val hs
      obtain ⟨t, ht⟩ := glue h₁ _
        (fun V v => ∃ h : V ≤ opensPre U W.unop, α.app (Opposite.op V) v = F₂.map (homOfLE h).op s.1)
        (fun V v h => h.1)
        (fun x hx => let ⟨O, hO, h, t, ht⟩ := he _ _ hs' x hx; ⟨O, hO, t, h, ht⟩)
        fun V v V' v' ⟨h, hv⟩ ⟨h', hv'⟩ =>
          sub_eq_zero.1 (hi _ _ (by rw [map_sub, nat, nat, hv, hv', rr, rr, sub_self]))
      have ht' : α.app _ t = s.1 := sep h₂ _ _ fun x hx =>
        let ⟨O, hO, h, v, hv⟩ := he _ _ hs' x hx; ⟨O, hO, h, by rw [← nat, ht O v ⟨h, hv⟩, hv]⟩
      refine ⟨⟨t, fun x hx hxU => ?_⟩, Subtype.ext ht'⟩
      obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
      exact ⟨O, hO, h, hi _ _ (by rwa [nat, ht'])⟩
    · by_cases hxU : x ∈ U
      · obtain ⟨O, hO, h, t, ht⟩ := hl (opensPre U W) s.1 ⟨x, hxU⟩ hx
        refine ⟨opensImg U O, ⟨⟨x, hxU⟩, hO, rfl⟩, (img_mono U h).trans (img_le U W),
          (unit U F₂).app (Opposite.op O) t, Subtype.ext ?_⟩
        refine (nat β (pre_le U O) t).trans ?_
        rw [ht]
        exact rr F₃ _ _ s.1
      · obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
        exact ⟨O, hO, h, 0, by rw [map_zero]; exact (Subtype.ext hz).symm⟩
  · intro DU DM hD hc F hF
    have hj := ext_sheaf U F hF
    obtain ⟨e⟩ := hc _ hj
    obtain ⟨e'⟩ := four U _ (hD _ hj)
    have E := (Ex U).mapIso (DU.mapIso (asIso (unit U F)) ≪≫ e) ≪≫ e'
    exact ⟨⟨E⟩, fun P hP h1 h2 h => hP _ _ ⟨E.symm⟩ (h2 _ (h1 _ h))⟩
