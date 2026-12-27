import OMAStatements.S_mo_476443
import Mathlib

namespace OMA.P_mo_476443

open CategoryTheory TopologicalSpace OMA.S_mo_476443

lemma res_comp {X : TopCat} (F : TopCat.Sheaf AddCommGrpCat X)
    {U V W : Opens X} (h1 : U ≤ V) (h2 : V ≤ W) (s : F.obj.obj (.op W)) :
    F.obj.map (homOfLE h1).op (F.obj.map (homOfLE h2).op s) =
    F.obj.map (homOfLE (h1.trans h2)).op s := by
  have hc : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op :=
    Subsingleton.elim _ _
  rw [← hc, F.obj.map_comp]
  rfl

def godementZero (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    TopCat.Sheaf AddCommGrpCat.{u} X where
  obj :=
    { obj := fun U => AddCommGrpCat.of (U.unop → A)
      map := fun {U V} h => AddCommGrpCat.ofHom
        { toFun := fun f x => f ⟨x.1, (leOfHom h.unop) x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hcompat => by
    choose j hj using fun x : ↑(iSup U) => Opens.mem_iSup.mp x.2
    exact ⟨fun x => sf (j x) ⟨x.1, hj x⟩,
      fun i => funext fun x => congr_fun (hcompat (j ⟨x.1, _⟩) i) ⟨x.1, hj _, x.2⟩,
      fun g hg => funext fun x => congr_fun (hg (j x)) ⟨x.1, hj x⟩⟩

def locConstSheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    TopCat.Sheaf AddCommGrpCat.{u} X where
  obj :=
    { obj := fun U => AddCommGrpCat.of (locConstSubgroup U.unop A)
      map := fun {U V} h => AddCommGrpCat.ofHom
        { toFun := fun f => ⟨fun x => f.1 ⟨x.1, (leOfHom h.unop) x.2⟩,
            f.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
          map_zero' := by ext; rfl
          map_add' := fun _ _ => by ext; rfl }
      map_id := fun _ => by ext; rfl
      map_comp := fun _ _ => by ext; rfl }
  property := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hcompat => by
    choose j hj using fun x : ↑(iSup U) => Opens.mem_iSup.mp x.2
    let g : ↑(iSup U) → A := fun x => (sf (j x)).1 ⟨x.1, hj x⟩
    have hg : ∀ i (y : ↑(iSup U)) (h : y.1 ∈ U i), g y = (sf i).1 ⟨y.1, h⟩ := fun i y h =>
      congrArg (fun s : locConstSubgroup (U (j y) ⊓ U i) A => s.1 ⟨y.1, hj y, h⟩) (hcompat (j y) i)
    refine ⟨⟨g, fun s => isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩,
      fun i => Subtype.ext (funext fun x => hg i ⟨x.1, _⟩ x.2),
      fun h hh => Subtype.ext (funext fun x => congr_fun (congrArg Subtype.val (hh (j x))) ⟨x.1, hj x⟩)⟩
    obtain ⟨W, hW, e⟩ := isOpen_induced_iff.mp ((sf (j x)).2 s)
    refine ⟨{y | y.1 ∈ W ∩ (U (j x)).1}, fun y ⟨h1, h2⟩ => ?_,
      (hW.inter (U (j x)).2).preimage continuous_subtype_val, ?_, hj x⟩
    · have : (⟨y.1, h2⟩ : U (j x)) ∈ Subtype.val ⁻¹' W := h1
      rw [e] at this
      show g y ∈ s
      rw [hg (j x) y h2]
      exact this
    · have : (⟨x.1, hj x⟩ : U (j x)) ∈ (sf (j x)).1 ⁻¹' s := hx
      rwa [← e] at this

end OMA.P_mo_476443

theorem OMA.solution : type_of% @OMA.S_mo_476443.main :=
  by open CategoryTheory TopologicalSpace Opposite OMA.S_mo_476443 OMA.P_mo_476443 in
  refine ⟨fun ι π hι hex => ⟨fun s => ⟨?_, ?_⟩, ?_, ?_⟩, fun {X F' F F''} ι π hι hex hfl hsurj => ?_,
    fun A _ X => ?_, fun A _ X Y f hf => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨K, hK, hKc, hs⟩
    exact ⟨K, hK, hKc, by rw [← NatTrans.naturality_apply, hs, map_zero]⟩
  · rintro ⟨K, hK, hKc, hs⟩
    exact ⟨K, hK, hKc, hι _ (by rw [NatTrans.naturality_apply, hs, map_zero])⟩
  · rintro s ⟨K, hK, hKc, hs⟩
    exact ⟨K, hK, hKc, by rw [← NatTrans.naturality_apply, hs, map_zero]⟩
  · rintro s ⟨K, hK, hKc, hs⟩
    refine ⟨fun h0 => ?_, ?_⟩
    · obtain ⟨r, rfl⟩ := (hex ⊤ s).mp h0
      exact ⟨r, ⟨K, hK, hKc, hι _ (by rw [NatTrans.naturality_apply, hs, map_zero])⟩, rfl⟩
    · rintro ⟨r, _, rfl⟩
      exact (hex ⊤ _).mpr ⟨r, rfl⟩
  · have hglobal : ∀ (U : Opens X) (s : F''.obj.obj (op U)),
        ∃ t : F.obj.obj (op U), π.hom.app (op U) t = s := by
      intro U s
      let P := { p : Σ V : Opens X, F.obj.obj (op V) //
        ∃ hVU : p.1 ≤ U, π.hom.app (op p.1) p.2 = F''.obj.map (homOfLE hVU).op s }
      letI : Preorder P :=
        { le := fun a b => ∃ h : a.1.1 ≤ b.1.1, F.obj.map (homOfLE h).op b.1.2 = a.1.2
          le_refl := fun a => ⟨le_rfl, by simp⟩
          le_trans := fun a b c ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨h1.trans h2, by
            rw [← res_comp F h1 h2, e2, e1]⟩ }
      obtain ⟨⟨⟨V, t⟩, hVU, ht⟩, hm⟩ := zorn_le (α := P) fun c hc => by
        have hcompat : TopCat.Presheaf.IsCompatible F.obj (fun a : c => a.1.1.1) fun a => a.1.1.2 := by
          intro a b
          change F.obj.map (homOfLE _).op a.1.1.2 = F.obj.map (homOfLE _).op b.1.1.2
          rcases hc.total a.2 b.2 with ⟨hab, hmap⟩ | ⟨hba, hmap⟩
          · rw [← hmap, res_comp F inf_le_left hab b.1.1.2]
          · rw [← hmap, res_comp F inf_le_right hba a.1.1.2]
        obtain ⟨tW, htW, _⟩ := F.existsUnique_gluing _ _ hcompat
        exact ⟨⟨⟨_, tW⟩, iSup_le fun a => a.1.2.choose,
          TopCat.Sheaf.eq_app_of_locally_eq htW (fun a => a.1.2.choose) fun a => a.1.2.choose_spec⟩,
          fun a ha => ⟨le_iSup (fun b : c => b.1.1.1) ⟨a, ha⟩, htW ⟨a, ha⟩⟩⟩
      have hUV : U ≤ V := by
        intro x hx
        obtain ⟨W, hWU, hxW, u, hu⟩ := hsurj U s x hx
        let I : Opens X := V ⊓ W
        let diff : F.obj.obj (op I) :=
          F.obj.map (homOfLE inf_le_left).op t - F.obj.map (homOfLE inf_le_right).op u
        have hdiff0 : π.hom.app (op I) diff = 0 := by
          rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply, ht, hu,
            res_comp F'' inf_le_left hVU s, res_comp F'' inf_le_right hWU s, sub_self]
        obtain ⟨r₀, hr₀⟩ := (hex I diff).mp hdiff0
        obtain ⟨r, hr⟩ := hfl (inf_le_right : I ≤ W) r₀
        let u' : F.obj.obj (op W) := u + ι.hom.app (op W) r
        have hu' : π.hom.app (op W) u' = F''.obj.map (homOfLE hWU).op s := by
          rw [map_add, hu, (hex W _).mpr ⟨r, rfl⟩, add_zero]
        have hagree : F.obj.map (homOfLE (inf_le_left : I ≤ V)).op t =
            F.obj.map (homOfLE (inf_le_right : I ≤ W)).op u' := by
          rw [map_add, ← NatTrans.naturality_apply, hr, hr₀]
          simp [diff]
        let cov : Bool → Opens X := fun b => cond b V W
        let secs : ∀ b, F.obj.obj (op (cov b)) := fun b => b.rec u' t
        have hcompat : TopCat.Presheaf.IsCompatible F.obj cov secs := by
          intro b₁ b₂
          cases b₁ <;> cases b₂
          · rfl
          · change F.obj.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op u' =
              F.obj.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op t
            have hle : W ⊓ V ≤ I := fun y hy => ⟨hy.2, hy.1⟩
            rw [← res_comp F hle (inf_le_right : I ≤ W) u',
              ← res_comp F hle (inf_le_left : I ≤ V) t, hagree]
          · exact hagree
          · rfl
        obtain ⟨tVW, htVW, _⟩ := F.existsUnique_gluing cov secs hcompat
        have hV : ∀ b, cov b ≤ U := fun b => by cases b; exact hWU; exact hVU
        obtain ⟨h, -⟩ := @hm ⟨⟨_, tVW⟩, iSup_le hV,
          TopCat.Sheaf.eq_app_of_locally_eq htVW hV fun b => by cases b; exact hu'; exact ht⟩
          ⟨le_iSup cov true, htVW true⟩
        exact h (Opens.mem_iSup.mpr ⟨false, hxW⟩)
      exact ⟨F.obj.map (homOfLE hUV).op t, by
        rw [NatTrans.naturality_apply, ht, res_comp F'' hUV hVU]; simp⟩
    refine ⟨fun s K hK hKc hsK => ?_, fun hflF U V hUV s => ?_⟩
    · obtain ⟨t₀, ht₀⟩ := hglobal ⊤ s
      let U : Opens X := ⟨Kᶜ, hKc.isOpen_compl⟩
      obtain ⟨r₁, hr₁⟩ := (hex U (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op t₀)).mp
        (by rw [NatTrans.naturality_apply, ht₀, hsK])
      obtain ⟨r, hr⟩ := hfl (le_top : U ≤ ⊤) r₁
      refine ⟨t₀ - ι.hom.app (op ⊤) r, ?_, ?_⟩
      · rw [map_sub, ht₀, (hex ⊤ _).mpr ⟨r, rfl⟩, sub_zero]
      · rw [map_sub, ← NatTrans.naturality_apply, hr, hr₁, sub_self]
    · obtain ⟨tU, htU⟩ := hglobal U s
      obtain ⟨tV, htV⟩ := hflF hUV tU
      exact ⟨π.hom.app _ tV, by rw [← NatTrans.naturality_apply, htV, htU]⟩
  · classical
    refine ⟨locConstSheaf X A, godementZero X A,
      ⟨{ app := fun U => AddCommGrpCat.ofHom (AddSubgroup.subtype _), naturality := fun _ _ _ => rfl }⟩,
      fun U V hUV s => ⟨fun x => if hx : x.1 ∈ U then s ⟨x.1, hx⟩ else 0, funext fun ⟨x, hx⟩ => ?_⟩,
      fun _ _ _ h => Subtype.ext h, ⟨fun _ => AddEquiv.refl _, fun _ _ _ => rfl⟩,
      ⟨fun _ => AddEquiv.refl _, fun _ _ _ => rfl⟩⟩
    change (if h : x ∈ U then s ⟨x, h⟩ else 0) = s ⟨x, hx⟩
    rw [dif_pos hx]
  · rintro s ⟨hlc, K, hK, hKc, hs⟩
    exact ⟨hlc.comp_continuous f.continuous, f ⁻¹' K, hf.isCompact_preimage hK,
      hKc.preimage f.continuous, fun x hx => hs (f x) hx⟩
  · rintro s ⟨K, hK, hKc, hs⟩
    exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, hKc.preimage f.continuous, fun x hx => hs (f x) hx⟩
  · refine ⟨⟨fun _ => ⟨⟩, continuous_const⟩, fun _ => 1,
      ⟨.const 1, Set.univ, isCompact_univ, isClosed_univ, fun _ h => (h ⟨⟩).elim⟩, ?_⟩
    rintro ⟨_, K, hK, _, hvan⟩
    obtain ⟨b, hb⟩ := hK.bddAbove
    exact one_ne_zero (hvan (b + 1) fun h => (hb h).not_gt (lt_add_one b))
