import OMAReductions.R_mo_99144_R1_H2_R1
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Zariski-local (1 + 2)-product stability of uniform rationality (MO 99144 R1.H2.R1.H2)

This proves hypothesis `H2` of `OMA.R_mo_99144_R1_H2_R1`: if every closed point of a smooth proper
integral complex threefold `Y` has an open neighborhood isomorphic over `Spec ℂ` to a fiber product
`Z₁ ×_{Spec ℂ} Z₂` where `Z₁` is locally open in `𝔸¹_ℂ` and `Z₂` is locally open in `𝔸²_ℂ`
(covering products `ℙ¹ × S` and Zariski-locally trivial `ℙ¹`-bundles over smooth rational surfaces),
then every closed point of `Y` has an open `𝔸³_ℂ`-chart over `Spec ℂ`.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.P_mo_99144_R1_H2_R1_H2

private lemma exists_iso_affineSpace_1_2 (S : Scheme.{0}) :
    ∃ σ : pullback (AffineSpace (Fin 1) S ↘ S) (AffineSpace (Fin 2) S ↘ S) ⟶
        AffineSpace (Fin 3) S,
      IsIso σ ∧
      σ ≫ (AffineSpace (Fin 3) S ↘ S) =
        pullback.fst (AffineSpace (Fin 1) S ↘ S) (AffineSpace (Fin 2) S ↘ S) ≫
          (AffineSpace (Fin 1) S ↘ S) := by
  let a := pullback.fst (AffineSpace (Fin 1) S ↘ S) (AffineSpace (Fin 2) S ↘ S)
  let b := pullback.snd (AffineSpace (Fin 1) S ↘ S) (AffineSpace (Fin 2) S ↘ S)
  let σ : pullback (AffineSpace (Fin 1) S ↘ S) (AffineSpace (Fin 2) S ↘ S) ⟶
      AffineSpace (Fin 3) S :=
    AffineSpace.homOfVector (a ≫ (AffineSpace (Fin 1) S ↘ S))
      (Fin.append (fun i => a.appTop (AffineSpace.coord S i))
        (fun i => b.appTop (AffineSpace.coord S i)))
  let α : AffineSpace (Fin 3) S ⟶ AffineSpace (Fin 1) S :=
    AffineSpace.homOfVector (AffineSpace (Fin 3) S ↘ S)
      (fun i => AffineSpace.coord S (Fin.castAdd 2 i))
  let β : AffineSpace (Fin 3) S ⟶ AffineSpace (Fin 2) S :=
    AffineSpace.homOfVector (AffineSpace (Fin 3) S ↘ S)
      (fun i => AffineSpace.coord S (Fin.natAdd 1 i))
  have hσ : σ ≫ (AffineSpace (Fin 3) S ↘ S) = a ≫ (AffineSpace (Fin 1) S ↘ S) :=
    AffineSpace.homOfVector_over _ _
  have hα : α ≫ (AffineSpace (Fin 1) S ↘ S) = (AffineSpace (Fin 3) S ↘ S) :=
    AffineSpace.homOfVector_over _ _
  have hβ : β ≫ (AffineSpace (Fin 2) S ↘ S) = (AffineSpace (Fin 3) S ↘ S) :=
    AffineSpace.homOfVector_over _ _
  have hαc : ∀ i, α.appTop (AffineSpace.coord S i) = AffineSpace.coord S (Fin.castAdd 2 i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  have hβc : ∀ i, β.appTop (AffineSpace.coord S i) = AffineSpace.coord S (Fin.natAdd 1 i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  have hσl : ∀ i, σ.appTop (AffineSpace.coord S (Fin.castAdd 2 i)) =
      a.appTop (AffineSpace.coord S i) := fun i =>
    (AffineSpace.homOfVector_appTop_coord _ _ _).trans (Fin.append_left _ _ i)
  have hσr : ∀ i, σ.appTop (AffineSpace.coord S (Fin.natAdd 1 i)) =
      b.appTop (AffineSpace.coord S i) := fun i =>
    (AffineSpace.homOfVector_appTop_coord _ _ _).trans (Fin.append_right _ _ i)
  have app : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)),
      (f ≫ g).appTop z = f.appTop (g.appTop z) := fun f g z => by
    rw [Scheme.Hom.comp_appTop]
    rfl
  let τ : AffineSpace (Fin 3) S ⟶
      pullback (AffineSpace (Fin 1) S ↘ S) (AffineSpace (Fin 2) S ↘ S) :=
    pullback.lift α β (hα.trans hβ.symm)
  have hτa : τ ≫ a = α := pullback.lift_fst _ _ _
  have hτb : τ ≫ b = β := pullback.lift_snd _ _ _
  refine ⟨σ, ⟨τ, ?_, ?_⟩, hσ⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change σ ≫ τ ≫ a = a
      rw [hτa]
      apply AffineSpace.hom_ext
      · rw [Category.assoc, hα, hσ]
      · intro i
        rw [app, hαc, hσl]
    · rw [Category.assoc, Category.id_comp]
      change σ ≫ τ ≫ b = b
      rw [hτb]
      apply AffineSpace.hom_ext
      · rw [Category.assoc, hβ, hσ]
        exact pullback.condition
      · intro i
        rw [app, hβc, hσr]
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, hσ, ← Category.assoc, hτa, hα, Category.id_comp]
    · intro i
      rw [app]
      have hid : Scheme.Hom.appTop (𝟙 (AffineSpace (Fin 3) S)) (AffineSpace.coord S i) =
          AffineSpace.coord S i := by
        rw [Scheme.Hom.id_appTop]
        rfl
      change _ = Scheme.Hom.appTop (𝟙 (AffineSpace (Fin 3) S)) (AffineSpace.coord S i)
      rw [hid]
      clear hid
      revert i
      refine Fin.addCases (m := 1) (n := 2) ?_ ?_
      · intro i
        rw [hσl, ← app, hτa, hαc]
      · intro i
        rw [hσr, ← app, hτb, hβc]

end OMA.P_mo_99144_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_99144_R1_H2_R1.H2 := by
  intro Y g _hInt _hProp _hSmooth hProd y hy
  obtain ⟨W, Z₁, Z₂, w, f₁, f₂, e, hw, ⟨w₀, hw₀⟩, he, hZ₁, hZ₂⟩ := hProd y hy
  let p := e.hom w₀
  obtain ⟨U₁, i₁, j₁, hi₁, hj₁, hp₁, hcomm₁⟩ := hZ₁ (pullback.fst f₁ f₂ p)
  obtain ⟨U₂, i₂, j₂, hi₂, hj₂, hp₂, hcomm₂⟩ := hZ₂ (pullback.snd f₁ f₂ p)
  obtain ⟨σ, hσIso, hσOver⟩ :=
    OMA.P_mo_99144_R1_H2_R1_H2.exists_iso_affineSpace_1_2 (Spec (CommRingCat.of ℂ))
  have : IsOpenImmersion w := hw
  have : IsOpenImmersion i₁ := hi₁
  have : IsOpenImmersion j₁ := hj₁
  have : IsOpenImmersion i₂ := hi₂
  have : IsOpenImmersion j₂ := hj₂
  have : IsIso σ := hσIso
  let U : Scheme.{0} := pullback (i₁ ≫ f₁) (i₂ ≫ f₂)
  let i₁₂ : U ⟶ pullback f₁ f₂ :=
    pullback.map (i₁ ≫ f₁) (i₂ ≫ f₂) f₁ f₂ i₁ i₂ (𝟙 _) (by simp) (by simp)
  let j₁₂ : U ⟶ pullback
      (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
      (AffineSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) :=
    pullback.map (i₁ ≫ f₁) (i₂ ≫ f₂)
      (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
      (AffineSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
      j₁ j₂ (𝟙 _) (by simp [hcomm₁]) (by simp [hcomm₂])
  have hi₁₂ : IsOpenImmersion i₁₂ :=
    Scheme.pullback_map_isOpenImmersion _ _ _ _ i₁ i₂ (𝟙 _) (by simp) (by simp)
  have hj₁₂ : IsOpenImmersion j₁₂ :=
    Scheme.pullback_map_isOpenImmersion _ _ _ _ j₁ j₂ (𝟙 _)
      (by simp [hcomm₁]) (by simp [hcomm₂])
  have hp_range : p ∈ Set.range i₁₂ := by
    rw [Scheme.Pullback.range_map]
    exact ⟨hp₁, hp₂⟩
  refine ⟨U, i₁₂ ≫ e.inv ≫ w, j₁₂ ≫ σ, inferInstance, inferInstance, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hp_range
    refine ⟨u, ?_⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hu]
    have hinv : e.inv p = w₀ := by
      change (e.hom ≫ e.inv) w₀ = w₀
      rw [e.hom_inv_id]
      rfl
    rw [hinv, hw₀]
  · have hi₁₂_fst : i₁₂ ≫ pullback.fst f₁ f₂ = pullback.fst (i₁ ≫ f₁) (i₂ ≫ f₂) ≫ i₁ :=
      pullback.lift_fst _ _ _
    have hj₁₂_fst :
        j₁₂ ≫ pullback.fst
          (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
          (AffineSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) =
          pullback.fst (i₁ ≫ f₁) (i₂ ≫ f₂) ≫ j₁ :=
      pullback.lift_fst _ _ _
    calc
      (i₁₂ ≫ e.inv ≫ w) ≫ g
        = i₁₂ ≫ e.inv ≫ (w ≫ g) := by simp [Category.assoc]
      _ = i₁₂ ≫ e.inv ≫ (e.hom ≫ pullback.fst f₁ f₂ ≫ f₁) := by rw [he]
      _ = (i₁₂ ≫ pullback.fst f₁ f₂) ≫ f₁ := by simp
      _ = pullback.fst (i₁ ≫ f₁) (i₂ ≫ f₂) ≫ (i₁ ≫ f₁) := by rw [hi₁₂_fst, Category.assoc]
      _ = pullback.fst (i₁ ≫ f₁) (i₂ ≫ f₂) ≫
            (j₁ ≫ (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))) := by
            rw [hcomm₁]
      _ = (j₁₂ ≫ pullback.fst
            (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
            (AffineSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))) ≫
            (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
            rw [hj₁₂_fst, Category.assoc]
      _ = (j₁₂ ≫ σ) ≫
            (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
            rw [Category.assoc, ← hσOver, Category.assoc]
