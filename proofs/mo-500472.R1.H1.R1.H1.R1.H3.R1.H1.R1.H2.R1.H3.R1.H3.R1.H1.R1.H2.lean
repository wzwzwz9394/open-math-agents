import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open Polynomial IntermediateField

private abbrev Stage (F : Type) [Field F] :=
  {E : IntermediateField F (AlgebraicClosure F) //
    FiniteDimensional F E ∧ IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E)}

private theorem stage_iff {F : Type} [Field F] (E : IntermediateField F (AlgebraicClosure F))
    [IsGalois F E] (n : ℕ) :
    derivedSeries (E ≃ₐ[F] E) n = ⊥ ↔
    derivedSeries (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) n ≤ E.fixingSubgroup := by
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom (F := F)
      (K₁ := AlgebraicClosure F) E) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  rw [← map_derivedSeries_eq hs n, Subgroup.map_eq_bot_iff, E.restrictNormalHom_ker]

private theorem directed_stage (F : Type) [Field F] :
    Directed (· ≤ ·) (fun E : Stage F => E.val) := by
  rintro ⟨K, hK, gK, ⟨n, hn⟩⟩ ⟨L, hL, gL, ⟨m, hm⟩⟩
  have h : Group.IsSolvable (↥(K ⊔ L) ≃ₐ[F] ↥(K ⊔ L)) := by
    refine ⟨max n m, (stage_iff (K ⊔ L) _).mpr ?_⟩
    rw [fixingSubgroup_sup]
    exact le_inf ((derivedSeries_antitone _ (le_max_left n m)).trans ((stage_iff K _).mp hn))
      ((derivedSeries_antitone _ (le_max_right n m)).trans ((stage_iff L _).mp hm))
  exact ⟨⟨K ⊔ L, inferInstance, inferInstance, h⟩, le_sup_left, le_sup_right⟩

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro F _ f d
  let H := ⨆ E : Stage F, E.val
  rintro ⟨a,z,ha,hz⟩
  let : Nonempty (Stage F) := by
    refine ⟨⟨⊥, inferInstance, inferInstance, ⟨0, (stage_iff ⊥ _).mpr ?_⟩⟩⟩
    rw [fixingSubgroup_bot]
    exact le_top
  have contains (x : H) : ∃ K : Stage F, x.val ∈ K.val := by
    have hx : x.val ∈ (H : Set (AlgebraicClosure F)) := x.property
    unfold H at hx
    rw [coe_iSup_of_directed (directed_stage F), Set.mem_iUnion] at hx
    exact hx
  obtain ⟨K, hk⟩ := contains a
  obtain ⟨L, hl⟩ := contains z
  obtain ⟨⟨E, hE, gE, sE⟩, kE, lE⟩ := directed_stage F K L
  let i : E →ₐ[F] H := inclusion (show E ≤ H from le_iSup (fun S : Stage F => S.val) ⟨E,hE,gE,sE⟩)
  let x : E := ⟨a.val, kE hk⟩
  let y : E := ⟨z.val, lE hl⟩
  obtain ⟨p,hp,hs⟩ := IsGalois.is_separable_splitting_field F E
  let e := IsSplittingField.algEquiv E p
  obtain ⟨n,hn⟩ := sE.solvable
  refine ⟨n,p,hp,e x,e y,?_,?_,?_⟩
  · intro he
    apply ha
    change aeval (i x) d = 0
    rw [aeval_algHom_apply]
    have hx : aeval x d = 0 := by
      apply e.injective
      change e.toAlgHom (aeval x d) = e.toAlgHom 0
      rw [map_zero, ← aeval_algHom_apply]
      exact he
    rw [hx, map_zero]
  · have hh (U : Type) [Field U] [Algebra F U] (j : E →ₐ[F] U) :
        j (f.eval₂ (aeval x).toRingHom y) = f.eval₂ (aeval (j x)).toRingHom (j y) := by
      have eq : j.toRingHom.comp (aeval (R := F) x).toRingHom =
          (aeval (R := F) (j x)).toRingHom := by
        apply RingHom.ext
        intro P
        exact (aeval_algHom_apply j x P).symm
      exact (hom_eval₂ f _ j.toRingHom y).trans (by rw [eq]; rfl)
    have h : f.eval₂ (aeval x).toRingHom y = 0 := by
      apply i.injective
      change i (f.eval₂ (aeval x).toRingHom y) = i 0
      rw [hh _ i, map_zero]
      exact hz
    exact (hh _ e.toAlgHom).symm.trans (by rw [h, map_zero])
  · intro σ hσ
    have eq := map_derivedSeries_eq (f := e.autCongr.toMonoidHom) e.autCongr.surjective n
    rw [hn, Subgroup.map_bot] at eq
    have ho : σ = 1 := Subgroup.mem_bot.mp (eq.symm ▸ hσ)
    subst σ
    exact ⟨rfl,rfl⟩
