import OMAStatements.S_mo_326695
import Mathlib

open CategoryTheory WeierstrassCurve OMA.S_mo_326695 in
theorem OMA.solution : type_of% @OMA.S_mo_326695.main := by
  intro k _ _ w hw
  let N : AutE k := ⟨⟨1, 0, 0, 1⟩, by simp [variableChange_def, curve]; grind⟩
  let i : AutE k := ⟨⟨1, 1, 1, w⟩, by simp [variableChange_def, curve]; grind⟩
  let j : AutE k := ⟨⟨1, w + 1, w, w⟩, by simp [variableChange_def, curve]; grind⟩
  have ⟨hii, hjj, hji⟩ : i * i = N ∧ j * j = N ∧ j * i = N * (i * j) := by
    simp [N, i, j, Subtype.ext_iff, VariableChange.mul_def]; grind
  have : (curve k).IsElliptic := ⟨by simp [Δ_of_char_two, curve]⟩
  refine ⟨⟨this, j_eq_zero_of_char_two _ rfl⟩, N, fun x y => by simp [Affine.negY, N, curve]; grind,
    fun K _ _ n Y ⟨hdim, hN⟩ => ?_⟩
  simp at hdim
  let F : AutE k → _ := fun g =>
    ((HQ n).map (Y.map (show SingleObj.star (AutE k) ⟶ SingleObj.star _ from g))).hom
  have hF : ∀ f g v, F (g * f) v = F g (F f v) := fun f g v => by
    simp only [F]
    rw [← SingleObj.comp_as_mul, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  have hN' : ∀ v, F N v = -v := fun v => Module.Flat.tensorProduct_mk_injective ℚ _ K
    (by simpa [F, TensorProduct.tmul_neg] using LinearMap.congr_fun hN (1 ⊗ₜ v))
  have hN2 : ∀ g v, F (N * g) v = -F g v := fun g v => by rw [hF, hN']
  have := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨v, hv⟩ := @exists_ne _ (Module.nontrivial_of_finrank_eq_succ hdim) 0
  have := (Fintype.linearIndependent_iff.2 fun g hg => ?_ :
    LinearIndependent ℚ ![v, F i v, F j v]).fintype_card_le_finrank
  · simp [hdim] at this
  simp [Fin.sum_univ_three] at hg
  have h1 := congrArg (F i) hg
  have h3 := congrArg (F j) hg
  simp [← hF, hii, hjj, hji, hN', hN2] at h1 h3
  have : (g 0 * g 0 + g 1 * g 1 + g 2 * g 2) • v = 0 := by
    linear_combination (norm := module) g 0 • hg - g 1 • h1 - g 2 • h3
  have := (smul_eq_zero.1 this).resolve_right hv
  intro m
  fin_cases m <;> simp <;> nlinarith
