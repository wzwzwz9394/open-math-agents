import OMAReductions.R_high_temp_ising_cardy_formula_triangular_R1
import Mathlib

/-!
# Proof of `high-temp-ising-cardy-formula-triangular.R1.H2`

Finite-volume response formula for the free-boundary Ising model crossing probability:
differentiating `crossingProb G s A B = N(s) / Z(s)` with respect to inverse temperature `s`
via the quotient rule gives the covariance `(N'(u) - crossingProb G u A B * Z'(u)) / Z(u)`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_high_temp_ising_cardy_formula_triangular_R1.H2 := by
  intro G A B u
  let E : ({v // v ∈ OMA.S_high_temp_ising_cardy_formula_triangular.domainVerts G} → Bool) → ℝ :=
    fun σ => ∑ e ∈ OMA.S_high_temp_ising_cardy_formula_triangular.domainEdges G,
      OMA.S_high_temp_ising_cardy_formula_triangular.evalSpin G σ e.1 *
        OMA.S_high_temp_ising_cardy_formula_triangular.evalSpin G σ e.2
  let ind : ({v // v ∈ OMA.S_high_temp_ising_cardy_formula_triangular.domainVerts G} → Bool) → ℝ :=
    fun σ => if OMA.S_high_temp_ising_cardy_formula_triangular.HasPlusCrossing G A B σ then 1 else 0
  have hw_deriv : ∀ σ, HasDerivAt
      (fun s : ℝ => OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G s σ)
      (OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ) u := by
    intro σ
    have hlin : HasDerivAt (fun s : ℝ => s * E σ) (E σ) u := by
      simpa using (hasDerivAt_id u).mul_const (E σ)
    simpa [OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight, E] using hlin.exp
  have hN_deriv : HasDerivAt
      (fun s : ℝ => ∑ σ, if OMA.S_high_temp_ising_cardy_formula_triangular.HasPlusCrossing G A B σ
        then OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G s σ else 0)
      (∑ σ, ind σ * (OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ)) u := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun σ s => ind σ * OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G s σ)
      (A' := fun σ => ind σ * (OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ))
      (x := u) fun σ _ => (hw_deriv σ).const_mul (ind σ)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [ind]
    split_ifs <;> simp
  have hZ_deriv : HasDerivAt
      (fun s : ℝ => ∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G s σ)
      (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ) u :=
    HasDerivAt.fun_sum fun σ _ => hw_deriv σ
  have hZ_pos : 0 < ∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ :=
    Finset.sum_pos
      (fun σ _ => Real.exp_pos _)
      ⟨fun _ => false, Finset.mem_univ _⟩
  have hdiv : HasDerivAt
      (fun s : ℝ =>
        (∑ σ, if OMA.S_high_temp_ising_cardy_formula_triangular.HasPlusCrossing G A B σ
          then OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G s σ else 0) /
        (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G s σ))
      (((∑ σ, ind σ * (OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ)) *
          (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ) -
        (∑ σ, if OMA.S_high_temp_ising_cardy_formula_triangular.HasPlusCrossing G A B σ
          then OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ else 0) *
          (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ)) /
        (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ) ^ 2) u :=
    hN_deriv.div hZ_deriv hZ_pos.ne'
  refine hdiv.congr_deriv ?_
  set Z : ℝ := ∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ
  set N : ℝ := ∑ σ, if OMA.S_high_temp_ising_cardy_formula_triangular.HasPlusCrossing G A B σ
    then OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ else 0
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hnum :
      (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * (ind σ - N / Z) * E σ) =
        (∑ σ, ind σ * (OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ)) -
        (N / Z) * (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  change ((∑ σ, ind σ * (OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ)) * Z -
      N * (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * E σ)) / Z ^ 2 =
    (∑ σ, OMA.S_high_temp_ising_cardy_formula_triangular.isingWeight G u σ * (ind σ - N / Z) * E σ) / Z
  rw [hnum]
  field_simp [hZ_ne]
