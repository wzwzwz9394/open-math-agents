import OMAReductions.R_mo_13394_R1

/-!
# Reduction of mo-13394.R1.H1 from arbitrary finite index types `(ι : Type) (s : Finset ι)` to `Fin n`

Reindexing any finite family `s : Finset ι` along `s.equivFin : s ≃ Fin s.card` preserves both the
weak `2`-summable functional bound and the strong `2`-summing norm sum identically.
-/

namespace OMA.R_mo_13394_R1_H1_R1

/-- Equivalence transferring `Fin n` `2`-summing bounds to arbitrary `(ι : Type)` and `s : Finset ι`. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X) (C : ℝ),
    (∀ (n : ℕ) (y : Fin n → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ j : Fin n, (f (y j)) ^ 2 ≤ M) →
        ∑ j : Fin n, ‖B (y j)‖ ^ 2 ≤ C * M) →
    ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖B (x i)‖ ^ 2 ≤ C * M

/-- Existence of an infinite-dimensional real Banach space with `Fin n` scalar-plus-`2`-summing operators. -/
def H2 : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
    ¬ FiniteDimensional ℝ X ∧ ∀ A : X →L[ℝ] X, ∃ (a C : ℝ), 0 ≤ C ∧
      ∀ (n : ℕ) (y : Fin n → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ j : Fin n, (f (y j)) ^ 2 ≤ M) →
          ∑ j : Fin n, ‖A (y j) - a • y j‖ ^ 2 ≤ C * M

theorem main : H1 → H2 → OMA.R_mo_13394_R1.H1 := by
  rintro h1 ⟨X, hg, hs, hc, hinf, hA⟩
  letI := hg
  letI := hs
  letI := hc
  refine ⟨X, hg, hs, hc, hinf, fun A => ?_⟩
  obtain ⟨a, C, hC, hfin⟩ := hA A
  refine ⟨a, C, hC, ?_⟩
  have htr := h1 X (A - a • ContinuousLinearMap.id ℝ X) C (by
    intro n y M hM hf
    simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply] using hfin n y M hM hf)
  intro ι s x M hM hf
  simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply] using htr ι s x M hM hf

end OMA.R_mo_13394_R1_H1_R1
