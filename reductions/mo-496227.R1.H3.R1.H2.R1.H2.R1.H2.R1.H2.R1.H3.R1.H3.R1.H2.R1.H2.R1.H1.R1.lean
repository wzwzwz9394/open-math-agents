import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 MatrixGroups Set MeasureTheory Filter
open private density μ kernel coefficient mode moment expansion from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-- One eigenform has uniformly positive nonempty Dirichlet sums at the centre.
This condition uses only its normalized Fourier coefficients. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ (f : LevelOneCuspForm k) (ε : ℝ), IsNormalizedHeckeEigenform f ∧ 0 < ε ∧
      ∀ N : ℕ, 0 < N →
        ε ≤ ∑ n ∈ Finset.range N, coefficient f n / ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2)

/-- Abel summation with the dilated Mellin kernels transfers a uniform lower
bound on the Dirichlet sums to positivity of the even Mellin moments. -/
def H2 : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℝ) (ε : ℝ), 0 < ε →
    Summable (fun n ↦ a n * mode n 1) →
    (∀ N : ℕ, 0 < N →
      ε ≤ ∑ n ∈ Finset.range N, a n / ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2)) →
    ∀ j : ℕ, 0 < moment (fun t ↦ t ^ ((k : ℝ) / 2 - 1) * ∑' n, a n * mode n t) j

theorem main : H1 → H2 → OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hSelect hTransfer k hk hd hk4
  obtain ⟨f, ε, hf, he, hPrefix⟩ := hSelect k hk hd hk4
  let D : ℝ → ℝ := fun t ↦ t ^ ((k : ℝ) / 2 - 1) * ∑' n, coefficient f n * mode n t
  have hsum {t : ℝ} (ht : 0 < t) :
      HasSum (fun n ↦ coefficient f n * mode n t)
        (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re := expansion f ht
  have hMoment (j : ℕ) : 0 < moment (density f) j := by
    have heq : moment (density f) j = moment D j := by
      unfold moment
      apply integral_congr_ae
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact Eventually.of_forall fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
        change density f t * kernel t j = D t * kernel t j
        rw [show density f t = D t by
          unfold density D
          rw [(hsum ht0).tsum_eq]]
    rw [heq]
    exact hTransfer k (coefficient f) ε he (hsum one_pos).summable hPrefix j
  refine ⟨f, moment (density f) 0, hf, hMoment 0, fun r ↦ ?_⟩
  apply le_of_eq
  have hz : (∑ j ∈ Finset.range r, max 0 (-moment (density f) (j + 1))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ max_eq_left (neg_nonpos.mpr (hMoment (j + 1)).le)
  rw [hz, zero_add]

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
