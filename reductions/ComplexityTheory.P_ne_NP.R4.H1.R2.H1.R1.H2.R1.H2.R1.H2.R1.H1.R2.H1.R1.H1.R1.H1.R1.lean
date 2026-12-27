import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1
-- Credit: @aasper03

/-
Reduce the dyadic PNT upper bound
`100 * N(j) * (j * log 2) ≤ 101 * 2^j`
to the standard two-sided Prime Number Theorem bounds on `x.primesBelow.card`
with relative error `1/400`:
- `H1`: `400 * π(x) * log x ≤ 401 * x` eventually.
- `H2`: `399 * x ≤ 400 * π(x) * log x` eventually.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

open Finset

/-- Standard Prime Number Theorem upper bound with relative error `1/400`. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X, 400 * (x.primesBelow.card : ℝ) * Real.log (x : ℝ) ≤ 401 * (x : ℝ)

/-- Standard Prime Number Theorem lower bound with relative error `1/400`. -/
def H2 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X, 399 * (x : ℝ) ≤ 400 * (x.primesBelow.card : ℝ) * Real.log (x : ℝ)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h1 with ⟨X1, hX1⟩
  rcases h2 with ⟨X2, hX2⟩
  refine ⟨max X1 (max X2 1), ?_⟩
  intro j hj
  have h1_le_2 : 2 ^ j ≤ 2 * 2 ^ j := by omega
  have hpow_ge : max X1 (max X2 1) ≤ 2 ^ j := by
    have : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hsub : (2 ^ j).primesBelow ⊆ (2 * 2 ^ j).primesBelow :=
    Nat.primesBelow_mono h1_le_2
  have hcard_eq : (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card : ℝ) =
      ((2 * 2 ^ j).primesBelow.card : ℝ) - ((2 ^ j).primesBelow.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub]
    have hle : (2 ^ j).primesBelow.card ≤ (2 * 2 ^ j).primesBelow.card :=
      Finset.card_le_card hsub
    rw [Nat.cast_sub hle]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_j : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hlog_j1 : Real.log ((2 * 2 ^ j : ℕ) : ℝ) = ((j : ℝ) + 1) * Real.log 2 := by
    have heq : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
    rw [heq]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hup := hX1 (2 * 2 ^ j) (by omega)
  have hlo := hX2 (2 ^ j) (by omega)
  rw [hlog_j1] at hup
  rw [hlog_j] at hlo
  have hup' : 400 * ((2 * 2 ^ j).primesBelow.card : ℝ) * ((j : ℝ) * Real.log 2) ≤
      802 * (2 : ℝ) ^ j := by
    have hcast : ((2 * 2 ^ j : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by push_cast; rfl
    rw [hcast] at hup
    have hstep : 0 ≤ ((2 * 2 ^ j).primesBelow.card : ℝ) * Real.log 2 := by positivity
    nlinarith
  have hlo' : 399 * (2 : ℝ) ^ j ≤
      400 * ((2 ^ j).primesBelow.card : ℝ) * ((j : ℝ) * Real.log 2) := by
    have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    rwa [hcast] at hlo
  change 100 * (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card : ℝ) *
      ((j : ℝ) * Real.log 2) ≤ 101 * (2 : ℝ) ^ j
  rw [hcard_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  nlinarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
