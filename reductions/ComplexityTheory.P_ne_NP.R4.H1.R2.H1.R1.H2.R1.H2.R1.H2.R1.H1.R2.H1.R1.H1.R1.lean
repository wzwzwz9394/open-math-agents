import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1
-- Credit: @aasper03

/-
Decouple the upper bound on dyadic primes with midpoint bit `j / 2` equal to `0`
into:
- `H1`: pure dyadic PNT upper bound `N(j) ≤ (101/100) * 2^j / (j * log 2)`.
- `H2`: pure midpoint-bit share upper bound `101 * |F(j)| ≤ 51 * N(j)` (no `log 2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Finset

/-- Dyadic Prime Number Theorem upper bound: `N(j) ≤ (101/100) * 2^j / (j * log 2)` eventually. -/
def H1 : Prop :=
  let s := fun j : ℕ => (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow
  ∃ J : ℕ, ∀ j ≥ J, 100 * ((s j).card : ℝ) * ((j : ℝ) * Real.log 2) ≤ 101 * (2 : ℝ) ^ j

/-- Upper share bound for dyadic primes with midpoint bit `j / 2` equal to `0`. -/
def H2 : Prop :=
  let s := fun j : ℕ => (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow
  let F := fun j : ℕ => (s j).filter (fun p : ℕ => p.testBit (j / 2) = false)
  ∃ J : ℕ, ∀ j ≥ J, 101 * (F j).card ≤ 51 * (s j).card

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h1 with ⟨J1, hJ1⟩
  rcases h2 with ⟨J2, hJ2⟩
  refine ⟨max J1 (max J2 1), ?_⟩
  intro j hj
  have hlog : 0 ≤ (j : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.log_pos (by norm_num)))
  have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
  have hpnt : 100 * (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card : ℝ) *
      ((j : ℝ) * Real.log 2) ≤ 101 * (2 : ℝ) ^ j := by
    simpa using hJ1 j (by omega)
  have hshare : 101 * (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter
      (fun p : ℕ => p.testBit (j / 2) = false)).card ≤
      51 * ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card := by
    simpa using hJ2 j (by omega)
  have hshareR : 101 * ((((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter
      (fun p : ℕ => p.testBit (j / 2) = false)).card : ℝ) ≤
      51 * (((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card : ℝ) := by
    exact_mod_cast hshare
  rw [hpow] at hpnt
  nlinarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1
