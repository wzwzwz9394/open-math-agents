import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @aasper03

/-
Reduction of `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2`
(`-10 * S j (j/2) ≤ A j (j/2)` eventually) to two independent PNT-scale bounds on the
counts `n₁(j)` and `n₀(j)` of primes in `[2^j, 2^(j+1))` with midpoint bit `j/2` equal
to `1` and `0`:

- `H1`: upper bound `n₁(j) ≤ (51/50) * 2^(j-1) / (j * log 2)` eventually.
- `H2`: lower bound `n₀(j) ≥ (49/50) * 2^(j-1) / (j * log 2)` eventually.

Together these imply `49 * n₁(j) ≤ 51 * n₀(j)` and `n₀(j) ≥ 2`, which directly yields
`9 * n₁(n₁ - 1) ≤ 11 * n₀(n₀ - 1)`, i.e. `-10 * S j (j/2) ≤ A j (j/2)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

open Finset
open scoped BigOperators

private lemma offDiag_sigma_and_abs (s : Finset ℕ) (i : ℕ) :
    (∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then (-1 : ℤ) else 1) else 0) =
      ((s.filter (fun p => p.testBit i = false)).card : ℤ) *
        (((s.filter (fun p => p.testBit i = false)).card : ℤ) - 1) -
      ((s.filter (fun p => p.testBit i = true)).card : ℤ) *
        (((s.filter (fun p => p.testBit i = true)).card : ℤ) - 1) ∧
    (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then (-1 : ℤ) else 1) else 0|) =
      ((s.filter (fun p => p.testBit i = false)).card : ℤ) *
        (((s.filter (fun p => p.testBit i = false)).card : ℤ) - 1) +
      ((s.filter (fun p => p.testBit i = true)).card : ℤ) *
        (((s.filter (fun p => p.testBit i = true)).card : ℤ) - 1) := by
  classical
  set F := s.filter (fun p => p.testBit i = false)
  set T := s.filter (fun p => p.testBit i = true)
  have hcount (b : Bool) (B : Finset ℕ) (hB : B = s.filter (fun p => p.testBit i = b)) :
      (∑ z ∈ s.offDiag,
        if z.1.testBit i = b ∧ z.2.testBit i = b then (1 : ℤ) else 0) =
        (B.card : ℤ) * ((B.card : ℤ) - 1) := by
    rw [← Finset.sum_filter]
    have hset : s.offDiag.filter (fun z : ℕ × ℕ => z.1.testBit i = b ∧ z.2.testBit i = b) =
        B.offDiag := by
      ext z
      simp only [hB, Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card]
    have hle : B.card ≤ B.card * B.card := Nat.le_mul_self _
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hF := hcount false F rfl
  have hT := hcount true T rfl
  constructor
  · have hpt : ∀ z ∈ s.offDiag,
        (if z.1.testBit i = z.2.testBit i then
          (if z.1.testBit i then (-1 : ℤ) else 1) else 0) =
        (if z.1.testBit i = false ∧ z.2.testBit i = false then (1 : ℤ) else 0) -
        (if z.1.testBit i = true ∧ z.2.testBit i = true then (1 : ℤ) else 0) := by
      intro z _
      cases h1 : z.1.testBit i <;> cases h2 : z.2.testBit i <;> simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, hF, hT]
  · have hpt : ∀ z ∈ s.offDiag,
        |if z.1.testBit i = z.2.testBit i then
          (if z.1.testBit i then (-1 : ℤ) else 1) else 0| =
        (if z.1.testBit i = false ∧ z.2.testBit i = false then (1 : ℤ) else 0) +
        (if z.1.testBit i = true ∧ z.2.testBit i = true then (1 : ℤ) else 0) := by
      intro z _
      cases h1 : z.1.testBit i <;> cases h2 : z.2.testBit i <;> simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hF, hT]

private lemma linear_bound_pow (j : ℕ) (hj : 32 ≤ j) :
    100 * j ≤ 49 * 2 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    omega

/-- Upper PNT-scale bound on dyadic primes with midpoint bit `j / 2` equal to `1`. -/
def H1 : Prop :=
  let T := fun j : ℕ =>
    ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter (fun p : ℕ => p.testBit (j / 2) = true)
  ∃ J : ℕ, ∀ j ≥ J, 50 * ((T j).card : ℝ) * ((j : ℝ) * Real.log 2) ≤ 51 * (2 : ℝ) ^ (j - 1)

/-- Lower PNT-scale bound on dyadic primes with midpoint bit `j / 2` equal to `0`. -/
def H2 : Prop :=
  let F := fun j : ℕ =>
    ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).filter (fun p : ℕ => p.testBit (j / 2) = false)
  ∃ J : ℕ, ∀ j ≥ J, 49 * (2 : ℝ) ^ (j - 1) ≤ 50 * ((F j).card : ℝ) * ((j : ℝ) * Real.log 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h1 with ⟨J1, hJ1⟩
  rcases h2 with ⟨J2, hJ2⟩
  refine ⟨max J1 (max J2 32), ?_⟩
  intro j hj
  have hj1 : J1 ≤ j := by omega
  have hj2 : J2 ≤ j := by omega
  have hj32 : 32 ≤ j := by omega
  set s : Finset ℕ := (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow
  set i : ℕ := j / 2
  set F := s.filter (fun p => p.testBit i = false)
  set T := s.filter (fun p => p.testBit i = true)
  have hup : 50 * (T.card : ℝ) * ((j : ℝ) * Real.log 2) ≤ 51 * (2 : ℝ) ^ (j - 1) := by
    simpa [s, i, T] using hJ1 j hj1
  have hlo : 49 * (2 : ℝ) ^ (j - 1) ≤ 50 * (F.card : ℝ) * ((j : ℝ) * Real.log 2) := by
    simpa [s, i, F] using hJ2 j hj2
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hden_pos : 0 < 50 * ((j : ℝ) * Real.log 2) := by positivity
  have hratio_real : 49 * (T.card : ℝ) ≤ 51 * (F.card : ℝ) := by
    have hmul : (49 * (T.card : ℝ)) * (50 * ((j : ℝ) * Real.log 2)) ≤
        (51 * (F.card : ℝ)) * (50 * ((j : ℝ) * Real.log 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hden_pos
  have hratio : 49 * (T.card : ℤ) ≤ 51 * (F.card : ℤ) := by
    exact_mod_cast hratio_real
  have hF_ge_two_real : (2 : ℝ) ≤ (F.card : ℝ) := by
    have hpow : (100 * (j : ℝ)) ≤ 49 * (2 : ℝ) ^ (j - 1) := by
      exact_mod_cast linear_bound_pow j hj32
    have hmul : (2 : ℝ) * (50 * ((j : ℝ) * Real.log 2)) ≤
        (F.card : ℝ) * (50 * ((j : ℝ) * Real.log 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hden_pos
  have hF_ge_two : (2 : ℤ) ≤ (F.card : ℤ) := by
    exact_mod_cast hF_ge_two_real
  have hT_nonneg : (0 : ℤ) ≤ (T.card : ℤ) := Nat.cast_nonneg _
  have hquad : 9 * ((T.card : ℤ) * ((T.card : ℤ) - 1)) ≤
      11 * ((F.card : ℤ) * ((F.card : ℤ) - 1)) := by
    by_cases hT0 : (T.card : ℤ) = 0
    · rw [hT0]; nlinarith
    · have hT1 : (1 : ℤ) ≤ (T.card : ℤ) := by omega
      have hsq : 49 ^ 2 * ((T.card : ℤ) * ((T.card : ℤ) - 1)) ≤
          (51 * (F.card : ℤ)) * (51 * (F.card : ℤ) - 49) := by
        nlinarith
      nlinarith
  obtain ⟨hS, hA⟩ := offDiag_sigma_and_abs s i
  show -10 * (∑ z ∈ s.offDiag,
      if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then (-1 : ℤ) else 1) else 0) ≤
      ∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then (-1 : ℤ) else 1) else 0|
  rw [hS, hA]
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
