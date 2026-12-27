import OMAReductions.R_Green45_green_45_R1

/-!
# Zero-Deficit Discharge and Cutoff-Parity Split (`Even N` vs. `Odd N`) for `Green45.green_45.R1.H3`

Unconditionally discharges the zero-deficit case (`∀ m ∈ Finset.Icc 1 N, d m = 0`) for all
`N ≥ 2`: taking `b := fun _ => 0` yields total residual deficit `0 ≤ N / (4 * log N)`.

Splits the remaining positive-deficit middle-prime covering step cleanly by the parity of `N`:
- `H1`: even cutoffs `Even N` with at least one positive deficit `∃ m ∈ Finset.Icc 1 N, 1 ≤ d m`;
- `H2`: odd cutoffs `Odd N` with at least one positive deficit `∃ m ∈ Finset.Icc 1 N, 1 ≤ d m`.
-/

namespace OMA.R_Green45_green_45_R1_H3_R1

open Filter

/-- Even-cutoff positive-deficit covering step (`Even N`). -/
def H1 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, Even N → ∀ d : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 N, d m ≤ 10) →
    (∃ m ∈ Finset.Icc 1 N, 1 ≤ d m) →
    ((∑ m ∈ Finset.Icc 1 N, d m : ℕ) : ℝ) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 10 / Real.log (N : ℝ) →
    ∃ b : ℕ → ℕ,
      ((∑ m ∈ Finset.Icc 1 N,
        (d m - ((Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ b p ≡ m [MOD p]).card) : ℕ) : ℝ) ≤
        (N : ℝ) / (4 * Real.log (N : ℝ))

/-- Odd-cutoff positive-deficit covering step (`Odd N`). -/
def H2 : Prop :=
  ∀ᶠ (N : ℕ) in Filter.atTop, Odd N → ∀ d : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 N, d m ≤ 10) →
    (∃ m ∈ Finset.Icc 1 N, 1 ≤ d m) →
    ((∑ m ∈ Finset.Icc 1 N, d m : ℕ) : ℝ) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 10 / Real.log (N : ℝ) →
    ∃ b : ℕ → ℕ,
      ((∑ m ∈ Finset.Icc 1 N,
        (d m - ((Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ b p ≡ m [MOD p]).card) : ℕ) : ℝ) ≤
        (N : ℝ) / (4 * Real.log (N : ℝ))

theorem main : H1 → H2 → OMA.R_Green45_green_45_R1.H3 := by
  intro hev hodd
  filter_upwards [hev, hodd, eventually_ge_atTop 2] with N hE hO hN2 d hd10 hdsum
  by_cases hpos : ∃ m ∈ Finset.Icc 1 N, 1 ≤ d m
  · rcases Nat.even_or_odd N with he | ho
    · exact hE he d hd10 hpos hdsum
    · exact hO ho d hd10 hpos hdsum
  · push Not at hpos
    refine ⟨fun _ => 0, ?_⟩
    have hzero : ∑ m ∈ Finset.Icc 1 N,
        (d m - ((Finset.Ioc (Nat.sqrt N) (N / 2)).filter fun p => p.Prime ∧ 0 ≡ m [MOD p]).card) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hdm : d m = 0 := by have := hpos m hm; omega
      simp [hdm]
    rw [hzero, Nat.cast_zero]
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    positivity

end OMA.R_Green45_green_45_R1_H3_R1
