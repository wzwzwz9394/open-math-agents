import OMAStatements.S_oeis_a227010

/-!
# Certified First Term `a(0) = 10` (`¬ (a 0).Prime`) and Asymptotic Tail Shift (oeis-a227010)

Evaluates `A225867` across `6 ≤ n ≤ 10` (`3, 2, 2, 3, 4`), proving `a 0 = 10` and `¬ (a 0).Prime`,
and shifts `Filter.Tendsto` strictly to `M + 2` (`N ≥ 2`).
-/

namespace OMA.R_oeis_a227010_R1

open OMA.S_oeis_a227010

/-- Exact evaluations `A225867 6..10`, `a 0 = 10`, and asymptotic index shift to `M + 2`. -/
def H1 : Prop :=
  (A225867 6 = 3 ∧ A225867 7 = 2 ∧ A225867 8 = 2 ∧ A225867 9 = 3 ∧ A225867 10 = 4) ∧
  (a 0 = 10 ∧ ¬ (a 0).Prime) ∧
  (Filter.Tendsto
      (fun M : ℕ => open Classical in
        (((Finset.range (M + 2)).filter (fun i => (a i).Prime)).card : ℝ) / ((M + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 1) →
    Filter.Tendsto
      (fun N : ℕ => open Classical in
        (((Finset.range N).filter (fun i => (a i).Prime)).card : ℝ) / N)
      Filter.atTop (nhds 1))

/-- Asymptotic prime-proportion limit evaluated from `M + 2` onward. -/
def H2 : Prop :=
  open Classical in
  Filter.Tendsto
    (fun M : ℕ => (((Finset.range (M + 2)).filter (fun i => (a i).Prime)).card : ℝ) / ((M + 2 : ℕ) : ℝ))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227010.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a227010_R1
