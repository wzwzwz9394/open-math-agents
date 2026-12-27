import OMAReductions.R_oeis_a159825_R2_H1_R1

-- Step oeis-a159825.R2.H1.R1.H2
-- Credit: @bobjones523
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a159825.R2.H1.R1.lean

open Filter Finset

namespace OMA.Tower159825

def P (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)

lemma cast_P (n : ℕ) (x : ℚ) :
    (P n x : ℝ) = ∑ j ∈ range (2*n+1), (x : ℝ)^j / (j.factorial : ℝ) := by
  unfold P
  push_cast
  rfl

-- The denominator of each tail term absorbs both the scaling factorial and a
-- second factorial. The remaining j! allows us to sum the majorant exactly.
lemma tail_bound (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (n.factorial : ℝ) * (Real.exp x - ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℝ))
      ≤ (y^2)^n / (n.factorial : ℝ) * y * Real.exp y := by
  have hy := hx.trans hxy
  have series (z : ℝ) : HasSum (fun j : ℕ => z^j / (j.factorial : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  refine hasSum_le (fun j => ?_)
    (((hasSum_nat_add_iff' (2*n+1)).mpr (series x)).mul_left (n.factorial : ℝ))
    ((series y).mul_left ((y^2)^n / (n.factorial : ℝ) * y))
  have fact (a b : ℕ) : a.factorial * b.factorial ≤ (a+b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  have hn : n.factorial * n.factorial ≤ (2*n+1).factorial :=
    (fact n n).trans (Nat.factorial_le (by omega))
  have hj : j.factorial * (n.factorial * n.factorial) ≤ (j+(2*n+1)).factorial :=
    (Nat.mul_le_mul_left j.factorial hn).trans (fact j _)
  have hden : (j.factorial : ℝ) * (n.factorial * (n.factorial : ℝ)) ≤
      ((j+(2*n+1)).factorial : ℝ) := by exact_mod_cast hj
  calc
    _ ≤ (n.factorial : ℝ) * (y^(j+(2*n+1)) /
        ((j.factorial : ℝ) * (n.factorial * (n.factorial : ℝ)))) := by gcongr
    _ = _ := by
      rw [pow_add, pow_succ, pow_mul]
      field_simp

lemma exp_diff (x y : ℝ) : Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
  have h := Real.add_one_le_exp (x - y)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos y)] at h
  linarith

def Good (v : ℕ → ℚ) (y : ℝ) : Prop :=
  (∀ n, 0 ≤ (v n : ℝ) ∧ (v n : ℝ) ≤ y) ∧
  Tendsto (fun n : ℕ => (n.factorial : ℝ) * (y - (v n : ℝ))) atTop (nhds 0)

-- A one-sided approximation with vanishing scaled error survives another
-- Taylor evaluation. The tangent line at y bounds the propagated error.
lemma Good.step {v : ℕ → ℚ} {y : ℝ} (h : Good v y) :
    Good (fun n => P n (v n)) (Real.exp y) := by
  have bounds (n : ℕ) : 0 ≤ (P n (v n) : ℝ) ∧ (P n (v n) : ℝ) ≤ Real.exp y := by
    obtain ⟨hx, hxy⟩ := h.1 n
    rw [cast_P]
    exact ⟨sum_nonneg (fun _ _ => by positivity),
      (Real.sum_le_exp_of_nonneg hx _).trans (Real.exp_le_exp.mpr hxy)⟩
  refine ⟨bounds, ?_⟩
  have ht := ((Real.summable_pow_div_factorial (y^2)).tendsto_atTop_zero.mul_const y).mul_const
    (Real.exp y)
  have hupper := (h.2.const_mul (Real.exp y)).add ht
  simp only [mul_zero, zero_mul, add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (bounds n).2)) (fun n => ?_)
  dsimp only
  rw [cast_P]
  have hdiff := mul_le_mul_of_nonneg_left (exp_diff (v n) y)
    (Nat.cast_nonneg (α := ℝ) n.factorial)
  have htail := tail_bound n (h.1 n).1 (h.1 n).2
  linarith

end OMA.Tower159825

open OMA.Tower159825

theorem OMA.solution : OMA.R_oeis_a159825_R2_H1_R1.H2 := by
  have start : Good (fun _ => 1) 1 := by
    constructor
    · simp
    · simp
  have h := start.step.step.step
  filter_upwards [h.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with n hn
  rw [abs_sub_comm, ← mul_sub, abs_of_nonneg]
  · exact hn
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h.1 n).2)
