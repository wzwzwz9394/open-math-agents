import OMAStatements.S_oeis_a350050
import Mathlib

-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)

open OMA.S_oeis_a350050 Polynomial Finset
theorem S (n : ℕ) : let u (i : ℕ) : ℚ := (n+1)/2-(i+1)
    ∑ i ∈ range n, |u i| = (2*n^2-1+(-1)^n)/8 ∧ ∑ i ∈ range n, u i^2 = n*(n^2-1)/12 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n h =>
    simp only [sum_range_succ' _ (n+1), sum_range_succ _ n]
    grind
theorem K n (h : 1 < n) (c e : ℚ) (i : e^2 = 1) : let v (i : Fin n) := c+e*|((n:ℚ)+1)/2-((i:ℕ)+1)|
    let M := Matrix.of fun i j => v i+v j
    |M.charpoly.coeff (n-2)| = a n ∧ ∀ k, 2 < k → k ≤ n → M.charpoly.coeff (n-k) = 0 := by
  intro v M
  rw [show M = (Matrix.of (![v ·, 1]))*Matrix.of ![1, v] by ext; simp [M, Matrix.mul_apply], Matrix.charpoly_mul_comm_of_le _ _ (by simpa), Matrix.charpoly_fin_two]
  have := S n
  have q x : (c+e*|x|)*(c+e*|x|) = c*c+2*c*e*|x|+x^2 := by grind
  have g : (2:ℚ) ≤ n := mod_cast h
  have j := neg_one_pow_eq_or ℚ n
  refine ⟨(abs_eq (by obtain h | h := j <;> simp [a] <;> nlinarith [sq_nonneg (n^2-4:ℚ)])).2 (.inr ?_), ?_⟩
  · simp [sum_range] at this
    simp [coeff_X_pow_mul', Matrix.det_fin_two, Matrix.vecMul, dotProduct, v, q, sum_add_distrib, ← mul_sum, this, a]
    cases j <;> grind
  · simp [coeff_X_pow_mul']
    grind
theorem OMA.solution : type_of% @OMA.S_oeis_a350050.main := by
  intro n h
  constructor <;> [convert K n h (n/2) (-1) (by simp); convert K n h ((n%2:ℕ)/2) 1 (by simp)] <;> ext <;> simp [A, B] <;> ring
