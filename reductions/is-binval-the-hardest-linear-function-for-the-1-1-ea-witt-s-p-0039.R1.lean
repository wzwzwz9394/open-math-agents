import OMAStatements.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039

-- Credit: @bigdegenenergy

namespace OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1

open OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039 (tail linear binVal)

/-
Certificate for the small-cube step (not needed for the combination proof):
* In dimension one, mutation always proposes the complement, so every start
  has reached the optimum by time one. In dimension two, each offspring is
  uniform conditional on its parent. From any nonoptimal parent, exactly the
  optimal offspring hits the optimum, so the survival tail is (3/4)^(t+1).
* In dimension three, coordinate permutations preserve the mutation law and
  uniform initialization. For sorted weights a ≤ b ≤ c, subtract the common
  bits when comparing fitnesses. Positivity then reduces all comparisons to
  comparisons among a, b, c and the comparison of c with a+b. This gives
  the eight weak orders in the table below, with ties included.
* Index the transient states by bit masks 0 through 6. Form M by adding
  2^(3-d(x,y)) to the entry (x,z) for each offspring y, where d is Hamming
  distance and z is y if accepted and x otherwise. Omit z = 7. If B is the
  matrix for (1,2,4), the difference of the two survival tails is
  D(t)/(8 * 27^t), where D(t) = 1ᵀ (B^t - M^t) 1.
* Here are the roots, with multiplicity, of an annihilating polynomial for
  each M. The two nonintegral roots are 17 ± sqrt(2).
       (1,1,1) : 8, 10, 10, 16, 17, 17, 23
       (2,2,3) : 8, 10, 14, 16, 19, 19, 23
       (1,1,2) : 8, 10, 14, 17-sqrt(2), 17+sqrt(2), 19, 23
       (1,1,3) : 8, 10, 14, 17, 18, 19, 23
       (1,2,2) : 8, 12, 12, 16, 17, 21, 23
       (2,3,4) : 8, 12, 14, 16, 19, 21, 23
       (1,2,3) : 8, 12, 14, 17-sqrt(2), 17+sqrt(2), 21, 23
       (1,2,4) : 8, 12, 14, 17, 18, 21, 23
  Sort the combined lists for B and M, and put D₀ = D and
  Dⱼ₊₁(t) = Dⱼ(t+1) - rⱼ Dⱼ(t) for the successive roots rⱼ. Direct
  matrix multiplication verifies annihilation, hence D₁₄ = 0. The
  initial values Dⱼ(0) for j < 14 are nonnegative in all eight cases,
  as checked by exact arithmetic in ℤ[sqrt(2)] using D(0), …, D(14).
  Working backwards in j, Dⱼ(t+1) = rⱼ Dⱼ(t) + Dⱼ₊₁(t) and rⱼ ≥ 0
  propagate nonnegativity from Dⱼ(0) to all t.
-/

/-- The small-cube case, including every weak order arising from positive weights. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (t : ℕ), 1 ≤ n → n ≤ 3 → (∀ i, 0 < w i) →
    tail (linear w) (1 / n) t ≤ tail (binVal (n := n)) (1 / n) t

/-- The remaining dimensions, with the same mutation rate and tie rule. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (t : ℕ), 4 ≤ n → (∀ i, 0 < w i) →
    tail (linear w) (1 / n) t ≤ tail (binVal (n := n)) (1 / n) t

theorem main : H1 → H2 →
    type_of% @OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039.main := by
  intro hsmall hlarge n w t hn hw
  by_cases h : n ≤ 3
  · exact hsmall n w t hn h hw
  · exact hlarge n w t (by omega) hw

end OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1
