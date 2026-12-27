import OMAStatements.S_oeis_a010049
import Mathlib

-- Shortening of eliayousf's original proof (PR #42351); first-solve credit retained.
-- Replacement credit: @AmfixXx.

open Polynomial OMA.S_oeis_a010049 Finset Complex
theorem OMA.solution : type_of% @OMA.S_oeis_a010049.main := by
  rintro (_ | m) hn z h
  · omega
  obtain ⟨c, k, e⟩ : ∃ c : ℝ, 0 < c ∧ (c:ℂ)^2 = 5/4 := ⟨√5/2, by simp, by norm_cast; norm_num [div_pow]⟩
  let p : ℂ := 1/2+c
  let q : ℂ := 1/2-c
  let L := (2*c) • (leval p + leval q) ∘ₗ derivative + 3 • (leval p - leval q)
  have A n : 10*c*a (n+1) = L (X^(n+1)) ∧ 2*c*n.fib = p^n - q^n := by
    induction n using Nat.twoStepInduction <;> simp [L, a, Nat.fib_add_two] at * <;> (try constructor) <;> grind
  have E : 10*c*(F2neg (m+1)).eval z = L ((-C z+X)^(m+1)) := by
    simp [F2neg, add_pow, eval_finset_sum, mul_sum]
    congr! 1 with k
    rcases m+1-k with _ | j <;> simp [L, a, derivative_pow] at A ⊢
    linear_combination (m+1).choose k*(-z)^k*(A j).1
  simp [h, L, derivative_pow] at E
  by_contra i
  have : 0 < c*(2*m+5) := by positivity
  have := congr(normSq $(show (p-z)^m*(3*(p-z)+2*c*(m+1)) = (q-z)^m*(3*(q-z)-2*c*(m+1)) by linear_combination -E))
  simp at this
  simp [normSq_apply, p, q] at this
  obtain i | i := Ne.lt_or_gt i
  symm at this
  all_goals apply (mul_lt_mul' (pow_le_pow_left₀ _ _ m) _ _ (pow_pos _ m)).ne this <;> nlinarith
