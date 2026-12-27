import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R2

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R2.H1: hypothesis H1 of reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R2
-- Credit: @doncan-orozco
-- H1 := ∀ n : ℕ, 1 ≤ n → 1 + ∑ d ∈ n.divisors, d = 2 * n → AlmostPerfect n

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R2.H1 := by
  unfold OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R2.H1
  intro n _ h
  unfold AlmostPerfectNumbers.AlmostPerfect
  rwa [ArithmeticFunction.sigma_one_apply]

