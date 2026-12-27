import OMAReductions.R_oeis_a256438_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a256438_R1_H1_R1.H1 := by
  intro n hle hodd ⟨r, hr⟩
  subst hr
  have hr10 : r ≤ 10 := by nlinarith
  rcases hodd with ⟨k, hk⟩
  interval_cases r
  · omega
  · rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]; decide +kernel
  · omega
  · rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]; decide +kernel
  · omega
  · rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]; decide +kernel
  · omega
  · rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]; decide +kernel
  · omega
  · rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]; decide +kernel
  · omega
