import OMAReductions.R_oeis_a351538_R2_H2_R1

open OMA.S_oeis_a351538

private theorem uniqueCandidate :
    ∀ m : Fin 75, 3 ≤ (2*m.val+1).primeFactors.card → m.val = 52 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a351538_R2_H2_R1.H1 := by
  intro k hk h hc
  have := h.1
  have e := uniqueCandidate ⟨k/4, by omega⟩ (by dsimp; rwa [show 2*(k/4)+1 = k/2 by omega])
  change k/4 = 52 at e
  have eq : k = 210 := by omega
  subst k
  have s := h.2.1
  rw [sigma, ArithmeticFunction.sigma_one_apply] at s
  exact (by decide +kernel : (∑ d ∈ Nat.divisors 210, d) % 4 ≠ 2) s |>.elim
