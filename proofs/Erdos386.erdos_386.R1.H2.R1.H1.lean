import OMAReductions.R_Erdos386_erdos_386_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos386_erdos_386_R1_H2_R1.H1 := by
  intro s hs
  refine ⟨?_, Nat.primeFactors_prod hs⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    (fun p hp ↦ (hs p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
