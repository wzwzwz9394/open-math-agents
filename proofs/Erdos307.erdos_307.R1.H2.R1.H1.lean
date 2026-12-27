import OMAReductions.R_Erdos307_erdos_307_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R1_H2_R1.H1 := by
  intro S n primes divides
  exact Finset.prod_primes_dvd n (fun p hp => (primes p hp).prime) divides
