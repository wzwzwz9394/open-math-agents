import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1_H4_R1

-- Credit: @maymeridian

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n p q r s t hn _ _ _ _ hfac
  have small : ∀ x : Fin 301, x.val.primeFactors.card < 7 := by decide +kernel
  have bound : n.primeFactors.card < 7 := small ⟨n, by omega⟩
  have size : n.primeFactors.card = 7 := by
    simpa only [Finset.length_sort, List.length_cons, List.length_nil] using
      congrArg List.length hfac
  omega
