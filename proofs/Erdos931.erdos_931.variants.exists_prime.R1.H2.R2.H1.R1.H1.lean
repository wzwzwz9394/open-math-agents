import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2_H1_R1

-- Step Erdos931.erdos_931.variants.exists_prime.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos931.erdos_931.variants.exists_prime.R1.H2.R2.H1.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2_H1_R1.H1 := by
  intro p q x _ _ hgap hp2 hbad
  rcases hbad with ⟨hx1, hx2, _⟩
  exact hgap 3 (by omega) (by omega) (by decide)
