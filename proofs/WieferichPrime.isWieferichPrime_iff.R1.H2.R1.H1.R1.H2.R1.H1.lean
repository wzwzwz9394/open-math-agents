import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1_H2_R1

-- Step WieferichPrime.isWieferichPrime_iff.R1.H2.R1.H1.R1.H2.R1.H1: vacuous window: p <= 300 contradicts the lower bound 2 ^ 64 on (a multiple of) p.

theorem OMA.solution : OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p e q h0
  intros
  exfalso
  have hb : (300 : ℕ) < 2 ^ 64 := by decide +kernel
  omega
