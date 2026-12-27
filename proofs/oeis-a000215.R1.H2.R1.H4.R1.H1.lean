import OMAReductions.R_oeis_a000215_R1_H2_R1_H4_R1

-- Step oeis-a000215.R1.H2.R1.H4.R1.H1: vacuous window: n <= 300 contradicts the lower bound 10000 on (a multiple of) n.

theorem OMA.solution : OMA.R_oeis_a000215_R1_H2_R1_H4_R1.H1 := by
  intro n p q h0
  intros
  exfalso
  have hb : (300 : ℕ) < 10000 := by decide +kernel
  omega
