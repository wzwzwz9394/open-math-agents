import OMAReductions.R_oeis_a228947_R1_H3_R3_H1_R1

-- Step oeis-a228947.R1.H3.R3.H1.R1.H1: vacuous window: an odd m <= 300 has fewer than 4 prime factors (the least odd number with 4 is 3*5*7*11 = 1155); kernel check.

set_option maxRecDepth 100000 in
private theorem few : ∀ m : ℕ, m ≤ 300 → m % 2 = 1 → m.primeFactors.card < 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a228947_R1_H3_R3_H1_R1.H1 := by
  intro m hm hodd h4
  intros
  exfalso
  have := few m hm (Nat.odd_iff.mp hodd)
  omega
