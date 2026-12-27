import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1_H2_R1.H1 := by
  intro s f k m h
  rw [← pow_mul, sum_mul]
  refine sum_le_sum fun p hp => ?_
  calc
    ∑ a ∈ range p, (f p a) ^ (2 * m) ≤ ∑ _a ∈ range p, k ^ (2 * m) :=
      sum_le_sum fun a ha => Nat.pow_le_pow_left (h p hp a ha) _
    _ = p * k ^ (2 * m) := by rw [sum_const, card_range, smul_eq_mul]
