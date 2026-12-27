import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H1_R1

/-!
# Proof of Erdos317.erdos_317.variants.claim2.R1.H2.R1.H1.R1.H1

For `u ≥ 3`, the hypothesis `u = 2` is impossible, so the eventually-quantified
implication holds vacuously on `Filter.eventually_ge_atTop 3`.
-/

theorem OMA.solution : OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R1_H1_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 3] with u hu _ h2
  omega
