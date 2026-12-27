import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1`.

This case is vacuous: every prime factor of `m` is at most `m`, so
`m.primeFactors ⊆ Finset.range (m + 1)` and hence `m.primeFactors.card ≤ m + 1 ≤ 301`,
contradicting `994 ≤ m.primeFactors.card`.
-/

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m k hm _ _ _ _ _ hcard _ _ _ _
  have hsub : m.primeFactors ⊆ Finset.range (m + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have hle : p ≤ m := Nat.le_of_mem_primeFactors hp
    omega
  have hle_card : m.primeFactors.card ≤ m + 1 :=
    (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  omega
