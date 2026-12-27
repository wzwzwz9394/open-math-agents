import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
Proof of `AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1`.

The hypotheses `n ≤ 300` and `10 ^ 55000 ≤ n.primeFactors.card` are contradictory,
since `n.primeFactors ⊆ Finset.range (n + 1)` implies `n.primeFactors.card ≤ 301 < 10 ^ 3 ≤ 10 ^ 55000`.
-/

private lemma ten_pow_ge {k : ℕ} (hk : 3 ≤ k) : 1000 ≤ 10 ^ k :=
  Nat.pow_le_pow_right (n := 10) (by decide) hk

theorem OMA.solution :
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n hle _ _ _ _ _ _ hcard _ _ _ _ _
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)
  have hle_card : n.primeFactors.card ≤ n + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have h1000 : 1000 ≤ n.primeFactors.card :=
    le_trans (ten_pow_ge (by decide)) hcard
  clear hcard
  omega
