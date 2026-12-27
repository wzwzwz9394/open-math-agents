import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1

-- Step: since c > 0, p - 1 ≤ m - 1, so p ≤ m ≤ 300 and c = (m - 1) / (p - 1). The kernel checks
-- every m, p < 301 with p - 1 ∣ m - 1 and all prime factors of m below p: φ(m) never divides
-- m + c with quotient at least 3. (The only near miss, m = p = 2, fails the prime-factor guard.)

private theorem table : ∀ m < 301, ∀ p < 301,
    (1 < m ∧ 2 ≤ p ∧ (p - 1) ∣ (m - 1) ∧ ∀ q ∈ m.primeFactors, q < p) →
    ¬ ((m + (m - 1) / (p - 1)) % m.totient = 0 ∧ 3 ≤ (m + (m - 1) / (p - 1)) / m.totient) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro m p c k hm h1 _ hp hq hc heq hk h
  have hp2 := hp.two_le
  have hpm : p - 1 ≤ m - 1 := by rw [heq]; exact Nat.le_mul_of_pos_right _ hc
  have hcdef : (m - 1) / (p - 1) = c := by rw [heq, Nat.mul_div_cancel_left c (by omega)]
  have T := table m (by omega) p (by omega) ⟨h1, hp2, ⟨c, heq⟩, hq⟩
  rw [hcdef] at T
  apply T
  have htpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  rw [h]
  refine ⟨Nat.mul_mod_left k _, ?_⟩
  rw [Nat.mul_div_cancel k htpos]
  exact hk
