import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H1_R1

-- Step Erdos828.erdos_828.variants.lehmer_conjecture.R1.H1.R2.H1.R1.H1: m + c = 2 φ(m) fixes c = 2 φ(m) - m, and then p - 1 = (m - 1) / c. The kernel checks
-- every m ≤ 300: only m = 15 and m = 255 pass the divisibility and prime-factor conditions,
-- and there c = 1, so p = m, which is not prime.

private theorem key : ∀ m < 301, (1 < m ∧ 0 < 2 * m.totient - m ∧ (2 * m.totient - m) ∣ m - 1 ∧
    ∀ q ∈ m.primeFactors, q < (m - 1) / (2 * m.totient - m) + 1) → m = 15 ∨ m = 255 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro m p c hm h1 _ hp hq hc heq h
  have hc' : c = 2 * m.totient - m := by omega
  subst hc'
  have hdvd : (2 * m.totient - m) ∣ m - 1 := ⟨p - 1, by rw [heq, Nat.mul_comm]⟩
  have hp1 : (m - 1) / (2 * m.totient - m) + 1 = p := by
    rw [heq, Nat.mul_div_cancel _ hc]
    have := hp.two_le
    omega
  have hk := key m (by omega) ⟨h1, hc, hdvd, fun q hq' => hp1 ▸ hq q hq'⟩
  rcases hk with rfl | rfl
  · have ht : Nat.totient 15 = 8 := by decide +kernel
    rw [ht] at heq
    have : p = 15 := by omega
    subst this
    exact absurd hp (by norm_num)
  · have ht : Nat.totient 255 = 128 := by decide +kernel
    rw [ht] at heq
    have : p = 255 := by omega
    subst this
    exact absurd hp (by norm_num)
