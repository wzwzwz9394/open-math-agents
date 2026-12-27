import OMAReductions.R_mse_1065941_R1_H2_R1

theorem OMA.solution : OMA.R_mse_1065941_R1_H2_R1.H1 := by
  intro n hn ho h1 hs h3 ht
  by_contra hp
  let p := n.minFac
  let q := n / p
  have he : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hc : p.Coprime q := Nat.coprime_of_squarefree_mul (he.symm ▸ hs)
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hodd : n % 2 = 1 := Nat.odd_iff.mp ho
  have h5 : 5 ≤ p := by
    have hd : p ∣ n := Nat.minFac_dvd _
    have h2 := hpp.two_le
    have h4 : p ≠ 4 := by
      intro e
      rw [e] at hpp
      exact (by decide : ¬ Nat.Prime 4) hpp
    have h3' : p ≠ 3 := fun e => h3 (e ▸ hd)
    have h2' : p ≠ 2 := by
      intro e
      rw [e] at hd
      omega
    omega
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hp
  have hp18 : p < 18 := by
    by_contra! h18
    have : 18 * 18 ≤ n := he ▸ Nat.mul_le_mul h18 (h18.trans hpq)
    omega
  have hq61 : q < 61 := by
    have : 5 * q ≤ n := he ▸ Nat.mul_le_mul_right q h5
    omega
  rw [← he] at hodd h3 hn
  have h : ∀ b : Fin 61,
      p ≤ b.val → p * b.val ≤ 300 →
      p * b.val % 2 = 1 → ¬ 3 ∣ p * b.val →
      p.Coprime b.val → ¬ 25 ∣ b.val → ¬ 49 ∣ b.val →
      b.val.Prime ∧ ¬ (p - 1) * (b.val - 1) ∣ p * b.val - 1 := by
    interval_cases p <;> norm_num at hpp <;> decide +kernel
  have hsq : Squarefree q := Squarefree.squarefree_of_dvd (show q ∣ n from ⟨p, by rw [← he, mul_comm]⟩) hs
  have h25 : ¬ 25 ∣ q := Nat.squarefree_iff_prime_squarefree.mp hsq 5 (by decide)
  have h49 : ¬ 49 ∣ q := Nat.squarefree_iff_prime_squarefree.mp hsq 7 (by decide)
  obtain ⟨hq, hd⟩ := h ⟨q, hq61⟩ hpq hn hodd h3 hc h25 h49
  apply hd
  rw [← Nat.totient_prime hpp, ← Nat.totient_prime hq, ← Nat.totient_mul hc, he]
  exact ht
