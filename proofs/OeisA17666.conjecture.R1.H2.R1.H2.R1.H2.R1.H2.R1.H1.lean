import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred
-- Source: https://oeis.org/A017666
-- The product of seven distinct odd prime divisors is at least 3^7.
theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p e m hn hn' hodd _ hcard
  have lower (r : ℕ) (hr : r ∈ n.primeFactors) : 3 ≤ r := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 := hp.two_le
    obtain ⟨a, ha⟩ := hodd
    by_cases h : r = 2
    · rw [h] at hd
      omega
    · omega
  have h : 3 ^ 7 ≤ n := by
    calc
      3 ^ 7 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) hcard
      _ = ∏ _r ∈ n.primeFactors, (3 : ℕ) := by simp
      _ ≤ ∏ r ∈ n.primeFactors, r := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) lower
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  exact (Nat.not_le_of_lt (by decide : 300 < 3 ^ 7) (Nat.le_trans h hn)).elim
