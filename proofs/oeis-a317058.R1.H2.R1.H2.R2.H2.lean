import OMAReductions.R_oeis_a317058_R1_H2_R1_H2_R2

-- Step oeis-a317058.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a317058.R1.H2.R1.H2.R2
-- Credit: @benfavre
-- H2 := ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m → ¬ Even m → (m / m.minFac).Prime →     ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))
-- Proof: let p be the least prime factor of m and q = m / p, a prime. The condition at q gives
-- q ∣ m / q - 1 = p - 1, so q < p, while p ≤ q because p is the least prime factor of m.

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H2 := by
  unfold OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H2
  intro m hm _ _ _ hq h
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  have hp2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hqm : m / m.minFac ∣ m := Nat.div_dvd_of_dvd hpm
  have h2 := (h _ hq hqm).2
  rw [Nat.div_div_self hpm (by omega)] at h2
  have hle : m.minFac ≤ m / m.minFac := Nat.minFac_le_of_dvd hq.two_le hqm
  have := Nat.le_of_dvd (by omega) h2
  omega
