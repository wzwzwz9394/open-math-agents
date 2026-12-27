import OMAReductions.R_oeis_a317058_R1_H2_R1_H2_R2

-- Step oeis-a317058.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a317058.R1.H2.R1.H2.R2
-- Credit: @benfavre
-- H1 := ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m → Even m →     ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))
-- Write m = k + k. Then k > 1, and k is odd since m is squarefree, so q = minFac k is an odd prime
-- dividing m. Then q - 1 is even and divides the odd number m - 1: contradiction.

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H1
  intro m hm hnp hsf he h
  obtain ⟨k, rfl⟩ := he
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnp Nat.prime_two
  have hq := Nat.minFac_prime hk1
  have hqk := Nat.minFac_dvd k
  have hodd : ¬ 2 ∣ k.minFac := by
    intro h2
    obtain ⟨j, hj⟩ := dvd_trans h2 hqk
    have hu := hsf 2 ⟨j, by omega⟩
    rw [Nat.isUnit_iff] at hu
    omega
  have hdvd := (h _ hq (dvd_trans hqk ⟨2, by omega⟩)).1
  have h2 : 2 ∣ k.minFac - 1 := by
    have := hq.two_le
    omega
  have := dvd_trans h2 hdvd
  omega
