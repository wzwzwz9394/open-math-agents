import OMAReductions.R_oeis_a007366_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n he hcop _ _ _
  rcases he with ⟨k, rfl⟩
  have h2 : 2 ∣ k + k := ⟨k, (Nat.two_mul k).symm⟩
  have hg : 2 ∣ Nat.gcd (k + k) 30 := Nat.dvd_gcd h2 (by decide)
  rw [hcop.gcd_eq_one] at hg
  exact absurd hg (by decide)
