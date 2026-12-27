import OMAReductions.R_oeis_a228947_R1_H3_R3_H2_R1

-- Step oeis-a228947.R1.H3.R3.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

-- At most one distinct prime factor of an odd number is below five.
private theorem odd_four_factors {m : ℕ} (hm : Odd m) (hc : 4 ≤ m.primeFactors.card) :
    375 ≤ m := by
  have hpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hrad := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd m)
  have lower (s : Finset ℕ) (hs : s ⊆ m.primeFactors) (h3 : 3 ∉ s) :
      5 ^ s.card ≤ ∏ p ∈ s, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (hs hp)
    have hodd : Odd p := Odd.of_dvd_nat hm hdvd
    have hn : p ≠ 3 := fun h => h3 (h ▸ hp)
    have := hprime.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  by_cases h : 3 ∈ m.primeFactors
  · have he : 3 ≤ (m.primeFactors.erase 3).card := by
      rw [Finset.card_erase_of_mem h]
      omega
    calc
      375 = 5 ^ 3 * 3 := by decide
      _ ≤ 5 ^ (m.primeFactors.erase 3).card * 3 :=
        Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right (by decide) he)
      _ ≤ (∏ p ∈ m.primeFactors.erase 3, p) * 3 :=
        Nat.mul_le_mul_right 3 (lower _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _))
      _ = ∏ p ∈ m.primeFactors, p := Finset.prod_erase_mul _ _ h
      _ ≤ m := hrad
  · exact le_trans (show 375 ≤ 5 ^ 4 by decide)
      ((Nat.pow_le_pow_right (by decide) hc).trans ((lower m.primeFactors (Finset.Subset.refl _) h).trans hrad))

theorem OMA.solution : OMA.R_oeis_a228947_R1_H3_R3_H2_R1.H1 := by
  intro m hm hmax hc
  have := odd_four_factors hm hc
  omega
