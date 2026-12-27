import OMAReductions.R_mo_468771_R1_H1_R1

-- Credit: @jacobtop-tcg
-- Credit: @xterLeVrai (shortening)

theorem OMA.solution : OMA.R_mo_468771_R1_H1_R1.H1 := by
  intro n h hn hpow
  -- For this entire progression the least prime factor already suffices.
  have htest : ∀ i : Fin 9, let m := 36 * i.val + 7; ¬ m.minFac ^ 2 ∣ m := by decide +kernel
  have hbad := htest ⟨n / 36, by omega⟩
  change ¬ (36 * (n / 36) + 7).minFac ^ 2 ∣ 36 * (n / 36) + 7 at hbad
  rw [show 36 * (n / 36) + 7 = n by omega] at hbad
  exact hbad (hpow.1.2 _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n))
