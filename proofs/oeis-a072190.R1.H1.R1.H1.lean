import OMAReductions.R_oeis_a072190_R1_H1_R1


theorem OMA.solution : OMA.R_oeis_a072190_R1_H1_R1.H1 := by
  intro p hp hord
  by_cases hp2 : p = 2
  · subst hp2
    have h0 : (2 : ZMod 2) = 0 := by decide
    rw [h0, orderOf_zero] at hord
    omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  by_cases hgood : p % 8 = 3 ∨ p % 8 = 5
  · exact hgood
  exfalso
  have hbad : p % 8 = 1 ∨ p % 8 = 7 := by omega
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    omega
  letI : Fact p.Prime := ⟨hp⟩
  have hjac : jacobiSym 2 p = 1 := by
    rw [jacobiSym.mod_right 2 hodd]
    change jacobiSym 2 (p % 8) = 1
    rcases hbad with h | h <;> rw [h] <;> norm_num
  have hpow : (2 : ZMod p) ^ (p / 2) = 1 := by
    have hleg : ((jacobiSym 2 p : ℤ) : ZMod p) = (2 : ZMod p) ^ (p / 2) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
      norm_num
    rw [hjac] at hleg
    simpa using hleg.symm
  have hdvd : orderOf (2 : ZMod p) ∣ p / 2 := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf (2 : ZMod p) ≤ p / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

