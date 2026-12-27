import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R4

/-!
The order of the negative power divides both the odd prime power and
the order of the multiplicative group. Their gcd is one.
-/

-- Credit: @qwe75983 with OpenAI Codex
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R4.H1 := by
  intro p q r m k hp _ hq hq2 hd h
  let : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime q (p - 1) := by
    refine hq.coprime_iff_not_dvd.mpr fun hd' => ?_
    have h2 : q ∣ 2 := by
      have he := Nat.dvd_sub hd hd'
      rwa [show p+1-(p-1) = 2 by have := hp.two_le; omega] at he
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hq.two_le
    omega
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_mul] at h
  let x : ZMod p := -((r : ZMod p)^m)
  have hpow : x^(q^k) = 1 := by
    have ho : Odd (q^k) := (hq.odd_of_ne_two hq2).pow
    unfold x
    rw [ho.neg_pow]
    linear_combination -h
  have hx : x ≠ 0 := by
    intro he
    rw [he, zero_pow (pow_ne_zero k hq.ne_zero)] at hpow
    exact zero_ne_one hpow
  have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (ZMod.orderOf_dvd_card_sub_one hx)
  rw [(hc.pow_left k).gcd_eq_one] at hdiv
  have h1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  rw [pow_one] at h1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  unfold x at h1
  linear_combination -h1
