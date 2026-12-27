import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1

open Polynomial

private theorem residueCheck : (List.range 301).all (fun p =>
    !decide p.Prime || p == 2 || (2 ^ p - 2) % (p ^ 2) != 0) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro p j hp prime htwo hj he
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have ev := congrArg (fun P : Polynomial (ZMod (p ^ 2)) => P.eval (-1)) hf
  have even : Even (2 ^ j) := even_two.pow_of_ne_zero (by omega)
  have odd := prime.odd_of_ne_two htwo
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, even.neg_one_pow, odd.neg_one_pow,
    sub_self, zero_mul] at ev
  rw [show (-1 : ZMod (p^2)) - 1 = -2 by rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two],
    odd.neg_pow, sub_eq_zero, neg_inj] at ev
  have hp2 : 2 ≤ 2 ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) prime.one_lt.le
  have h := List.all_eq_true.mp residueCheck p (List.mem_range.mpr (Nat.lt_succ_of_le hp))
  have dvd : p^2 ∣ 2^p - 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hp2, Nat.cast_pow, Nat.cast_ofNat, sub_eq_zero]
    exact ev
  simp [prime, htwo, Nat.mod_eq_zero_of_dvd dvd] at h
