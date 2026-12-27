import OMAStatements.S_oeis_a348749

open OMA.S_oeis_a348749 ArithmeticFunction

lemma shift_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    shift (m * n) = shift m * shift n := by
  unfold shift
  have hperm := (Nat.perm_primeFactorsList_mul hm hn).map
    (fun q => if q = 2 then 1 else prevPrime q)
  rw [hperm.prod_eq, List.map_append, List.prod_append]

lemma shift_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shift p = prevPrime p := by
  simp [shift, Nat.primeFactorsList_prime hp, hp2]

lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a348749.main := by
  constructor
  · rintro a b ⟨ha_odd, ha_lt⟩ ⟨hb_odd, hb_lt⟩ hcop
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    refine ⟨by rw [Nat.mul_mod, ha_odd, hb_odd], ?_⟩
    rw [shift_mul ha0 hb0, isMultiplicative_sigma.map_mul_of_coprime hcop,
      shift_mul (sigma_pos 1 a ha0).ne' (sigma_pos 1 b hb0).ne']
    nlinarith
  · intro hleg p hp hp2 hq
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    refine ⟨by rw [sq, Nat.mul_mod, hp_odd], ?_⟩
    have hshift_le : shift (p ^ 2) ≤ (p - 1) ^ 2 := by
      rw [sq, shift_mul hp.ne_zero hp.ne_zero, shift_prime hp (by omega), sq]
      exact Nat.mul_le_mul (Nat.findGreatest_le (p - 1)) (Nat.findGreatest_le (p - 1))
    obtain ⟨r, hr_prime, hr_gt, hr_lt⟩ := hleg (p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega] at hr_lt
    rw [sigma_one_prime_sq hp, shift_prime hq (by nlinarith)]
    exact hshift_le.trans_lt (hr_gt.trans_le (Nat.le_findGreatest (by omega) hr_prime))
