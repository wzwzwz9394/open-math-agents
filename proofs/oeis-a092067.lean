import OMAStatements.S_oeis_a092067

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a092067.lean#L15-L55 (via LTS Wiki)
open OMA.S_oeis_a092067 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092067.main := by
  intro n hn
  let S := {m : ℕ | 1 < m ∧ m ∣ n ^ m + 1}
  have hne : S.Nonempty := by
    rcases Nat.even_or_odd n with he | ho
    · exact ⟨n + 1, by omega, by simpa using Odd.nat_add_dvd_pow_add_pow n 1 he.add_one⟩
    · exact ⟨2, by decide, ho.pow.add_one.two_dvd⟩
  let m := sInf S
  obtain ⟨hm, hd⟩ : 1 < m ∧ m ∣ n ^ m + 1 := Nat.sInf_mem hne
  have hp := Nat.minFac_prime hm.ne'
  have hs : (-1 : ZMod m.minFac) ^ m = -1 := by
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, (Nat.minFac_eq_two_iff m).2 he.two_dvd]
      decide
    · exact ho.neg_one_pow
  have := Fact.mk hp
  have hpow : (-(n : ZMod m.minFac)) ^ m = 1 := by
    rw [← neg_one_mul, mul_pow, hs, neg_one_mul, neg_eq_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.minFac_dvd m).trans hd)
  have hc := Nat.coprime_of_lt_minFac (Nat.sub_ne_zero_of_lt hp.one_lt) (Nat.sub_one_lt hp.ne_zero)
  have hx := (pow_eq_one_iff_of_coprime hc).mp ⟨hpow, ZMod.pow_card_sub_one_eq_one
    (IsUnit.of_pow_eq_one hpow (by omega)).ne_zero⟩
  change m.Prime
  refine Nat.prime_def_minFac.mpr ⟨hm, le_antisymm (Nat.minFac_le (by omega))
    (Nat.sInf_le (s := S) ⟨hp.one_lt, ?_⟩)⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.pow_card]
  exact neg_eq_iff_add_eq_zero.mp hx
