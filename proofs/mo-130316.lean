import OMAStatements.S_mo_130316

theorem OMA.solution : type_of% @OMA.S_mo_130316.main := fun a b n ha hb h => by
  have := Nat.prime_three.dvd_of_dvd_pow (m := 2) (n := b)
  have : 3 ^ a % 2 = 1 := by simp [Nat.pow_mod]
  have := dvd_pow_self 3 ha.ne'
  have := dvd_pow_self 2 hb.ne'
  omega
