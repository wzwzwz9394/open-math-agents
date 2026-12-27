import OMAReductions.R_Erdos396_erdos_396_R38_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38_H2_R1.H1 := by
  intro m n p r hmn hp hm hd
  rw [Nat.factorization_choose hp hmn (Nat.lt_succ_self (Nat.log p n)),
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨_, carry⟩ := Finset.mem_filter.mp hi
  change p ^ i ≤ m % p ^ i + (n - m) % p ^ i at carry
  have lower : m % p ^ i ≤ n % p ^ i := by
    rcases le_total i r with hir | hri
    · have hz := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p hir) hd)
      rw [Nat.add_mod] at hz
      have h := Nat.mod_lt m (pow_pos hp.pos i)
      by_contra! hlt
      have hpos := Nat.zero_le (n % p ^ i)
      rw [Nat.mod_eq_of_lt (show 1 < p ^ i by omega),
        Nat.mod_eq_of_lt (show n % p ^ i + 1 < p ^ i by omega)] at hz
      exact Nat.succ_ne_zero _ hz
    · have hz := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, ← Nat.mod_mod_of_dvd n (pow_dvd_pow p hri)] at hz
      by_contra! hlt
      have h := Nat.mod_le m (p ^ i)
      have hpos := Nat.zero_le (n % p ^ i)
      rw [Nat.mod_eq_of_lt (show n % p ^ i < p ^ r by omega),
        Nat.mod_eq_of_lt (show 1 < p ^ r by omega),
        Nat.mod_eq_of_lt (show n % p ^ i + 1 < p ^ r by omega)] at hz
      exact Nat.succ_ne_zero _ hz
  have he := @Nat.add_mod_eq_sub m (n - m) (p ^ i)
  rw [Nat.add_sub_of_le hmn, if_neg (not_lt.mpr carry)] at he
  have h := Nat.mod_lt (n - m) (pow_pos hp.pos i)
  omega
