import OMAReductions.R_Erdos396_erdos_396_R46_H2_R1

open Nat Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R46_H2_R1.H1 := by
  intro m n p hm hp hd
  have pos (i : ℕ) : 0 < p ^ i := pow_pos hp.pos _
  have rem (i : ℕ) (hi : i ≤ m) : n % p ^ i + 1 = p ^ i := by
    have h := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p hi).trans hd)
    rw [Nat.add_mod, Nat.add_mod_mod] at h
    have hl := Nat.mod_lt n (pos i)
    by_contra he
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact Nat.succ_ne_zero _ h
  have small (i : ℕ) : m % p ^ i ≤ n % p ^ i := by
    rcases le_total i m with hi | hi
    · have := rem i hi
      have := Nat.mod_lt m (pos i)
      omega
    · have h := Nat.mod_le (n % p ^ i) (p ^ m)
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)] at h
      have := rem m le_rfl
      have hpow := m.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le m)
      have := Nat.mod_le m (p ^ i)
      omega
  have hc : (n.choose m).factorization p = 0 := by
    rw [factorization_choose hp hm (Nat.lt_succ_self _), Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    obtain ⟨_, hi⟩ := mem_filter.mp h
    have e := Nat.add_mod m (n - m) (p ^ i)
    rw [Nat.add_sub_of_le hm, Nat.mod_eq_sub_mod hi] at e
    have hmod := Nat.mod_le (m % p ^ i + (n - m) % p ^ i - p ^ i) (p ^ i)
    have := small i
    have := Nat.mod_lt (n - m) (pos i)
    omega
  rw [descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (factorial_ne_zero _) (choose_pos hm).ne',
    Finsupp.coe_add, Pi.add_apply, hc, add_zero]
  refine (factorization_factorial_le_div_pred hp m).trans ((Nat.div_le_self _ _).trans ?_)
  rw [centralBinom_eq_two_mul_choose, factorization_choose hp (by omega)
    (show Nat.log p (2 * n) < Nat.log p (2 * n) + m + 1 by omega)]
  have size : (Ico 1 (m + 1)).card = m := by simp
  refine size.ge.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨ha, hb⟩ := mem_Ico.mp hi
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, by omega⟩, ?_⟩
  rw [show 2 * n - n = n by omega]
  have := rem i (by omega)
  have hpow : 2 ≤ p ^ i := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  omega
