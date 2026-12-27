import OMAReductions.R_Erdos420_erdos_420_parts_i_R2_H2_R1

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R2_H2_R1.H1 := by
  intro m p hp hd
  let e := m.factorial.factorization p
  let r := m.factorial / p ^ e
  have split : p ^ e * r = m.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have cop : p.Coprime r := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero _)
  have count (k : ℕ) : σ 0 (p ^ k * r) = (k + 1) * σ 0 r := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left k),
      ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  have old : σ 0 m.factorial = (e + 1) * σ 0 r := split ▸ count e
  have dvd : p ^ (e + 1) * r ∣ (m + 1).factorial := by
    rw [pow_succ', mul_assoc, split, Nat.factorial_succ]
    exact Nat.mul_dvd_mul hd (dvd_refl _)
  have gain : σ 0 r ≤ σ 0 (m + 1).factorial - σ 0 m.factorial := by
    have h : σ 0 (p ^ (e + 1) * r) ≤ σ 0 (m + 1).factorial := by
      simp only [ArithmeticFunction.sigma_zero_apply]
      exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero _) dvd)
    rw [count, add_mul, one_mul, ← old] at h
    omega
  have exp : e + 1 ≤ (m + 1).factorial.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
      (dvd_trans (dvd_mul_right _ _) dvd)
  have weight : p * (e + 1) ≤ 2 * (m + 1) := by
    calc
      _ ≤ (2 * (p - 1)) * (m + 1).factorial.factorization p :=
        Nat.mul_le_mul (by have := hp.two_le; omega) exp
      _ ≤ _ := by
        rw [mul_assoc, Nat.sub_one_mul_factorization_factorial hp]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [old] at gain
  rw [old, ← mul_assoc]
  exact Nat.mul_le_mul weight gain
