import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1
import Mathlib

-- Credit: @remuonageru

/-! Between consecutive multiples of p the factorial p-part is constant.
The binomial coefficient supplies exactly the missing p-part in each summand. -/

private lemma splitFactorial {r s n p : ℕ} (h : r + s = n) :
    n.factorial.factorization p =
      (n.choose s).factorization p + r.factorial.factorization p +
      s.factorial.factorization p := by
  have hs : s ≤ n := by omega
  have hc : n.choose s ≠ 0 := (Nat.choose_pos hs).ne'
  have he := Nat.choose_mul_factorial_mul_factorial hs
  rw [show n - s = r by omega] at he
  rw [← he, Nat.factorization_mul (mul_ne_zero hc (Nat.factorial_pos s).ne')
      (Nat.factorial_pos r).ne', Nat.factorization_mul hc (Nat.factorial_pos s).ne']
  simp only [Finsupp.add_apply]
  omega

theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.H1 := by
  intro ι _ A a _ recStep p _ hmul i n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact hmul i m
    cases n with
    | zero => exact (hd (dvd_zero _)).elim
    | succ n =>
      have hfac : (n+1).factorial.factorization p = n.factorial.factorization p := by
        rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _)
          (Nat.factorial_pos n).ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
      rw [hfac, recStep]
      apply Finset.dvd_sum
      intro t ht
      have h : t.1 + t.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
      rw [splitFactorial h, pow_add, pow_add]
      apply mul_dvd_mul
      · apply mul_dvd_mul
        · exact_mod_cast Nat.ordProj_dvd (n.choose t.2) p
        · exact ih t.1 (by omega) i
      · apply Finset.dvd_sum
        intro j _
        exact dvd_mul_of_dvd_right (ih t.2 (by omega) j) _
