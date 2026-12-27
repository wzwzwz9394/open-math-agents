import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

private theorem index_dvd_factorial {m d : ℕ} (hm : 0 < m) (hd : m.totient ≤ d) :
    m ∣ (2 * d + 1).factorial := by
  apply (Nat.factorization_prime_le_iff_dvd hm.ne' (Nat.factorial_ne_zero _)).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
  apply Nat.dvd_factorial (pow_pos hp.pos _)
  generalize hk : m.factorization p = k
  cases k with
  | zero => simp
  | succ k =>
    have hdiv : p ^ (k + 1) ∣ m :=
      (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
    have hφ := (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hdiv)).trans hd
    rw [Nat.totient_prime_pow_succ hp] at hφ
    have hp2 := hp.two_le
    calc
      p ^ (k + 1) = p ^ k * p := pow_succ _ _
      _ ≤ p ^ k * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (p ^ k * (p - 1)) := by ring
      _ ≤ (2 * d + 1) := by omega

theorem bounded_period : H1 := by
  rintro p z hp hz ⟨n, hn, hzpow⟩
  have hm : 0 < orderOf z := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hzpow⟩)
  have hprim := IsPrimitiveRoot.orderOf z
  have hdvd : minpoly ℤ z ∣ p := by
    apply minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hm)
    simpa [aeval_def] using hz
  have hdegree : (orderOf z).totient ≤ p.natDegree :=
    hprim.totient_le_degree_minpoly.trans (natDegree_le_of_dvd hdvd hp)
  exact (hprim.pow_eq_one_iff_dvd _).mpr (index_dvd_factorial hm hdegree)

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.bounded_period
