import OMAStatements.S_oeis_a007223
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a007223 Finset

theorem mid (n) : (2*n).choose (n+1) = n*catalan n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
  rw [Nat.choose_succ_right_eq,show 2*n-n=n by omega,mul_assoc,mul_comm (catalan n),
    succ_mul_catalan_eq_centralBinom,Nat.centralBinom_eq_two_mul_choose,mul_comm]

-- Split off the endpoints of the Catalan convolution. Two adjacent
-- binomial identities give the remaining sum without any division.
theorem inner (n : ℕ) (hn : 1 ≤ n) : 2*(2*n).choose (n+2) =
    n * ∑ k ∈ Icc 1 (n-1), catalan k * catalan (n-k) := by
  have s := catalan_succ n
  rw [Fin.sum_univ_eq_sum_range (fun k => catalan k * catalan (n-k)),
    sum_range_succ,show range n = insert 0 (Icc 1 (n-1)) by ext k; simp; omega,
    sum_insert (by simp),catalan_zero,Nat.sub_self,catalan_zero,Nat.sub_zero,mul_one,one_mul] at s
  have c := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom,← succ_mul_catalan_eq_centralBinom] at c
  have p : (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    nlinarith only [c]
  have h := Nat.choose_succ_right_eq (2*n) (n+1)
  rw [mid,show 2*n-(n+1)=n-1 by omega] at h
  rw [s] at p
  apply Nat.eq_of_mul_eq_mul_right (show 0<n+2 by omega)
  rw [mul_assoc,h]
  have j : n-1+1=n := by omega
  nlinarith only [congrArg (n*·) p,congrArg (fun z => n*catalan n*z) j]

theorem OMA.solution : type_of% @OMA.S_oeis_a007223.main := by
  intro n hn
  have b := congrArg (Nat.cast : ℕ → ℚ) (inner n hn)
  push_cast at b
  unfold a007223 catalanConj
  rw [show Nat.gcd (n+2) n = Nat.gcd 2 n by
        rw [Nat.gcd_comm,add_comm n 2,Nat.gcd_add_self_right,Nat.gcd_comm],
    div_eq_div_iff (by exact_mod_cast (by omega : n≠0)) (by decide)]
  by_cases h : 2 ∣ n
  · rw [if_pos h,Nat.gcd_eq_left h,show (2:ℕ).divisors={1,2} by decide,
      sum_pair (by decide : (1:ℕ)≠2)]
    obtain ⟨m,rfl⟩ := h
    rw [show 2*(2*m)/2=2*m by omega,show (2*m+2)/2=m+1 by omega,mid,
      show 2*m/2=m by omega]
    simp only [Nat.div_one,Nat.totient_one,Nat.totient_two,Nat.cast_one,one_mul]
    push_cast at *
    linarith only [b]
  · have g : Nat.gcd 2 n = 1 := Nat.prime_two.coprime_iff_not_dvd.mpr h
    simp [h,g]
    linarith only [b]
