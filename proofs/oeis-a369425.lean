import OMAStatements.S_oeis_a369425
import Mathlib

open OMA.S_oeis_a369425 PowerSeries Finset
theorem g : invOneSub*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℤ
noncomputable def G j := ((1+X)*invOneSub)^(j-1)*invOneSub
theorem L l m : A142978 (l+1) m = coeff l (∑ j ∈ Icc 1 m, G j) := by
  have r m : G (m+1) = X*(G (m+1) + 2*∑ j ∈ Icc 1 m, G j) + 1 := by
    induction' m with m h <;> simp [G, sum_Icc_succ_top] at * <;> grind [g]
  induction' m with m i generalizing l
  · simp [A142978]
    grind [sum_eq_zero]
  have s l := congr(coeff l $(r m))
  induction' l with l h
  · have := i 0
    have := s 0
    simp [A142978, sum_Icc_succ_top] at *
    grind
  have := s (l+1)
  have := sum_choose_succ_mul (fun i _ => ((m+i).choose (l+1) : ℤ)) l
  simp [A142978, two_mul, sum_Icc_succ_top, add_right_comm _ 1, Nat.choose_succ_succ _ (l+1), mul_add, sum_add_distrib] at *
  grind
theorem B n N (h : n ≤ N) : b n = ∑ j ∈ Icc 1 N, coeff n (X^(j*(j+1)/2)*invOneSub*G j) := by
  simp_rw [coeff_mul _ (_*_), Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  simp [b, L, invOneSub, coeff_X_pow_mul', ← sum_filter, sum_sigma']
  congr 1
  ext ⟨k, j⟩
  have := @Nat.mul_le_mul_left 2 (j+1) j
  have ⟨r, h⟩ := Nat.even_mul_succ_self j
  have := @Nat.le_sqrt (2*j+1) (1+8*k)
  grind [A003056]
theorem OMA.solution : type_of% @OMA.S_oeis_a369425.main := by
  rintro (_ | _ | n) h
  · omega
  · simp [a, b, invOneSub, A142978, A003056]
    norm_num
  rw [B _ _ le_rfl, B (n+2-2) (n+2) (by simp)]
  simp_rw [a, ← sum_sub_distrib, Nat.add_sub_cancel, ← coeff_X_pow_mul _ 2 n, ← map_sub]
  congr! 2 with j h
  cases j <;> grind [G, g]
