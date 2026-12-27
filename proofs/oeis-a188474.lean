import OMAStatements.S_oeis_a188474
import Mathlib

open OMA.S_oeis_a188474 Finset PowerSeries Nat
theorem d {D : ℚ⟦X⟧} (h : D = X*(1+D)^2) (N j : ℕ) : N*coeff N (D^j) = j*((2*N).choose (N+j) : ℚ) := by
  induction N generalizing j with
  | zero => cases j <;> simp
  | succ N H =>
    rcases j with _ | j
    · simp
    rw [show D^(j+1) = X*(D^j+D^(j+1)+D^(j+1)+D^(j+1+1)) by linear_combination D^j*h, coeff_succ_X_mul]
    have a := add_one_mul_choose_eq (2*N) (N+j)
    have b := add_one_mul_choose_eq (2*N) (N+j+1)
    rw [show 2*(N+1) = 2*N+1+1 by ring, show N+1+(j+1) = N+j+1+1 by ring]
    simp only [choose_succ_succ', map_add] at *
    have p := H j
    have q := H (j+1)
    have r := H (j+1+1)
    rcases eq_or_ne N 0 with rfl | n
    · have : constantCoeff D = 0 := by rw [h]; simp
      cases j <;> simp [this]
    · qify at a b
      push_cast at *
      refine mul_left_cancel₀ (cast_ne_zero.2 n) ?_
      linear_combination (N+1)*(p+2*q+r)-a-b
theorem OMA.solution : type_of% @OMA.S_oeis_a188474.main := by
  intro n
  let D : ℚ⟦X⟧ := map (castRingHom ℚ) catalanSeries-1
  have h : D = X*(1+D)^2 := by
    have := congrArg (map (castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simp at this
    linear_combination -this
  have z n : coeff (n+1) D = OMA.S_oeis_a188474.catalan (n+1) := by
    simp [D, catalan_eq_centralBinom_div]
    rfl
  have c : constantCoeff D = 0 := by rw [h]; simp
  clear_value D
  let A : ℚ⟦X⟧ := .mk fun n => A137398 n
  have R : A = X*(X+A+A+X*(A+A)+D*A) := by
    have t (f : ℕ → ℚ) n : ∑ x ∈ Icc 1 (n+1), f x = ∑ x ∈ range (n+1), f (x+1) := by
      rw [range_eq_Ico, sum_Ico_add' f 0 (n+1) 1]
      rfl
    ext (_ | _ | _ | _ | n)
    all_goals simp [A, coeff_X, coeff_mul _ D, sum_antidiagonal_eq_sum_range_succ_mk, A137398, c, t, sum_range_succ' _ (_+3)]
    · simp [sum_range_succ, A137398]
    · norm_num [sum_range_succ, c, A137398]
    · simp [z, sum_range_succ _ (n+2), sum_range_succ _ (n+1), A137398]
      ring
  have a : A = X*D*(1+2*A) := by
    apply mul_left_cancel₀ (show 1-2*X-2*X^2-X*D ≠ 0 from fun e => by simpa using congrArg constantCoeff e)
    linear_combination (1-2*X*D)*R-X*h
  have e M : A = ∑ j ∈ Icc 1 M, X^j*(C (2^(j-1))*D^j)+X^M*(C (2^M)*D^M*A) := by
    induction M with
    | zero => simp
    | succ M H =>
      rw [sum_Icc_succ_top (by simp)]
      simp [show C (2 : ℚ) = 2 from map_ofNat C 2] at *
      linear_combination H+2^M*(X*D)^M*a
  have := congrArg (coeff (n+2)) (e (n+2))
  simp [A, coeff_X_pow_mul', A137398, -map_pow] at this
  have h k (h : k ∈ range (n+1)) : T n k = _ := sum_subset (s₂ := Icc 1 (n+2)) (by grind) fun j _ _ => by
    rw [choose_eq_zero_of_lt (by grind : n+2-j < k+1)]
    simp
  rw [this, sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨N, i⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hj).2
  have b := d ‹_› N j
  rw [← i, two_mul, add_choose_eq, sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ _ (n+2), sum_range_succ' _ (n+1)] at b
  simp [choose_eq_zero_of_lt (by grind : N < n+2)] at b
  rw [if_pos (by grind), show n+2-j = N by omega]
  trans 2^(j-1)/N*(N*coeff N (D^j))
  · rw [b, mul_sum, mul_sum]
    exact sum_congr rfl fun k hk => by rw [show n+1-k = n-k+1 by grind]; ring
  · rcases eq_or_ne N 0 with rfl | _
    · simp [c, (by grind : j ≠ 0)]
    · field_simp
