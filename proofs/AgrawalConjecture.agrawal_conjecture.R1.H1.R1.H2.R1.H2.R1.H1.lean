import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Polynomial

private lemma zmod9_poly_nine : (9 : (ZMod 9)[X]) = 0 := by
  rw [← map_ofNat Polynomial.C 9, show (9 : ZMod 9) = 0 by decide, map_zero]

private lemma cube_add_three_mul_zmod9 (A B : (ZMod 9)[X]) :
    (A + 3 * B) ^ 3 = A ^ 3 := by
  have h9 : (9 : (ZMod 9)[X]) = 0 := zmod9_poly_nine
  have h27 : (27 : (ZMod 9)[X]) = 0 := by
    rw [show (27 : (ZMod 9)[X]) = 3 * (9 : (ZMod 9)[X]) by ring, h9, mul_zero]
  calc
    (A + 3 * B) ^ 3 = A ^ 3 + 9 * (A ^ 2 * B + 3 * A * B ^ 2) + 27 * B ^ 3 := by ring
    _ = A ^ 3 := by rw [h9, h27]; ring

private lemma not_dvd_27_5 :
    ¬ (X ^ 5 - 1 : (ZMod (3 ^ 2))[X]) ∣ (X - 1) ^ 27 - (X ^ 27 - 1) := by
  change ¬ (X ^ 5 - 1 : (ZMod 9)[X]) ∣ (X - 1) ^ 27 - (X ^ 27 - 1)
  have hc1 : ((X - 1 : (ZMod 9)[X]) ^ 3) ^ 3 = (X ^ 3 - 1) ^ 3 := by
    have hstep : (X - 1 : (ZMod 9)[X]) ^ 3 = (X ^ 3 - 1) + 3 * (-X ^ 2 + X) := by ring
    rw [hstep]
    exact cube_add_three_mul_zmod9 (X ^ 3 - 1) (-X ^ 2 + X)
  have hc2 : ((X ^ 3 - 1 : (ZMod 9)[X]) ^ 3) ^ 3 = (X ^ 9 - 1) ^ 3 := by
    have hstep : (X ^ 3 - 1 : (ZMod 9)[X]) ^ 3 = (X ^ 9 - 1) + 3 * (-X ^ 6 + X ^ 3) := by ring
    rw [hstep]
    exact cube_add_three_mul_zmod9 (X ^ 9 - 1) (-X ^ 6 + X ^ 3)
  have h27eq : (X - 1 : (ZMod 9)[X]) ^ 27 - (X ^ 27 - 1) =
      (X ^ 5 - 1) * (6 * X ^ 13 + 6 * X ^ 8 + 3 * X ^ 4 + 6 * X ^ 3) + (3 * X ^ 4 + 6 * X ^ 3) := by
    have hpow : (X - 1 : (ZMod 9)[X]) ^ 27 = (((X - 1) ^ 3) ^ 3) ^ 3 := by ring
    have h9zero : (9 : (ZMod 9)[X]) = 0 := zmod9_poly_nine
    rw [hpow, hc1, hc2]
    calc
      (X ^ 9 - 1 : (ZMod 9)[X]) ^ 3 - (X ^ 27 - 1)
          = (X ^ 5 - 1) * (6 * X ^ 13 + 6 * X ^ 8 + 3 * X ^ 4 + 6 * X ^ 3) +
              (3 * X ^ 4 + 6 * X ^ 3) - 9 * X ^ 18 := by ring
      _ = (X ^ 5 - 1) * (6 * X ^ 13 + 6 * X ^ 8 + 3 * X ^ 4 + 6 * X ^ 3) +
              (3 * X ^ 4 + 6 * X ^ 3) := by rw [h9zero]; ring
  rintro ⟨S, hS⟩
  set Q : (ZMod 9)[X] := 6 * X ^ 13 + 6 * X ^ 8 + 3 * X ^ 4 + 6 * X ^ 3
  set R : (ZMod 9)[X] := 3 * X ^ 4 + 6 * X ^ 3
  have hdiff : (X ^ 5 - 1) * (S - Q) = R := by
    calc
      (X ^ 5 - 1) * (S - Q) = (X ^ 5 - 1) * S - (X ^ 5 - 1) * Q := by ring
      _ = ((X ^ 5 - 1) * Q + R) - (X ^ 5 - 1) * Q := by rw [← hS, h27eq]
      _ = R := by ring
  set D := S - Q
  by_cases hD : D = 0
  · rw [hD, mul_zero] at hdiff
    have hc4 := congrArg (fun P : (ZMod 9)[X] => P.coeff 4) hdiff
    dsimp [R] at hc4
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow] at hc4
    revert hc4; decide
  · have hc_lhs : ((X ^ 5 - 1) * D).coeff (D.natDegree + 5) = D.leadingCoeff := by
      rw [sub_mul, one_mul, mul_comm (X ^ 5) D, coeff_sub, coeff_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < D.natDegree + 5), sub_zero,
        leadingCoeff]
    have hc_rhs : R.coeff (D.natDegree + 5) = 0 := by
      dsimp [R]
      simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow]
      have h1 : D.natDegree + 5 ≠ 4 := by omega
      have h2 : D.natDegree + 5 ≠ 3 := by omega
      simp [h1, h2]
    have hlead : D.leadingCoeff = 0 := by
      rw [← hc_lhs, hdiff, hc_rhs]
    exact hD (leadingCoeff_eq_zero.mp hlead)

private lemma not_dvd_33_5 :
    ¬ (X ^ 5 - 1 : (ZMod (11 ^ 1))[X]) ∣ (X - 1) ^ 33 - (X ^ 33 - 1) := by
  change ¬ (X ^ 5 - 1 : (ZMod 11)[X]) ∣ (X - 1) ^ 33 - (X ^ 33 - 1)
  rintro ⟨S, hS⟩
  have hev := congrArg (Polynomial.eval (4 : ZMod 11)) hS
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul] at hev
  have h45 : ((4 : ZMod 11) ^ 5 - 1) = 0 := by decide
  rw [h45, zero_mul] at hev
  revert hev; decide

private lemma not_dvd_33_7 :
    ¬ (X ^ 7 - 1 : (ZMod (3 ^ 1))[X]) ∣ (X - 1) ^ 33 - (X ^ 33 - 1) := by
  change ¬ (X ^ 7 - 1 : (ZMod 3)[X]) ∣ (X - 1) ^ 33 - (X ^ 33 - 1)
  have h3zero : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have hcube : ∀ A : (ZMod 3)[X], (A - 1) ^ 3 = A ^ 3 - 1 := by
    intro A
    calc
      (A - 1) ^ 3 = A ^ 3 - 1 - 3 * (A ^ 2 - A) := by ring
      _ = A ^ 3 - 1 := by rw [h3zero]; ring
  have h3 : (X - 1 : (ZMod 3)[X]) ^ 3 = X ^ 3 - 1 := hcube X
  have h9 : (X - 1 : (ZMod 3)[X]) ^ 9 = X ^ 9 - 1 := by
    calc
      (X - 1 : (ZMod 3)[X]) ^ 9 = ((X - 1) ^ 3) ^ 3 := by ring
      _ = (X ^ 3 - 1) ^ 3 := by rw [h3]
      _ = (X ^ 3) ^ 3 - 1 := hcube (X ^ 3)
      _ = X ^ 9 - 1 := by ring
  have h27 : (X - 1 : (ZMod 3)[X]) ^ 27 = X ^ 27 - 1 := by
    calc
      (X - 1 : (ZMod 3)[X]) ^ 27 = ((X - 1) ^ 9) ^ 3 := by ring
      _ = (X ^ 9 - 1) ^ 3 := by rw [h9]
      _ = (X ^ 9) ^ 3 - 1 := hcube (X ^ 9)
      _ = X ^ 27 - 1 := by ring
  set Q : (ZMod 3)[X] := X ^ 23 + X ^ 20 + X ^ 16 + X ^ 13 + X ^ 9 + X ^ 6 + X ^ 2
  set R : (ZMod 3)[X] := 2 * X ^ 3 + X ^ 2
  have h33eq : (X - 1 : (ZMod 3)[X]) ^ 33 - (X ^ 33 - 1) = (X ^ 7 - 1) * Q + R := by
    have hsplit : (X - 1 : (ZMod 3)[X]) ^ 33 = (X - 1) ^ 27 * ((X - 1) ^ 3) ^ 2 := by ring
    rw [hsplit, h27, h3]
    dsimp [Q, R]
    calc
      (X ^ 27 - 1 : (ZMod 3)[X]) * (X ^ 3 - 1) ^ 2 - (X ^ 33 - 1)
          = (X ^ 7 - 1) * (X ^ 23 + X ^ 20 + X ^ 16 + X ^ 13 + X ^ 9 + X ^ 6 + X ^ 2) +
              (2 * X ^ 3 + X ^ 2) - 3 * X ^ 30 := by ring
      _ = (X ^ 7 - 1) * (X ^ 23 + X ^ 20 + X ^ 16 + X ^ 13 + X ^ 9 + X ^ 6 + X ^ 2) +
              (2 * X ^ 3 + X ^ 2) := by rw [h3zero]; ring
  rintro ⟨S, hS⟩
  have hdiff : (X ^ 7 - 1) * (S - Q) = R := by
    calc
      (X ^ 7 - 1) * (S - Q) = (X ^ 7 - 1) * S - (X ^ 7 - 1) * Q := by ring
      _ = ((X ^ 7 - 1) * Q + R) - (X ^ 7 - 1) * Q := by rw [← hS, h33eq]
      _ = R := by ring
  set D := S - Q
  by_cases hD : D = 0
  · rw [hD, mul_zero] at hdiff
    have hc3 := congrArg (fun P : (ZMod 3)[X] => P.coeff 3) hdiff
    dsimp [R] at hc3
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow] at hc3
    revert hc3; decide
  · have hc_lhs : ((X ^ 7 - 1) * D).coeff (D.natDegree + 7) = D.leadingCoeff := by
      rw [sub_mul, one_mul, mul_comm (X ^ 7) D, coeff_sub, coeff_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < D.natDegree + 7), sub_zero,
        leadingCoeff]
    have hc_rhs : R.coeff (D.natDegree + 7) = 0 := by
      dsimp [R]
      simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow]
      have h1 : D.natDegree + 7 ≠ 3 := by omega
      have h2 : D.natDegree + 7 ≠ 2 := by omega
      simp [h1, h2]
    have hlead : D.leadingCoeff = 0 := by
      rw [← hc_lhs, hdiff, hc_rhs]
    exact hD (leadingCoeff_eq_zero.mp hlead)

theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n p hn21 hn35 hnpr hodd hmin hp hp6 hmod1 hmod2 hle
  have hp_range : 5 ≤ p ∧ p ≤ 9 := by
    have hp2 := hp.two_le
    have h1 : (p + 2) * 3 ≤ n := le_trans (Nat.mul_le_mul_left (p + 2) hmin) hle
    omega
  have hp57 : p = 5 ∨ p = 7 := by
    rcases hp_range with ⟨hp5, hp9⟩
    interval_cases p <;> (try norm_num at hp) <;> omega
  interval_cases n
  · rcases hp57 with rfl | rfl <;> omega
  · rcases hodd with ⟨t, ht⟩; omega
  · exact absurd (by norm_num) hnpr
  · rcases hodd with ⟨t, ht⟩; omega
  · have hmf : (25 : ℕ).minFac = 5 := by norm_num
    rw [hmf] at hle
    rcases hp57 with rfl | rfl <;> omega
  · rcases hodd with ⟨t, ht⟩; omega
  · rcases hp57 with rfl | rfl
    · exact ⟨3, 2, by norm_num, by omega, by norm_num, not_dvd_27_5⟩
    · omega
  · rcases hodd with ⟨t, ht⟩; omega
  · exact absurd (by norm_num) hnpr
  · rcases hodd with ⟨t, ht⟩; omega
  · exact absurd (by norm_num) hnpr
  · rcases hodd with ⟨t, ht⟩; omega
  · rcases hp57 with rfl | rfl
    · exact ⟨11, 1, by norm_num, by omega, by norm_num, not_dvd_33_5⟩
    · exact ⟨3, 1, by norm_num, by omega, by norm_num, not_dvd_33_7⟩
  · rcases hodd with ⟨t, ht⟩; omega
  · have hmf : (35 : ℕ).minFac = 5 := by norm_num
    rw [hmf] at hle
    rcases hp57 with rfl | rfl <;> omega
