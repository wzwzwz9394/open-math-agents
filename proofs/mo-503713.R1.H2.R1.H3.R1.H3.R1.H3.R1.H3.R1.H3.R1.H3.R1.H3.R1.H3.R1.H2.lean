import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
open Polynomial Finset

noncomputable def uRevP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

noncomputable def homP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d - j)

theorem coeff_uRevP (d : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (uRevP d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  dsimp [uRevP]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hle
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

theorem natDegree_uRevP_le (d : ℕ) (p : Polynomial ℤ) : (uRevP d p).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff_uRevP, if_neg (by omega)]

theorem uRevP_add (d : ℕ) (p q : Polynomial ℤ) :
    uRevP d (p + q) = uRevP d p + uRevP d q := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_add]
  split_ifs <;> ring

theorem uRevP_sub (d : ℕ) (p q : Polynomial ℤ) :
    uRevP d (p - q) = uRevP d p - uRevP d q := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_sub]
  split_ifs <;> ring

theorem uRevP_C_mul (d : ℕ) (a : ℤ) (p : Polynomial ℤ) :
    uRevP d (C a * p) = C a * uRevP d p := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_C_mul]
  split_ifs <;> ring

theorem uRevP_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℤ) :
    uRevP d (∑ i ∈ s, f i) = ∑ i ∈ s, uRevP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp [coeff_uRevP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, uRevP_add, ih]

theorem uRevP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    uRevP (d₁ + d₂) (p * q) = uRevP d₁ p * uRevP d₂ q := by
  ext k
  by_cases hle : k ≤ d₁ + d₂
  · rw [coeff_uRevP, if_pos hle, Polynomial.coeff_mul, Polynomial.coeff_mul]
    let sL := (Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - k)).filter
      (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂)
    let sR := (Finset.HasAntidiagonal.antidiagonal k).filter
      (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂)
    have hL :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - k), p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ sL, p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [sL, Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp0 : p.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hp0, zero_mul]
      · have hq0 : q.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hq0, mul_zero]
    have hR :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
            (uRevP d₁ p).coeff x.1 * (uRevP d₂ q).coeff x.2 =
          ∑ x ∈ sR, (uRevP d₁ p).coeff x.1 * (uRevP d₂ q).coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [sR, Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp0 : (uRevP d₁ p).coeff x.1 = 0 := by rw [coeff_uRevP, if_neg (by omega)]
        rw [hp0, zero_mul]
      · have hq0 : (uRevP d₂ q).coeff x.2 = 0 := by rw [coeff_uRevP, if_neg (by omega)]
        rw [hq0, mul_zero]
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => (d₁ - x.1, d₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [sL, sR, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [sL, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro y hy
      simp only [sL, sR, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
      refine ⟨(d₁ - y.1, d₂ - y.2), ⟨by omega, by omega, by omega⟩, ?_⟩
      ext <;> simp <;> omega
    · intro x hx
      simp only [sL, Finset.mem_filter] at hx
      rw [coeff_uRevP, if_pos (by omega), coeff_uRevP, if_pos (by omega)]
      congr 2 <;> omega
  · rw [coeff_uRevP, if_neg hle]
    have hdeg : (uRevP d₁ p * uRevP d₂ q).natDegree ≤ d₁ + d₂ := by
      calc
        (uRevP d₁ p * uRevP d₂ q).natDegree
            ≤ (uRevP d₁ p).natDegree + (uRevP d₂ q).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d₁ + d₂ := Nat.add_le_add (natDegree_uRevP_le d₁ p) (natDegree_uRevP_le d₂ q)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem uRevP_pow (d : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ d) :
    ∀ k : ℕ, uRevP (k * d) (p ^ k) = (uRevP d p) ^ k
  | 0 => by
    ext j
    cases j <;> simp [coeff_uRevP, Polynomial.coeff_one]
  | k + 1 => by
    rw [show (k + 1) * d = k * d + d by ring, pow_succ, pow_succ]
    have hpk : (p ^ k).natDegree ≤ k * d :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k hp)
    rw [uRevP_mul (k * d) d (p ^ k) p hpk hp, uRevP_pow d p hp k]

theorem uRevP_one (d : ℕ) : uRevP d (1 : Polynomial ℤ) = X ^ d := by
  ext k
  rw [coeff_uRevP, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem uRevP_X_pow (d : ℕ) : uRevP d (X ^ d : Polynomial ℤ) = 1 := by
  ext k
  rw [coeff_uRevP, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  split_ifs <;> first | rfl | omega

theorem uRevP_X_mul (d : ℕ) (p : Polynomial ℤ) :
    uRevP (d + 1) (X * p) = uRevP d p := by
  ext k
  rw [coeff_uRevP, coeff_uRevP]
  by_cases hle : k ≤ d
  · rw [if_pos (by omega), if_pos hle, show d + 1 - k = (d - k) + 1 by omega,
      Polynomial.coeff_X_mul]
  · rw [if_neg hle]
    split_ifs with hle2
    · have hk : k = d + 1 := by omega
      subst hk
      simp
    · rfl

theorem uRevP_succ_of_le (d : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ d) :
    uRevP (d + 1) p = X * uRevP d p := by
  ext k
  cases k with
  | zero =>
    rw [coeff_uRevP, if_pos (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_X_mul_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ m =>
    rw [coeff_uRevP, Polynomial.coeff_X_mul, coeff_uRevP]
    split_ifs with h1 h2
    · congr 1; omega
    · omega
    · omega
    · rfl

theorem natDegree_homP_le (d : ℕ) (p : Polynomial ℤ) :
    (homP d p).natDegree ≤ 2 * d := by
  dsimp [homP]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1m : (1 - X ^ 2 : Polynomial ℤ).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  calc
    (C (p.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d - j)).natDegree
        ≤ (C (p.coeff j) * X ^ (2 * j)).natDegree + ((1 - X ^ 2 : Polynomial ℤ) ^ (d - j)).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ (C (p.coeff j)).natDegree + (X ^ (2 * j) : Polynomial ℤ).natDegree +
          (d - j) * (1 - X ^ 2 : Polynomial ℤ).natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ 0 + 2 * j + (d - j) * 2 := by
          simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left (d - j) h1m) _
    _ = 2 * d := by omega

theorem finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

theorem uRevP_homP (d : ℕ) (p : Polynomial ℤ) :
    uRevP (2 * d) (homP d p) = (uRevP d p).comp (X ^ 2 - 1) := by
  dsimp [homP]
  rw [uRevP_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      uRevP (2 * d) (C (p.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d - j)) =
        C (p.coeff j) * (X ^ 2 - 1) ^ (d - j) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1m_deg : (1 - X ^ 2 : Polynomial ℤ).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h1m_rev : uRevP 2 (1 - X ^ 2 : Polynomial ℤ) = X ^ 2 - 1 := by
      ext k
      rw [coeff_uRevP]
      rcases k with _ | _ | _ | k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hpow_deg : ((1 - X ^ 2 : Polynomial ℤ) ^ (d - j)).natDegree ≤ (d - j) * 2 :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d - j) h1m_deg)
    have hsplit : 2 * d = 2 * j + (d - j) * 2 := by omega
    rw [mul_assoc, uRevP_C_mul, hsplit,
      uRevP_mul (2 * j) ((d - j) * 2) (X ^ (2 * j)) ((1 - X ^ 2) ^ (d - j)) (by simp) hpow_deg,
      uRevP_X_pow, one_mul, uRevP_pow 2 (1 - X ^ 2) h1m_deg (d - j), h1m_rev]
  rw [Finset.sum_congr rfl hterm]
  have href : ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * (X ^ 2 - 1 : Polynomial ℤ) ^ (d - j) =
      ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * (X ^ 2 - 1 : Polynomial ℤ) ^ k := by
    rw [← Finset.sum_range_reflect (fun j => C (p.coeff j) * (X ^ 2 - 1 : Polynomial ℤ) ^ (d - j)) (d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show d + 1 - 1 - k = d - k by omega, show d - (d - k) = k by omega]
  rw [href]
  dsimp [uRevP]
  rw [finsetSum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

theorem natDegree_X_mul_le (d : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ d) :
    (X * p).natDegree ≤ d + 1 := by
  calc
    (X * p).natDegree ≤ (X : Polynomial ℤ).natDegree + p.natDegree := Polynomial.natDegree_mul_le
    _ ≤ 1 + d := Nat.add_le_add (by simp) hp
    _ = d + 1 := by omega

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  open Polynomial
    OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2 in
  intro n hn P1 P2 Q1 Q2 hP1deg hP2deg hQ1deg hQ2deg hdet _ _
  change ∃ (A_R B_R A_N B_N : Polynomial ℤ),
    A_R.natDegree ≤ (n + 1) / 2 ∧
    B_R.natDegree ≤ n / 2 ∧
    A_N.natDegree ≤ n / 2 ∧
    B_N.natDegree ≤ (n - 1) / 2 ∧
    B_N * A_R - A_N * B_R = (-1 : Polynomial ℤ) ^ (n + 1) * X ^ n ∧
    A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1) =
      uRevP (n + 1) (homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1) ∧
    A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1) =
      uRevP n (homP (n / 2) P1 + X * homP ((n - 1) / 2) P2)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 1 ≤ m := by omega
    have hd0 : (2 * m - 1) / 2 = m - 1 := by omega
    have hd1 : 2 * m / 2 = m := by omega
    have hd2 : (2 * m + 1) / 2 = m := by omega
    rw [hd1] at hP1deg hQ1deg
    rw [hd0] at hP2deg
    rw [hd2] at hQ2deg
    simp only [hd0, hd1, hd2]
    let A_R : Polynomial ℤ := uRevP m Q1
    let B_R : Polynomial ℤ := uRevP m Q2
    let A_N : Polynomial ℤ := uRevP m P1
    let B_N : Polynomial ℤ := uRevP (m - 1) P2
    refine ⟨A_R, B_R, A_N, B_N,
      natDegree_uRevP_le m Q1, natDegree_uRevP_le m Q2,
      natDegree_uRevP_le m P1, natDegree_uRevP_le (m - 1) P2, ?_, ?_, ?_⟩
    · have hr := congrArg (uRevP (2 * m)) hdet
      have hXP2_deg : (X * P2).natDegree ≤ m := by
        have h := natDegree_X_mul_le (m - 1) P2 hP2deg
        omega
      have hXP2_rev : uRevP m (X * P2) = B_N := by
        rw [show m = (m - 1) + 1 by omega]
        exact uRevP_X_mul (m - 1) P2
      have hLHS : uRevP (2 * m) (P1 * Q2 - X * P2 * Q1) = A_N * B_R - B_N * A_R := by
        rw [uRevP_sub, show 2 * m = m + m by omega,
          uRevP_mul m m P1 Q2 hP1deg hQ2deg,
          uRevP_mul m m (X * P2) Q1 hXP2_deg hQ1deg, hXP2_rev]
      rw [hLHS, uRevP_one] at hr
      have hsign : (-1 : Polynomial ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hsign]
      linear_combination -hr
    · rw [uRevP_add, uRevP_succ_of_le (2 * m) (homP m Q2) (natDegree_homP_le m Q2),
        uRevP_X_mul (2 * m) (homP m Q1), uRevP_homP m Q2, uRevP_homP m Q1]
      dsimp [A_R, B_R]
      ring
    · rw [uRevP_add, uRevP_homP m P1]
      have hX_deg : (X * homP (m - 1) P2).natDegree ≤ 2 * m - 1 := by
        have h := natDegree_X_mul_le (2 * (m - 1)) (homP (m - 1) P2) (natDegree_homP_le (m - 1) P2)
        omega
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      have h2m1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [h2m, uRevP_succ_of_le (2 * m - 1) (X * homP (m - 1) P2) hX_deg,
        h2m1, uRevP_X_mul (2 * (m - 1)) (homP (m - 1) P2), uRevP_homP (m - 1) P2]
  · have hd0 : (2 * m + 1 - 1) / 2 = m := by omega
    have hd1 : (2 * m + 1) / 2 = m := by omega
    have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hd1] at hP1deg hQ1deg
    rw [hd0] at hP2deg
    rw [hd2] at hQ2deg
    simp only [hd0, hd1, hd2]
    let A_R : Polynomial ℤ := uRevP (m + 1) Q2
    let B_R : Polynomial ℤ := uRevP m Q1
    let A_N : Polynomial ℤ := uRevP m P2
    let B_N : Polynomial ℤ := uRevP m P1
    refine ⟨A_R, B_R, A_N, B_N,
      natDegree_uRevP_le (m + 1) Q2, natDegree_uRevP_le m Q1,
      natDegree_uRevP_le m P2, natDegree_uRevP_le m P1, ?_, ?_, ?_⟩
    · have hr := congrArg (uRevP (2 * m + 1)) hdet
      have hXP2_deg : (X * P2).natDegree ≤ m + 1 := natDegree_X_mul_le m P2 hP2deg
      have hXP2_rev : uRevP (m + 1) (X * P2) = A_N := uRevP_X_mul m P2
      have hLHS : uRevP (2 * m + 1) (P1 * Q2 - X * P2 * Q1) = B_N * A_R - A_N * B_R := by
        rw [uRevP_sub]
        have h1 : uRevP (2 * m + 1) (P1 * Q2) = B_N * A_R := by
          rw [show 2 * m + 1 = m + (m + 1) by omega]
          exact uRevP_mul m (m + 1) P1 Q2 hP1deg hQ2deg
        have h2 : uRevP (2 * m + 1) (X * P2 * Q1) = A_N * B_R := by
          rw [show 2 * m + 1 = (m + 1) + m by omega,
            uRevP_mul (m + 1) m (X * P2) Q1 hXP2_deg hQ1deg, hXP2_rev]
        rw [h1, h2]
      rw [hLHS, uRevP_one] at hr
      have hsign : (-1 : Polynomial ℤ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      rw [hsign, one_mul]
      exact hr
    · rw [uRevP_add]
      have hX_deg : (X * homP m Q1).natDegree ≤ 2 * m + 1 :=
        natDegree_X_mul_le (2 * m) (homP m Q1) (natDegree_homP_le m Q1)
      have h1 : uRevP (2 * m + 1 + 1) (homP (m + 1) Q2) = A_R.comp (X ^ 2 - 1) := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
        exact uRevP_homP (m + 1) Q2
      have h2 : uRevP (2 * m + 1 + 1) (X * homP m Q1) = X * B_R.comp (X ^ 2 - 1) := by
        rw [uRevP_succ_of_le (2 * m + 1) (X * homP m Q1) hX_deg,
          uRevP_X_mul (2 * m) (homP m Q1), uRevP_homP m Q1]
      rw [h1, h2]
    · rw [uRevP_add, uRevP_succ_of_le (2 * m) (homP m P1) (natDegree_homP_le m P1),
        uRevP_X_mul (2 * m) (homP m P2), uRevP_homP m P1, uRevP_homP m P2]
      dsimp [A_N, B_N]
      ring
