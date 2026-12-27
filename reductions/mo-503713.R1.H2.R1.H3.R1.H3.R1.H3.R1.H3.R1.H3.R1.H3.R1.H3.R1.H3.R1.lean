import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Unimodular SL2(Z[X]) reciprocal Bezout splitting reduction for MathOverflow 503713.

This reduction transforms the quarter-degree even-odd Bezout determinant problem
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 into a single
parity-free unimodular SL2(Z[X]) determinant equation:
  P1 * Q2 - X * P2 * Q1 = 1
eliminating the alternating monomial (-1)^(n + 1) * X^n on the right-hand side as well
as all four monicity and exact-degree conditions on f_R and f_N.

Under degree reversal in u = X^2 - 1, the even and odd cases unify into the single
homogenized reciprocal pair g_N and g_R built from the even-squared homogenization sum
  sum_{j = 0}^d P[j] * X^(2j) * (1 - X^2)^(d - j).
Evaluating the unimodular determinant at X = 0 forces P1(0) * Q2(0) = 1, which
automatically enforces monicity and exact degrees n + 1 and n upon reversal after a
global sign normalization.

This reduction splits the target into three hypotheses:
  H1: Reciprocal splitting, monicity, and boundary-evaluation lifting for integer polynomials.
  H2: Parity-unified SL2(Z[X]) reversal from P1 * Q2 - X * P2 * Q1 = 1 to the quarter-degree
      even-odd Bezout determinant B_N * A_R - A_N * B_R = (-1)^(n + 1) * X^n.
  H3: Existence (for every n > 2) of a quarter-degree SL2(Z[X]) unimodular quadruple
      (P1, P2, Q1, Q2) whose homogenized reciprocal lifts g_R, g_N split over Q, have odd
      top coefficients, and do not vanish at +-1.

The companion theorem necessary proves that any solution to the quarter-degree even-odd
Bezout determinant target satisfies H3, certifying that this reduction is lossless.
-/

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset

private noncomputable def uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

private noncomputable def homP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d - j)

private theorem coeff_uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) (k : ℕ) :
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

private theorem natDegree_uRevP_le {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) :
    (uRevP d p).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff_uRevP, if_neg (by omega)]

private theorem uRevP_uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R)
    (hp : p.natDegree ≤ d) : uRevP d (uRevP d p) = p := by
  ext k
  rw [coeff_uRevP]
  split_ifs with hle
  · rw [coeff_uRevP, if_pos (by omega)]
    congr 1
    omega
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem uRevP_add {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) :
    uRevP d (p + q) = uRevP d p + uRevP d q := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_add]
  split_ifs <;> ring

private theorem uRevP_sub {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) :
    uRevP d (p - q) = uRevP d p - uRevP d q := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_sub]
  split_ifs <;> ring

private theorem uRevP_neg {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) :
    uRevP d (-p) = -(uRevP d p) := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_neg]
  split_ifs <;> ring

private theorem uRevP_C_mul {R : Type*} [CommRing R] (d : ℕ) (a : R) (p : Polynomial R) :
    uRevP d (C a * p) = C a * uRevP d p := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_C_mul]
  split_ifs <;> ring

private theorem uRevP_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (d : ℕ)
    (f : ι → Polynomial R) :
    uRevP d (∑ i ∈ s, f i) = ∑ i ∈ s, uRevP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp [coeff_uRevP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, uRevP_add, ih]

private theorem uRevP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (p : Polynomial R) :
    (uRevP d p).map f = uRevP d (p.map f) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_uRevP]
  split_ifs <;> simp

private theorem uRevP_mul {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (p q : Polynomial R)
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

private theorem uRevP_pow {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) (hp : p.natDegree ≤ d) :
    ∀ k : ℕ, uRevP (k * d) (p ^ k) = (uRevP d p) ^ k
  | 0 => by
    ext j
    cases j <;> simp [coeff_uRevP, Polynomial.coeff_one]
  | k + 1 => by
    rw [show (k + 1) * d = k * d + d by ring, pow_succ, pow_succ]
    have hpk : (p ^ k).natDegree ≤ k * d :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k hp)
    rw [uRevP_mul (k * d) d (p ^ k) p hpk hp, uRevP_pow d p hp k]

private theorem uRevP_X_pow {R : Type*} [CommRing R] (d : ℕ) :
    uRevP d (X ^ d : Polynomial R) = 1 := by
  ext k
  rw [coeff_uRevP, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  split_ifs <;> first | rfl | omega

private theorem uRevP_X_mul {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) :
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

private theorem uRevP_succ_of_le {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R)
    (hp : p.natDegree ≤ d) :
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

private theorem uRevP_eval_one {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R)
    (hp : p.natDegree ≤ d) :
    (uRevP d p).eval 1 = p.eval 1 := by
  have hdu : (uRevP d p).natDegree < d + 1 := Nat.lt_succ_of_le (natDegree_uRevP_le d p)
  have hdp : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  rw [Polynomial.eval_eq_sum_range' hdu, Polynomial.eval_eq_sum_range' hdp]
  simp only [one_pow, mul_one]
  have h1 : ∑ k ∈ Finset.range (d + 1), (uRevP d p).coeff k =
      ∑ k ∈ Finset.range (d + 1), p.coeff (d - k) :=
    Finset.sum_congr rfl fun k hk => by
      rw [coeff_uRevP, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [h1]
  simpa [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun j => p.coeff j) (d + 1))

private theorem uRevP_eval_neg_one {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R)
    (hp : p.natDegree ≤ d) :
    (uRevP d p).eval (-1) = (-1 : R) ^ d * p.eval (-1) := by
  have hdu : (uRevP d p).natDegree < d + 1 := Nat.lt_succ_of_le (natDegree_uRevP_le d p)
  have hdp : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  rw [Polynomial.eval_eq_sum_range' hdu, Polynomial.eval_eq_sum_range' hdp, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (d + 1), (uRevP d p).coeff k * (-1 : R) ^ k =
      ∑ k ∈ Finset.range (d + 1), p.coeff (d - k) * (-1 : R) ^ k :=
    Finset.sum_congr rfl fun k hk => by
      rw [coeff_uRevP, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (d + 1), p.coeff (d - k) * (-1 : R) ^ k =
      ∑ k ∈ Finset.range (d + 1), (-1 : R) ^ d * (p.coeff (d - k) * (-1 : R) ^ (d - k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : R) ^ d * (-1 : R) ^ (d - k) = (-1 : R) ^ k := by
      rw [← pow_add, show d + (d - k) = 2 * (d - k) + k by omega, pow_add, pow_mul]
      norm_num
    calc
      p.coeff (d - k) * (-1 : R) ^ k
          = p.coeff (d - k) * ((-1 : R) ^ d * (-1 : R) ^ (d - k)) := by rw [hpow]
      _ = (-1 : R) ^ d * (p.coeff (d - k) * (-1 : R) ^ (d - k)) := by ring
  rw [h2]
  simpa [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun j => (-1 : R) ^ d * (p.coeff j * (-1 : R) ^ j)) (d + 1))

private theorem natDegree_homP_le (d : ℕ) (p : Polynomial ℤ) :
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

private theorem homP_C_mul (d : ℕ) (a : ℤ) (p : Polynomial ℤ) :
    homP d (C a * p) = C a * homP d p := by
  dsimp [homP]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  ring

private theorem homP_eval_zero (d : ℕ) (p : Polynomial ℤ) :
    (homP d p).eval 0 = p.eval 0 := by
  dsimp [homP]
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · intro j _ hj0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one]
    rw [zero_pow (by omega : 2 * j ≠ 0), mul_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h0

private theorem finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private theorem uRevP_homP (d : ℕ) (p : Polynomial ℤ) :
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

private theorem homP_uRevP (d : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ d) :
    homP d (uRevP d p) = uRevP (2 * d) (p.comp (X ^ 2 - 1)) := by
  have h1 := congrArg (uRevP (2 * d)) (uRevP_homP d (uRevP d p))
  rw [uRevP_uRevP (2 * d) _ (natDegree_homP_le d _), uRevP_uRevP d p hp] at h1
  exact h1

/-- Reciprocal splitting and monic lifting: any integer polynomial g of degree at most m
with g(0) = 1, nonzero m-th coefficient, and rational splitting reverses to a monic
degree-m polynomial splitting over Q with exact evaluations at 0, 1, and -1. -/
def H1 : Prop :=
  ∀ (m : ℕ) (g : Polynomial ℤ),
    g.natDegree ≤ m → g.eval 0 = 1 → g.coeff m ≠ 0 → (g.map (Int.castRingHom ℚ)).Splits →
    let f : Polynomial ℤ := ∑ k ∈ Finset.range (m + 1), C (g.coeff (m - k)) * X ^ k
    f.Monic ∧ f.natDegree = m ∧ (f.map (Int.castRingHom ℚ)).Splits ∧
    f.eval 0 = g.coeff m ∧ f.eval 1 = g.eval 1 ∧ f.eval (-1) = (-1 : ℤ) ^ m * g.eval (-1)

/-- Parity-unified SL2(Z[X]) unimodular reversal: any quarter-degree integer quadruple
(P1, P2, Q1, Q2) satisfying P1 * Q2 - X * P2 * Q1 = 1 with P1(0) = Q2(0) = 1 reverses to
a quarter-degree even-odd Bezout quadruple (A_R, B_R, A_N, B_N) solving
B_N * A_R - A_N * B_R = (-1)^(n + 1) * X^n whose shifted lifts equal the reversals of the
homogenized reciprocal polynomials g_R and g_N. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (P1 P2 Q1 Q2 : Polynomial ℤ),
    P1.natDegree ≤ n / 2 → P2.natDegree ≤ (n - 1) / 2 →
    Q1.natDegree ≤ n / 2 → Q2.natDegree ≤ (n + 1) / 2 →
    P1 * Q2 - X * P2 * Q1 = 1 → P1.eval 0 = 1 → Q2.eval 0 = 1 →
    let g_N : Polynomial ℤ :=
      (∑ j ∈ Finset.range (n / 2 + 1), C (P1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)) +
      X * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        C (P2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n - 1) / 2 - j)
    let g_R : Polynomial ℤ :=
      (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
        C (Q2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n + 1) / 2 - j)) +
      X * ∑ j ∈ Finset.range (n / 2 + 1), C (Q1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)
    ∃ (A_R B_R A_N B_N : Polynomial ℤ),
      A_R.natDegree ≤ (n + 1) / 2 ∧ B_R.natDegree ≤ n / 2 ∧
      A_N.natDegree ≤ n / 2 ∧ B_N.natDegree ≤ (n - 1) / 2 ∧
      B_N * A_R - A_N * B_R = (-1 : Polynomial ℤ) ^ (n + 1) * X ^ n ∧
      A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1) =
        ∑ k ∈ Finset.range (n + 1 + 1), C (g_R.coeff (n + 1 - k)) * X ^ k ∧
      A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1) =
        ∑ k ∈ Finset.range (n + 1), C (g_N.coeff (n - k)) * X ^ k

/-- Unimodular SL2(Z[X]) reciprocal Bezout splitting existence: for every n > 2 there exist
four quarter-degree integer polynomials (P1, P2, Q1, Q2) with P1 * Q2 - X * P2 * Q1 = 1
whose homogenized reciprocal lifts g_R and g_N split over Q, have odd top coefficients,
and do not vanish at +-1. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ (P1 P2 Q1 Q2 : Polynomial ℤ),
      P1.natDegree ≤ n / 2 ∧ P2.natDegree ≤ (n - 1) / 2 ∧
      Q1.natDegree ≤ n / 2 ∧ Q2.natDegree ≤ (n + 1) / 2 ∧
      P1 * Q2 - X * P2 * Q1 = 1 ∧
      let g_N : Polynomial ℤ :=
        (∑ j ∈ Finset.range (n / 2 + 1), C (P1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)) +
        X * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          C (P2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n - 1) / 2 - j)
      let g_R : Polynomial ℤ :=
        (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          C (Q2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n + 1) / 2 - j)) +
        X * ∑ j ∈ Finset.range (n / 2 + 1), C (Q1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)
      (g_R.map (Int.castRingHom ℚ)).Splits ∧ (g_N.map (Int.castRingHom ℚ)).Splits ∧
      Odd (g_R.coeff (n + 1)) ∧ Odd (g_N.coeff n) ∧
      g_R.eval 1 ≠ 0 ∧ g_R.eval (-1) ≠ 0 ∧ g_N.eval 1 ≠ 0 ∧ g_N.eval (-1) ≠ 0

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨P1, P2, Q1, Q2, hP1deg, hP2deg, hQ1deg, hQ2deg, hdet,
    hgR_split, hgN_split, hgR_odd, hgN_odd, hgR1, hgRm1, hgN1, hgNm1⟩ := h3 n hn
  have hmul0 : P1.eval 0 * Q2.eval 0 = 1 := by
    have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) hdet
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, zero_mul, sub_zero] at h0
    exact h0
  let ε : ℤ := P1.eval 0
  have hε_cases : (ε = 1 ∧ Q2.eval 0 = 1) ∨ (ε = -1 ∧ Q2.eval 0 = -1) := by
    have h1' : ε ≥ 2 ∨ ε = 1 ∨ ε = 0 ∨ ε = -1 ∨ ε ≤ -2 := by omega
    have h2' : Q2.eval 0 ≥ 1 ∨ Q2.eval 0 = 0 ∨ Q2.eval 0 ≤ -1 := by omega
    rcases h1' with h | h | h | h | h <;> rcases h2' with k | k | k <;>
      try (exfalso; nlinarith)
    · left; exact ⟨h, by nlinarith⟩
    · right; exact ⟨h, by nlinarith⟩
  have hε_sq : ε * ε = 1 := by rcases hε_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hε_ne : ε ≠ 0 := by rcases hε_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hεQ2 : ε * Q2.eval 0 = 1 := by rcases hε_cases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [h1', h2']
  let P1' : Polynomial ℤ := C ε * P1
  let P2' : Polynomial ℤ := C ε * P2
  let Q1' : Polynomial ℤ := C ε * Q1
  let Q2' : Polynomial ℤ := C ε * Q2
  have hP1'_deg : P1'.natDegree ≤ n / 2 := (Polynomial.natDegree_C_mul_le ε P1).trans hP1deg
  have hP2'_deg : P2'.natDegree ≤ (n - 1) / 2 := (Polynomial.natDegree_C_mul_le ε P2).trans hP2deg
  have hQ1'_deg : Q1'.natDegree ≤ n / 2 := (Polynomial.natDegree_C_mul_le ε Q1).trans hQ1deg
  have hQ2'_deg : Q2'.natDegree ≤ (n + 1) / 2 := (Polynomial.natDegree_C_mul_le ε Q2).trans hQ2deg
  have hdet' : P1' * Q2' - X * P2' * Q1' = 1 := by
    dsimp [P1', P2', Q1', Q2']
    have hfac : C ε * P1 * (C ε * Q2) - X * (C ε * P2) * (C ε * Q1) =
        C (ε * ε) * (P1 * Q2 - X * P2 * Q1) := by
      rw [map_mul]
      ring
    rw [hfac, hε_sq, map_one, one_mul, hdet]
  have hP1'_0 : P1'.eval 0 = 1 := by
    dsimp [P1', ε]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact hε_sq
  have hQ2'_0 : Q2'.eval 0 = 1 := by
    dsimp [Q2']
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact hεQ2
  obtain ⟨A_R, B_R, A_N, B_N, hAR_deg, hBR_deg, hAN_deg, hBN_deg, hBdet, hfR_eq, hfN_eq⟩ :=
    h2 n (by omega) P1' P2' Q1' Q2' hP1'_deg hP2'_deg hQ1'_deg hQ2'_deg hdet' hP1'_0 hQ2'_0
  let g_N : Polynomial ℤ := homP (n / 2) P1 + X * homP ((n - 1) / 2) P2
  let g_R : Polynomial ℤ := homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1
  let g_N' : Polynomial ℤ := homP (n / 2) P1' + X * homP ((n - 1) / 2) P2'
  let g_R' : Polynomial ℤ := homP ((n + 1) / 2) Q2' + X * homP (n / 2) Q1'
  change A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1) = uRevP (n + 1) g_R' at hfR_eq
  change A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1) = uRevP n g_N' at hfN_eq
  have hgN'_eq : g_N' = C ε * g_N := by
    dsimp [g_N', g_N, P1', P2']
    rw [homP_C_mul, homP_C_mul]
    ring
  have hgR'_eq : g_R' = C ε * g_R := by
    dsimp [g_R', g_R, Q1', Q2']
    rw [homP_C_mul, homP_C_mul]
    ring
  have hgR'_deg : g_R'.natDegree ≤ n + 1 := by
    dsimp [g_R']
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_homP_le ((n + 1) / 2) Q2').trans (by omega)
    · calc
        (X * homP (n / 2) Q1').natDegree
            ≤ (X : Polynomial ℤ).natDegree + (homP (n / 2) Q1').natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 * (n / 2) := Nat.add_le_add (by simp) (natDegree_homP_le (n / 2) Q1')
        _ ≤ n + 1 := by omega
  have hgN'_deg : g_N'.natDegree ≤ n := by
    dsimp [g_N']
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_homP_le (n / 2) P1').trans (by omega)
    · calc
        (X * homP ((n - 1) / 2) P2').natDegree
            ≤ (X : Polynomial ℤ).natDegree + (homP ((n - 1) / 2) P2').natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 * ((n - 1) / 2) :=
              Nat.add_le_add (by simp) (natDegree_homP_le ((n - 1) / 2) P2')
        _ ≤ n := by omega
  have hgR'_0 : g_R'.eval 0 = 1 := by
    dsimp only [g_R']
    rw [Polynomial.eval_add, homP_eval_zero, hQ2'_0, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero]
  have hgN'_0 : g_N'.eval 0 = 1 := by
    dsimp only [g_N']
    rw [Polynomial.eval_add, homP_eval_zero, hP1'_0, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero]
  have hgR'_odd : Odd (g_R'.coeff (n + 1)) := by
    rw [hgR'_eq, Polynomial.coeff_C_mul]
    rcases hε_cases with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, one_mul]; exact hgR_odd
    · rw [h, neg_one_mul]; exact hgR_odd.neg
  have hgN'_odd : Odd (g_N'.coeff n) := by
    rw [hgN'_eq, Polynomial.coeff_C_mul]
    rcases hε_cases with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, one_mul]; exact hgN_odd
    · rw [h, neg_one_mul]; exact hgN_odd.neg
  have hgR'_cnz : g_R'.coeff (n + 1) ≠ 0 := by
    obtain ⟨k, hk⟩ := hgR'_odd; omega
  have hgN'_cnz : g_N'.coeff n ≠ 0 := by
    obtain ⟨k, hk⟩ := hgN'_odd; omega
  have hgR'_split : (g_R'.map (Int.castRingHom ℚ)).Splits := by
    rw [hgR'_eq, Polynomial.map_mul, Polynomial.map_C]
    exact (Polynomial.Splits.C _).mul hgR_split
  have hgN'_split : (g_N'.map (Int.castRingHom ℚ)).Splits := by
    rw [hgN'_eq, Polynomial.map_mul, Polynomial.map_C]
    exact (Polynomial.Splits.C _).mul hgN_split
  obtain ⟨hfR_monic, hfR_deg, hfR_split, hfR_ev0, hfR_ev1, hfR_evm1⟩ :=
    h1 (n + 1) g_R' hgR'_deg hgR'_0 hgR'_cnz hgR'_split
  obtain ⟨hfN_monic, hfN_deg, hfN_split, hfN_ev0, hfN_ev1, hfN_evm1⟩ :=
    h1 n g_N' hgN'_deg hgN'_0 hgN'_cnz hgN'_split
  change (uRevP (n + 1) g_R').Monic at hfR_monic
  change (uRevP (n + 1) g_R').natDegree = n + 1 at hfR_deg
  change ((uRevP (n + 1) g_R').map (Int.castRingHom ℚ)).Splits at hfR_split
  change (uRevP (n + 1) g_R').eval 0 = g_R'.coeff (n + 1) at hfR_ev0
  change (uRevP (n + 1) g_R').eval 1 = g_R'.eval 1 at hfR_ev1
  change (uRevP (n + 1) g_R').eval (-1) = (-1 : ℤ) ^ (n + 1) * g_R'.eval (-1) at hfR_evm1
  change (uRevP n g_N').Monic at hfN_monic
  change (uRevP n g_N').natDegree = n at hfN_deg
  change ((uRevP n g_N').map (Int.castRingHom ℚ)).Splits at hfN_split
  change (uRevP n g_N').eval 0 = g_N'.coeff n at hfN_ev0
  change (uRevP n g_N').eval 1 = g_N'.eval 1 at hfN_ev1
  change (uRevP n g_N').eval (-1) = (-1 : ℤ) ^ n * g_N'.eval (-1) at hfN_evm1
  refine ⟨A_R, B_R, A_N, B_N, hAR_deg, hBR_deg, hAN_deg, hBN_deg, hBdet, ?_⟩
  change let f_R : Polynomial ℤ := A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1)
    let f_N : Polynomial ℤ := A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1)
    f_R.Monic ∧ f_R.natDegree = n + 1 ∧ (f_R.map (Int.castRingHom ℚ)).Splits ∧
    f_N.Monic ∧ f_N.natDegree = n ∧ (f_N.map (Int.castRingHom ℚ)).Splits ∧
    Odd (A_R.eval (-1)) ∧ Odd (A_N.eval (-1)) ∧
    (A_R.eval 0) ^ 2 ≠ (B_R.eval 0) ^ 2 ∧ (A_N.eval 0) ^ 2 ≠ (B_N.eval 0) ^ 2
  dsimp only
  rw [hfR_eq, hfN_eq]
  refine ⟨hfR_monic, hfR_deg, hfR_split, hfN_monic, hfN_deg, hfN_split, ?_, ?_, ?_, ?_⟩
  · have h0 : (A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1)).eval 0 = A_R.eval (-1) := by
      simp
    rw [← h0, hfR_eq, hfR_ev0]
    exact hgR'_odd
  · have h0 : (A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1)).eval 0 = A_N.eval (-1) := by
      simp
    rw [← h0, hfN_eq, hfN_ev0]
    exact hgN'_odd
  · have h1' : (uRevP (n + 1) g_R').eval 1 = A_R.eval 0 + B_R.eval 0 := by
      rw [← hfR_eq]; simp
    have hm1' : (uRevP (n + 1) g_R').eval (-1) = A_R.eval 0 - B_R.eval 0 := by
      rw [← hfR_eq]; simp; ring
    have hne1 : A_R.eval 0 + B_R.eval 0 ≠ 0 := by
      rw [← h1', hfR_ev1, hgR'_eq, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero hε_ne hgR1
    have hnem1 : A_R.eval 0 - B_R.eval 0 ≠ 0 := by
      rw [← hm1', hfR_evm1, hgR'_eq, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hε_ne hgRm1)
    intro hsq
    have hprod : (A_R.eval 0 + B_R.eval 0) * (A_R.eval 0 - B_R.eval 0) = 0 := by linarith
    exact (mul_ne_zero hne1 hnem1) hprod
  · have h1' : (uRevP n g_N').eval 1 = A_N.eval 0 + B_N.eval 0 := by
      rw [← hfN_eq]; simp
    have hm1' : (uRevP n g_N').eval (-1) = A_N.eval 0 - B_N.eval 0 := by
      rw [← hfN_eq]; simp; ring
    have hne1 : A_N.eval 0 + B_N.eval 0 ≠ 0 := by
      rw [← h1', hfN_ev1, hgN'_eq, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero hε_ne hgN1
    have hnem1 : A_N.eval 0 - B_N.eval 0 ≠ 0 := by
      rw [← hm1', hfN_evm1, hgN'_eq, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hε_ne hgNm1)
    intro hsq
    have hprod : (A_N.eval 0 + B_N.eval 0) * (A_N.eval 0 - B_N.eval 0) = 0 := by linarith
    exact (mul_ne_zero hne1 hnem1) hprod

private theorem uRevP_splits_Q (m : ℕ) (f : Polynomial ℤ)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = m)
    (hf_ev0 : f.eval 0 ≠ 0) (hf_split : (f.map (Int.castRingHom ℚ)).Splits) :
    ((uRevP m f).map (Int.castRingHom ℚ)).Splits := by
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_monic : fQ.Monic := hf_monic.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = m := by
    dsimp [fQ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hf_deg]
  have hfQ_ev0 : fQ.eval 0 ≠ 0 := by
    dsimp [fQ]
    rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    simpa using hf_ev0
  have hcard : fQ.roots.card = m := by
    rw [← hf_split.natDegree_eq_card_roots, hfQ_deg]
  have hprod : fQ = (fQ.roots.map fun r => X - C r).prod :=
    hf_split.eq_prod_roots_of_monic hfQ_monic
  have hms_deg : ∀ t : Multiset ℚ, (t.map fun r => X - C r).prod.natDegree ≤ t.card := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b u ihu =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      calc
        ((X - C b : Polynomial ℚ) * (u.map fun r => X - C r).prod).natDegree
            ≤ (X - C b : Polynomial ℚ).natDegree + (u.map fun r => X - C r).prod.natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 1 + u.card := Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C]) ihu
        _ = u.card + 1 := by omega
  have hrev_ms : ∀ s : Multiset ℚ,
      uRevP s.card (s.map fun r => X - C r).prod = (s.map fun r => 1 - C r * X).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [uRevP]
    | cons a s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.prod_cons, Multiset.prod_cons, add_comm,
        uRevP_mul 1 s.card (X - C a) (s.map fun r => X - C r).prod
          (by rw [Polynomial.natDegree_X_sub_C]) (hms_deg s), ih]
      congr 1
      ext k
      rw [coeff_uRevP]
      rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
  rw [uRevP_map]
  change (uRevP m fQ).Splits
  have hrev_eq : uRevP m fQ = (fQ.roots.map fun r => 1 - C r * X).prod := by
    calc
      uRevP m fQ = uRevP fQ.roots.card fQ := by rw [hcard]
      _ = uRevP fQ.roots.card (fQ.roots.map fun r => X - C r).prod :=
            congrArg (uRevP fQ.roots.card) hprod
      _ = (fQ.roots.map fun r => 1 - C r * X).prod := hrev_ms fQ.roots
  rw [hrev_eq]
  refine Polynomial.Splits.multisetProd fun p hp => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
  have hr0 : r ≠ 0 := by
    intro h0
    have hrt : fQ.IsRoot r := (Polynomial.mem_roots hfQ_monic.ne_zero).mp hr
    rw [h0] at hrt
    exact hfQ_ev0 hrt
  have hlin : (1 - C r * X : Polynomial ℚ) = C (-r) * (X - C r⁻¹) := by
    rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr0]
    simp only [map_neg, map_one]
    ring
  rw [hlin]
  exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

theorem necessary :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 → H3 := by
  intro htarget n hn
  obtain ⟨A_R, B_R, A_N, B_N, hAR_deg, hBR_deg, hAN_deg, hBN_deg, hdet,
    hfR_monic, hfR_deg, hfR_split, hfN_monic, hfN_deg, hfN_split,
    hAR_odd, hAN_odd, hR_pm1, hN_pm1⟩ := htarget n hn
  let f_R : Polynomial ℤ := A_R.comp (X ^ 2 - 1) + X * B_R.comp (X ^ 2 - 1)
  let f_N : Polynomial ℤ := A_N.comp (X ^ 2 - 1) + X * B_N.comp (X ^ 2 - 1)
  have hfR_ev0 : f_R.eval 0 = A_R.eval (-1) := by
    dsimp [f_R]; simp
  have hfN_ev0 : f_N.eval 0 = A_N.eval (-1) := by
    dsimp [f_N]; simp
  have hfR_ev0_ne : f_R.eval 0 ≠ 0 := by
    rw [hfR_ev0]; obtain ⟨k, hk⟩ := hAR_odd; omega
  have hfN_ev0_ne : f_N.eval 0 ≠ 0 := by
    rw [hfN_ev0]; obtain ⟨k, hk⟩ := hAN_odd; omega
  have hpm_ne : ∀ a b : ℤ, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 ∧ a - b ≠ 0 := by
    intro a b hsq
    constructor
    · intro h0
      have : a = -b := by omega
      rw [this, neg_sq] at hsq
      exact hsq rfl
    · intro h0
      have : a = b := by omega
      rw [this] at hsq
      exact hsq rfl
  have hR_ne : f_R.eval 1 ≠ 0 ∧ f_R.eval (-1) ≠ 0 := by
    have h := hpm_ne (A_R.eval 0) (B_R.eval 0) hR_pm1
    dsimp [f_R]
    simpa [sub_eq_add_neg] using h
  have hN_ne : f_N.eval 1 ≠ 0 ∧ f_N.eval (-1) ≠ 0 := by
    have h := hpm_ne (A_N.eval 0) (B_N.eval 0) hN_pm1
    dsimp [f_N]
    simpa [sub_eq_add_neg] using h
  have hcomp_deg : ∀ (d : ℕ) (p : Polynomial ℤ), p.natDegree ≤ d →
      (p.comp (X ^ 2 - 1)).natDegree ≤ 2 * d := by
    intro d p hp
    have h1 : (X ^ 2 - 1 : Polynomial ℤ).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul hp h1).trans (by omega))
  have hfinish : ∀ (P1 P2 Q1 Q2 : Polynomial ℤ),
      P1.natDegree ≤ n / 2 →
      P2.natDegree ≤ (n - 1) / 2 →
      Q1.natDegree ≤ n / 2 →
      Q2.natDegree ≤ (n + 1) / 2 →
      P1 * Q2 - X * P2 * Q1 = 1 →
      homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1 = uRevP (n + 1) f_R →
      homP (n / 2) P1 + X * homP ((n - 1) / 2) P2 = uRevP n f_N →
      ∃ (P1 P2 Q1 Q2 : Polynomial ℤ),
        P1.natDegree ≤ n / 2 ∧ P2.natDegree ≤ (n - 1) / 2 ∧
        Q1.natDegree ≤ n / 2 ∧ Q2.natDegree ≤ (n + 1) / 2 ∧
        P1 * Q2 - X * P2 * Q1 = 1 ∧
        let g_N : Polynomial ℤ :=
          (∑ j ∈ Finset.range (n / 2 + 1), C (P1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)) +
          X * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
            C (P2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n - 1) / 2 - j)
        let g_R : Polynomial ℤ :=
          (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
            C (Q2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n + 1) / 2 - j)) +
          X * ∑ j ∈ Finset.range (n / 2 + 1), C (Q1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)
        (g_R.map (Int.castRingHom ℚ)).Splits ∧ (g_N.map (Int.castRingHom ℚ)).Splits ∧
        Odd (g_R.coeff (n + 1)) ∧ Odd (g_N.coeff n) ∧
        g_R.eval 1 ≠ 0 ∧ g_R.eval (-1) ≠ 0 ∧ g_N.eval 1 ≠ 0 ∧ g_N.eval (-1) ≠ 0 := by
    intro P1 P2 Q1 Q2 h1 h2 h3 h4 h5 hgR_eq hgN_eq
    refine ⟨P1, P2, Q1, Q2, h1, h2, h3, h4, h5, ?_⟩
    dsimp only
    change ((homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1).map (Int.castRingHom ℚ)).Splits ∧
      ((homP (n / 2) P1 + X * homP ((n - 1) / 2) P2).map (Int.castRingHom ℚ)).Splits ∧
      Odd ((homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1).coeff (n + 1)) ∧
      Odd ((homP (n / 2) P1 + X * homP ((n - 1) / 2) P2).coeff n) ∧
      (homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1).eval 1 ≠ 0 ∧
      (homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1).eval (-1) ≠ 0 ∧
      (homP (n / 2) P1 + X * homP ((n - 1) / 2) P2).eval 1 ≠ 0 ∧
      (homP (n / 2) P1 + X * homP ((n - 1) / 2) P2).eval (-1) ≠ 0
    rw [hgR_eq, hgN_eq]
    refine ⟨uRevP_splits_Q (n + 1) f_R hfR_monic hfR_deg hfR_ev0_ne hfR_split,
      uRevP_splits_Q n f_N hfN_monic hfN_deg hfN_ev0_ne hfN_split, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [coeff_uRevP, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
        hfR_ev0]
      exact hAR_odd
    · rw [coeff_uRevP, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
        hfN_ev0]
      exact hAN_odd
    · rw [uRevP_eval_one (n + 1) f_R (le_of_eq hfR_deg)]; exact hR_ne.1
    · rw [uRevP_eval_neg_one (n + 1) f_R (le_of_eq hfR_deg)]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hR_ne.2
    · rw [uRevP_eval_one n f_N (le_of_eq hfN_deg)]; exact hN_ne.1
    · rw [uRevP_eval_neg_one n f_N (le_of_eq hfN_deg)]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hN_ne.2
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 1 ≤ m := by omega
    have hd0 : (2 * m - 1) / 2 = m - 1 := by omega
    have hd1 : 2 * m / 2 = m := by omega
    have hd2 : (2 * m + 1) / 2 = m := by omega
    rw [hd2] at hAR_deg
    rw [hd1] at hBR_deg hAN_deg
    rw [hd0] at hBN_deg
    let P1 : Polynomial ℤ := uRevP m A_N
    let P2 : Polynomial ℤ := uRevP (m - 1) B_N
    let Q1 : Polynomial ℤ := uRevP m A_R
    let Q2 : Polynomial ℤ := uRevP m B_R
    have hdet_rev : P1 * Q2 - X * P2 * Q1 = 1 := by
      have hr := congrArg (uRevP (2 * m)) hdet
      have hBN_le : B_N.natDegree ≤ m := hBN_deg.trans (by omega)
      have hLHS : uRevP (2 * m) (B_N * A_R - A_N * B_R) = X * P2 * Q1 - P1 * Q2 := by
        rw [uRevP_sub, show 2 * m = m + m by omega,
          uRevP_mul m m B_N A_R hBN_le hAR_deg,
          uRevP_mul m m A_N B_R hAN_deg hBR_deg]
        have hBN_rev : uRevP m B_N = X * P2 := by
          rw [show m = (m - 1) + 1 by omega]
          exact uRevP_succ_of_le (m - 1) B_N hBN_deg
        rw [hBN_rev]
      have hRHS : uRevP (2 * m) ((-1 : Polynomial ℤ) ^ (2 * m + 1) * X ^ (2 * m)) = -1 := by
        have hsign : (-1 : Polynomial ℤ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hsign, neg_one_mul, uRevP_neg, uRevP_X_pow]
      rw [hLHS, hRHS] at hr
      linear_combination -hr
    have hgR_eq : homP ((2 * m + 1) / 2) Q2 + X * homP (2 * m / 2) Q1 = uRevP (2 * m + 1) f_R := by
      rw [hd2, hd1]
      dsimp [Q1, Q2, f_R]
      rw [homP_uRevP m B_R hBR_deg, homP_uRevP m A_R hAR_deg, uRevP_add,
        uRevP_succ_of_le (2 * m) (A_R.comp (X ^ 2 - 1)) (hcomp_deg m A_R hAR_deg),
        uRevP_X_mul (2 * m) (B_R.comp (X ^ 2 - 1))]
      ring
    have hgN_eq : homP (2 * m / 2) P1 + X * homP ((2 * m - 1) / 2) P2 = uRevP (2 * m) f_N := by
      rw [hd1, hd0]
      dsimp [P1, P2, f_N]
      rw [homP_uRevP m A_N hAN_deg, homP_uRevP (m - 1) B_N hBN_deg, uRevP_add]
      have hXB_deg : (X * B_N.comp (X ^ 2 - 1)).natDegree ≤ 2 * m - 1 := by
        calc
          (X * B_N.comp (X ^ 2 - 1)).natDegree
              ≤ (X : Polynomial ℤ).natDegree + (B_N.comp (X ^ 2 - 1)).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 1 + 2 * (m - 1) := Nat.add_le_add (by simp) (hcomp_deg (m - 1) B_N hBN_deg)
          _ = 2 * m - 1 := by omega
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      have h2m1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [h2m, uRevP_succ_of_le (2 * m - 1) (X * B_N.comp (X ^ 2 - 1)) hXB_deg,
        h2m1, uRevP_X_mul (2 * (m - 1)) (B_N.comp (X ^ 2 - 1))]
    exact hfinish P1 P2 Q1 Q2
      (by rw [hd1]; exact natDegree_uRevP_le m A_N)
      (by rw [hd0]; exact natDegree_uRevP_le (m - 1) B_N)
      (by rw [hd1]; exact natDegree_uRevP_le m A_R)
      (by rw [hd2]; exact natDegree_uRevP_le m B_R)
      hdet_rev hgR_eq hgN_eq
  · have hd0 : (2 * m + 1 - 1) / 2 = m := by omega
    have hd1 : (2 * m + 1) / 2 = m := by omega
    have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hd2] at hAR_deg
    rw [hd1] at hBR_deg hAN_deg
    rw [hd0] at hBN_deg
    let P1 : Polynomial ℤ := uRevP m B_N
    let P2 : Polynomial ℤ := uRevP m A_N
    let Q1 : Polynomial ℤ := uRevP m B_R
    let Q2 : Polynomial ℤ := uRevP (m + 1) A_R
    have hdet_rev : P1 * Q2 - X * P2 * Q1 = 1 := by
      have hr := congrArg (uRevP (2 * m + 1)) hdet
      have hAN_le : A_N.natDegree ≤ m + 1 := hAN_deg.trans (by omega)
      have hLHS : uRevP (2 * m + 1) (B_N * A_R - A_N * B_R) = P1 * Q2 - X * P2 * Q1 := by
        rw [uRevP_sub]
        have h1 : uRevP (2 * m + 1) (B_N * A_R) = P1 * Q2 := by
          rw [show 2 * m + 1 = m + (m + 1) by omega]
          exact uRevP_mul m (m + 1) B_N A_R hBN_deg hAR_deg
        have h2 : uRevP (2 * m + 1) (A_N * B_R) = X * P2 * Q1 := by
          rw [show 2 * m + 1 = (m + 1) + m by omega,
            uRevP_mul (m + 1) m A_N B_R hAN_le hBR_deg,
            uRevP_succ_of_le m A_N hAN_deg]
        rw [h1, h2]
      have hRHS : uRevP (2 * m + 1) ((-1 : Polynomial ℤ) ^ (2 * m + 1 + 1) * X ^ (2 * m + 1)) = 1 := by
        have hsign : (-1 : Polynomial ℤ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        rw [hsign, one_mul, uRevP_X_pow]
      rw [hLHS, hRHS] at hr
      exact hr
    have hgR_eq : homP ((2 * m + 1 + 1) / 2) Q2 + X * homP ((2 * m + 1) / 2) Q1 =
        uRevP (2 * m + 1 + 1) f_R := by
      rw [hd2, hd1]
      dsimp [Q1, Q2, f_R]
      rw [homP_uRevP (m + 1) A_R hAR_deg, homP_uRevP m B_R hBR_deg, uRevP_add]
      have hXB_deg : (X * B_R.comp (X ^ 2 - 1)).natDegree ≤ 2 * m + 1 := by
        calc
          (X * B_R.comp (X ^ 2 - 1)).natDegree
              ≤ (X : Polynomial ℤ).natDegree + (B_R.comp (X ^ 2 - 1)).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 1 + 2 * m := Nat.add_le_add (by simp) (hcomp_deg m B_R hBR_deg)
          _ = 2 * m + 1 := by omega
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      congr 1
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        uRevP_succ_of_le (2 * m + 1) (X * B_R.comp (X ^ 2 - 1)) hXB_deg,
        uRevP_X_mul (2 * m) (B_R.comp (X ^ 2 - 1))]
    have hgN_eq : homP ((2 * m + 1) / 2) P1 + X * homP ((2 * m + 1 - 1) / 2) P2 =
        uRevP (2 * m + 1) f_N := by
      rw [hd1, hd0]
      dsimp [P1, P2, f_N]
      rw [homP_uRevP m B_N hBN_deg, homP_uRevP m A_N hAN_deg, uRevP_add,
        uRevP_succ_of_le (2 * m) (A_N.comp (X ^ 2 - 1)) (hcomp_deg m A_N hAN_deg),
        uRevP_X_mul (2 * m) (B_N.comp (X ^ 2 - 1))]
      ring
    exact hfinish P1 P2 Q1 Q2
      (by rw [hd1]; exact natDegree_uRevP_le m B_N)
      (by rw [hd0]; exact natDegree_uRevP_le m A_N)
      (by rw [hd1]; exact natDegree_uRevP_le m B_R)
      (by rw [hd2]; exact natDegree_uRevP_le (m + 1) A_R)
      hdet_rev hgR_eq hgN_eq

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
