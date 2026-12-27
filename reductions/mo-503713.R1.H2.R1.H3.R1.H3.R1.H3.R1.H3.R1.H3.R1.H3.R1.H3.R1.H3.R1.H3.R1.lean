import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Palindromic Cayley-Alexander splitting reduction for MathOverflow 503713.

This reduction collapses the four-polynomial quarter-degree SL2(Z[X]) unimodular system
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
into a single palindromic integer polynomial splitting problem with no matrices, no
determinants, no homogenization sums, no parity conditions, and no floor-division bounds:
  for every n > 2, there exists a palindromic integer polynomial B of degree at most 2*n
  with B(0) != 0 such that X^(n + 1) + (X - 1) * B splits completely over Q.

Under the Cayley transform X = (T - 1) / (T + 1), any odd-root factor 1 - (2*y + 1)*X
corresponds to the consecutive-integer linear factor (y + 1) - y*T. Because
W = X^(n + 1) + (X - 1) * B satisfies W(1) = 1 and W + rev(W) = X^n * (X + 1), Gauss
factorization forces W = prod_i ((y_i + 1) - y_i * X), splitting its factors into n and
n + 1 terms gives g_N and g_R satisfying g_N(X)*g_R(-X) + g_N(-X)*g_R(X) = 2*(1 - X^2)^n,
and inverting the even-odd homogenization recovers the unimodular quadruple (P1, P2, Q1, Q2).

This reduction splits the target into three hypotheses:
  H1: Consecutive-integer factorization of splitting integer polynomials with W(1) = 1.
  H2: Even-odd homogenization inversion from g_N*g_R(-X) + g_N(-X)*g_R = 2*(1 - X^2)^n
      to a quarter-degree SL2(Z[X]) quadruple (P1, P2, Q1, Q2).
  H3: Pure palindromic Alexander-polynomial splitting existence for every n > 2.

The companion theorem necessary proves that any solution to the unimodular SL2(Z[X])
target yields a palindromic splitting witness B, certifying that this reduction is lossless.
-/

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset

private noncomputable def uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

private noncomputable def homP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d - j)

private noncomputable def cayleyP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * (1 + X) ^ k * (1 - X) ^ (d - k)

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

private theorem uRevP_X_pow_le {R : Type*} [CommRing R] (d k : ℕ) (hk : k ≤ d) :
    uRevP d (X ^ k : Polynomial R) = X ^ (d - k) := by
  ext j
  rw [coeff_uRevP, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

private theorem uRevP_mul {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (p q : Polynomial R)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    uRevP (d₁ + d₂) (p * q) = uRevP d₁ p * uRevP d₂ q := by
  have hp' : p = ∑ i ∈ Finset.range (d₁ + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' : q = ∑ j ∈ Finset.range (d₂ + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp', hq', Finset.sum_mul_sum]
  rw [uRevP_sum]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1),
      uRevP (d₁ + d₂) (∑ j ∈ Finset.range (d₂ + 1), (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (C (p.coeff i) * X ^ (d₁ - i)) * (C (q.coeff j) * X ^ (d₂ - j)) := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [uRevP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
        C (p.coeff i * q.coeff j) * X ^ (i + j) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, uRevP_C_mul, uRevP_X_pow_le (d₁ + d₂) (i + j) (by omega)]
    rw [map_mul, show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul_sum]
  congr 1
  · conv_rhs => rw [hp']
    rw [uRevP_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [uRevP_C_mul, uRevP_X_pow_le d₁ i hi']
  · conv_rhs => rw [hq']
    rw [uRevP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [uRevP_C_mul, uRevP_X_pow_le d₂ j hj']

private theorem uRevP_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    uRevP s.card (∏ i ∈ s, f i) = ∏ i ∈ s, uRevP 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    cases k <;> simp [coeff_uRevP, Polynomial.coeff_one]
  | insert a s ha ih =>
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ s.card := by
      calc
        (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
        _ = s.card := by simp
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      add_comm, uRevP_mul 1 s.card (f a) (∏ i ∈ s, f i) (hf a (Finset.mem_insert_self a s)) hdeg_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem uRevP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (p : Polynomial R) :
    (uRevP d p).map f = uRevP d (p.map f) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_uRevP]
  split_ifs <;> simp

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
  simpa [Nat.add_sub_cancel] using (Finset.sum_range_reflect (fun j => p.coeff j) (d + 1))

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

private theorem cayleyP_add (d : ℕ) (p q : Polynomial ℤ) :
    cayleyP d (p + q) = cayleyP d p + cayleyP d q := by
  dsimp [cayleyP]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, map_add]
  ring

private theorem cayleyP_C_mul (d : ℕ) (a : ℤ) (p : Polynomial ℤ) :
    cayleyP d (C a * p) = C a * cayleyP d p := by
  dsimp [cayleyP]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  ring

private theorem cayleyP_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℤ) :
    cayleyP d (∑ i ∈ s, f i) = ∑ i ∈ s, cayleyP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cayleyP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cayleyP_add, ih]

private theorem cayleyP_X_pow (d k : ℕ) (hk : k ≤ d) :
    cayleyP d (X ^ k) = (1 + X) ^ k * (1 - X) ^ (d - k) := by
  dsimp [cayleyP]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_X_pow, if_neg hbk, map_zero, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem cayleyP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    cayleyP (d₁ + d₂) (p * q) = cayleyP d₁ p * cayleyP d₂ q := by
  have hp' : p = ∑ i ∈ Finset.range (d₁ + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' : q = ∑ j ∈ Finset.range (d₂ + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp', hq', Finset.sum_mul_sum]
  rw [cayleyP_sum]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1),
      cayleyP (d₁ + d₂)
          (∑ j ∈ Finset.range (d₂ + 1), (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (C (p.coeff i) * (1 + X) ^ i * (1 - X) ^ (d₁ - i)) *
        (C (q.coeff j) * (1 + X) ^ j * (1 - X) ^ (d₂ - j)) := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cayleyP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
        C (p.coeff i * q.coeff j) * X ^ (i + j) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, cayleyP_C_mul, cayleyP_X_pow (d₁ + d₂) (i + j) (by omega)]
    rw [map_mul, pow_add, show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul_sum]
  rfl

private theorem cayleyP_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    cayleyP s.card (∏ i ∈ s, f i) = ∏ i ∈ s, cayleyP 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cayleyP]
  | insert a s ha ih =>
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ s.card := by
      calc
        (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
        _ = s.card := by simp
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      add_comm, cayleyP_mul 1 s.card (f a) (∏ i ∈ s, f i) (hf a (Finset.mem_insert_self a s)) hdeg_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private theorem cayleyP_uRevP (d : ℕ) (p : Polynomial ℤ) :
    cayleyP d (uRevP d p) = (cayleyP d p).comp (-X) := by
  dsimp [cayleyP]
  rw [finsetSum_comp]
  have h1 : ∑ k ∈ Finset.range (d + 1), C ((uRevP d p).coeff k) * (1 + X) ^ k * (1 - X) ^ (d - k) =
      ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * (1 + X) ^ k * (1 - X) ^ (d - k) :=
    Finset.sum_congr rfl fun k hk => by
      rw [coeff_uRevP, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [h1]
  have href := Finset.sum_range_reflect
    (fun k => (C (p.coeff k) * (1 + X) ^ k * (1 - X) ^ (d - k)).comp (-X)) (d + 1)
  rw [← href]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - 1 - k = d - k by omega, show d - (d - k) = k by omega]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hsub : (1 + (-X : Polynomial ℤ)) = 1 - X := by ring
  have hadd : (1 - (-X : Polynomial ℤ)) = 1 + X := by ring
  rw [hsub, hadd]
  ring

private theorem cayleyP_cayleyP (d : ℕ) (p : Polynomial ℤ) (_hp : p.natDegree ≤ d) :
    cayleyP d (cayleyP d p) = C ((2 : ℤ) ^ d) * (uRevP d p).comp (-X) := by
  have hpow_cay : ∀ (m : ℕ) (q : Polynomial ℤ), q.natDegree ≤ 1 →
      cayleyP m (q ^ m) = (cayleyP 1 q) ^ m := by
    intro m q hq
    induction m with
    | zero => simp [cayleyP]
    | succ m ih =>
      have hqm : (q ^ m).natDegree ≤ m :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m hq).trans (by omega))
      rw [pow_succ, pow_succ, cayleyP_mul m 1 (q ^ m) q hqm hq, ih]
  have h1p : cayleyP 1 (1 + X : Polynomial ℤ) = 2 := by
    dsimp [cayleyP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      add_zero, zero_add, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self, map_one]
    ring
  have h1m : cayleyP 1 (1 - X : Polynomial ℤ) = -2 * X := by
    dsimp [cayleyP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      sub_zero, zero_sub, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self, map_one, map_neg]
    ring
  have hdeg1p : (1 + X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hdeg1m : (1 - X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  conv_lhs => arg 2; dsimp only [cayleyP]
  rw [cayleyP_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      cayleyP d (C (p.coeff k) * (1 + X) ^ k * (1 - X) ^ (d - k)) =
      C ((2 : ℤ) ^ d) * (C (p.coeff k) * (-X) ^ (d - k)) := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, cayleyP_C_mul]
    have hsplit : d = k + (d - k) := by omega
    have hd1 : ((1 + X : Polynomial ℤ) ^ k).natDegree ≤ k :=
      Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k hdeg1p).trans (by omega))
    have hd2 : ((1 - X : Polynomial ℤ) ^ (d - k)).natDegree ≤ d - k :=
      Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d - k) hdeg1m).trans (by omega))
    have hcm := cayleyP_mul k (d - k) ((1 + X) ^ k) ((1 - X) ^ (d - k)) hd1 hd2
    rw [← hsplit] at hcm
    rw [hcm, hpow_cay k (1 + X) hdeg1p, hpow_cay (d - k) (1 - X) hdeg1m, h1p, h1m]
    have h2pow : (C ((2 : ℤ) ^ d) : Polynomial ℤ) = (2 : Polynomial ℤ) ^ k * (2 : Polynomial ℤ) ^ (d - k) := by
      rw [← pow_add, ← hsplit]
      simp
    have hneg2 : (-2 * X : Polynomial ℤ) ^ (d - k) = (2 : Polynomial ℤ) ^ (d - k) * (-X) ^ (d - k) := by
      rw [show (-2 * X : Polynomial ℤ) = 2 * (-X) by ring, mul_pow]
    rw [h2pow, hneg2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  dsimp [uRevP]
  rw [finsetSum_comp]
  rw [← Finset.sum_range_reflect (fun k => C (p.coeff k) * (-X : Polynomial ℤ) ^ (d - k)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - 1 - k = d - k by omega, show d - (d - k) = k by omega]
  simp

private theorem cayleyP_injective (d : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (heq : cayleyP d p = cayleyP d q) : p = q := by
  have h2 := congrArg (cayleyP d) heq
  rw [cayleyP_cayleyP d p hp, cayleyP_cayleyP d q hq] at h2
  have h2ne : (C ((2 : ℤ) ^ d) : Polynomial ℤ) ≠ 0 := by
    rw [ne_eq, Polynomial.C_eq_zero]
    positivity
  have hcomp := mul_left_cancel₀ h2ne h2
  have hcomp2 := congrArg (fun r : Polynomial ℤ => r.comp (-X)) hcomp
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp,
    neg_neg, Polynomial.comp_X, Polynomial.comp_X] at hcomp2
  have hrev := congrArg (uRevP d) hcomp2
  rw [uRevP_uRevP d p hp, uRevP_uRevP d q hq] at hrev
  exact hrev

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

private theorem homP_add (d : ℕ) (p q : Polynomial ℤ) :
    homP d (p + q) = homP d p + homP d q := by
  dsimp [homP]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add, map_add]
  ring

private theorem homP_sub (d : ℕ) (p q : Polynomial ℤ) :
    homP d (p - q) = homP d p - homP d q := by
  dsimp [homP]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_sub, map_sub]
  ring

private theorem homP_C_mul (d : ℕ) (a : ℤ) (p : Polynomial ℤ) :
    homP d (C a * p) = C a * homP d p := by
  dsimp [homP]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  ring

private theorem homP_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℤ) :
    homP d (∑ i ∈ s, f i) = ∑ i ∈ s, homP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, homP_add, ih]

private theorem homP_X_pow (d k : ℕ) (hk : k ≤ d) :
    homP d (X ^ k) = X ^ (2 * k) * (1 - X ^ 2) ^ (d - k) := by
  dsimp [homP]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_X_pow, if_neg hbk, map_zero, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem homP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    homP (d₁ + d₂) (p * q) = homP d₁ p * homP d₂ q := by
  have hp' : p = ∑ i ∈ Finset.range (d₁ + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' : q = ∑ j ∈ Finset.range (d₂ + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp', hq', Finset.sum_mul_sum]
  rw [homP_sum]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1),
      homP (d₁ + d₂)
          (∑ j ∈ Finset.range (d₂ + 1), (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (C (p.coeff i) * X ^ (2 * i) * (1 - X ^ 2) ^ (d₁ - i)) *
        (C (q.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d₂ - j)) := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [homP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
        C (p.coeff i * q.coeff j) * X ^ (i + j) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, homP_C_mul, homP_X_pow (d₁ + d₂) (i + j) (by omega)]
    rw [map_mul, show 2 * (i + j) = 2 * i + 2 * j by omega, pow_add,
      show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul_sum]
  rfl

private theorem homP_comp_neg (d : ℕ) (p : Polynomial ℤ) :
    (homP d p).comp (-X) = homP d p := by
  dsimp [homP]
  rw [finsetSum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp, neg_sq]
  have heven : (-X : Polynomial ℤ) ^ (2 * j) = X ^ (2 * j) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [heven]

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

private theorem prod_fin_split (n : ℕ) {α : Type*} [CommMonoid α] (f : Fin (2 * n + 1) → α) :
    (∏ i : Fin (2 * n + 1), f i) =
      (∏ i : Fin n, f ⟨i.1, by omega⟩) * ∏ k : Fin (n + 1), f ⟨n + k.1, by omega⟩ := by
  have h1 : (∏ i : Fin (2 * n + 1), f i) = ∏ i ∈ Finset.range (2 * n + 1),
      if h : i < 2 * n + 1 then f ⟨i, h⟩ else 1 := by
    refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.2
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
    · intro i _; simp [i.2]
  have h2 : (∏ i : Fin n, f ⟨i.1, by omega⟩) =
      ∏ i ∈ Finset.range n, if h : i < 2 * n + 1 then f ⟨i, h⟩ else 1 := by
    refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.2
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      have hi : i.1 < 2 * n + 1 := by omega
      simp only [dif_pos hi]
  have h3 : (∏ k : Fin (n + 1), f ⟨n + k.1, by omega⟩) =
      ∏ k ∈ Finset.range (n + 1), if h : n + k < 2 * n + 1 then f ⟨n + k, h⟩ else 1 := by
    refine Finset.prod_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr k.2
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
    · intro k _
      have hk : n + k.1 < 2 * n + 1 := by omega
      simp only [dif_pos hk]
  have hrange : Finset.range (2 * n + 1) = Finset.range (n + (n + 1)) := by congr 1; omega
  rw [h1, h2, h3, hrange, Finset.prod_range_add]

/-- Consecutive-integer factorization: any integer polynomial W of exact degree m with
W(1) = 1 that splits completely over Q factors over Z as a product of m consecutive-integer
linear factors (y_i + 1) - y_i * X. -/
def H1 : Prop :=
  ∀ (m : ℕ) (W : Polynomial ℤ),
    W.natDegree = m → W.eval 1 = 1 → (W.map (Int.castRingHom ℚ)).Splits →
    ∃ y : Fin m → ℤ, W = ∏ i : Fin m, (C (y i + 1) - C (y i) * X)

/-- Even-odd homogenization inversion to SL2(Z[X]): any pair of integer polynomials g_N
(degree at most n) and g_R (degree at most n + 1) satisfying the Cayley-Alexander identity
g_N * g_R(-X) + g_N(-X) * g_R = 2 * (1 - X^2)^n lifts to a quarter-degree SL2(Z[X])
quadruple (P1, P2, Q1, Q2) solving P1 * Q2 - X * P2 * Q1 = 1 whose homogenized sums
recover g_N and g_R. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (g_N g_R : Polynomial ℤ),
    g_N.natDegree ≤ n → g_R.natDegree ≤ n + 1 →
    g_N * g_R.comp (-X) + g_N.comp (-X) * g_R = 2 * (1 - X ^ 2) ^ n →
    ∃ (P1 P2 Q1 Q2 : Polynomial ℤ),
      P1.natDegree ≤ n / 2 ∧ P2.natDegree ≤ (n - 1) / 2 ∧
      Q1.natDegree ≤ n / 2 ∧ Q2.natDegree ≤ (n + 1) / 2 ∧
      P1 * Q2 - X * P2 * Q1 = 1 ∧
      (∑ j ∈ Finset.range (n / 2 + 1), C (P1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j)) +
        X * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          C (P2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n - 1) / 2 - j) = g_N ∧
      (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
        C (Q2.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ ((n + 1) / 2 - j)) +
        X * ∑ j ∈ Finset.range (n / 2 + 1),
          C (Q1.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (n / 2 - j) = g_R

/-- Pure palindromic Alexander-polynomial splitting: for every n > 2 there exists a
palindromic integer polynomial B of degree at most 2*n with B(0) != 0 such that
X^(n + 1) + (X - 1) * B splits completely over Q. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ B : Polynomial ℤ,
      B.natDegree ≤ 2 * n ∧
      B.eval 0 ≠ 0 ∧
      (∀ k : ℕ, k ≤ 2 * n → B.coeff (2 * n - k) = B.coeff k) ∧
      ((X ^ (n + 1) + (X - 1) * B).map (Int.castRingHom ℚ)).Splits

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨B, hBdeg, hB0, hBpal, hWsplit⟩ := h3 n hn
  let W : Polynomial ℤ := X ^ (n + 1) + (X - 1) * B
  have hBrev : uRevP (2 * n) B = B := by
    ext k
    rw [coeff_uRevP]
    split_ifs with hle
    · exact hBpal k hle
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hWdeg_le : W.natDegree ≤ 2 * n + 1 := by
    dsimp [W]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp; omega) ?_)
    have hXm1 : (X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hWrev : W + uRevP (2 * n + 1) W = X ^ n * (X + 1) := by
    dsimp [W]
    rw [uRevP_add]
    have h1' : uRevP (2 * n + 1) (X ^ (n + 1) : Polynomial ℤ) = X ^ n := by
      rw [uRevP_X_pow_le (2 * n + 1) (n + 1) (by omega), show 2 * n + 1 - (n + 1) = n by omega]
    have hXm1_deg : (X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hXm1_rev : uRevP 1 (X - 1 : Polynomial ℤ) = 1 - X := by
      ext k
      rw [coeff_uRevP]
      rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    have h2' : uRevP (2 * n + 1) ((X - 1) * B) = (1 - X) * B := by
      rw [show 2 * n + 1 = 1 + 2 * n by omega, uRevP_mul 1 (2 * n) (X - 1) B hXm1_deg hBdeg,
        hXm1_rev, hBrev]
    rw [h1', h2']
    ring
  have hW0 : W.eval 0 ≠ 0 := by
    dsimp [W]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      zero_pow (by omega : n + 1 ≠ 0), zero_add, zero_sub, neg_one_mul, neg_ne_zero]
    exact hB0
  have hWtop : W.coeff (2 * n + 1) ≠ 0 := by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hWrev
    rw [Polynomial.coeff_add, coeff_uRevP, if_pos (Nat.zero_le _), Nat.sub_zero,
      Polynomial.coeff_zero_eq_eval_zero] at hc
    have hrhs0 : (X ^ n * (X + 1) : Polynomial ℤ).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    rw [hrhs0] at hc
    intro h0
    rw [h0, add_zero] at hc
    exact hW0 hc
  have hWdeg : W.natDegree = 2 * n + 1 :=
    le_antisymm hWdeg_le (Polynomial.le_natDegree_of_ne_zero hWtop)
  have hW1 : W.eval 1 = 1 := by
    dsimp [W]
    simp
  obtain ⟨y, hWy⟩ := h1 (2 * n + 1) W hWdeg hW1 hWsplit
  have hy_ne : ∀ i : Fin (2 * n + 1), y i ≠ 0 ∧ y i ≠ -1 := by
    intro i
    constructor
    · intro h0
      have hdeg_lt : W.natDegree < 2 * n + 1 := by
        rw [hWy, ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin (2 * n + 1) => C (y j + 1) - C (y j) * X) (Finset.mem_univ i)]
        have hfac0 : (C (y i + 1) - C (y i) * X : Polynomial ℤ) = 1 := by
          simp [h0]
        rw [hfac0, one_mul]
        calc
          (∏ j ∈ Finset.univ.erase i, (C (y j + 1) - C (y j) * X : Polynomial ℤ)).natDegree
              ≤ ∑ j ∈ Finset.univ.erase i, (C (y j + 1) - C (y j) * X : Polynomial ℤ).natDegree :=
                Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => by
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
                · rw [Polynomial.natDegree_C]; omega
                · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          _ = 2 * n := by simp
          _ < 2 * n + 1 := by omega
      omega
    · intro hm1
      apply hW0
      rw [hWy, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm1])
  let u : Polynomial ℤ := ∏ i : Fin n, (C (y ⟨i.1, by omega⟩ + 1) - C (y ⟨i.1, by omega⟩) * X)
  let vs : Polynomial ℤ := ∏ k : Fin (n + 1),
    (C (y ⟨n + k.1, by omega⟩ + 1) - C (y ⟨n + k.1, by omega⟩) * X)
  let v : Polynomial ℤ := uRevP (n + 1) vs
  have hlin_deg : ∀ a b : ℤ, (C a - C b * X : Polynomial ℤ).natDegree ≤ 1 := fun a b =>
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hu_deg : u.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    exact (Finset.sum_le_sum fun i _ => hlin_deg _ _).trans (by simp)
  have hvs_deg : vs.natDegree ≤ n + 1 := by
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    exact (Finset.sum_le_sum fun k _ => hlin_deg _ _).trans (by simp)
  have hv_deg : v.natDegree ≤ n + 1 := natDegree_uRevP_le (n + 1) vs
  have hW_split_uv : W = u * vs := by
    rw [hWy]
    exact prod_fin_split n (fun j => C (y j + 1) - C (y j) * X)
  have huv_id : u * vs + uRevP n u * v = X ^ n * (X + 1) := by
    have hrev : uRevP (2 * n + 1) W = uRevP n u * v := by
      rw [hW_split_uv, show 2 * n + 1 = n + (n + 1) by omega,
        uRevP_mul n (n + 1) u vs hu_deg hvs_deg]
    rw [← hW_split_uv, ← hrev]
    exact hWrev
  let g_N : Polynomial ℤ := cayleyP n u
  let g_R : Polynomial ℤ := cayleyP (n + 1) v
  have hcay_lin : ∀ z : ℤ, cayleyP 1 (C (z + 1) - C z * X) = 1 - C (2 * z + 1) * X := by
    intro z
    dsimp [cayleyP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide,
      sub_zero, zero_sub, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self,
      map_neg, map_add, map_mul, map_ofNat, map_one]
    ring
  have hrev_lin : ∀ z : ℤ, uRevP 1 (C (z + 1) - C z * X) = C (-z) + C (z + 1) * X := by
    intro z
    ext k
    rw [coeff_uRevP]
    rcases k with _ | _ | k
    · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_C, Polynomial.coeff_C_mul_X, show (1 : ℕ) ≠ 0 by decide,
        show (0 : ℕ) ≠ 1 by decide, zero_sub, add_zero]
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_C, Polynomial.coeff_C_mul_X, show (0 : ℕ) ≠ 1 by decide,
        show (1 : ℕ) ≠ 0 by decide, sub_zero, zero_add]
    · simp only [show ¬ (k + 2 ≤ 1) by omega, ↓reduceIte, Polynomial.coeff_add,
        Polynomial.coeff_C, Polynomial.coeff_C_mul_X, show k + 2 ≠ 0 by omega,
        show k + 2 ≠ 1 by omega, add_zero]
  have hcay_lin_rev : ∀ z : ℤ, cayleyP 1 (C (-z) + C (z + 1) * X) = 1 + C (2 * z + 1) * X := by
    intro z
    dsimp [cayleyP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide,
      add_zero, zero_add, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self,
      map_neg, map_add, map_mul, map_ofNat, map_one]
    ring
  have hgN_prod : g_N = ∏ i : Fin n, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X) := by
    dsimp [g_N, u]
    have hprod := cayleyP_prod (Finset.univ : Finset (Fin n))
      (fun i => C (y ⟨i.1, by omega⟩ + 1) - C (y ⟨i.1, by omega⟩) * X) (fun i _ => hlin_deg _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod]
    refine Finset.prod_congr rfl fun i _ => hcay_lin _
  have hv_prod : v = ∏ k : Fin (n + 1),
      (C (-y ⟨n + k.1, by omega⟩) + C (y ⟨n + k.1, by omega⟩ + 1) * X) := by
    dsimp [v, vs]
    have hprod := uRevP_prod (Finset.univ : Finset (Fin (n + 1)))
      (fun k => C (y ⟨n + k.1, by omega⟩ + 1) - C (y ⟨n + k.1, by omega⟩) * X)
      (fun k _ => hlin_deg _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod]
    refine Finset.prod_congr rfl fun k _ => hrev_lin _
  have hgR_prod : g_R = ∏ k : Fin (n + 1), (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X) := by
    dsimp [g_R]
    rw [hv_prod]
    have hlin2 : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        (C (-y ⟨n + k.1, by omega⟩) + C (y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ).natDegree ≤ 1 := by
      intro k _
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hprod := cayleyP_prod (Finset.univ : Finset (Fin (n + 1)))
      (fun k => C (-y ⟨n + k.1, by omega⟩) + C (y ⟨n + k.1, by omega⟩ + 1) * X) hlin2
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod]
    refine Finset.prod_congr rfl fun k _ => hcay_lin_rev _
  have hgN_deg : g_N.natDegree ≤ n := by
    rw [hgN_prod]
    calc
      (∏ i : Fin n, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X : Polynomial ℤ)).natDegree
          ≤ ∑ i : Fin n, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      _ = n := by simp
  have hgR_deg : g_R.natDegree ≤ n + 1 := by
    rw [hgR_prod]
    calc
      (∏ k : Fin (n + 1), (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ)).natDegree
          ≤ ∑ k : Fin (n + 1), (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k : Fin (n + 1), 1 := Finset.sum_le_sum fun k _ => by
            exact (Polynomial.natDegree_add_le _ _).trans
              (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      _ = n + 1 := by simp
  have hcay_id : g_N * g_R.comp (-X) + g_N.comp (-X) * g_R = 2 * (1 - X ^ 2) ^ n := by
    have h1' := congrArg (cayleyP (2 * n + 1)) huv_id
    rw [cayleyP_add, show 2 * n + 1 = n + (n + 1) by omega,
      cayleyP_mul n (n + 1) u vs hu_deg hvs_deg,
      cayleyP_mul n (n + 1) (uRevP n u) v (natDegree_uRevP_le n u) hv_deg,
      cayleyP_uRevP n u] at h1'
    have hvs_eq : vs = uRevP (n + 1) v := (uRevP_uRevP (n + 1) vs hvs_deg).symm
    have hvs_cay : cayleyP (n + 1) vs = g_R.comp (-X) := by
      rw [hvs_eq, cayleyP_uRevP (n + 1) v]
    have hrhs_cay : cayleyP (n + (n + 1)) (X ^ n * (X + 1)) = 2 * (1 - X ^ 2) ^ n := by
      have hsplit : (X ^ n * (X + 1) : Polynomial ℤ) = X ^ (n + 1) + X ^ n := by ring
      rw [hsplit, cayleyP_add, cayleyP_X_pow (n + (n + 1)) (n + 1) (by omega),
        cayleyP_X_pow (n + (n + 1)) n (by omega),
        show n + (n + 1) - (n + 1) = n by omega,
        show n + (n + 1) - n = n + 1 by omega]
      have hsq : ((1 + X : Polynomial ℤ) * (1 - X)) ^ n = (1 - X ^ 2) ^ n := by
        congr 1; ring
      rw [← hsq, mul_pow]
      ring
    rw [hvs_cay, hrhs_cay] at h1'
    exact h1'
  obtain ⟨P1, P2, Q1, Q2, hP1deg, hP2deg, hQ1deg, hQ2deg, hdet, hhomN, hhomR⟩ :=
    h2 n (by omega) g_N g_R hgN_deg hgR_deg hcay_id
  refine ⟨P1, P2, Q1, Q2, hP1deg, hP2deg, hQ1deg, hQ2deg, hdet, ?_⟩
  dsimp only
  rw [hhomN, hhomR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgR_prod, Polynomial.map_prod]
    refine Polynomial.Splits.prod fun k _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom]
    let c : ℚ := ((2 * y ⟨n + k.1, by omega⟩ + 1 : ℤ) : ℚ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (by omega : 2 * y ⟨n + k.1, by omega⟩ + 1 ≠ 0)
    have hlin : (1 + C c * X : Polynomial ℚ) = C c * (X - C (-c⁻¹)) := by
      rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ hc]
      simp only [map_neg, map_one]
      ring
    rw [hlin]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)
  · rw [hgN_prod, Polynomial.map_prod]
    refine Polynomial.Splits.prod fun i _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom]
    let c : ℚ := ((2 * y ⟨i.1, by omega⟩ + 1 : ℤ) : ℚ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact_mod_cast (by omega : 2 * y ⟨i.1, by omega⟩ + 1 ≠ 0)
    have hlin : (1 - C c * X : Polynomial ℚ) = C (-c) * (X - C c⁻¹) := by
      rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hc]
      simp only [map_neg, map_one]
      ring
    rw [hlin]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)
  · rw [hgR_prod]
    have hcoeff : (∏ k : Fin (n + 1), (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ)).coeff (n + 1) =
        ∏ k : Fin (n + 1), (2 * y ⟨n + k.1, by omega⟩ + 1) := by
      have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
      have hgen : ∀ (S : Finset (Fin (n + 1))),
          (∏ k ∈ S, (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ)).coeff S.card =
            ∏ k ∈ S, (2 * y ⟨n + k.1, by omega⟩ + 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
          have hdegS : (∏ k ∈ S, (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ)).natDegree ≤ S.card := by
            calc
              _ ≤ ∑ k ∈ S, (1 + C (2 * y ⟨n + k.1, by omega⟩ + 1) * X : Polynomial ℤ).natDegree :=
                Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ _k ∈ S, 1 := Finset.sum_le_sum fun k _ =>
                (Polynomial.natDegree_add_le _ _).trans
                  (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
              _ = S.card := by simp
          rw [add_mul, one_mul, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegS), zero_add,
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]
      simpa [hcard] using hgen Finset.univ
    rw [hcoeff]
    have hprod_odd : ∀ (S : Finset (Fin (n + 1))),
        Odd (∏ k ∈ S, (2 * y ⟨n + k.1, by omega⟩ + 1)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        exact Odd.mul ⟨y ⟨n + a.1, by omega⟩, rfl⟩ ih
    exact hprod_odd Finset.univ
  · rw [hgN_prod]
    have hcoeff : (∏ i : Fin n, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X : Polynomial ℤ)).coeff n =
        ∏ i : Fin n, (-(2 * y ⟨i.1, by omega⟩ + 1)) := by
      have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
      have hgen : ∀ (S : Finset (Fin n)),
          (∏ i ∈ S, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X : Polynomial ℤ)).coeff S.card =
            ∏ i ∈ S, (-(2 * y ⟨i.1, by omega⟩ + 1)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
          have hdegS : (∏ i ∈ S, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X : Polynomial ℤ)).natDegree ≤ S.card := by
            calc
              _ ≤ ∑ i ∈ S, (1 - C (2 * y ⟨i.1, by omega⟩ + 1) * X : Polynomial ℤ).natDegree :=
                Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ =>
                (Polynomial.natDegree_sub_le _ _).trans
                  (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
              _ = S.card := by simp
          rw [sub_mul, one_mul, Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegS), zero_sub,
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih, neg_mul]
      simpa [hcard] using hgen Finset.univ
    rw [hcoeff]
    have hprod_odd : ∀ (S : Finset (Fin n)),
        Odd (∏ i ∈ S, (-(2 * y ⟨i.1, by omega⟩ + 1))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        exact Odd.mul (Odd.neg ⟨y ⟨a.1, by omega⟩, rfl⟩) ih
    exact hprod_odd Finset.univ
  · rw [hgR_prod, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      have := (hy_ne ⟨n + k.1, by omega⟩).2
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
  · rw [hgR_prod, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      have := (hy_ne ⟨n + k.1, by omega⟩).1
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
  · rw [hgN_prod, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := (hy_ne ⟨i.1, by omega⟩).1
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
  · rw [hgN_prod, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := (hy_ne ⟨i.1, by omega⟩).2
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega

private theorem uRevP_splits_Q_of_eval_zero_ne (m : ℕ) (g : Polynomial ℤ)
    (hg_deg : g.natDegree ≤ m) (hg_ev0 : g.eval 0 ≠ 0) (hg_top : g.coeff m ≠ 0)
    (hg_split : (g.map (Int.castRingHom ℚ)).Splits) :
    ((uRevP m g).map (Int.castRingHom ℚ)).Splits := by
  let gQ : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hgQ_deg : gQ.natDegree = m := by
    dsimp [gQ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact le_antisymm hg_deg (Polynomial.le_natDegree_of_ne_zero hg_top)
  have hgQ_ne : gQ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff m) h0
    simp only [gQ, Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hc
    exact hg_top (by simpa using hc)
  have hgQ_ev0 : gQ.eval 0 ≠ 0 := by
    dsimp [gQ]
    rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    simpa using hg_ev0
  have hcard : gQ.roots.card = m := by
    rw [← hg_split.natDegree_eq_card_roots, hgQ_deg]
  have hprod : gQ = C gQ.leadingCoeff * (gQ.roots.map fun r => X - C r).prod :=
    hg_split.eq_prod_roots
  have hms_deg : ∀ t : Multiset ℚ, (t.map fun r => X - C r).prod.natDegree ≤ t.card := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b u ihu =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_X_sub_C]; omega)
  have hrev_ms : ∀ s : Multiset ℚ,
      uRevP s.card (s.map fun r => X - C r).prod = (s.map fun r => 1 - C r * X).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      ext k
      cases k <;> simp [coeff_uRevP, Polynomial.coeff_one]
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
  change (uRevP m gQ).Splits
  have hrev_eq : uRevP m gQ = C gQ.leadingCoeff * (gQ.roots.map fun r => 1 - C r * X).prod := by
    calc
      uRevP m gQ = uRevP gQ.roots.card gQ := by rw [hcard]
      _ = uRevP gQ.roots.card (C gQ.leadingCoeff * (gQ.roots.map fun r => X - C r).prod) :=
            congrArg (uRevP gQ.roots.card) hprod
      _ = C gQ.leadingCoeff * uRevP gQ.roots.card (gQ.roots.map fun r => X - C r).prod :=
            uRevP_C_mul _ _ _
      _ = C gQ.leadingCoeff * (gQ.roots.map fun r => 1 - C r * X).prod := by rw [hrev_ms]
  rw [hrev_eq]
  refine (Polynomial.Splits.C _).mul (Polynomial.Splits.multisetProd fun p hp => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
  have hr0 : r ≠ 0 := by
    intro h0
    have hrt : gQ.IsRoot r := (Polynomial.mem_roots hgQ_ne).mp hr
    rw [h0] at hrt
    exact hgQ_ev0 hrt
  have hlin : (1 - C r * X : Polynomial ℚ) = C (-r) * (X - C r⁻¹) := by
    rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr0]
    simp only [map_neg, map_one]
    ring
  rw [hlin]
  exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

theorem necessary :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 → H3 := by
  intro htarget n hn
  obtain ⟨P1, P2, Q1, Q2, hP1deg, hP2deg, hQ1deg, hQ2deg, hdet,
    hgR_split, hgN_split, hgR_odd, hgN_odd, hgR1, hgRm1, hgN1, hgNm1⟩ := htarget n hn
  let g_N : Polynomial ℤ := homP (n / 2) P1 + X * homP ((n - 1) / 2) P2
  let g_R : Polynomial ℤ := homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1
  change (g_R.map (Int.castRingHom ℚ)).Splits at hgR_split
  change (g_N.map (Int.castRingHom ℚ)).Splits at hgN_split
  change Odd (g_R.coeff (n + 1)) at hgR_odd
  change Odd (g_N.coeff n) at hgN_odd
  change g_R.eval 1 ≠ 0 at hgR1
  change g_R.eval (-1) ≠ 0 at hgRm1
  change g_N.eval 1 ≠ 0 at hgN1
  change g_N.eval (-1) ≠ 0 at hgNm1
  have hgN_deg : g_N.natDegree ≤ n := by
    dsimp [g_N]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_homP_le (n / 2) P1).trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (by simp : (X : Polynomial ℤ).natDegree ≤ 1)
          (natDegree_homP_le ((n - 1) / 2) P2)).trans (by omega))
  have hgR_deg : g_R.natDegree ≤ n + 1 := by
    dsimp [g_R]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_homP_le ((n + 1) / 2) Q2).trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (by simp : (X : Polynomial ℤ).natDegree ≤ 1)
          (natDegree_homP_le (n / 2) Q1)).trans (by omega))
  let F : Polynomial ℤ := g_N * g_R.comp (-X)
  have hgR_neg_deg : (g_R.comp (-X)).natDegree ≤ n + 1 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hgR_deg
  have hF_deg : F.natDegree ≤ 2 * n + 1 := by
    dsimp [F]
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hF_ev0 : F.eval 0 = 1 := by
    have hmul0 : P1.eval 0 * Q2.eval 0 = 1 := by
      have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) hdet
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, zero_mul, sub_zero] at h0
      exact h0
    dsimp [F, g_N, g_R]
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, neg_zero, Polynomial.eval_add, homP_eval_zero, zero_mul, add_zero]
    exact hmul0
  have hF_sym : F + F.comp (-X) = 2 * (1 - X ^ 2) ^ n := by
    have hgN_neg : g_N.comp (-X) = homP (n / 2) P1 - X * homP ((n - 1) / 2) P2 := by
      dsimp [g_N]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, homP_comp_neg, homP_comp_neg]
      ring
    have hgR_neg : g_R.comp (-X) = homP ((n + 1) / 2) Q2 - X * homP (n / 2) Q1 := by
      dsimp [g_R]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, homP_comp_neg, homP_comp_neg]
      ring
    have hF_neg : F.comp (-X) = g_N.comp (-X) * g_R := by
      dsimp [F]
      rw [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp,
        neg_neg, Polynomial.comp_X]
    have hhom_det : homP (n / 2) P1 * homP ((n + 1) / 2) Q2 -
        X ^ 2 * (homP ((n - 1) / 2) P2 * homP (n / 2) Q1) = (1 - X ^ 2) ^ n := by
      have h1' : homP n (P1 * Q2) = homP (n / 2) P1 * homP ((n + 1) / 2) Q2 := by
        conv_lhs => rw [show n = n / 2 + (n + 1) / 2 by omega]
        exact homP_mul (n / 2) ((n + 1) / 2) P1 Q2 hP1deg hQ2deg
      have h2' : homP n (X * P2 * Q1) = X ^ 2 * (homP ((n - 1) / 2) P2 * homP (n / 2) Q1) := by
        have hP2Q1_deg : (P2 * Q1).natDegree ≤ (n - 1) / 2 + n / 2 :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP2deg hQ1deg)
        conv_lhs => rw [mul_assoc, show n = 1 + ((n - 1) / 2 + n / 2) by omega]
        rw [homP_mul 1 ((n - 1) / 2 + n / 2) X (P2 * Q1) (by simp) hP2Q1_deg,
          homP_mul ((n - 1) / 2) (n / 2) P2 Q1 hP2deg hQ1deg]
        have hX1 : homP 1 (X : Polynomial ℤ) = X ^ 2 := by
          simpa using homP_X_pow 1 1 (le_refl 1)
        rw [hX1]
      have h3' : homP n (1 : Polynomial ℤ) = (1 - X ^ 2) ^ n := by
        simpa using homP_X_pow n 0 (Nat.zero_le n)
      rw [← h1', ← h2', ← homP_sub, hdet, h3']
    rw [hF_neg]
    dsimp [F]
    rw [hgN_neg, hgR_neg]
    dsimp [g_N, g_R]
    linear_combination 2 * hhom_det
  have hF_top_odd : Odd (F.coeff (2 * n + 1)) := by
    have hcoeff : F.coeff (2 * n + 1) = g_N.coeff n * (g_R.comp (-X)).coeff (n + 1) := by
      dsimp [F]
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (n, n + 1)]
      · intro b hb hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
        by_cases h1' : b.1 > n
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        · have h2' : b.2 > n + 1 := by
            by_contra hle
            apply hne
            ext <;> omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g_R.comp (-X)) (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hmem
    have hneg_coeff : (g_R.comp (-X)).coeff (n + 1) = (-1 : ℤ) ^ (n + 1) * g_R.coeff (n + 1) := by
      have hcomp_c : ∀ k : ℕ, (g_R.comp (-X)).coeff k = (-1 : ℤ) ^ k * g_R.coeff k := by
        intro k
        rw [show (-X : Polynomial ℤ) = C (-1 : ℤ) * X by simp, Polynomial.comp_C_mul_X_coeff]
        ring
      exact hcomp_c (n + 1)
    rw [hcoeff, hneg_coeff]
    have hpow_odd : Odd ((-1 : ℤ) ^ (n + 1)) := by
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]; norm_num
      · rw [hk, pow_succ, pow_mul]; norm_num
    exact hgN_odd.mul (hpow_odd.mul hgR_odd)
  have hF_top_ne : F.coeff (2 * n + 1) ≠ 0 := by
    obtain ⟨k, hk⟩ := hF_top_odd; omega
  have hF_split : (F.map (Int.castRingHom ℚ)).Splits := by
    dsimp [F]
    rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    exact hgN_split.mul hgR_split.comp_neg_X
  let R : Polynomial ℤ := uRevP (2 * n + 1) F
  have hR_deg : R.natDegree = 2 * n + 1 := by
    apply le_antisymm (natDegree_uRevP_le (2 * n + 1) F)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_uRevP, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hF_ev0]
    norm_num
  have hR_monic : R.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hR_deg, coeff_uRevP, if_pos (le_refl _),
      Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hF_ev0]
  have hR_split : (R.map (Int.castRingHom ℚ)).Splits :=
    uRevP_splits_Q_of_eval_zero_ne (2 * n + 1) F hF_deg (by rw [hF_ev0]; norm_num) hF_top_ne hF_split
  obtain ⟨s, hRs⟩ := PretzelAnchor.monic_splits_over_int (2 * n + 1) R hR_monic hR_deg hR_split
  have hs_odd : ∀ i : Fin (2 * n + 1), Odd (s i) := by
    have hR0_odd : Odd (R.eval 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_uRevP, if_pos (Nat.zero_le _), Nat.sub_zero]
      exact hF_top_odd
    have hprod_eq : R.eval 0 = -(∏ i : Fin (2 * n + 1), s i) := by
      rw [hRs, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hodd1 : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd1, neg_one_mul]
    rw [hprod_eq] at hR0_odd
    have hprod_odd : Odd (∏ i : Fin (2 * n + 1), s i) := by
      simpa using hR0_odd.neg
    intro i
    have hdvd : s i ∣ ∏ j : Fin (2 * n + 1), s j :=
      Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hdvd
    obtain ⟨k, hk⟩ := hprod_odd
    rcases Int.even_or_odd (s i) with ⟨t, ht⟩ | hodd
    · exfalso
      rw [ht] at hm
      have hpar : 2 * (t * m) = 2 * k + 1 := by linarith
      omega
    · exact hodd
  have hs_ne_pm1 : ∀ i : Fin (2 * n + 1), s i ≠ 1 ∧ s i ≠ -1 := by
    have hF1 : F.eval 1 ≠ 0 := by
      dsimp [F]
      rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      exact mul_ne_zero hgN1 hgRm1
    have hFm1 : F.eval (-1) ≠ 0 := by
      dsimp [F]
      rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
      exact mul_ne_zero hgNm1 hgR1
    have hR1 : R.eval 1 ≠ 0 := by
      dsimp [R]; rw [uRevP_eval_one (2 * n + 1) F hF_deg]; exact hF1
    have hRm1 : R.eval (-1) ≠ 0 := by
      dsimp [R]; rw [uRevP_eval_neg_one (2 * n + 1) F hF_deg]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hFm1
    intro i
    constructor
    · intro h1'
      apply hR1
      rw [hRs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1'])
    · intro hm1'
      apply hRm1
      rw [hRs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm1'])
  let y : Fin (2 * n + 1) → ℤ := fun i => (s i - 1) / 2
  have hy_eq : ∀ i : Fin (2 * n + 1), 2 * y i + 1 = s i := by
    intro i
    obtain ⟨k, hk⟩ := hs_odd i
    dsimp [y]
    omega
  have hy_ne : ∀ i : Fin (2 * n + 1), y i ≠ 0 ∧ y i ≠ -1 := by
    intro i
    have h1' := hs_ne_pm1 i
    have h2' := hy_eq i
    omega
  have hF_prod : F = ∏ i : Fin (2 * n + 1), (1 - C (2 * y i + 1) * X) := by
    have hrev := congrArg (uRevP (2 * n + 1)) hRs
    rw [show uRevP (2 * n + 1) R = F from uRevP_uRevP (2 * n + 1) F hF_deg] at hrev
    have hprod := uRevP_prod (Finset.univ : Finset (Fin (2 * n + 1)))
      (fun i => X - C (s i)) (fun i _ => by rw [Polynomial.natDegree_X_sub_C])
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    rw [hrev, hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    ext k
    rw [coeff_uRevP, hy_eq i]
    rcases k with _ | _ | k
    · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
        show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide, sub_zero]
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
        show (1 : ℕ) ≠ 0 by decide, zero_sub]
    · simp only [show ¬ (k + 2 ≤ 1) by omega, ↓reduceIte, Polynomial.coeff_sub,
        Polynomial.coeff_one, Polynomial.coeff_C_mul_X, show k + 2 ≠ 0 by omega,
        show k + 2 ≠ 1 by omega, sub_zero]
  let W : Polynomial ℤ := ∏ i : Fin (2 * n + 1), (C (y i + 1) - C (y i) * X)
  have hlin_deg : ∀ a b : ℤ, (C a - C b * X : Polynomial ℤ).natDegree ≤ 1 := fun a b =>
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hW_deg : W.natDegree ≤ 2 * n + 1 := by
    dsimp [W]
    calc
      _ ≤ ∑ i : Fin (2 * n + 1), (C (y i + 1) - C (y i) * X : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin (2 * n + 1), 1 := Finset.sum_le_sum fun i _ => hlin_deg _ _
      _ = 2 * n + 1 := by simp
  have hW_cay : cayleyP (2 * n + 1) W = F := by
    dsimp [W]
    have hprod := cayleyP_prod (Finset.univ : Finset (Fin (2 * n + 1)))
      (fun i => C (y i + 1) - C (y i) * X) (fun i _ => hlin_deg _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod, hF_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [cayleyP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide,
      sub_zero, zero_sub, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self,
      map_neg, map_add, map_mul, map_ofNat, map_one]
    ring
  have hW_rev : W + uRevP (2 * n + 1) W = X ^ n * (X + 1) := by
    apply cayleyP_injective (2 * n + 1)
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le hW_deg (natDegree_uRevP_le _ _))
    · have h1' : (X ^ n * (X + 1) : Polynomial ℤ) = X ^ (n + 1) + X ^ n := by ring
      rw [h1']
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp; omega) (by simp; omega))
    · rw [cayleyP_add, cayleyP_uRevP, hW_cay, hF_sym]
      have hsplit : (X ^ n * (X + 1) : Polynomial ℤ) = X ^ (n + 1) + X ^ n := by ring
      rw [hsplit, cayleyP_add, cayleyP_X_pow (2 * n + 1) (n + 1) (by omega),
        cayleyP_X_pow (2 * n + 1) n (by omega),
        show 2 * n + 1 - (n + 1) = n by omega,
        show 2 * n + 1 - n = n + 1 by omega]
      have hsq : ((1 + X : Polynomial ℤ) * (1 - X)) ^ n = (1 - X ^ 2) ^ n := by
        congr 1; ring
      rw [← hsq, mul_pow]
      ring
  have hW_eval1 : W.eval 1 = 1 := by
    dsimp [W]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one fun i _ => by simp
  have hW_eval0 : W.eval 0 ≠ 0 := by
    dsimp [W]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := (hy_ne i).2
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_zero, sub_zero]
      omega
  have hdvd : (X - 1 : Polynomial ℤ) ∣ (W - X ^ (n + 1)) := by
    rw [show (X - 1 : Polynomial ℤ) = X - C 1 by simp, Polynomial.dvd_iff_isRoot,
      Polynomial.IsRoot, Polynomial.eval_sub, hW_eval1]
    simp
  obtain ⟨B, hB_eq⟩ := hdvd
  have hW_eq_B : W = X ^ (n + 1) + (X - 1) * B := by linear_combination hB_eq
  have hXm1_monic : (X - 1 : Polynomial ℤ).Monic := by
    rw [show (X - 1 : Polynomial ℤ) = X - C 1 by simp]
    exact Polynomial.monic_X_sub_C 1
  have hXm1_deg : (X - 1 : Polynomial ℤ).natDegree = 1 := by
    rw [show (X - 1 : Polynomial ℤ) = X - C 1 by simp]
    exact Polynomial.natDegree_X_sub_C 1
  have hB_deg : B.natDegree ≤ 2 * n := by
    by_cases hB0' : B = 0
    · rw [hB0', Polynomial.natDegree_zero]; omega
    · have hprod_deg : ((X - 1) * B).natDegree = 1 + B.natDegree := by
        rw [hXm1_monic.natDegree_mul' hB0', hXm1_deg]
      have hle : ((X - 1) * B).natDegree ≤ 2 * n + 1 := by
        rw [← hB_eq]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le hW_deg (by simp; omega))
      omega
  have hB_ev0 : B.eval 0 ≠ 0 := by
    intro h0
    apply hW_eval0
    rw [hW_eq_B]
    simp [zero_pow (by omega : n + 1 ≠ 0), h0]
  have hB_pal : ∀ k : ℕ, k ≤ 2 * n → B.coeff (2 * n - k) = B.coeff k := by
    have hrev_eq : uRevP (2 * n) B = B := by
      have h1' := hW_rev
      rw [hW_eq_B, uRevP_add] at h1'
      have hXp : uRevP (2 * n + 1) (X ^ (n + 1) : Polynomial ℤ) = X ^ n := by
        rw [uRevP_X_pow_le (2 * n + 1) (n + 1) (by omega), show 2 * n + 1 - (n + 1) = n by omega]
      have hXm1_rev : uRevP 1 (X - 1 : Polynomial ℤ) = 1 - X := by
        ext k
        rw [coeff_uRevP]
        rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
      have hmul_rev : uRevP (2 * n + 1) ((X - 1) * B) = (1 - X) * uRevP (2 * n) B := by
        rw [show 2 * n + 1 = 1 + 2 * n by omega,
          uRevP_mul 1 (2 * n) (X - 1) B (le_of_eq hXm1_deg) hB_deg, hXm1_rev]
      rw [hXp, hmul_rev] at h1'
      have hfac : (X - 1 : Polynomial ℤ) * (B - uRevP (2 * n) B) = 0 := by
        linear_combination h1'
      have hdiff0 := (mul_eq_zero.mp hfac).resolve_left hXm1_monic.ne_zero
      exact (sub_eq_zero.mp hdiff0).symm
    intro k hk
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff k) hrev_eq
    rw [coeff_uRevP, if_pos hk] at hc
    exact hc
  have hW_split : ((X ^ (n + 1) + (X - 1) * B).map (Int.castRingHom ℚ)).Splits := by
    rw [← hW_eq_B]
    dsimp [W]
    rw [Polynomial.map_prod]
    refine Polynomial.Splits.prod fun i _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      Int.coe_castRingHom]
    let c : ℚ := (y i : ℚ)
    have hc : c ≠ 0 := Int.cast_ne_zero.mpr (hy_ne i).1
    have hlin : (C ((y i + 1 : ℤ) : ℚ) - C c * X : Polynomial ℚ) =
        C (-c) * (X - C (((y i + 1 : ℤ) : ℚ) / c)) := by
      rw [mul_sub, ← map_mul, neg_mul, mul_div_cancel₀ _ hc]
      simp only [map_neg]
      ring
    rw [hlin]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)
  exact ⟨B, hB_deg, hB_ev0, hB_pal, hW_split⟩

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
