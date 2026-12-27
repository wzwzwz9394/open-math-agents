import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Source: reductions/wp-agrawal-s-conjecture.R1.H3.R1.H2.R1.H2.R1.lean

/-
# Elimination of `wp-agrawal-s-conjecture.R1.H3.R1.H2.R1.H2.R1.H1` (`p ≤ 300`)

From `(X^q - 1) ∣ (X - 1)^p - (X^p - 1)` in `(ZMod (p^2))[X]`, every mod-`q` coefficient bucket
sum of `(X - 1)^p - (X^p - 1)` vanishes in `ZMod (p^2)`. For `p = 2` or `p ≤ q`, the `r = 1`
bucket equals `-2` or `p` in `ZMod (p^2)`, a contradiction. For primes `7 ≤ q < p ≤ 300`, a
linear-time Pascal-row computation in `decide +kernel` verifies that bucket `r = 1` or `r = 2`
is nonzero modulo `p^2`.
-/

namespace AgrawalR1H3R1H2R1H2R1H1

open Polynomial Finset

private def bucketSum {R : Type*} [CommRing R] (N r a : ℕ) (f : Polynomial R) : R :=
  ∑ k ∈ Finset.range N, if k % r = a then f.coeff k else 0

private lemma bucketSum_zero {R : Type*} [CommRing R] (N r a : ℕ) :
    bucketSum N r a (0 : Polynomial R) = 0 := by
  simp [bucketSum]

private lemma bucketSum_add {R : Type*} [CommRing R] (N r a : ℕ) (f g : Polynomial R) :
    bucketSum N r a (f + g) = bucketSum N r a f + bucketSum N r a g := by
  simp only [bucketSum, Polynomial.coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private lemma bucketSum_sub {R : Type*} [CommRing R] (N r a : ℕ) (f g : Polynomial R) :
    bucketSum N r a (f - g) = bucketSum N r a f - bucketSum N r a g := by
  simp only [bucketSum, Polynomial.coeff_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private lemma bucketSum_sum {R : Type*} [CommRing R] (N r a : ℕ) (s : Finset ℕ)
    (F : ℕ → Polynomial R) :
    bucketSum N r a (∑ m ∈ s, F m) = ∑ m ∈ s, bucketSum N r a (F m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bucketSum_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, bucketSum_add, ih, Finset.sum_insert hx]

private lemma coeff_C_mul_X_pow_eq {R : Type*} [CommRing R] (c : R) (t k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ t).coeff k = if k = t then c else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

private lemma bucketSum_C_mul_X_pow {R : Type*} [CommRing R] {N r a t : ℕ} (c : R) (ht : t < N) :
    bucketSum N r a (Polynomial.C c * Polynomial.X ^ t) = if t % r = a then c else 0 := by
  simp only [bucketSum, coeff_C_mul_X_pow_eq]
  have h1 : (∑ k ∈ Finset.range N, if k % r = a then (if k = t then c else 0) else 0) =
      ∑ k ∈ Finset.range N, if k = t then (if t % r = a then c else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkt : k = t
    · subst hkt; simp
    · simp [hkt]
  rw [h1]
  simp [Finset.mem_range.mpr ht]

private lemma bucketSum_mul_X_pow_sub_one {R : Type*} [CommRing R] {N r a : ℕ}
    (g : Polynomial R) (hN : g.natDegree + r < N) :
    bucketSum N r a ((Polynomial.X ^ r - 1) * g) = 0 := by
  conv_lhs => rw [Polynomial.as_sum_range g]
  rw [Finset.mul_sum, bucketSum_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_lt : m < g.natDegree + 1 := Finset.mem_range.mp hm
  have hmr : m + r < N := by omega
  have hmN : m < N := by omega
  have hmul : (Polynomial.X ^ r - 1) * (Polynomial.C (g.coeff m) * Polynomial.X ^ m) =
      Polynomial.C (g.coeff m) * Polynomial.X ^ (m + r) -
        Polynomial.C (g.coeff m) * Polynomial.X ^ m := by
    rw [pow_add]; ring
  rw [← Polynomial.C_mul_X_pow_eq_monomial, hmul, bucketSum_sub, bucketSum_C_mul_X_pow _ hmr, bucketSum_C_mul_X_pow _ hmN,
    Nat.add_mod_right, sub_self]

private lemma coeff_sub_one_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ((Polynomial.X - 1 : Polynomial R) ^ n).coeff k =
      if k ≤ n then (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0 := by
  have hsub : (Polynomial.X - 1 : Polynomial R) = Polynomial.X + Polynomial.C (-1 : R) := by
    simp [sub_eq_add_neg]
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (Polynomial.X ^ i * Polynomial.C (-1 : R) ^ (n - i) * (n.choose i : Polynomial R)).coeff k =
        if k = i then (-1 : R) ^ (n - i) * (Nat.choose n i : R) else 0 := by
    intro i _
    have heq : Polynomial.X ^ i * Polynomial.C (-1 : R) ^ (n - i) * (n.choose i : Polynomial R) =
        Polynomial.C ((-1 : R) ^ (n - i) * (Nat.choose n i : R)) * Polynomial.X ^ i := by
      rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul]
      ring
    rw [heq, coeff_C_mul_X_pow_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; exact if_neg (Ne.symm hbk)
    · intro habs; exact absurd hmem habs
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    exact if_neg (by omega)

private lemma coeff_agrawal_odd {R : Type*} [CommRing R] {n : ℕ} (hodd : Odd n) (k : ℕ) :
    (((Polynomial.X - 1 : Polynomial R) ^ n - (Polynomial.X ^ n - 1)).coeff k) =
      if 1 ≤ k ∧ k < n then (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0 := by
  have hn1 : 1 ≤ n := by rcases hodd with ⟨t, rfl⟩; omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_sub_one_pow, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  by_cases h0 : k = 0
  · subst h0
    have hn0 : (0 : ℕ) ≠ n := by omega
    simp [hodd.neg_one_pow, hn0]
  · by_cases hlt : k < n
    · have h1 : 1 ≤ k := by omega
      have hle : k ≤ n := by omega
      have hne : k ≠ n := by omega
      simp [h1, hlt, hle, hne, h0]
    · by_cases hkn : k = n
      · subst hkn
        simp [h0]
      · have hgt : ¬ k ≤ n := by omega
        simp [hlt, hgt, hkn, h0]

private lemma bucketSum_agrawal_odd {R : Type*} [CommRing R] {N n r a : ℕ}
    (hodd : Odd n) (hnN : n < N) :
    bucketSum N r a ((Polynomial.X - 1 : Polynomial R) ^ n - (Polynomial.X ^ n - 1)) =
      ∑ k ∈ Finset.range n, if 1 ≤ k ∧ k % r = a then
        (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0 := by
  unfold bucketSum
  have h1 : (∑ k ∈ Finset.range N, if k % r = a then
      (((Polynomial.X - 1 : Polynomial R) ^ n - (Polynomial.X ^ n - 1)).coeff k) else 0) =
      ∑ k ∈ Finset.range N, if k < n then
        (if 1 ≤ k ∧ k % r = a then (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_agrawal_odd hodd]
    by_cases hkn : k < n <;> by_cases h1k : 1 ≤ k <;> by_cases hmod : k % r = a <;>
      simp [hkn, h1k, hmod]
  rw [h1]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hnN))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (Finset.mem_range.mp hk)]
  · intro k _ hkn
    rw [Finset.mem_range] at hkn
    rw [if_neg hkn]

private def nextRowAux (M : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [prev % M]
  | prev, x :: xs => ((prev + x) % M) :: nextRowAux M x xs

private def pascalRow (M : ℕ) : ℕ → List ℕ
  | 0 => [1 % M]
  | n + 1 => nextRowAux M 0 (pascalRow M n)

private lemma nextRowAux_len (M prev : ℕ) (L : List ℕ) :
    (nextRowAux M prev L).length = L.length + 1 := by
  induction L generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [nextRowAux, ih]

private lemma pascalRow_len (M n : ℕ) : (pascalRow M n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, nextRowAux_len, ih]

private lemma nextRowAux_getElem (M : ℕ) :
    ∀ (L : List ℕ) (prev k : ℕ) (hk : k < (nextRowAux M prev L).length),
      (nextRowAux M prev L)[k]'hk =
        ((match k with | 0 => prev | j + 1 => L.getD j 0) + L.getD k 0) % M := by
  intro L
  induction L with
  | nil =>
    intro prev k hk
    have hk0 : k = 0 := by simp [nextRowAux] at hk; omega
    subst hk0
    simp [nextRowAux]
  | cons x xs ih =>
    intro prev k hk
    cases k with
    | zero => simp [nextRowAux]
    | succ j =>
      simp only [nextRowAux, List.getElem_cons_succ]
      rw [ih x j]
      cases j with
      | zero => simp
      | succ m => simp

private lemma pascalRow_getElem (M n : ℕ) :
    ∀ k (hk : k < (pascalRow M n).length), (pascalRow M n)[k]'hk = Nat.choose n k % M := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp [pascalRow] at hk; omega
    subst hk0
    simp [pascalRow]
  | succ n ih =>
    intro k hk
    have hlen : (pascalRow M n).length = n + 1 := pascalRow_len M n
    have hk_le : k < n + 2 := by rw [pascalRow_len] at hk; exact hk
    have hk' : k < (nextRowAux M 0 (pascalRow M n)).length := hk
    change (nextRowAux M 0 (pascalRow M n))[k]'hk' = Nat.choose (n + 1) k % M
    rw [nextRowAux_getElem]
    cases k with
    | zero =>
      have h0 : 0 < (pascalRow M n).length := by omega
      rw [List.getD_eq_getElem _ _ h0, ih 0 h0]
      simp
    | succ k =>
      dsimp only
      have hkl : k < (pascalRow M n).length := by omega
      rw [List.getD_eq_getElem _ _ hkl, ih k hkl]
      by_cases hkr : k + 1 < (pascalRow M n).length
      · rw [List.getD_eq_getElem _ _ hkr, ih (k + 1) hkr, Nat.choose_succ_succ]
        exact (Nat.add_mod (Nat.choose n k) (Nat.choose n (k + 1)) M).symm
      · have hk_n : k = n := by omega
        rw [List.getD_eq_default _ _ (by omega)]
        subst hk_n
        simp

private def bucketListAux (M n r a : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc
  | k, acc, c :: rest =>
    let acc' :=
      if (k % r == a) && (k != 0) && Nat.blt k n then
        let term := if (n - k) % 2 == 0 then c else (M - c % M) % M
        (acc + term) % M
      else acc
    bucketListAux M n r a (k + 1) acc' rest

private lemma neg_term_cast {M c : ℕ} (hM : 0 < M) :
    (((M - c % M) % M : ℕ) : ZMod M) = -(c : ZMod M) := by
  have hlt : c % M < M := Nat.mod_lt c hM
  rw [ZMod.natCast_mod]
  have hadd : ((M - c % M : ℕ) : ZMod M) + ((c % M : ℕ) : ZMod M) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), ZMod.natCast_self]
  rw [ZMod.natCast_mod] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

private lemma cond_bool_iff (n r a k : ℕ) :
    (((k % r == a) && (k != 0) && Nat.blt k n) = true) ↔ (1 ≤ k ∧ k < n ∧ k % r = a) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq]
  omega

private lemma bucketListAux_cast {M n r a : ℕ} (hM : 0 < M) :
    ∀ (L : List ℕ) (k0 acc : ℕ),
      (∀ j (hj : j < L.length), L[j]'hj = Nat.choose n (k0 + j) % M) →
      ((bucketListAux M n r a k0 acc L : ℕ) : ZMod M) =
        (acc : ZMod M) + ∑ j ∈ Finset.range L.length,
          if 1 ≤ k0 + j ∧ k0 + j < n ∧ (k0 + j) % r = a then
            (-1 : ZMod M) ^ (n - (k0 + j)) * (Nat.choose n (k0 + j) : ZMod M)
          else 0 := by
  intro L
  induction L with
  | nil =>
    intro k0 acc _
    simp [bucketListAux]
  | cons c rest ih =>
    intro k0 acc hL
    have hc : c = Nat.choose n k0 % M := by
      have h0 := hL 0 (by simp)
      simpa only [List.getElem_cons_zero, add_zero] using h0
    have hrest : ∀ j (hj : j < rest.length), rest[j]'hj = Nat.choose n ((k0 + 1) + j) % M := by
      intro j hj
      have h := hL (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rwa [show k0 + (j + 1) = (k0 + 1) + j by omega] at h
    unfold bucketListAux
    rw [ih (k0 + 1) _ hrest]
    simp only [List.length_cons, Finset.sum_range_succ']
    have hshift : ∀ j ∈ Finset.range rest.length,
        (if 1 ≤ k0 + 1 + j ∧ k0 + 1 + j < n ∧ (k0 + 1 + j) % r = a then
          (-1 : ZMod M) ^ (n - (k0 + 1 + j)) * (Nat.choose n (k0 + 1 + j) : ZMod M) else 0) =
        (if 1 ≤ k0 + (j + 1) ∧ k0 + (j + 1) < n ∧ (k0 + (j + 1)) % r = a then
          (-1 : ZMod M) ^ (n - (k0 + (j + 1))) * (Nat.choose n (k0 + (j + 1)) : ZMod M) else 0) := by
      intro j _
      have heq : k0 + 1 + j = k0 + (j + 1) := by omega
      rw [heq]
    rw [Finset.sum_congr rfl hshift]
    by_cases hcond : 1 ≤ k0 ∧ k0 < n ∧ k0 % r = a
    · have hcb : ((k0 % r == a) && (k0 != 0) && Nat.blt k0 n) = true := (cond_bool_iff n r a k0).mpr hcond
      simp only [hcb, ↓reduceIte, if_pos hcond, add_zero]
      rw [ZMod.natCast_mod, Nat.cast_add]
      have hterm : ((if ((n - k0) % 2 == 0) = true then c else (M - c % M) % M : ℕ) : ZMod M) =
          (-1 : ZMod M) ^ (n - k0) * (Nat.choose n k0 : ZMod M) := by
        by_cases hev : (n - k0) % 2 = 0
        · have hevb : ((n - k0) % 2 == 0) = true := beq_iff_eq.mpr hev
          have hEven : Even (n - k0) := Nat.even_iff.mpr hev
          rw [if_pos hevb, hEven.neg_one_pow, one_mul, hc, ZMod.natCast_mod]
        · have hevb : ((n - k0) % 2 == 0) ≠ true := by simp [hev]
          have hOdd : Odd (n - k0) := Nat.odd_iff.mpr (by omega)
          rw [if_neg hevb, hOdd.neg_one_pow, neg_one_mul, neg_term_cast hM, hc, ZMod.natCast_mod]
      rw [hterm]
      ring
    · have hcb : ((k0 % r == a) && (k0 != 0) && Nat.blt k0 n) ≠ true := by
        intro h; exact hcond ((cond_bool_iff n r a k0).mp h)
      simp only [if_neg hcb, if_neg hcond, add_zero]

private lemma bucketList_eq_bucketSum {M n r a : ℕ} (hM : 0 < M) (hodd : Odd n) {N : ℕ}
    (hnN : n < N) :
    ((bucketListAux M n r a 0 0 (pascalRow M n) : ℕ) : ZMod M) =
      bucketSum N r a ((Polynomial.X - 1 : Polynomial (ZMod M)) ^ n - (Polynomial.X ^ n - 1)) := by
  rw [bucketListAux_cast hM (pascalRow M n) 0 0 (fun j hj => by simpa using pascalRow_getElem M n j hj)]
  rw [bucketSum_agrawal_odd hodd hnN, pascalRow_len M n]
  simp only [Nat.cast_zero, zero_add, Finset.sum_range_succ, lt_self_iff_false, false_and,
    and_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  by_cases h1 : 1 ≤ k <;> by_cases h2 : k % r = a <;> simp [h1, h2, hkn]

private lemma bucketListAux_lt (M n r a : ℕ) (hM : 0 < M) :
    ∀ (L : List ℕ) (k0 acc : ℕ), acc < M → bucketListAux M n r a k0 acc L < M := by
  intro L
  induction L with
  | nil => intro k0 acc hacc; exact hacc
  | cons c rest ih =>
    intro k0 acc hacc
    unfold bucketListAux
    apply ih
    by_cases hcond : ((k0 % r == a) && (k0 != 0) && Nat.blt k0 n) = true
    · rw [if_pos hcond]; exact Nat.mod_lt _ hM
    · rw [if_neg hcond]; exact hacc

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) f

private def isPrimeNat (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n 2 n

private lemma noDivFrom_of_prime {n d f : ℕ} (hp : n.Prime) (hd : 2 ≤ d) :
    noDivFrom n d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases h1 : d * d > n
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      · rw [if_neg h2]; exact ih (by omega)

private lemma isPrimeNat_of_prime {n : ℕ} (hp : n.Prime) : isPrimeNat n = true := by
  unfold isPrimeNat
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp (by omega)⟩

private lemma noDivFrom_sound {n d f : ℕ} (h : noDivFrom n d f = true)
    (hf : d + f > n) : ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction f generalizing d with
  | zero =>
    intro k hdk hkk
    nlinarith
  | succ f ih =>
    unfold noDivFrom at h
    by_cases h1 : d * d > n
    · intro k hdk hkk
      nlinarith
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h
        intro k hdk hkk hdvd
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact ih h (by omega) k (by omega) hkk hdvd

private lemma prime_of_isPrimeNat {n : ℕ} (h : isPrimeNat n = true) : n.Prime := by
  unfold isPrimeNat at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmn hdvd => ?_⟩
  by_cases hsq : m * m ≤ n
  · exact noDivFrom_sound h.2 (by omega) m hm2 hsq hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by nlinarith
    have hksq : k * k ≤ n := by nlinarith
    exact noDivFrom_sound h.2 (by omega) k hk2 hksq ⟨m, by linarith⟩


private def checkQs (p : ℕ) (row : List ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    checkQs p row q &&
      (!(Nat.ble 7 (q + 1) && isPrimeNat (q + 1)) ||
        bucketListAux (p * p) p (q + 1) 1 0 0 row != 0 ||
        bucketListAux (p * p) p (q + 1) 2 0 0 row != 0)

private lemma checkQs_spec {p Q q : ℕ} {row : List ℕ} (hchk : checkQs p row Q = true)
    (hqQ : q ≤ Q) (hq7 : 7 ≤ q) (hq : q.Prime) :
    bucketListAux (p * p) p q 1 0 0 row ≠ 0 ∨ bucketListAux (p * p) p q 2 0 0 row ≠ 0 := by
  induction Q with
  | zero => omega
  | succ k ih =>
    simp only [checkQs, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hqQ with rfl | hlt
    · have h7 : Nat.ble 7 (k + 1) = true := Nat.ble_eq.mpr hq7
      have hpr := isPrimeNat_of_prime hq
      have hcur := hchk.2
      simp only [h7, hpr, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        bne_iff_ne] at hcur
      exact hcur
    · exact ih hchk.1 (by omega)

private def checkPs : ℕ → Bool
  | 0 => true
  | p + 1 =>
    checkPs p &&
      (!(Nat.ble 11 (p + 1) && isPrimeNat (p + 1)) ||
        checkQs (p + 1) (pascalRow ((p + 1) * (p + 1)) (p + 1)) p)

private lemma checkPs_spec {P p q : ℕ} (hchk : checkPs P = true)
    (hpP : p ≤ P) (hp : p.Prime) (hq : q.Prime) (hq7 : 7 ≤ q) (hqp : q < p) :
    bucketListAux (p * p) p q 1 0 0 (pascalRow (p * p) p) ≠ 0 ∨
      bucketListAux (p * p) p q 2 0 0 (pascalRow (p * p) p) ≠ 0 := by
  induction P with
  | zero => have := hp.two_le; omega
  | succ k ih =>
    simp only [checkPs, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hpP with rfl | hlt
    · have hp11 : 11 ≤ k + 1 := by
        by_contra hlt11
        have h8910 : k + 1 = 8 ∨ k + 1 = 9 ∨ k + 1 = 10 := by omega
        rcases h8910 with h | h | h <;> (rw [h] at hp; exact absurd hp (by decide))
      have h11 : Nat.ble 11 (k + 1) = true := Nat.ble_eq.mpr hp11
      have hpr := isPrimeNat_of_prime hp
      have hcur := hchk.2
      simp only [h11, hpr, Bool.and_self, Bool.not_true, Bool.false_or] at hcur
      exact checkQs_spec hcur (by omega) hq7 hq
    · exact ih hchk.1 (by omega)

private lemma h_chk_all : checkPs 300 = true := by decide +kernel

private lemma solution_impl : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p q hp300 hp hq hq7 hpq heq
  have hmem : ((Polynomial.X - 1) ^ p - (Polynomial.X ^ p - 1) : Polynomial (ZMod (p ^ 2))) ∈
      Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _) :=
    Ideal.Quotient.eq.mp heq
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  set N := max (g.natDegree + q + 1) (p + 1)
  have hNg : g.natDegree + q < N := by omega
  have hNp : p < N := by omega
  have hzero : ∀ a : ℕ,
      bucketSum N q a ((Polynomial.X - 1 : Polynomial (ZMod (p ^ 2))) ^ p - (Polynomial.X ^ p - 1)) = 0 := by
    intro a
    rw [hg]
    exact bucketSum_mul_X_pow_sub_one g hNg
  by_cases hp2 : p = 2
  · subst hp2
    have hpoly : ((Polynomial.X - 1 : Polynomial (ZMod (2 ^ 2))) ^ 2 - (Polynomial.X ^ 2 - 1)) =
        Polynomial.C (-2 : ZMod (2 ^ 2)) * Polynomial.X ^ 1 +
          Polynomial.C (2 : ZMod (2 ^ 2)) * Polynomial.X ^ 0 := by
      simp only [pow_one, pow_zero, mul_one, map_neg, map_ofNat]; ring
    have hz1 := hzero 1
    rw [hpoly, bucketSum_add, bucketSum_C_mul_X_pow _ (by omega),
      bucketSum_C_mul_X_pow _ (by omega)] at hz1
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    have h0q : 0 % q ≠ 1 := by simp
    rw [if_pos h1q, if_neg h0q, add_zero] at hz1
    exact absurd hz1 (by decide)
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    by_cases hqp : q < p
    · have hM : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      have hsq : p ^ 2 = p * p := sq p
      have hne := checkPs_spec h_chk_all hp300 hp hq hq7 hqp
      have hb0 : ∀ a : ℕ, bucketListAux (p * p) p q a 0 0 (pascalRow (p * p) p) = 0 := by
        intro a
        have hcast := bucketList_eq_bucketSum (M := p * p) (n := p) (r := q) (a := a) hM hodd hNp
        have hz : bucketSum N q a ((Polynomial.X - 1 : Polynomial (ZMod (p * p))) ^ p -
            (Polynomial.X ^ p - 1)) = 0 := by
          rw [← hsq]; exact hzero a
        rw [hz] at hcast
        have hmod0 : bucketListAux (p * p) p q a 0 0 (pascalRow (p * p) p) % (p * p) = 0 := by
          have := (ZMod.natCast_eq_zero_iff _ (p * p)).mp hcast
          exact Nat.mod_eq_zero_of_dvd this
        have hlt := bucketListAux_lt (p * p) p q a hM (pascalRow (p * p) p) 0 0 hM
        rwa [Nat.mod_eq_of_lt hlt] at hmod0
      rcases hne with h1 | h2
      · exact h1 (hb0 1)
      · exact h2 (hb0 2)
    · have hpq_lt : p < q := by omega
      have hz1 := hzero 1
      rw [bucketSum_agrawal_odd hodd hNp] at hz1
      have hsingle : (∑ k ∈ Finset.range p, if 1 ≤ k ∧ k % q = 1 then
          (-1 : ZMod (p ^ 2)) ^ (p - k) * (Nat.choose p k : ZMod (p ^ 2)) else 0) =
          (p : ZMod (p ^ 2)) := by
        have h1mem : 1 ∈ Finset.range p := Finset.mem_range.mpr hp.one_lt
        rw [Finset.sum_eq_single 1]
        · have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
          have hev : Even (p - 1) := by rcases hodd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
          simp [h1q, hev.neg_one_pow]
        · intro k hk hk1
          have hkp : k < p := Finset.mem_range.mp hk
          have hkq : k % q = k := Nat.mod_eq_of_lt (by omega)
          rw [hkq]
          exact if_neg (by omega)
        · intro habs; exact absurd h1mem habs
      rw [hsingle] at hz1
      have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hz1
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
      nlinarith [hp.two_le]

end AgrawalR1H3R1H2R1H2R1H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 :=
  AgrawalR1H3R1H2R1H2R1H1.solution_impl
