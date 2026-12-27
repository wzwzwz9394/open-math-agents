import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1
import Mathlib

-- Source: reductions/wp-agrawal-s-conjecture.R1.H3.R2.H2.R1.lean

/-
# Elimination of `wp-agrawal-s-conjecture.R1.H3.R2.H2.R1.H1` (`n ≤ 300`)

From `((X^p - 1)^n.minFac) ∣ (X - 1)^n - (X^n - 1)` in `(ZMod n)[X]`, we have
`(X^p - 1) ∣ (X - 1)^n - (X^n - 1)`, so every mod-`p` coefficient bucket sum of
`(X - 1)^n - (X^n - 1)` vanishes in `ZMod n`. A linear-time Pascal-row computation in
`decide +kernel` checks all odd composite `n ≤ 300` and primes `5 ≤ p` satisfying
`(p + 2) * n.minFac ≤ n`, `Nat.Coprime n p`, `p^(n - 1) ≡ 1 [MOD n]`,
`∀ q, q.Prime → q^2 ∣ n → p^(q - 1) ≡ 1 [MOD q^2]`, and `¬ p ∣ n^2 - 1` (only 16 pairs survive),
verifying that bucket `r = 1` or `r = 2` is nonzero modulo `n` in every case.
-/

namespace AgrawalR1H3R2H2R1H1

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


private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | f + 1, base, exp, acc =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux m f ((base * base) % m) (exp / 2) acc'

private lemma powModAux_eq (m : ℕ) :
    ∀ f base exp acc, exp < 2 ^ f →
      powModAux m f base exp acc = (acc * base ^ exp) % m := by
  intro f
  induction f with
  | zero =>
    intro base exp acc hexp
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0
    simp [powModAux]
  | succ f ih =>
    intro base exp acc hexp
    unfold powModAux
    by_cases he0 : exp = 0
    · subst he0; simp
    · have hne : (exp == 0) ≠ true := by simp [he0]
      rw [if_neg hne]
      have hdiv : exp / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih ((base * base) % m) (exp / 2) _ hdiv]
      have hbm : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      by_cases hodd : exp % 2 = 1
      · have hob : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [if_pos hob]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % m) * ((base * base) % m) ^ (exp / 2)) % m
            = (((acc * base) % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % m) * ((base * base) ^ (exp / 2) % m)) % m := by rw [hbm]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * base ^ exp) % m := by
                congr 1
                conv_rhs => rw [hexp_eq, pow_succ, pow_mul]
                ring
      · have hob : (exp % 2 == 1) ≠ true := by simp [hodd]
        rw [if_neg hob]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % m) ^ (exp / 2)) % m
            = ((acc % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = ((acc % m) * ((base * base) ^ (exp / 2) % m)) % m := by rw [hbm]
          _ = (acc * (base * base) ^ (exp / 2)) % m := (Nat.mul_mod _ _ _).symm
          _ = (acc * base ^ exp) % m := by
                congr 1
                conv_rhs => rw [hexp_eq, pow_mul]
                ring

private def powMod (a e m : ℕ) : ℕ := powModAux m 10 (a % m) e 1

private lemma powMod_eq {a e m : ℕ} (he : e < 1024) : powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAux_eq m 10 (a % m) e 1 (by omega)]
  simp [Nat.pow_mod]

private def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => n
  | d, f + 1 =>
    if n % d == 0 then d
    else minFacAux n (d + 1) f

private lemma minFacAux_le {n m d f : ℕ} (hd : d ≤ m) (hm : m ≤ n) (hf : d + f > n)
    (hdvd : m ∣ n) : minFacAux n d f ≤ m := by
  induction f generalizing d with
  | zero => omega
  | succ f ih =>
    unfold minFacAux
    split_ifs with h1
    · exact hd
    · rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact absurd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)) h1
      · exact ih (by omega) (by omega)

private def sqCheck (n p : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    sqCheck n p q &&
      (!((n % ((q + 1) * (q + 1)) == 0) && isPrimeNat (q + 1)) ||
        powMod p q ((q + 1) * (q + 1)) == 1 % ((q + 1) * (q + 1)))

private lemma sqCheck_of_hyp {n p Q : ℕ} (hQ : Q ≤ 300)
    (hsq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    sqCheck n p Q = true := by
  induction Q with
  | zero => rfl
  | succ q ih =>
    simp only [sqCheck, ih (by omega), Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_iff_eq]
    by_cases h1 : n % ((q + 1) * (q + 1)) = 0 ∧ isPrimeNat (q + 1) = true
    · right
      have hqp : (q + 1).Prime := prime_of_isPrimeNat h1.2
      have hdvd : (q + 1) ^ 2 ∣ n := by
        rw [sq]; exact Nat.dvd_of_mod_eq_zero h1.1
      have hmod := hsq (q + 1) hqp hdvd
      rw [powMod_eq (by omega), ← sq]
      simpa [Nat.ModEq] using hmod
    · left
      by_cases hd0 : n % ((q + 1) * (q + 1)) = 0
      · right
        cases hb : isPrimeNat (q + 1)
        · rfl
        · exact absurd ⟨hd0, hb⟩ h1
      · left
        exact beq_false_of_ne hd0

private def checkPForN (n mf : ℕ) : ℕ → Bool
  | 0 => true
  | p + 1 =>
    checkPForN n mf p &&
      let q := p + 1
      if Nat.ble 5 q && Nat.ble ((q + 2) * mf) n && ((n * n - 1) % q != 0) &&
          (Nat.gcd n q == 1) && isPrimeNat q &&
          (powMod q (n - 1) n == 1 % n) && sqCheck n q n then
        let row := pascalRow n n
        (bucketListAux n n q 1 0 0 row != 0) || (bucketListAux n n q 2 0 0 row != 0)
      else true

private lemma checkPForN_spec {n mf P p : ℕ} (hn300 : n ≤ 300) (hchk : checkPForN n mf P = true)
    (hpP : p ≤ P) (hp5 : 5 ≤ p) (hp : p.Prime) (hcop : Nat.Coprime n p)
    (hmf : (p + 2) * mf ≤ n) (hferm : p ^ (n - 1) ≡ 1 [MOD n]) (hndvd : ¬ p ∣ n ^ 2 - 1)
    (hsq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    bucketListAux n n p 1 0 0 (pascalRow n n) ≠ 0 ∨
      bucketListAux n n p 2 0 0 (pascalRow n n) ≠ 0 := by
  induction P with
  | zero => omega
  | succ k ih =>
    simp only [checkPForN, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hpP with rfl | hlt
    · have h5 : Nat.ble 5 (k + 1) = true := Nat.ble_eq.mpr hp5
      have hpr := isPrimeNat_of_prime hp
      have hgcd : (Nat.gcd n (k + 1) == 1) = true := beq_iff_eq.mpr hcop
      have hle : Nat.ble ((k + 1 + 2) * mf) n = true := Nat.ble_eq.mpr hmf
      have hfm : (powMod (k + 1) (n - 1) n == 1 % n) = true := by
        rw [powMod_eq (by omega)]; exact beq_iff_eq.mpr hferm
      have hnd : ((n * n - 1) % (k + 1) != 0) = true := by
        rw [bne_iff_ne]
        intro h0
        apply hndvd
        rw [sq]; exact Nat.dvd_of_mod_eq_zero h0
      have hsqb := sqCheck_of_hyp (Q := n) hn300 hsq
      have hcur := hchk.2
      rw [h5, hle, hnd, hgcd, hpr, hfm, hsqb] at hcur
      simp only [true_and, ↓reduceIte, Bool.or_eq_true, bne_iff_ne] at hcur
      exact hcur
    · exact ih hchk.1 (by omega)

private def checkAllNP : ℕ → Bool
  | 0 => true
  | n + 1 =>
    checkAllNP n &&
      let m := n + 1
      if Nat.ble 9 m && (m % 2 == 1) && (!isPrimeNat m) then
        checkPForN m (minFacAux m 2 m) m
      else true

private lemma checkAllNP_spec {N n p : ℕ} (hN300 : N ≤ 300) (hchk : checkAllNP N = true)
    (hnN : n ≤ N) (hn1 : 1 < n) (hnp : ¬ n.Prime) (hodd : Odd n)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcop : Nat.Coprime n p)
    (hmf : (p + 2) * n.minFac ≤ n) (hferm : p ^ (n - 1) ≡ 1 [MOD n])
    (hndvd : ¬ p ∣ n ^ 2 - 1)
    (hsq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    bucketListAux n n p 1 0 0 (pascalRow n n) ≠ 0 ∨
      bucketListAux n n p 2 0 0 (pascalRow n n) ≠ 0 := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [checkAllNP, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hnN with rfl | hlt
    · have h9 : 9 ≤ k + 1 := by
        by_contra hlt9
        have h357 : k + 1 = 3 ∨ k + 1 = 5 ∨ k + 1 = 7 := by
          rcases hodd with ⟨t, ht⟩
          omega
        rcases h357 with h | h | h <;> (rw [h] at hnp; exact hnp (by decide))
      have h9b : Nat.ble 9 (k + 1) = true := Nat.ble_eq.mpr h9
      have hmodb : ((k + 1) % 2 == 1) = true := beq_iff_eq.mpr (Nat.odd_iff.mp hodd)
      have hnpb : (!isPrimeNat (k + 1)) = true := by
        cases hb : isPrimeNat (k + 1)
        · rfl
        · exact absurd (prime_of_isPrimeNat hb) hnp
      have hcur := hchk.2
      rw [h9b, hmodb, hnpb] at hcur
      simp only [true_and, ↓reduceIte] at hcur
      have hmf_ge : 2 ≤ (k + 1).minFac := (Nat.minFac_prime (by omega)).two_le
      have hmf_le_n : (k + 1).minFac ≤ k + 1 := Nat.minFac_le (by omega)
      have hmf_aux : minFacAux (k + 1) 2 (k + 1) ≤ (k + 1).minFac :=
        minFacAux_le hmf_ge hmf_le_n (by omega) (Nat.minFac_dvd (k + 1))
      have hmf' : (p + 2) * minFacAux (k + 1) 2 (k + 1) ≤ k + 1 :=
        le_trans (Nat.mul_le_mul_left _ hmf_aux) hmf
      have hpn : p ≤ k + 1 := by nlinarith
      exact checkPForN_spec hN300 hcur hpn hp5 hp hcop hmf' hferm hndvd hsq
    · exact ih (by omega) hchk.1 (by omega)

private lemma h_chk_all : checkAllNP 300 = true := by decide +kernel


private lemma solution_impl : OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro n p hn300 hn1 hnp hodd hp hp5 hcop _ hodd_mf _ hferm hsq hpoly _ _ _
  by_contra hndvd
  have hmf_odd : (p + 2) * n.minFac ≤ n := hodd_mf hodd
  have hne := checkAllNP_spec (le_refl 300) h_chk_all hn300 hn1 hnp hodd hp hp5 hcop hmf_odd hferm hndvd hsq
  have hmf_ne0 : n.minFac ≠ 0 := (Nat.minFac_pos n).ne'
  have hdvd1 : (Polynomial.X : Polynomial (ZMod n)) ^ p - 1 ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) :=
    dvd_trans (dvd_pow_self _ hmf_ne0) hpoly
  obtain ⟨g, hg⟩ := hdvd1
  set N := max (g.natDegree + p + 1) (n + 1)
  have hNg : g.natDegree + p < N := by omega
  have hNn : n < N := by omega
  have hn0 : 0 < n := by omega
  have hb0 : ∀ a : ℕ, bucketListAux n n p a 0 0 (pascalRow n n) = 0 := by
    intro a
    have hcast := bucketList_eq_bucketSum (M := n) (n := n) (r := p) (a := a) hn0 hodd hNn
    rw [hg, bucketSum_mul_X_pow_sub_one g hNg] at hcast
    have hmod0 : bucketListAux n n p a 0 0 (pascalRow n n) % n = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ n).mp hcast)
    have hlt := bucketListAux_lt n n p a hn0 (pascalRow n n) 0 0 hn0
    rwa [Nat.mod_eq_of_lt hlt] at hmod0
  rcases hne with h1 | h2
  · exact h1 (hb0 1)
  · exact h2 (hb0 2)

end AgrawalR1H3R2H2R1H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1.H1 := AgrawalR1H3R2H2R1H1.solution_impl
