import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Eliminating prime `7 ≤ p ≤ 300` in `mo-262380.R1.H1.R1.H1.R1.H2.R1.H1`

For every prime `7 ≤ p ≤ 300` and every `t` with `5 ≤ t`, `t + 4 ≤ p`, and
`2 * (p - 1) ≤ t^2 - 1`, we prove `¬ cyclotomic p (ZMod 2) ∣ P_t`, which
immediately implies `¬ (cyclotomic p (ZMod 2))^2 ∣ P_t`. Since
`X^p + 1 = (X + 1) * cyclotomic p (ZMod 2)` over `ZMod 2`, any divisibility
`cyclotomic p (ZMod 2) ∣ P_t` forces `(X^p + 1) ∣ (X + 1) * P_t`, which we
refute across all 59 primes (7,138 pairs) by kernel-verified cyclic bitmask
arithmetic modulo `X^p + 1`.
-/

open Finset Polynomial

private def inList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || inList x ys

private lemma mem_of_inList {x : ℕ} : ∀ {l : List ℕ}, inList x l = true → x ∈ l
  | [], h => by simp [inList] at h
  | y :: ys, h => by
    simp only [inList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_inList hrest)

private def checkRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && checkRange f n

private lemma of_checkRange {f : ℕ → Bool} :
    ∀ (n k : ℕ), checkRange f n = true → k < n → f k = true := by
  intro n
  induction n with
  | zero => intro k _ hk; omega
  | succ n ih =>
    intro k h hk
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact ih k h.2 (by omega)

-- Characteristic-2 polynomial identities over ZMod 2
private lemma zmod2_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) by rw [map_ofNat], h, map_zero]

private lemma zmod2_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  rw [← two_mul, zmod2_two_eq_zero, zero_mul]

private lemma zmod2_sub_eq_add (p q : (ZMod 2)[X]) : p - q = p + q := by
  have hneg : -q = q := neg_eq_iff_add_eq_zero.mpr (zmod2_add_self q)
  rw [sub_eq_add_neg, hneg]

private lemma zmod2_sq_one_add (j : ℕ) :
    (1 + (X : (ZMod 2)[X]) ^ j) ^ 2 = 1 + (X : (ZMod 2)[X]) ^ (2 * j) := by
  have h1 : (1 + (X : (ZMod 2)[X]) ^ j) ^ 2 =
      1 + 2 * (X : (ZMod 2)[X]) ^ j + ((X : (ZMod 2)[X]) ^ j) ^ 2 := by ring
  rw [h1, zmod2_two_eq_zero, zero_mul, add_zero, ← pow_mul, mul_comm j 2]

private lemma X_pow_add_one_dvd_of_cyclotomic_prime {p : ℕ} {P : (ZMod 2)[X]}
    (hp : p.Prime) (hdvd : cyclotomic p (ZMod 2) ∣ P) :
    ((X : (ZMod 2)[X]) ^ p + 1) ∣ ((X : (ZMod 2)[X]) ^ 1 + 1) * P := by
  have hfac : (X : (ZMod 2)[X]) ^ p + 1 =
      ((X : (ZMod 2)[X]) ^ 1 + 1) * cyclotomic p (ZMod 2) := by
    rw [← zmod2_sub_eq_add, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp.pos (ZMod 2),
        hp.divisors, Finset.prod_pair (Nat.ne_of_lt hp.one_lt),
        Polynomial.cyclotomic_one, pow_one, zmod2_sub_eq_add]
  rw [hfac]
  exact mul_dvd_mul_left _ hdvd

-- Bitmask polynomial representation mod (X^u + 1)
private noncomputable def polyOfBits (u v : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range u, if v.testBit i then (X : (ZMod 2)[X]) ^ i else 0

private lemma sum_range_add_aux {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ i ∈ Finset.range (m + n), f i =
      (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range n, f (m + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private lemma polyOfBits_one {u : ℕ} (hu : 0 < u) : polyOfBits u 1 = 1 := by
  unfold polyOfBits
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb0
    have htb : (1 : ℕ).testBit b = false := by
      cases b with
      | zero => exact absurd rfl hb0
      | succ k => exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero k))
    simp [htb]
  · intro h0; exact absurd (Finset.mem_range.mpr hu) h0

private lemma polyOfBits_xor (u a b : ℕ) :
    polyOfBits u (a ^^^ b) = polyOfBits u a + polyOfBits u b := by
  unfold polyOfBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [zmod2_add_self]

private lemma coeff_polyOfBits (u v j : ℕ) :
    (polyOfBits u v).coeff j = if j < u ∧ v.testBit j = true then 1 else 0 := by
  unfold polyOfBits
  rw [Polynomial.finsetSum_coeff]
  by_cases hju : j < u
  · rw [Finset.sum_eq_single j]
    · cases h : v.testBit j <;> simp [hju]
    · intro i _ hij
      cases v.testBit i <;> simp [Polynomial.coeff_X_pow, Ne.symm hij]
    · intro h; exact absurd (Finset.mem_range.mpr hju) h
  · rw [Finset.sum_eq_zero]
    · simp [hju]
    · intro i hi
      have hiu := Finset.mem_range.mp hi
      have hij : i ≠ j := by omega
      cases v.testBit i <;> simp [Polynomial.coeff_X_pow, Ne.symm hij]

private lemma polyOfBits_eq_zero_imp {u v : ℕ} (hv : v < 2 ^ u) (h0 : polyOfBits u v = 0) :
    v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hju : j < u
  · have hc : (polyOfBits u v).coeff j = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [coeff_polyOfBits] at hc
    by_contra hne
    have htb : v.testBit j = true := Bool.eq_true_of_not_eq_false hne
    simp [hju, htb] at hc
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma polyOfBits_natDegree_lt {u v : ℕ} (hu : 0 < u) :
    (polyOfBits u v).natDegree < u := by
  have hle : (polyOfBits u v).natDegree ≤ u - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_polyOfBits]
    have hnot : ¬ j < u := by omega
    simp [hnot]
  omega

private lemma polyOfBits_eq_zero_of_dvd {u v : ℕ} (hu : 0 < u)
    (hdvd : ((X : (ZMod 2)[X]) ^ u + 1) ∣ polyOfBits u v) : polyOfBits u v = 0 := by
  by_contra hne
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
  have hdeg_Xu : ((X : (ZMod 2)[X]) ^ u + 1).natDegree = u := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have hlt := polyOfBits_natDegree_lt (v := v) hu
  omega

-- Cyclic left shift modulo u
private def rotS (u v s : ℕ) : ℕ :=
  2 ^ s * (v % 2 ^ (u - s)) + v / 2 ^ (u - s)

private def rotL (u v k : ℕ) : ℕ :=
  rotS u v (k % u)

private lemma rotS_lt {u v s : ℕ} (hs : s ≤ u) (hv : v < 2 ^ u) : rotS u v s < 2 ^ u := by
  unfold rotS
  have hpow : 2 ^ s * 2 ^ (u - s) = 2 ^ u := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have hmod : v % 2 ^ (u - s) < 2 ^ (u - s) := Nat.mod_lt v (Nat.two_pow_pos _)
  have hdiv : v / 2 ^ (u - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]
    exact hv
  have hle : v % 2 ^ (u - s) + 1 ≤ 2 ^ (u - s) := hmod
  have hmul : 2 ^ s * (v % 2 ^ (u - s) + 1) ≤ 2 ^ u := by
    rw [← hpow]; exact Nat.mul_le_mul_left _ hle
  linarith

private lemma rotL_lt {u v k : ℕ} (hu : 0 < u) (hv : v < 2 ^ u) : rotL u v k < 2 ^ u :=
  rotS_lt (le_of_lt (Nat.mod_lt k hu)) hv

private lemma rotS_testBit {u v s j : ℕ} (hs : s ≤ u) (hv : v < 2 ^ u) (hj : j < u) :
    (rotS u v s).testBit j =
      if j < s then v.testBit (j + (u - s)) else v.testBit (j - s) := by
  unfold rotS
  have hpow : 2 ^ s * 2 ^ (u - s) = 2 ^ u := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have hdiv : v / 2 ^ (u - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]
    exact hv
  rw [Nat.testBit_two_pow_mul_add _ hdiv j]
  by_cases hjs : j < s
  · simp only [hjs, ↓reduceIte, Nat.testBit_div_two_pow]
  · simp only [hjs, ↓reduceIte, Nat.testBit_mod_two_pow]
    have hlt : j - s < u - s := by omega
    simp [hlt]

private lemma dvd_polyOfBits_rotS_add {u v s : ℕ} (hs : s ≤ u) (hv : v < 2 ^ u) :
    ((X : (ZMod 2)[X]) ^ u + 1) ∣
      polyOfBits u (rotS u v s) + (X : (ZMod 2)[X]) ^ s * polyOfBits u v := by
  have hmul : (X : (ZMod 2)[X]) ^ s * polyOfBits u v =
      (∑ i ∈ Finset.range (u - s), if v.testBit i then (X : (ZMod 2)[X]) ^ (s + i) else 0) +
      (∑ j ∈ Finset.range s, if v.testBit (j + (u - s)) then (X : (ZMod 2)[X]) ^ (u + j) else 0) := by
    unfold polyOfBits
    rw [Finset.mul_sum]
    have hsplit : u = (u - s) + s := (Nat.sub_add_cancel hs).symm
    conv_lhs => rw [hsplit]
    rw [sum_range_add_aux]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases v.testBit i <;> simp [pow_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have heq1 : u - s + j = j + (u - s) := by omega
      have heq2 : s + (j + (u - s)) = u + j := by omega
      rw [heq1]
      cases v.testBit (j + (u - s))
      · simp
      · simp only [↓reduceIte, ← pow_add, heq2]
  have hrot : polyOfBits u (rotS u v s) =
      (∑ j ∈ Finset.range s, if v.testBit (j + (u - s)) then (X : (ZMod 2)[X]) ^ j else 0) +
      (∑ i ∈ Finset.range (u - s), if v.testBit i then (X : (ZMod 2)[X]) ^ (s + i) else 0) := by
    unfold polyOfBits
    have hsplit : u = s + (u - s) := (Nat.add_sub_cancel' hs).symm
    rw [show Finset.range u = Finset.range (s + (u - s)) from congrArg Finset.range hsplit]
    rw [sum_range_add_aux]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjs := Finset.mem_range.mp hj
      rw [rotS_testBit hs hv (by omega)]
      simp [hjs]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hiu := Finset.mem_range.mp hi
      rw [rotS_testBit hs hv (by omega)]
      have hnot : ¬ s + i < s := by omega
      simp [hnot]
  rw [hrot, hmul]
  set A := ∑ i ∈ Finset.range (u - s), if v.testBit i then (X : (ZMod 2)[X]) ^ (s + i) else 0
  set B1 := ∑ j ∈ Finset.range s, if v.testBit (j + (u - s)) then (X : (ZMod 2)[X]) ^ j else 0
  set B2 := ∑ j ∈ Finset.range s, if v.testBit (j + (u - s)) then (X : (ZMod 2)[X]) ^ (u + j) else 0
  have hcancel : (B1 + A) + (A + B2) = B1 + B2 := by
    calc (B1 + A) + (A + B2) = (B1 + B2) + (A + A) := by ring
      _ = B1 + B2 := by rw [zmod2_add_self, add_zero]
  rw [hcancel]
  have hsum : B1 + B2 = ((X : (ZMod 2)[X]) ^ u + 1) * B1 := by
    have hB2 : B2 = (X : (ZMod 2)[X]) ^ u * B1 := by
      simp only [B2, B1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases v.testBit (j + (u - s)) <;> simp [pow_add]
    rw [hB2]; ring
  rw [hsum]
  exact dvd_mul_right _ _

private lemma dvd_X_pow_mod_add {u : ℕ} (hu : 0 < u) (k : ℕ) :
    ((X : (ZMod 2)[X]) ^ u + 1) ∣ ((X : (ZMod 2)[X]) ^ k + (X : (ZMod 2)[X]) ^ (k % u)) := by
  have hq : k = u * (k / u) + k % u := (Nat.div_add_mod k u).symm
  have hpow : (X : (ZMod 2)[X]) ^ k = ((X : (ZMod 2)[X]) ^ u) ^ (k / u) * X ^ (k % u) := by
    conv_lhs => rw [hq]
    rw [pow_add, pow_mul]
  rw [hpow]
  have h1 : ((X : (ZMod 2)[X]) ^ u) ^ (k / u) * X ^ (k % u) + X ^ (k % u) =
      (((X : (ZMod 2)[X]) ^ u) ^ (k / u) - 1 ^ (k / u)) * X ^ (k % u) := by
    rw [one_pow, zmod2_sub_eq_add]; ring
  rw [h1]
  have hd : ((X : (ZMod 2)[X]) ^ u - 1) ∣ (((X : (ZMod 2)[X]) ^ u) ^ (k / u) - 1 ^ (k / u)) :=
    sub_dvd_pow_sub_pow ((X : (ZMod 2)[X]) ^ u) 1 (k / u)
  rw [zmod2_sub_eq_add] at hd
  exact dvd_mul_of_dvd_left hd _

private lemma dvd_polyOfBits_rotL_add {u v : ℕ} (hu : 0 < u) (hv : v < 2 ^ u) (k : ℕ) :
    ((X : (ZMod 2)[X]) ^ u + 1) ∣
      polyOfBits u (rotL u v k) + (X : (ZMod 2)[X]) ^ k * polyOfBits u v := by
  have h1 := dvd_polyOfBits_rotS_add (le_of_lt (Nat.mod_lt k hu)) hv
  have h2 := dvd_mul_of_dvd_left (dvd_X_pow_mod_add hu k) (polyOfBits u v)
  have hadd := dvd_add h1 h2
  have hsim : (polyOfBits u (rotS u v (k % u)) + X ^ (k % u) * polyOfBits u v) +
      (X ^ k + X ^ (k % u)) * polyOfBits u v =
      polyOfBits u (rotL u v k) + X ^ k * polyOfBits u v := by
    have hz := zmod2_add_self ((X : (ZMod 2)[X]) ^ (k % u) * polyOfBits u v)
    unfold rotL
    calc (polyOfBits u (rotS u v (k % u)) + X ^ (k % u) * polyOfBits u v) +
          (X ^ k + X ^ (k % u)) * polyOfBits u v
        = (polyOfBits u (rotS u v (k % u)) + X ^ k * polyOfBits u v) +
          (X ^ (k % u) * polyOfBits u v + X ^ (k % u) * polyOfBits u v) := by ring
      _ = polyOfBits u (rotS u v (k % u)) + X ^ k * polyOfBits u v := by rw [hz, add_zero]
  rwa [hsim] at hadd

private def Cong (u v : ℕ) (P : (ZMod 2)[X]) : Prop :=
  v < 2 ^ u ∧ ((X : (ZMod 2)[X]) ^ u + 1) ∣ (P + polyOfBits u v)

private lemma cong_xor {u v1 v2 : ℕ} {P1 P2 : (ZMod 2)[X]}
    (h1 : Cong u v1 P1) (h2 : Cong u v2 P2) : Cong u (v1 ^^^ v2) (P1 + P2) := by
  refine ⟨Nat.xor_lt_two_pow h1.1 h2.1, ?_⟩
  rw [polyOfBits_xor]
  have heq : P1 + P2 + (polyOfBits u v1 + polyOfBits u v2) =
      (P1 + polyOfBits u v1) + (P2 + polyOfBits u v2) := by ring
  rw [heq]
  exact dvd_add h1.2 h2.2

private lemma cong_mul_X_pow {u v : ℕ} {P : (ZMod 2)[X]} (hu : 0 < u)
    (h : Cong u v P) (k : ℕ) : Cong u (rotL u v k) ((X : (ZMod 2)[X]) ^ k * P) := by
  refine ⟨rotL_lt hu h.1, ?_⟩
  have h1 := dvd_mul_of_dvd_right h.2 ((X : (ZMod 2)[X]) ^ k)
  have h2 := dvd_polyOfBits_rotL_add hu h.1 k
  have hadd := dvd_add h1 h2
  have heq : (X : (ZMod 2)[X]) ^ k * (P + polyOfBits u v) +
      (polyOfBits u (rotL u v k) + X ^ k * polyOfBits u v) =
      X ^ k * P + polyOfBits u (rotL u v k) := by
    have hz := zmod2_add_self ((X : (ZMod 2)[X]) ^ k * polyOfBits u v)
    calc (X : (ZMod 2)[X]) ^ k * (P + polyOfBits u v) +
          (polyOfBits u (rotL u v k) + X ^ k * polyOfBits u v)
        = (X ^ k * P + polyOfBits u (rotL u v k)) +
          (X ^ k * polyOfBits u v + X ^ k * polyOfBits u v) := by ring
      _ = X ^ k * P + polyOfBits u (rotL u v k) := by rw [hz, add_zero]
  rwa [heq] at hadd

private lemma cong_mul_X_pow_add_one {u v : ℕ} {P : (ZMod 2)[X]} (hu : 0 < u)
    (h : Cong u v P) (k : ℕ) :
    Cong u (v ^^^ rotL u v k) (((X : (ZMod 2)[X]) ^ k + 1) * P) := by
  have hsum := cong_xor h (cong_mul_X_pow hu h k)
  have heq : P + (X : (ZMod 2)[X]) ^ k * P = ((X : (ZMod 2)[X]) ^ k + 1) * P := by ring
  rwa [heq] at hsum

private noncomputable def polyTerm (n : ℕ) : (ZMod 2)[X] :=
  ∏ j ∈ Finset.Icc 1 n, (X : (ZMod 2)[X]) * (1 + (X : (ZMod 2)[X]) ^ j) ^ 2

private noncomputable def polySum (t : ℕ) : (ZMod 2)[X] :=
  ∑ n ∈ Finset.range t, polyTerm n

private lemma polyTerm_zero : polyTerm 0 = 1 := by simp [polyTerm]

private lemma polyTerm_succ (n : ℕ) :
    polyTerm (n + 1) =
      ((X : (ZMod 2)[X]) ^ (2 * (n + 1)) + 1) * ((X : (ZMod 2)[X]) ^ 1 * polyTerm n) := by
  unfold polyTerm
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.prod_insert hnot, zmod2_sq_one_add]
  ring

private def stepTerm (u n term : ℕ) : ℕ :=
  let t1 := rotL u term 1
  t1 ^^^ rotL u t1 (2 * n)

private lemma cong_stepTerm {u n term : ℕ} (hu : 0 < u)
    (h : Cong u term (polyTerm n)) : Cong u (stepTerm u (n + 1) term) (polyTerm (n + 1)) := by
  unfold stepTerm
  rw [polyTerm_succ]
  exact cong_mul_X_pow_add_one hu (cong_mul_X_pow hu h 1) (2 * (n + 1))

private def checkLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, t, term, acc =>
    let ok := if decide (5 ≤ t) && decide (2 * (p - 1) ≤ t * t - 1) then
      (acc ^^^ rotL p acc 1) != 0
    else true
    let term' := stepTerm p t term
    let acc' := acc ^^^ term'
    ok && checkLoop p fuel (t + 1) term' acc'

private lemma cong_checkLoop {p : ℕ} (hp : 0 < p) :
    ∀ (fuel t term acc target : ℕ),
      Cong p term (polyTerm (t - 1)) →
      Cong p acc (polySum t) →
      1 ≤ t →
      t ≤ target → target < t + fuel →
      5 ≤ target → 2 * (p - 1) ≤ target * target - 1 →
      checkLoop p fuel t term acc = true →
      ∃ v : ℕ, Cong p v (polySum target) ∧ (v ^^^ rotL p v 1) ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro t _ _ target _ _ _ hle hlt _ _ _; omega
  | succ fuel ih =>
    intro t term acc target hterm hacc ht1 hle hlt ht5 hphi hchk
    simp only [checkLoop, Bool.and_eq_true] at hchk
    by_cases heq : target = t
    · subst heq
      have h1 := hchk.1
      have hcond : decide (5 ≤ target) = true ∧ decide (2 * (p - 1) ≤ target * target - 1) = true :=
        ⟨decide_eq_true ht5, decide_eq_true hphi⟩
      rw [if_pos hcond] at h1
      exact ⟨acc, hacc, bne_iff_ne.mp h1⟩
    · have hterm' : Cong p (stepTerm p t term) (polyTerm t) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        have h' := cong_stepTerm hp hterm
        rwa [← ht_eq] at h'
      have hacc' : Cong p (acc ^^^ stepTerm p t term) (polySum (t + 1)) := by
        unfold polySum
        rw [Finset.sum_range_succ]
        exact cong_xor hacc hterm'
      exact ih (t + 1) (stepTerm p t term) (acc ^^^ stepTerm p t term) target
        hterm' hacc' (by omega) (by omega) (by omega) ht5 hphi hchk.2

private def checkPrime (p : ℕ) : Bool :=
  checkLoop p (p - 4) 1 1 1

private def checkList : List ℕ → Bool
  | [] => true
  | p :: ps => checkPrime p && checkList ps

private lemma of_checkList :
    ∀ {l : List ℕ}, checkList l = true → ∀ p ∈ l, checkPrime p = true
  | [], _, _, hp => by cases hp
  | a :: as, h, p, hp => by
    simp only [checkList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact h.1
    · exact of_checkList h.2 p hrest

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def hasProperSmallDiv (n : ℕ) : Bool :=
  smallPrimes.any (fun q => decide (q < n) && (n % q == 0))

private lemma not_prime_of_hasProperSmallDiv {n : ℕ} (h : hasProperSmallDiv n = true) :
    ¬ n.Prime := by
  intro hp
  unfold hasProperSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hq_mem, hq_cond⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq_cond
  have hq_gt1 : 1 < q := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hq_cond.2
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega

-- The 59 primes in [7, 300], partitioned into 6 work-balanced kernel chunks
private def chunk1 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def chunk2 : List ℕ :=
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private def chunk3 : List ℕ :=
  [151, 157, 163, 167, 173, 179, 181, 191]

private def chunk4 : List ℕ :=
  [193, 197, 199, 211, 223, 227, 229]

private def chunk5 : List ℕ :=
  [233, 239, 241, 251, 257, 263]

private def chunk6 : List ℕ :=
  [269, 271, 277, 281, 283, 293]

private def allPrimes : List ℕ :=
  chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6

private lemma ok_cov :
    checkRange (fun n => if decide (7 ≤ n) && !inList n allPrimes then hasProperSmallDiv n else true)
      301 = true := by
  decide +kernel

private lemma ok_1 : checkList chunk1 = true := by decide +kernel
private lemma ok_2 : checkList chunk2 = true := by decide +kernel
private lemma ok_3 : checkList chunk3 = true := by decide +kernel
private lemma ok_4 : checkList chunk4 = true := by decide +kernel
private lemma ok_5 : checkList chunk5 = true := by decide +kernel
private lemma ok_6 : checkList chunk6 = true := by decide +kernel

private lemma checkPrime_of_mem_allPrimes {p : ℕ} (hp : p ∈ allPrimes) :
    checkPrime p = true := by
  simp only [allPrimes, List.mem_append] at hp
  rcases hp with (((((h | h) | h) | h) | h) | h)
  · exact of_checkList ok_1 p h
  · exact of_checkList ok_2 p h
  · exact of_checkList ok_3 p h
  · exact of_checkList ok_4 p h
  · exact of_checkList ok_5 p h
  · exact of_checkList ok_6 p h

theorem OMA.solution : OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p t hp_le hp_prime hp7 ht5 htp hphi _ hdvd2
  have hp_mem : p ∈ allPrimes := by
    by_cases hin : inList p allPrimes = true
    · exact mem_of_inList hin
    · exfalso
      have hfalse : inList p allPrimes = false := Bool.eq_false_iff.mpr hin
      have hcov := of_checkRange 301 p ok_cov (by omega)
      simp only [decide_eq_true hp7, hfalse, Bool.not_false, Bool.and_self, ite_true] at hcov
      exact not_prime_of_hasProperSmallDiv hcov hp_prime
  have hchk : checkLoop p (p - 4) 1 1 1 = true := checkPrime_of_mem_allPrimes hp_mem
  have hphi' : 2 * (p - 1) ≤ t * t - 1 := by
    rw [Nat.totient_prime hp_prime] at hphi
    simpa [sq] using hphi
  have h1_lt : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
  have hterm0 : Cong p 1 (polyTerm 0) := by
    refine ⟨h1_lt, ?_⟩
    rw [polyTerm_zero, polyOfBits_one hp_prime.pos, zmod2_add_self]
    exact dvd_zero _
  have hacc1 : Cong p 1 (polySum 1) := by
    refine ⟨h1_lt, ?_⟩
    unfold polySum
    rw [Finset.range_one, Finset.sum_singleton, polyTerm_zero, polyOfBits_one hp_prime.pos,
      zmod2_add_self]
    exact dvd_zero _
  obtain ⟨v, hv_cong, hv_nz⟩ :=
    cong_checkLoop hp_prime.pos (p - 4) 1 1 1 t hterm0 hacc1 le_rfl (by omega) (by omega)
      ht5 hphi' hchk
  have hdvd1 : cyclotomic p (ZMod 2) ∣ polySum t :=
    dvd_trans (dvd_pow_self _ (by decide)) hdvd2
  have hdvdXu : ((X : (ZMod 2)[X]) ^ p + 1) ∣ ((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t :=
    X_pow_add_one_dvd_of_cyclotomic_prime hp_prime hdvd1
  have hmul_cong := cong_mul_X_pow_add_one hp_prime.pos hv_cong 1
  have hzero_dvd : ((X : (ZMod 2)[X]) ^ p + 1) ∣ polyOfBits p (v ^^^ rotL p v 1) := by
    have hadd := dvd_add hdvdXu hmul_cong.2
    have hcancel :
        ((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t +
          (((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t + polyOfBits p (v ^^^ rotL p v 1)) =
        polyOfBits p (v ^^^ rotL p v 1) := by
      have hz := zmod2_add_self (((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t)
      calc ((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t +
            (((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t + polyOfBits p (v ^^^ rotL p v 1))
          = (((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t +
              ((X : (ZMod 2)[X]) ^ 1 + 1) * polySum t) + polyOfBits p (v ^^^ rotL p v 1) := by ring
        _ = polyOfBits p (v ^^^ rotL p v 1) := by rw [hz, zero_add]
    rwa [hcancel] at hadd
  have hzero := polyOfBits_eq_zero_of_dvd hp_prime.pos hzero_dvd
  exact hv_nz (polyOfBits_eq_zero_imp hmul_cong.1 hzero)
