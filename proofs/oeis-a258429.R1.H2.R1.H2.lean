import OMAReductions.R_oeis_a258429_R1_H2_R1
import Mathlib

open scoped BigOperators

namespace OMA.Proof_oeis_a258429_R1_H2_R1_H2

/-- `a ↦ (k * a + 1) / 2 ^ a` is nonincreasing for `a ≥ 1`. -/
private lemma mul_add_one_mul_two_pow_le {k x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (k * y + 1) * 2 ^ x ≤ (k * x + 1) * 2 ^ y := by
  induction hxy with
  | refl => exact le_rfl
  | @step m hxm ih =>
    have hm : 1 ≤ m := le_trans hx hxm
    have hstep : k * (m + 1) + 1 ≤ 2 * (k * m + 1) := by
      have : k ≤ k * m := Nat.le_mul_of_pos_right k hm
      linarith
    calc
      (k * (m + 1) + 1) * 2 ^ x
          ≤ (2 * (k * m + 1)) * 2 ^ x := Nat.mul_le_mul_right _ hstep
      _ = 2 * ((k * m + 1) * 2 ^ x) := by ring
      _ ≤ 2 * ((k * x + 1) * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = (k * x + 1) * 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- Elementary bound `a * 2 ^ a ≤ 3 ^ a` for `a ≥ 1`. -/
private lemma mul_two_pow_le_three_pow : ∀ a : ℕ, 1 ≤ a → a * 2 ^ a ≤ 3 ^ a
  | 0, h => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | m + 3, _ => by
    have ih := mul_two_pow_le_three_pow (m + 2) (by omega)
    calc
      (m + 3) * 2 ^ (m + 3) = (2 * (m + 3)) * 2 ^ (m + 2) := by rw [pow_succ]; ring
      _ ≤ (3 * (m + 2)) * 2 ^ (m + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((m + 2) * 2 ^ (m + 2)) := by ring
      _ ≤ 3 * 3 ^ (m + 2) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 3) := by rw [pow_succ]; ring

/-- Elementary bound `a ≤ 2 ^ (a - 1)` for `a ≥ 1`. -/
private lemma le_two_pow_pred : ∀ a : ℕ, 1 ≤ a → a ≤ 2 ^ (a - 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := le_two_pow_pred (m + 1) (by omega)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    change m + 2 ≤ 2 ^ (m + 1)
    change m + 1 ≤ 2 ^ m at ih
    omega

/-- Key local bound for `p = 3` and `a ≥ 1`. -/
private lemma local_three (k a : ℕ) (ha : 1 ≤ a) :
    2 ^ a * (k * a + 1) ≤ (k + 1) * 3 ^ a := by
  have h1 : k * a + 1 ≤ (k + 1) * a := by
    calc
      k * a + 1 ≤ k * a + a := Nat.add_le_add_left ha _
      _ = (k + 1) * a := by ring
  calc
    2 ^ a * (k * a + 1) ≤ 2 ^ a * ((k + 1) * a) := Nat.mul_le_mul_left _ h1
    _ = (k + 1) * (a * 2 ^ a) := by ring
    _ ≤ (k + 1) * 3 ^ a := Nat.mul_le_mul_left _ (mul_two_pow_le_three_pow a ha)

/-- Key local bound for `p ≥ 5` and `a ≥ 1`. -/
private lemma local_ge_five (k p a : ℕ) (hp : 5 ≤ p) (ha : 1 ≤ a) :
    2 ^ a * (k * a + 1) * p ≤ (4 * (k + 1)) * p ^ a := by
  have h1 : k * a + 1 ≤ (k + 1) * a := by
    calc
      k * a + 1 ≤ k * a + a := Nat.add_le_add_left ha _
      _ = (k + 1) * a := by ring
  have h2 : 2 ^ a * a ≤ 4 ^ a := by
    have hpred : a ≤ 2 ^ (a - 1) := le_two_pow_pred a ha
    calc
      2 ^ a * a ≤ 2 ^ a * 2 ^ (a - 1) := Nat.mul_le_mul_left _ hpred
      _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 4 ^ a := by rw [← mul_pow]; norm_num
  have h3 : 4 ^ a * p ≤ 4 * p ^ a := by
    have hsub : 4 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left (by omega) _
    have h4 : 4 ^ a = 4 * 4 ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
      ring
    have hp' : p ^ a = p * p ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
      ring
    rw [h4, hp']
    calc
      4 * 4 ^ (a - 1) * p = 4 * (p * 4 ^ (a - 1)) := by ring
      _ ≤ 4 * (p * p ^ (a - 1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left p hsub)
  calc
    2 ^ a * (k * a + 1) * p
        ≤ 2 ^ a * ((k + 1) * a) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ h1)
    _ = (k + 1) * ((2 ^ a * a) * p) := by ring
    _ ≤ (k + 1) * (4 ^ a * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p h2)
    _ ≤ (k + 1) * (4 * p ^ a) := Nat.mul_le_mul_left _ h3
    _ = (4 * (k + 1)) * p ^ a := by ring

/-- Key local bound for `p ≥ 4 * (k + 1)` and `a ≥ 1`. -/
private lemma local_large (k p a : ℕ) (hp : 4 * (k + 1) ≤ p) (ha : 1 ≤ a) :
    2 ^ a * (k * a + 1) ≤ p ^ a := by
  have h1 : k * a + 1 ≤ (k + 1) * a := by
    calc
      k * a + 1 ≤ k * a + a := Nat.add_le_add_left ha _
      _ = (k + 1) * a := by ring
  have h2 : 2 ^ a * a ≤ 4 ^ a := by
    have hpred : a ≤ 2 ^ (a - 1) := le_two_pow_pred a ha
    calc
      2 ^ a * a ≤ 2 ^ a * 2 ^ (a - 1) := Nat.mul_le_mul_left _ hpred
      _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 4 ^ a := by rw [← mul_pow]; norm_num
  have h3 : k + 1 ≤ (k + 1) ^ a := by
    calc
      k + 1 = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ a := Nat.pow_le_pow_right (by omega) ha
  calc
    2 ^ a * (k * a + 1) ≤ 2 ^ a * ((k + 1) * a) := Nat.mul_le_mul_left _ h1
    _ = (k + 1) * (2 ^ a * a) := by ring
    _ ≤ (k + 1) ^ a * 4 ^ a := Nat.mul_le_mul h3 h2
    _ = (4 * (k + 1)) ^ a := by rw [← mul_pow]; ring
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

/-- Product of primes in `(m, 2m]` is at most `2 ^ (2 * m)`. -/
private lemma prod_primes_Ioc_le (m : ℕ) :
    ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ≤ 2 ^ (2 * m) := by
  have hdvd : (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p) ∣ (2 * m).choose m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hprime := (Finset.mem_filter.mp hp).2
      have hfac_eq : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hsub : 2 * m - m = m := by omega
        rw [hsub] at h
        rw [← mul_assoc]; exact h
      have hpdvd_fac : p ∣ (2 * m).factorial :=
        hprime.dvd_factorial.mpr hmem.2
      rw [← hfac_eq] at hpdvd_fac
      rcases hprime.dvd_mul.mp hpdvd_fac with h | h
      · exact h
      · exfalso
        rcases hprime.dvd_mul.mp h with h1 | h1 <;>
        · have := hprime.dvd_factorial.mp h1; omega
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hle_sum : (2 * m).choose m ≤ 2 ^ (2 * m) := by
    calc
      (2 * m).choose m ≤ ∑ r ∈ Finset.range (2 * m + 1), (2 * m).choose r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
  exact (Nat.le_of_dvd hpos hdvd).trans hle_sum

/-- Chebyshev-style upper bound on prime count in `(2^i, 2^(i+1)]` for `i ≥ 128`. -/
private lemma card_primes_dyadic_le {i : ℕ} (hi : 128 ≤ i) :
    64 * ((Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime).card ≤ 2 ^ i := by
  let P := (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
  have hprod : (2 ^ i) ^ P.card ≤ 2 ^ (2 * 2 ^ i) := by
    calc
      (2 ^ i) ^ P.card = ∏ _p ∈ P, (2 ^ i) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ P, p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
      _ ≤ 2 ^ (2 * 2 ^ i) := by
        have h := prod_primes_Ioc_le (2 ^ i)
        have h2 : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
        simpa [P, h2] using h
  rw [← pow_mul] at hprod
  have hexp : i * P.card ≤ 2 * 2 ^ i :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hprod
  have h128 : 128 * P.card ≤ 2 * 2 ^ i :=
    (Nat.mul_le_mul_right _ hi).trans hexp
  change 64 * P.card ≤ 2 ^ i
  omega

/-- Elementary geometric sum: `∑ i ∈ range n, (n - i) * 2 ^ i ≤ 2 * 2 ^ n`. -/
private lemma sum_weighted_two_pow_le : ∀ n : ℕ,
    ∑ i ∈ Finset.range n, (n - i) * 2 ^ i ≤ 2 * 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ i ∈ Finset.range n, (n + 1 - i) * 2 ^ i =
        (∑ i ∈ Finset.range n, (n - i) * 2 ^ i) + (∑ i ∈ Finset.range n, 2 ^ i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hlt : i < n := Finset.mem_range.mp hi
      have : n + 1 - i = (n - i) + 1 := by omega
      rw [this]; ring
    have hgeom : ∑ i ∈ Finset.range n, 2 ^ i ≤ 2 ^ n := by
      clear hsplit
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    have ih := sum_weighted_two_pow_le n
    rw [hsplit]
    have hlast : (n + 1 - n) * 2 ^ n = 2 ^ n := by simp
    rw [hlast, pow_succ]
    omega

/-- Generic helper for `T ⊆ I.biUnion P`. -/
private lemma subset_biUnion_of_mem {α : Type*} [DecidableEq α]
    {T : Finset α} {I : Finset ℕ} (P : ℕ → Finset α) (f : α → ℕ)
    (h : ∀ x ∈ T, f x ∈ I ∧ x ∈ P (f x)) :
    T ⊆ I.biUnion P := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨f x, (h x hx).1, (h x hx).2⟩

/-- Direct induction: `2 * (3 * j + 2 + (j + 3) * 2 ^ 128) ≤ 2 ^ j` for `j ≥ 140`. -/
private lemma exp_bound_for_large_j {j : ℕ} (hj : 140 ≤ j) :
    2 * (3 * j + 2 + (j + 3) * 2 ^ 128) ≤ 2 ^ j := by
  set C : ℕ := 2 ^ 128 with hC_def
  have hC_ge : 422 ≤ C := by
    calc 422 ≤ 2 ^ 9 := by norm_num
      _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  have : ∃ m : ℕ, j = m + 140 := ⟨j - 140, by omega⟩
  obtain ⟨m, rfl⟩ := this
  induction m with
  | zero =>
    have hpow : 2 ^ 140 = 4096 * C := by
      rw [hC_def, show (140 : ℕ) = 12 + 128 by omega, pow_add]; norm_num
    rw [hpow]
    calc
      2 * (3 * 140 + 2 + (140 + 3) * C) ≤ 2 * (C + 143 * C) := by
        exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right hC_ge _)
      _ = 288 * C := by ring
      _ ≤ 4096 * C := Nat.mul_le_mul_right C (by omega)
  | succ m ihm =>
    have ihm' := ihm (by omega)
    have hpow : 2 ^ (m + 1 + 140) = 2 * 2 ^ (m + 140) := by
      rw [show m + 1 + 140 = (m + 140) + 1 by omega, pow_succ]; ring
    rw [hpow]
    have hstep : 3 * (m + 1 + 140) + 2 + (m + 1 + 140 + 3) * C ≤
        2 * (3 * (m + 140) + 2 + (m + 140 + 3) * C) := by
      have : 3 ≤ C := by omega
      nlinarith
    exact (Nat.mul_le_mul_left 2 hstep).trans (Nat.mul_le_mul_left 2 ihm')

end OMA.Proof_oeis_a258429_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a258429_R1_H2_R1.H2 := by
  use 139
  intro j b e hkb hodd hcard _hprime _hsq _hmod _hsize he_ge hb_ge
  by_contra hgt
  push Not at hgt
  have hj : 140 ≤ j := hgt
  set k : ℕ := 2 ^ j with hk_def
  have hk_ge4 : 4 ≤ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have hk_pos : 0 < k := by omega
  have hb_ne : b ≠ 0 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  -- Prime factorization product formulas
  let S : Finset ℕ := b.primeFactors
  let a : ℕ → ℕ := b.factorization
  have hprod_b : b = ∏ p ∈ S, p ^ a p := (Nat.prod_primeFactors_pow_factorization hb_ne)
  have hprod_succ : b + 1 = ∏ p ∈ S, (k * a p + 1) := by
    have h := Nat.card_divisors (pow_ne_zero k hb_ne)
    rw [Nat.primeFactors_pow b hk_pos.ne', Nat.factorization_pow] at h
    simpa only [hcard, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] using h
  -- 2 divides b, so 2 ∈ S
  have h2_mem : 2 ∈ S := by
    have h2dvd_k : 2 ∣ k := by
      rw [hk_def]
      exact dvd_pow_self 2 (by omega : j ≠ 0)
    exact Nat.prime_two.mem_primeFactors (h2dvd_k.trans hkb) hb_ne
  let S_odd : Finset ℕ := S.erase 2
  have hsplit_b : b = 2 ^ a 2 * ∏ p ∈ S_odd, p ^ a p := by
    rw [hprod_b, ← Finset.mul_prod_erase S _ h2_mem]
  have hsplit_succ : b + 1 = (k * a 2 + 1) * ∏ p ∈ S_odd, (k * a p + 1) := by
    rw [hprod_succ, ← Finset.mul_prod_erase S _ h2_mem]
  have hsplit_e : e = a 2 + ∑ p ∈ S_odd, a p := by
    change ∑ p ∈ S, a p = a 2 + ∑ p ∈ S.erase 2, a p
    rw [Finset.add_sum_erase S a h2_mem]
  have hprod_odd_pos : 0 < ∏ p ∈ S_odd, p ^ a p := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
  -- Step 1: 2 ^ k * ∏_{odd} p^(a p) < (k^2 + 1) * ∏_{odd} (2^(a p) * (k * a p + 1))
  have hstep1 : 2 ^ k * ∏ p ∈ S_odd, p ^ a p <
      (k ^ 2 + 1) * ∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1)) := by
    have h2a_pos : 0 < 2 ^ a 2 := by positivity
    by_cases ha2 : a 2 < k
    · have h2k_le : 2 ^ k ≤ 2 ^ a 2 * ∏ p ∈ S_odd, 2 ^ a p := by
        calc
          2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he_ge
          _ = 2 ^ (a 2 + ∑ p ∈ S_odd, a p) := by rw [hsplit_e]
          _ = 2 ^ a 2 * 2 ^ ∑ p ∈ S_odd, a p := pow_add _ _ _
          _ = 2 ^ a 2 * ∏ p ∈ S_odd, 2 ^ a p := by rw [Finset.prod_pow_eq_pow_sum]
      have hlt : 2 ^ k * b < (2 ^ a 2 * ∏ p ∈ S_odd, 2 ^ a p) * (b + 1) := by
        calc
          2 ^ k * b < 2 ^ k * (b + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
          _ ≤ (2 ^ a 2 * ∏ p ∈ S_odd, 2 ^ a p) * (b + 1) := Nat.mul_le_mul_right _ h2k_le
      rw [hsplit_succ, hsplit_b] at hlt
      have hlt' : 2 ^ a 2 * (2 ^ k * ∏ p ∈ S_odd, p ^ a p) <
          2 ^ a 2 * ((k * a 2 + 1) * ∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1))) := by
        have hrew : (2 ^ a 2 * ∏ p ∈ S_odd, 2 ^ a p) *
            ((k * a 2 + 1) * ∏ p ∈ S_odd, (k * a p + 1)) =
            2 ^ a 2 * ((k * a 2 + 1) * ∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1))) := by
          rw [Finset.prod_mul_distrib]; ring
        have hrew2 : 2 ^ k * (2 ^ a 2 * ∏ p ∈ S_odd, p ^ a p) =
            2 ^ a 2 * (2 ^ k * ∏ p ∈ S_odd, p ^ a p) := by ring
        omega
      have hlt'' := Nat.lt_of_mul_lt_mul_left hlt'
      have hka : k * a 2 + 1 ≤ k ^ 2 + 1 := by
        rw [sq]; nlinarith
      exact lt_of_lt_of_le hlt'' (Nat.mul_le_mul_right _ hka)
    · push Not at ha2
      have hdec := OMA.Proof_oeis_a258429_R1_H2_R1_H2.mul_add_one_mul_two_pow_le
        (k := k) (x := k) (y := a 2) (by omega) ha2
      have hlt : 2 ^ k * b < 2 ^ k * (b + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      rw [hsplit_succ, hsplit_b] at hlt
      have hle : ((k * a 2 + 1) * 2 ^ k) * ∏ p ∈ S_odd, (k * a p + 1) ≤
          ((k * k + 1) * 2 ^ a 2) * ∏ p ∈ S_odd, (k * a p + 1) :=
        Nat.mul_le_mul_right _ hdec
      have hlt' : 2 ^ a 2 * (2 ^ k * ∏ p ∈ S_odd, p ^ a p) <
          2 ^ a 2 * ((k ^ 2 + 1) * ∏ p ∈ S_odd, (k * a p + 1)) := by
        rw [sq] at *; nlinarith
      have hlt'' := Nat.lt_of_mul_lt_mul_left hlt'
      have hmono : ∏ p ∈ S_odd, (k * a p + 1) ≤ ∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1)) := by
        apply Finset.prod_le_prod'
        intro p _
        exact Nat.le_mul_of_pos_left _ (by positivity)
      exact lt_of_lt_of_le hlt'' (Nat.mul_le_mul_left _ hmono)
  -- Step 2: Apply local bounds to odd primes
  let N : ℕ := 4 * (k + 1)
  let T : Finset ℕ := S_odd.filter (fun p => 5 ≤ p ∧ p < N)
  have hstep2_prod : (∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1))) * (∏ p ∈ T, p) ≤
      (k + 1) * N ^ T.card * (∏ p ∈ S_odd, p ^ a p) := by
    have hlocal : ∀ p ∈ S_odd,
        2 ^ a p * (k * a p + 1) * (if p ∈ T then p else 1) ≤
        (if p = 3 then k + 1 else if p ∈ T then N else 1) * p ^ a p := by
      intro p hp
      have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have ha_pos : 1 ≤ a p :=
        hprime.factorization_pos_of_dvd hb_ne (Nat.dvd_of_mem_primeFactors hpS)
      by_cases hp3 : p = 3
      · subst hp3
        have hnotT : 3 ∉ T := by simp [T]
        simp only [if_neg hnotT, mul_one, if_true]
        exact OMA.Proof_oeis_a258429_R1_H2_R1_H2.local_three k (a 3) ha_pos
      · have hp5 : 5 ≤ p := by
          have := hprime.two_le
          by_contra hlt5
          interval_cases p
          · contradiction
          · contradiction
          · exact absurd (by decide : ¬ Nat.Prime 4) (fun h => h hprime)
        by_cases hpN : p < N
        · have hinT : p ∈ T := Finset.mem_filter.mpr ⟨hp, hp5, hpN⟩
          simp only [if_pos hinT, if_neg hp3]
          exact OMA.Proof_oeis_a258429_R1_H2_R1_H2.local_ge_five k p (a p) hp5 ha_pos
        · have hnotT : p ∉ T := by simp [T, hpN]
          simp only [if_neg hnotT, mul_one, if_neg hp3, one_mul]
          exact OMA.Proof_oeis_a258429_R1_H2_R1_H2.local_large k p (a p) (Nat.le_of_not_lt hpN) ha_pos
    have hprod_le := Finset.prod_le_prod' hlocal
    have hprod_le' :
        (∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1))) * (∏ p ∈ S_odd, if p ∈ T then p else 1) ≤
        (∏ p ∈ S_odd, if p = 3 then k + 1 else if p ∈ T then N else 1) * (∏ p ∈ S_odd, p ^ a p) := by
      simpa only [Finset.prod_mul_distrib] using hprod_le
    have hT_eq : (∏ p ∈ S_odd, if p ∈ T then p else 1) = ∏ p ∈ T, p := by
      rw [← Finset.prod_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hpT
      exact (Finset.mem_filter.mp hpT).1
    have hc_le : (∏ p ∈ S_odd, if p = 3 then k + 1 else if p ∈ T then N else 1) ≤
        (k + 1) * N ^ T.card := by
      have hsplit : ∀ p ∈ S_odd,
          (if p = 3 then k + 1 else if p ∈ T then N else 1) ≤
          (if p = 3 then k + 1 else 1) * (if p ∈ T then N else 1) := by
        intro p _
        by_cases h3 : p = 3
        · subst h3; simp [T]
        · by_cases hT : p ∈ T
          · simp [h3, hT]
          · simp [h3, hT]
      calc
        (∏ p ∈ S_odd, if p = 3 then k + 1 else if p ∈ T then N else 1)
            ≤ ∏ p ∈ S_odd, (if p = 3 then k + 1 else 1) * (if p ∈ T then N else 1) :=
          Finset.prod_le_prod' hsplit
        _ = (∏ p ∈ S_odd, if p = 3 then k + 1 else 1) *
            (∏ p ∈ S_odd, if p ∈ T then N else 1) := Finset.prod_mul_distrib
        _ ≤ (k + 1) * N ^ T.card := by
          apply Nat.mul_le_mul
          · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
            have hcard3 : (S_odd.filter (· = 3)).card ≤ 1 := by
              apply Finset.card_le_one.mpr
              intro x hx y hy
              rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
            calc
              (k + 1) ^ (S_odd.filter (· = 3)).card ≤ (k + 1) ^ 1 :=
                Nat.pow_le_pow_right (by omega) hcard3
              _ = k + 1 := pow_one _
          · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
            apply Nat.pow_le_pow_right (by dsimp [N]; omega)
            have hsub : S_odd.filter (· ∈ T) ⊆ T := fun x hx => (Finset.mem_filter.mp hx).2
            exact Finset.card_le_card hsub
    rw [hT_eq] at hprod_le'
    exact hprod_le'.trans (Nat.mul_le_mul_right _ hc_le)
  have hstep2 : 2 ^ k * ∏ p ∈ T, p < (k ^ 2 + 1) * (k + 1) * N ^ T.card := by
    have hmul : (2 ^ k * ∏ p ∈ T, p) * ∏ p ∈ S_odd, p ^ a p <
        ((k ^ 2 + 1) * (k + 1) * N ^ T.card) * ∏ p ∈ S_odd, p ^ a p := by
      calc
        (2 ^ k * ∏ p ∈ T, p) * ∏ p ∈ S_odd, p ^ a p
            = (2 ^ k * ∏ p ∈ S_odd, p ^ a p) * ∏ p ∈ T, p := by ring
        _ < ((k ^ 2 + 1) * ∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1))) * ∏ p ∈ T, p :=
          Nat.mul_lt_mul_of_pos_right hstep1 (Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).pos)
        _ = (k ^ 2 + 1) * ((∏ p ∈ S_odd, (2 ^ a p * (k * a p + 1))) * ∏ p ∈ T, p) := by ring
        _ ≤ (k ^ 2 + 1) * ((k + 1) * N ^ T.card * ∏ p ∈ S_odd, p ^ a p) :=
          Nat.mul_le_mul_left _ hstep2_prod
        _ = ((k ^ 2 + 1) * (k + 1) * N ^ T.card) * ∏ p ∈ S_odd, p ^ a p := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Step 3: Split T at 2^128 and bound large primes by dyadic Chebyshev
  set C : ℕ := 2 ^ 128 with hC_def
  let T_small : Finset ℕ := T.filter (fun p => p ≤ C)
  let T_large : Finset ℕ := T.filter (fun p => C < p)
  have hT_card : T.card = T_small.card + T_large.card := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p ≤ C)
    simpa only [T_small, T_large, not_le] using h.symm
  have hsmall_card : T_small.card ≤ C := by
    have hsub : T_small ⊆ Finset.Icc 1 C := by
      intro p hp
      have hpT := (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hpT).2.1; omega,
        (Finset.mem_filter.mp hp).2⟩
    simpa using Finset.card_le_card hsub
  have hT_prod_ge : ∏ p ∈ T_large, p ≤ ∏ p ∈ T, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact Finset.filter_subset _ _
    · intro p hp _
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).pos
  let s : ℕ := Nat.log 2 N + 1
  have hN_lt_2s : N < 2 ^ s := Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
  have h2s_lt_2N : 2 ^ s ≤ 2 * N := by
    have hN_pos : N ≠ 0 := by dsimp [N]; omega
    have hlog : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN_pos
    rw [show s = Nat.log 2 N + 1 from rfl, pow_succ]
    omega
  let P (i : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime
  have hlog_bounds : ∀ p ∈ T_large, 128 ≤ Nat.log 2 p ∧ Nat.log 2 p < s ∧ p ∈ P (Nat.log 2 p) := by
    intro p hp
    have hpT := (Finset.mem_filter.mp hp).1
    have hp_gt : C < p := (Finset.mem_filter.mp hp).2
    have hp_ltN : p < N := (Finset.mem_filter.mp hpT).2.2
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpT).1)
    have hp_ne0 : p ≠ 0 := by omega
    have hlog_ge : 128 ≤ Nat.log 2 p :=
      (Nat.le_log_iff_pow_le (by omega : 1 < 2) hp_ne0).mpr (by rw [← hC_def]; exact hp_gt.le)
    have hlog_lt : Nat.log 2 p < s :=
      (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) hp_ne0).mpr (hp_ltN.trans hN_lt_2s)
    have hpow_le : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp_ne0
    have hpow_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) p
    have hne_pow : p ≠ 2 ^ Nat.log 2 p := by
      intro heq
      have hge1 : 1 ≤ Nat.log 2 p := by omega
      have h2dvd : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2dvd
      omega
    refine ⟨hlog_ge, hlog_lt, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hpow_lt.le⟩, hp_prime⟩⟩
    exact lt_of_le_of_ne hpow_le hne_pow.symm
  let E : ℕ := ∑ i ∈ Finset.Ico 128 s, (s - i) * (P i).card
  have hlarge_pow : N ^ T_large.card ≤ (∏ p ∈ T_large, p) * 2 ^ E := by
    have h1 : N ^ T_large.card ≤ ∏ p ∈ T_large, (p * 2 ^ (s - Nat.log 2 p)) := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod'
      intro p hp
      have ⟨_, hlt_s, _⟩ := hlog_bounds p hp
      have hpow_le : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by
        have := (Finset.mem_filter.mp hp).2; omega)
      calc
        N ≤ 2 ^ s := hN_lt_2s.le
        _ = 2 ^ Nat.log 2 p * 2 ^ (s - Nat.log 2 p) := by
          rw [← pow_add, Nat.add_sub_of_le hlt_s.le]
        _ ≤ p * 2 ^ (s - Nat.log 2 p) := Nat.mul_le_mul_right _ hpow_le
    rw [Finset.prod_mul_distrib] at h1
    apply h1.trans
    apply Nat.mul_le_mul_left
    have hsub : T_large ⊆ (Finset.Ico 128 s).biUnion P :=
      OMA.Proof_oeis_a258429_R1_H2_R1_H2.subset_biUnion_of_mem P (Nat.log 2) fun p hp =>
        ⟨Finset.mem_Ico.mpr ⟨(hlog_bounds p hp).1, (hlog_bounds p hp).2.1⟩, (hlog_bounds p hp).2.2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Ico 128 s : Set ℕ) P := by
      intro i hi j hj hij
      change Disjoint (P i) (P j)
      rw [Finset.disjoint_left]
      intro p hpi hpj
      have hpi_bounds := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1
      have hpj_bounds := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
      rcases lt_or_gt_of_ne hij with h | h
      · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h
        omega
      · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
        omega
    calc
      ∏ p ∈ T_large, 2 ^ (s - Nat.log 2 p)
          ≤ ∏ p ∈ (Finset.Ico 128 s).biUnion P, 2 ^ (s - Nat.log 2 p) :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun _ _ _ => Nat.one_le_two_pow)
      _ = ∏ i ∈ Finset.Ico 128 s, ∏ p ∈ P i, 2 ^ (s - Nat.log 2 p) :=
        Finset.prod_biUnion hdisj
      _ ≤ ∏ i ∈ Finset.Ico 128 s, 2 ^ ((s - i) * (P i).card) := by
        apply Finset.prod_le_prod'
        intro i hi
        have heq_log : ∀ p ∈ P i, Nat.log 2 p = i := by
          intro p hp
          have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hprime := (Finset.mem_filter.mp hp).2
          have hne_top : p ≠ 2 ^ (i + 1) := by
            intro heq
            have h2dvd : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega)
            have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd
            have : 1 ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
            have : 2 ^ i ≥ 2 := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) this
            omega
          exact Nat.log_eq_of_pow_le_of_lt_pow hmem.1.le (lt_of_le_of_ne hmem.2 hne_top)
        calc
          ∏ p ∈ P i, 2 ^ (s - Nat.log 2 p) = ∏ _p ∈ P i, 2 ^ (s - i) := by
            apply Finset.prod_congr rfl
            intro p hp; rw [heq_log p hp]
          _ = (2 ^ (s - i)) ^ (P i).card := Finset.prod_const _
          _ ≤ 2 ^ ((s - i) * (P i).card) := (pow_mul _ _ _).symm.le
      _ = 2 ^ E := by rw [Finset.prod_pow_eq_pow_sum]
  -- Cancel ∏ p ∈ T_large, p
  have hstep3 : 2 ^ k < (k ^ 2 + 1) * (k + 1) * N ^ C * 2 ^ E := by
    have hprod_pos : 0 < ∏ p ∈ T_large, p :=
      Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).pos
    have hmul : 2 ^ k * ∏ p ∈ T_large, p <
        ((k ^ 2 + 1) * (k + 1) * N ^ C * 2 ^ E) * ∏ p ∈ T_large, p := by
      calc
        2 ^ k * ∏ p ∈ T_large, p ≤ 2 ^ k * ∏ p ∈ T, p := Nat.mul_le_mul_left _ hT_prod_ge
        _ < (k ^ 2 + 1) * (k + 1) * N ^ T.card := hstep2
        _ = (k ^ 2 + 1) * (k + 1) * (N ^ T_small.card * N ^ T_large.card) := by
          rw [hT_card, pow_add]
        _ ≤ (k ^ 2 + 1) * (k + 1) * (N ^ C * ((∏ p ∈ T_large, p) * 2 ^ E)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by dsimp [N]; omega) hsmall_card) hlarge_pow)
        _ = ((k ^ 2 + 1) * (k + 1) * N ^ C * 2 ^ E) * ∏ p ∈ T_large, p := by
          rw [mul_comm (∏ p ∈ T_large, p) (2 ^ E), ← mul_assoc, ← mul_assoc,
            mul_right_comm _ (2 ^ E)]
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Step 4: Bound 2 * E ≤ k using Chebyshev and the geometric sum
  have hE_bound : 2 * E ≤ k := by
    have h64 : 64 * E ≤ 2 * 2 ^ s := by
      calc
        64 * E = ∑ i ∈ Finset.Ico 128 s, (s - i) * (64 * (P i).card) := by
          dsimp [E]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ ∑ i ∈ Finset.Ico 128 s, (s - i) * 2 ^ i := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul_left _
            (OMA.Proof_oeis_a258429_R1_H2_R1_H2.card_primes_dyadic_le (Finset.mem_Ico.mp hi).1)
        _ ≤ ∑ i ∈ Finset.range s, (s - i) * 2 ^ i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
          · intro _ _ _; exact Nat.zero_le _
        _ ≤ 2 * 2 ^ s := OMA.Proof_oeis_a258429_R1_H2_R1_H2.sum_weighted_two_pow_le s
    have hN_le_8k : N ≤ 8 * k := by dsimp [N]; omega
    have h2s_le_16k : 2 ^ s ≤ 16 * k := by omega
    omega
  -- Step 5: Square hstep3 and cancel 2^k, then contradict j ≥ 140
  let M : ℕ := (k ^ 2 + 1) * (k + 1) * N ^ C
  have hsq_lt : 2 ^ k < M ^ 2 := by
    have h1 : 2 ^ k < M * 2 ^ E := hstep3
    have h2 : (2 ^ k) ^ 2 < (M * 2 ^ E) ^ 2 := by
      exact Nat.pow_lt_pow_left h1 (by omega : 2 ≠ 0)
    have h3 : (2 ^ k) ^ 2 = 2 ^ k * 2 ^ k := by rw [sq]
    have h4 : (M * 2 ^ E) ^ 2 = M ^ 2 * 2 ^ (2 * E) := by
      rw [mul_pow, ← pow_mul, mul_comm E 2]
    rw [h3, h4] at h2
    have h5 : M ^ 2 * 2 ^ (2 * E) ≤ M ^ 2 * 2 ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hE_bound)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h2 h5)
  have hM_le : M ≤ 2 ^ (3 * j + 2 + (j + 3) * C) := by
    have h1 : k ^ 2 + 1 ≤ 2 ^ (2 * j + 1) := by
      rw [hk_def, ← pow_mul, mul_comm j 2, pow_succ]
      have : 1 ≤ 2 ^ (2 * j) := Nat.one_le_two_pow
      omega
    have h2 : k + 1 ≤ 2 ^ (j + 1) := by
      rw [hk_def, pow_succ]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have h3 : N ≤ 2 ^ (j + 3) := by
      dsimp [N]
      have : 4 * (k + 1) ≤ 8 * k := by omega
      calc
        4 * (k + 1) ≤ 8 * k := this
        _ = 2 ^ 3 * 2 ^ j := by rw [hk_def]; norm_num
        _ = 2 ^ (j + 3) := by rw [← pow_add, add_comm]
    have h4 : N ^ C ≤ 2 ^ ((j + 3) * C) := by
      calc
        N ^ C ≤ (2 ^ (j + 3)) ^ C := Nat.pow_le_pow_left h3 _
        _ = 2 ^ ((j + 3) * C) := (pow_mul _ _ _).symm
    calc
      M = (k ^ 2 + 1) * (k + 1) * N ^ C := rfl
      _ ≤ 2 ^ (2 * j + 1) * 2 ^ (j + 1) * 2 ^ ((j + 3) * C) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h4
      _ = 2 ^ (3 * j + 2 + (j + 3) * C) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
  have hfinal_lt : 2 ^ (2 ^ j) < 2 ^ (2 * (3 * j + 2 + (j + 3) * C)) := by
    calc
      2 ^ (2 ^ j) = 2 ^ k := by rw [hk_def]
      _ < M ^ 2 := hsq_lt
      _ ≤ (2 ^ (3 * j + 2 + (j + 3) * C)) ^ 2 := Nat.pow_le_pow_left hM_le 2
      _ = 2 ^ (2 * (3 * j + 2 + (j + 3) * C)) := by rw [← pow_mul, mul_comm]
  have hexp_lt : 2 ^ j < 2 * (3 * j + 2 + (j + 3) * C) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hfinal_lt
  exact absurd (OMA.Proof_oeis_a258429_R1_H2_R1_H2.exp_bound_for_large_j hj) (not_le_of_gt hexp_lt)
