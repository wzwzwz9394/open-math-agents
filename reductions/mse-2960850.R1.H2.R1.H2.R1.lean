import OMAReductions.R_mse_2960850_R1_H2_R1

-- Reduction mse-2960850.R1.H2.R1.H2.R1 of step mse-2960850.R1.H2.R1.H2
-- Credit: @justinehler

/-!
# Reduction `mse-2960850.R1.H2.R1.H2.R1`: Splitting `F ≥ 17` at `n = 2` vs `n ≥ 3` and proving `ω(m) ≥ 4` for `n ≥ 3`

Target: `OMA.R_mse_2960850_R1_H2_R1.H2` — no Fermat prime `F = 2 ^ 2 ^ n + 1` with `n ≥ 2`
(`F ≥ 17`) is the special prime of an odd perfect number `N = F ^ k * m ^ 2`.

In this reduction we prove unconditionally for every `n ≥ 3` (`F ≥ 257`):
1. **Abundancy pin for `ω(m) = 3`**: writing `m.primeFactors = {3, p, q}` with `3 < p < q`
   odd primes, the abundancy lower bound `512 * m ^ 2 < 257 * σ(m ^ 2)` together with the
   Euler-product upper bound `2 * (p - 1) * (q - 1) * σ(m ^ 2) < 3 * p * q * m ^ 2` gives
   `1024 * (p - 1) * (q - 1) < 771 * p * q`, forcing `p = 5` and `q < 17`, i.e.,
   `q ∈ {7, 11, 13}`.
2. **Smoothness elimination of `(2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2`**: letting `e = 2 ^ n - 1 ≥ 7`
   (so `e` is odd and `e ≡ 3 (mod 4)`), we show:
   * `5 ∤ 2 ^ e + 1` (since `2 ^ e + 1 ≡ 4 (mod 5)`);
   * `7 ∤ 2 ^ e + 1` (since `2 ^ e + 1 % 7 ∈ {2, 3}`);
   * `13 ∤ 2 ^ e + 1` (since `2 ^ e + 1 % 13 ∈ {9, 12}`);
   * elementary Lifting-the-Exponent upper bounds `3 ^ u ∣ 2 ^ e + 1 → 3 ^ u ≤ 3 * e` and
     (when `5 ∣ e`) `11 ^ v ∣ 2 ^ e + 1 → 11 ^ v ≤ 11 * (e / 5)`.
   For `q ∈ {7, 13}`, `2 ^ e + 1 = 3 ^ u ≤ 3 * e < 2 ^ e + 1` (contradiction for `e ≥ 7`).
   For `q = 11`, if `11 ∤ 2 ^ e + 1` the same bound applies; if `11 ∣ 2 ^ e + 1`, then
   `5 ∣ e` (so `e ≥ 15` since `e = 2 ^ n - 1 > 7`), giving
   `2 ^ e + 1 = 3 ^ u * 11 ^ v ≤ 33 * e ^ 2 / 5 < 2 ^ e + 1` (contradiction for `e ≥ 15`).
3. **Conclusion**: `4 ≤ m.primeFactors.card` for every Fermat prime `F ≥ 257` (`n ≥ 3`).

This splits `mse-2960850.R1.H2.R1.H2` cleanly into:
* `H1` (`n = 2`, `F = 17`): `9 ∣ m ^ 2`, `3 ∣ m`, `¬ 17 ∣ m`, `3 ≤ m.primeFactors.card`,
  `32 * m ^ 2 < 17 * σ(m ^ 2)`.
* `H2` (`n ≥ 3`, `F ≥ 257`): `4 ≤ m.primeFactors.card`, `(2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2`,
  `3 ∣ m`, `2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * σ(m ^ 2)`.
-/

namespace OMA.R_mse_2960850_R1_H2_R1_H2_R1

open scoped BigOperators

-- ============================================================================
-- Section 1: Basic σ(p^a) and Euler-product helpers
-- ============================================================================

private lemma sigma_prime_pow_sum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private lemma sigma_prime_pow_geom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) + 1 = p ^ (a + 1) := by
  rw [sigma_prime_pow_sum hp a]
  have hp1 : 1 ≤ p := hp.one_le
  induction a with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    omega
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    have hstep : p ^ (a + 1) + (p - 1) * p ^ (a + 1) = p * p ^ (a + 1) := by
      have : 1 + (p - 1) = p := by omega
      calc p ^ (a + 1) + (p - 1) * p ^ (a + 1)
          = (1 + (p - 1)) * p ^ (a + 1) := by ring
        _ = p * p ^ (a + 1) := by rw [this]
    rw [hstep, ← pow_succ']

private lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) < p * p ^ a := by
  have h := sigma_prime_pow_geom hp a
  rw [pow_succ'] at h
  omega

private lemma prod_primeFactors_pow {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
  have h := Nat.prod_factorization_pow_eq_self hN
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

-- ============================================================================
-- Section 2: Elementary modular exclusions for 2^e + 1 (e = 2^n - 1, n ≥ 3)
-- ============================================================================

private lemma two_pow_mod_four_eq_three {n : ℕ} (hn : 2 ≤ n) :
    (2 ^ n - 1) % 4 = 3 := by
  have h4 : 4 ∣ 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact ⟨2 ^ m, by norm_num⟩
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  omega

private lemma not_five_dvd_two_pow_add_one {e : ℕ} (he : e % 4 = 3) :
    ¬ 5 ∣ 2 ^ e + 1 := by
  have hpow : 2 ^ e % 5 = 3 := by
    obtain ⟨t, ht⟩ : ∃ t, e = 4 * t + 3 := ⟨e / 4, by omega⟩
    rw [ht, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

private lemma not_seven_dvd_two_pow_add_one {e : ℕ} :
    ¬ 7 ∣ 2 ^ e + 1 := by
  have hmod : 2 ^ e % 7 = 1 ∨ 2 ^ e % 7 = 2 ∨ 2 ^ e % 7 = 4 := by
    have hr : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
    obtain ⟨t, ht⟩ : ∃ t, e = 3 * t + e % 3 := ⟨e / 3, by omega⟩
    have hbase : 2 ^ (3 * t) % 7 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    rw [ht, pow_add, Nat.mul_mod, hbase]
    rcases hr with h | h | h <;> rw [h] <;> norm_num
  omega

private lemma not_thirteen_dvd_two_pow_add_one {e : ℕ} (he : e % 4 = 3) :
    ¬ 13 ∣ 2 ^ e + 1 := by
  have hmod : 2 ^ e % 13 = 8 ∨ 2 ^ e % 13 = 11 ∨ 2 ^ e % 13 = 7 := by
    have hr : e % 12 = 3 ∨ e % 12 = 7 ∨ e % 12 = 11 := by omega
    obtain ⟨t, ht⟩ : ∃ t, e = 12 * t + e % 12 := ⟨e / 12, by omega⟩
    have hbase : 2 ^ (12 * t) % 13 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    rw [ht, pow_add, Nat.mul_mod, hbase]
    rcases hr with h | h | h <;> rw [h] <;> norm_num
  omega

private lemma five_dvd_of_eleven_dvd_two_pow_add_one {e : ℕ} (he_odd : Odd e)
    (h11 : 11 ∣ 2 ^ e + 1) : 5 ∣ e := by
  have h10 : 2 ^ e % 11 = 10 := by
    have h0 : (2 ^ e + 1) % 11 = 0 := Nat.mod_eq_zero_of_dvd h11
    omega
  have he_mod : e % 10 = 1 ∨ e % 10 = 3 ∨ e % 10 = 5 ∨ e % 10 = 7 ∨ e % 10 = 9 := by
    have := Nat.odd_iff.mp he_odd
    omega
  obtain ⟨t, ht⟩ : ∃ t, e = 10 * t + e % 10 := ⟨e / 10, by omega⟩
  have hbase : 2 ^ (10 * t) % 11 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rw [ht, pow_add, Nat.mul_mod, hbase] at h10
  rcases he_mod with h | h | h | h | h
  · rw [h] at h10; norm_num at h10
  · rw [h] at h10; norm_num at h10
  · omega
  · rw [h] at h10; norm_num at h10
  · rw [h] at h10; norm_num at h10

-- ============================================================================
-- Section 3: Elementary Lifting-the-Exponent upper bounds for p = 3 and p = 11
-- ============================================================================

private lemma alt_sum_factor (x : ℕ) (r : ℕ) (hr : Odd r) :
    (x + 1) ∣ x ^ r + 1 := by
  have hd : ((x : ℤ) + 1) ∣ ((x : ℤ) ^ r + 1) := by
    have hx : (x : ℤ) ^ r + 1 = (x : ℤ) ^ r - (-1 : ℤ) ^ r := by
      rw [hr.neg_one_pow]; ring
    rw [hx]
    have hsub := sub_dvd_pow_sub_pow (x : ℤ) (-1 : ℤ) r
    simpa [sub_neg_eq_add] using hsub
  exact Int.natCast_dvd_natCast.mp (by simpa using hd)

private lemma alt_geom_sum_int (x : ℕ) (r : ℕ) (hr : Odd r) :
    ((x : ℤ) + 1) * (∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i) = (x : ℤ) ^ r + 1 := by
  have h1 : ∀ k : ℕ, (-(x : ℤ) - 1) * (∑ i ∈ Finset.range k, (-(x : ℤ)) ^ i) = (-(x : ℤ)) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hr1 := h1 r
  have hneg : (-(x : ℤ)) ^ r = -((x : ℤ) ^ r) := hr.neg_pow (x : ℤ)
  rw [hneg] at hr1
  linarith

private lemma lte_quot_not_dvd_of_coprime {p x r : ℕ}
    (hx : p ∣ x + 1) (hr_odd : Odd r) (hcop : ¬ p ∣ r) :
    ¬ p ∣ (x ^ r + 1) / (x + 1) := by
  intro hdiv
  have hq_mul : (x + 1) * ((x ^ r + 1) / (x + 1)) = x ^ r + 1 :=
    Nat.mul_div_cancel' (alt_sum_factor x r hr_odd)
  have hsum_z : (((x ^ r + 1) / (x + 1) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i := by
    have h1 := alt_geom_sum_int x r hr_odd
    have h2 : ((x : ℤ) + 1) * (((x ^ r + 1) / (x + 1) : ℕ) : ℤ) = (x : ℤ) ^ r + 1 := by
      exact_mod_cast hq_mul
    have hne : (x : ℤ) + 1 ≠ 0 := by omega
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  have hp_z : (p : ℤ) ∣ (((x ^ r + 1) / (x + 1) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
  rw [hsum_z] at hp_z
  have hnegx : (-(x : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
    have hpx : (p : ℤ) ∣ (x : ℤ) + 1 := Int.natCast_dvd_natCast.mpr hx
    rw [Int.modEq_iff_dvd]
    simpa [sub_neg_eq_add, add_comm] using hpx
  have hsum_mod : (∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
    have h1 : (∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i) ≡
        (∑ _i ∈ Finset.range r, (1 : ℤ)) [ZMOD (p : ℤ)] := by
      refine Int.ModEq.sum fun i _ => by simpa [one_pow] using hnegx.pow i
    simpa using h1
  have hpr : (p : ℤ) ∣ (r : ℤ) := by
    exact (Int.modEq_zero_iff_dvd.mp (hsum_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hp_z)))
  exact hcop (Int.natCast_dvd_natCast.mp hpr)

private lemma lte_quot_step_not_dvd_sq {p x : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hx : p ∣ x + 1) :
    ¬ p ^ 2 ∣ (x ^ p + 1) / (x + 1) := by
  intro hdiv
  have hq_mul : (x + 1) * ((x ^ p + 1) / (x + 1)) = x ^ p + 1 :=
    Nat.mul_div_cancel' (alt_sum_factor x p hp_odd)
  have hsum_z : (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i := by
    have h1 := alt_geom_sum_int x p hp_odd
    have h2 : ((x : ℤ) + 1) * (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) = (x : ℤ) ^ p + 1 := by
      exact_mod_cast hq_mul
    have hne : (x : ℤ) + 1 ≠ 0 := by omega
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  obtain ⟨k, hk⟩ := hx
  have hnx : -(x : ℤ) = 1 - (p : ℤ) * (k : ℤ) := by
    have : (x : ℤ) + 1 = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
    omega
  have hterm : ∀ i : ℕ, (-(x : ℤ)) ^ i ≡ 1 - (i : ℤ) * ((p : ℤ) * (k : ℤ)) [ZMOD ((p : ℤ) ^ 2)] := by
    intro i
    rw [hnx]
    induction i with
    | zero => simp [Int.ModEq]
    | succ i ih =>
      rw [pow_succ (1 - (p : ℤ) * (k : ℤ)) i]
      have hmul := ih.mul (Int.ModEq.refl (1 - (p : ℤ) * (k : ℤ)))
      have heq : (1 - (i : ℤ) * ((p : ℤ) * (k : ℤ))) * (1 - (p : ℤ) * (k : ℤ)) =
          (1 - ((i + 1 : ℕ) : ℤ) * ((p : ℤ) * (k : ℤ))) +
            (p : ℤ) ^ 2 * ((i : ℤ) * (k : ℤ) ^ 2) := by
        push_cast; ring
      refine hmul.trans ?_
      rw [heq, Int.modEq_iff_dvd]
      exact ⟨-((i : ℤ) * (k : ℤ) ^ 2), by ring⟩
  have hsum_mod : (∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i) ≡ (p : ℤ) [ZMOD ((p : ℤ) ^ 2)] := by
    have h1 : (∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i) ≡
        (∑ i ∈ Finset.range p, (1 - (i : ℤ) * ((p : ℤ) * (k : ℤ)))) [ZMOD ((p : ℤ) ^ 2)] :=
      Int.ModEq.sum fun i _ => hterm i
    have hsum_eval : ∑ i ∈ Finset.range p, (1 - (i : ℤ) * ((p : ℤ) * (k : ℤ))) =
        (p : ℤ) - (∑ i ∈ Finset.range p, (i : ℤ)) * ((p : ℤ) * (k : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul]
      simp
    have hp_dvd_tri : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) := by
      have htri : 2 * (∑ i ∈ Finset.range p, i) = p * (p - 1) := by
        rw [mul_comm, Finset.sum_range_id_mul_two]
      obtain ⟨c, hc⟩ : 2 ∣ p - 1 := by obtain ⟨u, rfl⟩ := hp_odd; exact ⟨u, by omega⟩
      have heq_n : ∑ i ∈ Finset.range p, i = p * c := by
        rw [hc] at htri
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by linarith)
      have heq_z : ∑ i ∈ Finset.range p, (i : ℤ) = (p : ℤ) * (c : ℤ) := by
        rw [← Nat.cast_sum, heq_n]; push_cast; rfl
      exact ⟨(c : ℤ), heq_z⟩
    obtain ⟨m, hm⟩ := hp_dvd_tri
    refine h1.trans ?_
    rw [hsum_eval, hm, Int.modEq_iff_dvd]
    exact ⟨m * (k : ℤ), by ring⟩
  have hp2_z : ((p : ℤ) ^ 2) ∣ (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  rw [hsum_z] at hp2_z
  have hpp : ((p : ℤ) ^ 2) ∣ (p : ℤ) :=
    Int.modEq_zero_iff_dvd.mp (hsum_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hp2_z))
  have hpp_n : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hpp)
  have hle := Nat.le_of_dvd hp.pos hpp_n
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private lemma lte_pow_dvd_bound_gen {p x t u a : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha : 1 ≤ a) (hx : p ^ a ∣ x + 1) (hx_not : ¬ p ^ (a + 1) ∣ x + 1)
    (ht_pos : 0 < t) (ht_odd : Odd t)
    (hdvd : p ^ u ∣ x ^ t + 1) :
    p ^ u ≤ p ^ a * t := by
  induction t using Nat.strong_induction_on generalizing x u a with
  | h t ih =>
    have hx1 : p ∣ x + 1 := (dvd_pow_self p (by omega)).trans hx
    by_cases hpt : p ∣ t
    · obtain ⟨t', ht'⟩ := hpt
      have ht'_pos : 0 < t' := by
        by_contra h0; have : t' = 0 := by omega
        subst this; simp at ht'; omega
      have ht'_lt : t' < t := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have ht'_odd : Odd t' := by
        rw [ht'] at ht_odd
        exact (Nat.odd_mul.mp ht_odd).2
      have hxp_mul : (x + 1) * ((x ^ p + 1) / (x + 1)) = x ^ p + 1 :=
        Nat.mul_div_cancel' (alt_sum_factor x p hp_odd)
      have hxp_dvd : p ∣ (x ^ p + 1) / (x + 1) := by
        have hq_z : (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) =
            ∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i := by
          have h1 := alt_geom_sum_int x p hp_odd
          have h2 : ((x : ℤ) + 1) * (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) = (x : ℤ) ^ p + 1 := by
            exact_mod_cast hxp_mul
          have hne : (x : ℤ) + 1 ≠ 0 := by omega
          exact mul_left_cancel₀ hne (h2.trans h1.symm)
        have hnegx : (-(x : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
          have hpx : (p : ℤ) ∣ (x : ℤ) + 1 := Int.natCast_dvd_natCast.mpr hx1
          rw [Int.modEq_iff_dvd]
          simpa [sub_neg_eq_add, add_comm] using hpx
        have hsum_mod : (∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i) ≡ (p : ℤ) [ZMOD (p : ℤ)] := by
          have h1 : (∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i) ≡
              (∑ _i ∈ Finset.range p, (1 : ℤ)) [ZMOD (p : ℤ)] :=
            Int.ModEq.sum fun i _ => by simpa [one_pow] using hnegx.pow i
          simpa using h1
        have hp_z : (p : ℤ) ∣ (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) := by
          rw [hq_z]
          exact Int.modEq_zero_iff_dvd.mp (hsum_mod.trans (Int.modEq_zero_iff_dvd.mpr dvd_rfl))
        exact Int.natCast_dvd_natCast.mp hp_z
      have hxp_not_sq : ¬ p ^ 2 ∣ (x ^ p + 1) / (x + 1) :=
        lte_quot_step_not_dvd_sq hp hp_odd hx1
      obtain ⟨u1, hu1⟩ := hx
      obtain ⟨v1, hv1⟩ := hxp_dvd
      have hnot_pu1 : ¬ p ∣ u1 := fun ⟨w, hw⟩ =>
        hx_not ⟨w, by rw [hu1, hw, pow_succ]; ring⟩
      have hnot_pv1 : ¬ p ∣ v1 := fun ⟨w, hw⟩ =>
        hxp_not_sq ⟨w, by rw [hv1, hw]; ring⟩
      have hy_eq : x ^ p + 1 = p ^ (a + 1) * (u1 * v1) := by
        rw [← hxp_mul, hv1, hu1, pow_succ]; ring
      have hy_dvd : p ^ (a + 1) ∣ x ^ p + 1 := ⟨u1 * v1, hy_eq⟩
      have hy_not : ¬ p ^ (a + 2) ∣ x ^ p + 1 := by
        intro ⟨w, hw⟩
        rw [hy_eq] at hw
        have hpos_p : 0 < p ^ (a + 1) := pow_pos hp.pos (a + 1)
        have huv : u1 * v1 = p * w := Nat.eq_of_mul_eq_mul_left hpos_p (by
          rw [hw, pow_succ]; ring)
        rcases hp.dvd_mul.mp ⟨w, huv⟩ with h1 | h2
        · exact hnot_pu1 h1
        · exact hnot_pv1 h2
      have hdvd' : p ^ u ∣ (x ^ p) ^ t' + 1 := by
        simpa [ht', pow_mul] using hdvd
      have hbound := ih t' ht'_lt (x := x ^ p) (u := u) (a := a + 1)
        (by omega) hy_dvd hy_not ht'_pos ht'_odd hdvd'
      calc p ^ u ≤ p ^ (a + 1) * t' := hbound
        _ = p ^ a * (p * t') := by rw [pow_succ]; ring
        _ = p ^ a * t := by rw [ht']
    · have hmul : (x + 1) * ((x ^ t + 1) / (x + 1)) = x ^ t + 1 :=
        Nat.mul_div_cancel' (alt_sum_factor x t ht_odd)
      have hcop : Nat.Coprime (p ^ u) ((x ^ t + 1) / (x + 1)) :=
        (hp.coprime_iff_not_dvd.mpr (lte_quot_not_dvd_of_coprime hx1 ht_odd hpt)).pow_left u
      rw [← hmul] at hdvd
      have hdvd_x : p ^ u ∣ x + 1 := hcop.dvd_of_dvd_mul_right hdvd
      have hu_le : u ≤ a := by
        by_contra h
        have h2 : p ^ (a + 1) ∣ p ^ u := pow_dvd_pow p (by omega)
        exact hx_not (h2.trans hdvd_x)
      have hpu : p ^ u ≤ p ^ a := Nat.pow_le_pow_right hp.pos hu_le
      calc p ^ u ≤ p ^ a := hpu
        _ = p ^ a * 1 := (mul_one _).symm
        _ ≤ p ^ a * t := Nat.mul_le_mul_left _ ht_pos

private lemma lte_pow_dvd_bound {p x t u : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hx : p ∣ x + 1) (hx_not_sq : ¬ p ^ 2 ∣ x + 1) (ht_pos : 0 < t) (ht_odd : Odd t)
    (hdvd : p ^ u ∣ x ^ t + 1) :
    p ^ u ≤ p * t := by
  simpa using lte_pow_dvd_bound_gen hp hp_odd (le_refl 1) (by simpa using hx)
    (by simpa using hx_not_sq) ht_pos ht_odd hdvd

-- ============================================================================
-- Section 4: Unconditional proof of ω(m) ≥ 4 for n ≥ 3
-- ============================================================================

private lemma two_pow_gt_three_mul {e : ℕ} (he : 7 ≤ e) : 3 * e < 2 ^ e + 1 := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h7 : e = 6
    · subst h7; norm_num
    · have ih' := ih (by omega)
      rw [pow_succ']
      omega

private lemma two_pow_gt_33_sq {e : ℕ} (he : 15 ≤ e) : 33 * e ^ 2 < 5 * (2 ^ e + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h15 : e = 14
    · subst h15; norm_num
    · have ih' := ih (by omega)
      have he15 : 15 ≤ e := by omega
      rw [pow_succ 2 e]
      have hstep : 33 * (e + 1) ^ 2 + 5 ≤ 2 * (33 * e ^ 2) := by nlinarith
      omega

private lemma card_primeFactors_ge_four_large {n m : ℕ} (hn : 3 ≤ n) (hodd : Odd m) (hm : 0 < m)
    (hhalf : (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2) (h3 : 3 ∣ m)
    (hcard3 : 3 ≤ m.primeFactors.card)
    (hab : 2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2)) :
    4 ≤ m.primeFactors.card := by
  by_contra hlt
  have hcard_eq3 : m.primeFactors.card = 3 := by omega
  have h3_mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm.ne'⟩
  have hrest_card : (m.primeFactors.erase 3).card = 2 := by
    rw [Finset.card_erase_of_mem h3_mem, hcard_eq3]
  obtain ⟨x, y, hxy_ne, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
  obtain ⟨p, q, hpq_lt, hpair⟩ : ∃ p q, p < q ∧ m.primeFactors.erase 3 = {p, q} := by
    rcases lt_or_gt_of_ne hxy_ne with h | h
    · exact ⟨x, y, h, hrest_eq⟩
    · exact ⟨y, x, h, by rw [hrest_eq, Finset.pair_comm]⟩
  have hp_in : p ∈ m.primeFactors.erase 3 := by rw [hpair]; simp
  have hq_in : q ∈ m.primeFactors.erase 3 := by rw [hpair]; simp
  obtain ⟨hp_ne3, hp_mem⟩ := Finset.mem_erase.mp hp_in
  obtain ⟨hq_ne3, hq_mem⟩ := Finset.mem_erase.mp hq_in
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
  have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
  have hpf_eq : m.primeFactors = {3, p, q} := by
    rw [← Finset.insert_erase h3_mem, hpair]
  have hp_ge5 : 5 ≤ p := by
    have := hp_prime.two_le; have := Nat.odd_iff.mp hp_odd; omega
  have hq_ge7 : 7 ≤ q := by
    have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  -- Strong abundancy bound: 512 * m^2 < 257 * σ(m^2)
  have hF257 : 257 ≤ 2 ^ 2 ^ n + 1 := by
    have h2n8 : 8 ≤ 2 ^ n := calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h22n : 256 ≤ 2 ^ 2 ^ n := calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2n8
    omega
  have h512 : 512 * m ^ 2 < 257 * ArithmeticFunction.sigma 1 (m ^ 2) := by
    let F := 2 ^ 2 ^ n + 1
    have hFsub : 2 ^ 2 ^ n = F - 1 := by dsimp only [F]; omega
    rw [hFsub] at hab
    have h1 : F * (512 * m ^ 2) ≤ 257 * (2 * (F - 1) * m ^ 2) := by
      have hc : 512 * F ≤ 514 * (F - 1) := by omega
      calc F * (512 * m ^ 2) = (512 * F) * m ^ 2 := by ring
        _ ≤ (514 * (F - 1)) * m ^ 2 := Nat.mul_le_mul_right _ hc
        _ = 257 * (2 * (F - 1) * m ^ 2) := by ring
    have h2 : 257 * (2 * (F - 1) * m ^ 2) < F * (257 * ArithmeticFunction.sigma 1 (m ^ 2)) := by
      calc 257 * (2 * (F - 1) * m ^ 2)
          < 257 * (F * ArithmeticFunction.sigma 1 (m ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left hab (by norm_num)
        _ = F * (257 * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  -- Euler-product bound: 2 * (p - 1) * (q - 1) * σ(m^2) < 3 * p * q * m^2
  let a := m.factorization 3
  let b := m.factorization p
  let c := m.factorization q
  have hm_eq : m = 3 ^ a * p ^ b * q ^ c := by
    have h := prod_primeFactors_pow hm.ne'
    rw [hpf_eq, Finset.prod_insert (by simp [hp_ne3.symm, hq_ne3.symm]),
      Finset.prod_pair (ne_of_lt hpq_lt)] at h
    simpa [mul_assoc] using h.symm
  have hm2_eq : m ^ 2 = 3 ^ (2 * a) * p ^ (2 * b) * q ^ (2 * c) := by
    rw [hm_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_comm a 2, mul_comm b 2, mul_comm c 2]
  have hsig_m2 : ArithmeticFunction.sigma 1 (m ^ 2) =
      ArithmeticFunction.sigma 1 (3 ^ (2 * a)) * ArithmeticFunction.sigma 1 (p ^ (2 * b)) *
        ArithmeticFunction.sigma 1 (q ^ (2 * c)) := by
    have c1 : Nat.Coprime (3 ^ (2 * a)) (p ^ (2 * b)) :=
      ((Nat.coprime_primes Nat.prime_three hp_prime).mpr hp_ne3.symm).pow _ _
    have c2 : Nat.Coprime (3 ^ (2 * a) * p ^ (2 * b)) (q ^ (2 * c)) :=
      (((Nat.coprime_primes Nat.prime_three hq_prime).mpr hq_ne3.symm).pow _ _).mul_left
        (((Nat.coprime_primes hp_prime hq_prime).mpr (ne_of_lt hpq_lt)).pow _ _)
    rw [hm2_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c1]
  have hbd : 2 * (p - 1) * (q - 1) * ArithmeticFunction.sigma 1 (m ^ 2) < 3 * p * q * m ^ 2 := by
    have h3l := sigma_prime_pow_lt Nat.prime_three (2 * a)
    have hpl := sigma_prime_pow_lt hp_prime (2 * b)
    have hql := sigma_prime_pow_lt hq_prime (2 * c)
    have hm12 := mul_lt_mul'' h3l hpl (Nat.zero_le _) (Nat.zero_le _)
    have hm123 := mul_lt_mul'' hm12 hql (Nat.zero_le _) (Nat.zero_le _)
    rw [hsig_m2, hm2_eq]
    calc 2 * (p - 1) * (q - 1) * (ArithmeticFunction.sigma 1 (3 ^ (2 * a)) *
            ArithmeticFunction.sigma 1 (p ^ (2 * b)) *
            ArithmeticFunction.sigma 1 (q ^ (2 * c)))
        = (((3 - 1) * ArithmeticFunction.sigma 1 (3 ^ (2 * a))) *
            ((p - 1) * ArithmeticFunction.sigma 1 (p ^ (2 * b)))) *
            ((q - 1) * ArithmeticFunction.sigma 1 (q ^ (2 * c))) := by ring
      _ < ((3 * 3 ^ (2 * a)) * (p * p ^ (2 * b))) * (q * q ^ (2 * c)) := hm123
      _ = 3 * p * q * (3 ^ (2 * a) * p ^ (2 * b) * q ^ (2 * c)) := by ring
  have hineq : 1024 * (p - 1) * (q - 1) < 771 * p * q := by
    have hpos_pq : 0 < 2 * (p - 1) * (q - 1) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
    have h1 := Nat.mul_lt_mul_of_pos_left h512 hpos_pq
    have h2 := Nat.mul_lt_mul_of_pos_left hbd (by norm_num : 0 < 257)
    have h3' : 1024 * (p - 1) * (q - 1) * m ^ 2 < 771 * p * q * m ^ 2 := by
      calc 1024 * (p - 1) * (q - 1) * m ^ 2
          = 2 * (p - 1) * (q - 1) * (512 * m ^ 2) := by ring
        _ < 2 * (p - 1) * (q - 1) * (257 * ArithmeticFunction.sigma 1 (m ^ 2)) := h1
        _ = 257 * (2 * (p - 1) * (q - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
        _ < 257 * (3 * p * q * m ^ 2) := h2
        _ = 771 * p * q * m ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right h3'
  have hp_eq5 : p = 5 := by
    by_contra hne
    have hp7 : 7 ≤ p := by have := Nat.odd_iff.mp hp_odd; omega
    have hq11 : 11 ≤ q := by
      have := Nat.odd_iff.mp hq_odd
      have hne9 : q ≠ 9 := fun h => by subst h; norm_num at hq_prime
      omega
    have hle : 771 * p * q ≤ 1024 * (p - 1) * (q - 1) := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
      nlinarith
    exact absurd hineq (not_lt.mpr hle)
  have hq_lt17 : q < 17 := by
    by_contra hge
    have hineq5 : 1024 * 4 * (q - 1) < 771 * 5 * q := by
      simpa [hp_eq5] using hineq
    omega
  have hq_cases : q = 7 ∨ q = 11 ∨ q = 13 := by
    have hmod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hne9 : q ≠ 9 := fun h => by subst h; norm_num at hq_prime
    have hne15 : q ≠ 15 := fun h => by subst h; norm_num at hq_prime
    have hq_ge7' : 7 ≤ q := hq_ge7
    omega
  -- Now eliminate h = 2^e + 1 ∣ 3^(2a) * 5^(2b) * q^(2c)
  let e := 2 ^ n - 1
  have he_ge7 : 7 ≤ e := by
    have h8 : 8 ≤ 2 ^ n := calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [e]; omega
  have he_mod4 : e % 4 = 3 := two_pow_mod_four_eq_three (by omega)
  have he_odd : Odd e := Nat.odd_iff.mpr (by omega)
  have hnot5_h : ¬ 5 ∣ 2 ^ e + 1 := not_five_dvd_two_pow_add_one he_mod4
  have hnot7_h : ¬ 7 ∣ 2 ^ e + 1 := not_seven_dvd_two_pow_add_one
  have hnot13_h : ¬ 13 ∣ 2 ^ e + 1 := not_thirteen_dvd_two_pow_add_one he_mod4
  rw [hm2_eq, hp_eq5] at hhalf
  have hcop5 : Nat.Coprime (2 ^ e + 1) (5 ^ (2 * b)) :=
    (((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr hnot5_h).symm).pow_right (2 * b)
  have h3q : (2 ^ e + 1) ∣ 3 ^ (2 * a) * q ^ (2 * c) :=
    hcop5.dvd_of_dvd_mul_left (by
      have : 3 ^ (2 * a) * 5 ^ (2 * b) * q ^ (2 * c) = 5 ^ (2 * b) * (3 ^ (2 * a) * q ^ (2 * c)) := by ring
      simpa [e, this] using hhalf)
  have h3_bound : ∀ u, 3 ^ u ∣ 2 ^ e + 1 → 3 ^ u ≤ 3 * e := fun u hu =>
    lte_pow_dvd_bound Nat.prime_three (by decide) (by norm_num) (by norm_num)
      (by omega) he_odd hu
  have h_pure_3 : (2 ^ e + 1) ∣ 3 ^ (2 * a) → False := by
    intro h3d
    have hpow := Nat.dvd_prime_pow Nat.prime_three |>.mp h3d
    obtain ⟨u, _, hu_eq⟩ := hpow
    have hle := h3_bound u (by rw [hu_eq])
    have hgt := two_pow_gt_three_mul he_ge7
    omega
  rcases hq_cases with rfl | rfl | rfl
  · have hcop7 : Nat.Coprime (2 ^ e + 1) (7 ^ (2 * c)) :=
      (((show Nat.Prime 7 by norm_num).coprime_iff_not_dvd.mpr hnot7_h).symm).pow_right (2 * c)
    exact h_pure_3 (hcop7.dvd_of_dvd_mul_right h3q)
  · by_cases h11 : 11 ∣ 2 ^ e + 1
    · have h5e : 5 ∣ e := five_dvd_of_eleven_dvd_two_pow_add_one he_odd h11
      obtain ⟨t, ht⟩ := h5e
      have ht_odd : Odd t := by rw [ht] at he_odd; exact (Nat.odd_mul.mp he_odd).2
      have he_ge15 : 15 ≤ e := by
        have ht_ge3 : 3 ≤ t := by
          have ht_pos : 0 < t := by omega
          have ht_ne1 : t ≠ 1 := by intro h1; subst h1; omega
          have ht_ne2 : t ≠ 2 := by intro h2; subst h2; exact absurd ht_odd (by decide)
          omega
        omega
      -- Factor 2^e + 1 = 3^u * 11^v
      let u := (2 ^ e + 1).factorization 3
      let v := (2 ^ e + 1).factorization 11
      have hheq : 2 ^ e + 1 = 3 ^ u * 11 ^ v := by
        have hpos_h : 2 ^ e + 1 ≠ 0 := by omega
        have hsub : (2 ^ e + 1).primeFactors ⊆ {3, 11} := by
          intro r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrd := (Nat.dvd_of_mem_primeFactors hr).trans h3q
          rcases hrp.dvd_mul.mp hrd with h1 | h2
          · have : r = 3 := (Nat.dvd_prime Nat.prime_three).mp (hrp.dvd_of_dvd_pow h1) |>.resolve_left hrp.ne_one
            simp [this]
          · have : r = 11 := (Nat.dvd_prime (by norm_num)).mp (hrp.dvd_of_dvd_pow h2) |>.resolve_left hrp.ne_one
            simp [this]
        have hprod := prod_primeFactors_pow hpos_h
        have hmul := Finset.prod_subset hsub (f := fun r => r ^ (2 ^ e + 1).factorization r) (by
          intro r _ hr_not
          have : (2 ^ e + 1).factorization r = 0 := by
            by_contra hne
            exact hr_not (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
          simp [this])
        rw [hprod, Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 11)] at hmul
        exact hmul
      have hu_le : 3 ^ u ≤ 3 * e := h3_bound u ⟨11 ^ v, hheq⟩
      have hv_le : 11 ^ v ≤ 11 * t := by
        have hdvd11 : 11 ^ v ∣ 32 ^ t + 1 := by
          have : 32 ^ t = 2 ^ e := by rw [ht, pow_mul]; norm_num
          rw [this]
          exact ⟨3 ^ u, by rw [hheq]; ring⟩
        exact lte_pow_dvd_bound (by norm_num) (by decide) (by norm_num) (by norm_num)
          (by omega) ht_odd hdvd11
      have hprod_le : 5 * (2 ^ e + 1) ≤ 33 * e ^ 2 := by
        have h1 : 2 ^ e + 1 ≤ (3 * e) * (11 * t) := by rw [hheq]; exact Nat.mul_le_mul hu_le hv_le
        calc 5 * (2 ^ e + 1) ≤ 5 * ((3 * e) * (11 * t)) := Nat.mul_le_mul_left 5 h1
          _ = 33 * e * (5 * t) := by ring
          _ = 33 * e ^ 2 := by rw [← ht]; ring
      have hgt := two_pow_gt_33_sq he_ge15
      omega
    · have hcop11 : Nat.Coprime (2 ^ e + 1) (11 ^ (2 * c)) :=
        (((show Nat.Prime 11 by norm_num).coprime_iff_not_dvd.mpr h11).symm).pow_right (2 * c)
      exact h_pure_3 (hcop11.dvd_of_dvd_mul_right h3q)
  · have hcop13 : Nat.Coprime (2 ^ e + 1) (13 ^ (2 * c)) :=
      (((show Nat.Prime 13 by norm_num).coprime_iff_not_dvd.mpr hnot13_h).symm).pow_right (2 * c)
    exact h_pure_3 (hcop13.dvd_of_dvd_mul_right h3q)

-- ============================================================================
-- Section 5: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Case `n = 2` (`F = 17`): no odd perfect number `N = 17 ^ k * m ^ 2` has `17` as its
special prime, with `9 ∣ m ^ 2`, `3 ∣ m`, `¬ 17 ∣ m`, `3 ≤ ω(m)`, and
`32 * m ^ 2 < 17 * σ(m ^ 2)`. -/
def H1 : Prop :=
  ∀ k m : ℕ, k % 4 = 1 → Odd m → 0 < m → ¬ 17 ∣ m → 9 ∣ m ^ 2 → 3 ∣ m →
    3 ≤ m.primeFactors.card →
    32 * m ^ 2 < 17 * ArithmeticFunction.sigma 1 (m ^ 2) →
    ArithmeticFunction.sigma 1 (17 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * 17 ^ k * m ^ 2

/-- Case `n ≥ 3` (`F = 2 ^ 2 ^ n + 1 ≥ 257`): no odd perfect number `N = F ^ k * m ^ 2`
has a Fermat prime `F ≥ 257` as its special prime, with the strengthened prime-count bound
`4 ≤ ω(m)`. -/
def H2 : Prop :=
  ∀ n k m : ℕ, 3 ≤ n → (2 ^ 2 ^ n + 1).Prime → k % 4 = 1 → Odd m → 0 < m →
    ¬ (2 ^ 2 ^ n + 1) ∣ m → (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2 → 3 ∣ m →
    4 ≤ m.primeFactors.card →
    2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2) →
    ArithmeticFunction.sigma 1 ((2 ^ 2 ^ n + 1) ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * (2 ^ 2 ^ n + 1) ^ k * m ^ 2

theorem main : H1 → H2 → OMA.R_mse_2960850_R1_H2_R1.H2 := by
  intro h1 h2 n k m hn2 hF hk hodd hm hnotF hhalf h3 hcard3 hab
  by_cases hn_eq2 : n = 2
  · subst hn_eq2
    norm_num at hnotF hhalf hab
    exact h1 k m hk hodd hm hnotF hhalf h3 hcard3 hab
  · have hn3 : 3 ≤ n := by omega
    have hcard4 : 4 ≤ m.primeFactors.card :=
      card_primeFactors_ge_four_large hn3 hodd hm hhalf h3 hcard3 hab
    exact h2 n k m hn3 hF hk hodd hm hnotF hhalf h3 hcard4 hab

end OMA.R_mse_2960850_R1_H2_R1_H2_R1
