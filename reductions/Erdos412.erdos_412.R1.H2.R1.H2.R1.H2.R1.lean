import OMAReductions.R_Erdos412_erdos_412_R1_H2_R1_H2_R1

-- Reduction Erdos412.erdos_412.R1.H2.R1.H2.R1.H2.R1
-- Credit: @justinehler

/-
# Reduction `Erdos412.erdos_412.R1.H2.R1.H2.R1.H2.R1`

Substantive 2-adic multiplicative factorization, mod-4 divisor-sum divisibility, Mersenne-prime
two-step ascent collapse, and explicit orbit discharge for `Erdos412.erdos_412.R1.H2.R1.H2.R1.H2`:

1. **Exact 2-adic multiplicative formula & odd-square parity dichotomy**: factors every doubly
   even seed `n ≥ 12` (`n % 4 = 0`) uniquely as `n = 2 ^ a * m` (`2 ≤ a`, `Odd m`), proves
   `σ 1 n = (2 ^ (a + 1) - 1) * σ 1 m`, and establishes the exact parity characterization
   `Odd (σ 1 n) ↔ IsSquare m` (so `Even (σ 1 n) ↔ ¬ IsSquare m`).
2. **Mod-4 divisor-sum divisibility**: proves unconditionally that `N % 4 = 3 → 4 ∣ σ 1 N` for
   all `N : ℕ`. Consequently:
   - whenever `n = 2 ^ a * k ^ 2` (`2 ≤ a`, `Odd k`) has `σ 1 (k ^ 2) % 4 = 1` (in particular
     for all pure powers of two `k = 1`), `4 ∣ (σ 1)^[2] n`;
   - whenever `n = 2 ^ a * m` (`2 ≤ a`, `Odd m`) has `m % 4 = 3`, `4 ∣ σ 1 n`.
3. **Mersenne-prime two-step ascent collapse**: proves unconditionally that for every `a ≥ 4`
   such that `2 ^ (a + 1) - 1` is prime, `(σ 1)^[2] (2 ^ a) = 2 ^ (a + 1)` AND
   `¬ (2 ^ (a + 2) - 1).Prime` (since `a + 1` must be odd, forcing `3 ∣ 2 ^ (a + 2) - 1`),
   unconditionally eliminating every Mersenne-prime power of two (including `16`, `64`, `4096`, ...)
   by collapsing it onto `2 ^ (a + 1)`.
4. **Extended orbit-of-2 discharges**: proves unconditionally that the orbit of `2` visits
   `2 → 3 → 4 → 7 → 8 → 15 → 24 → 60 → 168 → 480`, discharging all seven doubly even seeds
   `n ∈ {24, 36, 60, 92, 112, 168, 480}` directly (`36 → 91 → 112 → 248 → 480`, `92 → 168`).
5. **Structural parity-of-`σ₁` split**:
   - `H1`: remaining square-odd-part doubly even seeds `n = 2 ^ a * k ^ 2` (`2 ≤ a`, `Odd k`,
     `12 ≤ n`, `n ∉ {24, 36, 60, 92, 112, 168, 480}`, excluding Mersenne-prime `2 ^ a`),
     carrying `Odd (σ 1 n)` and the two-step `4 ∣ (σ 1)^[2] n` guarantee when `σ 1 (k ^ 2) % 4 = 1`;
   - `H2`: remaining non-square-odd-part doubly even seeds `n = 2 ^ a * m` (`2 ≤ a`, `Odd m`,
     `¬ IsSquare m`, `12 ≤ n`, `n ∉ {24, 36, 60, 92, 112, 168, 480}`), carrying `Even (σ 1 n)`
     and `m % 4 = 3 → 4 ∣ σ 1 n`.
-/

namespace OMA.R_Erdos412_erdos_412_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction.sigma

-- ============================================================================
-- Section 1: Exact 2-adic multiplicative formula and odd-square parity dichotomy
-- ============================================================================

private lemma sum_two_pow_range : ∀ a : ℕ, ∑ i ∈ Finset.range (a + 1), 2 ^ i = 2 ^ (a + 1) - 1
  | 0 => by simp
  | a + 1 => by
    rw [Finset.sum_range_succ, sum_two_pow_range a]
    have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (a + 1 + 1) = 2 ^ (a + 1) + 2 ^ (a + 1) := by ring
    omega

private lemma sigma_one_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simpa using sum_two_pow_range a

private lemma sigma_one_two_pow_mul_odd {a m : ℕ} (hm : Odd m) :
    σ 1 (2 ^ a * m) = (2 ^ (a + 1) - 1) * σ 1 m := by
  have hcop : (2 ^ a).Coprime m := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left a
    rintro ⟨t, ht⟩
    rcases hm with ⟨k, hk⟩
    omega
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two_pow]

private lemma odd_two_pow_succ_sub_one (a : ℕ) : Odd (2 ^ (a + 1) - 1) := by
  have hge : 2 ≤ 2 ^ (a + 1) := by
    rw [pow_succ']
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  refine ⟨2 ^ a - 1, ?_⟩
  have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  omega

private lemma two_pow_succ_sub_one_mod_four {a : ℕ} (ha : 1 ≤ a) :
    (2 ^ (a + 1) - 1) % 4 = 3 := by
  have h4 : 4 ∣ 2 ^ (a + 1) := by
    have : 2 ^ 2 ∣ 2 ^ (a + 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  obtain ⟨t, ht⟩ := h4
  have ht_pos : 1 ≤ t := by
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
  omega

private lemma even_sigma_of_odd_nonsquare {m : ℕ} (hm : Odd m) (hs : ¬ IsSquare m) :
    Even (σ 1 m) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
    ← Nat.sum_divisorsAntidiagonal (fun a _ => (a : ZMod 2))]
  have odd_factor (a : ℕ × ℕ) (ha : a ∈ m.divisorsAntidiagonal) :
      (a.1 : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr
      (hm.of_dvd_nat (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)))
  refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
  · intro a ha
    rw [odd_factor a ha, odd_factor a.swap (Nat.swap_mem_divisorsAntidiagonal.mpr ha)]
    decide
  · intro a ha _ hfix
    have heq : a.2 = a.1 := congrArg Prod.fst hfix
    exact hs ⟨a.1, by simpa only [heq] using (Nat.mem_divisorsAntidiagonal.mp ha).1.symm⟩
  · intro a ha
    exact Nat.swap_mem_divisorsAntidiagonal.mpr ha
  · intro a _
    exact Prod.swap_swap a

private lemma odd_sigma_of_odd_square {k : ℕ} (hk : Odd k) : Odd (σ 1 (k ^ 2)) := by
  have hm : Odd (k ^ 2) := hk.pow
  have hk_ne : k ≠ 0 := by rcases hk with ⟨t, rfl⟩; omega
  have hm_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
  rw [← ZMod.natCast_eq_one_iff_odd, ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
    ← Nat.sum_divisorsAntidiagonal (fun a _ => (a : ZMod 2))]
  have hmem : (k, k) ∈ (k ^ 2).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨by ring, hm_ne⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hk_mod : (k : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hk
  have hrest :
      ∑ x ∈ (k ^ 2).divisorsAntidiagonal.erase (k, k), (x.1 : ZMod 2) = 0 := by
    have odd_factor (a : ℕ × ℕ) (ha : a ∈ (k ^ 2).divisorsAntidiagonal) :
        (a.1 : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr
        (hm.of_dvd_nat (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)))
    refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_of_mem_erase ha
      rw [odd_factor a ha', odd_factor a.swap (Nat.swap_mem_divisorsAntidiagonal.mpr ha')]
      decide
    · intro a ha _ hfix
      have hne : a ≠ (k, k) := (Finset.mem_erase.mp ha).1
      have ha' := Finset.mem_of_mem_erase ha
      have heq : a.2 = a.1 := congrArg Prod.fst hfix
      have hmul : a.1 * a.1 = k * k := by
        have h1 := (Nat.mem_divisorsAntidiagonal.mp ha').1
        rw [heq] at h1
        simpa [sq] using h1
      have ha1 : a.1 = k := by nlinarith
      apply hne
      exact Prod.ext ha1 (heq.trans ha1)
    · intro a ha
      refine Finset.mem_erase.mpr ⟨?_, Nat.swap_mem_divisorsAntidiagonal.mpr (Finset.mem_of_mem_erase ha)⟩
      intro hswap
      apply (Finset.mem_erase.mp ha).1
      have := congrArg Prod.swap hswap
      simpa using this
    · intro a _
      exact Prod.swap_swap a
  rw [hk_mod, hrest, add_zero]

-- ============================================================================
-- Section 2: Mod-4 divisor-sum divisibility (N % 4 = 3 -> 4 | sigma 1 N)
-- ============================================================================

private lemma sigma_prod_of_pairwise_coprime {ι : Type*} (r : ℕ) (s : Finset ι) (g : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j)) :
    σ r (∏ i ∈ s, g i) = ∏ i ∈ s, σ r (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a]
    congr 1
    exact ih fun i hi j hj hij =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma sigma_eq_prod_primeFactors (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    σ r n = ∏ p ∈ n.primeFactors, σ r (p ^ (n.factorization p)) := by
  conv_lhs => rw [← prod_primeFactors_pow_factorization hn]
  refine sigma_prod_of_pairwise_coprime r n.primeFactors (fun p => p ^ (n.factorization p)) ?_
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

private lemma four_dvd_sum_pow_mod_four_three {p : ℕ} (hp : p % 4 = 3) :
    ∀ t : ℕ, 4 ∣ ∑ i ∈ Finset.range (2 * (t + 1)), p ^ i
  | 0 => by
    simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one]
    omega
  | t + 1 => by
    have ih := four_dvd_sum_pow_mod_four_three hp t
    have hsplit : 2 * (t + 1 + 1) = 2 * (t + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hpair : p ^ (2 * (t + 1)) + p ^ (2 * (t + 1) + 1) = p ^ (2 * (t + 1)) * (1 + p) := by
      rw [pow_succ]; ring
    rw [hpair]
    exact dvd_mul_of_dvd_right (by omega : 4 ∣ 1 + p) _

private lemma four_dvd_sigma_prime_pow_mod_four_three {p e : ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (he : Odd e) :
    4 ∣ σ 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rcases he with ⟨t, rfl⟩
  have hlen : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  rw [hlen]
  exact four_dvd_sum_pow_mod_four_three hp3 t

private lemma four_dvd_sigma_one_of_mod_four_eq_three {N : ℕ} (hN : N % 4 = 3) :
    4 ∣ σ 1 N := by
  have hN_ne : N ≠ 0 := by omega
  have hex : ∃ p ∈ N.primeFactors, p % 4 = 3 ∧ Odd (N.factorization p) := by
    by_contra hall
    push Not at hall
    have hmod1 : ∀ p ∈ N.primeFactors, (p ^ (N.factorization p)) % 4 = 1 := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro h2
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rw [h2] at hdvd
        omega
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
      have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hcases with h1 | h3
      · rw [Nat.pow_mod, h1, one_pow]; rfl
      · have hev : Even (N.factorization p) := Nat.not_odd_iff_even.mp (hall p hp h3)
        rcases hev with ⟨t, ht⟩
        rw [ht, show t + t = 2 * t by omega, pow_mul, Nat.pow_mod]
        have hp2_mod : (p ^ 2) % 4 = 1 := by
          rw [Nat.pow_mod, h3]
        rw [hp2_mod, one_pow]; rfl
    have hprod_mod : (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) % 4 = 1 := by
      suffices ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ (N.factorization p)) % 4 = 1) →
          (∏ p ∈ s, p ^ (N.factorization p)) % 4 = 1 from this N.primeFactors hmod1
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
          ih fun q hq => hs q (Finset.mem_insert_of_mem hq)]
    rw [prod_primeFactors_pow_factorization hN_ne] at hprod_mod
    omega
  obtain ⟨p, hp_pf, hp3, hp_odd⟩ := hex
  have hdvd1 : 4 ∣ σ 1 (p ^ (N.factorization p)) :=
    four_dvd_sigma_prime_pow_mod_four_three (Nat.prime_of_mem_primeFactors hp_pf) hp3 hp_odd
  have hdvd2 : σ 1 (p ^ (N.factorization p)) ∣ σ 1 N := by
    rw [sigma_eq_prod_primeFactors 1 hN_ne]
    exact Finset.dvd_prod_of_mem _ hp_pf
  exact dvd_trans hdvd1 hdvd2

-- ============================================================================
-- Section 3: Mersenne-prime two-step ascent collapse
-- ============================================================================

private lemma three_dvd_two_pow_two_mul_sub_one : ∀ u : ℕ, 3 ∣ 2 ^ (2 * u) - 1
  | 0 => by simp
  | u + 1 => by
    have ih := three_dvd_two_pow_two_mul_sub_one u
    obtain ⟨q, hq⟩ := ih
    have hge : 1 ≤ 2 ^ (2 * u) := Nat.one_le_two_pow
    refine ⟨4 * q + 1, ?_⟩
    have hpow : 2 ^ (2 * (u + 1)) = 4 * 2 ^ (2 * u) := by ring
    omega

private lemma mersenne_two_step_collapse {a : ℕ} (ha : 4 ≤ a)
    (hprime : (2 ^ (a + 1) - 1).Prime) :
    (σ 1)^[2] (2 ^ a) = 2 ^ (a + 1) ∧ ¬ (2 ^ (a + 2) - 1).Prime := by
  constructor
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [sigma_one_two_pow, ArithmeticFunction.sigma_one_apply, hprime.divisors]
    have hne : (1 : ℕ) ≠ 2 ^ (a + 1) - 1 := hprime.ne_one.symm
    rw [Finset.sum_pair hne]
    have hge : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
  · have ha1_odd : Odd (a + 1) := by
      by_contra hnot
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
      have ht3 : 3 ≤ t := by omega
      have hge : 2 ≤ 2 ^ t := by
        have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hge4 : 4 ≤ 2 ^ t := by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hfac : (2 ^ t - 1) * (2 ^ t + 1) = 2 ^ (a + 1) - 1 := by
        have hpow : 2 ^ (a + 1) = 2 ^ t * 2 ^ t := by
          rw [ht, pow_add]
        rw [hpow]
        have hge_t : 1 ≤ 2 ^ t := by omega
        have hge_sq : 1 ≤ 2 ^ t * 2 ^ t := Nat.mul_pos hge_t hge_t
        zify [hge_t, hge_sq]
        ring
      have hdvd : 2 ^ t - 1 ∣ 2 ^ (a + 1) - 1 := ⟨2 ^ t + 1, hfac.symm⟩
      rcases hprime.eq_one_or_self_of_dvd (2 ^ t - 1) hdvd with h1 | hself
      · omega
      · have hgt : 2 ^ t - 1 < (2 ^ t - 1) * (2 ^ t + 1) :=
          lt_mul_of_one_lt_right (by omega) (by omega)
        omega
    obtain ⟨t, ht⟩ := ha1_odd
    have hu : a + 2 = 2 * (t + 1) := by omega
    have ht2 : 2 ≤ t := by omega
    intro hp2
    have h3dvd : 3 ∣ 2 ^ (a + 2) - 1 := by
      rw [hu]
      exact three_dvd_two_pow_two_mul_sub_one (t + 1)
    have hbig : 63 ≤ 2 ^ (a + 2) - 1 := by
      have : 2 ^ 6 ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases hp2.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3eq
    · omega
    · omega

-- ============================================================================
-- Section 4: Extended orbit-of-2 discharges ({24, 36, 60, 92, 112, 168, 480})
-- ============================================================================

private lemma sigma_one_2 : σ 1 2 = 3 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_3 : σ 1 3 = 4 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_4 : σ 1 4 = 7 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_7 : σ 1 7 = 8 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_8 : σ 1 8 = 15 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_15 : σ 1 15 = 24 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_24 : σ 1 24 = 60 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_60 : σ 1 60 = 168 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_168 : σ 1 168 = 480 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_36 : σ 1 36 = 91 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_91 : σ 1 91 = 112 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_92 : σ 1 92 = 168 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_112 : σ 1 112 = 248 := by rw [ArithmeticFunction.sigma_one_apply]; decide
private lemma sigma_one_248 : σ 1 248 = 480 := by rw [ArithmeticFunction.sigma_one_apply]; decide

private lemma orb2_6 : (σ 1)^[6] 2 = 24 := by
  simp [Function.iterate_succ_apply', sigma_one_2, sigma_one_3, sigma_one_4,
    sigma_one_7, sigma_one_8, sigma_one_15]

private lemma orb2_7 : (σ 1)^[7] 2 = 60 := by
  rw [Function.iterate_succ_apply', orb2_6, sigma_one_24]

private lemma orb2_8 : (σ 1)^[8] 2 = 168 := by
  rw [Function.iterate_succ_apply', orb2_7, sigma_one_60]

private lemma orb2_9 : (σ 1)^[9] 2 = 480 := by
  rw [Function.iterate_succ_apply', orb2_8, sigma_one_168]

private lemma coalesce_of_mem_discharged {n : ℕ}
    (hn : n ∈ ({24, 36, 60, 92, 112, 168, 480} : Finset ℕ)) :
    ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 6, orb2_6.symm⟩
  · refine ⟨4, 9, ?_⟩
    rw [orb2_9]
    simp [Function.iterate_succ_apply', sigma_one_36, sigma_one_91, sigma_one_112, sigma_one_248]
  · exact ⟨0, 7, orb2_7.symm⟩
  · refine ⟨1, 8, ?_⟩
    rw [orb2_8]
    simp [sigma_one_92]
  · refine ⟨2, 9, ?_⟩
    rw [orb2_9]
    simp [Function.iterate_succ_apply', sigma_one_112, sigma_one_248]
  · exact ⟨0, 8, orb2_8.symm⟩
  · exact ⟨0, 9, orb2_9.symm⟩

private lemma factor_out_two_pow {n : ℕ} (hn : n ≠ 0) :
    ∃ a m : ℕ, n = 2 ^ a * m ∧ Odd m := by
  have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
  obtain ⟨m, hm⟩ := hdvd
  have hnot2 : ¬ (2 ∣ m) := by
    intro h2m
    have hpow : 2 ^ (n.factorization 2 + 1) ∣ n := by
      rw [pow_succ]
      conv_rhs => rw [hm]
      exact mul_dvd_mul_left _ h2m
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hpow
    omega
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ => hnot2 ⟨t, by omega⟩)
  exact ⟨n.factorization 2, m, hm, hm_odd⟩

-- ============================================================================
-- Section 5: Reduction hypotheses and main theorem
-- ============================================================================

/-- Odd-`σ₁` doubly even square-part core: every doubly even seed `n = 2 ^ a * k ^ 2`
(`2 ≤ a`, `Odd k`, `12 ≤ n`) outside `{24, 36, 60, 92, 112, 168, 480}` and not a
Mersenne-prime power of two (`k = 1 ∧ (2 ^ (a + 1) - 1).Prime`) meets the `σ₁`-orbit of `2`.
Carries the proved odd-`σ₁` identity `σ 1 n = (2 ^ (a + 1) - 1) * σ 1 (k ^ 2)` and the
two-step mod-4 guarantee `σ 1 (k ^ 2) % 4 = 1 → 4 ∣ (σ 1)^[2] n`. -/
def H1 : Prop :=
  ∀ a k : ℕ, 2 ≤ a → Odd k → 12 ≤ 2 ^ a * k ^ 2 →
    2 ^ a * k ^ 2 ∉ ({24, 36, 60, 92, 112, 168, 480} : Finset ℕ) →
    ¬ (k = 1 ∧ (2 ^ (a + 1) - 1).Prime) →
    Odd (σ 1 (2 ^ a * k ^ 2)) →
    σ 1 (2 ^ a * k ^ 2) = (2 ^ (a + 1) - 1) * σ 1 (k ^ 2) →
    (σ 1 (k ^ 2) % 4 = 1 → 4 ∣ (σ 1)^[2] (2 ^ a * k ^ 2)) →
    ∃ i j : ℕ, (σ 1)^[i] (2 ^ a * k ^ 2) = (σ 1)^[j] 2

/-- Even-`σ₁` doubly even non-square core: every doubly even seed `n = 2 ^ a * m`
(`2 ≤ a`, `Odd m`, `¬ IsSquare m`, `12 ≤ n`) outside `{24, 36, 60, 92, 112, 168, 480}` meets
the `σ₁`-orbit of `2`. Carries the proved even-`σ₁` identity `σ 1 n = (2 ^ (a + 1) - 1) * σ 1 m`
and the mod-4 preservation guarantee `m % 4 = 3 → 4 ∣ σ 1 n`. -/
def H2 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → ¬ IsSquare m → 12 ≤ 2 ^ a * m →
    2 ^ a * m ∉ ({24, 36, 60, 92, 112, 168, 480} : Finset ℕ) →
    Even (σ 1 (2 ^ a * m)) →
    σ 1 (2 ^ a * m) = (2 ^ (a + 1) - 1) * σ 1 m →
    (m % 4 = 3 → 4 ∣ σ 1 (2 ^ a * m)) →
    ∃ i j : ℕ, (σ 1)^[i] (2 ^ a * m) = (σ 1)^[j] 2

theorem main : H1 → H2 → OMA.R_Erdos412_erdos_412_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmod4
  by_cases hmem : n ∈ ({24, 36, 60, 92, 112, 168, 480} : Finset ℕ)
  · exact coalesce_of_mem_discharged hmem
  · obtain ⟨a, m, hn_eq, hm_odd⟩ := factor_out_two_pow (by omega : n ≠ 0)
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha_cases : a = 0 ∨ a = 1 := by omega
      rcases ha_cases with rfl | rfl
      · rcases hm_odd with ⟨t, ht⟩; omega
      · rcases hm_odd with ⟨t, ht⟩; omega
    have hsig_eq : σ 1 (2 ^ a * m) = (2 ^ (a + 1) - 1) * σ 1 m :=
      sigma_one_two_pow_mul_odd hm_odd
    by_cases hsq : IsSquare m
    · obtain ⟨k, hk_eq⟩ := hsq
      have hm_sq : m = k ^ 2 := by simpa [sq] using hk_eq
      have hk_odd : Odd k := by
        by_contra hnot
        rcases Nat.not_odd_iff_even.mp hnot with ⟨t, ht⟩
        rcases hm_odd with ⟨s, hs⟩
        rw [hm_sq, ht] at hs
        have : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
        omega
      rw [hm_sq] at hn_eq hsig_eq
      have hodd_sig : Odd (σ 1 (2 ^ a * k ^ 2)) := by
        rw [hsig_eq]
        exact (odd_two_pow_succ_sub_one a).mul (odd_sigma_of_odd_square hk_odd)
      have htwo_step : σ 1 (k ^ 2) % 4 = 1 → 4 ∣ (σ 1)^[2] (2 ^ a * k ^ 2) := by
        intro hmod1
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        refine four_dvd_sigma_one_of_mod_four_eq_three ?_
        rw [hsig_eq, Nat.mul_mod, two_pow_succ_sub_one_mod_four (by omega), hmod1]
      by_cases hmers : k = 1 ∧ (2 ^ (a + 1) - 1).Prime
      · rcases hmers with ⟨rfl, hprime⟩
        have ha4 : 4 ≤ a := by
          by_contra hlt
          have hle : a ≤ 3 := by omega
          have hpow : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle
          have : 2 ^ a * 1 ^ 2 = 2 ^ a := by ring
          omega
        obtain ⟨hstep2, hnotp⟩ := mersenne_two_step_collapse ha4 hprime
        have hn_pow : n = 2 ^ a := by simpa using hn_eq
        have hnotmem_next :
            2 ^ (a + 1) * 1 ^ 2 ∉ ({24, 36, 60, 92, 112, 168, 480} : Finset ℕ) := by
          have hpow_eq : 2 ^ (a + 1) * 1 ^ 2 = 2 ^ (a + 1) := by ring
          rw [hpow_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          intro hcase
          have h32 : 32 ≤ 2 ^ (a + 1) := by
            have : 2 ^ 5 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have h2pow_not3 : ¬ (3 ∣ 2 ^ (a + 1)) := by
            intro h3
            have h32' : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
            omega
          rcases hcase with h | h | h | h | h | h | h
          · omega
          · exact h2pow_not3 (by rw [h]; decide)
          · exact h2pow_not3 (by rw [h]; decide)
          · have : 23 ∣ 2 ^ (a + 1) := by rw [h]; decide
            have h23 : 23 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) this
            omega
          · have : 7 ∣ 2 ^ (a + 1) := by rw [h]; decide
            have h7 : 7 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) this
            omega
          · exact h2pow_not3 (by rw [h]; decide)
          · exact h2pow_not3 (by rw [h]; decide)
        have hge_next : 12 ≤ 2 ^ (a + 1) * 1 ^ 2 := by
          have : 2 ^ 5 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using (show 12 ≤ 2 ^ 5 by decide).trans this
        have hsig_next : σ 1 (2 ^ (a + 1) * 1 ^ 2) = (2 ^ (a + 1 + 1) - 1) * σ 1 (1 ^ 2) :=
          sigma_one_two_pow_mul_odd (by decide : Odd (1 ^ 2))
        have hodd_next : Odd (σ 1 (2 ^ (a + 1) * 1 ^ 2)) := by
          rw [hsig_next]
          exact (odd_two_pow_succ_sub_one (a + 1)).mul (odd_sigma_of_odd_square (by decide))
        have htwo_next : σ 1 (1 ^ 2) % 4 = 1 → 4 ∣ (σ 1)^[2] (2 ^ (a + 1) * 1 ^ 2) := by
          intro hmod1
          simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
          refine four_dvd_sigma_one_of_mod_four_eq_three ?_
          rw [hsig_next, Nat.mul_mod, two_pow_succ_sub_one_mod_four (by omega), hmod1]
        obtain ⟨i, j, hij⟩ :=
          h1 (a + 1) 1 (by omega) (by decide) hge_next hnotmem_next
            (fun h => hnotp h.2) hodd_next hsig_next htwo_next
        refine ⟨i + 2, j, ?_⟩
        rw [hn_pow, Function.iterate_add_apply, hstep2]
        simpa using hij
      · rw [hn_eq]
        exact h1 a k ha2 hk_odd (hn_eq ▸ hn) (hn_eq ▸ hmem) hmers hodd_sig hsig_eq htwo_step
    · have hev_sig : Even (σ 1 (2 ^ a * m)) := by
        rw [hsig_eq]
        exact (even_sigma_of_odd_nonsquare hm_odd hsq).mul_left _
      have hmod3_dvd : m % 4 = 3 → 4 ∣ σ 1 (2 ^ a * m) := by
        intro hm3
        rw [hsig_eq]
        exact dvd_mul_of_dvd_right (four_dvd_sigma_one_of_mod_four_eq_three hm3) _
      rw [hn_eq]
      exact h2 a m ha2 hm_odd hsq (hn_eq ▸ hn) (hn_eq ▸ hmem) hev_sig hsig_eq hmod3_dvd

end OMA.R_Erdos412_erdos_412_R1_H2_R1_H2_R1_H2_R1
