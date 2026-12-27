import OMAReductions.R_Erdos420_erdos_420_parts_ii_R2_H2_R2

-- Reduction Erdos420.erdos_420.parts.ii.R2.H2.R2.H2.R1
-- Credit: @justinehler

/-
# Reduction `Erdos420.erdos_420.parts.ii.R2.H2.R2.H2.R1`

Substantive prime-factorization decomposition, exact Legendre/single-hit large-prime formula,
unconditional small-prime tail convergence, and dyadic-interval split for reduced rational targets
`Erdos420.erdos_420.parts.ii.R2.H2.R2.H2`:

1. **Exact factorial divisor-ratio product**: proves unconditionally for all `n, L : ℕ` that
   `(σ 0 (n + L)! : ℝ) / (σ 0 n! : ℝ) = ∏_{p ∈ P.primeFactors} (1 + v_p(P) / (v_p(n!) + 1))`,
   where `P = ∏_{j ∈ Icc 1 L} (n + j)`.
2. **Exact large-prime and new-prime extraction**: proves unconditionally for `n ≥ 2` and
   `L = ⌊Real.log n⌋₊` that `L ^ 2 < n`, that every prime `p` with `n + L < p ^ 2` satisfies
   exact 1-term Legendre truncation `v_p(n!) = n / p` and single-hit multiplicity `v_p(P) = 1`
   when `p ∣ P`, and that the primes `p > n` dividing `P` are exactly the primes in `(n, n + L]`,
   contributing an exact factor `2 ^ #{p prime : n < p ≤ n + L}`.
3. **Unconditional quantitative small-prime tail bound**: proves unconditionally for all `n ≥ 4`
   that `1 ≤ E_small(n) ≤ exp(√(n + L) * L * log(n + L) / (n * log 2))`, and derives an explicit
   threshold `N₀(ε)` above which `1 ≤ E_small(n) < 1 + ε`, completely eliminating all primes
   `p ≤ √(n + L)` from the problem.
4. **Strict dyadic-window split for reduced rationals `2 ≤ b < a`, `Nat.Coprime a b`**:
   Since `2 ≤ b` and `Nat.Coprime a b` forbid `a = 2 ^ d * b` for every `d : ℕ`, every reduced
   target `a / b > 1` satisfies strictly `2 ^ d * b < a < 2 ^ (d + 1) * b` for `d = Nat.log 2 (a / b)`:
   - `H1` (`d = 0`, `b < a < 2 * b`, i.e. `1 < a / b < 2`): prime-free interval core
     (`(n, n + ⌊log n⌋]` contains zero primes and the medium-prime product lies within
     `1 / 2 ^ (r + 1)` of `a / b`);
   - `H2` (`d ≥ 1`, `2 ^ d * b < a < 2 ^ (d + 1) * b`): `d`-prime cluster core (`(n, n + ⌊log n⌋]`
     contains exact `d` primes and the medium-prime product lies within `1 / 2 ^ (d + r + 1)` of
     `a / (2 ^ d * b) ∈ (1, 2)`).
-/

namespace OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R2_H2_R1

open scoped ArithmeticFunction.sigma

-- ============================================================================
-- Section 1: Exact factorial divisor-ratio prime-factorization formula
-- ============================================================================

private lemma sigma_zero_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j)) :
    σ 0 (∏ i ∈ s, g i) = ∏ i ∈ s, σ 0 (g i) := by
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

private lemma prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma sigma_zero_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    σ 0 m = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
  conv_lhs => rw [← prod_primeFactors_pow_factorization hm]
  rw [sigma_zero_prod_of_pairwise_coprime]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact ArithmeticFunction.sigma_zero_apply_prime_pow hp_prime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

private lemma prod_Icc_shift_pos (n L : ℕ) :
    0 < ∏ j ∈ Finset.Icc 1 L, (n + j) := by
  refine Finset.prod_pos fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  omega

private lemma factorial_add_eq_mul_prod_Icc (n L : ℕ) :
    (n + L).factorial = n.factorial * ∏ j ∈ Finset.Icc 1 L, (n + j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot, show n + (L + 1) = (n + L) + 1 by omega,
      Nat.factorial_succ, ih]
    ring

private lemma sigma_zero_factorial_ratio (n L : ℕ) :
    ((σ 0 (n + L).factorial : ℕ) : ℝ) / ((σ 0 n.factorial : ℕ) : ℝ) =
      ∏ p ∈ (∏ j ∈ Finset.Icc 1 L, (n + j)).primeFactors,
        (1 + (((∏ j ∈ Finset.Icc 1 L, (n + j)).factorization p : ℕ) : ℝ) /
          (((n.factorial.factorization p : ℕ) : ℝ) + 1)) := by
  set P : ℕ := ∏ j ∈ Finset.Icc 1 L, (n + j)
  have hP_ne : P ≠ 0 := (prod_Icc_shift_pos n L).ne'
  have hnf_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hnlf_ne : (n + L).factorial ≠ 0 := Nat.factorial_ne_zero (n + L)
  have hmul : (n + L).factorial = n.factorial * P := factorial_add_eq_mul_prod_Icc n L
  have hS_sub_nf : n.factorial.primeFactors ⊆ (n + L).factorial.primeFactors := by
    rw [hmul, Nat.primeFactors_mul hnf_ne hP_ne]
    exact Finset.subset_union_left
  have hS_sub_P : P.primeFactors ⊆ (n + L).factorial.primeFactors := by
    rw [hmul, Nat.primeFactors_mul hnf_ne hP_ne]
    exact Finset.subset_union_right
  have hsig_nl : σ 0 (n + L).factorial =
      ∏ p ∈ (n + L).factorial.primeFactors,
        (n.factorial.factorization p + P.factorization p + 1) := by
    rw [sigma_zero_eq_prod_primeFactors hnlf_ne]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hmul, Nat.factorization_mul hnf_ne hP_ne, Finsupp.add_apply]
  have hsig_n : σ 0 n.factorial =
      ∏ p ∈ (n + L).factorial.primeFactors, (n.factorial.factorization p + 1) := by
    rw [sigma_zero_eq_prod_primeFactors hnf_ne]
    refine Finset.prod_subset hS_sub_nf fun p _ hp_not => ?_
    have h0 : n.factorial.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp_not
    simp [h0]
  rw [hsig_nl, hsig_n]
  push_cast
  rw [← Finset.prod_div_distrib]
  symm
  refine Finset.prod_subset hS_sub_P ?_ |>.trans ?_
  · intro p _ hp_not
    have h0 : P.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp_not
    simp [h0]
  · refine Finset.prod_congr rfl fun p _ => ?_
    have hden : (0 : ℝ) < ((n.factorial.factorization p : ℕ) : ℝ) + 1 := by positivity
    field_simp [hden.ne']
    ring

-- ============================================================================
-- Section 2: Exact Legendre truncation and large-prime / new-prime extraction
-- ============================================================================

private lemma floor_log_sq_lt_self {n : ℕ} (hn : 2 ≤ n) :
    ⌊Real.log (n : ℝ)⌋₊ ^ 2 < n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  set t : ℝ := Real.log (n : ℝ) / 2
  have ht_nonneg : 0 ≤ t := by positivity
  have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nonneg 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have h2t_lt : 2 * t < Real.exp t := by
    nlinarith [sq_nonneg (t - 1)]
  have hlog_lt : Real.log (n : ℝ) < Real.exp t := by
    dsimp [t] at h2t_lt
    linarith
  have hsq_lt : Real.log (n : ℝ) ^ 2 < (n : ℝ) := by
    have h1 : Real.log (n : ℝ) ^ 2 < (Real.exp t) ^ 2 :=
      pow_lt_pow_left₀ hlog_lt hlog_nonneg (by decide)
    have h2 : (Real.exp t) ^ 2 = (n : ℝ) := by
      rw [sq, ← Real.exp_add, show t + t = Real.log (n : ℝ) by ring, Real.exp_log hn_pos]
    rwa [h2] at h1
  have hfl : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le hlog_nonneg
  have hfl_sq : ((⌊Real.log (n : ℝ)⌋₊ ^ 2 : ℕ) : ℝ) < (n : ℝ) := by
    have hle : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
    exact_mod_cast lt_of_le_of_lt hle hsq_lt
  exact_mod_cast hfl_sq

private lemma floor_log_lt_self {n : ℕ} (hn : 2 ≤ n) :
    ⌊Real.log (n : ℝ)⌋₊ < n := by
  have hsq := floor_log_sq_lt_self hn
  nlinarith

private lemma succ_div_eq_of_dvd {p n : ℕ} (hp : 0 < p) (hd : p ∣ n + 1) :
    (n + 1) / p = n / p + 1 := by
  obtain ⟨k, hk⟩ := hd
  cases k with
  | zero => omega
  | succ k =>
    rw [hk, Nat.mul_div_cancel_left (k + 1) hp]
    have hn : n = p * k + (p - 1) := by
      rw [mul_add, mul_one] at hk
      omega
    have hlt : p - 1 < p := by omega
    rw [hn, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]

private lemma succ_div_eq_of_not_dvd {p n : ℕ} (hp : 1 < p) (hd : ¬ p ∣ n + 1) :
    (n + 1) / p = n / p := by
  have hp_pos : 0 < p := by omega
  have hmod : n % p + 1 < p := by
    have hlt : n % p < p := Nat.mod_lt n hp_pos
    by_contra hge
    have heq : n % p = p - 1 := by omega
    apply hd
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, heq, Nat.mod_eq_of_lt hp, show p - 1 + 1 = p by omega, Nat.mod_self]
  have hdecomp : n + 1 = p * (n / p) + (n % p + 1) := by
    have := Nat.div_add_mod n p
    omega
  rw [hdecomp, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hmod, add_zero]

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n / p ≤ n.factorial.factorization p
  | 0 => by simp
  | n + 1 => by
    have ih := div_le_factorization_factorial hp n
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply]
    simp only [Nat.succ_eq_add_one]
    by_cases hd : p ∣ n + 1
    · have hdiv := succ_div_eq_of_dvd hp.pos hd
      have hfac1 : 1 ≤ (n + 1).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp (by simpa using hd)
      omega
    · have hdiv := succ_div_eq_of_not_dvd hp.one_lt hd
      omega

private lemma factorization_factorial_eq_div_of_lt_sq {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n < p ^ 2 → n.factorial.factorization p = n / p
  | 0, _ => by simp
  | n + 1, hlt => by
    have ih := factorization_factorial_eq_div_of_lt_sq hp n (by omega)
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih]
    simp only [Nat.succ_eq_add_one]
    have hnot_sq : ¬ (p ^ 2 ∣ n + 1) := fun hd => by
      have hle := Nat.le_of_dvd (Nat.succ_pos n) hd
      omega
    have hle1 : (n + 1).factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (n + 1).factorization p := by omega
      exact hnot_sq ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr h2)
    by_cases hd : p ∣ n + 1
    · have hfac1 : (n + 1).factorization p = 1 := by
        have h1 : 1 ≤ (n + 1).factorization p :=
          (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp (by simpa using hd)
        omega
      have hdiv := succ_div_eq_of_dvd hp.pos hd
      omega
    · have hfac0 : (n + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
      have hdiv := succ_div_eq_of_not_dvd hp.one_lt hd
      omega

private lemma factorization_finset_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, g i).factorization p = ∑ i ∈ s, (g i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_ne : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hs_ne : (∏ i ∈ s, g i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Nat.factorization_mul ha_ne hs_ne, Finsupp.add_apply,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma factorization_prod_Icc_eq_one_of_lt_sq {n L p : ℕ}
    (hp : p.Prime) (hL_lt : L < p) (hsq : n + L < p ^ 2)
    (hmem : p ∈ (∏ j ∈ Finset.Icc 1 L, (n + j)).primeFactors) :
    (∏ j ∈ Finset.Icc 1 L, (n + j)).factorization p = 1 := by
  have hdvd : p ∣ ∏ j ∈ Finset.Icc 1 L, (n + j) := Nat.dvd_of_mem_primeFactors hmem
  obtain ⟨j₀, hj₀, hpdvd₀⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
  have hne : ∀ j ∈ Finset.Icc 1 L, n + j ≠ 0 := fun j hj => by
    have := (Finset.mem_Icc.mp hj).1
    omega
  rw [factorization_finset_prod _ _ hne p]
  have hzero : ∀ j ∈ Finset.Icc 1 L, j ≠ j₀ → (n + j).factorization p = 0 := by
    intro j hj hne_j
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpdvd
    have hj_bounds := Finset.mem_Icc.mp hj
    have hj₀_bounds := Finset.mem_Icc.mp hj₀
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · have hsub : p ∣ (n + j₀) - (n + j) := Nat.dvd_sub hpdvd₀ hpdvd
      have hpos : 0 < (n + j₀) - (n + j) := by omega
      have hle := Nat.le_of_dvd hpos hsub
      omega
    · have hsub : p ∣ (n + j) - (n + j₀) := Nat.dvd_sub hpdvd hpdvd₀
      have hpos : 0 < (n + j) - (n + j₀) := by omega
      have hle := Nat.le_of_dvd hpos hsub
      omega
  rw [Finset.sum_eq_single j₀ hzero (fun h => absurd hj₀ h)]
  have hj₀_bounds := Finset.mem_Icc.mp hj₀
  have hpos₀ : 0 < n + j₀ := by omega
  have h1 : 1 ≤ (n + j₀).factorization p :=
    (hp.pow_dvd_iff_le_factorization hpos₀.ne').mp (by simpa using hpdvd₀)
  have hle1 : (n + j₀).factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ (n + j₀).factorization p := by omega
    have hsq_dvd : p ^ 2 ∣ n + j₀ := (hp.pow_dvd_iff_le_factorization hpos₀.ne').mpr h2
    have hle := Nat.le_of_dvd hpos₀ hsq_dvd
    omega
  omega

private lemma primeFactors_prod_Icc_filter_gt (n L : ℕ) :
    (∏ j ∈ Finset.Icc 1 L, (n + j)).primeFactors.filter (fun p => n < p) =
      (Finset.Ioc n (n + L)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hp, hdvd, _⟩, hgt⟩
    obtain ⟨j, hj, hpdvd⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have hj_bounds := Finset.mem_Icc.mp hj
    have hle : p ≤ n + j := Nat.le_of_dvd (by omega) hpdvd
    exact ⟨⟨hgt, by omega⟩, hp⟩
  · rintro ⟨⟨hgt, hle⟩, hp⟩
    refine ⟨⟨hp, ?_, (prod_Icc_shift_pos n L).ne'⟩, hgt⟩
    have hj_mem : p - n ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : n + (p - n) = p := by omega
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun j => n + j) hj_mem

private lemma sigma_zero_factorial_ratio_decomp {n : ℕ} (hn : 2 ≤ n) :
    ((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℝ) / ((σ 0 n.factorial : ℕ) : ℝ) =
      ((2 ^ ((Finset.Ioc n (n + ⌊Real.log (n : ℝ)⌋₊)).filter Nat.Prime).card : ℕ) : ℝ) *
      (∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2 ∧ p ≤ n)),
        (((n / p : ℕ) : ℝ) + 2) / (((n / p : ℕ) : ℝ) + 1)) *
      (∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => ¬ (n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2))),
        (1 + (((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).factorization p : ℕ) : ℝ) /
          (((n.factorial.factorization p : ℕ) : ℝ) + 1))) := by
  set L : ℕ := ⌊Real.log (n : ℝ)⌋₊
  set P : ℕ := ∏ j ∈ Finset.Icc 1 L, (n + j)
  have hL_sq : L ^ 2 < n := floor_log_sq_lt_self hn
  have hL_lt : L < n := floor_log_lt_self hn
  rw [sigma_zero_factorial_ratio n L]
  rw [← Finset.prod_filter_mul_prod_filter_not P.primeFactors (fun p => n + L < p ^ 2)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not
    (P.primeFactors.filter (fun p => n + L < p ^ 2)) (fun p => ¬ (p ≤ n))]
  congr 1
  · have hfilter_gt :
        (P.primeFactors.filter (fun p => n + L < p ^ 2)).filter (fun p => ¬ (p ≤ n)) =
          (Finset.Ioc n (n + L)).filter Nat.Prime := by
      rw [← primeFactors_prod_Icc_filter_gt n L]
      ext p
      simp only [Finset.mem_filter, not_le]
      constructor
      · rintro ⟨⟨hp, _⟩, hgt⟩
        exact ⟨hp, hgt⟩
      · rintro ⟨hp, hgt⟩
        have hsq : n + L < p ^ 2 := by nlinarith
        exact ⟨⟨hp, hsq⟩, hgt⟩
    rw [hfilter_gt]
    have hconst : ∀ p ∈ (Finset.Ioc n (n + L)).filter Nat.Prime,
        (1 + ((P.factorization p : ℕ) : ℝ) / (((n.factorial.factorization p : ℕ) : ℝ) + 1)) =
          (2 : ℝ) := by
      intro p hp
      have hp_mem : p ∈ P.primeFactors.filter (fun q => n < q) := by
        rw [primeFactors_prod_Icc_filter_gt n L]; exact hp
      have hp_pf : p ∈ P.primeFactors := (Finset.mem_filter.mp hp_mem).1
      have hp_gt : n < p := (Finset.mem_filter.mp hp_mem).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hsq : n + L < p ^ 2 := by nlinarith
      have hL_lt_p : L < p := by omega
      have hP1 : P.factorization p = 1 :=
        factorization_prod_Icc_eq_one_of_lt_sq hp_prime hL_lt_p hsq hp_pf
      have hnf0 : n.factorial.factorization p = 0 := by
        rw [factorization_factorial_eq_div_of_lt_sq hp_prime n (by omega),
          Nat.div_eq_of_lt hp_gt]
      rw [hP1, hnf0]
      norm_num
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    norm_cast
  · have hfilter_med :
        (P.primeFactors.filter (fun p => n + L < p ^ 2)).filter (fun p => ¬ ¬ (p ≤ n)) =
          P.primeFactors.filter (fun p => n + L < p ^ 2 ∧ p ≤ n) := by
      ext p
      simp [and_assoc]
    rw [hfilter_med]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pf : p ∈ P.primeFactors := (Finset.mem_filter.mp hp).1
    have hsq : n + L < p ^ 2 := (Finset.mem_filter.mp hp).2.1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hL_lt_p : L < p := by nlinarith
    have hP1 : P.factorization p = 1 :=
      factorization_prod_Icc_eq_one_of_lt_sq hp_prime hL_lt_p hsq hp_pf
    have hnf : n.factorial.factorization p = n / p :=
      factorization_factorial_eq_div_of_lt_sq hp_prime n (by omega)
    rw [hP1, hnf]
    have hden : (0 : ℝ) < ((n / p : ℕ) : ℝ) + 1 := by positivity
    field_simp [hden.ne']
    ring

-- ============================================================================
-- Section 3: Unconditional quantitative small-prime tail bound
-- ============================================================================

private lemma two_pow_sum_factorization_le {m : ℕ} (hm : m ≠ 0) :
    2 ^ (∑ p ∈ m.primeFactors, m.factorization p) ≤ m := by
  calc
    2 ^ (∑ p ∈ m.primeFactors, m.factorization p)
        = ∏ p ∈ m.primeFactors, 2 ^ (m.factorization p) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = m := prod_primeFactors_pow_factorization hm

private lemma prod_Icc_shift_le_pow (n L : ℕ) :
    ∏ j ∈ Finset.Icc 1 L, (n + j) ≤ (n + L) ^ L := by
  calc
    ∏ j ∈ Finset.Icc 1 L, (n + j)
        ≤ ∏ _j ∈ Finset.Icc 1 L, (n + L) := by
          refine Finset.prod_le_prod' fun j hj => ?_
          have := (Finset.mem_Icc.mp hj).2
          omega
    _ = (n + L) ^ (Finset.Icc 1 L).card := Finset.prod_const (n + L)
    _ = (n + L) ^ L := by simp

private lemma small_prime_tail_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ ∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => ¬ (n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2))),
        (1 + (((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).factorization p : ℕ) : ℝ) /
          (((n.factorial.factorization p : ℕ) : ℝ) + 1)) ∧
    ∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => ¬ (n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2))),
        (1 + (((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).factorization p : ℕ) : ℝ) /
          (((n.factorial.factorization p : ℕ) : ℝ) + 1)) ≤
      Real.exp (Real.sqrt ((n + ⌊Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) *
        (⌊Real.log (n : ℝ)⌋₊ : ℝ) * Real.log ((n + ⌊Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) /
        ((n : ℝ) * Real.log 2)) := by
  set L : ℕ := ⌊Real.log (n : ℝ)⌋₊
  set P : ℕ := ∏ j ∈ Finset.Icc 1 L, (n + j)
  set S : Finset ℕ := P.primeFactors.filter (fun p => ¬ (n + L < p ^ 2))
  have hP_ne : P ≠ 0 := (prod_Icc_shift_pos n L).ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · calc
      (1 : ℝ) = ∏ _p ∈ S, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ S, (1 + ((P.factorization p : ℕ) : ℝ) /
            (((n.factorial.factorization p : ℕ) : ℝ) + 1)) :=
          Finset.prod_le_prod (fun _ _ => zero_le_one) fun p _ => by
            have : (0 : ℝ) ≤ ((P.factorization p : ℕ) : ℝ) /
                (((n.factorial.factorization p : ℕ) : ℝ) + 1) := by positivity
            linarith
  · have hprod_exp :
        ∏ p ∈ S, (1 + ((P.factorization p : ℕ) : ℝ) /
            (((n.factorial.factorization p : ℕ) : ℝ) + 1)) ≤
          Real.exp (∑ p ∈ S, ((P.factorization p : ℕ) : ℝ) /
            (((n.factorial.factorization p : ℕ) : ℝ) + 1)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
      linarith [Real.add_one_le_exp
        (((P.factorization p : ℕ) : ℝ) / (((n.factorial.factorization p : ℕ) : ℝ) + 1))]
    refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
    have hterm : ∀ p ∈ S,
        ((P.factorization p : ℕ) : ℝ) / (((n.factorial.factorization p : ℕ) : ℝ) + 1) ≤
          ((P.factorization p : ℕ) : ℝ) * (Real.sqrt ((n + L : ℕ) : ℝ) / (n : ℝ)) := by
      intro p hp
      have hp_pf : p ∈ P.primeFactors := (Finset.mem_filter.mp hp).1
      have hp_sq : p ^ 2 ≤ n + L := not_lt.mp (Finset.mem_filter.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt ((n + L : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hp_sq)
      have hdiv_le : n / p ≤ n.factorial.factorization p :=
        div_le_factorization_factorial hp_prime n
      have hn_lt_nat : n < (n.factorial.factorization p + 1) * p := by
        have h1 : n < (n / p + 1) * p := by
          have hdm := Nat.div_add_mod n p
          have hmod := Nat.mod_lt n hp_prime.pos
          nlinarith
        have h2 : (n / p + 1) * p ≤ (n.factorial.factorization p + 1) * p :=
          Nat.mul_le_mul_right p (Nat.succ_le_succ hdiv_le)
        omega
      have hn_le_real : (n : ℝ) ≤ (((n.factorial.factorization p : ℕ) : ℝ) + 1) *
          Real.sqrt ((n + L : ℕ) : ℝ) := by
        have h1 : (n : ℝ) < (((n.factorial.factorization p : ℕ) : ℝ) + 1) * (p : ℝ) := by
          exact_mod_cast hn_lt_nat
        have h2 : (((n.factorial.factorization p : ℕ) : ℝ) + 1) * (p : ℝ) ≤
            (((n.factorial.factorization p : ℕ) : ℝ) + 1) * Real.sqrt ((n + L : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hp_le_sqrt (by positivity)
        linarith
      have hden_pos : (0 : ℝ) < ((n.factorial.factorization p : ℕ) : ℝ) + 1 := by positivity
      have hinv : 1 / (((n.factorial.factorization p : ℕ) : ℝ) + 1) ≤
          Real.sqrt ((n + L : ℕ) : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hn_pos]
        linarith
      calc
        ((P.factorization p : ℕ) : ℝ) / (((n.factorial.factorization p : ℕ) : ℝ) + 1)
            = ((P.factorization p : ℕ) : ℝ) *
                (1 / (((n.factorial.factorization p : ℕ) : ℝ) + 1)) := by ring
        _ ≤ ((P.factorization p : ℕ) : ℝ) * (Real.sqrt ((n + L : ℕ) : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    have hsum_le :
        ∑ p ∈ S, ((P.factorization p : ℕ) : ℝ) / (((n.factorial.factorization p : ℕ) : ℝ) + 1) ≤
          (∑ p ∈ S, ((P.factorization p : ℕ) : ℝ)) * (Real.sqrt ((n + L : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hsum_nat :
        ∑ p ∈ S, P.factorization p ≤ ∑ p ∈ P.primeFactors, P.factorization p :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hpow_le : 2 ^ (∑ p ∈ S, P.factorization p) ≤ (n + L) ^ L :=
      (Nat.pow_le_pow_right (by decide) hsum_nat).trans
        ((two_pow_sum_factorization_le hP_ne).trans (prod_Icc_shift_le_pow n L))
    have hpow_le_real :
        (2 : ℝ) ^ (∑ p ∈ S, P.factorization p) ≤ ((n + L : ℕ) : ℝ) ^ L := by
      exact_mod_cast hpow_le
    have hlog_le :
        ((∑ p ∈ S, P.factorization p : ℕ) : ℝ) * Real.log 2 ≤
          (L : ℝ) * Real.log ((n + L : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow_le_real
      simpa [Real.log_pow] using h
    have hsum_real :
        (∑ p ∈ S, ((P.factorization p : ℕ) : ℝ)) ≤
          (L : ℝ) * Real.log ((n + L : ℕ) : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      simpa [Nat.cast_sum] using hlog_le
    have hcomb := mul_le_mul_of_nonneg_right hsum_real
      (show (0 : ℝ) ≤ Real.sqrt ((n + L : ℕ) : ℝ) / (n : ℝ) by positivity)
    refine hsum_le.trans (hcomb.trans ?_)
    have heq :
        (L : ℝ) * Real.log ((n + L : ℕ) : ℝ) / Real.log 2 *
          (Real.sqrt ((n + L : ℕ) : ℝ) / (n : ℝ)) =
        Real.sqrt ((n + L : ℕ) : ℝ) * (L : ℝ) * Real.log ((n + L : ℕ) : ℝ) /
          ((n : ℝ) * Real.log 2) := by
      ring
    exact le_of_eq heq

private lemma exists_small_tail_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ ∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
            (fun p => ¬ (n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2))),
          (1 + (((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).factorization p : ℕ) : ℝ) /
            (((n.factorial.factorization p : ℕ) : ℝ) + 1)) ∧
      ∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
            (fun p => ¬ (n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2))),
          (1 + (((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).factorization p : ℕ) : ℝ) /
            (((n.factorial.factorization p : ℕ) : ℝ) + 1)) < 1 + ε := by
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := 480 / (δ * Real.log 2) ^ 2
  set N₀ : ℕ := max 4 (⌈Real.exp B⌉₊ + 1)
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hlow, hup⟩ := small_prime_tail_bounds hn4
  refine ⟨hlow, lt_of_le_of_lt hup ?_⟩
  set L : ℕ := ⌊Real.log (n : ℝ)⌋₊
  set X : ℝ := Real.sqrt ((n + L : ℕ) : ℝ) * (L : ℝ) * Real.log ((n + L : ℕ) : ℝ) /
    ((n : ℝ) * Real.log 2)
  have hL_lt : L < n := floor_log_lt_self (by omega)
  have hnL_le : ((n + L : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + L ≤ 2 * n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hB_lt_n : Real.exp B < (n : ℝ) := by
    have h1 : ⌈Real.exp B⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈Real.exp B⌉₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  set t : ℝ := Real.log (2 * (n : ℝ))
  have hB_lt_t : B < t := by
    have hlt : Real.exp B < 2 * (n : ℝ) := by linarith
    have := Real.log_lt_log (Real.exp_pos B) hlt
    rwa [Real.log_exp] at this
  have hB_pos : 0 < B := by positivity
  have ht_pos : 0 < t := lt_trans hB_pos hB_lt_t
  have ht5_le : t ^ 5 / 120 ≤ 2 * (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 6
    have hexp_t : Real.exp t = 2 * (n : ℝ) := Real.exp_log h2n_pos
    rw [hexp_t] at hsum
    have h5_le : t ^ 5 / (Nat.factorial 5 : ℝ) ≤ ∑ i ∈ Finset.range 6, t ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => t ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 5 < 6))
    have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac5] at h5_le
    linarith
  have hL_le_t : (L : ℝ) ≤ t := by
    have h1 : (L : ℝ) ≤ Real.log (n : ℝ) :=
      Nat.floor_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    have h2 : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log hn_pos (by linarith)
    linarith
  have hlognL_nonneg : 0 ≤ Real.log ((n + L : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + L by omega))
  have hlognL_le_t : Real.log ((n + L : ℕ) : ℝ) ≤ t :=
    Real.log_le_log (by exact_mod_cast (show 0 < n + L by omega)) hnL_le
  have hX_nonneg : 0 ≤ X := by positivity
  have hX_sq_lt : X ^ 2 < δ ^ 2 := by
    have hX_sq_eq : X ^ 2 =
        ((n + L : ℕ) : ℝ) * (L : ℝ) ^ 2 * (Real.log ((n + L : ℕ) : ℝ)) ^ 2 /
          ((n : ℝ) ^ 2 * (Real.log 2) ^ 2) := by
      dsimp [X]
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnum_le :
        ((n + L : ℕ) : ℝ) * (L : ℝ) ^ 2 * (Real.log ((n + L : ℕ) : ℝ)) ^ 2 ≤
          2 * (n : ℝ) * t ^ 4 := by
      have h1 : (L : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le_t 2
      have h2 : (Real.log ((n + L : ℕ) : ℝ)) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ hlognL_nonneg hlognL_le_t 2
      have h12 : (L : ℝ) ^ 2 * (Real.log ((n + L : ℕ) : ℝ)) ^ 2 ≤ t ^ 2 * t ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      have h3 : ((n + L : ℕ) : ℝ) * ((L : ℝ) ^ 2 * (Real.log ((n + L : ℕ) : ℝ)) ^ 2) ≤
          (2 * (n : ℝ)) * (t ^ 2 * t ^ 2) :=
        mul_le_mul hnL_le h12 (by positivity) (by positivity)
      linarith [show (2 * (n : ℝ)) * (t ^ 2 * t ^ 2) = 2 * (n : ℝ) * t ^ 4 by ring]
    have hdiv_le : X ^ 2 ≤ 2 * t ^ 4 / ((n : ℝ) * (Real.log 2) ^ 2) := by
      rw [hX_sq_eq]
      have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 * (Real.log 2) ^ 2 := by positivity
      calc
        ((n + L : ℕ) : ℝ) * (L : ℝ) ^ 2 * (Real.log ((n + L : ℕ) : ℝ)) ^ 2 /
            ((n : ℝ) ^ 2 * (Real.log 2) ^ 2)
            ≤ (2 * (n : ℝ) * t ^ 4) / ((n : ℝ) ^ 2 * (Real.log 2) ^ 2) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = 2 * t ^ 4 / ((n : ℝ) * (Real.log 2) ^ 2) := by
              field_simp [hn_pos.ne', hlog2_pos.ne']
    have h480_le : 2 * t ^ 4 / ((n : ℝ) * (Real.log 2) ^ 2) ≤
        480 / (t * (Real.log 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : t ^ 5 ≤ 240 * (n : ℝ) := by linarith
      nlinarith [sq_nonneg (Real.log 2)]
    have h480_lt : 480 / (t * (Real.log 2) ^ 2) < δ ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hB_mul : 480 = B * (δ * Real.log 2) ^ 2 := by
        dsimp [B]
        field_simp [hδ_pos.ne', hlog2_pos.ne']
      have hlt_mul : B * (δ * Real.log 2) ^ 2 < t * (δ * Real.log 2) ^ 2 :=
        mul_lt_mul_of_pos_right hB_lt_t (by positivity)
      linarith [show t * (δ * Real.log 2) ^ 2 = δ ^ 2 * (t * (Real.log 2) ^ 2) by ring]
    exact lt_of_le_of_lt (hdiv_le.trans h480_le) h480_lt
  have hX_lt_δ : X < δ := by nlinarith
  have h1sub_pos : 0 < 1 - X := by linarith
  have hexp_neg : 1 - X ≤ Real.exp (-X) := by
    linarith [Real.add_one_le_exp (-X)]
  have hexp_mul : (1 - X) * Real.exp X ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos X).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp_le : Real.exp X ≤ 1 + 2 * X := by
    nlinarith
  have hexp_lt : Real.exp X < 1 + ε := by
    linarith
  exact hexp_lt

-- ============================================================================
-- Section 4: Reduction hypotheses and main theorem
-- ============================================================================

/-- Prime-free interval core for reduced rationals in `(1, 2)` (`2 ≤ b < a < 2 * b`,
`Nat.Coprime a b`): for every `r ≥ 1` and threshold `N₀`, there exists `n ≥ N₀` such that
`(n, n + ⌊log n⌋]` contains zero primes and the medium-prime product over `n + ⌊log n⌋ < p ^ 2`,
`p ≤ n` lies within `1 / 2 ^ (r + 1)` of `a / b`. -/
def H1 : Prop :=
  ∀ a b r N₀ : ℕ, 2 ≤ b → b < a → a < 2 * b → Nat.Coprime a b → 1 ≤ r →
    ∃ n : ℕ, N₀ ≤ n ∧
      ((Finset.Ioc n (n + ⌊Real.log (n : ℝ)⌋₊)).filter Nat.Prime).card = 0 ∧
      |∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2 ∧ p ≤ n)),
        (((n / p : ℕ) : ℝ) + 2) / (((n / p : ℕ) : ℝ) + 1) -
        (a : ℝ) / (b : ℝ)| <
        1 / ((2 ^ (r + 1) : ℕ) : ℝ)

/-- Prime-cluster core for reduced rationals above `2` (`2 ≤ b`, `1 ≤ d`,
`2 ^ d * b < a < 2 ^ (d + 1) * b`, `Nat.Coprime a b`): for every `r ≥ 1` and threshold `N₀`,
there exists `n ≥ N₀` such that `(n, n + ⌊log n⌋]` contains exact `d` primes and the
medium-prime product lies within `1 / 2 ^ (d + r + 1)` of `a / (2 ^ d * b)`. -/
def H2 : Prop :=
  ∀ d a b r N₀ : ℕ, 1 ≤ d → 2 ≤ b → 2 ^ d * b < a → a < 2 ^ (d + 1) * b →
    Nat.Coprime a b → 1 ≤ r →
    ∃ n : ℕ, N₀ ≤ n ∧
      ((Finset.Ioc n (n + ⌊Real.log (n : ℝ)⌋₊)).filter Nat.Prime).card = d ∧
      |∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2 ∧ p ≤ n)),
        (((n / p : ℕ) : ℝ) + 2) / (((n / p : ℕ) : ℝ) + 1) -
        (a : ℝ) / (((2 ^ d * b : ℕ) : ℝ))| <
        1 / ((2 ^ (d + r + 1) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R2.H2 := by
  intro h1 h2 a b r hb hba hcop hr
  set ε : ℝ := 1 / (((a + 1 : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₀, hN₀_ge4, htail⟩ := exists_small_tail_lt hε_pos
  have hnot_mul : ∀ d : ℕ, a ≠ 2 ^ d * b := by
    intro d heq
    have hdvd : b ∣ a := ⟨2 ^ d, by rw [heq, mul_comm]⟩
    have hgcd : Nat.gcd a b = b := Nat.gcd_eq_right hdvd
    have hgcd1 : Nat.gcd a b = 1 := hcop
    omega
  have hlarge : ∃ n : ℕ, N₀ ≤ n ∧
      |((2 ^ ((Finset.Ioc n (n + ⌊Real.log (n : ℝ)⌋₊)).filter Nat.Prime).card : ℕ) : ℝ) *
        (∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
            (fun p => n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2 ∧ p ≤ n)),
          (((n / p : ℕ) : ℝ) + 2) / (((n / p : ℕ) : ℝ) + 1)) -
        (a : ℝ) / (b : ℝ)| < 1 / ((2 ^ (r + 1) : ℕ) : ℝ) := by
    by_cases hlt2 : a < 2 * b
    · obtain ⟨n, hn, hcard, hM_abs⟩ := h1 a b r N₀ hb hba hlt2 hcop hr
      refine ⟨n, hn, ?_⟩
      simpa [hcard] using hM_abs
    · have h2b_lt : 2 * b < a := by
        have hne : a ≠ 2 * b := by simpa using hnot_mul 1
        omega
      set q : ℕ := a / b
      have hq_ge2 : 2 ≤ q := by
        have : 2 * b ≤ a := h2b_lt.le
        exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr this
      set d : ℕ := Nat.log 2 q
      have hd_ge1 : 1 ≤ d := by
        have h1_le : Nat.log 2 2 ≤ Nat.log 2 q := Nat.log_mono_right hq_ge2
        have h22 : Nat.log 2 2 = 1 := by decide
        omega
      have h2d_le_q : 2 ^ d ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hq_lt : q < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) q
      have hlow_le : 2 ^ d * b ≤ a := by
        have h1 : 2 ^ d * b ≤ q * b := Nat.mul_le_mul_right b h2d_le_q
        have h2 : q * b ≤ a := Nat.div_mul_le_self a b
        omega
      have hlow_lt : 2 ^ d * b < a := lt_of_le_of_ne hlow_le (Ne.symm (hnot_mul d))
      have hup_lt : a < 2 ^ (d + 1) * b := by
        have h1 : a < (q + 1) * b := by
          have hdm : b * q + a % b = a := Nat.div_add_mod a b
          have hmod := Nat.mod_lt a (by omega : 0 < b)
          nlinarith
        have h2 : (q + 1) * b ≤ 2 ^ (d + 1) * b := Nat.mul_le_mul_right b (by omega)
        omega
      obtain ⟨n, hn, hcard, hM_abs⟩ := h2 d a b r N₀ hd_ge1 hb hlow_lt hup_lt hcop hr
      refine ⟨n, hn, ?_⟩
      set M : ℝ := ∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2 ∧ p ≤ n)),
        (((n / p : ℕ) : ℝ) + 2) / (((n / p : ℕ) : ℝ) + 1)
      rw [hcard]
      have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hfactor : ((2 ^ d : ℕ) : ℝ) * M - (a : ℝ) / (b : ℝ) =
          ((2 ^ d : ℕ) : ℝ) * (M - (a : ℝ) / (((2 ^ d * b : ℕ) : ℝ))) := by
        rw [Nat.cast_mul]
        field_simp [h2d_pos.ne', hb_pos.ne']
      rw [hfactor, abs_mul, abs_of_pos h2d_pos]
      have hmul := mul_lt_mul_of_pos_left hM_abs h2d_pos
      have hsimp : ((2 ^ d : ℕ) : ℝ) * (1 / ((2 ^ (d + r + 1) : ℕ) : ℝ)) =
          1 / ((2 ^ (r + 1) : ℕ) : ℝ) := by
        have hpow_eq : (2 ^ (d + r + 1) : ℕ) = 2 ^ d * 2 ^ (r + 1) := by
          rw [show d + r + 1 = d + (r + 1) by omega, pow_add]
        rw [hpow_eq, Nat.cast_mul]
        have h2r_ne : ((2 ^ (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h2d_pos.ne', h2r_ne]
      linarith
  obtain ⟨n, hn, hR_abs⟩ := hlarge
  refine ⟨n, ?_⟩
  have hn2 : 2 ≤ n := le_trans (by omega : 2 ≤ 4) (le_trans hN₀_ge4 hn)
  obtain ⟨hE_ge1, hE_lt⟩ := htail n hn
  set R : ℝ :=
    ((2 ^ ((Finset.Ioc n (n + ⌊Real.log (n : ℝ)⌋₊)).filter Nat.Prime).card : ℕ) : ℝ) *
      (∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
          (fun p => n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2 ∧ p ≤ n)),
        (((n / p : ℕ) : ℝ) + 2) / (((n / p : ℕ) : ℝ) + 1))
  set E : ℝ :=
    ∏ p ∈ ((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).primeFactors.filter
        (fun p => ¬ (n + ⌊Real.log (n : ℝ)⌋₊ < p ^ 2))),
      (1 + (((∏ j ∈ Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊, (n + j)).factorization p : ℕ) : ℝ) /
        (((n.factorial.factorization p : ℕ) : ℝ) + 1))
  have hdecomp : ((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℝ) /
      ((σ 0 n.factorial : ℕ) : ℝ) = R * E :=
    sigma_zero_factorial_ratio_decomp hn2
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hR_nonneg : 0 ≤ R := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p _ => by positivity)
  have hR_lt : R < ((a + 1 : ℕ) : ℝ) := by
    have h2r_ge2 : (2 : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by
      have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    have hinv_le : 1 / ((2 ^ (r + 1) : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have habs_le := (abs_lt.mp hR_abs).2
    have hdiv_le_a : (a : ℝ) / (b : ℝ) ≤ (a : ℝ) := by
      rw [div_le_iff₀ hb_pos]
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      nlinarith
    push_cast
    linarith
  have hRE_abs : |R * E - (a : ℝ) / (b : ℝ)| < 1 / ((2 ^ r : ℕ) : ℝ) := by
    have hsplit : R * E - (a : ℝ) / (b : ℝ) = (R - (a : ℝ) / (b : ℝ)) + R * (E - 1) := by ring
    have htri : |R * E - (a : ℝ) / (b : ℝ)| ≤ |R - (a : ℝ) / (b : ℝ)| + |R * (E - 1)| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hRE_term : |R * (E - 1)| < 1 / ((2 ^ (r + 1) : ℕ) : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg hR_nonneg (by linarith))]
      have h1 : R * (E - 1) ≤ ((a + 1 : ℕ) : ℝ) * (E - 1) :=
        mul_le_mul_of_nonneg_right hR_lt.le (by linarith)
      have h2 : ((a + 1 : ℕ) : ℝ) * (E - 1) < ((a + 1 : ℕ) : ℝ) * ε :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h3 : ((a + 1 : ℕ) : ℝ) * ε = 1 / ((2 ^ (r + 1) : ℕ) : ℝ) := by
        dsimp [ε]
        have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2r_ne : ((2 ^ (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [ha1_ne, h2r_ne]
      linarith
    have hhalf : 1 / ((2 ^ (r + 1) : ℕ) : ℝ) + 1 / ((2 ^ (r + 1) : ℕ) : ℝ) =
        1 / ((2 ^ r : ℕ) : ℝ) := by
      have hpow_eq : (2 ^ (r + 1) : ℕ) = 2 ^ r * 2 := by rw [pow_succ]
      rw [hpow_eq, Nat.cast_mul]
      have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2r_ne]
      ring
    linarith
  have hsig_pos : (0 : ℝ) < ((σ 0 n.factorial : ℕ) : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)
  have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hreal_ineq :
      ((2 ^ r : ℕ) : ℝ) *
          |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℝ) * (b : ℝ) -
            (a : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ)| <
        (b : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ) := by
    have hmul1 := mul_lt_mul_of_pos_right hRE_abs (mul_pos hb_pos hsig_pos)
    have hmul2 := mul_lt_mul_of_pos_left hmul1 h2r_pos
    have hlhs :
        ((2 ^ r : ℕ) : ℝ) * (|R * E - (a : ℝ) / (b : ℝ)| * ((b : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ))) =
          ((2 ^ r : ℕ) : ℝ) *
            |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℝ) * (b : ℝ) -
              (a : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ)| := by
      rw [← hdecomp]
      have heq :
          ((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℝ) / ((σ 0 n.factorial : ℕ) : ℝ) -
              (a : ℝ) / (b : ℝ) =
            (((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℝ) * (b : ℝ) -
              (a : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ)) /
              ((b : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ)) := by
        field_simp [hsig_pos.ne', hb_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hb_pos hsig_pos)]
      field_simp [hsig_pos.ne', hb_pos.ne']
    have hrhs :
        ((2 ^ r : ℕ) : ℝ) * (1 / ((2 ^ r : ℕ) : ℝ) * ((b : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ))) =
          (b : ℝ) * ((σ 0 n.factorial : ℕ) : ℝ) := by
      field_simp [h2r_pos.ne']
    linarith
  exact_mod_cast hreal_ineq

end OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R2_H2_R1
