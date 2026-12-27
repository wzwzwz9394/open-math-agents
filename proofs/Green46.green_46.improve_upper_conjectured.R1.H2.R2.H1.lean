import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2
import Mathlib

-- Step Green46.green_46.improve_upper_conjectured.R1.H2.R2.H1
-- Credit: @justinehler

namespace Green46H1Proof

open Finset

-- ### Part 1: Elementary Mertens estimates

private noncomputable def M (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)

private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (k + 1) * k.factorial
        ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (k + 1) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma log_factorial_le {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow n
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma log_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have h2 : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp h1
  have h3 := Real.log_le_log hpow_pos h2
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at h3
  linarith

private lemma factorial_eq_prod_primesLE (n : ℕ) :
    n.factorial = ∏ p ∈ Nat.primesLE n, p ^ (n.factorial.factorization p) := by
  calc n.factorial
      = (n.factorial.factorization).prod (fun p k => p ^ k) :=
        (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm
    _ = ∏ p ∈ n.factorial.factorization.support, p ^ (n.factorial.factorization p) := rfl
    _ = ∏ p ∈ Nat.primesLE n, p ^ (n.factorial.factorization p) := by
        refine Finset.prod_subset ?_ ?_
        · intro p hp
          rw [Nat.support_factorization] at hp
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
          rw [Nat.mem_primesLE]
          exact ⟨hpr.dvd_factorial.mp hdvd, hpr⟩
        · intro p _ hp
          rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

private lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have h := factorial_eq_prod_primesLE n
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    conv_lhs => rw [h]
    push_cast
    rfl
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    exact pow_ne_zero _ this

private lemma factorization_factorial_ge {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / (p : ℝ) - 1 ≤ (n.factorial.factorization p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  rw [padicValNat_factorial (b := Nat.log p n + 1) (Nat.lt_succ_self _)]
  have hlog : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
    simp only [Finset.mem_Ico]
    omega
  have hdiv : n / p ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i := by
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    simpa using this
  have hlt : n < (n / p + 1) * p := by
    have := Nat.lt_mul_div_succ n hp.pos
    linarith
  have hltR : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * (p : ℝ) := by exact_mod_cast hlt
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hdivR : ((n / p : ℕ) : ℝ) ≤ (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i : ℕ) := by
    exact_mod_cast hdiv
  have h1 : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hpR).mpr hltR
  linarith

private lemma factorization_factorial_le {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have hlt : (p - 1) * padicValNat p n.factorial < n :=
    sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hp1 : 1 ≤ p := hp.one_le
  have hltR : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
    have h1 : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hlt.le
    rw [Nat.cast_sub hp1, Nat.cast_one] at h1
    exact h1
  have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  exact (le_div_iff₀' hp1pos).mpr hltR

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h1 : ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 2 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    simp [Finset.sum_range_succ] at h1
    linarith
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h2
    _ = 2 := Real.log_exp 2

private lemma M_upper {n : ℕ} (hn : 1 ≤ n) : M n ≤ Real.log (n : ℝ) + 2 := by
  have h1 : (n : ℝ) * M n - Chebyshev.theta (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum, M, Chebyshev.theta_eq_theta_coe_floor, Nat.floor_natCast,
      Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesLE hp
    have hpn := Nat.le_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hge := factorization_factorial_ge hpr hpn
    have hmul := mul_le_mul_of_nonneg_right hge hlog
    ring_nf at hmul ⊢
    linarith
  have h2 : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := log_factorial_le hn
  have h3 : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have h4 : Real.log 4 * (n : ℝ) ≤ 2 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right log_four_le_two (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma log_div_mul_pred_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      4 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
  set x : ℝ := Real.sqrt (k : ℝ)
  set y : ℝ := Real.sqrt ((k : ℝ) - 1)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hx1 : 1 ≤ x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hyx : y ≤ x := Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log (k : ℝ) ≤ 2 * y := by
    have h1 : Real.log (k : ℝ) = 2 * Real.log x := by
      rw [← hx2, Real.log_pow]
      ring
    have h2 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have h3 : x - 1 ≤ y := by
      nlinarith
    linarith
  have hdiff : x - y = 1 / (x + y) := by
    have hsum_pos : 0 < x + y := by linarith
    rw [eq_div_iff hsum_pos.ne']
    nlinarith
  have hstep1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 / ((k : ℝ) * y) := by
    have hdenom : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hky : 0 < (k : ℝ) * y := by positivity
    rw [div_le_div_iff₀ hdenom hky]
    nlinarith
  have hstep2 : 2 / ((k : ℝ) * y) ≤ 4 * (1 / y - 1 / x) := by
    have hrhs : 4 * (1 / y - 1 / x) = 4 / (x * y * (x + y)) := by
      have h1 : 1 / y - 1 / x = (x - y) / (x * y) := by
        field_simp
      rw [h1, hdiff]
      field_simp
    rw [hrhs]
    have hky : 0 < (k : ℝ) * y := by positivity
    have hden : 0 < x * y * (x + y) := by positivity
    rw [div_le_div_iff₀ hky hden]
    have hxx : x * (x + y) ≤ 2 * (k : ℝ) := by nlinarith
    have := mul_le_mul_of_nonneg_right hxx hy_pos.le
    linarith
  exact hstep1.trans hstep2

private lemma sum_telescope_inv_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
      1 - 1 / Real.sqrt (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih hm1]
      push_cast
      ring

private lemma M_lower {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) - 5 ≤ M n := by
  have h1 : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) :=
    log_factorial_ge hn
  have h2 : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    rw [log_factorial_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hle := factorization_factorial_le hn hpr
    have hmul := mul_le_mul_of_nonneg_right hle hlog
    calc (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) := hmul
      _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
  have hsplit : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) - 1) =
      M n + ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [M, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesLE hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hrem : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
    have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, hp.1⟩
    calc ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
          rw [Finset.mem_Icc] at hk
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
          have hden : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          exact div_nonneg hlog hden
      _ ≤ ∑ k ∈ Finset.Icc 2 n, 4 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => log_div_mul_pred_le (Finset.mem_Icc.mp hk).1
      _ = 4 * (1 - 1 / Real.sqrt (n : ℝ)) := by
          rw [← Finset.mul_sum, sum_telescope_inv_sqrt n hn]
      _ ≤ 4 := by
          have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
          linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hsplit] at h2
  nlinarith

private lemma M_succ_sub (k : ℕ) :
    M (k + 1) - M k = if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold M
  have hmem : ∀ p, p ∈ Nat.primesLE (k + 1) ↔ (p = k + 1 ∧ (k + 1).Prime) ∨ p ∈ Nat.primesLE k := by
    intro p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpr⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl ⟨rfl, hpr⟩
      · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hpr⟩
    · rintro (⟨rfl, hpr⟩ | ⟨hle, hpr⟩)
      · exact ⟨le_rfl, hpr⟩
      · exact ⟨Nat.le_succ_of_le hle, hpr⟩
  by_cases hpr : (k + 1).Prime
  · have hset : Nat.primesLE (k + 1) = insert (k + 1) (Nat.primesLE k) := by
      ext p
      rw [hmem, Finset.mem_insert]
      tauto
    have hnot : k + 1 ∉ Nat.primesLE k := by
      rw [Nat.mem_primesLE]
      omega
    rw [hset, Finset.sum_insert hnot, if_pos hpr]
    ring
  · have hset : Nat.primesLE (k + 1) = Nat.primesLE k := by
      ext p
      rw [hmem]
      tauto
    rw [hset, if_neg hpr, sub_self]

private lemma sum_by_parts_Ioc (f g : ℕ → ℝ) {x y : ℕ} (hxy : x < y) :
    ∑ k ∈ Finset.Ioc x y, (f k - f (k - 1)) * g k =
      f y * g y - f x * g (x + 1) +
        ∑ k ∈ Finset.Ioc x (y - 1), f k * (g k - g (k + 1)) := by
  induction y with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hxy) with rfl | hlt
    · have h1 : Finset.Ioc x (x + 1) = {x + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      simp [h1]
      ring
    · have hIoc1 : Finset.Ioc x (m + 1) = insert (m + 1) (Finset.Ioc x m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Ioc x m := by simp
      have hIoc2 : Finset.Ioc x m = insert m (Finset.Ioc x (m - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Ioc x (m - 1) := by simp only [Finset.mem_Ioc]; omega
      rw [hIoc1, Finset.sum_insert hnot1, ih hlt, Nat.add_sub_cancel, hIoc2, Finset.sum_insert hnot2]
      ring

private lemma sum_telescope_Ioc (h : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (h k - h (k + 1)) = h (a + 1) - h (b + 1) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ m := Nat.lt_succ_iff.mp hlt
      have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ioc a m := by simp
      rw [hIoc, Finset.sum_insert hnot, ih hle]
      ring

private lemma sum_inv_primes_Ioc_le {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ (Finset.Ioc x y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (y : ℝ) / Real.log (x : ℝ)) + 7 / Real.log (x : ℝ) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.filter_empty, Finset.sum_empty,
      div_self hlogx_pos.ne', Real.log_one, zero_add]
    positivity
  · set g : ℕ → ℝ := fun k => (Real.log (k : ℝ))⁻¹
    have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
      Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hEq : ∑ p ∈ (Finset.Ioc x y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc x y, (M k - M (k - 1)) * g k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := by
        have := (Finset.mem_Ioc.mp hk).1
        omega
      have hM : M k - M (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
        have hkm := M_succ_sub (k - 1)
        have hsucc : k - 1 + 1 = k := by omega
        rw [hsucc] at hkm
        exact hkm
      rw [hM]
      split_ifs with hpr
      · have hlk : Real.log (k : ℝ) ≠ 0 := (hlog_pos k hk2).ne'
        simp only [g]
        field_simp
      · simp
    rw [hEq, sum_by_parts_Ioc M g hlt]
    have hMy : M y * g y ≤ 1 + 2 * g y := by
      have hgy : 0 < g y := inv_pos.mpr (hlog_pos y (by omega))
      have h1 := mul_le_mul_of_nonneg_right (M_upper (by omega : 1 ≤ y)) hgy.le
      have hly : Real.log (y : ℝ) ≠ 0 := (hlog_pos y (by omega)).ne'
      simp only [g] at h1 ⊢
      have : (Real.log (y : ℝ) + 2) * (Real.log (y : ℝ))⁻¹ = 1 + 2 * (Real.log (y : ℝ))⁻¹ := by
        field_simp
      linarith
    have hMx : -(M x * g (x + 1)) ≤ -Real.log (x : ℝ) * g (x + 1) + 5 * g (x + 1) := by
      have hgx : 0 < g (x + 1) := inv_pos.mpr (hlog_pos (x + 1) (by omega))
      have h1 := mul_le_mul_of_nonneg_right (M_lower (by omega : 1 ≤ x)) hgx.le
      linarith
    have hMid : ∑ k ∈ Finset.Ioc x (y - 1), M k * (g k - g (k + 1)) ≤
        (Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((x + 1 : ℕ) : ℝ))) +
          2 * (g (x + 1) - g y) := by
      have hstep1 : ∑ k ∈ Finset.Ioc x (y - 1), M k * (g k - g (k + 1)) ≤
          ∑ k ∈ Finset.Ioc x (y - 1), (Real.log (k : ℝ) + 2) * (g k - g (k + 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hg_nonneg : 0 ≤ g k - g (k + 1) := by
          simp only [g, sub_nonneg]
          refine inv_anti₀ (hlog_pos k hk2) ?_
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
        exact mul_le_mul_of_nonneg_right (M_upper (by omega)) hg_nonneg
      have hsplit2 : ∑ k ∈ Finset.Ioc x (y - 1), (Real.log (k : ℝ) + 2) * (g k - g (k + 1)) =
          (∑ k ∈ Finset.Ioc x (y - 1), Real.log (k : ℝ) * (g k - g (k + 1))) +
            2 * ∑ k ∈ Finset.Ioc x (y - 1), (g k - g (k + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have htel2 : ∑ k ∈ Finset.Ioc x (y - 1), (g k - g (k + 1)) = g (x + 1) - g y := by
        have h1 := sum_telescope_Ioc g (show x ≤ y - 1 by omega)
        have hy1 : y - 1 + 1 = y := by omega
        rw [hy1] at h1
        exact h1
      have htel1 : ∑ k ∈ Finset.Ioc x (y - 1), Real.log (k : ℝ) * (g k - g (k + 1)) ≤
          Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((x + 1 : ℕ) : ℝ)) := by
        have hterm : ∀ k ∈ Finset.Ioc x (y - 1),
            Real.log (k : ℝ) * (g k - g (k + 1)) ≤
              Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
          intro k hk
          have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk2
          have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hlk1 hlk)
          rw [inv_div, Real.log_div hlk1.ne' hlk.ne'] at h1
          have h2 : Real.log (k : ℝ) * (g k - g (k + 1)) =
              1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
            simp only [g]
            field_simp [hlk.ne', hlk1.ne']
          linarith
        calc ∑ k ∈ Finset.Ioc x (y - 1), Real.log (k : ℝ) * (g k - g (k + 1))
            ≤ ∑ k ∈ Finset.Ioc x (y - 1),
                (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
              Finset.sum_le_sum hterm
          _ = -(∑ k ∈ Finset.Ioc x (y - 1),
                (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k + 1 : ℕ) : ℝ)))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((x + 1 : ℕ) : ℝ)) := by
              have h1 := sum_telescope_Ioc (fun k => Real.log (Real.log (k : ℝ)))
                (show x ≤ y - 1 by omega)
              have hy1 : y - 1 + 1 = y := by omega
              rw [hy1] at h1
              linarith
      linarith
    have hFirst : 1 - Real.log (x : ℝ) * g (x + 1) ≤
        Real.log (Real.log ((x + 1 : ℕ) : ℝ)) - Real.log (Real.log (x : ℝ)) := by
      have hlx1 : 0 < Real.log ((x + 1 : ℕ) : ℝ) := hlog_pos (x + 1) (by omega)
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hlx1 hlogx_pos)
      rw [inv_div, Real.log_div hlx1.ne' hlogx_pos.ne'] at h1
      have h2 : Real.log (x : ℝ) * g (x + 1) =
          Real.log (x : ℝ) / Real.log ((x + 1 : ℕ) : ℝ) := by
        simp only [g, div_eq_mul_inv]
      linarith
    have hgx_le : g (x + 1) ≤ 1 / Real.log (x : ℝ) := by
      simp only [g, one_div]
      refine inv_anti₀ hlogx_pos ?_
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ x)
    have hlogy_pos : 0 < Real.log (y : ℝ) := hlog_pos y (by omega)
    have h7g : 7 * g (x + 1) ≤ 7 / Real.log (x : ℝ) := by
      have : 7 * (1 / Real.log (x : ℝ)) = 7 / Real.log (x : ℝ) := by ring
      linarith
    rw [Real.log_div hlogy_pos.ne' hlogx_pos.ne']
    linarith

private lemma inv_one_sub_le_exp {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (t + 2 * t ^ 2) := by
  have h1t : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀ h1t]
  have hexp : 1 + (t + 2 * t ^ 2) ≤ Real.exp (t + 2 * t ^ 2) := by
    have := Real.add_one_le_exp (t + 2 * t ^ 2)
    linarith
  have hpoly : 1 ≤ (1 + (t + 2 * t ^ 2)) * (1 - t) := by
    have : (1 + (t + 2 * t ^ 2)) * (1 - t) - 1 = t ^ 2 * (1 - 2 * t) := by ring
    nlinarith [sq_nonneg t]
  exact hpoly.trans (mul_le_mul_of_nonneg_right hexp h1t.le)

private lemma sum_inv_sq_Ioc_le {y₀ z : ℕ} (hy : 2 ≤ y₀) (hyz : y₀ ≤ z) :
    ∑ k ∈ Finset.Ioc y₀ z, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ioc y₀ z,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [h1]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have htel : ∑ k ∈ Finset.Ioc y₀ z, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / (y₀ : ℝ) - 1 / (z : ℝ) := by
    have h1 := sum_telescope_Ioc (fun k => 1 / ((k : ℝ) - 1)) hyz
    have heq : ∑ k ∈ Finset.Ioc y₀ z, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        ∑ k ∈ Finset.Ioc y₀ z, (1 / ((k : ℝ) - 1) - 1 / (((k + 1 : ℕ) : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [heq, h1]
    push_cast
    ring
  calc ∑ k ∈ Finset.Ioc y₀ z, (1 : ℝ) / ((k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ioc y₀ z, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := Finset.sum_le_sum hterm
    _ = 1 / (y₀ : ℝ) - 1 / (z : ℝ) := htel
    _ ≤ 1 / (y₀ : ℝ) := by
        have : 0 ≤ 1 / (z : ℝ) := by positivity
        linarith

private lemma inv_prod_one_sub_inv_le {y₀ z : ℕ} (hy : 2 ≤ y₀) (hyz : y₀ ≤ z)
    {Q : Finset ℕ} (hQ : Q ⊆ (Finset.Ioc y₀ z).filter Nat.Prime) :
    (∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ ≤
      Real.exp ((∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) + 2 / (y₀ : ℝ)) := by
  rw [← Finset.prod_inv_distrib]
  have h1 : ∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      ∏ p ∈ Q, Real.exp ((1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / (p : ℝ)) ^ 2) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hpr := (Finset.mem_filter.mp (hQ hp)).2
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      have hpr := (Finset.mem_filter.mp (hQ hp)).2
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      refine inv_one_sub_le_exp (by positivity) ?_
      exact one_div_le_one_div_of_le (by norm_num) hpR
  rw [← Real.exp_sum] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_add_distrib]
  have h2 : ∑ p ∈ Q, 2 * ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ 2 / (y₀ : ℝ) := by
    rw [← Finset.mul_sum]
    have hsub : Q ⊆ Finset.Ioc y₀ z := fun p hp => (Finset.mem_filter.mp (hQ hp)).1
    have hsq : ∑ p ∈ Q, ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ ∑ k ∈ Finset.Ioc y₀ z, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      have : ∑ p ∈ Q, ((1 : ℝ) / (p : ℝ)) ^ 2 = ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [this]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have := hsq.trans (sum_inv_sq_Ioc_le hy hyz)
    have h2eq : 2 * (1 / (y₀ : ℝ)) = 2 / (y₀ : ℝ) := by ring
    linarith
  linarith

-- ### Part 2: Brun combinatorial lower-bound sieve

private lemma alt_choose_sum {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose t k : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose (t - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : Nat.choose t (k + 1) = Nat.choose (t - 1) k + Nat.choose (t - 1) (k + 1) := by
      have ht' : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht']
      exact Nat.choose_succ_succ (t - 1) k
    rw [hch]
    push_cast
    ring

private lemma alt_powerset_le_sum {T : Finset ℕ} (hT : T.Nonempty) (m : ℕ) :
    ∑ A ∈ T.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card =
      (-1 : ℝ) ^ m * (Nat.choose (T.card - 1) m : ℝ) := by
  have hmaps : ∀ A ∈ T.powerset.filter (fun A => A.card ≤ m), A.card ∈ Finset.range (m + 1) := by
    intro A hA
    rw [Finset.mem_range]
    have := (Finset.mem_filter.mp hA).2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ Finset.range (m + 1),
      ∑ A ∈ (T.powerset.filter (fun A => A.card ≤ m)).filter (fun A => A.card = k),
          (-1 : ℝ) ^ A.card = (-1 : ℝ) ^ k * (Nat.choose T.card k : ℝ) := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hset : (T.powerset.filter (fun A => A.card ≤ m)).filter (fun A => A.card = k) =
        T.powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
      · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, hk_le⟩, rfl⟩
    rw [hset]
    have hconst : ∑ A ∈ T.powersetCard k, (-1 : ℝ) ^ A.card =
        ∑ _ ∈ T.powersetCard k, (-1 : ℝ) ^ k :=
      Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
  rw [Finset.sum_congr rfl hfib]
  exact alt_choose_sum (Finset.card_pos.mpr hT) m

private lemma brun_lower_indicator :
    ∀ (r : ℕ) (T : Fin r → Finset ℕ) (b : Fin r → ℕ),
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) →
      Monotone b →
      (∀ j, Odd (b j)) →
      let U : Finset ℕ := Finset.univ.biUnion T
      let pref : Fin r → Finset ℕ := fun j => (Finset.univ.filter (· ≤ j)).biUnion T
      let D : Finset (Finset ℕ) := U.powerset.filter (fun A => ∀ j, (A ∩ pref j).card ≤ b j)
      (U = ∅ → ∑ A ∈ D, (-1 : ℝ) ^ A.card = 1) ∧
      (U.Nonempty → ∑ A ∈ D, (-1 : ℝ) ^ A.card ≤ 0) := by
  intro r
  induction r with
  | zero =>
    intro T b _ _ _
    dsimp only
    constructor
    · intro _
      simp
    · intro hne
      have hU : (Finset.univ.biUnion T : Finset ℕ) = ∅ := by simp
      rw [hU] at hne
      exact False.elim (Finset.not_nonempty_empty hne)
  | succ n ih =>
    intro T b hdisj hmono hodd
    dsimp only
    set U : Finset ℕ := Finset.univ.biUnion T
    set pref : Fin (n + 1) → Finset ℕ := fun j => (Finset.univ.filter (· ≤ j)).biUnion T
    set D : Finset (Finset ℕ) := U.powerset.filter (fun A => ∀ j, (A ∩ pref j).card ≤ b j)
    constructor
    · intro hU
      have hD : D = {∅} := by
        ext A
        simp only [D, hU, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun _ => by simp⟩
      rw [hD, Finset.sum_singleton]
      simp
    · intro hUne
      set T' : Fin n → Finset ℕ := fun i => T i.castSucc
      set b' : Fin n → ℕ := fun i => b i.castSucc
      set U' : Finset ℕ := Finset.univ.biUnion T'
      set pref' : Fin n → Finset ℕ := fun j => (Finset.univ.filter (· ≤ j)).biUnion T'
      set D' : Finset (Finset ℕ) := U'.powerset.filter (fun A => ∀ j, (A ∩ pref' j).card ≤ b' j)
      have hdisj' : ∀ i j : Fin n, i ≠ j → Disjoint (T' i) (T' j) :=
        fun i j hij => hdisj i.castSucc j.castSucc (Fin.castSucc_injective n |>.ne hij)
      have hmono' : Monotone b' := fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hodd' : ∀ j : Fin n, Odd (b' j) := fun j => hodd j.castSucc
      have hU_eq : U = U' ∪ T (Fin.last n) := by
        ext x
        simp only [U, U', T', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro h; exact Or.inr h
          · intro j h; exact Or.inl ⟨j, h⟩
        · rintro (⟨j, hj⟩ | h)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last n, h⟩
      have hdisj_last : Disjoint U' (T (Fin.last n)) := by
        rw [Finset.disjoint_left]
        intro x hx
        simp only [U', T', Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
        obtain ⟨i, hi⟩ := hx
        exact Finset.disjoint_left.mp (hdisj i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne) hi
      have hpref_cast : ∀ j : Fin n, pref j.castSucc = pref' j := by
        intro j
        ext x
        simp only [pref, pref', T', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hij, hi⟩
          refine Fin.lastCases ?_ ?_ i hij hi
          · intro hlt _; exact False.elim ((Fin.castSucc_lt_last j).not_ge hlt)
          · intro k hkj hk
            exact ⟨k, Fin.castSucc_le_castSucc_iff.mp hkj, hk⟩
        · rintro ⟨k, hkj, hk⟩
          exact ⟨k.castSucc, Fin.castSucc_le_castSucc_iff.mpr hkj, hk⟩
      have hpref_last : pref (Fin.last n) = U := by
        ext x
        simp only [pref, U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Fin.le_last i, hi⟩⟩
      have hA'_card_le : ∀ A' ∈ D', A'.card ≤ b (Fin.last n) := by
        intro A' hA'
        cases n with
        | zero =>
          have hU'e : U' = ∅ := by simp [U']
          have hA'e : A' = ∅ := Finset.subset_empty.mp (hU'e ▸ (Finset.mem_powerset.mp (Finset.mem_filter.mp hA').1))
          simp [hA'e]
        | succ m =>
          have hsub : A' ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hA').1
          have hU'pref : pref' (Fin.last m) = U' := by
            ext x
            simp only [pref', U', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Fin.le_last i, hi⟩⟩
          have h1 := (Finset.mem_filter.mp hA').2 (Fin.last m)
          rw [hU'pref, Finset.inter_eq_left.mpr hsub] at h1
          exact h1.trans (hmono (Fin.le_last _))
      by_cases hlast : (T (Fin.last n)).Nonempty
      · set Pairs : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
          D'.sigma (fun A' => (T (Fin.last n)).powerset.filter (fun B => B.card ≤ b (Fin.last n) - A'.card))
        have hbij : ∑ A ∈ D, (-1 : ℝ) ^ A.card =
            ∑ p ∈ Pairs, (-1 : ℝ) ^ (p.1 ∪ p.2).card := by
          symm
          refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
          · rintro ⟨A', B⟩ hp
            simp only [Pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
            obtain ⟨hA', hBsub, hBcard⟩ := hp
            have hA'sub : A' ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hA').1
            have hA'cond := (Finset.mem_filter.mp hA').2
            have hABdisj : Disjoint A' B := Disjoint.mono hA'sub hBsub hdisj_last
            simp only [D, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.union_subset_union hA'sub hBsub |>.trans (by rw [hU_eq]), fun j => ?_⟩
            refine Fin.lastCases ?_ ?_ j
            · rw [hpref_last, Finset.inter_eq_left.mpr (Finset.union_subset_union hA'sub hBsub |>.trans (by rw [hU_eq])),
                Finset.card_union_of_disjoint hABdisj]
              have := hA'_card_le A' hA'
              omega
            · intro k
              rw [hpref_cast k]
              have hBpref : Disjoint B (pref' k) := by
                refine Disjoint.mono hBsub ?_ hdisj_last.symm
                intro x hx
                simp only [pref', U', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                obtain ⟨i, _, hi⟩ := hx
                exact ⟨i, hi⟩
              rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hBpref, Finset.union_empty]
              exact hA'cond k
          · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
            simp only [Pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
            have hA₁ : A₁ ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hp₁.1).1
            have hA₂ : A₂ ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hp₂.1).1
            have hB₁ : B₁ ⊆ T (Fin.last n) := hp₁.2.1
            have hB₂ : B₂ ⊆ T (Fin.last n) := hp₂.2.1
            have h1 : A₁ = A₂ := by
              have := congrArg (· ∩ U') heq
              simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA₁,
                Finset.inter_eq_left.mpr hA₂,
                Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB₁ hdisj_last.symm),
                Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB₂ hdisj_last.symm),
                Finset.union_empty] at this
              exact this
            have h2 : B₁ = B₂ := by
              have := congrArg (· ∩ T (Fin.last n)) heq
              simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB₁,
                Finset.inter_eq_left.mpr hB₂,
                Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hA₁ hdisj_last),
                Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hA₂ hdisj_last),
                Finset.empty_union] at this
              exact this
            cases h1; cases h2; rfl
          · intro A hA
            simp only [D, Finset.mem_filter, Finset.mem_powerset] at hA
            obtain ⟨hAsub, hAcond⟩ := hA
            refine ⟨⟨A ∩ U', A ∩ T (Fin.last n)⟩, ?_, ?_⟩
            · simp only [Pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨?_, Finset.inter_subset_right, ?_⟩
              · simp only [D', Finset.mem_filter, Finset.mem_powerset]
                refine ⟨Finset.inter_subset_right, fun k => ?_⟩
                have hpref_sub : pref' k ⊆ U' := by
                  intro x hx
                  simp only [pref', U', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  obtain ⟨i, _, hi⟩ := hx; exact ⟨i, hi⟩
                rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hpref_sub, ← hpref_cast k]
                exact hAcond k.castSucc
              · have h1 := hAcond (Fin.last n)
                rw [hpref_last, Finset.inter_eq_left.mpr hAsub] at h1
                have hpart : (A ∩ U') ∪ (A ∩ T (Fin.last n)) = A := by
                  rw [← Finset.inter_union_distrib_left, ← hU_eq, Finset.inter_eq_left.mpr hAsub]
                have hdis : Disjoint (A ∩ U') (A ∩ T (Fin.last n)) :=
                  Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_last
                have hcard := Finset.card_union_of_disjoint hdis
                rw [hpart] at hcard
                omega
            · rw [← Finset.inter_union_distrib_left, ← hU_eq, Finset.inter_eq_left.mpr hAsub]
          · intro _ _; rfl
        rw [hbij, Finset.sum_sigma]
        refine Finset.sum_nonpos fun A' hA' => ?_
        have hA'sub : A' ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hA').1
        have hinner : ∑ B ∈ (T (Fin.last n)).powerset.filter (fun B => B.card ≤ b (Fin.last n) - A'.card),
            (-1 : ℝ) ^ (A' ∪ B).card =
            (-1 : ℝ) ^ A'.card *
              ∑ B ∈ (T (Fin.last n)).powerset.filter (fun B => B.card ≤ b (Fin.last n) - A'.card),
                (-1 : ℝ) ^ B.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hBsub : B ⊆ T (Fin.last n) := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
          rw [Finset.card_union_of_disjoint (Disjoint.mono hA'sub hBsub hdisj_last), pow_add]
        rw [hinner, alt_powerset_le_sum hlast]
        have hle := hA'_card_le A' hA'
        have hpow : (-1 : ℝ) ^ A'.card * (-1 : ℝ) ^ (b (Fin.last n) - A'.card) =
            (-1 : ℝ) ^ b (Fin.last n) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [← mul_assoc, hpow, (hodd (Fin.last n)).neg_one_pow]
        have hnn : (0 : ℝ) ≤ (Nat.choose ((T (Fin.last n)).card - 1) (b (Fin.last n) - A'.card) : ℝ) := by
          positivity
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hlast
        have hU_eq' : U = U' := by rw [hU_eq, hlast, Finset.union_empty]
        have hU'ne : U'.Nonempty := hU_eq' ▸ hUne
        have hDeq : D = D' := by
          ext A
          simp only [D, D', hU_eq', Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hsub, hcond⟩
            refine ⟨hsub, fun k => ?_⟩
            rw [← hpref_cast k]
            exact hcond k.castSucc
          · rintro ⟨hsub, hcond⟩
            refine ⟨hsub, fun j => ?_⟩
            refine Fin.lastCases ?_ ?_ j
            · rw [hpref_last, hU_eq', Finset.inter_eq_left.mpr hsub]
              exact hA'_card_le A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcond⟩)
            · intro k
              rw [hpref_cast k]
              exact hcond k
        rw [hDeq]
        exact (ih T' b' hdisj' hmono' hodd').2 hU'ne

-- ### Part 3: Sieve counting via CRT

private lemma card_modEq_range_bounds (X d r₀ : ℕ) (hd : 0 < d) (hr : r₀ < d) :
    |(↑((Finset.range X).filter (fun t => t ≡ r₀ [MOD d])).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  set F := (Finset.range X).filter (fun t => t ≡ r₀ [MOD d])
  have hlower : X / d ≤ F.card := by
    have hcard : (Finset.range (X / d)).card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun k => k * d + r₀) ?_ ?_
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        dsimp only
        refine ⟨?_, ?_⟩
        · have h1 : (k + 1) * d ≤ (X / d) * d := Nat.mul_le_mul_right d hk
          have h2 : (X / d) * d ≤ X := Nat.div_mul_le_self X d
          have : k * d + d = (k + 1) * d := by ring
          omega
        · rw [Nat.ModEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · intro k₁ _ k₂ _ heq
        dsimp only at heq
        have : k₁ * d = k₂ * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hd this
    simpa using hcard
  have hupper : F.card ≤ X / d + 1 := by
    have hcard : F.card ≤ (Finset.range (X / d + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => t / d) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        have : t / d ≤ X / d := Nat.div_le_div_right ht.1.le
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        have h1 : t₁ % d = r₀ := by
          have := ht₁.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at this
          exact this
        have h2 : t₂ % d = r₀ := by
          have := ht₂.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at this
          exact this
        have hd1 := Nat.div_add_mod t₁ d
        have hd2 := Nat.div_add_mod t₂ d
        rw [heq, h1] at hd1
        rw [h2] at hd2
        exact hd1.symm.trans hd2
    simpa using hcard
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self X d
  have hdiv_ge : (X : ℝ) / (d : ℝ) - 1 < ((X / d : ℕ) : ℝ) := by
    have hlt : X < (X / d + 1) * d := by
      have := Nat.lt_mul_div_succ X hd
      linarith
    have hltR : (X : ℝ) < ((X / d : ℕ) + 1 : ℝ) * (d : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ hdR).mpr hltR
    linarith
  have hloR : ((X / d : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hlower
  have hhiR : (F.card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by exact_mod_cast hupper
  rw [abs_le]
  constructor <;> linarith

private lemma crt_hits_count (X : ℕ) (a : ℕ → ℕ) {A : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) :
    |(↑((Finset.range X).filter (fun t => ∀ p ∈ A, t ≡ a p [MOD p])).card : ℝ) -
      (X : ℝ) / (∏ p ∈ A, (p : ℝ))| ≤ 1 := by
  have hs : ∀ p ∈ A, p ≠ 0 := fun p hp => (hA p hp).ne_zero
  have hpp : Set.Pairwise (A : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hA p hp) (hA q hq)).mpr hpq
  let cr := Nat.chineseRemainderOfFinset a id A hs hpp
  set r₀ := cr.val
  set d := ∏ p ∈ A, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hA p hp).pos
  have hr₀_lt : r₀ < d := Nat.chineseRemainderOfFinset_lt_prod a id hs hpp
  have hiff : ∀ t : ℕ, (∀ p ∈ A, t ≡ a p [MOD p]) ↔ t ≡ r₀ [MOD d] := by
    intro t
    constructor
    · intro ht
      have hdvd : ∀ p ∈ A, t ≡ r₀ [MOD p] := fun p hp => (ht p hp).trans (cr.property p hp).symm
      rw [Nat.modEq_iff_dvd] at *
      have hdZ : (d : ℤ) = ∏ p ∈ A, (p : ℤ) := by simp [d]
      rw [hdZ]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro p hp q hq hpq
        exact Int.isCoprime_iff_nat_coprime.mpr (hpp hp hq hpq)
      · intro p hp
        exact Nat.modEq_iff_dvd.mp (hdvd p hp)
    · intro ht p hp
      have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
      exact (ht.of_dvd hpd).trans (cr.property p hp)
  have hset : (Finset.range X).filter (fun t => ∀ p ∈ A, t ≡ a p [MOD p]) =
      (Finset.range X).filter (fun t => t ≡ r₀ [MOD d]) := by
    ext t
    simp only [Finset.mem_filter, hiff]
  rw [hset]
  have hprod : (∏ p ∈ A, (p : ℝ)) = (d : ℝ) := by
    simp [d]
  rw [hprod]
  exact card_modEq_range_bounds X d r₀ hd_pos hr₀_lt

private lemma brun_sieve_master (X : ℕ) (a : ℕ → ℕ) (r : ℕ)
    (Pblk : Fin r → Finset ℕ) (b : Fin r → ℕ)
    (hprime : ∀ i, ∀ p ∈ Pblk i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Pblk i) (Pblk j))
    (hmono : Monotone b)
    (hodd : ∀ j, Odd (b j)) :
    let P : Finset ℕ := Finset.univ.biUnion Pblk
    let Q : Fin r → Finset ℕ := fun j => (Finset.univ.filter (· ≤ j)).biUnion Pblk
    let D : Finset (Finset ℕ) := P.powerset.filter (fun A => ∀ j, (A ∩ Q j).card ≤ b j)
    let Surv : Finset ℕ := (Finset.range X).filter (fun t => ∀ p ∈ P, ¬ t ≡ a p [MOD p])
    (X : ℝ) * (∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)) - (D.card : ℝ) ≤
      (Surv.card : ℝ) := by
  intro P Q D Surv
  have hpoint : ∀ t ∈ Finset.range X,
      ∑ A ∈ D, (if ∀ p ∈ A, t ≡ a p [MOD p] then (-1 : ℝ) ^ A.card else 0) ≤
        if t ∈ Surv then (1 : ℝ) else 0 := by
    intro t ht
    set T : Fin r → Finset ℕ := fun i => (Pblk i).filter (fun p => t ≡ a p [MOD p])
    have hTdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j) :=
      fun i j hij => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj i j hij)
    set U : Finset ℕ := Finset.univ.biUnion T
    set Upref : Fin r → Finset ℕ := fun j => (Finset.univ.filter (· ≤ j)).biUnion T
    set Dt : Finset (Finset ℕ) := U.powerset.filter (fun A => ∀ j, (A ∩ Upref j).card ≤ b j)
    have hUeq : U = P.filter (fun p => t ≡ a p [MOD p]) := by
      ext p
      simp only [U, T, P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hm⟩; exact ⟨⟨i, hi⟩, hm⟩
      · rintro ⟨⟨i, hi⟩, hm⟩; exact ⟨i, hi, hm⟩
    have hUpref : ∀ j, Upref j = (Q j).filter (fun p => t ≡ a p [MOD p]) := by
      intro j; ext p
      simp only [Upref, T, Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hij, hi, hm⟩; exact ⟨⟨i, hij, hi⟩, hm⟩
      · rintro ⟨⟨i, hij, hi⟩, hm⟩; exact ⟨i, hij, hi, hm⟩
    have hDfilt : D.filter (fun A => ∀ p ∈ A, t ≡ a p [MOD p]) = Dt := by
      ext A
      simp only [D, Dt, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsub, hcond⟩, hmod⟩
        refine ⟨fun p hp => hUeq ▸ Finset.mem_filter.mpr ⟨hsub hp, hmod p hp⟩, fun j => ?_⟩
        have heq : A ∩ Upref j = A ∩ Q j := by
          ext p
          rw [hUpref j]
          simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun ⟨hpA, hpQ, _⟩ => ⟨hpA, hpQ⟩, fun ⟨hpA, hpQ⟩ => ⟨hpA, hpQ, hmod p hpA⟩⟩
        rw [heq]
        exact hcond j
      · rintro ⟨hsub, hcond⟩
        have hmod : ∀ p ∈ A, t ≡ a p [MOD p] := fun p hp => by
          have hpU : p ∈ P.filter (fun p => t ≡ a p [MOD p]) := hUeq ▸ hsub hp
          exact (Finset.mem_filter.mp hpU).2
        have hsubP : A ⊆ P := fun p hp => by
          have hpU : p ∈ P.filter (fun p => t ≡ a p [MOD p]) := hUeq ▸ hsub hp
          exact (Finset.mem_filter.mp hpU).1
        refine ⟨⟨hsubP, fun j => ?_⟩, hmod⟩
        have heq : A ∩ Q j = A ∩ Upref j := by
          ext p
          rw [hUpref j]
          simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun ⟨hpA, hpQ⟩ => ⟨hpA, hpQ, hmod p hpA⟩, fun ⟨hpA, hpQ, _⟩ => ⟨hpA, hpQ⟩⟩
        rw [heq]
        exact hcond j
    rw [← Finset.sum_filter, hDfilt]
    have hbrun := brun_lower_indicator r T b hTdisj hmono hodd
    by_cases hUempty : U = ∅
    · have htSurv : t ∈ Surv := by
        rw [Finset.mem_filter]
        refine ⟨ht, fun p hp hm => ?_⟩
        have : p ∈ U := hUeq ▸ Finset.mem_filter.mpr ⟨hp, hm⟩
        rw [hUempty] at this
        exact Finset.notMem_empty p this
      rw [if_pos htSurv, hbrun.1 hUempty]
    · have htNot : t ∉ Surv := by
        intro hS
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
        rw [hUeq, Finset.mem_filter] at hp
        exact (Finset.mem_filter.mp hS).2 p hp.1 hp.2
      rw [if_neg htNot]
      exact hbrun.2 (Finset.nonempty_iff_ne_empty.mpr hUempty)
  have hsum1 : ∑ t ∈ Finset.range X,
      ∑ A ∈ D, (if ∀ p ∈ A, t ≡ a p [MOD p] then (-1 : ℝ) ^ A.card else 0) ≤ (Surv.card : ℝ) := by
    calc ∑ t ∈ Finset.range X,
          ∑ A ∈ D, (if ∀ p ∈ A, t ≡ a p [MOD p] then (-1 : ℝ) ^ A.card else 0)
        ≤ ∑ t ∈ Finset.range X, (if t ∈ Surv then (1 : ℝ) else 0) := Finset.sum_le_sum hpoint
      _ = (Surv.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hsf : (Finset.range X).filter (· ∈ Surv) = Surv := by
            ext t
            simp only [Finset.mem_filter, Surv, and_iff_right_iff_imp]
            exact fun h => h.1
          rw [hsf, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm] at hsum1
  have hswap : ∀ A ∈ D,
      ∑ t ∈ Finset.range X, (if ∀ p ∈ A, t ≡ a p [MOD p] then (-1 : ℝ) ^ A.card else 0) =
        (-1 : ℝ) ^ A.card *
          (((Finset.range X).filter (fun t => ∀ p ∈ A, t ≡ a p [MOD p])).card : ℝ) := by
    intro A _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hswap] at hsum1
  have happrox : (X : ℝ) * (∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)) - (D.card : ℝ) ≤
      ∑ A ∈ D, (-1 : ℝ) ^ A.card *
        (((Finset.range X).filter (fun t => ∀ p ∈ A, t ≡ a p [MOD p])).card : ℝ) := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun A hA => ?_
    have hAprime : ∀ p ∈ A, p.Prime := by
      intro p hp
      have hpP : p ∈ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp
      simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and] at hpP
      obtain ⟨i, hi⟩ := hpP
      exact hprime i p hi
    have hcrt := crt_hits_count X a hAprime
    rw [abs_le] at hcrt
    have hsign : |(-1 : ℝ) ^ A.card| = 1 := by simp
    set c : ℝ := (((Finset.range X).filter (fun t => ∀ p ∈ A, t ≡ a p [MOD p])).card : ℝ)
    set m : ℝ := (X : ℝ) / ∏ p ∈ A, (p : ℝ)
    have hdiff : (-1 : ℝ) ^ A.card * m - (-1 : ℝ) ^ A.card * c ≤ 1 := by
      calc (-1 : ℝ) ^ A.card * m - (-1 : ℝ) ^ A.card * c
          = (-1 : ℝ) ^ A.card * (m - c) := by ring
        _ ≤ |(-1 : ℝ) ^ A.card * (m - c)| := le_abs_self _
        _ = |(-1 : ℝ) ^ A.card| * |m - c| := abs_mul _ _
        _ = |c - m| := by rw [hsign, one_mul, abs_sub_comm]
        _ ≤ 1 := abs_le.mpr hcrt
    have hmul : (X : ℝ) * ((-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)) = (-1 : ℝ) ^ A.card * m := by
      simp only [m]; ring
    linarith
  exact happrox.trans hsum1

-- ### Part 4: Elementary algebraic & numerical bounds for main term and error term

private lemma prod_one_sub_eq_powerset_sum (S : Finset ℕ) :
    ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) := by
  have h := Finset.prod_add (fun p : ℕ => -(1 : ℝ) / (p : ℝ)) (fun _ => (1 : ℝ)) S
  have hlhs : ∏ p ∈ S, (-(1 : ℝ) / (p : ℝ) + 1) = ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [hlhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Finset.prod_const_one, mul_one]
  have hneg : ∀ p ∈ A, -(1 : ℝ) / (p : ℝ) = (-1 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun _ _ => by ring
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]

private lemma factorial_mul_sum_powersetCard_le {Q : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ p ∈ Q, 0 ≤ f p) :
    ∀ k : ℕ, (k.factorial : ℝ) * ∑ B ∈ Q.powersetCard k, ∏ p ∈ B, f p ≤
      (∑ p ∈ Q, f p) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * ∑ B ∈ Q.powersetCard (m + 1), ∏ p ∈ B, f p ≤
        (∑ p ∈ Q, f p) * ∑ B ∈ Q.powersetCard m, ∏ p ∈ B, f p := by
      have h1 : ((m + 1 : ℕ) : ℝ) * ∑ B ∈ Q.powersetCard (m + 1), ∏ p ∈ B, f p =
          ∑ B ∈ Q.powersetCard (m + 1), ∑ p ∈ B, f p * ∏ q ∈ B.erase p, f q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hcard : B.card = m + 1 := (Finset.mem_powersetCard.mp hB).2
        have hprod : ∀ p ∈ B, f p * ∏ q ∈ B.erase p, f q = ∏ q ∈ B, f q :=
          fun p hp => Finset.mul_prod_erase B f hp
        rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul, hcard]
      have h2 : ∑ B ∈ Q.powersetCard (m + 1), ∑ p ∈ B, f p * ∏ q ∈ B.erase p, f q =
          ∑ p ∈ Q, f p * ∑ B' ∈ (Q.erase p).powersetCard m, ∏ q ∈ B', f q := by
        have hA : ∑ B ∈ Q.powersetCard (m + 1), ∑ p ∈ B, f p * ∏ q ∈ B.erase p, f q =
            ∑ B ∈ Q.powersetCard (m + 1), ∑ p ∈ Q, if p ∈ B then f p * ∏ q ∈ B.erase p, f q else 0 := by
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hB).1]
        rw [hA, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun B _ => B.erase p) ?_ ?_ ?_ ?_
        · intro B hB
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
          refine ⟨fun q hq => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, hB.1.1 (Finset.mem_erase.mp hq).2⟩, ?_⟩
          rw [Finset.card_erase_of_mem hB.2, hB.1.2]; omega
        · intro B₁ hB₁ B₂ hB₂ heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hB₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hB₂).2, heq]
        · intro B' hB'
          simp only [Finset.mem_powersetCard] at hB'
          have hpnot : p ∉ B' := fun h => (Finset.mem_erase.mp (hB'.1 h)).1 rfl
          refine ⟨insert p B', ?_, Finset.erase_insert hpnot⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
          exact ⟨Finset.insert_subset hp (hB'.1.trans (Finset.erase_subset p Q)),
            by rw [Finset.card_insert_of_notMem hpnot, hB'.2]⟩
        · intro _ _; rfl
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf p hp)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact Finset.powersetCard_mono (Finset.erase_subset p Q)
      · intro B' hB' _
        exact Finset.prod_nonneg fun q hq => hf q ((Finset.mem_powersetCard.mp hB').1 hq)
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, mul_assoc, pow_succ']
    calc ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * ∑ B ∈ Q.powersetCard (m + 1), ∏ p ∈ B, f p)
        = (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * ∑ B ∈ Q.powersetCard (m + 1), ∏ p ∈ B, f p) := by ring
      _ ≤ (m.factorial : ℝ) * ((∑ p ∈ Q, f p) * ∑ B ∈ Q.powersetCard m, ∏ p ∈ B, f p) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ p ∈ Q, f p) * ((m.factorial : ℝ) * ∑ B ∈ Q.powersetCard m, ∏ p ∈ B, f p) := by ring
      _ ≤ (∑ p ∈ Q, f p) * (∑ p ∈ Q, f p) ^ m :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

private lemma sum_tail_powerset_le {Q : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ Q, 0 ≤ f p)
    {S : ℝ} (hS : ∑ p ∈ Q, f p ≤ S) {m : ℕ} (hm : 1 ≤ m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hSρ : S / (m : ℝ) ≤ ρ) :
    ∑ B ∈ Q.powerset.filter (fun B => m ≤ B.card), ∏ p ∈ B, f p ≤
      (S ^ m / (m.factorial : ℝ)) / (1 - ρ) := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg hf).trans hS
  have hmaps : ∀ B ∈ Q.powerset.filter (fun B => m ≤ B.card), B.card ∈ Finset.Icc m Q.card := by
    intro B hB
    rw [Finset.mem_Icc]
    have h1 := Finset.mem_filter.mp hB
    exact ⟨h1.2, Finset.card_le_card (Finset.mem_powerset.mp h1.1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ Finset.Icc m Q.card,
      ∑ B ∈ (Q.powerset.filter (fun B => m ≤ B.card)).filter (fun B => B.card = k),
          ∏ p ∈ B, f p ≤ S ^ k / (k.factorial : ℝ) := by
    intro k hk
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hset : (Q.powerset.filter (fun B => m ≤ B.card)).filter (fun B => B.card = k) =
        Q.powersetCard k := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
      · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, hmk⟩, rfl⟩
    rw [hset]
    have h1 := factorial_mul_sum_powersetCard_le hf k
    have h2 : (∑ p ∈ Q, f p) ^ k ≤ S ^ k := pow_le_pow_left₀ (Finset.sum_nonneg hf) hS k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rw [le_div_iff₀' hfac_pos]
    exact h1.trans h2
  have hbound : ∀ k ∈ Finset.Icc m Q.card,
      S ^ k / (k.factorial : ℝ) ≤ (S ^ m / (m.factorial : ℝ)) * ρ ^ (k - m) := by
    intro k hk
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [Nat.add_sub_cancel_left]
    clear hk hmk
    induction t with
    | zero => simp
    | succ s ihs =>
      rw [← Nat.add_assoc, pow_succ, pow_succ, Nat.factorial_succ]
      have hdiv : S / ((m + s + 1 : ℕ) : ℝ) ≤ ρ := by
        have hle : (m : ℝ) ≤ ((m + s + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + s + 1 by omega)
        exact (div_le_div_of_nonneg_left hS0 (by exact_mod_cast hm) hle).trans hSρ
      have hrearr : S ^ (m + s) * S / ((((m + s + 1 : ℕ) * (m + s).factorial : ℕ) : ℝ)) =
          (S ^ (m + s) / ((m + s).factorial : ℝ)) * (S / ((m + s + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_mul]; ring
      rw [hrearr]
      calc (S ^ (m + s) / ((m + s).factorial : ℝ)) * (S / ((m + s + 1 : ℕ) : ℝ))
          ≤ ((S ^ m / (m.factorial : ℝ)) * ρ ^ s) * ρ :=
            mul_le_mul ihs hdiv (by positivity) (by positivity)
        _ = (S ^ m / (m.factorial : ℝ)) * (ρ ^ s * ρ) := by ring
  calc ∑ k ∈ Finset.Icc m Q.card,
        ∑ B ∈ (Q.powerset.filter (fun B => m ≤ B.card)).filter (fun B => B.card = k),
          ∏ p ∈ B, f p
      ≤ ∑ k ∈ Finset.Icc m Q.card, S ^ k / (k.factorial : ℝ) := Finset.sum_le_sum hfib
    _ ≤ ∑ k ∈ Finset.Icc m Q.card, (S ^ m / (m.factorial : ℝ)) * ρ ^ (k - m) :=
        Finset.sum_le_sum hbound
    _ = (S ^ m / (m.factorial : ℝ)) * ∑ k ∈ Finset.Icc m Q.card, ρ ^ (k - m) := by
        rw [← Finset.mul_sum]
    _ ≤ (S ^ m / (m.factorial : ℝ)) * (1 / (1 - ρ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hmq : m ≤ Q.card
        · have hshift : ∑ k ∈ Finset.Icc m Q.card, ρ ^ (k - m) =
              ∑ t ∈ Finset.range (Q.card - m + 1), ρ ^ t := by
            refine Finset.sum_bij (fun k _ => k - m) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_Icc] at hk
              rw [Finset.mem_range]
              omega
            · intro k₁ hk₁ k₂ hk₂ heq
              rw [Finset.mem_Icc] at hk₁ hk₂
              omega
            · intro t ht
              rw [Finset.mem_range] at ht
              refine ⟨m + t, ?_, Nat.add_sub_cancel_left m t⟩
              rw [Finset.mem_Icc]
              omega
            · intro _ _; rfl
          rw [hshift, geom_sum_eq hρ1.ne]
          have h1ρ : 0 < 1 - ρ := by linarith
          have hpow0 : 0 ≤ ρ ^ (Q.card - m + 1) := pow_nonneg hρ0 _
          have : (ρ ^ (Q.card - m + 1) - 1) / (ρ - 1) = (1 - ρ ^ (Q.card - m + 1)) / (1 - ρ) := by
            have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne
            have hne2 : 1 - ρ ≠ 0 := h1ρ.ne'
            field_simp; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) h1ρ.le
        · have hempty : Finset.Icc m Q.card = ∅ := Finset.Icc_eq_empty hmq
          rw [hempty, Finset.sum_empty]
          exact div_nonneg zero_le_one (by linarith)
    _ = (S ^ m / (m.factorial : ℝ)) / (1 - ρ) := by ring

private noncomputable def brunTerm (m : ℕ) : ℝ :=
  (5 / 3 : ℝ) ^ m * (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) / ((2 * m).factorial : ℝ))

private lemma exp_two_lt : Real.exp 2 < 739 / 100 := by
  have h1 : Real.exp 1 < 27183 / 10000 :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

private lemma brunTerm_ratio {m : ℕ} (hm : 7 ≤ m) :
    brunTerm (m + 1) ≤ (86 / 100 : ℝ) * brunTerm m := by
  unfold brunTerm
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hfac : ((2 * (m + 1)).factorial : ℝ) =
      ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hexp_pow : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) ≤ Real.exp 2 := by
    have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
      push_cast; field_simp
    have h2 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      have := Real.add_one_le_exp (1 / (m : ℝ))
      linarith
    have h3 : (1 + 1 / (m : ℝ)) ^ (2 * m) ≤ (Real.exp (1 / (m : ℝ))) ^ (2 * m) :=
      pow_le_pow_left₀ (by positivity) h2 (2 * m)
    rw [h1]
    refine h3.trans ?_
    rw [← Real.exp_nat_mul]
    have h4 : ((2 * m : ℕ) : ℝ) * (1 / (m : ℝ)) = 2 := by
      push_cast; field_simp
    rw [h4]
  have hpow_split :
      ((5115 / 10000 : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) =
        ((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) *
          (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) *
            ((5115 / 10000 : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have hcan : (m : ℝ) ^ (2 * m) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) =
        ((m + 1 : ℕ) : ℝ) ^ (2 * m) := by
      rw [← mul_pow, mul_div_cancel₀ _ hm_pos.ne']
    calc ((5115 / 10000 : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1))
        = (5115 / 10000 : ℝ) ^ (2 * m) * ((m + 1 : ℕ) : ℝ) ^ (2 * m) *
            ((5115 / 10000 : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, mul_pow, mul_pow]
      _ = (5115 / 10000 : ℝ) ^ (2 * m) * ((m : ℝ) ^ (2 * m) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m)) *
            ((5115 / 10000 : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by rw [hcan]
      _ = _ := by rw [mul_pow]; ring
  have hfrac : ((m + 1 : ℕ) : ℝ) ^ 2 / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) ≤ 8 / 30 := by
    have hd : 0 < ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hd]
    push_cast
    nlinarith
  have hnum : (5 / 3 : ℝ) * (739 / 100) * (5115 / 10000) ^ 2 * (8 / 30) ≤ 86 / 100 := by
    norm_num
  have hmain_pos : 0 ≤ (5 / 3 : ℝ) ^ m *
      (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by positivity
  rw [pow_succ, hpow_split, hfac]
  have hrearr :
      (5 / 3 : ℝ) ^ m * (5 / 3 : ℝ) *
        (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) *
          (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) *
            ((5115 / 10000 : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) /
          (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ))) =
      ((5 / 3 : ℝ) ^ m * (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) / ((2 * m).factorial : ℝ))) *
        ((5 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) * (5115 / 10000 : ℝ) ^ 2 *
          (((m + 1 : ℕ) : ℝ) ^ 2 / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)))) := by
    ring
  rw [hrearr]
  have hcoeff : (5 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) * (5115 / 10000 : ℝ) ^ 2 *
      (((m + 1 : ℕ) : ℝ) ^ 2 / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ))) ≤ 86 / 100 := by
    have h1 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) ≤ 739 / 100 :=
      hexp_pow.trans exp_two_lt.le
    calc (5 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) * (5115 / 10000 : ℝ) ^ 2 *
            (((m + 1 : ℕ) : ℝ) ^ 2 / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)))
        ≤ (5 / 3 : ℝ) * (739 / 100) * (5115 / 10000 : ℝ) ^ 2 * (8 / 30) := by
          gcongr
      _ ≤ 86 / 100 := hnum
  calc ((5 / 3 : ℝ) ^ m * (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) / ((2 * m).factorial : ℝ))) *
        ((5 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (2 * m) * (5115 / 10000 : ℝ) ^ 2 *
          (((m + 1 : ℕ) : ℝ) ^ 2 / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ))))
      ≤ ((5 / 3 : ℝ) ^ m * (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) / ((2 * m).factorial : ℝ))) *
          (86 / 100) := mul_le_mul_of_nonneg_left hcoeff hmain_pos
    _ = (86 / 100 : ℝ) * ((5 / 3 : ℝ) ^ m *
          (((5115 / 10000 : ℝ) * (m : ℝ)) ^ (2 * m) / ((2 * m).factorial : ℝ))) := by ring

private lemma brunTerm_tail_le (t : ℕ) :
    brunTerm (7 + t) ≤ brunTerm 7 * (86 / 100 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, pow_succ]
    calc brunTerm (7 + s + 1)
        ≤ (86 / 100 : ℝ) * brunTerm (7 + s) := brunTerm_ratio (by omega)
      _ ≤ (86 / 100 : ℝ) * (brunTerm 7 * (86 / 100 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = brunTerm 7 * ((86 / 100 : ℝ) ^ s * (86 / 100 : ℝ)) := by ring

private lemma sum_brunTerm_le (r : ℕ) :
    (1001 / 1000 : ℝ) / (1 - 5115 / 20000) * (∑ j ∈ Finset.range r, brunTerm (j + 1)) ≤ 98 / 100 := by
  have hsum_le : ∑ j ∈ Finset.range r, brunTerm (j + 1) ≤
      (brunTerm 1 + brunTerm 2 + brunTerm 3 + brunTerm 4 + brunTerm 5 + brunTerm 6) +
        brunTerm 7 / (1 - 86 / 100 : ℝ) := by
    have hsplit : ∑ j ∈ Finset.range r, brunTerm (j + 1) ≤
        (∑ j ∈ Finset.range 6, brunTerm (j + 1)) +
          ∑ j ∈ (Finset.range r).filter (fun j => 6 ≤ j), brunTerm (j + 1) := by
      have h1 : ∑ j ∈ Finset.range r, brunTerm (j + 1) =
          (∑ j ∈ (Finset.range r).filter (fun j => j < 6), brunTerm (j + 1)) +
            ∑ j ∈ (Finset.range r).filter (fun j => ¬ j < 6), brunTerm (j + 1) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      have hle1 : ∑ j ∈ (Finset.range r).filter (fun j => j < 6), brunTerm (j + 1) ≤
          ∑ j ∈ Finset.range 6, brunTerm (j + 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold brunTerm; positivity)
        intro j hj
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hj).2
      have heq2 : (Finset.range r).filter (fun j => ¬ j < 6) =
          (Finset.range r).filter (fun j => 6 ≤ j) := by
        ext j; simp only [Finset.mem_filter, not_lt]
      rw [heq2]
      linarith
    have hhead : ∑ j ∈ Finset.range 6, brunTerm (j + 1) =
        brunTerm 1 + brunTerm 2 + brunTerm 3 + brunTerm 4 + brunTerm 5 + brunTerm 6 := by
      simp [Finset.sum_range_succ]
    have htail : ∑ j ∈ (Finset.range r).filter (fun j => 6 ≤ j), brunTerm (j + 1) ≤
        brunTerm 7 / (1 - 86 / 100 : ℝ) := by
      by_cases hr6 : r ≤ 6
      · have hempty : (Finset.range r).filter (fun j => 6 ≤ j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          omega
        rw [hempty, Finset.sum_empty]
        unfold brunTerm
        positivity
      · have hbij : ∑ j ∈ (Finset.range r).filter (fun j => 6 ≤ j), brunTerm (j + 1) =
            ∑ t ∈ Finset.range (r - 6), brunTerm (7 + t) := by
          refine Finset.sum_bij (fun j _ => j - 6) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter, Finset.mem_range] at hj
            rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            rw [Finset.mem_filter] at hj₁ hj₂; omega
          · intro t ht
            rw [Finset.mem_range] at ht
            refine ⟨6 + t, ?_, Nat.add_sub_cancel_left 6 t⟩
            rw [Finset.mem_filter, Finset.mem_range]; omega
          · intro j hj
            rw [Finset.mem_filter] at hj
            congr 1; omega
        rw [hbij]
        calc ∑ t ∈ Finset.range (r - 6), brunTerm (7 + t)
            ≤ ∑ t ∈ Finset.range (r - 6), brunTerm 7 * (86 / 100 : ℝ) ^ t :=
              Finset.sum_le_sum fun t _ => brunTerm_tail_le t
          _ = brunTerm 7 * ∑ t ∈ Finset.range (r - 6), (86 / 100 : ℝ) ^ t := by
              rw [← Finset.mul_sum]
          _ ≤ brunTerm 7 * (1 / (1 - 86 / 100 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by unfold brunTerm; positivity)
              rw [geom_sum_eq (by norm_num)]
              have hnn : (0 : ℝ) ≤ (86 / 100 : ℝ) ^ (r - 6) := by positivity
              have : ((86 / 100 : ℝ) ^ (r - 6) - 1) / ((86 / 100 : ℝ) - 1) =
                  (1 - (86 / 100 : ℝ) ^ (r - 6)) / (1 - 86 / 100 : ℝ) := by ring
              rw [this]
              exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
          _ = brunTerm 7 / (1 - 86 / 100 : ℝ) := by ring
    linarith
  have hfac_pos : (0 : ℝ) ≤ (1001 / 1000 : ℝ) / (1 - 5115 / 20000) := by norm_num
  have hnum : (1001 / 1000 : ℝ) / (1 - 5115 / 20000) *
      ((brunTerm 1 + brunTerm 2 + brunTerm 3 + brunTerm 4 + brunTerm 5 + brunTerm 6) +
        brunTerm 7 / (1 - 86 / 100 : ℝ)) ≤ 98 / 100 := by
    unfold brunTerm
    norm_num [Nat.factorial]
  exact (mul_le_mul_of_nonneg_left hsum_le hfac_pos).trans hnum

private lemma log_five_thirds_le : Real.log (5 / 3 : ℝ) ≤ 5109 / 10000 := by
  have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5109 / 10000 by norm_num) 6
  have h2 : (5 / 3 : ℝ) ≤ Real.exp (5109 / 10000) := by
    have hsum : (5 / 3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (5109 / 10000 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hsum.trans h1
  calc Real.log (5 / 3 : ℝ)
      ≤ Real.log (Real.exp (5109 / 10000)) := Real.log_le_log (by norm_num) h2
    _ = 5109 / 10000 := Real.log_exp _

private lemma exp_le_inv_one_sub {t : ℝ} (ht1 : t < 1) :
    Real.exp t ≤ (1 - t)⁻¹ := by
  have h1t : 0 < 1 - t := by linarith
  rw [← one_div, le_div_iff₀ h1t]
  have h1 := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
    linarith
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  exact h2

private lemma prod_primes_inj {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (heq : ∏ p ∈ A, p = ∏ p ∈ B, p) : A = B := by
  ext p
  constructor
  · intro hpA
    have hpr := hA p hpA
    have hdvd : p ∣ ∏ q ∈ B, q := heq ▸ Finset.dvd_prod_of_mem id hpA
    obtain ⟨q, hqB, hpq⟩ := hpr.prime.dvd_finsetProd_iff id |>.mp hdvd
    have hqpr := hB q hqB
    rcases hqpr.eq_one_or_self_of_dvd p hpq with h1 | rfl
    · exact False.elim (hpr.ne_one h1)
    · exact hqB
  · intro hpB
    have hpr := hB p hpB
    have hdvd : p ∣ ∏ q ∈ A, q := heq.symm ▸ Finset.dvd_prod_of_mem id hpB
    obtain ⟨q, hqA, hpq⟩ := hpr.prime.dvd_finsetProd_iff id |>.mp hdvd
    have hqpr := hA q hqA
    rcases hqpr.eq_one_or_self_of_dvd p hpq with h1 | rfl
    · exact False.elim (hpr.ne_one h1)
    · exact hqA

private lemma sbp_geom_bound :
    ∀ (r : ℕ) (s : ℕ → ℕ),
      (∀ j < r, ∑ i ∈ Finset.range (j + 1), s i ≤ 2 * j + 1) →
      ∑ i ∈ Finset.range r, (s i : ℝ) * (3 / 5 : ℝ) ^ i ≤ 4 := by
  intro r s hcond
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · set S : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), (s i : ℝ)
    have hident : ∀ m : ℕ, 1 ≤ m →
        ∑ i ∈ Finset.range m, (s i : ℝ) * (3 / 5 : ℝ) ^ i =
          S (m - 1) * (3 / 5 : ℝ) ^ (m - 1) +
            ∑ j ∈ Finset.range (m - 1), S j * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ihk =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [S]
        · rw [Finset.sum_range_succ, ihk (by omega)]
          have hk1 : k - 1 + 1 = k := by omega
          have hSk : S k = S (k - 1) + (s k : ℝ) := by
            simp only [S]
            rw [Finset.sum_range_succ, hk1]
          rw [Nat.add_sub_cancel]
          have hsplit : ∑ j ∈ Finset.range k, S j * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1)) =
              (∑ j ∈ Finset.range (k - 1), S j * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1))) +
                S (k - 1) * ((3 / 5 : ℝ) ^ (k - 1) - (3 / 5 : ℝ) ^ k) := by
            conv_lhs => rw [← hk1]
            rw [Finset.sum_range_succ, hk1]
          rw [hsplit, hSk]
          ring
    have hlin : ∀ m : ℕ, 1 ≤ m →
        ((2 * (m - 1) + 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ (m - 1) +
          ∑ j ∈ Finset.range (m - 1),
            ((2 * j + 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1)) =
        2 * (∑ j ∈ Finset.range m, (3 / 5 : ℝ) ^ j) - 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ihk =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp; ring
        · have hk1 : k - 1 + 1 = k := by omega
          rw [Nat.add_sub_cancel, Finset.sum_range_succ (fun j => (3 / 5 : ℝ) ^ j)]
          have hprev := ihk (by omega)
          have hsplit : ∑ j ∈ Finset.range k,
              ((2 * j + 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1)) =
              (∑ j ∈ Finset.range (k - 1),
                ((2 * j + 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1))) +
              ((2 * (k - 1) + 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ (k - 1) - (3 / 5 : ℝ) ^ k) := by
            conv_lhs => rw [← hk1]
            rw [Finset.sum_range_succ, hk1]
          rw [hsplit]
          have hcast : ((2 * k + 1 : ℕ) : ℝ) = ((2 * (k - 1) + 1 : ℕ) : ℝ) + 2 := by
            have : 2 * k + 1 = (2 * (k - 1) + 1) + 2 := by omega
            exact_mod_cast this
          rw [hcast]
          linarith
    rw [hident r (by omega)]
    have h1 : S (r - 1) * (3 / 5 : ℝ) ^ (r - 1) ≤
        ((2 * (r - 1) + 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ (r - 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := hcond (r - 1) (by omega)
      simp only [S]
      exact_mod_cast this
    have h2 : ∑ j ∈ Finset.range (r - 1), S j * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1)) ≤
        ∑ j ∈ Finset.range (r - 1),
          ((2 * j + 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjr : j < r := by rw [Finset.mem_range] at hj; omega
      have hdiff : 0 ≤ (3 / 5 : ℝ) ^ j - (3 / 5 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        have hnn : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ j := by positivity
        linarith
      refine mul_le_mul_of_nonneg_right ?_ hdiff
      simp only [S]
      exact_mod_cast hcond j hjr
    have h3 := hlin r (by omega)
    have hgeom : ∑ j ∈ Finset.range r, (3 / 5 : ℝ) ^ j ≤ 5 / 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hnn : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ r := by positivity
      have heq : ((3 / 5 : ℝ) ^ r - 1) / (3 / 5 - 1) = (5 / 2 : ℝ) * (1 - (3 / 5 : ℝ) ^ r) := by ring
      linarith
    linarith

-- ### Part 5: Brun sieve for primes in `(y₀, z]`

private lemma exists_y₀ : ∃ y₀ : ℕ, 2 ^ 18 ≤ y₀ ∧ (13800 : ℝ) < Real.log (y₀ : ℝ) := by
  refine ⟨(2 ^ 100) ^ 200, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 18 ≤ 100))
      (Nat.le_self_pow (by decide : 200 ≠ 0) (2 ^ 100))
  · rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
    have h2 := Real.log_two_gt_d9
    push_cast
    linarith

private lemma brun_large_primes_lower (y₀ : ℕ) (hy₀_ge : 2 ^ 18 ≤ y₀)
    (hlogy₀ : (13800 : ℝ) < Real.log (y₀ : ℝ)) (X' z : ℕ) (hz : y₀ < z) (a' : ℕ → ℕ) :
    let P := (Finset.Ioc y₀ z).filter Nat.Prime
    (X' : ℝ) / (100 * Real.log (z : ℝ)) - ((z ^ 4 : ℕ) : ℝ) ≤
      (((Finset.range X').filter (fun t => ∀ p ∈ P, ¬ t ≡ a' p [MOD p])).card : ℝ) := by
  intro P
  have hy2 : 2 ≤ y₀ := le_trans (by norm_num) hy₀_ge
  have hyR : (200000 : ℝ) < (y₀ : ℝ) := by
    have : (262144 : ℕ) ≤ y₀ := by simpa using hy₀_ge
    have hR : (262144 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast this
    linarith
  have hlogz_gt : Real.log (y₀ : ℝ) < Real.log (z : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hz)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  -- Choose smallest r ≥ 1 such that (log z) * (3/5)^r ≤ log y₀
  have hex_r : ∃ k : ℕ, Real.log (z : ℝ) * (3 / 5 : ℝ) ^ k ≤ Real.log (y₀ : ℝ) := by
    have htend : Filter.Tendsto (fun k : ℕ => Real.log (z : ℝ) * (3 / 5 : ℝ) ^ k)
        Filter.atTop (nhds (Real.log (z : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    have hev := htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < Real.log (y₀ : ℝ)))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, hk.le⟩
  classical
  set r : ℕ := Nat.find hex_r
  have hr_spec : Real.log (z : ℝ) * (3 / 5 : ℝ) ^ r ≤ Real.log (y₀ : ℝ) := Nat.find_spec hex_r
  have hr_pos : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, mul_one] at hr_spec
    linarith
  have hr_min : ∀ k < r, Real.log (y₀ : ℝ) < Real.log (z : ℝ) * (3 / 5 : ℝ) ^ k :=
    fun k hk => lt_of_not_ge (Nat.find_min hex_r hk)
  let L : ℕ → ℝ := fun k => Real.log (z : ℝ) * (3 / 5 : ℝ) ^ k
  let c : ℕ → ℝ := fun k => if k < r then Real.exp (L k) else (y₀ : ℝ)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hc_zero : c 0 = (z : ℝ) := by
    have h0r : 0 < r := by omega
    simp only [c, L, h0r, ↓reduceIte, pow_zero, mul_one]
    exact Real.exp_log hz_pos
  have hc_r : c r = (y₀ : ℝ) := by simp [c]
  have hc_ge_y₀ : ∀ k, (y₀ : ℝ) ≤ c k := by
    intro k
    simp only [c]
    split_ifs with hk
    · have h1 := hr_min k hk
      calc (y₀ : ℝ) = Real.exp (Real.log (y₀ : ℝ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (L k) := Real.exp_le_exp.mpr h1.le
    · exact le_rfl
  have hc_anti : ∀ k < r, c (k + 1) < c k := by
    intro k hk
    simp only [c, hk, ↓reduceIte]
    split_ifs with hk1
    · refine Real.exp_lt_exp.mpr ?_
      simp only [L, pow_succ]
      have : 0 < Real.log (z : ℝ) * (3 / 5 : ℝ) ^ k := by positivity
      linarith
    · calc (y₀ : ℝ) = Real.exp (Real.log (y₀ : ℝ)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (L k) := Real.exp_lt_exp.mpr (hr_min k hk)
  have hc_strictAnti : ∀ {i j : ℕ}, i < j → j ≤ r → c j < c i := by
    intro i j hij hjr
    induction j with
    | zero => omega
    | succ m ihm =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hc_anti i (by omega)
      · exact (hc_anti m (by omega)).trans (ihm hlt (by omega))
  -- Partition P into r blocks
  let Pblk : Fin r → Finset ℕ :=
    fun i => P.filter (fun p => c (i.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ c i.val)
  let Q : Fin r → Finset ℕ := fun j => (Finset.univ.filter (· ≤ j)).biUnion Pblk
  let b : Fin r → ℕ := fun j => 2 * j.val + 1
  have hPblk_disj : ∀ i j : Fin r, i ≠ j → Disjoint (Pblk i) (Pblk j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := (Finset.mem_filter.mp hpi).2
    have h2 := (Finset.mem_filter.mp hpj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : c j.val ≤ c (i.val + 1) := by
        rcases eq_or_lt_of_le (show i.val + 1 ≤ j.val by omega) with heq | hlt2
        · rw [heq]
        · exact (hc_strictAnti hlt2 j.isLt.le).le
      linarith
    · have hle : c i.val ≤ c (j.val + 1) := by
        rcases eq_or_lt_of_le (show j.val + 1 ≤ i.val by omega) with heq | hlt2
        · rw [heq]
        · exact (hc_strictAnti hlt2 i.isLt.le).le
      linarith
  have hPblk_union : Finset.univ.biUnion Pblk = P := by
    ext p
    simp only [Pblk, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hpP, _⟩; exact hpP
    · intro hpP
      have hpIoc := (Finset.mem_filter.mp hpP).1
      have hp_gt : c r < (p : ℝ) := by
        rw [hc_r]; exact_mod_cast (Finset.mem_Ioc.mp hpIoc).1
      have hp_le : (p : ℝ) ≤ c 0 := by
        rw [hc_zero]; exact_mod_cast (Finset.mem_Ioc.mp hpIoc).2
      have hex : ∃ k, c k < (p : ℝ) := ⟨r, hp_gt⟩
      set k := Nat.find hex
      have hk_lt : c k < (p : ℝ) := Nat.find_spec hex
      have hk_le_r : k ≤ r := Nat.find_min' hex hp_gt
      have hk_pos : 1 ≤ k := by
        by_contra h
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_lt
        linarith
      have hprev : (p : ℝ) ≤ c (k - 1) := not_lt.mp (Nat.find_min hex (by omega))
      refine ⟨⟨k - 1, by omega⟩, hpP, ?_, hprev⟩
      have hsucc : k - 1 + 1 = k := by omega
      rw [hsucc]
      exact hk_lt
  have hQ_eq : ∀ j : Fin r, Q j = P.filter (fun p : ℕ => c (j.val + 1) < (p : ℝ)) := by
    intro j
    ext p
    simp only [Q, Pblk, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hij, hpP, hgt, _⟩
      refine ⟨hpP, ?_⟩
      have hle : c (j.val + 1) ≤ c (i.val + 1) := by
        rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp hij) with heq | hlt
        · rw [heq]
        · exact (hc_strictAnti (Nat.add_lt_add_right hlt 1) (Nat.succ_le_of_lt j.isLt)).le
      linarith
    · rintro ⟨hpP, hgt⟩
      have hpU : p ∈ Finset.univ.biUnion Pblk := hPblk_union.symm ▸ hpP
      simp only [Pblk, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hpU
      obtain ⟨i, _, hi1, hi2⟩ := hpU
      refine ⟨i, ?_, hpP, hi1, hi2⟩
      by_contra hnot
      have hji : j.val + 1 ≤ i.val := by
        have := Fin.lt_def.mp (not_le.mp hnot)
        omega
      have hle : c i.val ≤ c (j.val + 1) := by
        rcases eq_or_lt_of_le hji with heq | hlt
        · rw [heq]
        · exact (hc_strictAnti hlt i.isLt.le).le
      linarith
  have hPblk_prime : ∀ i : Fin r, ∀ p ∈ Pblk i, p.Prime :=
    fun i p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hb_mono : Monotone b := fun i j hij => by
    simp only [b]; have := Fin.le_iff_val_le_val.mp hij; omega
  have hb_odd : ∀ j : Fin r, Odd (b j) := fun j => ⟨j.val, by simp [b]⟩
  -- Apply master sieve lemma
  set D : Finset (Finset ℕ) := P.powerset.filter (fun A => ∀ j : Fin r, (A ∩ Q j).card ≤ b j)
  have hmaster := brun_sieve_master X' a' r Pblk b hPblk_prime hPblk_disj hb_mono hb_odd
  dsimp only at hmaster
  rw [hPblk_union] at hmaster
  -- Error term: D.card ≤ z ^ 4
  have hD_card : D.card ≤ z ^ 4 := by
    have hprod_le : ∀ A ∈ D, ∏ p ∈ A, p ∈ Finset.Icc 1 (z ^ 4) := by
      intro A hA
      rw [Finset.mem_Icc]
      have hAP : A ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hAcond := (Finset.mem_filter.mp hA).2
      have hpos : 1 ≤ ∏ p ∈ A, p :=
        Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hAP hp)).2.pos)
      refine ⟨hpos, ?_⟩
      -- Bound product in ℝ via block decomposition
      have hpart : A = Finset.univ.biUnion (fun i : Fin r => A ∩ Pblk i) := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hpA
          have hpU : p ∈ Finset.univ.biUnion Pblk := hPblk_union.symm ▸ hAP hpA
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hpU
          obtain ⟨i, hi⟩ := hpU
          exact ⟨i, hpA, hi⟩
        · rintro ⟨_, hpA, _⟩; exact hpA
      have hAdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) (fun i => A ∩ Pblk i) :=
        fun i _ j _ hij => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hPblk_disj i j hij)
      have hprodR : (∏ p ∈ A, (p : ℝ)) ≤ (z : ℝ) ^ (4 : ℕ) := by
        calc (∏ p ∈ A, (p : ℝ))
            = ∏ i : Fin r, ∏ p ∈ A ∩ Pblk i, (p : ℝ) := by
              conv_lhs => rw [hpart]
              exact Finset.prod_biUnion hAdisj
          _ ≤ ∏ i : Fin r, Real.exp (L i.val) ^ (A ∩ Pblk i).card := by
              refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun i _ => ?_
              calc ∏ p ∈ A ∩ Pblk i, (p : ℝ)
                  ≤ ∏ _ ∈ A ∩ Pblk i, Real.exp (L i.val) := by
                    refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
                    have hpblk := (Finset.mem_inter.mp hp).2
                    have hle := (Finset.mem_filter.mp hpblk).2.2
                    simpa [c, i.isLt] using hle
                _ = Real.exp (L i.val) ^ (A ∩ Pblk i).card := by
                    rw [Finset.prod_const]
          _ = Real.exp (Real.log (z : ℝ) * ∑ i : Fin r, ((A ∩ Pblk i).card : ℝ) * (3 / 5 : ℝ) ^ i.val) := by
              have h1 : ∀ i : Fin r, Real.exp (L i.val) ^ (A ∩ Pblk i).card =
                  Real.exp (((A ∩ Pblk i).card : ℝ) * L i.val) :=
                fun i => (Real.exp_nat_mul (L i.val) (A ∩ Pblk i).card).symm
              rw [Finset.prod_congr rfl (fun i _ => h1 i), ← Real.exp_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by simp only [L]; ring
          _ ≤ Real.exp (Real.log (z : ℝ) * 4) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlogz_pos.le)
              let s : ℕ → ℕ := fun k => if hk : k < r then (A ∩ Pblk ⟨k, hk⟩).card else 0
              have hs_sum : ∑ i : Fin r, ((A ∩ Pblk i).card : ℝ) * (3 / 5 : ℝ) ^ i.val =
                  ∑ k ∈ Finset.range r, (s k : ℝ) * (3 / 5 : ℝ) ^ k := by
                refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
                · intro i _; exact Finset.mem_range.mpr i.isLt
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
                · intro i _; simp [s, i.isLt]
              rw [hs_sum]
              refine sbp_geom_bound r s fun j hj => ?_
              have hpref_card : ∑ k ∈ Finset.range (j + 1), s k = (A ∩ Q ⟨j, hj⟩).card := by
                have hQpart : A ∩ Q ⟨j, hj⟩ =
                    (Finset.univ.filter (· ≤ (⟨j, hj⟩ : Fin r))).biUnion (fun i => A ∩ Pblk i) := by
                  ext p
                  simp only [Q, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hpA, i, hij, hi⟩; exact ⟨i, hij, hpA, hi⟩
                  · rintro ⟨i, hij, hpA, hi⟩; exact ⟨hpA, i, hij, hi⟩
                rw [hQpart, Finset.card_biUnion]
                · symm
                  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
                  · intro i hi
                    have hij : i.val ≤ j := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hi).2
                    rw [Finset.mem_range]; omega
                  · intro i₁ _ i₂ _ h; exact Fin.ext h
                  · intro k hk
                    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
                    exact hkj
                  · intro i _; simp [s, i.isLt]
                · intro i₁ _ i₂ _ hne
                  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hPblk_disj i₁ i₂ hne)
              rw [hpref_card]
              exact hAcond ⟨j, hj⟩
          _ = (z : ℝ) ^ (4 : ℕ) := by
              rw [mul_comm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
                Real.exp_log (pow_pos hz_pos 4)]
      rw [← Nat.cast_prod, ← Nat.cast_pow] at hprodR
      exact Nat.cast_le.mp hprodR
    have hcard := Finset.card_le_card_of_injOn (fun A : Finset ℕ => ∏ p ∈ A, p)
      (fun A hA => hprod_le A hA)
      (fun A₁ hA₁ A₂ hA₂ heq => prod_primes_inj
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1 hp)).2)
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1 hp)).2)
        heq)
    simpa using hcard
  -- Main term lower bound: M_sieve ≥ (1/50) * W(P) ≥ 1 / (100 * log z)
  set W : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
  have hW_pos : 0 < W := by
    refine Finset.prod_pos fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
    linarith
  have hW_lower : 1 / (2 * Real.log (z : ℝ)) ≤ W := by
    have hinv := inv_prod_one_sub_inv_le hy2 hz.le (Finset.Subset.refl P)
    have hsum := sum_inv_primes_Ioc_le hy2 hz.le
    have h1 : W⁻¹ ≤ Real.exp (Real.log (Real.log (z : ℝ) / Real.log (y₀ : ℝ)) +
        7 / Real.log (y₀ : ℝ) + 2 / (y₀ : ℝ)) := by
      refine hinv.trans (Real.exp_le_exp.mpr ?_)
      linarith
    have herr : 7 / Real.log (y₀ : ℝ) + 2 / (y₀ : ℝ) ≤ 7 / 10000 := by
      have h7 : 7 / Real.log (y₀ : ℝ) ≤ 7 / 13800 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogy₀.le
      have h2 : 2 / (y₀ : ℝ) ≤ 2 / 200000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyR.le
      linarith
    have hexp_err : Real.exp (7 / Real.log (y₀ : ℝ) + 2 / (y₀ : ℝ)) ≤ 2 := by
      calc Real.exp (7 / Real.log (y₀ : ℝ) + 2 / (y₀ : ℝ))
          ≤ Real.exp (7 / 10000) := Real.exp_le_exp.mpr herr
        _ ≤ (1 - 7 / 10000 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
        _ ≤ 2 := by norm_num
    have hW_inv_le : W⁻¹ ≤ 2 * Real.log (z : ℝ) := by
      rw [add_assoc, Real.exp_add, Real.exp_log (div_pos hlogz_pos (by linarith))] at h1
      have hdiv : Real.log (z : ℝ) / Real.log (y₀ : ℝ) ≤ Real.log (z : ℝ) :=
        div_le_self hlogz_pos.le (by linarith)
      calc W⁻¹ ≤ (Real.log (z : ℝ) / Real.log (y₀ : ℝ)) *
              Real.exp (7 / Real.log (y₀ : ℝ) + 2 / (y₀ : ℝ)) := h1
        _ ≤ Real.log (z : ℝ) * 2 :=
            mul_le_mul hdiv hexp_err (Real.exp_pos _).le hlogz_pos.le
        _ = 2 * Real.log (z : ℝ) := by ring
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hW_inv_le hW_pos.le
    rw [mul_inv_cancel₀ hW_pos.ne'] at hmul
    linarith
  -- Bound ∑_{p ∈ Q j} 1/p for every j : Fin r
  have hQ_sum_bound : ∀ j : Fin r,
      ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) ≤
        ((j.val + 1 : ℕ) : ℝ) * Real.log (5 / 3 : ℝ) + 6 / 10000 := by
    intro j
    set xj : ℕ := Nat.floor (c (j.val + 1))
    have hxj_ge_y₀ : y₀ ≤ xj := Nat.le_floor (by exact_mod_cast hc_ge_y₀ (j.val + 1))
    have hxj_le_z : xj ≤ z := by
      refine Nat.floor_le_of_le ?_
      have := (hc_strictAnti (Nat.zero_lt_succ j.val) (Nat.succ_le_of_lt j.isLt)).le
      rw [hc_zero] at this
      exact this
    have hQsub : Q j ⊆ (Finset.Ioc xj z).filter Nat.Prime := by
      intro p hp
      rw [hQ_eq j, Finset.mem_filter] at hp
      have hpIoc := (Finset.mem_filter.mp hp.1).1
      have hpPr := (Finset.mem_filter.mp hp.1).2
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, (Finset.mem_Ioc.mp hpIoc).2⟩, hpPr⟩
      have hfloor : (xj : ℝ) ≤ c (j.val + 1) := Nat.floor_le (by linarith [hc_ge_y₀ (j.val + 1)])
      exact_mod_cast hfloor.trans_lt hp.2
    have hsum1 : ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (z : ℝ) / Real.log (xj : ℝ)) + 7 / Real.log (xj : ℝ) := by
      calc ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Ioc xj z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun _ _ _ => by positivity)
        _ ≤ Real.log (Real.log (z : ℝ) / Real.log (xj : ℝ)) + 7 / Real.log (xj : ℝ) :=
            sum_inv_primes_Ioc_le (hy2.trans hxj_ge_y₀) hxj_le_z
    have hlog_xj_ge_y₀ : Real.log (y₀ : ℝ) ≤ Real.log (xj : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hxj_ge_y₀)
    have h7_le : 7 / Real.log (xj : ℝ) ≤ 7 / 13800 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    -- Bound Real.log (Real.log z / Real.log xj)
    have hlog_ratio : Real.log (Real.log (z : ℝ) / Real.log (xj : ℝ)) ≤
        ((j.val + 1 : ℕ) : ℝ) * Real.log (5 / 3 : ℝ) + 4 / (y₀ : ℝ) := by
      by_cases hlast : j.val + 1 = r
      · have hxj_eq : xj = y₀ := by
          simp only [xj, hlast, hc_r, Nat.floor_natCast]
        have hLx : L (j.val + 1) ≤ Real.log (xj : ℝ) := by
          rw [hxj_eq, hlast]; exact hr_spec
        have hratio : Real.log (z : ℝ) / Real.log (xj : ℝ) ≤ (5 / 3 : ℝ) ^ (j.val + 1) := by
          have hLpos : 0 < L (j.val + 1) := by simp only [L]; positivity
          calc Real.log (z : ℝ) / Real.log (xj : ℝ)
              ≤ Real.log (z : ℝ) / L (j.val + 1) :=
                div_le_div_of_nonneg_left hlogz_pos.le hLpos hLx
            _ = (5 / 3 : ℝ) ^ (j.val + 1) := by
                simp only [L]
                rw [div_mul_eq_div_div, div_self hlogz_pos.ne', one_div, ← inv_pow]
                norm_num
        have hlog1 : Real.log (Real.log (z : ℝ) / Real.log (xj : ℝ)) ≤
            ((j.val + 1 : ℕ) : ℝ) * Real.log (5 / 3 : ℝ) := by
          calc Real.log (Real.log (z : ℝ) / Real.log (xj : ℝ))
              ≤ Real.log ((5 / 3 : ℝ) ^ (j.val + 1)) :=
                Real.log_le_log (div_pos hlogz_pos (by linarith)) hratio
            _ = ((j.val + 1 : ℕ) : ℝ) * Real.log (5 / 3 : ℝ) := Real.log_pow _ _
        have : (0 : ℝ) ≤ 4 / (y₀ : ℝ) := by positivity
        linarith
      · have hjlt : j.val + 1 < r := lt_of_le_of_ne (Nat.succ_le_of_lt j.isLt) hlast
        have hcj : c (j.val + 1) = Real.exp (L (j.val + 1)) := by simp [c, hjlt]
        have hL_gt : Real.log (y₀ : ℝ) < L (j.val + 1) := hr_min (j.val + 1) hjlt
        have hL_gt1 : (1 : ℝ) < L (j.val + 1) := by linarith
        have hexp_gt : (y₀ : ℝ) < Real.exp (L (j.val + 1)) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (y₀ : ℝ))]
          exact Real.exp_lt_exp.mpr hL_gt
        have hxj_gt : Real.exp (L (j.val + 1)) * (1 - 1 / (y₀ : ℝ)) ≤ (xj : ℝ) := by
          have h1 : c (j.val + 1) - 1 < (xj : ℝ) := Nat.sub_one_lt_floor _
          rw [hcj] at h1
          have h2 : 1 ≤ Real.exp (L (j.val + 1)) / (y₀ : ℝ) :=
            (one_le_div (by positivity)).mpr hexp_gt.le
          have h3 : Real.exp (L (j.val + 1)) * (1 - 1 / (y₀ : ℝ)) =
              Real.exp (L (j.val + 1)) - Real.exp (L (j.val + 1)) / (y₀ : ℝ) := by ring
          linarith
        have h1y_pos : (0 : ℝ) < 1 - 1 / (y₀ : ℝ) := by
          have : 1 / (y₀ : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
          linarith
        have hlog_xj_ge : L (j.val + 1) - 2 / (y₀ : ℝ) ≤ Real.log (xj : ℝ) := by
          have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) h1y_pos) hxj_gt
          rw [Real.log_mul (Real.exp_pos _).ne' h1y_pos.ne', Real.log_exp] at h1
          have h2 : -(2 / (y₀ : ℝ)) ≤ Real.log (1 - 1 / (y₀ : ℝ)) := by
            have ht0 : (0 : ℝ) ≤ 1 / (y₀ : ℝ) := by positivity
            have ht1 : 1 / (y₀ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            have hi := inv_one_sub_le_exp ht0 ht1
            have hle : Real.exp (1 / (y₀ : ℝ) + 2 * (1 / (y₀ : ℝ)) ^ 2) ≤ Real.exp (2 / (y₀ : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hsq : (1 / (y₀ : ℝ)) ^ 2 ≤ 1 / (2 * (y₀ : ℝ)) := by
                have hsq1 : (1 / (y₀ : ℝ)) ^ 2 = (1 / (y₀ : ℝ)) * (1 / (y₀ : ℝ)) := sq _
                have hsq2 := mul_le_mul_of_nonneg_left ht1 ht0
                have hsq3 : (1 / (y₀ : ℝ)) * (1 / 2) = 1 / (2 * (y₀ : ℝ)) := by ring
                linarith
              have hadd : 1 / (y₀ : ℝ) + 2 * (1 / (2 * (y₀ : ℝ))) = 2 / (y₀ : ℝ) := by ring
              linarith
            have hlogi := Real.log_le_log (inv_pos.mpr h1y_pos) (hi.trans hle)
            rw [Real.log_inv, Real.log_exp] at hlogi
            linarith
          linarith
        have hLsub : L (j.val + 1) * (1 - 2 / (y₀ : ℝ)) ≤ Real.log (xj : ℝ) := by
          have : L (j.val + 1) * (1 - 2 / (y₀ : ℝ)) = L (j.val + 1) - 2 / (y₀ : ℝ) * L (j.val + 1) := by ring
          have : 2 / (y₀ : ℝ) ≤ 2 / (y₀ : ℝ) * L (j.val + 1) :=
            le_mul_of_one_le_right (by positivity) hL_gt1.le
          linarith
        have h12y : (0 : ℝ) < 1 - 2 / (y₀ : ℝ) := by
          have : 2 / (y₀ : ℝ) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hratio : Real.log (z : ℝ) / Real.log (xj : ℝ) ≤
            (5 / 3 : ℝ) ^ (j.val + 1) * (1 - 2 / (y₀ : ℝ))⁻¹ := by
          have hLpos : 0 < L (j.val + 1) := by linarith
          calc Real.log (z : ℝ) / Real.log (xj : ℝ)
              ≤ Real.log (z : ℝ) / (L (j.val + 1) * (1 - 2 / (y₀ : ℝ))) :=
                div_le_div_of_nonneg_left hlogz_pos.le (mul_pos hLpos h12y) hLsub
            _ = (Real.log (z : ℝ) / L (j.val + 1)) * (1 - 2 / (y₀ : ℝ))⁻¹ := by
                rw [div_mul_eq_div_div, div_eq_mul_inv]
            _ = (5 / 3 : ℝ) ^ (j.val + 1) * (1 - 2 / (y₀ : ℝ))⁻¹ := by
                congr 1
                simp only [L]
                rw [div_mul_eq_div_div, div_self hlogz_pos.ne', one_div, ← inv_pow]
                norm_num
        have hlog_inv : Real.log ((1 - 2 / (y₀ : ℝ))⁻¹) ≤ 4 / (y₀ : ℝ) := by
          have ht0 : (0 : ℝ) ≤ 2 / (y₀ : ℝ) := by positivity
          have ht1 : 2 / (y₀ : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hi := inv_one_sub_le_exp ht0 ht1
          have hle : Real.exp (2 / (y₀ : ℝ) + 2 * (2 / (y₀ : ℝ)) ^ 2) ≤ Real.exp (4 / (y₀ : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : 2 * (2 / (y₀ : ℝ)) ^ 2 ≤ 2 / (y₀ : ℝ) := by
              have : 2 * (2 / (y₀ : ℝ)) ^ 2 = (2 / (y₀ : ℝ)) * (4 / (y₀ : ℝ)) := by ring
              rw [this]
              have h4 : 4 / (y₀ : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
              exact mul_le_of_le_one_right ht0 h4
            have hadd : 2 / (y₀ : ℝ) + 2 / (y₀ : ℝ) = 4 / (y₀ : ℝ) := by ring
            linarith
          have hlogi := Real.log_le_log (inv_pos.mpr h12y) (hi.trans hle)
          rw [Real.log_exp] at hlogi
          exact hlogi
        have hlog_r := Real.log_le_log (div_pos hlogz_pos (by linarith)) hratio
        rw [Real.log_mul (by positivity) (inv_pos.mpr h12y).ne', Real.log_pow] at hlog_r
        linarith
    have h4y : 4 / (y₀ : ℝ) ≤ 4 / 200000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyR.le
    linarith
  -- Main term deviation: |W - ∑_{A ∈ D} (-1)^|A| / ∏ A| ≤ (98/100) * W
  have hM_lower : (1 / 50 : ℝ) * W ≤ ∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) := by
    have hdiff : W - ∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) =
        ∑ A ∈ P.powerset \ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) := by
      simp only [W]
      rw [prod_one_sub_eq_powerset_sum]
      have hDsub : D ⊆ P.powerset := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hDsub]
      ring
    -- Partition P.powerset \ D by first violating index j : Fin r
    let V : Fin r → Finset (Finset ℕ) := fun j =>
      P.powerset.filter (fun A => (∀ i : Fin r, i < j → (A ∩ Q i).card ≤ b i) ∧ b j < (A ∩ Q j).card)
    have hV_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) V := by
      intro i _ j _ hij
      change Disjoint (V i) (V j)
      rw [Finset.disjoint_left]
      intro A hAi hAj
      have hi := (Finset.mem_filter.mp hAi).2
      have hj := (Finset.mem_filter.mp hAj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hj.1 i hlt).not_gt hi.2
      · exact (hi.1 j hgt).not_gt hj.2
    have hV_union : Finset.univ.biUnion V = P.powerset \ D := by
      ext A
      simp only [V, D, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨j, hAP, _, hgt⟩
        exact ⟨hAP, fun ⟨_, hall⟩ => (hall j).not_gt hgt⟩
      · rintro ⟨hAP, hnot⟩
        have hex : ∃ k : ℕ, ∃ hk : k < r, b ⟨k, hk⟩ < (A ∩ Q ⟨k, hk⟩).card := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hAP, fun j => hall j.val j.isLt⟩
        set k := Nat.find hex
        have ⟨hk, hgt⟩ := Nat.find_spec hex
        refine ⟨⟨k, hk⟩, hAP, fun i hi => ?_, hgt⟩
        by_contra hlt
        exact Nat.find_min hex (Fin.lt_def.mp hi) ⟨i.isLt, not_le.mp hlt⟩
    -- Bound each V j
    have hV_bound : ∀ j : Fin r,
        ∑ A ∈ V j, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) ≤
          W * ((1001 / 1000 : ℝ) / (1 - 5115 / 20000) * brunTerm (j.val + 1)) := by
      intro j
      let Wj : Finset (Finset ℕ) :=
        (Q j).powerset.filter (fun B => (∀ i : Fin r, i < j → (B ∩ Q i).card ≤ b i) ∧ b j < B.card)
      have hQsubP : Q j ⊆ P := by
        rw [hQ_eq j]; exact Finset.filter_subset _ _
      have hV_factor : ∑ A ∈ V j, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) =
          (∑ B ∈ Wj, (-1 : ℝ) ^ B.card / ∏ p ∈ B, (p : ℝ)) *
            ∏ p ∈ P \ Q j, (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [prod_one_sub_eq_powerset_sum, Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
        · rintro ⟨B, C⟩ hx
          simp only [Finset.mem_product, Wj, V, Finset.mem_filter, Finset.mem_powerset] at hx ⊢
          obtain ⟨⟨hBQ, hBprev, hBgt⟩, hCPQ⟩ := hx
          have hdisjBC : Disjoint B C := Disjoint.mono hBQ hCPQ disjoint_sdiff_self_right
          have hsubP : B ∪ C ⊆ P := Finset.union_subset (hBQ.trans hQsubP) (hCPQ.trans Finset.sdiff_subset)
          have hinter_j : (B ∪ C) ∩ Q j = B := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBQ,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hCPQ disjoint_sdiff_self_left),
              Finset.union_empty]
          refine ⟨hsubP, fun i hij => ?_, by rw [hinter_j]; exact hBgt⟩
          have hQiQ : Q i ⊆ Q j := by
            intro p hp
            simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            obtain ⟨k, hki, hkp⟩ := hp
            exact ⟨k, hki.trans hij.le, hkp⟩
          have hinter_i : (B ∪ C) ∩ Q i = B ∩ Q i := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hCPQ hQiQ disjoint_sdiff_self_left),
              Finset.union_empty]
          rw [hinter_i]
          exact hBprev i hij
        · rintro ⟨B₁, C₁⟩ hx₁ ⟨B₂, C₂⟩ hx₂ heq
          simp only [Finset.mem_product, Wj, Finset.mem_filter, Finset.mem_powerset] at hx₁ hx₂
          have hB₁ := hx₁.1.1; have hC₁ := hx₁.2
          have hB₂ := hx₂.1.1; have hC₂ := hx₂.2
          have h1 : B₁ = B₂ := by
            have := congrArg (· ∩ Q j) heq
            simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB₁,
              Finset.inter_eq_left.mpr hB₂,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hC₁ disjoint_sdiff_self_left),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hC₂ disjoint_sdiff_self_left),
              Finset.union_empty] at this
            exact this
          have h2 : C₁ = C₂ := by
            have := congrArg (· ∩ (P \ Q j)) heq
            simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hC₁,
              Finset.inter_eq_left.mpr hC₂,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB₁ disjoint_sdiff_self_right),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB₂ disjoint_sdiff_self_right),
              Finset.empty_union] at this
            exact this
          exact Prod.ext h1 h2
        · intro A hA
          simp only [V, Finset.mem_filter, Finset.mem_powerset] at hA
          obtain ⟨hAP, hAprev, hAgt⟩ := hA
          refine ⟨(A ∩ Q j, A ∩ (P \ Q j)), ?_, ?_⟩
          · simp only [Finset.mem_product, Wj, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨⟨Finset.inter_subset_right, fun i hij => ?_, hAgt⟩, Finset.inter_subset_right⟩
            have hQiQ : Q i ⊆ Q j := by
              intro p hp
              simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              obtain ⟨k, hki, hkp⟩ := hp
              exact ⟨k, hki.trans hij.le, hkp⟩
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQiQ]
            exact hAprev i hij
          · rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hQsubP,
              Finset.inter_eq_left.mpr hAP]
        · rintro ⟨B, C⟩ hx
          simp only [Finset.mem_product, Wj, Finset.mem_filter, Finset.mem_powerset] at hx
          have hdisjBC : Disjoint B C := Disjoint.mono hx.1.1 hx.2 disjoint_sdiff_self_right
          rw [Finset.card_union_of_disjoint hdisjBC, Finset.prod_union hdisjBC, pow_add, mul_div_mul_comm]
      rw [hV_factor]
      have hPQ_prod : ∏ p ∈ P \ Q j, (1 - (1 : ℝ) / (p : ℝ)) =
          W * (∏ p ∈ Q j, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
        have hWsplit : (∏ p ∈ Q j, (1 - (1 : ℝ) / (p : ℝ))) *
            (∏ p ∈ P \ Q j, (1 - (1 : ℝ) / (p : ℝ))) = W := by
          rw [mul_comm, Finset.prod_sdiff hQsubP]
        have hQpos : 0 < ∏ p ∈ Q j, (1 - (1 : ℝ) / (p : ℝ)) := by
          refine Finset.prod_pos fun p hp => ?_
          have hpr := (Finset.mem_filter.mp (hQsubP hp)).2
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
          linarith
        rw [← hWsplit, mul_comm (∏ p ∈ Q j, _), mul_assoc, mul_inv_cancel₀ hQpos.ne', mul_one]
      have hPQ_nonneg : 0 ≤ ∏ p ∈ P \ Q j, (1 - (1 : ℝ) / (p : ℝ)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr := (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
        linarith
      -- Bound ∑_{B ∈ Wj} (-1)^|B| / ∏ B ≤ tail bound
      have hWj_le : ∑ B ∈ Wj, (-1 : ℝ) ^ B.card / ∏ p ∈ B, (p : ℝ) ≤
          ((((5115 / 10000 : ℝ) * ((j.val + 1 : ℕ) : ℝ)) ^ (2 * (j.val + 1))) /
            ((2 * (j.val + 1)).factorial : ℝ)) / (1 - 5115 / 20000) := by
        have h1 : ∑ B ∈ Wj, (-1 : ℝ) ^ B.card / ∏ p ∈ B, (p : ℝ) ≤
            ∑ B ∈ (Q j).powerset.filter (fun B => 2 * (j.val + 1) ≤ B.card),
              ∏ p ∈ B, ((1 : ℝ) / (p : ℝ)) := by
          have hsub : Wj ⊆ (Q j).powerset.filter (fun B => 2 * (j.val + 1) ≤ B.card) := by
            intro B hB
            simp only [Wj, b, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
            exact ⟨hB.1, by omega⟩
          calc ∑ B ∈ Wj, (-1 : ℝ) ^ B.card / ∏ p ∈ B, (p : ℝ)
              ≤ ∑ B ∈ Wj, ∏ p ∈ B, ((1 : ℝ) / (p : ℝ)) := by
                refine Finset.sum_le_sum fun B _ => ?_
                rw [Finset.prod_div_distrib, Finset.prod_const_one]
                have hneg : (-1 : ℝ) ^ B.card ≤ 1 := by
                  rcases Nat.even_or_odd B.card with he | ho
                  · rw [he.neg_one_pow]
                  · rw [ho.neg_one_pow]; norm_num
                exact div_le_div_of_nonneg_right hneg (Finset.prod_nonneg fun _ _ => by positivity)
            _ ≤ ∑ B ∈ (Q j).powerset.filter (fun B => 2 * (j.val + 1) ≤ B.card),
                  ∏ p ∈ B, ((1 : ℝ) / (p : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        have hS_le : ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) ≤ (5115 / 10000 : ℝ) * ((j.val + 1 : ℕ) : ℝ) := by
          have hq := hQ_sum_bound j
          have hlog53 := log_five_thirds_le
          have hj1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
          nlinarith
        have hSρ : ((5115 / 10000 : ℝ) * ((j.val + 1 : ℕ) : ℝ)) / ((2 * (j.val + 1) : ℕ) : ℝ) ≤
            5115 / 20000 := by
          have hne : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have : ((2 * (j.val + 1) : ℕ) : ℝ) = 2 * ((j.val + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]
          field_simp [hne]
          norm_num
        exact h1.trans (sum_tail_powerset_le (fun _ _ => by positivity) hS_le
          (show 1 ≤ 2 * (j.val + 1) by omega) (by norm_num) (by norm_num) hSρ)
      -- Bound (∏_{Q j} (1 - 1/p))⁻¹ ≤ (1001/1000) * (5/3)^(j+1)
      have hQinv_le : (∏ p ∈ Q j, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ ≤
          (1001 / 1000 : ℝ) * (5 / 3 : ℝ) ^ (j.val + 1) := by
        have h1 := inv_prod_one_sub_inv_le hy2 hz.le hQsubP
        have h2 := hQ_sum_bound j
        have h2y : 2 / (y₀ : ℝ) ≤ 1 / 10000 := by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 200000) hyR.le
          linarith
        have hexp_le : Real.exp ((∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)) + 2 / (y₀ : ℝ)) ≤
            Real.exp (((j.val + 1 : ℕ) : ℝ) * Real.log (5 / 3 : ℝ) + 7 / 10000) := by
          refine Real.exp_le_exp.mpr ?_; linarith
        refine h1.trans (hexp_le.trans ?_)
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
        have he7 : Real.exp (7 / 10000 : ℝ) ≤ 1001 / 1000 := by
          exact (exp_le_inv_one_sub (by norm_num)).trans (by norm_num)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right he7 (by positivity)
      rw [hPQ_prod]
      calc (∑ B ∈ Wj, (-1 : ℝ) ^ B.card / ∏ p ∈ B, (p : ℝ)) *
            (W * (∏ p ∈ Q j, (1 - (1 : ℝ) / (p : ℝ)))⁻¹)
          ≤ (((((5115 / 10000 : ℝ) * ((j.val + 1 : ℕ) : ℝ)) ^ (2 * (j.val + 1))) /
              ((2 * (j.val + 1)).factorial : ℝ)) / (1 - 5115 / 20000)) *
              (W * (∏ p ∈ Q j, (1 - (1 : ℝ) / (p : ℝ)))⁻¹) := by
            refine mul_le_mul_of_nonneg_right hWj_le ?_
            rw [← hPQ_prod]; exact hPQ_nonneg
        _ ≤ (((((5115 / 10000 : ℝ) * ((j.val + 1 : ℕ) : ℝ)) ^ (2 * (j.val + 1))) /
              ((2 * (j.val + 1)).factorial : ℝ)) / (1 - 5115 / 20000)) *
              (W * ((1001 / 1000 : ℝ) * (5 / 3 : ℝ) ^ (j.val + 1))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQinv_le hW_pos.le) (by positivity)
        _ = W * ((1001 / 1000 : ℝ) / (1 - 5115 / 20000) * brunTerm (j.val + 1)) := by
            unfold brunTerm; ring
    have htot_diff : ∑ A ∈ P.powerset \ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) ≤ (98 / 100 : ℝ) * W := by
      rw [← hV_union, Finset.sum_biUnion hV_disj]
      calc ∑ j : Fin r, ∑ A ∈ V j, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)
          ≤ ∑ j : Fin r, W * ((1001 / 1000 : ℝ) / (1 - 5115 / 20000) * brunTerm (j.val + 1)) :=
            Finset.sum_le_sum fun j _ => hV_bound j
        _ = W * ((1001 / 1000 : ℝ) / (1 - 5115 / 20000) * ∑ j : Fin r, brunTerm (j.val + 1)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = W * ((1001 / 1000 : ℝ) / (1 - 5115 / 20000) * ∑ j ∈ Finset.range r, brunTerm (j + 1)) := by
            congr 2
            exact Fin.sum_univ_eq_sum_range (fun j => brunTerm (j + 1)) r
        _ ≤ W * (98 / 100 : ℝ) := mul_le_mul_of_nonneg_left (sum_brunTerm_le r) hW_pos.le
        _ = (98 / 100 : ℝ) * W := by ring
    linarith
  -- Combine main term and error term with hmaster
  have hmain_ge : 1 / (100 * Real.log (z : ℝ)) ≤ ∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) := by
    calc 1 / (100 * Real.log (z : ℝ))
        = (1 / 50 : ℝ) * (1 / (2 * Real.log (z : ℝ))) := by ring
      _ ≤ (1 / 50 : ℝ) * W := mul_le_mul_of_nonneg_left hW_lower (by norm_num)
      _ ≤ ∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) := hM_lower
  have hD_cast : (D.card : ℝ) ≤ ((z ^ 4 : ℕ) : ℝ) := by exact_mod_cast hD_card
  have hXmain : (X' : ℝ) / (100 * Real.log (z : ℝ)) ≤
      (X' : ℝ) * ∑ A ∈ D, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hmain_ge (by positivity)
  linarith

-- ### Part 6: Combine small primes (CRT) + large primes (Brun)

private lemma exists_good_residue (y₀ : ℕ) (a : ℕ → ℕ) :
    ∃ r₀ < primorial y₀, ∀ p ≤ y₀, p.Prime → ¬ r₀ ≡ a p [MOD p] := by
  have hs : ∀ p ∈ Nat.primesLE y₀, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpp : Set.Pairwise (Nat.primesLE y₀ : Set ℕ) (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq
  let cr := Nat.chineseRemainderOfFinset (fun p => a p + 1) id (Nat.primesLE y₀) hs hpp
  refine ⟨cr.val, ?_, ?_⟩
  · simpa [primorial_eq_prod_primesLE] using
      Nat.chineseRemainderOfFinset_lt_prod (fun p => a p + 1) id hs hpp
  · intro p hpy hpr hmod
    have hmem : p ∈ Nat.primesLE y₀ := Nat.mem_primesLE.mpr ⟨hpy, hpr⟩
    have hcr : cr.val ≡ a p + 1 [MOD p] := cr.property p hmem
    have h1 : a p + 1 ≡ a p [MOD p] := hcr.symm.trans hmod
    have h2 : a p + 1 ≡ a p + 0 [MOD p] := by simpa using h1
    have h3 : 1 ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' (a p) h2
    have h4 : 1 % p = 0 := by simpa [Nat.ModEq] using h3
    rw [Nat.mod_eq_of_lt hpr.one_lt] at h4
    omega

private lemma coprime_primorial_of_gt {y₀ p : ℕ} (hp : p.Prime) (hgt : y₀ < p) :
    Nat.Coprime (primorial y₀) p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  rw [primorial_eq_prod_primesLE] at hdvd
  obtain ⟨q, hq, hpq⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdvd
  have hqpr := Nat.prime_of_mem_primesLE hq
  have hqle := Nat.le_of_mem_primesLE hq
  rcases hqpr.eq_one_or_self_of_dvd p hpq with h1 | rfl
  · exact hp.ne_one h1
  · omega

private lemma linear_modEq_equiv {Q p r₀ ap : ℕ} (hp : p.Prime) (hcop : Nat.Coprime Q p) :
    ∃ a' : ℕ, ∀ t : ℕ, (r₀ + Q * (t + 1) ≡ ap [MOD p]) ↔ (t ≡ a' [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime Q hcop
  let x : ZMod p := u⁻¹ * ((ap : ZMod p) - (r₀ : ZMod p)) - 1
  refine ⟨x.val, fun t => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  push_cast
  have hu : (u : ZMod p) = (Q : ZMod p) := ZMod.coe_unitOfCoprime Q hcop
  constructor
  · intro h
    have h1 : (u : ZMod p) * ((t : ZMod p) + 1) = (ap : ZMod p) - (r₀ : ZMod p) := by
      rw [hu]; linear_combination h
    have h2 : (t : ZMod p) + 1 = (u⁻¹ : (ZMod p)ˣ) * ((ap : ZMod p) - (r₀ : ZMod p)) := by
      rw [← h1, ← mul_assoc]
      have : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [this, one_mul]
    simp only [x]
    linear_combination h2
  · intro h
    have h1 : (t : ZMod p) + 1 = (u⁻¹ : (ZMod p)ˣ) * ((ap : ZMod p) - (r₀ : ZMod p)) := by
      simp only [x] at h; linear_combination h
    have h2 : (u : ZMod p) * ((t : ZMod p) + 1) = (ap : ZMod p) - (r₀ : ZMod p) := by
      rw [h1, ← mul_assoc]
      have : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [this, one_mul]
    rw [hu] at h2
    linear_combination h2

private lemma four_thirds_pow_ge {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 1)) / 18 ≤ (4 / 3 : ℝ) ^ n := by
  have h1 : (4 / 3 : ℝ) ^ n = (1 + (1 / 3 : ℝ)) ^ n := by norm_num
  rw [h1, add_pow]
  have hmem' : n - 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm' : (1 : ℝ) ^ (n - 2) * (1 / 3 : ℝ) ^ (n - (n - 2)) * (Nat.choose n (n - 2) : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i * (1 / 3 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) :=
    Finset.single_le_sum (f := fun i => (1 : ℝ) ^ i * (1 / 3 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ))
      (fun _ _ => by positivity) hmem'
  have hsub : n - (n - 2) = 2 := by omega
  have hsymm : Nat.choose n (n - 2) = Nat.choose n 2 := by
    have := Nat.choose_symm (show 2 ≤ n by omega)
    exact this
  rw [one_pow, one_mul, hsub, hsymm, Nat.choose_two_right] at hterm'
  have hch : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    norm_num
  rw [hch] at hterm'
  linarith

end Green46H1Proof

theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2.H1 := by
  intro b hb
  obtain ⟨y₀, hy₀_ge, hlogy₀⟩ := Green46H1Proof.exists_y₀
  set Q₀ := primorial y₀
  have hQ₀_pos : 0 < Q₀ := primorial_pos y₀
  refine ⟨10000 * Q₀ * b + 100, ?_⟩
  intro n hn m h4m a
  set X := (4 * b) ^ n
  set z := b ^ m
  set S := (Finset.Icc 1 X).filter (fun u => ∀ p ≤ z, Nat.Prime p → ¬ u ≡ a p [MOD p])
  have hQ₀R : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hnR : (10000 : ℝ) * (Q₀ : ℝ) * (b : ℝ) + 100 ≤ (n : ℝ) := by exact_mod_cast hn
  -- Target ≤ (3/4)^n * X
  have htarget_le : ((2 ^ (n - m) * (b + 1) ^ n : ℕ) : ℝ) ≤ (3 / 4 : ℝ) ^ n * (X : ℝ) := by
    have hnat : 2 ^ (n - m) * (b + 1) ^ n ≤ (3 * b) ^ n := by
      calc 2 ^ (n - m) * (b + 1) ^ n
          ≤ 2 ^ n * (b + 1) ^ n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n m))
        _ = (2 * (b + 1)) ^ n := (Nat.mul_pow 2 (b + 1) n).symm
        _ ≤ (3 * b) ^ n := Nat.pow_le_pow_left (by omega) n
    have hR : ((2 ^ (n - m) * (b + 1) ^ n : ℕ) : ℝ) ≤ ((3 * b : ℕ) : ℝ) ^ n := by
      exact_mod_cast hnat
    calc ((2 ^ (n - m) * (b + 1) ^ n : ℕ) : ℝ)
        ≤ ((3 * b : ℕ) : ℝ) ^ n := hR
      _ = (3 / 4 : ℝ) ^ n * (X : ℝ) := by
          simp only [X]; push_cast; rw [← mul_pow]; congr 1; ring
  -- (3/4)^n ≤ 1 / (400 * Q₀ * b * n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h34_le : (3 / 4 : ℝ) ^ n ≤ 1 / (400 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ)) := by
    have h43 := Green46H1Proof.four_thirds_pow_ge (show 2 ≤ n by omega)
    have h1 : 400 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ) ≤ ((n : ℝ) * ((n : ℝ) - 1)) / 18 := by
      nlinarith
    have h2 : 400 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ) ≤ (4 / 3 : ℝ) ^ n := h1.trans h43
    have h3 : (3 / 4 : ℝ) ^ n = ((4 / 3 : ℝ) ^ n)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [h3, one_div]
    exact inv_anti₀ (by positivity) h2
  -- X ≥ 4 * Q₀
  have hX_ge : 4 * Q₀ ≤ X := by
    have h1 : 2 ^ n ≤ X := Nat.pow_le_pow_left (by omega) n
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have h3 : 4 * Q₀ ≤ n := by
      have : 1 ≤ b := by omega
      nlinarith
    omega
  -- Pick one CRT residue class r₀ < Q₀ avoiding all primes ≤ y₀
  obtain ⟨r₀, hr₀_lt, hr₀_good⟩ := Green46H1Proof.exists_good_residue y₀ a
  set X' := X / Q₀ - 1
  have hX'_ge : (X : ℝ) / (2 * (Q₀ : ℝ)) ≤ (X' : ℝ) := by
    have hdiv_ge : 4 ≤ X / Q₀ := (Nat.le_div_iff_mul_le hQ₀_pos).mpr (by linarith)
    have hX'R : (X' : ℝ) = ((X / Q₀ : ℕ) : ℝ) - 1 := by
      simp only [X']; rw [Nat.cast_sub (by omega : 1 ≤ X / Q₀), Nat.cast_one]
    have hlt : X < (X / Q₀ + 1) * Q₀ := by
      have := Nat.lt_mul_div_succ X hQ₀_pos
      linarith
    have hltR : (X : ℝ) < ((X / Q₀ : ℕ) + 1 : ℝ) * (Q₀ : ℝ) := by exact_mod_cast hlt
    have hdivR : (X : ℝ) / (Q₀ : ℝ) - 1 < ((X / Q₀ : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hQ₀R).mpr hltR
      linarith
    have hX4 : 4 * (Q₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge
    have h2Q : 2 ≤ (X : ℝ) / (2 * (Q₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have : (X : ℝ) / (Q₀ : ℝ) = 2 * ((X : ℝ) / (2 * (Q₀ : ℝ))) := by ring
    linarith
  have hu_mem : ∀ t ∈ Finset.range X', r₀ + Q₀ * (t + 1) ∈ Finset.Icc 1 X := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_Icc]
    refine ⟨by nlinarith, ?_⟩
    have h1 : Q₀ * (t + 1) + Q₀ ≤ Q₀ * (X / Q₀) := by
      have hle : t + 2 ≤ X / Q₀ := by omega
      calc Q₀ * (t + 1) + Q₀ = Q₀ * (t + 2) := by ring
        _ ≤ Q₀ * (X / Q₀) := Nat.mul_le_mul_left Q₀ hle
    have h2 : Q₀ * (X / Q₀) ≤ X := Nat.mul_div_le X Q₀
    omega
  have hu_inj : Set.InjOn (fun t => r₀ + Q₀ * (t + 1)) (Finset.range X' : Set ℕ) := by
    intro t₁ _ t₂ _ heq
    dsimp only at heq
    have h1 : Q₀ * (t₁ + 1) = Q₀ * (t₂ + 1) := by omega
    have h2 : t₁ + 1 = t₂ + 1 := Nat.eq_of_mul_eq_mul_left hQ₀_pos h1
    omega
  -- Split on z ≤ y₀ vs y₀ < z
  suffices hR : ((2 ^ (n - m) * (b + 1) ^ n : ℕ) : ℝ) ≤ (S.card : ℝ) by
    exact_mod_cast hR
  by_cases hzy : z ≤ y₀
  · -- Case 1: all primes ≤ z are ≤ y₀, so every u_t survives
    have hX'_le_S : X' ≤ S.card := by
      have hcard : (Finset.range X').card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun t => r₀ + Q₀ * (t + 1)) ?_ hu_inj
        intro t ht
        rw [Finset.mem_coe] at ht ⊢
        simp only [S, Finset.mem_filter]
        refine ⟨hu_mem t ht, fun p hpz hpr hmod => ?_⟩
        have hpy : p ≤ y₀ := hpz.trans hzy
        have hpdvd : p ∣ Q₀ := by
          simp only [Q₀, primorial_eq_prod_primesLE]
          exact Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpy, hpr⟩)
        have hcong : r₀ + Q₀ * (t + 1) ≡ r₀ [MOD p] := by
          have h0 : Q₀ * (t + 1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpdvd _)
          simpa using Nat.ModEq.add_left r₀ h0
        exact hr₀_good p hpy hpr (hcong.symm.trans hmod)
      simpa using hcard
    have hX'_le_SR : (X' : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hX'_le_S
    have h34_Q : (3 / 4 : ℝ) ^ n ≤ 1 / (2 * (Q₀ : ℝ)) := by
      refine h34_le.trans ?_
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hQb : (Q₀ : ℝ) * (b : ℝ) ≥ (Q₀ : ℝ) := le_mul_of_one_le_right hQ₀R.le (by linarith)
      have hQbn : (Q₀ : ℝ) * (b : ℝ) * (n : ℝ) ≥ (Q₀ : ℝ) :=
        hQb.trans (le_mul_of_one_le_right (by positivity) hn1)
      linarith
    calc ((2 ^ (n - m) * (b + 1) ^ n : ℕ) : ℝ)
        ≤ (3 / 4 : ℝ) ^ n * (X : ℝ) := htarget_le
      _ ≤ (1 / (2 * (Q₀ : ℝ))) * (X : ℝ) := mul_le_mul_of_nonneg_right h34_Q (by positivity)
      _ = (X : ℝ) / (2 * (Q₀ : ℝ)) := by ring
      _ ≤ (X' : ℝ) := hX'_ge
      _ ≤ (S.card : ℝ) := hX'_le_SR
  · -- Case 2: y₀ < z, apply Brun sieve on primes in (y₀, z]
    have hyz : y₀ < z := not_le.mp hzy
    set P := (Finset.Ioc y₀ z).filter Nat.Prime
    have hex_a' : ∀ p ∈ P, ∃ v : ℕ, ∀ t : ℕ,
        (r₀ + Q₀ * (t + 1) ≡ a p [MOD p]) ↔ (t ≡ v [MOD p]) := by
      intro p hp
      have hpIoc := (Finset.mem_filter.mp hp).1
      have hpr := (Finset.mem_filter.mp hp).2
      have hgt : y₀ < p := (Finset.mem_Ioc.mp hpIoc).1
      exact Green46H1Proof.linear_modEq_equiv hpr
        (Green46H1Proof.coprime_primorial_of_gt hpr hgt) (r₀ := r₀) (ap := a p)
    let a' : ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hex_a' p hp) else 0
    have ha' : ∀ p (hp : p ∈ P), ∀ t : ℕ,
        (r₀ + Q₀ * (t + 1) ≡ a p [MOD p]) ↔ (t ≡ a' p [MOD p]) := by
      intro p hp
      simp only [a', hp, ↓reduceDIte]
      exact Classical.choose_spec (hex_a' p hp)
    set Surv := (Finset.range X').filter (fun t => ∀ p ∈ P, ¬ t ≡ a' p [MOD p])
    have hSurv_le_S : Surv.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun t => r₀ + Q₀ * (t + 1)) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_filter] at ht
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨hu_mem t ht.1, fun p hpz hpr hmod => ?_⟩
        by_cases hpy : p ≤ y₀
        · have hpdvd : p ∣ Q₀ := by
            simp only [Q₀, primorial_eq_prod_primesLE]
            exact Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpy, hpr⟩)
          have hcong : r₀ + Q₀ * (t + 1) ≡ r₀ [MOD p] := by
            have h0 : Q₀ * (t + 1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpdvd _)
            simpa using Nat.ModEq.add_left r₀ h0
          exact hr₀_good p hpy hpr (hcong.symm.trans hmod)
        · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hpy, hpz⟩, hpr⟩
          exact ht.2 p hpP ((ha' p hpP t).mp hmod)
      · exact hu_inj.mono (Finset.filter_subset _ _)
    have hbrun := Green46H1Proof.brun_large_primes_lower y₀ hy₀_ge hlogy₀ X' z hyz a'
    have hSurv_le_SR : (Surv.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSurv_le_S
    have hlogz_pos : 0 < Real.log (z : ℝ) := by
      have : 2 < z := lt_of_le_of_lt (le_trans (by norm_num) hy₀_ge) hyz
      exact Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogz_le : Real.log (z : ℝ) ≤ (n : ℝ) * (b : ℝ) := by
      have h1 : Real.log (z : ℝ) = (m : ℝ) * Real.log (b : ℝ) := by
        simp only [z]; rw [Nat.cast_pow, Real.log_pow]
      have h2 : Real.log (b : ℝ) ≤ (b : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h3 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have h4 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by linarith)
      rw [h1]
      exact mul_le_mul h3 h2 h4 (by positivity)
    have hz4_le : ((z ^ 4 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) ^ n * (X : ℝ) := by
      have hnat : z ^ 4 ≤ b ^ n := by
        simp only [z]
        rw [← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right (by omega) h4m
      have hR : ((z ^ 4 : ℕ) : ℝ) ≤ (b : ℝ) ^ n := by exact_mod_cast hnat
      calc ((z ^ 4 : ℕ) : ℝ)
          ≤ (b : ℝ) ^ n := hR
        _ = (1 / 4 : ℝ) ^ n * (X : ℝ) := by
            simp only [X]; push_cast; rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    have h14_le_34 : (1 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hmain_step : (X : ℝ) / (200 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ)) ≤
        (X' : ℝ) / (100 * Real.log (z : ℝ)) := by
      calc (X : ℝ) / (200 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ))
          = ((X : ℝ) / (2 * (Q₀ : ℝ))) / (100 * ((n : ℝ) * (b : ℝ))) := by ring
        _ ≤ (X' : ℝ) / (100 * Real.log (z : ℝ)) :=
            div_le_div₀ (by positivity) hX'_ge (by positivity) (by nlinarith)
    have hcoeff : 2 * (3 / 4 : ℝ) ^ n ≤ 1 / (200 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ)) := by
      have : 1 / (200 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ)) =
          2 * (1 / (400 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ))) := by ring
      linarith
    have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := by positivity
    calc ((2 ^ (n - m) * (b + 1) ^ n : ℕ) : ℝ)
        ≤ (3 / 4 : ℝ) ^ n * (X : ℝ) := htarget_le
      _ = 2 * (3 / 4 : ℝ) ^ n * (X : ℝ) - (3 / 4 : ℝ) ^ n * (X : ℝ) := by ring
      _ ≤ (1 / (200 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ))) * (X : ℝ) - (1 / 4 : ℝ) ^ n * (X : ℝ) := by
          nlinarith
      _ = (X : ℝ) / (200 * (Q₀ : ℝ) * (b : ℝ) * (n : ℝ)) - (1 / 4 : ℝ) ^ n * (X : ℝ) := by ring
      _ ≤ (X' : ℝ) / (100 * Real.log (z : ℝ)) - ((z ^ 4 : ℕ) : ℝ) := by linarith
      _ ≤ (Surv.card : ℝ) := hbrun
      _ ≤ (S.card : ℝ) := hSurv_le_SR
