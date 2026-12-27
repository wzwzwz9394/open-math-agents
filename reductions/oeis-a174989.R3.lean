import OMAStatements.S_oeis_a174989

/-!
A Vaughan decomposition for prime values of OEIS A174989.
Credit: @teamwong111. Statement by @unserus.

Write N = k^32. In H1 the two short convolutions use divisibility
only by integers up to k². In H2 both variables of the outer
convolution exceed k on its support. In particular H2 sees no
prime values. The two estimates are open.

The difference counts Mangoldt weight above k. We bound all the
nonprime weight unconditionally by 2N/3 for large N, using the
quadratic envelope and the Costa-Pereira inequality.
-/

namespace OMA.R_oeis_a174989_R3

open Finset Filter ArithmeticFunction OMA.S_oeis_a174989

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a174989.R1.lean (via LTS Wiki)
-- Credit: @science-prince for step, even_term, odd_term, even_sum and odd_sum.
theorem step (n : ℕ) : a174989 (n + 1) = a174989 n + a003602 (n + 1) := by
  exact sum_Icc_succ_top (by omega : 1 ≤ n + 1) a003602

theorem even_term (n : ℕ) : a003602 (2 * n) = a003602 n := by
  by_cases hn : n = 0
  · rw [hn, mul_zero]
  unfold a003602
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self, pow_add, pow_one, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

theorem odd_term (n : ℕ) : a003602 (2 * n + 1) = n + 1 := by
  unfold a003602
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * n + 1), pow_zero, Nat.div_one]
  omega

theorem even_sum (n : ℕ) : 2 * a174989 (2 * n) = 2 * a174989 n + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, step, step (2 * n),
      odd_term, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, even_term, step n]
    nlinarith

theorem odd_sum (n : ℕ) : 2 * a174989 (2 * n + 1) = 2 * a174989 n + (n + 1) * (n + 2) := by
  rw [step, odd_term]
  nlinarith [even_sum n]


lemma prefix_bound (n : ℕ) : 6 * a174989 n ≤ n ^ 2 + 5 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, a174989]
    let m := n / 2
    have h := ih m (by dsimp [m]; omega)
    have e : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
    rcases e with e | e
    · rw [e]
      nlinarith [even_sum m]
    · rw [e]
      nlinarith [odd_sum m]

lemma strict_prefix : StrictMono a174989 := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [step]
  have h : 0 < (n + 1) / 2 ^ ((n + 1).factorization 2) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n + 1 ≠ 0)).mpr le_rfl)) (by positivity)
  unfold a003602
  omega

lemma power_loss : ∀ᶠ x : ℝ in atTop,
    Chebyshev.psi x - Chebyshev.theta x ≤ (3 / 2 : ℝ) * Real.sqrt x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hl : Real.log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).eventually
      (eventually_ge_atTop (10 * (|C| + 12)))] with x hx hbig
  have hx0 : 0 < x := by linarith
  have hsmall : (|C| + 12) * x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x / 10 := by
    have hh := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx0.le (3 : ℝ)⁻¹)
    change 10 * (|C| + 12) * x ^ (3 : ℝ)⁻¹ ≤ x ^ (1 / 6 : ℝ) * x ^ (3 : ℝ)⁻¹ at hh
    rw [← Real.rpow_add hx0, show (1 / 6 : ℝ) + 3⁻¹ = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow] at hh
    linarith
  have hroot : Real.sqrt (Real.sqrt x) ≤ x ^ (3 : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
  have haux (y : ℝ) (hy : 0 ≤ y) : Chebyshev.psi y ≤ 6 * y :=
    (Chebyshev.psi_le_const_mul_self hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) hy)
  have htheta := (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)).trans
    (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg x))
  have herr := (hC (Real.sqrt x)).trans
    (mul_le_mul (le_abs_self C) hroot (Real.sqrt_nonneg _) (abs_nonneg _))
  linarith [haux (x ^ (3 : ℝ)⁻¹) (by positivity), haux (x ^ (5 : ℝ)⁻¹) (by positivity),
    Real.rpow_nonneg hx0.le (3 : ℝ)⁻¹]

/-- The entire mass on composite values in the prefix, even counting all
possible prime powers below its endpoint, costs at most two thirds. -/
lemma composite_bound : ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 1 N with ¬(a174989 n).Prime, vonMangoldt (a174989 n)) ≤
      2 / 3 * (N : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 power_loss
  obtain ⟨B, hB⟩ := exists_nat_gt X
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 30] with N hn hN
  let x := (4 / 9 * (N : ℝ)) ^ 2
  have hN' : (30 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : X ≤ x := by
    refine hB.le.trans ((Nat.cast_le.mpr hn).trans ?_)
    dsimp [x]
    nlinarith
  have ha : (a174989 N : ℝ) ≤ x := by
    have h : 6 * (a174989 N : ℝ) ≤ (N : ℝ) ^ 2 + 5 * N := by
      exact_mod_cast prefix_bound N
    dsimp [x]
    nlinarith
  have hloss := hX x hx
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, show Real.sqrt x = 4 / 9 * (N : ℝ)
    from Real.sqrt_sq (by positivity)] at hloss
  rw [← Finset.sum_image (f := vonMangoldt) (g := a174989) strict_prefix.injective.injOn]
  refine le_trans ?_ (hloss.trans (by linarith))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro m hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  obtain ⟨hn, hp⟩ := mem_filter.mp hn
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  have hpos := strict_prefix (show 0 < n by omega)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, Nat.le_floor
    ((Nat.cast_le.mpr (strict_prefix.monotone hnN)).trans ha)⟩, hp⟩

/-- Type I lower bound, involving only the truncated Möbius and
Mangoldt functions convolved against log and the constant one function. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let cut : ArithmeticFunction ℝ → ArithmeticFunction ℝ :=
      fun f => ⟨fun d => if d ≤ k then f d else 0, by simp⟩
    let M := cut (moebius : ArithmeticFunction ℝ)
    let L := cut vonMangoldt
    9 / 10 * ((k ^ 32 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 (k ^ 32),
      (M * ArithmeticFunction.log - M * L * (zeta : ArithmeticFunction ℝ)) (a174989 n)

/-- One-sided Type II estimate on an unbounded set of scales. The
variables q and r in each factorization are both strictly above k. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    (∑ n ∈ Icc 1 (k ^ 32),
      ∑ z ∈ (a174989 n).divisorsAntidiagonal with k < z.1 ∧ k < z.2,
        (∑ d ∈ z.1.divisors with d ≤ k, (moebius d : ℝ)) * vonMangoldt z.2)
      ≤ 1 / 5 * ((k ^ 32 : ℕ) : ℝ)

/-- Möbius inversion deletes the entire short side of the first variable.
The cutoff on the other variable is built into the Mangoldt weight. -/
lemma bilinear (k m : ℕ) (hk : 1 ≤ k) :
    let cut : ArithmeticFunction ℝ → ArithmeticFunction ℝ :=
      fun f => ⟨fun d => if d ≤ k then f d else 0, by simp⟩
    let M := cut (moebius : ArithmeticFunction ℝ)
    let L := cut vonMangoldt
    ((M * (zeta : ArithmeticFunction ℝ) - 1) * (vonMangoldt - L)) m =
      ∑ z ∈ m.divisorsAntidiagonal with k < z.1 ∧ k < z.2,
        (∑ d ∈ z.1.divisors with d ≤ k, (moebius d : ℝ)) * vonMangoldt z.2 := by
  intro cut M L
  rw [ArithmeticFunction.mul_apply, sum_filter]
  apply sum_congr rfl
  rintro ⟨q, r⟩ _
  change ((M * (zeta : ArithmeticFunction ℝ)) q - (1 : ArithmeticFunction ℝ) q) *
      (vonMangoldt r - (if r ≤ k then vonMangoldt r else 0)) =
    if k < q ∧ k < r then
      (∑ d ∈ q.divisors with d ≤ k, (moebius d : ℝ)) * vonMangoldt r else 0
  by_cases hq : q ≤ k
  · have he : (M * (zeta : ArithmeticFunction ℝ)) q = (1 : ArithmeticFunction ℝ) q := by
      rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply, coe_mul_zeta_apply]
      apply sum_congr rfl
      intro d hd
      have hdk := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
        (Nat.dvd_of_mem_divisors hd)).trans hq
      exact if_pos hdk
    rw [he, sub_self, zero_mul, if_neg (by omega : ¬(k < q ∧ k < r))]
  · rw [coe_mul_zeta_apply, one_apply_ne (by omega : q ≠ 1), sub_zero]
    by_cases hr : r ≤ k
    · rw [if_pos hr, sub_self, mul_zero, if_neg (by omega : ¬(k < q ∧ k < r))]
    · rw [if_neg hr, sub_zero, if_pos (by omega : k < q ∧ k < r), sum_filter]
      rfl

lemma split_identity (M L : ArithmeticFunction ℝ) :
    (M * ArithmeticFunction.log - M * L * (zeta : ArithmeticFunction ℝ)) -
      (M * (zeta : ArithmeticFunction ℝ) - 1) * (vonMangoldt - L) = vonMangoldt - L := by
  rw [← zeta_mul_vonMangoldt]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174989.main := by
  intro hi hii
  by_contra hfin
  obtain ⟨b, hb⟩ := Set.not_infinite.mp hfin |>.bddAbove
  obtain ⟨K, hK⟩ := eventually_atTop.mp hi
  obtain ⟨A, hA⟩ := eventually_atTop.mp composite_bound
  obtain ⟨k, hk, hII⟩ := hii (K + A + a174989 b)
  let N := k ^ 32
  have hkN : k ≤ N := Nat.le_self_pow (by decide) _
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let cut : ArithmeticFunction ℝ → ArithmeticFunction ℝ :=
    fun f => ⟨fun d => if d ≤ k then f d else 0, by simp⟩
  let M := cut (moebius : ArithmeticFunction ℝ)
  let L := cut vonMangoldt
  have low : 7 / 10 * (N : ℝ) ≤ ∑ n ∈ Icc 1 N, (vonMangoldt - L) (a174989 n) := by
    rw [← split_identity M L]
    change 7 / 10 * (N : ℝ) ≤ ∑ n ∈ Icc 1 N,
      ((M * ArithmeticFunction.log - M * L * (zeta : ArithmeticFunction ℝ)) (a174989 n) -
       ((M * (zeta : ArithmeticFunction ℝ) - 1) * (vonMangoldt - L)) (a174989 n))
    rw [sum_sub_distrib]
    have upper : (∑ n ∈ Icc 1 N, ((M * (zeta : ArithmeticFunction ℝ) - 1) *
        (vonMangoldt - L)) (a174989 n)) ≤ 1 / 5 * (N : ℝ) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hII
      exact fun n _ => bilinear k (a174989 n) (by omega)
    calc
      _ = 9 / 10 * (N : ℝ) - 1 / 5 * (N : ℝ) := by ring
      _ ≤ _ := sub_le_sub (hK k (by omega)) upper
  have high : (∑ n ∈ Icc 1 N, (vonMangoldt - L) (a174989 n)) ≤ 2 / 3 * (N : ℝ) := by
    apply le_trans _ (hA N (by omega))
    rw [sum_filter]
    apply sum_le_sum
    intro n hn
    change vonMangoldt (a174989 n) - (if a174989 n ≤ k then vonMangoldt (a174989 n) else 0)
      ≤ if ¬(a174989 n).Prime then vonMangoldt (a174989 n) else 0
    by_cases hp : (a174989 n).Prime
    · have hnb : n ≤ b := hb (show n ∈ {i : ℕ | 1 ≤ i ∧ (a174989 i).Prime} from
        ⟨(mem_Icc.mp hn).1, hp⟩)
      have hnk : a174989 n ≤ k := (strict_prefix.monotone hnb).trans (by omega)
      simp [hp, hnk]
    · simp only [hp, not_false_eq_true, if_true]
      split <;> simp [vonMangoldt_nonneg]
  linarith

end OMA.R_oeis_a174989_R3
