import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1
import Mathlib

open Filter
open scoped Asymptotics Nat

private lemma multichoose_two_eq (m : ℕ) : (2 : ℕ).multichoose m = m + 1 := by
  rw [Nat.multichoose_eq]
  simp [Nat.add_comm, Nat.choose_succ_self_right]

private lemma hasSum_sq_succ_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℝ) ^ 2) * x ^ m) ((1 + x) / (1 - x) ^ 3) := by
  have h1x : 1 - x ≠ 0 := by linarith
  have hpart : ∀ n : ℕ,
      (1 - x) ^ 3 * ∑ m ∈ Finset.range n, ((m + 1 : ℝ) ^ 2) * x ^ m =
        1 + x - (n + 1 : ℝ) ^ 2 * x ^ n +
        (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) * x ^ (n + 1) -
        (n : ℝ) ^ 2 * x ^ (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hpow0 : Tendsto (fun n : ℕ => x ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
  have hpow1 : Tendsto (fun n : ℕ => (n : ℝ) * x ^ n) atTop (nhds 0) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 1 hx0 hx1).congr fun n => by simp
  have hpow2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * x ^ n) atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hx0 hx1
  have hterm1 : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ 2 * x ^ n) atTop (nhds 0) := by
    have h : (fun n : ℕ => (n + 1 : ℝ) ^ 2 * x ^ n) =
        fun n : ℕ => (n : ℝ) ^ 2 * x ^ n + 2 * ((n : ℝ) * x ^ n) + x ^ n := by
      ext n; ring
    rw [h]
    simpa using (hpow2.add (hpow1.const_mul 2)).add hpow0
  have hterm2 : Tendsto (fun n : ℕ => (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) * x ^ (n + 1)) atTop
      (nhds 0) := by
    have h : (fun n : ℕ => (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) * x ^ (n + 1)) =
        fun n : ℕ => x * (2 * ((n : ℝ) ^ 2 * x ^ n) + 2 * ((n : ℝ) * x ^ n) - x ^ n) := by
      ext n; ring
    rw [h]
    simpa using (((hpow2.const_mul 2).add (hpow1.const_mul 2)).sub hpow0).const_mul x
  have hterm3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * x ^ (n + 2)) atTop (nhds 0) := by
    have h : (fun n : ℕ => (n : ℝ) ^ 2 * x ^ (n + 2)) =
        fun n : ℕ => x ^ 2 * ((n : ℝ) ^ 2 * x ^ n) := by
      ext n; ring
    rw [h]
    simpa using hpow2.const_mul (x ^ 2)
  have htend : Tendsto (fun n : ℕ =>
      (1 - x) ^ 3 * ∑ m ∈ Finset.range n, ((m + 1 : ℝ) ^ 2) * x ^ m) atTop (nhds (1 + x)) := by
    have := (((tendsto_const_nhds (x := 1 + x)).sub hterm1).add hterm2).sub hterm3
    simpa [hpart] using this
  have htend' : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, ((m + 1 : ℝ) ^ 2) * x ^ m) atTop
      (nhds ((1 + x) / (1 - x) ^ 3)) := by
    have := htend.div_const ((1 - x) ^ 3)
    have hne : (1 - x) ^ 3 ≠ 0 := pow_ne_zero 3 h1x
    simpa [mul_div_cancel_left₀ _ hne] using this
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).mpr htend'

private lemma arithmeticFactor_one_pos : 0 < RiemannZetaMoments.arithmeticFactor 1 := by
  have hterm : ∀ p : Nat.Primes,
      (1 - 1 / (p : ℝ)) ^ (1 ^ 2) * ∑' m : ℕ, ((1 : ℕ).multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m = 1 := by
    intro p
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hpos : (0 : ℝ) < (p : ℝ) := by linarith
    have hx0 : 0 ≤ (1 / (p : ℝ)) := by positivity
    have hx1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hpos]; linarith
    have hsum : ∑' m : ℕ, ((1 : ℕ).multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m = (1 - 1 / (p : ℝ))⁻¹ := by
      have heq : (fun m : ℕ => ((1 : ℕ).multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m) =
          fun m : ℕ => (1 / (p : ℝ)) ^ m := by
        ext m; simp [Nat.multichoose_eq]
      rw [heq, tsum_geometric_of_lt_one hx0 hx1]
    rw [hsum]
    have hne : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
    simp only [one_pow, pow_one]
    exact mul_inv_cancel₀ hne
  simp_rw [RiemannZetaMoments.arithmeticFactor, hterm]
  norm_num

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : Real.exp (2 * t) ≥ 1 + 2 * t + 2 * t ^ 2 := by
    have := Real.sum_le_exp_of_nonneg (x := 2 * t) (by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hmul : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    calc 1 ≤ (1 - t) * (1 + 2 * t + 2 * t ^ 2) := by nlinarith
      _ ≤ (1 - t) * Real.exp (2 * t) := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * t))).mpr (by linarith)

private lemma arithmeticFactor_two_pos : 0 < RiemannZetaMoments.arithmeticFactor 2 := by
  have hterm : ∀ p : Nat.Primes,
      (1 - 1 / (p : ℝ)) ^ (2 ^ 2) * ∑' m : ℕ, ((2 : ℕ).multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m =
        1 - 1 / (p : ℝ) ^ 2 := by
    intro p
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hpos : (0 : ℝ) < (p : ℝ) := by linarith
    have hx0 : 0 ≤ (1 / (p : ℝ)) := by positivity
    have hx1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hpos]; linarith
    have hsum : ∑' m : ℕ, ((2 : ℕ).multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m =
        (1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 3 := by
      have heq : (fun m : ℕ => ((2 : ℕ).multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m) =
          fun m : ℕ => ((m + 1 : ℝ) ^ 2) * (1 / (p : ℝ)) ^ m := by
        ext m
        rw [multichoose_two_eq]
        push_cast
        ring
      rw [heq]
      exact (hasSum_sq_succ_mul_pow hx0 hx1).tsum_eq
    rw [hsum]
    set x : ℝ := 1 / (p : ℝ)
    have hne : 1 - x ≠ 0 := by linarith
    have hxsq : x ^ 2 = 1 / (p : ℝ) ^ 2 := by simp [x]
    rw [← hxsq]
    field_simp [hne]
    ring
  simp_rw [RiemannZetaMoments.arithmeticFactor, hterm]
  have hsumm : Summable (fun p : Nat.Primes => 1 / (p : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact hnat.comp_injective Subtype.val_injective
  have hmulti : Multipliable (fun p : Nat.Primes => 1 - 1 / (p : ℝ) ^ 2) := by
    have := Real.multipliable_one_add_of_summable (f := fun p : Nat.Primes => -(1 / (p : ℝ) ^ 2))
      hsumm.neg
    simpa [sub_eq_add_neg] using this
  have hle : Real.exp (-2 * ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2) ≤
      ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2) := by
    refine ge_of_tendsto hmulti.hasProd (Eventually.of_forall fun s => ?_)
    have hfin : Real.exp (-2 * ∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
      rw [show -2 * ∑ p ∈ s, 1 / (p : ℝ) ^ 2 = ∑ p ∈ s, (-2 * (1 / (p : ℝ) ^ 2)) by
        rw [Finset.mul_sum], Real.exp_sum]
      refine Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) fun p _ => ?_
      have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
      have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      exact exp_neg_two_mul_le_one_sub (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith)
    have hsum_le : ∑ p ∈ s, 1 / (p : ℝ) ^ 2 ≤ ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2 :=
      hsumm.sum_le_tsum s (fun p _ => by positivity)
    exact (Real.exp_le_exp.mpr (by linarith)).trans hfin
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1.H2 := by
  intro h
  refine ⟨⟨RiemannZetaMoments.arithmeticFactor 1 *
        ∏ j ∈ Finset.range 1, (j ! : ℝ) / (j + 1) !, ?_, h 1⟩,
      ⟨RiemannZetaMoments.arithmeticFactor 2 *
        ∏ j ∈ Finset.range 2, (j ! : ℝ) / (j + 2) !, ?_, h 2⟩⟩
  · exact mul_pos arithmeticFactor_one_pos (by norm_num [Finset.prod_range_succ])
  · exact mul_pos arithmeticFactor_two_pos (by norm_num [Finset.prod_range_succ])
