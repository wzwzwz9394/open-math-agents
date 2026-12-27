import OMAReductions.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
We use the Fejér identity, major-arc estimate, and Selberg interval bound
from the imported reductions. The Mertens estimate below is reproduced from
@ivillar's public proof in lefttosolve2/open-math-agents on main, file
proofs/Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1.lean,
blob 440d9d5db87e1facacd4fbdf536143400e2c929a.
-/

section
open Finset Real Nat


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fdb824436f90ba3c47f469c90d238beadccf051f/proofs/Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Step Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1
-- Credit: @ivillar
-- H1 := ∃ c₀ > 0, ∀ x ≥ 2, c₀ / log x ≤ ∏_{p ≤ x prime} (1 - 1/p)   (a Mertens-type lower bound)
--
-- Proof outline (elementary, discrete):
--  1. Legendre: ∑_{p ≤ n} ⌊n/p⌋ log p ≤ log n! (via ∑_{d ∣ m} Λ d = log m), with log n! ≤ n log n
--     and Chebyshev θ(n) ≤ n log 4 (Mathlib) gives A(n) := ∑_{p ≤ n} log p / p ≤ log n + log 4.
--  2. Summation by parts as an induction on n: with G(n) := ∑_{p ≤ n} -log(1 - 1/p),
--     G(n) - A(n)/log n ≤ log log n - log log 2 + log 4/log 2 - log 4/log n + 1 - 1/n,
--     using 1 - 1/t ≤ log t to telescope log log n, and -log(1 - 1/p) ≤ 1/p + 1/(p(p-1)).
--  3. Hence G(x) ≤ log log x + C, and exponentiating gives the product bound with c₀ = exp(-C).

open Real Finset

namespace OMA.Mertens687
lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [factorial_succ, cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (by omega)]
    push_cast
    ring

lemma sum_floor_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq]
  have key : ∀ m ∈ Ioc 0 n,
      ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        ≤ Real.log m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      simp only [mem_Ioc] at hm
      omega
    rw [← ArithmeticFunction.vonMangoldt_sum]
    calc ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        = ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m),
            ArithmeticFunction.vonMangoldt p := by
          apply sum_congr rfl
          intro p hp
          simp only [mem_filter, mem_range] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      _ ≤ ∑ i ∈ m.divisors, ArithmeticFunction.vonMangoldt i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, mem_range] at hp
            simp only [mem_divisors]
            exact ⟨hp.2, hm0⟩
          · intro i _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      = ∑ m ∈ Ioc 0 n,
          ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p := by
        simp_rw [sum_filter (s := (range (n + 1)).filter Nat.Prime)]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul, Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ m ∈ Ioc 0 n, Real.log m := sum_le_sum key

lemma theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (cast_nonneg n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
  exact h1

lemma A_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log n + Real.log 4 := by
  have h1 := sum_floor_log_le n
  have h2 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle := factorial_le_pow n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast factorial_pos n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
          apply log_le_log hpos
          exact_mod_cast hle
      _ = n * Real.log n := by rw [Real.log_pow]
  have h3 := theta_le n
  have h4 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p := by
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := log_nonneg (by exact_mod_cast hp'.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    have hdm := div_add_mod n p
    have hmod := mod_lt n hp'.pos
    have e1 : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hdm.symm
    have e2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hmod
    nlinarith
  have h5 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
        - ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left h6 hn'

lemma filter_succ (n : ℕ) :
    (range (n + 1 + 1)).filter Nat.Prime
      = if (n + 1).Prime then insert (n + 1) ((range (n + 1)).filter Nat.Prime)
        else (range (n + 1)).filter Nat.Prime := by
  rw [range_add_one (n := n + 1), filter_insert]

lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n + 1)).filter Nat.Prime := by
  simp

lemma step_bound (n : ℕ) (hn : 1 ≤ n) :
    -Real.log (1 - ((n + 1 : ℕ) : ℝ)⁻¹) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  have e : (1 : ℝ) - ((n : ℝ) + 1)⁻¹ = n / (n + 1) := by field_simp; ring
  rw [e, log_div hn'.ne' (by positivity)]
  have h := log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
  rw [log_div (by positivity) hn'.ne'] at h
  have e2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by
    field_simp
    ring
  rw [e2] at h
  linarith

lemma main_ind (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
      - (∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p) / Real.log n
      ≤ Real.log (Real.log n) - Real.log (Real.log 2) + Real.log 4 / Real.log 2
        - Real.log 4 / Real.log n + 1 - 1 / n := by
  induction n, hn using le_induction with
  | base =>
    have hP : (range (2 + 1)).filter Nat.Prime = {2} := by decide
    rw [hP, sum_singleton, sum_singleton]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log 2 < 1 := by
      have := log_two_lt_d9
      linarith
    push_cast
    have e1 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [e1, log_inv]
    have e2 : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by field_simp
    rw [e2]
    linarith
  | succ n hn ih =>
    set S := (range (n + 1)).filter Nat.Prime with hS
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hL' : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hLL : Real.log n < Real.log ((n : ℝ) + 1) := log_lt_log (by linarith) (by linarith)
    have hA := A_le n (by omega)
    have hA0 : 0 ≤ ∑ p ∈ S, Real.log p / p := by
      apply sum_nonneg
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      exact div_nonneg (log_nonneg (by exact_mod_cast hp'.one_lt.le)) (cast_nonneg p)
    -- the increment
    have hinc : ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
        - (∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, Real.log p / p) / Real.log ((n : ℝ) + 1)
        ≤ ∑ p ∈ S, -Real.log (1 - (p : ℝ)⁻¹) - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
          + (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) := by
      rw [filter_succ]
      split_ifs with hpr
      · rw [sum_insert (not_mem_filter n), sum_insert (not_mem_filter n)]
        have hsb := step_bound n (by omega)
        have e : Real.log (((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) / Real.log ((n : ℝ) + 1)
            = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
        rw [add_div, e]
        linarith
      · have : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) := by
          rw [div_sub_div _ _ (by positivity) (by positivity)]
          apply div_nonneg <;> nlinarith
        linarith
    -- the change of logarithm in the denominator
    have hden : (∑ p ∈ S, Real.log p / p) / Real.log n - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
        ≤ Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)
          + Real.log 4 / Real.log n - Real.log 4 / Real.log ((n : ℝ) + 1) := by
      have hd : 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ hL.ne' hL'.ne']
        apply div_nonneg <;> nlinarith
      have h1 : (∑ p ∈ S, Real.log p / p) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
          ≤ (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hA hd
      have h2 : 1 - (Real.log ((n : ℝ) + 1) / Real.log n)⁻¹ ≤ Real.log (Real.log ((n : ℝ) + 1) / Real.log n) :=
        one_sub_inv_le_log_of_pos (by positivity)
      rw [log_div hL'.ne' hL.ne', inv_div] at h2
      have e3 : (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
          = (1 - Real.log n / Real.log ((n : ℝ) + 1)) + (Real.log 4 / Real.log n - Real.log 4 / Real.log ((n : ℝ) + 1)) := by
        field_simp
      have e4 : (∑ p ∈ S, Real.log p / p) / Real.log n - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
          = (∑ p ∈ S, Real.log p / p) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by ring
      rw [e4]
      linarith
    push_cast
    linarith

theorem mertens_lower : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℕ, 2 ≤ x →
    c₀ / Real.log (x : ℝ) ≤
      ∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
  refine ⟨exp (-(1 + Real.log 4 / Real.log 2
    + (-Real.log (Real.log 2) + Real.log 4 / Real.log 2 + 1))), exp_pos _, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hind := main_ind x hx
  have hA := A_le x (by omega)
  have hL2 : Real.log 2 ≤ Real.log x := log_le_log (by norm_num) (by exact_mod_cast hx)
  have hAdiv : (∑ p ∈ (range (x + 1)).filter Nat.Prime, Real.log p / p) / Real.log x
      ≤ 1 + Real.log 4 / Real.log 2 := by
    rw [div_le_iff₀ hL]
    have h1 : Real.log 4 ≤ Real.log 4 / Real.log 2 * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith
    nlinarith
  have h4 : 0 ≤ Real.log 4 / Real.log x := div_nonneg hK hL.le
  have h5 : 0 ≤ 1 / (x : ℝ) := by positivity
  have hG : ∑ p ∈ (range (x + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
      ≤ Real.log (Real.log x) + (1 + Real.log 4 / Real.log 2
        + (-Real.log (Real.log 2) + Real.log 4 / Real.log 2 + 1)) := by
    linarith
  have hfac_pos : ∀ p ∈ (range (x + 1)).filter Nat.Prime, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hprod_pos : 0 < ∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    prod_pos hfac_pos
  have hlogprod : Real.log (∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
      = -∑ p ∈ (range (x + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹) := by
    rw [log_prod (fun p hp => (hfac_pos p hp).ne'), sum_neg_distrib, neg_neg]
  rw [← log_le_log_iff (div_pos (exp_pos _) hL) hprod_pos, hlogprod,
    log_div (exp_pos _).ne' hL.ne', log_exp]
  linarith

end OMA.Mertens687

end

/- Scale comparisons for the prime cutoff and the short interval. -/

namespace Oscillation
open Finset Real Filter
noncomputable section

def width (x : ℕ) := Nat.log 2 x + 1
def cut (x : ℕ) := x / width x
def primes (x : ℕ) := (range (x+1)).filter Nat.Prime
def tail (x : ℕ) := (primes x).filter (cut x < ·)

lemma width_pos (x : ℕ) : 0 < width x := Nat.succ_pos _

lemma small_cut (x : ℕ) : cut x ≤ x := Nat.div_le_self _ _

lemma mem_primes {x p : ℕ} : p ∈ primes x ↔ p ≤ x ∧ Nat.Prime p := by
  simp [primes]

lemma tail_prime {x p : ℕ} (h : p ∈ tail x) : Nat.Prime p :=
  (mem_primes.mp (mem_filter.mp h).1).2

lemma tail_le {x p : ℕ} (h : p ∈ tail x) : p ≤ x :=
  (mem_primes.mp (mem_filter.mp h).1).1

lemma tail_lt {x p : ℕ} (h : p ∈ tail x) : cut x < p :=
  (mem_filter.mp h).2

lemma width_bound {x : ℕ} (hx : 2 ≤ x) : (width x:ℝ) ≤ 4 * log x := by
  have hp := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have h := log_le_log (by positivity) (Nat.cast_le.mpr hp)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  have h1 : (1:ℝ) ≤ Nat.log 2 x :=
    by exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by simpa using hx : 2^1 ≤ x))
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  rw [width,Nat.cast_succ]
  nlinarith

lemma root_lower {ε : ℝ} (he : 0 < ε) (J : ℕ) :
    ∀ᶠ x : ℕ in atTop, 2 ≤ x ∧ 2^J ≤ ⌊(x:ℝ)^(ε/16)⌋₊ := by
  let t := ε/16
  have ht : 0 < t := by dsimp [t]; positivity
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop ⌈((↑((2:ℕ)^J):ℝ) ^ t⁻¹)⌉₊] with x hx h
  refine ⟨hx,Nat.le_floor ?_⟩
  have h1 := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have h2 := rpow_le_rpow (by positivity) h1 ht.le
  rwa [← rpow_mul (by positivity), inv_mul_cancel₀ ht.ne',rpow_one] at h2

structure Scales (x y L J : ℕ) (C : ℝ) : Prop where
  hx : 2 ≤ x
  hy : 2 ≤ y
  hL : x ≤ L
  hz : y ≤ cut x
  hw : width x ≤ cut x
  hJ : J ≤ width L
  log_lo : (J:ℝ) ≤ 2 * log x
  log_hi : log x ≤ C * log y
  power : (x:ℝ) * (y:ℝ)^7 ≤ 4 * L

lemma scales {x J : ℕ} {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) (hx : 2 ≤ x)
    (hJ : 1 ≤ J) (hC : 4 * (32/ε) ≤ J)
    (hroot : 2^J ≤ ⌊(x:ℝ)^(ε/16)⌋₊) :
    Scales x ⌊(x:ℝ)^(ε/16)⌋₊ (⌈(x:ℝ)^(1+ε)⌉₊/2) J (32/ε) := by
  let y := ⌊(x:ℝ)^(ε/16)⌋₊
  let L := ⌈(x:ℝ)^(1+ε)⌉₊/2
  have hy : 2 ≤ y := (show 2 ≤ (2:ℕ)^J by
    exact (pow_one 2).ge.trans (Nat.pow_le_pow_right (by decide) hJ)).trans hroot
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hx0 : 0 < (x:ℝ) := by linarith
  have hy0 : 0 < (y:ℝ) := by linarith
  have hy1 : (1:ℝ) ≤ y := by linarith
  have root : (y:ℝ)^16 ≤ (x:ℝ)^ε := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) y)
      (Nat.floor_le (by positivity : 0 ≤ (x:ℝ)^(ε/16))) 16
    rw [← rpow_natCast ((x:ℝ)^(ε/16)), ←rpow_mul hx0.le,
      show ε/16 * ((16:ℕ):ℝ) = ε by norm_num] at h
    exact h
  have hxy : y^16 ≤ x := by
    have h := root.trans (rpow_le_rpow_of_exponent_le (by linarith) he1.le)
    rw [rpow_one] at h
    exact_mod_cast h
  have hyx : y ≤ x := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans hxy
  have hceil : (x:ℝ) * (y:ℝ)^16 ≤ ↑(2*L+1:ℕ) := by
    apply (mul_le_mul_of_nonneg_left root hx0.le).trans
    rw [show (x:ℝ) * (x:ℝ)^ε = (x:ℝ)^(1+ε) by rw [rpow_add hx0,rpow_one]]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold L;omega))
  have hL : x ≤ L := by
    have h2 : (2:ℝ) ≤ (y:ℝ)^16 :=
      hy'.trans ((pow_one _).ge.trans (pow_le_pow_right₀ hy1 (by decide)))
    have h3 := (mul_le_mul_of_nonneg_left h2 hx0.le).trans hceil
    have h4 : x*2 ≤ 2*L+1 := by exact_mod_cast h3
    omega
  have hlog : log x ≤ (32/ε) * log y := by
    have hlt : (x:ℝ)^(ε/16) ≤ (y:ℝ)^2 :=
      (Nat.lt_floor_add_one _).le.trans (by nlinarith)
    have h := log_le_log (by positivity) hlt
    rw [log_rpow hx0,log_pow] at h
    norm_num at h
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith
  have hw : width x ≤ y^2 := by
    have ha : 4 * (32/ε) ≤ (y:ℝ) :=
      hC.trans (Nat.cast_le.mpr (Nat.lt_two_pow_self.le.trans hroot))
    have hb := log_le_sub_one_of_pos hy0
    have hc : (width x:ℝ) ≤ (y:ℝ)^2 := by
      calc
        _ ≤ 4 * log x := width_bound hx
        _ ≤ 4 * ((32/ε) * log y) := mul_le_mul_of_nonneg_left hlog (by norm_num)
        _ = 4 * (32/ε) * log y := by ring
        _ ≤ y * (y:ℝ) := mul_le_mul ha (by linarith) (log_nonneg hy1) hy0.le
        _ = _ := (sq _).symm
    exact_mod_cast hc
  have hdiv : y^2 ≤ cut x := by
    apply (Nat.le_div_iff_mul_le (width_pos x)).mpr
    calc
      _ ≤ y^2 * y^2 := Nat.mul_le_mul_left _ hw
      _ = y^4 := by ring
      _ ≤ y^16 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hxy
  have hlarge := hroot.trans hyx
  have hJ' : J ≤ width L :=
    (Nat.le_log_of_pow_le (by decide) (hlarge.trans hL)).trans (Nat.le_succ _)
  have hJlog : (J:ℝ) ≤ 2 * log x := by
    have h := log_le_log (by positivity) (Nat.cast_le.mpr hlarge)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) J)]
  have hpow : (x:ℝ)*(y:ℝ)^7 ≤ 4*L := by
    have h := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by decide : 7 ≤ 16))
      hx0.le).trans hceil
    apply h.trans
    exact_mod_cast (show 2*L+1 ≤ 4*L by omega)
  exact ⟨hx,hy,hL,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hdiv,hw.trans hdiv,
    hJ',hJlog,hlog,hpow⟩

end
end Oscillation

/- Primes above x / (floor(log₂ x)+1) have vanishing reciprocal sum. -/

namespace Oscillation
open Finset Real
noncomputable section

lemma tail_log {x p : ℕ} (hp : p ∈ tail x) (hw : width x ≤ cut x) :
    log x ≤ 2 * log p := by
  have h1 := tail_lt hp
  have h2 : x < p * width x := (Nat.div_lt_iff_lt_mul (width_pos x)).mp h1
  have h3 : x ≤ p^2 := h2.le.trans
    (by rw [sq]; exact Nat.mul_le_mul_left _ (hw.trans h1.le))
  have hx := (tail_prime hp).pos.trans_le (tail_le hp)
  have h := log_le_log (by exact_mod_cast hx) (Nat.cast_le.mpr h3)
  rw [Nat.cast_pow,log_pow] at h
  simpa using h

lemma theta {S : Finset ℕ} {x : ℕ} (hs : S ⊆ x.primesLE) :
    ∑ p ∈ S, log p ≤ log 4 * x := by
  apply le_trans (b := ∑ p ∈ x.primesLE, log p)
  · exact sum_le_sum_of_subset_of_nonneg hs fun _ hp _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  · rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)

lemma reciprocal_tail {x y L J K : ℕ} {C : ℝ} (hs : Scales x y L J C)
    (hk : 0 < K) (hjk : K^2 ≤ J) :
    (K:ℝ) * (∑ p ∈ tail x, (p:ℝ)⁻¹) ≤ 16 * log 4 := by
  have hx := hs.hx
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  let S := (tail x).filter fun p => p ≤ x/K
  let T := (tail x).filter fun p => ¬ p ≤ x/K
  have he : (∑ p ∈ S, (p:ℝ)⁻¹) + ∑ p ∈ T, (p:ℝ)⁻¹ =
      ∑ p ∈ tail x, (p:ℝ)⁻¹ := sum_filter_add_sum_filter_not _ (· ≤ x/K) _
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have ha : (x:ℝ) * (∑ p ∈ S, (p:ℝ)⁻¹) ≤ 8 * (log 4 * ↑(x/K:ℕ)) := by
    have sub : S ⊆ (x/K).primesLE := fun p h => Nat.mem_primesLE.mpr
      ⟨(mem_filter.mp h).2,tail_prime (mem_filter.mp h).1⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left (theta sub) (by norm_num : (0:ℝ) ≤ 8))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have h := (mem_filter.mp hp).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast (tail_prime h).pos
    have hh := (Nat.div_lt_iff_lt_mul (width_pos x)).mp (tail_lt h)
    have hh' : (x:ℝ) ≤ width x * (p:ℝ) := by rw [mul_comm];exact_mod_cast hh.le
    rw [← div_eq_mul_inv]
    apply ((div_le_iff₀ hp0).mpr hh').trans
    linarith [width_bound hx, tail_log h hs.hw]
  have hb : (x:ℝ) * (K * ∑ p ∈ T, (p:ℝ)⁻¹) ≤ 8 * (log 4 * x) := by
    have sub : T ⊆ x.primesLE := fun p h => Nat.mem_primesLE.mpr
      ⟨tail_le (mem_filter.mp h).1,tail_prime (mem_filter.mp h).1⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left (theta sub) (by norm_num : (0:ℝ) ≤ 8))
    rw [← mul_assoc,mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have h := (mem_filter.mp hp).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast (tail_prime h).pos
    have hh := (Nat.div_lt_iff_lt_mul hk).mp (lt_of_not_ge (mem_filter.mp hp).2)
    have hh' : (x:ℝ) * K ≤ (K:ℝ)^2 * p :=
      by exact_mod_cast (show x*K ≤ K^2*p by nlinarith [Nat.mul_le_mul_right K hh.le])
    rw [← div_eq_mul_inv]
    apply ((div_le_iff₀ hp0).mpr hh').trans
    have hJ : (K:ℝ)^2 ≤ J := by exact_mod_cast hjk
    linarith [hs.log_lo,tail_log h hs.hw,sq_nonneg (K:ℝ)]
  have hc : (K:ℝ) * ↑(x/K:ℕ) ≤ x := by exact_mod_cast Nat.mul_div_le x K
  apply le_of_mul_le_mul_left _ hx0
  rw [←he,mul_add,mul_add]
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_left hc h4]

end
end Oscillation

/- Only a sparse set of rough multiples can change the statistic. -/

namespace Oscillation
open Finset Real
open OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1 (selberg_rough_Icc_upper)
noncomputable section
open scoped Classical

def rough (x n : ℕ) : Prop := ∀ p ≤ x, Nat.Prime p → ¬ p ∣ n

def bad (x M L v p : ℕ) :=
  (range L).filter fun u => rough (cut x) (M+L+u-v) ∧ p ∣ M+L+u-v

lemma bad_card {x y L M p v : ℕ} (hp : 0 < p) (hv : v < L) (hzy : y ≤ cut x) :
    (bad x M L v p).card ≤
      ((Icc (M/p+1) (M/p + (2*L/p+1))).filter fun n =>
        ∀ q ≤ y, Nat.Prime q → ¬ q ∣ n).card := by
  let f (u : ℕ) := (M+L+u-v)/p
  have hmul (u) (hu : u ∈ bad x M L v p) : f u * p = M+L+u-v :=
    Nat.div_mul_cancel (mem_filter.mp hu).2.2
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨huL,hrough,_⟩ := mem_filter.mp hu
    have hlt := mem_range.mp huL
    have h1 := hmul u hu
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    · have h2 : M < p * (M/p+1) := Nat.lt_mul_div_succ _ hp
      have h3 : 2*L < p * (2*L/p+1) := Nat.lt_mul_div_succ _ hp
      have h4 : f u * p < (M/p + (2*L/p+1) + 1) * p := by
        have hu' : M+L+u-v ≤ M+2*L := by omega
        linarith
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hp).mp h4)
    · intro q hq hqp hd
      exact hrough q (hq.trans hzy) hqp (h1 ▸ dvd_mul_of_dvd_left hd p)
  · intro a ha b hb e
    have h1 := hmul a ha
    have h2 := hmul b hb
    rw [e] at h1
    omega

lemma interval_estimate {x y L J p : ℕ} {C : ℝ} (hs : Scales x y L J C)
    (hc : 0 < C) (hp : p ∈ tail x) :
    ((↑(2*L/p+1:ℕ):ℝ) / log y + 4 * (y:ℝ)^6) * log x ≤
      20 * C * L * (p:ℝ)⁻¹ := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (tail_prime hp).pos
  have hpx : (p:ℝ) ≤ x := by exact_mod_cast tail_le hp
  have hpl : (p:ℝ) ≤ L := by exact_mod_cast (tail_le hp).trans hs.hL
  have hy : (1:ℝ) < y := by exact_mod_cast hs.hy
  have hly := log_pos hy
  have hlog := hs.log_hi
  have hdiv : (↑(2*L/p:ℕ):ℝ) ≤ 2*L / (p:ℝ) := by
    simpa using (Nat.cast_div_le (α:=ℝ) (m:=2*L) (n:=p))
  have hY : (↑(2*L/p+1:ℕ):ℝ) * p ≤ 3*L := by
    rw [Nat.cast_add_one]
    linarith [(le_div_iff₀ hp0).mp hdiv]
  have hpy : (p:ℝ) * (y:ℝ)^7 ≤ 4*L :=
    (mul_le_mul_of_nonneg_right hpx (by positivity)).trans hs.power
  have hyl : log y ≤ y := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hy)]
  rw [← div_eq_mul_inv,le_div_iff₀ hp0]
  have hmul : (↑(2*L/p+1:ℕ):ℝ) / log y * log x * p ≤ 3*L*C := by
    calc
      _ ≤ (↑(2*L/p+1:ℕ):ℝ) / log y * (C*log y) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
          hp0.le
      _ = (↑(2*L/p+1:ℕ):ℝ) * p * C := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hY hc.le
  have herr : 4 * (y:ℝ)^6 * log x * p ≤ 16 * L * C := by
    calc
      _ ≤ 4 * (y:ℝ)^6 * (C*y) * p := by
        have hxy := hlog.trans (mul_le_mul_of_nonneg_left hyl hc.le)
        gcongr
      _ = 4 * ((p:ℝ) * (y:ℝ)^7) * C := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hpy hc.le]
  linarith [mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) L)]

lemma bad_bound {x y L J M p v : ℕ} {C : ℝ} (hs : Scales x y L J C)
    (hc : 0 < C) (hp : p ∈ tail x) (hv : v < L) :
    ((bad x M L v p).card:ℝ) * log x ≤ 20 * C * L * (p:ℝ)⁻¹ := by
  have hlog := log_nonneg (by exact_mod_cast (show 1 ≤ x from one_le_two.trans hs.hx) :
    (1:ℝ) ≤ x)
  have h := (Nat.cast_le (α:=ℝ)).mpr
    (bad_card (M:=M) (tail_prime hp).pos hv hs.hz)
  have hb := h.trans (selberg_rough_Icc_upper hs.hy _ _)
  exact (mul_le_mul_of_nonneg_right hb hlog).trans (interval_estimate hs hc hp)

def row (z M L v : ℕ) := (range L).filter fun u => rough z (M+L+u-v)

lemma row_le (x M L v : ℕ) : row x M L v ⊆ row (cut x) M L v := by
  intro u hu
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨h1,fun p hp => h2 p (hp.trans (small_cut _))⟩

lemma row_diff (x M L v : ℕ) :
    row (cut x) M L v \ row x M L v ⊆ (tail x).biUnion (bad x M L v) := by
  intro u hu
  obtain ⟨hcut,hx⟩ := mem_sdiff.mp hu
  obtain ⟨hul,hr⟩ := mem_filter.mp hcut
  have hnr : ¬ rough x (M+L+u-v) := fun h => hx (mem_filter.mpr ⟨hul,h⟩)
  unfold rough at hnr
  push Not at hnr
  obtain ⟨p,hp,hpr,dv⟩ := hnr
  have hp' : cut x < p := lt_of_not_ge fun h => hr p h hpr dv
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_primes.mpr ⟨hp,hpr⟩,hp'⟩,
    mem_filter.mpr ⟨hul,hr,dv⟩⟩

lemma row_loss {x y L J K M v : ℕ} {C : ℝ} (hs : Scales x y L J C)
    (hc : 0 < C) (hk : 0 < K) (hjk : K^2 ≤ J) (hv : v < L) :
    (K:ℝ) * (((row (cut x) M L v).card:ℝ) - (row x M L v).card) * log x ≤
      20 * C * L * (16 * log 4) := by
  have hlog : 0 ≤ log x := log_nonneg (by exact_mod_cast (show 1 ≤ x from one_le_two.trans hs.hx))
  have hle := row_le x M L v
  have hb := (card_le_card (row_diff x M L v)).trans card_biUnion_le
  rw [card_sdiff_of_subset hle] at hb
  have hb' := (Nat.cast_le (α:=ℝ)).mpr hb
  rw [Nat.cast_sub (card_le_card hle),Nat.cast_sum] at hb'
  calc
    _ ≤ (K:ℝ) * (∑ p ∈ tail x, ((bad x M L v p).card:ℝ)) * log x := by gcongr
    _ = (K:ℝ) * ∑ p ∈ tail x, ((bad x M L v p).card:ℝ) * log x := by
      rw [mul_assoc,sum_mul]
    _ ≤ (K:ℝ) * ∑ p ∈ tail x, 20 * C * L * (p:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ hp => bad_bound hs hc hp hv)
        (Nat.cast_nonneg _)
    _ = 20*C*L * (K * ∑ p ∈ tail x,(p:ℝ)⁻¹) := by rw [← mul_sum,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_tail hs hk hjk) (by positivity)

end
end Oscillation

/- Passing from the loss in rough survivors to the whole Fourier sum. -/

namespace Oscillation
open Finset Real
open OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1 (ramanujan_fejer_identity)
noncomputable section
open scoped Classical

def density (x : ℕ) := ∏ p ∈ primes x, (1 - (p:ℝ)⁻¹)
def prim (x : ℕ) := ∏ p ∈ primes x, p
def term (M L d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) *
    ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d),
      Real.cos (2 * Real.pi * (r : ℝ) * ((M + L : ℕ) : ℝ) / (d : ℝ)) *
        (‖∑ u ∈ range L,
          Complex.exp (((2 * Real.pi * (r : ℝ) * (u : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 /
          (L : ℝ))

def full (x M L : ℕ) := ∑ d ∈ (prim x).divisors, term M L d

lemma row_identity (x M L : ℕ) (hL : 1 ≤ L) :
    (L:ℝ) * (density x * full x M L) =
      ∑ v ∈ range L, ((row x M L v).card:ℝ) := by
  have h := ramanujan_fejer_identity x M L hL
  dsimp only at h
  unfold density full prim primes term
  rw [← h,mul_div_cancel₀ _ (by exact_mod_cast (show L ≠ 0 by omega)),sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_boole]
  congr 2
  exact filter_congr fun _ _ => Iff.rfl

def base (x : ℕ) := ∏ p ∈ (primes x).filter (fun p => p ≤ cut x), p

lemma same_row {x a b L v : ℕ} (he : a % base x = b % base x) (hv : v < L) :
    row (cut x) a L v = row (cut x) b L v := by
  unfold row
  apply filter_congr
  intro u _
  have hmod (p : ℕ) (hp : p ≤ cut x) (hpr : Nat.Prime p) :
      p ∣ a+L+u-v ↔ p ∣ b+L+u-v := by
    have hm : p ∣ base x := dvd_prod_of_mem (fun p : ℕ => p)
      (mem_filter.mpr ⟨mem_primes.mpr ⟨hp.trans (small_cut _),hpr⟩,hp⟩)
    have h : a ≡ b [MOD p] := Nat.ModEq.of_dvd hm he
    rw [show a+L+u-v = a+(L+u-v) by omega,show b+L+u-v = b+(L+u-v) by omega,
      Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h0 => Eq.trans (Eq.symm (h.add_right _)) h0,
      fun h0 => Eq.trans (h.add_right _) h0⟩
  exact ⟨fun h p hp hpr dv => h p hp hpr ((hmod p hp hpr).mpr dv),
    fun h p hp hpr dv => h p hp hpr ((hmod p hp hpr).mp dv)⟩

lemma full_scaled {x y L J K a b : ℕ} {C : ℝ} (hs : Scales x y L J C)
    (hc : 0 < C) (hk : 0 < K) (hjk : K^2 ≤ J)
    (he : a % base x = b % base x) :
    (full x a L - full x b L) * ((K:ℝ) * (density x * log x)) ≤
      (20*C * (16*log 4)) * L := by
  have hL : 1 ≤ L := (one_le_two.trans hs.hx).trans hs.hL
  have hl : 0 ≤ log x := log_nonneg (by exact_mod_cast (one_le_two.trans hs.hx))
  have line (v) (hv : v ∈ range L) :
      (K:ℝ) * (((row x a L v).card:ℝ) - (row x b L v).card) * log x ≤
      20*C*L * (16*log 4) := by
    have hca := card_le_card (row_le x a L v)
    rw [same_row he (mem_range.mp hv)] at hca
    refine le_trans ?_ (row_loss (M:=b) hs hc hk hjk (mem_range.mp hv))
    gcongr
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by exact_mod_cast hL)
  calc
    _ = (K:ℝ) * (L * (density x * full x a L) - L * (density x * full x b L)) *
          log x := by ring
    _ = ∑ v ∈ range L, (K:ℝ) * (((row x a L v).card:ℝ) - (row x b L v).card) *
          log x := by
        rw [row_identity _ _ _ hL,row_identity _ _ _ hL,←sum_sub_distrib,mul_sum,sum_mul]
    _ ≤ ∑ _v ∈ range L, 20*C*L * (16*log 4) := sum_le_sum line
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

lemma full_bound {x y L J K a b : ℕ} {C θ c : ℝ} (hs : Scales x y L J C)
    (hc : 0 < C) (hk : 0 < K) (hjk : K^2 ≤ J)
    (ht : 0 < θ) (hc0 : 0 < c) (hm : c / log x ≤ density x)
    (hK : 16*(20*C*(16*log 4)) ≤ K*c*θ)
    (he : a % base x = b % base x) :
    |full x a L - full x b L| ≤ θ * L / 16 := by
  have hl : 0 < log x := log_pos (by exact_mod_cast hs.hx)
  have h1 : c ≤ density x * log x := (div_le_iff₀ hl).mp hm
  have h2 : 0 < (K:ℝ)*(density x * log x) := mul_pos
    (by exact_mod_cast hk) (hc0.trans_le h1)
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) K)
  have h4 : (20*C * (16*log 4)) * L ≤ θ * L / 16 * (K * (density x * log x)) := by
    have h5 := hK.trans (mul_le_mul_of_nonneg_right h3 ht.le)
    linarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) L)]
  have h6 := le_of_mul_le_mul_right ((full_scaled hs hc hk hjk he).trans h4) h2
  have h7 := le_of_mul_le_mul_right ((full_scaled hs hc hk hjk he.symm).trans h4) h2
  exact abs_le.mpr ⟨by linarith,h6⟩

end
end Oscillation

/- The major arcs cost a vanishing fraction of L. -/

namespace Oscillation
open Finset Real Filter
open OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1 (ramanujan_major_arc_bound)
noncomputable section

def major (x M L D : ℕ) := ∑ d ∈ (prim x).divisors.filter
  (fun d => 1 < d ∧ d ≤ D), term M L d

def minor (x M L D : ℕ) := ∑ d ∈ (prim x).divisors.filter
  (fun d => D < d), term M L d

lemma mode_one (a b L : ℕ) : term a L 1 = term b L 1 := by
  have h : ((range 1).filter fun r => Nat.Coprime r 1) = {0} := by decide
  simp only [term,h,sum_singleton,Nat.cast_zero,mul_zero,zero_mul]

lemma split_modes (x a b L D : ℕ) :
    full x a L - full x b L =
      (major x a L D - major x b L D) + (minor x a L D - minor x b L D) := by
  simp only [full,major,minor,← sum_sub_distrib,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  by_cases h1 : d = 1
  · subst d
    simp [mode_one a b L]
  · by_cases h2 : D < d
    · simp [h2,not_le.mpr h2]
    · simp [h2,le_of_not_gt h2,show 1 < d by omega]

lemma major_bound {x M L J : ℕ} {θ : ℝ} (hL : 1 ≤ L) (ht : 0 < θ)
    (hj : J ≤ width L) (hjt : 16 ≤ θ * J) :
    |major x M L (cut L)| ≤ θ * L / 16 := by
  have b : |major x M L (cut L)| ≤ 3 * (cut L:ℝ)^2 / (4 * L) :=
    ramanujan_major_arc_bound x M L (cut L) hL
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hw0 : (1:ℝ) ≤ width L := by exact_mod_cast width_pos L
  have hw : (0:ℝ) < width L := zero_lt_one.trans_le hw0
  have hsq : 16 ≤ θ * (width L:ℝ)^2 := by
    refine hjt.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    exact (Nat.cast_le.mpr hj).trans (by nlinarith)
  have hd : (cut L:ℝ) ≤ L / (width L:ℝ) := Nat.cast_div_le
  apply b.trans
  calc
    _ ≤ 3 * (L / (width L:ℝ))^2 / (4 * L) := by gcongr
    _ = (3 / (4*(width L:ℝ)^2)) * L := by field_simp
    _ ≤ (θ/16) * L := by
      apply mul_le_mul_of_nonneg_right _ hL0.le
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    _ = _ := by ring

lemma minor_bound {x y L J K a b : ℕ} {C θ c : ℝ} (hs : Scales x y L J C)
    (hc : 0 < C) (hk : 0 < K) (hjk : K^2 ≤ J)
    (ht : 0 < θ) (hc0 : 0 < c) (hm : c / log x ≤ density x)
    (hK : 16*(20*C*(16*log 4)) ≤ K*c*θ) (hjt : 16 ≤ θ * J)
    (he : a % base x = b % base x) :
    |minor x a L (cut L) - minor x b L (cut L)| < θ * L / 4 := by
  have hL : 1 ≤ L := (one_le_two.trans hs.hx).trans hs.hL
  have hf := full_bound hs hc hk hjk ht hc0 hm hK he
  rw [split_modes x a b L (cut L)] at hf
  have hfa := abs_le.mp hf
  have ha := abs_le.mp (major_bound (x:=x) (M:=a) hL ht hs.hJ hjt)
  have hb := abs_le.mp (major_bound (x:=x) (M:=b) hL ht hs.hJ hjt)
  have pos := mul_pos ht (show 0 < (L:ℝ) by exact_mod_cast hL)
  rw [abs_lt]
  constructor <;> linarith

lemma oscillation {θ ε : ℝ} (ht : 0 < θ) (he : 0 < ε) (he1 : ε < 1) :
    ∀ᶠ x : ℕ in atTop,
      let L := ⌈(x : ℝ) ^ (1 + ε)⌉₊ / 2
      ∀ a b : ℕ, a % base x = b % base x →
        |minor x a L (cut L) - minor x b L (cut L)| < θ * L / 4 := by
  obtain ⟨c,hc,hm⟩ := OMA.Mertens687.mertens_lower
  let C := 32/ε
  have hC : 0 < C := by unfold C;positivity
  let W := 16*(20*C*(16*log 4))
  have hw : 0 < W := by
    have h4 : 0 < log 4 := log_pos (by norm_num)
    unfold W
    positivity
  obtain ⟨K,hK⟩ := exists_nat_ge (W/(c*θ))
  have hk : 0 < K := by exact_mod_cast (div_pos hw (mul_pos hc ht)).trans_le hK
  have hK' : W ≤ (K:ℝ)*c*θ := by
    rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos hc ht)).mp hK
  obtain ⟨J,hJ⟩ := exists_nat_ge (max (max (4*C) ((K:ℝ)^2)) (16/θ))
  obtain ⟨hjk,hjt⟩ := max_le_iff.mp hJ
  obtain ⟨hjc,hjK⟩ := max_le_iff.mp hjk
  have hJ1 : 1 ≤ J := by
    have h0 : 0 < (J:ℝ) := (mul_pos (by norm_num : (0:ℝ) < 4) hC).trans_le hjc
    exact_mod_cast h0
  have hjt' : 16 ≤ θ * J := by rw [mul_comm];exact (div_le_iff₀ ht).mp hjt
  filter_upwards [root_lower he J] with x hx
  intro L a b hab
  have hs := scales he he1 hx.1 hJ1 hjc hx.2
  exact minor_bound hs hC hk (by exact_mod_cast hjK) ht hc (hm x hx.1) hK' hjt' hab

end
end Oscillation

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro θ ht _ ε he he1
  filter_upwards [Oscillation.oscillation ht he he1] with x hx
  intro L D P Q m T a _ b _ h
  exact hx a b h
