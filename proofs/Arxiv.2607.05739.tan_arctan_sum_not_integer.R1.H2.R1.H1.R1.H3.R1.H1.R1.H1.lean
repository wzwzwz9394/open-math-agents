import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1

open Finset Filter
open scoped Topology

private def S : ℕ := 10 ^ 92

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  have h' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h
  linarith

-- ============================================================
-- Part 1: Self-contained phaseConst telescoping identity
-- ============================================================

private noncomputable def phaseDefect (x : ℝ) : ℝ :=
  Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x

private noncomputable def angleSum (M : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 M, Real.arctan (1 / (k : ℝ))

private lemma phaseDefect_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ phaseDefect x ∧ phaseDefect x ≤ x ^ 3 := by
  have hd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt phaseDefect (5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2))) y := by
    intro y hy
    have h1p : 1 + y / 2 ≠ 0 := by linarith [hy.1]
    have h1m : 1 - y / 2 ≠ 0 := by linarith [hy.2]
    have h2p : 2 + y ≠ 0 := by linarith [hy.1]
    have h2m : 2 - y ≠ 0 := by linarith [hy.2]
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have h1y : 1 + y ^ 2 ≠ 0 := by positivity
    have hl1 : HasDerivAt (fun z : ℝ => Real.log (1 + z / 2)) ((1 / 2) / (1 + y / 2)) y :=
      (((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).div_const (2 : ℝ))).log h1p).congr_deriv (by simp)
    have hl2 : HasDerivAt (fun z : ℝ => Real.log (1 - z / 2)) ((-(1 / 2)) / (1 - y / 2)) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const (2 : ℝ))).log h1m).congr_deriv (by simp)
    exact ((hl1.sub hl2).sub (Real.hasDerivAt_arctan y)).congr_deriv (by field_simp [h1p, h1m, h2p, h2m, h4, h1y]; ring)
  have hz : phaseDefect 0 = 0 := by simp [phaseDefect]
  constructor
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => by
        have hy' := interior_subset hy
        have h4 : 0 < 4 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
        positivity)
    simpa only [hz] using hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) ⟨hx0, hx1⟩ hx0
  · apply sub_nonneg.mp
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun y hy => (((hasDerivAt_pow 3 y).sub (hd y hy)).continuousAt.continuousWithinAt))
      (fun y hy => ((hasDerivAt_pow 3 y).sub (hd y (interior_subset hy))).hasDerivWithinAt)
      (fun y hy => by
        have hy' := interior_subset hy
        have h4 : 3 ≤ 4 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
        have h1y : 1 ≤ 1 + y ^ 2 := by nlinarith
        have hden : 3 ≤ (4 - y ^ 2) * (1 + y ^ 2) := by nlinarith
        have hdiv : 5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2)) ≤ 3 * y ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg y]
        simpa using sub_nonneg.mpr hdiv)
    simpa [hz] using hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) ⟨hx0, hx1⟩ hx0

private lemma phaseDefect_summable : Summable (fun r : ℕ => phaseDefect (1 / ((r : ℝ) + 1))) := by
  have hbase : Summable (fun r : ℕ => (1 / ((r : ℝ) + 1)) ^ 3) := by
    have h := (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
    have hshift := h.comp_injective (add_left_injective 1)
    refine hshift.congr fun r => ?_
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div, inv_pow]
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hbase
  · exact (phaseDefect_bounds (by positivity) (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) r])).1
  · exact (phaseDefect_bounds (by positivity) (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) r])).2

private lemma phaseConst_eq_sub_tsum (N : ℕ) :
    -Real.log (1 / 2) - ∑' r : ℕ, phaseDefect (1 / ((r : ℝ) + 1)) =
      angleSum N - Real.log ((N : ℝ) + 1 / 2) - ∑' k : ℕ, phaseDefect (1 / (((N + k : ℕ) : ℝ) + 1)) := by
  have hfin_all : ∀ M : ℕ, ∑ r ∈ range M, phaseDefect (1 / ((r : ℝ) + 1)) =
      Real.log ((M : ℝ) + 1 / 2) - Real.log (1 / 2) - angleSum M := by
    intro M
    induction M with
    | zero => simp [angleSum]
    | succ n ih =>
      rw [sum_range_succ, ih]
      have hang : angleSum (n + 1) = angleSum n + Real.arctan (1 / ((n : ℝ) + 1)) := by
        unfold angleSum
        have h1 : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [h1, sum_insert (by simp)]
        push_cast; ring
      have hlog : Real.log (1 + 1 / ((n : ℝ) + 1) / 2) - Real.log (1 - 1 / ((n : ℝ) + 1) / 2) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((n : ℝ) + 1 / 2) := by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hp : 1 + 1 / ((n : ℝ) + 1) / 2 = (((n + 1 : ℕ) : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
          push_cast; field_simp [hn1.ne']
        have hm : 1 - 1 / ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
          field_simp [hn1.ne']; ring
        rw [hp, hm, Real.log_div (by positivity) hn1.ne', Real.log_div (by positivity) hn1.ne']
        ring
      rw [hang]
      unfold phaseDefect
      linarith only [hlog]
  have hsplit := phaseDefect_summable.sum_add_tsum_nat_add N
  have hfin := hfin_all N
  have htail : (∑' k : ℕ, phaseDefect (1 / (((k + N : ℕ) : ℝ) + 1))) =
      ∑' k : ℕ, phaseDefect (1 / (((N + k : ℕ) : ℝ) + 1)) := by
    congr 1; ext k; rw [Nat.add_comm]
  rw [htail] at hsplit
  linarith only [hsplit, hfin]

-- ============================================================
-- Part 2: Arctan certifier + Machin + angleSum 200
-- ============================================================

private lemma arctan_alt_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ n ∈ range N, (x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ)) ≤ Real.arctan x ∧
    Real.arctan x ≤ ∑ n ∈ range N, (x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ)) +
      x ^ (4 * N + 1) / (4 * N + 1 : ℕ) := by
  have hhas : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) (Real.arctan x) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      Real.hasSum_arctan (show ‖x‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hx0])
  have hp_pos : ∀ n : ℕ, 0 ≤ x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ) := by
    intro n
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hpow : x ^ (4 * n + 3) ≤ x ^ (4 * n + 1) := by
      rw [show 4 * n + 3 = (4 * n + 1) + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hx0 _) hx2
    have h1 : x ^ (4 * n + 3) / (4 * n + 3 : ℕ) ≤ x ^ (4 * n + 1) / (4 * n + 1 : ℕ) := by
      calc x ^ (4 * n + 3) / (4 * n + 3 : ℕ)
          ≤ x ^ (4 * n + 1) / (4 * n + 3 : ℕ) := div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ x ^ (4 * n + 1) / (4 * n + 1 : ℕ) := div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity) (by exact_mod_cast (show 4 * n + 1 ≤ 4 * n + 3 by omega))
    linarith
  have hq_pos : ∀ n : ℕ, 0 ≤ x ^ (4 * n + 3) / (4 * n + 3 : ℕ) - x ^ (4 * n + 5) / (4 * n + 5 : ℕ) := by
    intro n
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hpow : x ^ (4 * n + 5) ≤ x ^ (4 * n + 3) := by
      rw [show 4 * n + 5 = (4 * n + 3) + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hx0 _) hx2
    have h1 : x ^ (4 * n + 5) / (4 * n + 5 : ℕ) ≤ x ^ (4 * n + 3) / (4 * n + 3 : ℕ) := by
      calc x ^ (4 * n + 5) / (4 * n + 5 : ℕ)
          ≤ x ^ (4 * n + 3) / (4 * n + 5 : ℕ) := div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ x ^ (4 * n + 3) / (4 * n + 3 : ℕ) := div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity) (by exact_mod_cast (show 4 * n + 3 ≤ 4 * n + 5 by omega))
    linarith
  have h2m : ∀ M : ℕ, ∑ i ∈ range (2 * M), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℕ) =
      ∑ n ∈ range M, (x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1, h2, show 2 * (2 * M) + 1 = 4 * M + 1 by omega, show 2 * (2 * M + 1) + 1 = 4 * M + 3 by omega]
      ring
  have h2m1 : ∀ M : ℕ, ∑ i ∈ range (2 * M + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℕ) =
      ∑ n ∈ range M, (x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ)) +
        x ^ (4 * M + 1) / (4 * M + 1 : ℕ) := by
    intro M
    rw [sum_range_succ, h2m]
    have h1 : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
    rw [h1, show 2 * (2 * M) + 1 = 4 * M + 1 by omega]; ring
  have htend := hhas.tendsto_sum_nat
  have hsub_ev : Tendsto (fun M => ∑ i ∈ range (2 * M), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℕ))
      atTop (𝓝 (Real.arctan x)) :=
    htend.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
  have hsub_od : Tendsto (fun M => ∑ i ∈ range (2 * M + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℕ))
      atTop (𝓝 (Real.arctan x)) :=
    htend.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
  constructor
  · have hmono : ∀ M ≥ N, ∑ n ∈ range N, (x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ)) ≤
        ∑ i ∈ range (2 * M), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℕ) := by
      intro M hM
      rw [h2m]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun i _ _ => hp_pos i)
    exact ge_of_tendsto hsub_ev (eventually_atTop.mpr ⟨N, hmono⟩)
  · have hanti : ∀ M ≥ N, ∑ i ∈ range (2 * M + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℕ) ≤
        ∑ n ∈ range N, (x ^ (4 * n + 1) / (4 * n + 1 : ℕ) - x ^ (4 * n + 3) / (4 * n + 3 : ℕ)) +
          x ^ (4 * N + 1) / (4 * N + 1 : ℕ) := by
      intro M hM
      rw [h2m1]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
      clear hM
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show N + (d + 1) = (N + d) + 1 by omega, sum_range_succ]
        have hq := hq_pos (N + d)
        have h5 : 4 * (N + d + 1) + 1 = 4 * (N + d) + 5 := by omega
        rw [h5]
        linarith
    exact le_of_tendsto hsub_od (eventually_atTop.mpr ⟨N, hanti⟩)

private def evalAtan1 (k pairs : ℕ) : ℤ × ℤ :=
  let k2 := k * k
  let u0 := S / k
  let st : ℕ × ℕ × ℕ := Nat.rec (u0, 0, 0) (fun n acc =>
    let d0 := 4 * n + 1
    let d1 := 4 * n + 3
    let u1 := acc.1 / k2
    (u1 / k2, acc.2.1 + acc.1 / d0, acc.2.2 + u1 / d1)) pairs
  let last := (st.1 + 2) / (4 * pairs + 1) + 1
  let err := 3 * pairs
  ((st.2.1 : ℤ) - ((st.2.2 + err : ℕ) : ℤ), ((st.2.1 + err : ℕ) : ℤ) - (st.2.2 : ℤ) + (last : ℤ))

private lemma step_u_bound (u k : ℕ) (X : ℝ) (hk : 2 ≤ k)
    (hlo : (u : ℝ) ≤ X) (hhi : X ≤ (u : ℝ) + 2) :
    ((u / (k * k) : ℕ) : ℝ) ≤ X / ((k : ℝ) ^ 2) ∧
    X / ((k : ℝ) ^ 2) ≤ ((u / (k * k) : ℕ) : ℝ) + 2 := by
  have hk2_pos : 0 < k * k := by nlinarith
  have hk2R : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hk2eq : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
  constructor
  · calc ((u / (k * k) : ℕ) : ℝ)
        ≤ (u : ℝ) / ((k * k : ℕ) : ℝ) := nat_div_le_real u (k * k) hk2_pos
      _ = (u : ℝ) / (k : ℝ) ^ 2 := by rw [hk2eq]
      _ ≤ X / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hlo (by positivity)
  · have hdiv := real_div_le_nat_div_add_one u (k * k) hk2_pos
    rw [hk2eq] at hdiv
    have h2le : (2 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc X / (k : ℝ) ^ 2
        ≤ ((u : ℝ) + 2) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hhi (by positivity)
      _ = (u : ℝ) / (k : ℝ) ^ 2 + 2 / (k : ℝ) ^ 2 := add_div _ _ _
      _ ≤ (((u / (k * k) : ℕ) : ℝ) + 1) + 1 := add_le_add hdiv h2le
      _ = ((u / (k * k) : ℕ) : ℝ) + 2 := by ring

private lemma step_term_bound (u d : ℕ) (X : ℝ) (hd : 1 ≤ d)
    (hlo : (u : ℝ) ≤ X) (hhi : X ≤ (u : ℝ) + 2) :
    ((u / d : ℕ) : ℝ) ≤ X / (d : ℝ) ∧
    X / (d : ℝ) ≤ ((u / d : ℕ) : ℝ) + 3 := by
  have hd_pos : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · calc ((u / d : ℕ) : ℝ)
        ≤ (u : ℝ) / (d : ℝ) := nat_div_le_real u d hd_pos
      _ ≤ X / (d : ℝ) := div_le_div_of_nonneg_right hlo (by positivity)
  · have hdiv := real_div_le_nat_div_add_one u d hd_pos
    have h2le : (2 : ℝ) / (d : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc X / (d : ℝ)
        ≤ ((u : ℝ) + 2) / (d : ℝ) := div_le_div_of_nonneg_right hhi (by positivity)
      _ = (u : ℝ) / (d : ℝ) + 2 / (d : ℝ) := add_div _ _ _
      _ ≤ (((u / d : ℕ) : ℝ) + 1) + 2 := add_le_add hdiv h2le
      _ = ((u / d : ℕ) : ℝ) + 3 := by ring

private lemma evalAtan1_spec (k pairs : ℕ) (hk : 2 ≤ k) :
    ((evalAtan1 k pairs).1 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (k : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (k : ℝ)) ≤ ((evalAtan1 k pairs).2 : ℝ) := by
  set k2 := k * k
  set u0 := S / k
  set f : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun n acc =>
    let d0 := 4 * n + 1
    let d1 := 4 * n + 3
    let u1 := acc.1 / k2
    (u1 / k2, acc.2.1 + acc.1 / d0, acc.2.2 + u1 / d1)
  let loop : ℕ → ℕ × ℕ × ℕ := fun m => Nat.rec (u0, 0, 0) f m
  have hk_pos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hloop : ∀ m,
      ((loop m).1 : ℝ) ≤ (S : ℝ) / (k : ℝ) ^ (4 * m + 1) ∧
      (S : ℝ) / (k : ℝ) ^ (4 * m + 1) ≤ ((loop m).1 : ℝ) + 2 ∧
      ((loop m).2.1 : ℝ) ≤ ∑ n ∈ range m, (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 1) / (4 * n + 1 : ℕ)) ∧
      ∑ n ∈ range m, (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 1) / (4 * n + 1 : ℕ)) ≤ ((loop m).2.1 : ℝ) + 3 * (m : ℝ) ∧
      ((loop m).2.2 : ℝ) ≤ ∑ n ∈ range m, (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 3) / (4 * n + 3 : ℕ)) ∧
      ∑ n ∈ range m, (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 3) / (4 * n + 3 : ℕ)) ≤ ((loop m).2.2 : ℝ) + 3 * (m : ℝ) := by
    intro m
    induction m with
    | zero =>
      change (u0 : ℝ) ≤ (S : ℝ) / (k : ℝ) ^ 1 ∧
        (S : ℝ) / (k : ℝ) ^ 1 ≤ (u0 : ℝ) + 2 ∧
        ((0 : ℕ) : ℝ) ≤ ∑ n ∈ range 0, _ ∧ ∑ n ∈ range 0, _ ≤ ((0 : ℕ) : ℝ) + 3 * (0 : ℕ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ n ∈ range 0, _ ∧ ∑ n ∈ range 0, _ ≤ ((0 : ℕ) : ℝ) + 3 * (0 : ℕ)
      simp only [pow_one, range_zero, sum_empty, Nat.cast_zero, mul_zero, add_zero]
      refine ⟨nat_div_le_real S k hk_pos, ?_, le_rfl, le_rfl, le_rfl, le_rfl⟩
      linarith only [real_div_le_nat_div_add_one S k hk_pos]
    | succ m ih =>
      obtain ⟨hu1, hu2, hev1, hev2, hod1, hod2⟩ := ih
      set u := (loop m).1
      set u1 := u / k2
      have hstep1 := step_u_bound u k ((S : ℝ) / (k : ℝ) ^ (4 * m + 1)) hk hu1 hu2
      have hdiv1 : (S : ℝ) / (k : ℝ) ^ (4 * m + 1) / (k : ℝ) ^ 2 = (S : ℝ) / (k : ℝ) ^ (4 * m + 3) := by
        rw [div_div, ← pow_add]
      rw [hdiv1] at hstep1
      have hstep2 := step_u_bound u1 k ((S : ℝ) / (k : ℝ) ^ (4 * m + 3)) hk hstep1.1 hstep1.2
      have hdiv2 : (S : ℝ) / (k : ℝ) ^ (4 * m + 3) / (k : ℝ) ^ 2 = (S : ℝ) / (k : ℝ) ^ (4 * (m + 1) + 1) := by
        rw [div_div, ← pow_add, show (4 * m + 3) + 2 = 4 * (m + 1) + 1 by omega]
      rw [hdiv2] at hstep2
      have ht0 := step_term_bound u (4 * m + 1) ((S : ℝ) / (k : ℝ) ^ (4 * m + 1)) (by omega) hu1 hu2
      have ht1 := step_term_bound u1 (4 * m + 3) ((S : ℝ) / (k : ℝ) ^ (4 * m + 3)) (by omega) hstep1.1 hstep1.2
      have hre0 : (S : ℝ) / (k : ℝ) ^ (4 * m + 1) / ((4 * m + 1 : ℕ) : ℝ) =
          (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * m + 1) / ((4 * m + 1 : ℕ) : ℝ)) := by
        rw [one_div_pow]; ring
      have hre1 : (S : ℝ) / (k : ℝ) ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) =
          (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ)) := by
        rw [one_div_pow]; ring
      rw [hre0] at ht0
      rw [hre1] at ht1
      refine ⟨hstep2.1, hstep2.2, ?_, ?_, ?_, ?_⟩
      · change (((loop m).2.1 + u / (4 * m + 1) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add, sum_range_succ]; linarith only [hev1, ht0.1]
      · change _ ≤ (((loop m).2.1 + u / (4 * m + 1) : ℕ) : ℝ) + 3 * ((m + 1 : ℕ) : ℝ)
        rw [sum_range_succ, Nat.cast_add ((loop m).2.1), show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        linarith only [hev2, ht0.2]
      · change (((loop m).2.2 + u1 / (4 * m + 3) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add, sum_range_succ]; linarith only [hod1, ht1.1]
      · change _ ≤ (((loop m).2.2 + u1 / (4 * m + 3) : ℕ) : ℝ) + 3 * ((m + 1 : ℕ) : ℝ)
        rw [sum_range_succ, Nat.cast_add ((loop m).2.2), show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        linarith only [hod2, ht1.2]
  obtain ⟨_, hu2, hev1, hev2, hod1, hod2⟩ := hloop pairs
  have hlast : (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * pairs + 1) / (4 * pairs + 1 : ℕ)) ≤
      (((loop pairs).1 + 2) / (4 * pairs + 1) + 1 : ℕ) := by
    have hre : (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * pairs + 1) / (4 * pairs + 1 : ℕ)) =
        (S : ℝ) / (k : ℝ) ^ (4 * pairs + 1) / ((4 * pairs + 1 : ℕ) : ℝ) := by
      rw [one_div_pow]; ring
    rw [hre]
    calc (S : ℝ) / (k : ℝ) ^ (4 * pairs + 1) / ((4 * pairs + 1 : ℕ) : ℝ)
        ≤ (((loop pairs).1 + 2 : ℕ) : ℝ) / ((4 * pairs + 1 : ℕ) : ℝ) := by
          push_cast; exact div_le_div_of_nonneg_right hu2 (by positivity)
      _ ≤ ((((loop pairs).1 + 2) / (4 * pairs + 1) : ℕ) : ℝ) + 1 :=
          real_div_le_nat_div_add_one _ _ (by omega)
      _ = (((((loop pairs).1 + 2) / (4 * pairs + 1) + 1 : ℕ)) : ℝ) := by push_cast; rfl
  have hx0 : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (k : ℝ) < 1 := by
    rw [div_lt_one hkR]; exact_mod_cast (show 1 < k by omega)
  obtain ⟨hal, hah⟩ := arctan_alt_bounds (1 / (k : ℝ)) hx0 hx1 pairs
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have hloS := mul_le_mul_of_nonneg_left hal hS0
  have hhiS := mul_le_mul_of_nonneg_left hah hS0
  rw [mul_sum] at hloS
  rw [mul_add, mul_sum] at hhiS
  have hsum_eq : ∑ n ∈ range pairs,
        (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 1) / (4 * n + 1 : ℕ) -
          (1 / (k : ℝ)) ^ (4 * n + 3) / (4 * n + 3 : ℕ)) =
      (∑ n ∈ range pairs, (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 1) / (4 * n + 1 : ℕ))) -
      (∑ n ∈ range pairs, (S : ℝ) * ((1 / (k : ℝ)) ^ (4 * n + 3) / (4 * n + 3 : ℕ))) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun n _ => by ring
  rw [hsum_eq] at hloS hhiS
  unfold evalAtan1
  dsimp only
  change ((((loop pairs).2.1 : ℤ) - (((loop pairs).2.2 + 3 * pairs : ℕ) : ℤ) : ℤ) : ℝ) ≤ _ ∧
    _ ≤ (((((loop pairs).2.1 + 3 * pairs : ℕ) : ℤ) - ((loop pairs).2.2 : ℤ) +
      ((((loop pairs).1 + 2) / (4 * pairs + 1) + 1 : ℕ) : ℤ) : ℤ) : ℝ)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  rw [Nat.cast_add ((loop pairs).2.2), Nat.cast_add ((loop pairs).2.1), Nat.cast_mul 3, Nat.cast_ofNat]
  constructor <;> linarith only [hev1, hev2, hod1, hod2, hlast, hloS, hhiS]

private def pairsFor (k : ℕ) : ℕ :=
  if k ≤ 2 then 78
  else if k ≤ 3 then 49
  else if k ≤ 4 then 39
  else if k ≤ 5 then 34
  else if k ≤ 7 then 29
  else if k ≤ 10 then 25
  else if k ≤ 20 then 23
  else if k ≤ 50 then 19
  else if k ≤ 100 then 16
  else 14

private def chunkAtan (start cnt : ℕ) : ℤ × ℤ :=
  Nat.rec (0, 0) (fun i acc =>
    let k := start + i
    let p := evalAtan1 k (pairsFor k)
    (acc.1 + p.1, acc.2 + p.2)) cnt

private lemma chunkAtan_spec (start cnt : ℕ) (hs : 2 ≤ start) :
    ((chunkAtan start cnt).1 : ℝ) ≤
      ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ∧
    ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ≤
      ((chunkAtan start cnt).2 : ℝ) := by
  induction cnt with
  | zero => simp [chunkAtan]
  | succ m ih =>
    have hp := evalAtan1_spec (start + m) (pairsFor (start + m)) (by omega)
    change (((chunkAtan start m).1 + (evalAtan1 (start + m) (pairsFor (start + m))).1 : ℤ) : ℝ) ≤ _ ∧
      _ ≤ (((chunkAtan start m).2 + (evalAtan1 (start + m) (pairsFor (start + m))).2 : ℤ) : ℝ)
    rw [sum_range_succ, Int.cast_add, Int.cast_add]
    exact ⟨add_le_add ih.1 hp.1, add_le_add ih.2 hp.2⟩

private def a5Lo : ℤ := 19739555984988075837004976519479029344758510378785210151768894024103396997824378573269782703
private def a5Hi : ℤ := 19739555984988075837004976519479029344758510378785210151768894024103396997824378573269782908
private def a239Lo : ℤ := 418407600207472386453821495928545274104806530763195082701961288718177834142289327378260547
private def a239Hi : ℤ := 418407600207472386453821495928545274104806530763195082701961288718177834142289327378260614
private def pi4Lo : ℤ := 78539816339744830961566084581987572104929234984377645524373614807695410157155224965700870198
private def pi4Hi : ℤ := 78539816339744830961566084581987572104929234984377645524373614807695410157155224965700871085
private def restLo : ℤ := 481706158614447430078262228293845888422756889198145461837250756921285089570351535350415283739
private def restHi : ℤ := 481706158614447430078262228293845888422756889198145461837250756921285089570351535350415303936

private theorem evalAtan1_5 : evalAtan1 5 34 = (a5Lo, a5Hi) := by
  dsimp -iota only [evalAtan1, a5Lo, a5Hi, S]; decide +kernel

private theorem evalAtan1_239 : evalAtan1 239 11 = (a239Lo, a239Hi) := by
  dsimp -iota only [evalAtan1, a239Lo, a239Hi, S]; decide +kernel

private theorem chunkAtan_all : chunkAtan 2 199 = (restLo, restHi) := by
  dsimp -iota only [chunkAtan, evalAtan1, pairsFor, restLo, restHi, S]; decide +kernel

private theorem angleSum_200_bounds :
    (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116153937 : ℝ) ≤ (S : ℝ) * angleSum 200 ∧ (S : ℝ) * angleSum 200 ≤ (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116175021 : ℝ) := by
  have h5 := evalAtan1_spec 5 34 (by decide)
  have h239 := evalAtan1_spec 239 11 (by decide)
  rw [evalAtan1_5] at h5; rw [evalAtan1_239] at h239
  dsimp only at h5 h239
  have hmach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi4 : (S : ℝ) * Real.arctan (1 / (1 : ℝ)) =
      4 * ((S : ℝ) * Real.arctan (1 / (5 : ℝ))) - (S : ℝ) * Real.arctan (1 / (239 : ℝ)) := by
    have h1 : (5 : ℝ)⁻¹ = 1 / (5 : ℝ) := by ring
    have h2 : (239 : ℝ)⁻¹ = 1 / (239 : ℝ) := by ring
    rw [h1, h2] at hmach
    rw [div_one, Real.arctan_one]
    linarith [congrArg (fun z : ℝ => (S : ℝ) * z) hmach]
  have hch := chunkAtan_spec 2 199 (by decide)
  rw [chunkAtan_all] at hch
  dsimp only at hch
  have hsplit : ∀ N : ℕ, 1 ≤ N → angleSum N = Real.arctan (1 / (1 : ℝ)) +
      ∑ i ∈ range (N - 1), Real.arctan (1 / ((2 + i : ℕ) : ℝ)) := by
    intro N hN
    unfold angleSum
    have hIcc : Icc 1 N = insert 1 (Icc 2 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), Nat.cast_one]
    congr 1
    refine Finset.sum_bij (fun k _ => k - 2) (fun k hk => ?_) (fun a ha b hb h => ?_) (fun i hi => ?_) (fun k hk => ?_)
    · simp only [mem_Icc, mem_range] at hk ⊢; omega
    · simp only [mem_Icc] at ha hb; omega
    · simp only [mem_range] at hi
      exact ⟨2 + i, by simp only [mem_Icc]; omega, by omega⟩
    · simp only [mem_Icc] at hk
      congr 2; exact_mod_cast (show k = 2 + (k - 2) by omega)
  have h200 := hsplit 200 (by decide)
  rw [show (200 - 1 : ℕ) = 199 by decide] at h200
  have hmul : (S : ℝ) * angleSum 200 =
      (S : ℝ) * Real.arctan (1 / (1 : ℝ)) +
      ∑ i ∈ range 199, (S : ℝ) * Real.arctan (1 / ((2 + i : ℕ) : ℝ)) := by
    rw [h200, mul_add, mul_sum]
  have hloZ : (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116153937 : ℤ) ≤ 4 * a5Lo - a239Hi + restLo := by
    dsimp only [a5Lo, a239Hi, restLo]; decide +kernel
  have hhiZ : 4 * a5Hi - a239Lo + restHi ≤ (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116175021 : ℤ) := by
    dsimp only [a5Hi, a239Lo, restHi]; decide +kernel
  have hloR : (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116153937 : ℝ) ≤ 4 * (a5Lo : ℝ) - (a239Hi : ℝ) + (restLo : ℝ) := by exact_mod_cast hloZ
  have hhiR : 4 * (a5Hi : ℝ) - (a239Lo : ℝ) + (restHi : ℝ) ≤ (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116175021 : ℝ) := by exact_mod_cast hhiZ
  rw [hmul, hpi4]
  constructor <;> linarith only [h5.1, h5.2, h239.1, h239.2, hch.1, hch.2, hloR, hhiR]

-- ============================================================
-- Part 3: log(200.5) = 7*log 2 + 2*log(5/4) + log(401/400)
-- ============================================================

private def logLoop (q N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  Nat.rec (S / q, S / q + 1, 0, 0)
    (fun i acc =>
      let d := 2 * i + 1
      (acc.1 / (q * q), acc.2.1 / (q * q) + 1,
        acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N

private lemma log_div_one_bounds (q N : ℕ) (hq : 1 < q) (hN : 1 ≤ N)
    (hrem : S * 2 < (2 * N + 1) * (q * q - 1) * q ^ (2 * N - 1)) :
    let st := logLoop q N
    let x : ℝ := (1 : ℝ) / (q : ℝ)
    ((2 * st.2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * st.2.2.2 + 1 : ℕ) : ℝ) := by
  let x : ℝ := (1 : ℝ) / (q : ℝ)
  have hq0 : 0 < q := by omega
  have hloop (M : ℕ) :
      ((logLoop q M).1 : ℝ) ≤ (S : ℝ) * x ^ (2 * M + 1) ∧
      (S : ℝ) * x ^ (2 * M + 1) ≤ ((logLoop q M).2.1 : ℝ) ∧
      ((logLoop q M).2.2.1 : ℝ) ≤ ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
      ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((logLoop q M).2.2.2 : ℝ) := by
    induction M with
    | zero =>
      change ((S / q : ℕ) : ℝ) ≤ (S : ℝ) * x ^ 1 ∧
        (S : ℝ) * x ^ 1 ≤ ((S / q + 1 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, _ ∧ ∑ i ∈ range 0, _ ≤ ((0 : ℕ) : ℝ)
      simp only [range_zero, sum_empty, Nat.cast_zero, pow_one]
      refine ⟨?_, ?_, le_rfl, le_rfl⟩
      · simpa only [x, mul_one_div] using nat_div_le_real S q hq0
      · simpa only [x, mul_one_div, Nat.cast_add, Nat.cast_one] using real_div_le_nat_div_add_one S q hq0
    | succ n ih =>
      obtain ⟨hu, hv, hsl, hsh⟩ := ih
      set st := logLoop q n
      have hq2 : 0 < q * q := Nat.mul_pos hq0 hq0
      have hx2 : x ^ 2 = (1 : ℝ) / ((q * q : ℕ) : ℝ) := by dsimp only [x]; push_cast; ring
      have hpow : x ^ (2 * (n + 1) + 1) = x ^ (2 * n + 1) * x ^ 2 := by ring
      have hu' : ((st.1 / (q * q) : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (2 * (n + 1) + 1) := by
        calc ((st.1 / (q * q) : ℕ) : ℝ)
            ≤ (st.1 : ℝ) / ((q * q : ℕ) : ℝ) := nat_div_le_real _ _ hq2
          _ = (st.1 : ℝ) * x ^ 2 := by rw [hx2]; ring
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
          _ = (S : ℝ) * x ^ (2 * (n + 1) + 1) := by rw [hpow, mul_assoc]
      have hv' : (S : ℝ) * x ^ (2 * (n + 1) + 1) ≤ ((st.2.1 / (q * q) + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (2 * (n + 1) + 1)
            = ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := by rw [hpow, mul_assoc]
          _ ≤ (st.2.1 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg x)
          _ = (st.2.1 : ℝ) / ((q * q : ℕ) : ℝ) := by rw [hx2]; ring
          _ ≤ ((st.2.1 / (q * q) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hq2
          _ = ((st.2.1 / (q * q) + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hd : 0 < 2 * n + 1 := by omega
      have htl : ((st.1 / (2 * n + 1) : ℕ) : ℝ) ≤ (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by
        calc ((st.1 / (2 * n + 1) : ℕ) : ℝ)
            ≤ (st.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := nat_div_le_real _ _ hd
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hu (by positivity)
          _ = (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by rw [mul_div_assoc]
      have hth : (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) ≤ ((st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ))
            = ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) := by rw [mul_div_assoc]
          _ ≤ (st.2.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hv (by positivity)
          _ ≤ ((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hd
          _ = ((st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
      refine ⟨hu', hv', ?_, ?_⟩
      · change (((st.2.2.1 + st.1 / (2 * n + 1) : ℕ) : ℝ)) ≤ _
        rw [Nat.cast_add, sum_range_succ]; exact add_le_add hsl htl
      · change _ ≤ (((st.2.2.2 + st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ))
        rw [sum_range_succ]
        exact (add_le_add hsh hth).trans_eq (by simp only [Nat.cast_add, Nat.cast_one]; ring)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x < 1 := by
    dsimp only [x]; rw [div_lt_one (by exact_mod_cast hq0)]; exact_mod_cast hq
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have hlog_eq : Real.log ((1 + x) / (1 - x)) = 2 * ∑' i : ℕ, x ^ (2 * i + 1) / (2 * i + 1 : ℕ) := by
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx0])
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (show |-x| < 1 by rwa [abs_neg, abs_of_nonneg hx0])
    have hlog_sub : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
      Real.log_div h1p.ne' h1m.ne'
    have hsum_diff : HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1 : ℕ) - (-x) ^ (n + 1) / (n + 1 : ℕ))
        (Real.log ((1 + x) / (1 - x))) := by
      have h := h1.sub h2
      rw [show -Real.log (1 - x) - -Real.log (1 - -x) = Real.log ((1 + x) / (1 - x)) by
        simp only [sub_neg_eq_add, hlog_sub]; ring] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hsum_odd : HasSum (fun i : ℕ => 2 * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)))
        (Real.log ((1 + x) / (1 - x))) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
      have htend := hsum_diff.tendsto_sum_nat
      have heven : ∀ k : ℕ, ∑ i ∈ range (2 * k), (x ^ (i + 1) / (i + 1 : ℕ) - (-x) ^ (i + 1) / (i + 1 : ℕ)) =
          ∑ i ∈ range k, 2 * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
          have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
            rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring
          have hev : (-x) ^ (2 * k + 1 + 1) = x ^ (2 * k + 1 + 1) := by
            rw [neg_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          rw [hodd, hev]; ring
      have hsub_t : Tendsto (fun k => ∑ i ∈ range (2 * k),
          (x ^ (i + 1) / (i + 1 : ℕ) - (-x) ^ (i + 1) / (i + 1 : ℕ))) atTop (𝓝 (Real.log ((1 + x) / (1 - x)))) :=
        htend.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
      simpa only [heven] using hsub_t
    rw [← hsum_odd.tsum_eq, tsum_mul_left]
  have hsumm : Summable (fun i : ℕ => x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    have hgeom : Summable (fun i : ℕ => x * (x ^ 2) ^ i) :=
      (summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).mul_left x
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeom
    have hp : x ^ (2 * i + 1) = x * (x ^ 2) ^ i := by rw [pow_succ, pow_mul]; ring
    rw [hp]
    exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2 * i + 1 by omega))
  have hsplit := hsumm.sum_add_tsum_nat_add N
  have htail_nn : 0 ≤ ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ) :=
    tsum_nonneg fun i => by positivity
  have htail_le : ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ) ≤
      x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) * (1 - x ^ 2)) := by
    have hgeom : Summable (fun i : ℕ => (x ^ (2 * N + 1) / (2 * N + 1 : ℕ)) * (x ^ 2) ^ i) :=
      (summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).mul_left _
    have hle : ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ) ≤
        ∑' i : ℕ, (x ^ (2 * N + 1) / (2 * N + 1 : ℕ)) * (x ^ 2) ^ i := by
      have hsub_summ : Summable (fun i : ℕ => x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ)) :=
        hsumm.comp_injective (fun a b hab => by dsimp only at hab; omega : Function.Injective (· + N))
      apply Summable.tsum_le_tsum _ hsub_summ hgeom
      intro i
      have hp : x ^ (2 * (i + N) + 1) = x ^ (2 * N + 1) * (x ^ 2) ^ i := by
        rw [show 2 * (i + N) + 1 = (2 * N + 1) + 2 * i by omega, pow_add, pow_mul]
      rw [hp, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (show 2 * N + 1 ≤ 2 * (i + N) + 1 by omega))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) (by nlinarith)] at hle
    exact hle.trans_eq (by rw [← div_eq_mul_inv, div_div])
  have hrem_lt : (S : ℝ) * (2 * (x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) * (1 - x ^ 2)))) ≤ 1 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq2m1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
    have h1mx2 : 1 - x ^ 2 = ((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2 := by
      dsimp only [x]; field_simp [hq_pos.ne']
    have hxp : x ^ (2 * N + 1) = 1 / (q : ℝ) ^ (2 * N + 1) := by dsimp only [x]; rw [one_div_pow]
    rw [h1mx2, hxp]
    have hqpow : (q : ℝ) ^ (2 * N + 1) = (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * N - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsimpl : (S : ℝ) * (2 * (1 / (q : ℝ) ^ (2 * N + 1) /
        (((2 * N + 1 : ℕ) : ℝ) * (((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2)))) =
        ((S * 2 : ℕ) : ℝ) / (((2 * N + 1) * (q * q - 1) * q ^ (2 * N - 1) : ℕ) : ℝ) := by
      have hsub_cast : ((q * q - 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 - 1 := by
        have hle : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq0.ne' hq0.ne')
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hqpow]
      push_cast [hsub_cast]
      field_simp [hq_pos.ne', hq2m1.ne', (show (2 * (N : ℝ) + 1) ≠ 0 by positivity)]
    rw [hsimpl]
    have hden_pos : (0 : ℝ) < (((2 * N + 1) * (q * q - 1) * q ^ (2 * N - 1) : ℕ) : ℝ) := by
      have : 0 < q * q - 1 := Nat.sub_pos_of_lt (by nlinarith)
      exact_mod_cast (show 0 < (2 * N + 1) * (q * q - 1) * q ^ (2 * N - 1) by positivity)
    rw [div_le_one hden_pos]
    exact_mod_cast hrem.le
  obtain ⟨_, _, hsl, hsh⟩ := hloop N
  change ((2 * (logLoop q N).2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * (logLoop q N).2.2.2 + 1 : ℕ) : ℝ)
  rw [hlog_eq, ← hsplit]
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have hsum_cast : (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) =
      2 * ∑ i ∈ range N, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    rw [mul_left_comm, mul_sum]
  constructor
  · have h1 : (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤
        (S : ℝ) * (2 * ((∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) +
          ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [htail_nn]) hSpos
    rw [hsum_cast] at h1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hsl, h1]
  · have h1 : (S : ℝ) * (2 * ((∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) +
          ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ))) ≤
        (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) +
          (S : ℝ) * (2 * (x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) * (1 - x ^ 2)))) := by
      have := mul_le_mul_of_nonneg_left htail_le (show (0 : ℝ) ≤ 2 * (S : ℝ) by positivity)
      linarith only [this]
    rw [hsum_cast] at h1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hsh, h1, hrem_lt]

private def ltLo_a : ℕ := 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332602
private def ltHi_a : ℕ := 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332799
private theorem ltEval_a : (2 * (logLoop 3 94).2.2.1, 2 * (logLoop 3 94).2.2.2 + 1) = (ltLo_a, ltHi_a) := by
  dsimp -iota only [logLoop, ltLo_a, ltHi_a, S]; decide +kernel
private theorem ltBounds_a : (ltLo_a : ℝ) ≤ (S : ℝ) * Real.log 2 ∧ (S : ℝ) * Real.log 2 ≤ (ltHi_a : ℝ) := by
  have hrem : S * 2 < (2 * 94 + 1) * (3 * 3 - 1) * 3 ^ (2 * 94 - 1) := by dsimp only [S]; decide +kernel
  have h := log_div_one_bounds 3 94 (by decide) (by decide) hrem
  dsimp only at h; simp only [Nat.cast_ofNat] at h
  have hr : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [hr] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj ltEval_a
  rw [h1, h2] at h; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private def ltLo_b : ℕ := 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722370
private def ltHi_b : ℕ := 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722467
private theorem ltEval_b : (2 * (logLoop 9 47).2.2.1, 2 * (logLoop 9 47).2.2.2 + 1) = (ltLo_b, ltHi_b) := by
  dsimp -iota only [logLoop, ltLo_b, ltHi_b, S]; decide +kernel
private theorem ltBounds_b : (ltLo_b : ℝ) ≤ (S : ℝ) * Real.log ((5 : ℝ) / 4) ∧ (S : ℝ) * Real.log ((5 : ℝ) / 4) ≤ (ltHi_b : ℝ) := by
  have hrem : S * 2 < (2 * 47 + 1) * (9 * 9 - 1) * 9 ^ (2 * 47 - 1) := by dsimp only [S]; decide +kernel
  have h := log_div_one_bounds 9 47 (by decide) (by decide) hrem
  dsimp only at h; simp only [Nat.cast_ofNat] at h
  have hr : (1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9) = (5 : ℝ) / 4 := by norm_num
  rw [hr] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj ltEval_b
  rw [h1, h2] at h; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private def ltLo_c : ℕ := 249688019858719898023193506426817952473407496172534478126059231762444428990447557743057028
private def ltHi_c : ℕ := 249688019858719898023193506426817952473407496172534478126059231762444428990447557743057067
private theorem ltEval_c : (2 * (logLoop 801 16).2.2.1, 2 * (logLoop 801 16).2.2.2 + 1) = (ltLo_c, ltHi_c) := by
  dsimp -iota only [logLoop, ltLo_c, ltHi_c, S]; decide +kernel
private theorem ltBounds_c : (ltLo_c : ℝ) ≤ (S : ℝ) * Real.log ((401 : ℝ) / 400) ∧ (S : ℝ) * Real.log ((401 : ℝ) / 400) ≤ (ltHi_c : ℝ) := by
  have hrem : S * 2 < (2 * 16 + 1) * (801 * 801 - 1) * 801 ^ (2 * 16 - 1) := by dsimp only [S]; decide +kernel
  have h := log_div_one_bounds 801 16 (by decide) (by decide) hrem
  dsimp only at h; simp only [Nat.cast_ofNat] at h
  have hr : (1 + (1 : ℝ) / 801) / (1 - (1 : ℝ) / 801) = (401 : ℝ) / 400 := by norm_num
  rw [hr] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj ltEval_c
  rw [h1, h2] at h; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

-- ============================================================
-- Part 4: K=28 Euler-Maclaurin tail via Kronecker substitution
-- ============================================================

private def teleD : ℕ := 761404169273849254699505465425920
private def teleNumsAbs : List ℕ := [158625868598718594729063638630400, 75347287584391332496305228349440, 71287220709543177988358956646400, 104800476207017988236363138334720, 222560655835773141965387228774400, 660921202408852750535636790804480, 2673954953938251017460648404582400, 14335023569559296115494882755215360, 98998196013736152301793643488870400, 858183692141009541166329746253938688, 9131594334447635719788953556379238400, 117046208586946434981345282742277898240, 1778909925753557942945299389697386086400, 31632434744077168625103038062606071889920, 650622737655643440841121815660209792614400, 15326836678443141160067288913130624835911680, 409974392860794509042041577141930811614822400, 12357879641827780485761515556606301411118940160, 416954293760485415243151198740220710324561510400, 15652255113087883504095011807055197399520400441344, 650221056158007150237306645377982343640782194278400, 29745346919511886478430974682274465196284852449239040, 1491847710096799347708323402215890170683389869287526400, 81699696820737903121236556983428337399695224529072949120, 4867411071240687529431488101808110702835981086951888454400, 314397055020158719794568781448868453295473239247378460174880, 21948151324584966032465891123419660589249357926419328983312400, 1651180908193826977080093774318024085732337373140164365954629835]
private def Q_list : List ℕ := [131679314835439944167567217329988912159072425769402743454223625733729725603535598387200, 24514009575699922315621492647661350035821742516953159786184762717578016046424320418775040, 1734667375166321650421341995747141766733141173551151173260545787868405530389684413813227520, 64250924157089385868373964385277695302756178852027716453629546525987654764683892692111851520, 1434382732901110857528937947788503697808119781496840129028715639587956000375435950746228490240, 20933347902370374309999485605976443659984440897574692146869163312790062287890210650942561320960, 210467425282417659726137743131114291819817474983761661229997548290606539727167234108904481751040, 1511085772111913723334998242277191520610314591628013506160612549422425417838471783286278413352960, 7945177620418833686329072537302785892120373800936810305505379329203384473735366411575614704189440, 31144699185956753923285551629191670688478669824398868155538878716415137343691795365411070054236160, 92166549310817541484262195339098439681072197852956233291187834142012680327093015948272838786416640, 207669057752256543114337070571739284825522210963112283423105411715455176728044104347170704730357760, 358187899338196389270920066401889848719967137973665123581159578787409013549368671438022737594941440, 474228596450463865010884531862322531917107606009396889495546148078456117215943498301546213870141440, 482167495754799196802032446870908440524552369605330040141955295183660680066209213045779181160366080, 375827497309639920335660547525966666333119593657831503789299060279550831288289274799025961010462720, 223688018251982306190765899072258464829180119618647824115854284456765965550508113227232072339292160, 101018021558234502045415676078325727198109308206254364019281842856817174162685962943613542502236160, 34300267162290177400527839666634506092039412636310590686983222077165997475962975761942575935651840, 8648403386769399803801752568047340065771089394724372013556346292039014467447873843769970429788160, 1592544554592358393166146792303850904007699195334552827100447900612570592424679989743587048816640, 209479684816116904638164980455545484558721534369835422413072597546752164000286716964284567388160, 19104885671386734949738067580098719068545145730867312215958882283942552616775427758088037335040, 1159591744205264016954309566273296219277146287065350831892265852012841417416958535582204559360, 44181677877977547380624614694450738601109454818953258179025143966576957768330197460047626240, 967351520151889096217455159855788905773257732932696075863869695031138521443799197192028160, 10509441159814859273669969777235925997131611192521151317676894014900936705467470871265280, 42416262813520052765065760149693312110109862344840178000635340158434549847268870062080, 26566438425319560848214408079257663284923302176692718203958858526141670002901647360]
private def Q_tilde_scaled : ℕ := 95327333202147671600863579592770802277280631891023653849125711270286375494908932158459543665964685497204879744698195072777865897736069880766339613576422611070129370900263915603182357327680613995937628689253384847360
private def Cv : ℕ := 603672739907714535030248099489800938
private def Ce : ℕ := 10231741354368042966614374567623745
private def Ctail : ℕ := 176409333696000740803696113234893
private def teleCoeff (i : ℕ) : ℤ :=
  if i % 2 = 0 then (teleNumsAbs.getD i 0 : ℤ) else -(teleNumsAbs.getD i 0 : ℤ)

private noncomputable def R_poly (m : ℕ) (v : ℝ) : ℝ :=
  ∑ r ∈ range (m + 1), (Nat.choose (2 * m + 1) (2 * r + 1) : ℝ) * v ^ r

private lemma sum_range_two_mul (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (2 * n), g i = ∑ r ∈ range n, (g (2 * r) + g (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

private lemma R_poly_spec (m : ℕ) (y : ℝ) :
    2 * y * (4 : ℝ) ^ m * R_poly m (y ^ 2 / 4) = (2 + y) ^ (2 * m + 1) - (2 - y) ^ (2 * m + 1) := by
  have hp := add_pow y (2 : ℝ) (2 * m + 1)
  have hm := add_pow (-y) (2 : ℝ) (2 * m + 1)
  rw [show (2 + y) = y + 2 by ring, show (2 - y) = -y + 2 by ring, hp, hm, ← sum_sub_distrib]
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_range_two_mul (m + 1)]
  unfold R_poly
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hev : (-y) ^ (2 * r) = y ^ (2 * r) := by
    rw [neg_pow, pow_mul]; norm_num
  have hodd : (-y) ^ (2 * r + 1) = -(y ^ (2 * r + 1)) := by
    rw [neg_pow, pow_succ, pow_mul]; norm_num
  have h2pow : (2 : ℝ) ^ (2 * m + 1 - (2 * r + 1)) = (4 : ℝ) ^ (m - r) := by
    rw [show 2 * m + 1 - (2 * r + 1) = 2 * (m - r) by omega, pow_mul]; norm_num
  have h4div : (4 : ℝ) ^ m * (y ^ 2 / 4) ^ r = (4 : ℝ) ^ (m - r) * y ^ (2 * r) := by
    rw [div_pow, ← pow_mul]
    have h4split : (4 : ℝ) ^ m = (4 : ℝ) ^ (m - r) * (4 : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrm]
    rw [h4split]
    have hne : (4 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [hne]
  rw [hev, hodd, h2pow]
  have h1 : 2 * y * (4 : ℝ) ^ m * ((Nat.choose (2 * m + 1) (2 * r + 1) : ℝ) * (y ^ 2 / 4) ^ r) =
      2 * y * (Nat.choose (2 * m + 1) (2 * r + 1) : ℝ) * ((4 : ℝ) ^ m * (y ^ 2 / 4) ^ r) := by ring
  rw [h1, h4div, pow_succ]
  ring


private def K_val : ℕ := 2 ^ 168
private def B_val : ℕ := K_val * K_val

private def kroneckerLoop (n : ℕ) : ℤ × ℕ × ℕ × ℕ × ℕ :=
  let c1 : ℤ := ((B_val - 1 : ℕ) : ℤ) * ((B_val - 1 : ℕ) : ℤ)
  let c4 : ℤ := (1 + 4 * B_val : ℕ)
  let kp1_2 : ℕ := (K_val + 1) * (K_val + 1)
  let km1_2 : ℕ := (K_val - 1) * (K_val - 1)
  Nat.rec ((5 * teleD * K_val * B_val : ℕ), 1, K_val + 1, K_val - 1, 1)
    (fun j acc =>
      let m := j + 1
      let kp := acc.2.1 * B_val
      let kp1 := acc.2.2.1 * kp1_2
      let km1 := acc.2.2.2.1 * km1_2
      let p4 := acc.2.2.2.2 * 4
      let a := teleNumsAbs.getD j 0
      let term : ℤ := c4 * ((a * m * p4 * kp * (kp1 + km1) : ℕ) : ℤ)
      let acc1 := if j % 2 == 0 then acc.1 * c1 - term else acc.1 * c1 + term
      (acc1, kp, kp1, km1, p4)) n

private def kroneckerLHS : ℤ := (kroneckerLoop 28).1

private def kroneckerRHS : ℤ :=
  let qv := Q_list.foldr (fun a acc => a + B_val * acc) 0
  let b29 := B_val ^ 29
  ((K_val * b29 * qv : ℕ) : ℤ)

private theorem kronecker_ok : kroneckerLHS = kroneckerRHS := by
  decide +kernel

private theorem Q_list_len : Q_list.length = 29 := by decide +kernel

private theorem Q_list_eval40000 :
    Q_list.foldl (fun acc x => acc * 40000 + x) 0 = Q_tilde_scaled := by
  decide +kernel

private theorem C_v_ok :
    Q_tilde_scaled * 10000 ^ 29 ≤ Cv * teleD * 39999 ^ 57 := by
  dsimp only [Q_tilde_scaled, Cv, teleD]; decide +kernel

private def teleSumL1 : ℕ :=
  Nat.rec 0 (fun j acc => acc + teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1))) 28

private theorem L1_lt_B :
    5 * teleD * 2 ^ 56 + 5 * 2 ^ 57 * teleSumL1 + Q_list.sum < B_val := by
  dsimp only [B_val, K_val, teleD, teleSumL1, teleNumsAbs, Q_list]
  decide +kernel

private theorem K_val_gt_one : 1 < K_val := by
  dsimp only [K_val]; decide +kernel

-- L1 norm bound on Polynomial ℤ and Kronecker uniqueness theorem
private noncomputable def polyL1 (p : Polynomial ℤ) : ℤ :=
  ∑ s ∈ p.support, |p.coeff s|

private lemma polyL1_nonneg (p : Polynomial ℤ) : 0 ≤ polyL1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma abs_coeff_le_polyL1 (p : Polynomial ℤ) (s : ℕ) : |p.coeff s| ≤ polyL1 p := by
  by_cases hs : s ∈ p.support
  · exact Finset.single_le_sum (fun i _ => abs_nonneg (p.coeff i)) hs
  · rw [Polynomial.notMem_support_iff.mp hs, abs_zero]
    exact polyL1_nonneg p

private lemma polyL1_eq_sum_of_subset (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    polyL1 p = ∑ s ∈ S, |p.coeff s| := by
  unfold polyL1
  refine Finset.sum_subset hS fun s _ hs => ?_
  rw [Polynomial.notMem_support_iff.mp hs, abs_zero]

private lemma polyL1_monomial (n : ℕ) (c : ℤ) : polyL1 (Polynomial.monomial n c) = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1]
  · rw [polyL1_eq_sum_of_subset _ {n} (by
      intro s hs
      rw [Polynomial.mem_support_iff, Polynomial.coeff_monomial] at hs
      split_ifs at hs with h
      · exact Finset.mem_singleton.mpr h.symm
      · exact absurd rfl hs)]
    simp

private lemma polyL1_C (c : ℤ) : polyL1 (Polynomial.C c) = |c| := by
  have h : Polynomial.C c = Polynomial.monomial 0 c := by
    ext k; cases k <;> simp
  rw [h]; exact polyL1_monomial 0 c

private lemma polyL1_X : polyL1 (Polynomial.X : Polynomial ℤ) = 1 := by
  have h : (Polynomial.X : Polynomial ℤ) = Polynomial.monomial 1 1 := by
    ext k; cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_monomial]
  rw [h]; simpa using polyL1_monomial 1 1

private lemma polyL1_add (p q : Polynomial ℤ) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  let U := p.support ∪ q.support
  have h1 : (p + q).support ⊆ U := Polynomial.support_add
  rw [polyL1_eq_sum_of_subset (p + q) U h1,
      polyL1_eq_sum_of_subset p U Finset.subset_union_left,
      polyL1_eq_sum_of_subset q U Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private lemma polyL1_neg (p : Polynomial ℤ) : polyL1 (-p) = polyL1 p := by
  unfold polyL1
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun s _ => by rw [Polynomial.coeff_neg, abs_neg]

private lemma polyL1_sub (p q : Polynomial ℤ) : polyL1 (p - q) ≤ polyL1 p + polyL1 q := by
  rw [sub_eq_add_neg, ← polyL1_neg q]
  exact polyL1_add p (-q)

private lemma polyL1_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    polyL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add _ _).trans (add_le_add le_rfl ih)

private lemma polyL1_mul (p q : Polynomial ℤ) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  have hmul : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      Polynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Polynomial.monomial_mul_monomial _ _ _ _
  rw [hmul]
  calc polyL1 (∑ a ∈ p.support, ∑ b ∈ q.support, Polynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, polyL1 (∑ b ∈ q.support, Polynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        polyL1_sum _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, polyL1 (Polynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => polyL1_sum _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, |p.coeff a| * |q.coeff b| :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [polyL1_monomial, abs_mul]
    _ = polyL1 p * polyL1 q := by
        rw [polyL1, polyL1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

private lemma polyL1_pow (p : Polynomial ℤ) (k : ℕ) : polyL1 (p ^ k) ≤ polyL1 p ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa [Polynomial.C_1] using (polyL1_C 1).le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1_mul _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1_nonneg p))

private lemma polyL1_one_sub_X : polyL1 ((1 : Polynomial ℤ) - Polynomial.X) ≤ 2 := by
  have h1 : polyL1 (1 : Polynomial ℤ) = 1 := by simpa [Polynomial.C_1] using polyL1_C 1
  have := polyL1_sub (1 : Polynomial ℤ) Polynomial.X
  rw [h1, polyL1_X] at this; linarith

private lemma polyL1_one_add_4X : polyL1 ((1 : Polynomial ℤ) + Polynomial.C 4 * Polynomial.X) ≤ 5 := by
  have h1 : polyL1 (1 : Polynomial ℤ) = 1 := by simpa [Polynomial.C_1] using polyL1_C 1
  have h4 : polyL1 (Polynomial.C 4 * Polynomial.X) ≤ 4 := by
    have := polyL1_mul (Polynomial.C 4) Polynomial.X
    rw [polyL1_C, polyL1_X] at this; norm_num at this; exact this
  have := polyL1_add (1 : Polynomial ℤ) (Polynomial.C 4 * Polynomial.X)
  rw [h1] at this; linarith

private lemma poly_eq_zero_of_eval_big (B : ℤ) (hB : 0 < B) :
    ∀ n (f : Polynomial ℤ), f.natDegree ≤ n → (∀ s, |f.coeff s| < B) → f.eval B = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hdeg _ hev
    have heq := Polynomial.eq_C_of_natDegree_le_zero hdeg
    rw [heq] at hev ⊢
    rw [Polynomial.eval_C] at hev
    simp [hev]
  | succ n ih =>
    intro f hdeg hbd hev
    have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
      ext k; cases k with
      | zero => simp
      | succ k => rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul, Polynomial.coeff_divX]
    have hdiv : B ∣ f.coeff 0 := by
      have hev' := congrArg (Polynomial.eval B) hsplit
      rw [hev, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev'
      exact ⟨-(f.divX.eval B), by linarith⟩
    have hc0 : f.coeff 0 = 0 := by
      obtain ⟨q, hq⟩ := hdiv
      have hlt := hbd 0
      rw [hq, abs_mul, abs_of_pos hB] at hlt
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : 1 ≤ |q| := Int.one_le_abs hne
        nlinarith
      rw [hq, hq0, mul_zero]
    rw [hc0, map_zero, zero_add] at hsplit
    have hev_div : f.divX.eval B = 0 := by
      have hev' := congrArg (Polynomial.eval B) hsplit
      rw [hev, Polynomial.eval_mul, Polynomial.eval_X] at hev'
      exact (mul_eq_zero.mp hev'.symm).resolve_left hB.ne'
    have hdeg_div : f.divX.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hbd_div : ∀ s, |f.divX.coeff s| < B := fun s => by
      rw [Polynomial.coeff_divX]; exact hbd (s + 1)
    have hzero := ih f.divX hdeg_div hbd_div hev_div
    rw [hsplit, hzero, mul_zero]

private noncomputable def R_poly_Z (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ range (m + 1), Polynomial.C ((Nat.choose (2 * m + 1) (2 * r + 1) : ℕ) : ℤ) * Polynomial.X ^ r

private lemma R_poly_Z_aeval (m : ℕ) (v : ℝ) :
    Polynomial.aeval v (R_poly_Z m) = R_poly m v := by
  unfold R_poly_Z R_poly
  rw [map_sum]
  refine sum_congr rfl fun r _ => by simp

private lemma R_poly_Z_eval_sq (m : ℕ) (k : ℤ) :
    2 * k * (R_poly_Z m).eval (k ^ 2) = (k + 1) ^ (2 * m + 1) + (k - 1) ^ (2 * m + 1) := by
  have hreal := R_poly_spec m (2 * (k : ℝ))
  have h1 : (2 * (k : ℝ)) ^ 2 / 4 = (k : ℝ) ^ 2 := by ring
  rw [h1] at hreal
  have h2 : (2 : ℝ) + 2 * (k : ℝ) = 2 * ((k : ℝ) + 1) := by ring
  have h3 : (2 : ℝ) - 2 * (k : ℝ) = -2 * ((k : ℝ) - 1) := by ring
  rw [h2, h3, mul_pow, mul_pow] at hreal
  have hneg : (-2 : ℝ) ^ (2 * m + 1) = -(2 : ℝ) ^ (2 * m + 1) := by
    rw [show (-2 : ℝ) = (-1) * 2 by ring, mul_pow,
        show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring
  have h2pow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [hneg, h2pow] at hreal
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hcancel : 2 * (k : ℝ) * R_poly m ((k : ℝ) ^ 2) =
      ((k : ℝ) + 1) ^ (2 * m + 1) + ((k : ℝ) - 1) ^ (2 * m + 1) := by
    have : 2 * (4 : ℝ) ^ m * (2 * (k : ℝ) * R_poly m ((k : ℝ) ^ 2)) =
        2 * (4 : ℝ) ^ m * (((k : ℝ) + 1) ^ (2 * m + 1) + ((k : ℝ) - 1) ^ (2 * m + 1)) := by
      linarith only [hreal]
    exact mul_left_cancel₀ (by positivity) this
  have hev : (((R_poly_Z m).eval (k ^ 2 : ℤ) : ℤ) : ℝ) = R_poly m ((k : ℝ) ^ 2) := by
    unfold R_poly_Z R_poly
    rw [Polynomial.eval_finsetSum, Int.cast_sum]
    refine sum_congr rfl fun r _ => by simp
  have hR : ((2 * k * (R_poly_Z m).eval (k ^ 2) : ℤ) : ℝ) =
      (((k + 1) ^ (2 * m + 1) + (k - 1) ^ (2 * m + 1) : ℤ) : ℝ) := by
    push_cast
    rw [hev]
    exact hcancel
  exact_mod_cast hR

private lemma polyL1_R_poly_Z (m : ℕ) : polyL1 (R_poly_Z m) ≤ (2 : ℤ) ^ (2 * m + 1) := by
  unfold R_poly_Z
  refine (polyL1_sum _ _).trans ?_
  calc ∑ r ∈ range (m + 1), polyL1 (Polynomial.C ((Nat.choose (2 * m + 1) (2 * r + 1) : ℕ) : ℤ) * Polynomial.X ^ r)
      ≤ ∑ r ∈ range (m + 1), (Nat.choose (2 * m + 1) (2 * r + 1) : ℤ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 := polyL1_mul (Polynomial.C ((Nat.choose (2 * m + 1) (2 * r + 1) : ℕ) : ℤ)) (Polynomial.X ^ r)
        have h2 := polyL1_pow (Polynomial.X : Polynomial ℤ) r
        rw [polyL1_C, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        rw [polyL1_X, one_pow] at h2
        have hnn : (0 : ℤ) ≤ (Nat.choose (2 * m + 1) (2 * r + 1) : ℤ) := Nat.cast_nonneg _
        nlinarith [polyL1_nonneg (Polynomial.X ^ r : Polynomial ℤ)]
    _ ≤ ∑ t ∈ range (2 * m + 2), (Nat.choose (2 * m + 1) t : ℤ) := by
        have hnat : ∑ r ∈ range (m + 1), Nat.choose (2 * m + 1) (2 * r + 1) ≤
            ∑ t ∈ range (2 * m + 2), Nat.choose (2 * m + 1) t := by
          have hinj : (range (m + 1)).image (fun r => 2 * r + 1) ⊆ range (2 * m + 2) := by
            intro x hx
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
            exact mem_range.mpr (by have := mem_range.mp hr; omega)
          have heq : ∑ r ∈ range (m + 1), Nat.choose (2 * m + 1) (2 * r + 1) =
              ∑ x ∈ (range (m + 1)).image (fun r => 2 * r + 1), Nat.choose (2 * m + 1) x := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
          rw [heq]
          exact Finset.sum_le_sum_of_subset hinj
        exact_mod_cast hnat
    _ = (2 : ℤ) ^ (2 * m + 1) := by
        have hsum := Nat.sum_range_choose (2 * m + 1)
        exact_mod_cast hsum

private noncomputable def listPolyZ : List ℕ → Polynomial ℤ
  | [] => 0
  | a :: rest => Polynomial.C (a : ℤ) + Polynomial.X * listPolyZ rest

private lemma listPolyZ_eval_nat (l : List ℕ) (B : ℕ) :
    (listPolyZ l).eval (B : ℤ) = (l.foldr (fun a acc => a + B * acc) 0 : ℕ) := by
  induction l with
  | nil => simp [listPolyZ]
  | cons a rest ih =>
    simp only [listPolyZ, List.foldr_cons, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ih, Nat.cast_add, Nat.cast_mul]

private lemma polyL1_listPolyZ (l : List ℕ) : polyL1 (listPolyZ l) ≤ (l.sum : ℤ) := by
  induction l with
  | nil => simp [listPolyZ, polyL1]
  | cons a rest ih =>
    simp only [listPolyZ, List.sum_cons, Nat.cast_add]
    have h1 := polyL1_add (Polynomial.C (a : ℤ)) (Polynomial.X * listPolyZ rest)
    have h2 := polyL1_mul Polynomial.X (listPolyZ rest)
    rw [polyL1_C, abs_of_nonneg (Nat.cast_nonneg _)] at h1
    rw [polyL1_X, one_mul] at h2
    linarith

private noncomputable def F_poly : Polynomial ℤ :=
  Polynomial.C (5 * (teleD : ℤ)) * Polynomial.X * (1 - Polynomial.X) ^ 56 -
  (1 + Polynomial.C 4 * Polynomial.X) * ∑ j ∈ range 28,
    Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) *
      Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) * (1 - Polynomial.X) ^ (2 * (28 - 1 - j)) -
  Polynomial.X ^ 29 * listPolyZ Q_list

private lemma F_poly_eval_B : F_poly.eval (B_val : ℤ) = 0 := by
  have hKpos : (0 : ℤ) < (K_val : ℤ) := by have := K_val_gt_one; omega
  have hK1 : 1 ≤ K_val := by have := K_val_gt_one; omega
  have hB1 : 1 ≤ B_val := by unfold B_val; nlinarith
  have hinv : ∀ n ≤ 28,
      (kroneckerLoop n).2.1 = B_val ^ n ∧
      (kroneckerLoop n).2.2.1 = (K_val + 1) ^ (2 * n + 1) ∧
      (kroneckerLoop n).2.2.2.1 = (K_val - 1) ^ (2 * n + 1) ∧
      (kroneckerLoop n).2.2.2.2 = 4 ^ n ∧
      (kroneckerLoop n).1 = (K_val : ℤ) * (5 * (teleD : ℤ) * (B_val : ℤ) * (1 - (B_val : ℤ)) ^ (2 * n) -
        (1 + 4 * (B_val : ℤ)) * ∑ j ∈ range n,
          teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
            (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
            (1 - (B_val : ℤ)) ^ (2 * (n - 1 - j))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp [kroneckerLoop], by simp [kroneckerLoop], by simp [kroneckerLoop], by simp [kroneckerLoop], ?_⟩
      simp [kroneckerLoop]; ring
    | succ n ih =>
      intro hn
      obtain ⟨hkp, hkp1, hkm1, hp4, hacc⟩ := ih (by omega)
      have hc1_eq : (((B_val - 1 : ℕ) : ℤ) * ((B_val - 1 : ℕ) : ℤ)) = (1 - (B_val : ℤ)) ^ 2 := by
        rw [Nat.cast_sub hB1]; push_cast; ring
      have hkm1_cast : (((K_val - 1 : ℕ) : ℤ)) = (K_val : ℤ) - 1 := by
        rw [Nat.cast_sub hK1]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (kroneckerLoop n).2.1 * B_val = B_val ^ (n + 1); rw [hkp, pow_succ]
      · change (kroneckerLoop n).2.2.1 * ((K_val + 1) * (K_val + 1)) = (K_val + 1) ^ (2 * (n + 1) + 1)
        rw [hkp1]; ring
      · change (kroneckerLoop n).2.2.2.1 * ((K_val - 1) * (K_val - 1)) = (K_val - 1) ^ (2 * (n + 1) + 1)
        rw [hkm1]; ring
      · change (kroneckerLoop n).2.2.2.2 * 4 = 4 ^ (n + 1); rw [hp4, pow_succ]
      · change (if n % 2 == 0 then
            (kroneckerLoop n).1 * (((B_val - 1 : ℕ) : ℤ) * ((B_val - 1 : ℕ) : ℤ)) -
              ((1 + 4 * B_val : ℕ) : ℤ) * ((teleNumsAbs.getD n 0 * (n + 1) * ((kroneckerLoop n).2.2.2.2 * 4) *
                ((kroneckerLoop n).2.1 * B_val) *
                ((kroneckerLoop n).2.2.1 * ((K_val + 1) * (K_val + 1)) +
                  (kroneckerLoop n).2.2.2.1 * ((K_val - 1) * (K_val - 1))) : ℕ) : ℤ)
            else
            (kroneckerLoop n).1 * (((B_val - 1 : ℕ) : ℤ) * ((B_val - 1 : ℕ) : ℤ)) +
              ((1 + 4 * B_val : ℕ) : ℤ) * ((teleNumsAbs.getD n 0 * (n + 1) * ((kroneckerLoop n).2.2.2.2 * 4) *
                ((kroneckerLoop n).2.1 * B_val) *
                ((kroneckerLoop n).2.2.1 * ((K_val + 1) * (K_val + 1)) +
                  (kroneckerLoop n).2.2.2.1 * ((K_val - 1) * (K_val - 1))) : ℕ) : ℤ)) = _
        rw [hkp, hkp1, hkm1, hp4, hacc]
        have hkp' : B_val ^ n * B_val = B_val ^ (n + 1) := by rw [pow_succ]
        have hkp1' : (K_val + 1) ^ (2 * n + 1) * ((K_val + 1) * (K_val + 1)) = (K_val + 1) ^ (2 * (n + 1) + 1) := by ring
        have hkm1' : (K_val - 1) ^ (2 * n + 1) * ((K_val - 1) * (K_val - 1)) = (K_val - 1) ^ (2 * (n + 1) + 1) := by ring
        have hp4' : 4 ^ n * 4 = 4 ^ (n + 1) := by rw [pow_succ]
        rw [hkp', hkp1', hkm1', hp4', hc1_eq]
        have hR := R_poly_Z_eval_sq (n + 1) (K_val : ℤ)
        have hBsq : ((B_val : ℤ)) = (K_val : ℤ) ^ 2 := by unfold B_val; push_cast; ring
        rw [← hBsq] at hR
        have hterm_eq : (K_val : ℤ) * ((1 + 4 * (B_val : ℤ)) *
            (teleCoeff n * ((2 * (n + 1) * 4 ^ (n + 1) : ℕ) : ℤ) *
              (B_val : ℤ) ^ (n + 1) * (R_poly_Z (n + 1)).eval (B_val : ℤ) *
              (1 - (B_val : ℤ)) ^ (2 * (n + 1 - 1 - n)))) =
            (1 + 4 * (B_val : ℤ)) * teleCoeff n *
              (((n + 1) * 4 ^ (n + 1) * B_val ^ (n + 1) *
                ((K_val + 1) ^ (2 * (n + 1) + 1) + (K_val - 1) ^ (2 * (n + 1) + 1)) : ℕ) : ℤ) := by
          rw [show n + 1 - 1 - n = 0 by omega, mul_zero, pow_zero, mul_one]
          have hsub_pow : (((K_val - 1) ^ (2 * (n + 1) + 1) : ℕ) : ℤ) = ((K_val : ℤ) - 1) ^ (2 * (n + 1) + 1) := by
            rw [Nat.cast_pow, hkm1_cast]
          push_cast [hsub_pow]
          have hmulR := congrArg (fun z : ℤ => (1 + 4 * (B_val : ℤ)) * teleCoeff n *
            ((n + 1 : ℕ) : ℤ) * (4 : ℤ) ^ (n + 1) * (B_val : ℤ) ^ (n + 1) * z) hR
          push_cast at hmulR
          linarith only [hmulR]
        have hsign_term : (if n % 2 == 0 then
            (K_val : ℤ) * (5 * (teleD : ℤ) * (B_val : ℤ) * (1 - (B_val : ℤ)) ^ (2 * n) -
              (1 + 4 * (B_val : ℤ)) * ∑ j ∈ range n,
                teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
                  (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
                  (1 - (B_val : ℤ)) ^ (2 * (n - 1 - j))) * (1 - (B_val : ℤ)) ^ 2 -
              ((1 + 4 * B_val : ℕ) : ℤ) * ((teleNumsAbs.getD n 0 * (n + 1) * 4 ^ (n + 1) * B_val ^ (n + 1) *
                ((K_val + 1) ^ (2 * (n + 1) + 1) + (K_val - 1) ^ (2 * (n + 1) + 1)) : ℕ) : ℤ)
            else
            (K_val : ℤ) * (5 * (teleD : ℤ) * (B_val : ℤ) * (1 - (B_val : ℤ)) ^ (2 * n) -
              (1 + 4 * (B_val : ℤ)) * ∑ j ∈ range n,
                teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
                  (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
                  (1 - (B_val : ℤ)) ^ (2 * (n - 1 - j))) * (1 - (B_val : ℤ)) ^ 2 +
              ((1 + 4 * B_val : ℕ) : ℤ) * ((teleNumsAbs.getD n 0 * (n + 1) * 4 ^ (n + 1) * B_val ^ (n + 1) *
                ((K_val + 1) ^ (2 * (n + 1) + 1) + (K_val - 1) ^ (2 * (n + 1) + 1)) : ℕ) : ℤ)) =
            (K_val : ℤ) * (5 * (teleD : ℤ) * (B_val : ℤ) * (1 - (B_val : ℤ)) ^ (2 * n) -
              (1 + 4 * (B_val : ℤ)) * ∑ j ∈ range n,
                teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
                  (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
                  (1 - (B_val : ℤ)) ^ (2 * (n - 1 - j))) * (1 - (B_val : ℤ)) ^ 2 -
              (1 + 4 * (B_val : ℤ)) * teleCoeff n *
                (((n + 1) * 4 ^ (n + 1) * B_val ^ (n + 1) *
                  ((K_val + 1) ^ (2 * (n + 1) + 1) + (K_val - 1) ^ (2 * (n + 1) + 1)) : ℕ) : ℤ) := by
          unfold teleCoeff
          by_cases hev : n % 2 = 0
          · have hb : (n % 2 == 0) = true := beq_iff_eq.mpr hev
            rw [if_pos hb, if_pos hev]; push_cast; ring
          · have hb : (n % 2 == 0) = false := beq_false_of_ne hev
            rw [if_neg (by simp [hb]), if_neg hev]; push_cast; ring
        rw [hsign_term, ← hterm_eq, sum_range_succ]
        have hpow1 : (1 - (B_val : ℤ)) ^ (2 * (n + 1)) = (1 - (B_val : ℤ)) ^ (2 * n) * (1 - (B_val : ℤ)) ^ 2 := by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
        have hsum_mul : (∑ j ∈ range n,
              teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
                (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
                (1 - (B_val : ℤ)) ^ (2 * (n - 1 - j))) * (1 - (B_val : ℤ)) ^ 2 =
            ∑ j ∈ range n,
              teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
                (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
                (1 - (B_val : ℤ)) ^ (2 * (n + 1 - 1 - j)) := by
          rw [sum_mul]
          refine sum_congr rfl fun j hj => ?_
          have hj' : j < n := mem_range.mp hj
          rw [show 2 * (n + 1 - 1 - j) = 2 * (n - 1 - j) + 2 by omega, pow_add]; ring
        rw [hpow1]
        linarith only [congrArg (fun z : ℤ => (K_val : ℤ) * ((1 + 4 * (B_val : ℤ)) * z)) hsum_mul]
  have hLHS : kroneckerLHS = (K_val : ℤ) * (5 * (teleD : ℤ) * (B_val : ℤ) * (1 - (B_val : ℤ)) ^ 56 -
      (1 + 4 * (B_val : ℤ)) * ∑ j ∈ range 28,
        teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ) *
          (B_val : ℤ) ^ (j + 1) * (R_poly_Z (j + 1)).eval (B_val : ℤ) *
          (1 - (B_val : ℤ)) ^ (2 * (28 - 1 - j))) := by
    have h0 := (hinv 28 le_rfl).2.2.2.2
    rw [show 2 * 28 = 56 by decide] at h0
    exact h0
  have hRHS : kroneckerRHS = (K_val : ℤ) * ((B_val : ℤ) ^ 29 * (listPolyZ Q_list).eval (B_val : ℤ)) := by
    unfold kroneckerRHS
    rw [listPolyZ_eval_nat Q_list B_val]
    push_cast; ring
  have hFeval : (K_val : ℤ) * F_poly.eval (B_val : ℤ) = kroneckerLHS - kroneckerRHS := by
    rw [hLHS, hRHS]
    unfold F_poly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_finsetSum]
    ring
  rw [kronecker_ok, sub_self] at hFeval
  exact (mul_eq_zero.mp hFeval).resolve_left hKpos.ne'

private lemma F_poly_eq_zero : F_poly = 0 := by
  have hBpos : (0 : ℤ) < (B_val : ℤ) := by
    have h1 : (1 : ℤ) < (K_val : ℤ) := by exact_mod_cast K_val_gt_one
    have hB : (B_val : ℤ) = (K_val : ℤ) * (K_val : ℤ) := by unfold B_val; push_cast; rfl
    rw [hB]; nlinarith
  have h2nn : (0 : ℤ) ≤ 2 := by norm_num
  have hL1 : polyL1 F_poly < (B_val : ℤ) := by
    have hsum_eq : ∑ j ∈ range 28, (teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) : ℕ) = teleSumL1 := by
      have hgen : ∀ k, ∑ j ∈ range k, teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) =
          Nat.rec 0 (fun j acc => acc + teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1))) k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]
      exact hgen 28
    have hterm1 : polyL1 (Polynomial.C (5 * (teleD : ℤ)) * Polynomial.X * (1 - Polynomial.X) ^ 56) ≤
        5 * (teleD : ℤ) * 2 ^ 56 := by
      have h1 := polyL1_mul (Polynomial.C (5 * (teleD : ℤ)) * Polynomial.X) ((1 - Polynomial.X) ^ 56)
      have h2 := polyL1_mul (Polynomial.C (5 * (teleD : ℤ))) Polynomial.X
      have h3 := (polyL1_pow ((1 : Polynomial ℤ) - Polynomial.X) 56).trans
        (pow_le_pow_left₀ (polyL1_nonneg _) polyL1_one_sub_X 56)
      have h5D : (0 : ℤ) ≤ 5 * (teleD : ℤ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      rw [polyL1_C, polyL1_X, mul_one, abs_of_nonneg h5D] at h2
      exact h1.trans (mul_le_mul h2 h3 (polyL1_nonneg _) h5D)
    have hterm2 : polyL1 ((1 + Polynomial.C 4 * Polynomial.X) * ∑ j ∈ range 28,
          Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) *
            Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) * (1 - Polynomial.X) ^ (2 * (28 - 1 - j))) ≤
        5 * (2 : ℤ) ^ 57 * (teleSumL1 : ℤ) := by
      have hmul := polyL1_mul (1 + Polynomial.C 4 * Polynomial.X) (∑ j ∈ range 28,
          Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) *
            Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) * (1 - Polynomial.X) ^ (2 * (28 - 1 - j)))
      have hsum_le : polyL1 (∑ j ∈ range 28,
          Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) *
            Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) * (1 - Polynomial.X) ^ (2 * (28 - 1 - j))) ≤
          (2 : ℤ) ^ 57 * (teleSumL1 : ℤ) := by
        refine (polyL1_sum _ _).trans ?_
        have hcast : ((teleSumL1 : ℕ) : ℤ) = ∑ j ∈ range 28, ((teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) : ℕ) : ℤ) := by
          rw [← hsum_eq]; push_cast; rfl
        rw [hcast, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j < 28 := mem_range.mp hj
        have habs_tc : |teleCoeff j| = (teleNumsAbs.getD j 0 : ℤ) := by
          unfold teleCoeff
          split_ifs <;> simp
        have hc : polyL1 (Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ))) =
            ((teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) : ℕ) : ℤ) := by
          rw [polyL1_C, abs_mul, habs_tc, abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; rfl
        have hX : polyL1 ((Polynomial.X : Polynomial ℤ) ^ (j + 1)) ≤ 1 :=
          (polyL1_pow _ _).trans_eq (by rw [polyL1_X, one_pow])
        have hR : polyL1 (R_poly_Z (j + 1)) ≤ (2 : ℤ) ^ (2 * (j + 1) + 1) := polyL1_R_poly_Z (j + 1)
        have h1m : polyL1 (((1 : Polynomial ℤ) - Polynomial.X) ^ (2 * (28 - 1 - j))) ≤ (2 : ℤ) ^ (2 * (28 - 1 - j)) :=
          (polyL1_pow _ _).trans (pow_le_pow_left₀ (polyL1_nonneg _) polyL1_one_sub_X _)
        have hm1 : polyL1 (Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) * Polynomial.X ^ (j + 1)) ≤
            ((teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) : ℕ) : ℤ) := by
          have := (polyL1_mul (Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ))) (Polynomial.X ^ (j + 1))).trans
            (mul_le_mul_of_nonneg_left hX (polyL1_nonneg _))
          rwa [hc, mul_one] at this
        have hm2 : polyL1 (Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) * Polynomial.X ^ (j + 1) * R_poly_Z (j + 1)) ≤
            ((teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) : ℕ) : ℤ) * (2 : ℤ) ^ (2 * (j + 1) + 1) :=
          (polyL1_mul _ (R_poly_Z (j + 1))).trans (mul_le_mul hm1 hR (polyL1_nonneg _) (Nat.cast_nonneg _))
        have hm3 : polyL1 (Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) * Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) *
              ((1 : Polynomial ℤ) - Polynomial.X) ^ (2 * (28 - 1 - j))) ≤
            ((teleNumsAbs.getD j 0 * (2 * (j + 1) * 4 ^ (j + 1)) : ℕ) : ℤ) * (2 : ℤ) ^ (2 * (j + 1) + 1) * (2 : ℤ) ^ (2 * (28 - 1 - j)) :=
          (polyL1_mul _ _).trans (mul_le_mul hm2 h1m (polyL1_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h2nn _)))
        refine hm3.trans_eq ?_
        rw [mul_assoc, ← pow_add, show 2 * (j + 1) + 1 + 2 * (28 - 1 - j) = 57 by omega, mul_comm]
      have h5nn : (0 : ℤ) ≤ 5 := by norm_num
      exact (hmul.trans (mul_le_mul polyL1_one_add_4X hsum_le (polyL1_nonneg _) h5nn)).trans_eq
        (mul_assoc (5 : ℤ) ((2 : ℤ) ^ 57) (teleSumL1 : ℤ)).symm
    have hterm3 : polyL1 (Polynomial.X ^ 29 * listPolyZ Q_list) ≤ (Q_list.sum : ℤ) := by
      have hX : polyL1 ((Polynomial.X : Polynomial ℤ) ^ 29) ≤ 1 :=
        (polyL1_pow _ _).trans_eq (by rw [polyL1_X, one_pow])
      have hmul := polyL1_mul ((Polynomial.X : Polynomial ℤ) ^ 29) (listPolyZ Q_list)
      have hle := mul_le_mul hX (polyL1_listPolyZ Q_list) (polyL1_nonneg _) (by norm_num)
      rw [one_mul] at hle
      exact hmul.trans hle
    have hsub1 := polyL1_sub
      (Polynomial.C (5 * (teleD : ℤ)) * Polynomial.X * (1 - Polynomial.X) ^ 56 -
        (1 + Polynomial.C 4 * Polynomial.X) * ∑ j ∈ range 28,
          Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) *
            Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) * (1 - Polynomial.X) ^ (2 * (28 - 1 - j)))
      (Polynomial.X ^ 29 * listPolyZ Q_list)
    have hsub2 := polyL1_sub
      (Polynomial.C (5 * (teleD : ℤ)) * Polynomial.X * (1 - Polynomial.X) ^ 56)
      ((1 + Polynomial.C 4 * Polynomial.X) * ∑ j ∈ range 28,
        Polynomial.C (teleCoeff j * ((2 * (j + 1) * 4 ^ (j + 1) : ℕ) : ℤ)) *
          Polynomial.X ^ (j + 1) * R_poly_Z (j + 1) * (1 - Polynomial.X) ^ (2 * (28 - 1 - j)))
    have hltZ : 5 * (teleD : ℤ) * (2 : ℤ) ^ 56 + 5 * (2 : ℤ) ^ 57 * (teleSumL1 : ℤ) + (Q_list.sum : ℤ) < (B_val : ℤ) := by
      have h := Int.ofNat_lt.mpr L1_lt_B
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    unfold F_poly
    generalize ((2 : ℤ) ^ 56) = P56 at hterm1 hltZ
    generalize ((2 : ℤ) ^ 57) = P57 at hterm2 hltZ
    linarith only [hsub1, hsub2, hterm1, hterm2, hterm3, hltZ]
  exact poly_eq_zero_of_eval_big (B_val : ℤ) hBpos F_poly.natDegree F_poly le_rfl
    (fun s => lt_of_le_of_lt (abs_coeff_le_polyL1 F_poly s) hL1) F_poly_eval_B


private noncomputable def Q_tilde_eval (v : ℝ) : ℝ :=
  Polynomial.aeval v (listPolyZ Q_list)

private lemma Q_tilde_eval_bounds :
    (∀ v : ℝ, 0 ≤ v → 0 ≤ Q_tilde_eval v) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 / 40000 → Q_tilde_eval v ≤ (Q_tilde_scaled : ℝ) / (40000 : ℝ) ^ 28) := by
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      (∀ v : ℝ, 0 ≤ v → 0 ≤ Polynomial.aeval v (listPolyZ l)) ∧
      (∀ v : ℝ, 0 ≤ v → v ≤ 1 / 40000 →
        Polynomial.aeval v (listPolyZ l) * (40000 : ℝ) ^ l.length + (init : ℝ) * (40000 : ℝ) ^ (l.length + 1) ≤
          ((l.foldl (fun acc x => acc * 40000 + x) init : ℕ) : ℝ) * (40000 : ℝ)) := by
    intro l
    induction l with
    | nil =>
      intro init
      refine ⟨fun _ _ => by simp [listPolyZ], fun _ _ _ => by simp [listPolyZ]⟩
    | cons a rest ih =>
      intro init
      obtain ⟨hnn, hbd⟩ := ih (init * 40000 + a)
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [listPolyZ, map_add, map_mul, Polynomial.aeval_X, map_natCast]
        exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg hv (hnn v hv))
      · intro v hv0 hv1
        have h1 := hbd v hv0 hv1
        have hv40 : v * (40000 : ℝ) ≤ 1 := by linarith
        have hmul : v * Polynomial.aeval v (listPolyZ rest) * (40000 : ℝ) ^ (rest.length + 1) ≤
            Polynomial.aeval v (listPolyZ rest) * (40000 : ℝ) ^ rest.length := by
          rw [pow_succ]
          calc v * Polynomial.aeval v (listPolyZ rest) * ((40000 : ℝ) ^ rest.length * 40000)
              = (v * 40000) * (Polynomial.aeval v (listPolyZ rest) * (40000 : ℝ) ^ rest.length) := by ring
            _ ≤ 1 * (Polynomial.aeval v (listPolyZ rest) * (40000 : ℝ) ^ rest.length) :=
                mul_le_mul_of_nonneg_right hv40 (mul_nonneg (hnn v hv0) (pow_nonneg (by norm_num) _))
            _ = _ := one_mul _
        simp only [listPolyZ, List.foldl_cons, List.length_cons, map_add, map_mul,
          Polynomial.aeval_X, map_natCast]
        rw [add_mul]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
        have hpow2 : (40000 : ℝ) ^ (rest.length + 1 + 1) = (40000 : ℝ) * (40000 : ℝ) ^ (rest.length + 1) := by
          rw [pow_succ']
        rw [hpow2]
        linarith only [h1, hmul]
  obtain ⟨hnn, hbd⟩ := hgen Q_list 0
  refine ⟨hnn, fun v hv0 hv1 => ?_⟩
  have h1 := hbd v hv0 hv1
  rw [Q_list_len, Q_list_eval40000] at h1
  simp only [Nat.cast_zero, zero_mul, add_zero] at h1
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 40000) 28)]
  have hpow : (40000 : ℝ) ^ 29 = (40000 : ℝ) ^ 28 * 40000 := by rw [pow_succ]
  rw [hpow] at h1
  change Polynomial.aeval v (listPolyZ Q_list) * (40000 : ℝ) ^ 28 ≤ (Q_tilde_scaled : ℝ)
  nlinarith [show (0 : ℝ) < 40000 by norm_num]

private noncomputable def teleG (y : ℝ) : ℝ :=
  ∑ i ∈ range 28, ((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) *
    ((2 * y / (2 - y)) ^ (2 * (i + 1)) - (2 * y / (2 + y)) ^ (2 * (i + 1)))

private noncomputable def teleT (t : ℝ) : ℝ :=
  ∑ i ∈ range 28, ((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) / (t + 1 / 2) ^ (2 * (i + 1))

private lemma teleTerm_hasDerivAt (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (h2m : 2 - y ≠ 0) (h2p : 2 + y ≠ 0) :
    HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ (2 * m) - (2 * z / (2 + z)) ^ (2 * m))
      ((2 * (m : ℝ) * (4 : ℝ) ^ m) * (y ^ 2 / 4) ^ m * R_poly m (y ^ 2 / 4) /
        (1 - y ^ 2 / 4) ^ (2 * m + 1)) y := by
  have hqm : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
    have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).div ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y)) h2m
    exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; field_simp [h2m]; ring)
  have hqp : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
    have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).div ((hasDerivAt_const y (2 : ℝ)).add (hasDerivAt_id y)) h2p
    exact h.congr_deriv (by simp only [Pi.add_apply, id_eq]; field_simp [h2p]; ring)
  have hsub := (hqm.pow (2 * m)).sub (hqp.pow (2 * m))
  refine hsub.congr_deriv ?_
  have hrp := R_poly_spec m y
  have h4eq : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
  have h4ne : 4 - y ^ 2 ≠ 0 := by rw [h4eq]; exact mul_ne_zero h2m h2p
  have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hpow_y : (2 * y) ^ (2 * m - 1) * (2 * y) = (4 : ℝ) ^ m * (y ^ 2) ^ m := by
    rw [← pow_succ, h2m1, mul_pow]
    have h1 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have h2 : y ^ (2 * m) = (y ^ 2) ^ m := by rw [pow_mul]
    rw [h1, h2]
  have hsub_frac : 1 / (2 - y) ^ (2 * m + 1) - 1 / (2 + y) ^ (2 * m + 1) =
      ((2 + y) ^ (2 * m + 1) - (2 - y) ^ (2 * m + 1)) / (4 - y ^ 2) ^ (2 * m + 1) := by
    rw [h4eq, mul_pow]; field_simp [h2m, h2p]
  have hLHS :
      (2 * m : ℕ) * (2 * y / (2 - y)) ^ (2 * m - 1) * (4 / (2 - y) ^ 2) -
      (2 * m : ℕ) * (2 * y / (2 + y)) ^ (2 * m - 1) * (4 / (2 + y) ^ 2) =
      (2 * (m : ℝ)) * (2 * y) ^ (2 * m - 1) * 4 *
        (1 / (2 - y) ^ (2 * m + 1) - 1 / (2 + y) ^ (2 * m + 1)) := by
    rw [div_pow, div_pow]
    have hp1 : (2 - y) ^ (2 * m - 1) * (2 - y) ^ 2 = (2 - y) ^ (2 * m + 1) := by
      rw [← pow_add, show 2 * m - 1 + 2 = 2 * m + 1 by omega]
    have hp2 : (2 + y) ^ (2 * m - 1) * (2 + y) ^ 2 = (2 + y) ^ (2 * m + 1) := by
      rw [← pow_add, show 2 * m - 1 + 2 = 2 * m + 1 by omega]
    push_cast; field_simp [h2m, h2p]; rw [← hp1, ← hp2]; ring
  rw [hLHS, hsub_frac, ← hrp]
  have hmove : (2 * (m : ℝ)) * (2 * y) ^ (2 * m - 1) * 4 *
      (2 * y * (4 : ℝ) ^ m * R_poly m (y ^ 2 / 4) / (4 - y ^ 2) ^ (2 * m + 1)) =
      8 * (m : ℝ) * ((2 * y) ^ (2 * m - 1) * (2 * y)) * (4 : ℝ) ^ m * R_poly m (y ^ 2 / 4) /
        (4 - y ^ 2) ^ (2 * m + 1) := by ring
  rw [hmove, hpow_y]
  have hden : (4 - y ^ 2) ^ (2 * m + 1) = (4 : ℝ) ^ (2 * m + 1) * (1 - y ^ 2 / 4) ^ (2 * m + 1) := by
    rw [← mul_pow]; congr 1; ring
  have hnum : (y ^ 2 / 4) ^ m = (y ^ 2) ^ m / (4 : ℝ) ^ m := by rw [div_pow]
  have h4pow : (4 : ℝ) ^ (2 * m + 1) = 4 * (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
    rw [pow_succ, show 2 * m = m + m by omega, pow_add]; ring
  rw [hden, hnum, h4pow]
  have h1m : 1 - y ^ 2 / 4 ≠ 0 := by intro he; apply h4ne; linarith
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h1m, h4m]; ring

private lemma nonneg_on_small {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 100))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 100) by norm_num) ⟨hx, hx1⟩ hx

private lemma teleD_pos : (0 : ℝ) < (teleD : ℝ) := by
  exact_mod_cast (by unfold teleD; decide : 0 < teleD)

private lemma teleK_hasDerivAt {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) :
    HasDerivAt (fun z : ℝ => phaseDefect z - teleG z)
      ((y ^ 2 / 4) ^ 29 * Q_tilde_eval (y ^ 2 / 4) /
        ((teleD : ℝ) * (1 - y ^ 2 / 4) ^ 57 * (1 + y ^ 2))) y := by
  obtain ⟨h0, h1⟩ := hy
  have h2m : 2 - y ≠ 0 := by linarith
  have h2p : 2 + y ≠ 0 := by linarith
  have h1p : 1 + y / 2 ≠ 0 := by linarith
  have h1m : 1 - y / 2 ≠ 0 := by linarith
  have h1y2 : 1 + y ^ 2 ≠ 0 := by positivity
  have hDpos : (0 : ℝ) < (teleD : ℝ) := teleD_pos
  have hd_deriv : HasDerivAt phaseDefect (1 / (2 + y) + 1 / (2 - y) - 1 / (1 + y ^ 2)) y := by
    have hlog1 : HasDerivAt (fun z : ℝ => Real.log (1 + z / 2)) ((1 / 2) / (1 + y / 2)) y :=
      (((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).div_const (2 : ℝ))).log h1p).congr_deriv (by simp)
    have hlog2 : HasDerivAt (fun z : ℝ => Real.log (1 - z / 2)) ((-(1 / 2)) / (1 - y / 2)) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const (2 : ℝ))).log h1m).congr_deriv (by simp)
    exact ((hlog1.sub hlog2).sub (Real.hasDerivAt_arctan y)).congr_deriv (by field_simp [h2p, h2m, h1p, h1m, h1y2]; ring)
  have hG_deriv : HasDerivAt teleG
      (∑ i ∈ range 28, ((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) *
        ((2 * ((i + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (i + 1)) * (y ^ 2 / 4) ^ (i + 1) * R_poly (i + 1) (y ^ 2 / 4) /
          (1 - y ^ 2 / 4) ^ (2 * (i + 1) + 1))) y := by
    unfold teleG
    exact HasDerivAt.fun_sum fun i _ => (teleTerm_hasDerivAt (i + 1) (by omega) h2m h2p).const_mul _
  refine (hd_deriv.sub hG_deriv).congr_deriv ?_
  set v : ℝ := y ^ 2 / 4
  have hv1 : 1 - v ≠ 0 := by dsimp only [v]; nlinarith
  have h14v : 1 + 4 * v ≠ 0 := by dsimp only [v]; positivity
  have hden_ne : (teleD : ℝ) * (1 - v) ^ 57 * (1 + 4 * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hDpos.ne' (pow_ne_zero 57 hv1)) h14v
  have hy2_eq : 1 + y ^ 2 = 1 + 4 * v := by dsimp only [v]; ring
  rw [hy2_eq]
  have hd_simp : 1 / (2 + y) + 1 / (2 - y) - 1 / (1 + 4 * v) = 5 * v / ((1 - v) * (1 + 4 * v)) := by
    have h4v : 4 - y ^ 2 = 4 * (1 - v) := by dsimp only [v]; ring
    have h4v2 : (2 + y) * (2 - y) = 4 * (1 - v) := by linarith [h4v, show (2 + y) * (2 - y) = 4 - y ^ 2 by ring]
    field_simp [h2p, h2m, h14v, hv1]; dsimp only [v]; ring
  rw [hd_simp, eq_div_iff hden_ne, sub_mul]
  have hleft1 : 5 * v / ((1 - v) * (1 + 4 * v)) * ((teleD : ℝ) * (1 - v) ^ 57 * (1 + 4 * v)) =
      5 * (teleD : ℝ) * v * (1 - v) ^ 56 := by
    have hpow1 : (1 - v) ^ 57 = (1 - v) * (1 - v) ^ 56 := by
      rw [show (57 : ℕ) = 56 + 1 by decide, pow_succ']
    have hden1 : (1 - v) * (1 + 4 * v) ≠ 0 := mul_ne_zero hv1 h14v
    rw [hpow1]; generalize (1 - v) ^ 56 = P; rw [div_mul_eq_mul_div, div_eq_iff hden1]; ring
  have hleft2 : (∑ i ∈ range 28, ((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) *
        ((2 * ((i + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (i + 1)) * v ^ (i + 1) * R_poly (i + 1) v /
          (1 - v) ^ (2 * (i + 1) + 1))) *
      ((teleD : ℝ) * (1 - v) ^ 57 * (1 + 4 * v)) =
      (1 + 4 * v) * ∑ i ∈ range 28, ((teleCoeff i : ℤ) : ℝ) *
        ((2 * ((i + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (i + 1)) * v ^ (i + 1) * R_poly (i + 1) v *
          (1 - v) ^ (2 * (28 - 1 - i))) := by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < 28 := mem_range.mp hi
    have hpow : (1 - v) ^ 57 = (1 - v) ^ (2 * (i + 1) + 1) * (1 - v) ^ (2 * (28 - 1 - i)) := by
      rw [← pow_add]; congr 1; omega
    have hA : (1 - v) ^ (2 * (i + 1) + 1) ≠ 0 := pow_ne_zero _ hv1
    rw [hpow]
    generalize (1 - v) ^ (2 * (i + 1) + 1) = A at hA ⊢
    generalize (1 - v) ^ (2 * (28 - 1 - i)) = B
    field_simp [hDpos.ne', hA]
  rw [hleft1, hleft2]
  have hF0 : Polynomial.aeval v F_poly = 0 := by rw [F_poly_eq_zero, map_zero]
  unfold F_poly at hF0
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_sum,
    Polynomial.aeval_X, R_poly_Z_aeval, map_natCast, map_ofNat] at hF0
  simp only [Polynomial.aeval_C] at hF0
  simp only [eq_intCast] at hF0
  have hsum_eq : ∑ x ∈ range 28,
        ((teleCoeff x : ℤ) : ℝ) * ((2 * (x + 1) * 4 ^ (x + 1) : ℕ) : ℝ) *
          v ^ (x + 1) * R_poly (x + 1) v * (1 - v) ^ (2 * (28 - 1 - x)) =
      ∑ i ∈ range 28, ((teleCoeff i : ℤ) : ℝ) *
        ((2 * ((i + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (i + 1)) * v ^ (i + 1) * R_poly (i + 1) v *
          (1 - v) ^ (2 * (28 - 1 - i))) := by
    refine sum_congr rfl fun i _ => by push_cast; ring
  rw [hsum_eq] at hF0
  unfold Q_tilde_eval
  exact sub_eq_zero.mp hF0

private lemma teleK_deriv_bound {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) :
    0 ≤ (y ^ 2 / 4) ^ 29 * Q_tilde_eval (y ^ 2 / 4) /
        ((teleD : ℝ) * (1 - y ^ 2 / 4) ^ 57 * (1 + y ^ 2)) ∧
    (y ^ 2 / 4) ^ 29 * Q_tilde_eval (y ^ 2 / 4) /
        ((teleD : ℝ) * (1 - y ^ 2 / 4) ^ 57 * (1 + y ^ 2)) ≤
      (Cv : ℝ) * y ^ 58 := by
  obtain ⟨h0, h1⟩ := hy
  have hDpos : (0 : ℝ) < (teleD : ℝ) := teleD_pos
  set v : ℝ := y ^ 2 / 4
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hv1 : v ≤ 1 / 40000 := by dsimp only [v]; nlinarith
  have h1lo : (39999 / 40000 : ℝ) ≤ 1 - v := by linarith
  have hden_lo : (teleD : ℝ) * (39999 / 40000 : ℝ) ^ 57 ≤
      (teleD : ℝ) * (1 - v) ^ 57 * (1 + y ^ 2) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 39999 / 40000) h1lo 57
    have h1le : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hp hDpos.le
    have hnn := mul_nonneg hDpos.le (pow_nonneg (show 0 ≤ 1 - v by linarith) 57)
    have hm2 : (teleD : ℝ) * (1 - v) ^ 57 * 1 ≤ (teleD : ℝ) * (1 - v) ^ 57 * (1 + y ^ 2) :=
      mul_le_mul_of_nonneg_left h1le hnn
    linarith
  have hden_pos : (0 : ℝ) < (teleD : ℝ) * (1 - v) ^ 57 * (1 + y ^ 2) := by
    have : (0 : ℝ) < (teleD : ℝ) * (39999 / 40000 : ℝ) ^ 57 := by positivity
    linarith
  have hQ0 : 0 ≤ Q_tilde_eval v := Q_tilde_eval_bounds.1 v hv0
  have hQle : Q_tilde_eval v ≤ (Q_tilde_scaled : ℝ) / (40000 : ℝ) ^ 28 := Q_tilde_eval_bounds.2 v hv0 hv1
  have hQhi : Q_tilde_eval v ≤ (Cv : ℝ) * (4 : ℝ) ^ 29 * ((teleD : ℝ) * (39999 / 40000 : ℝ) ^ 57) := by
    refine hQle.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hnat : (Q_tilde_scaled : ℝ) * (10000 : ℝ) ^ 29 ≤
        (Cv : ℝ) * (teleD : ℝ) * (39999 : ℝ) ^ 57 := by exact_mod_cast C_v_ok
    have hdiv : (39999 / 40000 : ℝ) ^ 57 = (39999 : ℝ) ^ 57 / (40000 : ℝ) ^ 57 := by rw [div_pow]
    have hpow : (40000 : ℝ) ^ 57 = (40000 : ℝ) ^ 28 * ((4 : ℝ) ^ 29 * (10000 : ℝ) ^ 29) := by
      rw [← mul_pow, show (4 : ℝ) * 10000 = 40000 by norm_num, ← pow_add]
    rw [hdiv, hpow]
    have h4k : (40000 : ℝ) ^ 28 ≠ 0 := by positivity
    have h4p : (4 : ℝ) ^ 29 ≠ 0 := by positivity
    have h10p : (10000 : ℝ) ^ 29 ≠ 0 := by positivity
    have hcancel : (Cv : ℝ) * (4 : ℝ) ^ 29 * ((teleD : ℝ) * ((39999 : ℝ) ^ 57 /
        ((40000 : ℝ) ^ 28 * ((4 : ℝ) ^ 29 * (10000 : ℝ) ^ 29)))) * (40000 : ℝ) ^ 28 =
        ((Cv : ℝ) * (teleD : ℝ) * (39999 : ℝ) ^ 57) / (10000 : ℝ) ^ 29 := by
      field_simp [h4k, h4p, h10p]
    rw [hcancel, le_div_iff₀ (by positivity)]
    exact hnat
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hv0 29) hQ0) hden_pos.le
  · rw [div_le_iff₀ hden_pos]
    have hvpow : v ^ 29 = y ^ 58 / (4 : ℝ) ^ 29 := by
      dsimp only [v]; rw [div_pow, ← pow_mul]
    rw [hvpow]
    have hcoeff : Q_tilde_eval v ≤ (Cv : ℝ) * (4 : ℝ) ^ 29 * ((teleD : ℝ) * (1 - v) ^ 57 * (1 + y ^ 2)) :=
      hQhi.trans (mul_le_mul_of_nonneg_left hden_lo (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hcoeff (div_nonneg (pow_nonneg h0 58) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) 29))
    refine hmul.trans_eq ?_
    have h4p : (4 : ℝ) ^ 29 ≠ 0 := by positivity
    field_simp [h4p]

private lemma teleK_local_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    0 ≤ phaseDefect x - teleG x ∧ phaseDefect x - teleG x ≤ (Ce : ℝ) * x ^ 59 := by
  have hc_nat : Cv ≤ Ce * 59 := by dsimp only [Cv, Ce]; decide +kernel
  have hz : phaseDefect 0 - teleG 0 = 0 := by
    simp only [phaseDefect, teleG, zero_div, add_zero, sub_zero, Real.log_one, Real.arctan_zero, mul_zero]
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro i _; simp [zero_pow (show 2 * (i + 1) ≠ 0 by omega)]
  constructor
  · exact nonneg_on_small hz (fun y hy => teleK_hasDerivAt hy) (fun y hy => (teleK_deriv_bound hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_small
      (f := fun y => (Ce : ℝ) * y ^ 59 - (phaseDefect y - teleG y))
      (g := fun y => (Ce : ℝ) * ((59 : ℝ) * y ^ 58) -
        (y ^ 2 / 4) ^ 29 * Q_tilde_eval (y ^ 2 / 4) /
          ((teleD : ℝ) * (1 - y ^ 2 / 4) ^ 57 * (1 + y ^ 2)))
      (by simp [hz]) _ _ hx hx1
    · intro y hy
      have hpow : HasDerivAt (fun z : ℝ => (Ce : ℝ) * z ^ 59)
          ((Ce : ℝ) * ((59 : ℝ) * y ^ 58)) y := by
        simpa only [Nat.cast_ofNat] using (hasDerivAt_pow 59 y).const_mul (Ce : ℝ)
      exact hpow.sub (teleK_hasDerivAt hy)
    · intro y hy
      have hle := (teleK_deriv_bound hy).2
      have hnn := pow_nonneg hy.1 58
      have hc : (Cv : ℝ) ≤ (Ce : ℝ) * (59 : ℝ) := by exact_mod_cast hc_nat
      have hmul := mul_le_mul_of_nonneg_right hc hnn
      rw [mul_assoc] at hmul
      exact sub_nonneg.mpr (hle.trans hmul)

private lemma teleG_eq_sub_teleT (t : ℝ) (ht : 0 ≤ t) :
    teleG (1 / (t + 1)) = teleT t - teleT (t + 1) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have h1 : 2 * (1 / (t + 1)) / (2 - 1 / (t + 1)) = 1 / (t + 1 / 2) := by
    have h2a : 2 - 1 / (t + 1) ≠ 0 := by
      have : 1 / (t + 1) ≤ 1 := (div_le_one ht1).mpr (by linarith); linarith
    rw [div_eq_div_iff h2a (by linarith)]; field_simp [ht1.ne']; ring
  have h2 : 2 * (1 / (t + 1)) / (2 + 1 / (t + 1)) = 1 / (t + 1 + 1 / 2) := by
    have h2b : 2 + 1 / (t + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff h2b (by linarith)]; field_simp [ht1.ne']
  unfold teleG teleT
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h1, h2, one_div_pow, one_div_pow]; ring

private lemma teleT_tendsto_zero : Tendsto (fun N : ℕ => teleT ((200 : ℝ) + N)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ => (200 : ℝ) + (N : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hsum : Tendsto (fun N : ℕ => ∑ i ∈ range 28,
      ((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) / ((200 : ℝ) + (N : ℝ) + 1 / 2) ^ (2 * (i + 1)))
      atTop (𝓝 (∑ _i ∈ range 28, (0 : ℝ))) :=
    tendsto_finsetSum (range 28) fun i _ =>
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 * (i + 1) ≠ 0)).comp hbase)
  simpa only [teleT, sum_const_zero] using hsum

private lemma pow_step_generic (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    (1 / (u + 1)) ^ (k + 1) ≤ 1 / ((k : ℝ) * u ^ k) - 1 / ((k : ℝ) * (u + 1) ^ k) := by
  have hdiff : (k : ℝ) * u ^ (k - 1) ≤ (u + 1) ^ k - u ^ k := by
    have hind : ∀ n : ℕ, (n : ℝ) * u ^ (n - 1) ≤ (u + 1) ^ n - u ^ n := by
      intro n; induction n with
      | zero => norm_num
      | succ n ih =>
        cases n with
        | zero => norm_num
        | succ m =>
          simp only [Nat.add_sub_cancel] at ih ⊢
          have h1 : (u + 1) ^ (m + 2) - u ^ (m + 2) =
              (u + 1) * ((u + 1) ^ (m + 1) - u ^ (m + 1)) + u ^ (m + 1) := by ring
          have h2 : (m + 1 : ℝ) * u ^ m * u = (m + 1 : ℝ) * u ^ (m + 1) := by ring
          have h3 : (0 : ℝ) ≤ (u + 1) ^ (m + 1) - u ^ (m + 1) :=
            sub_nonneg.mpr (pow_le_pow_left₀ hu.le (by linarith) _)
          push_cast at ih ⊢
          nlinarith [mul_le_mul_of_nonneg_left ih hu.le, h1, h2, h3]
    exact hind k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  have hmul : (k : ℝ) * u ^ k ≤ (u + 1) * ((u + 1) ^ k - u ^ k) := by
    have h1 := mul_le_mul_of_nonneg_left hdiff hu.le
    have h2 : u * ((k : ℝ) * u ^ (k - 1)) = (k : ℝ) * u ^ k := by
      rw [show (k : ℝ) * u ^ k = (k : ℝ) * (u * u ^ (k - 1)) by
        rw [← pow_succ', Nat.sub_add_cancel hk]]; ring
    have h3 : 0 ≤ (u + 1) ^ k - u ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hu.le (by linarith) _)
    nlinarith only [h1, h2, h3]
  rw [one_div_pow, div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hlhs : 1 * ((k : ℝ) * u ^ k * ((k : ℝ) * (u + 1) ^ k)) =
      (k : ℝ) * ((k : ℝ) * u ^ k) * (u + 1) ^ k := by ring
  have hrhs : (1 * ((k : ℝ) * (u + 1) ^ k) - (k : ℝ) * u ^ k * 1) * (u + 1) ^ (k + 1) =
      (k : ℝ) * ((u + 1) * ((u + 1) ^ k - u ^ k)) * (u + 1) ^ k := by rw [pow_succ]; ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hkpos.le) (by positivity)

private theorem tail_M_bounds :
    teleT 200 ≤ ∑' k : ℕ, phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) ∧
    ∑' k : ℕ, phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) ≤ teleT 200 + (Ctail : ℝ) / (200 : ℝ) ^ 58 := by
  have hCt_nat : Ce ≤ Ctail * 58 := by dsimp only [Ce, Ctail]; decide +kernel
  have hsum : Summable (fun k : ℕ => phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1))) := by
    have h := phaseDefect_summable.comp_injective (add_left_injective 200)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hstep (k : ℕ) :
      0 ≤ phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) - (teleT ((200 : ℝ) + k) - teleT ((200 : ℝ) + ((k + 1 : ℕ) : ℝ))) ∧
      phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) - (teleT ((200 : ℝ) + k) - teleT ((200 : ℝ) + ((k + 1 : ℕ) : ℝ))) ≤
        (Ce : ℝ) * (1 / ((200 : ℝ) + (k : ℝ) + 1)) ^ 59 := by
    have hx0 : (0 : ℝ) ≤ 1 / (((200 + k : ℕ) : ℝ) + 1) := by positivity
    have hx1 : 1 / (((200 + k : ℕ) : ℝ) + 1) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
    have hloc := teleK_local_bound hx0 hx1
    have htele := teleG_eq_sub_teleT ((200 : ℝ) + (k : ℝ)) (by positivity)
    have harg : (((200 + k : ℕ) : ℝ) + 1) = (200 : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have harg2 : (200 : ℝ) + ((k + 1 : ℕ) : ℝ) = (200 : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have htele' : teleG (1 / ((200 : ℝ) + (k : ℝ) + 1)) =
        teleT ((200 : ℝ) + (k : ℝ)) - teleT ((200 : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [harg2]; exact htele
    rw [harg] at hloc ⊢; rw [htele'] at hloc; exact hloc
  have hfin (N : ℕ) :
      teleT 200 - teleT ((200 : ℝ) + N) ≤ ∑ k ∈ range N, phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) ≤
        teleT 200 - teleT ((200 : ℝ) + N) + (Ctail : ℝ) / (200 : ℝ) ^ 58 -
          (Ctail : ℝ) / ((200 : ℝ) + N) ^ 58 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hMN : (0 : ℝ) < (200 : ℝ) + (N : ℝ) := by positivity
      have hp := pow_step_generic 58 (by decide) hMN
      have hCt : (Ce : ℝ) / (58 : ℝ) ≤ (Ctail : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hCt_nat
      have hdiff_nn : 0 ≤ 1 / ((200 : ℝ) + (N : ℝ)) ^ 58 - 1 / ((200 : ℝ) + (N : ℝ) + 1) ^ 58 := by
        apply sub_nonneg.mpr
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hMN.le (by linarith) 58
      have hmul : (Ce : ℝ) * (1 / ((200 : ℝ) + (N : ℝ) + 1)) ^ 59 ≤
          (Ctail : ℝ) / ((200 : ℝ) + (N : ℝ)) ^ 58 -
            (Ctail : ℝ) / ((200 : ℝ) + (N : ℝ) + 1) ^ 58 := by
        have h1 := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (Ce : ℝ) by positivity)
        have h3_gen (A B : ℝ) : (Ce : ℝ) * (1 / ((58 : ℝ) * A) - 1 / ((58 : ℝ) * B)) =
            ((Ce : ℝ) / (58 : ℝ)) * (1 / A - 1 / B) := by ring
        have h3 := h3_gen (((200 : ℝ) + (N : ℝ)) ^ 58) (((200 : ℝ) + (N : ℝ) + 1) ^ 58)
        have h4 := mul_le_mul_of_nonneg_right hCt hdiff_nn
        have h5_gen (A B : ℝ) : (Ctail : ℝ) * (1 / A - 1 / B) = (Ctail : ℝ) / A - (Ctail : ℝ) / B := by ring
        have h5 := h5_gen (((200 : ℝ) + (N : ℝ)) ^ 58) (((200 : ℝ) + (N : ℝ) + 1) ^ 58)
        simpa only [Nat.cast_ofNat] using h1.trans (h3.trans_le (h4.trans_eq h5))
      have hcast : (200 : ℝ) + ((N + 1 : ℕ) : ℝ) = (200 : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs0 hs1 ⊢
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hmul]
  have herr_zero : Tendsto (fun N : ℕ => (Ctail : ℝ) / ((200 : ℝ) + (N : ℝ)) ^ 58) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (200 : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 58 ≠ 0)).comp h1)
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => teleT 200 - teleT ((200 : ℝ) + N)) atTop (𝓝 (teleT 200)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub teleT_tendsto_zero
  have hhi_lim : Tendsto (fun N : ℕ => teleT 200 - teleT ((200 : ℝ) + N) +
      (Ctail : ℝ) / (200 : ℝ) ^ 58 -
      (Ctail : ℝ) / ((200 : ℝ) + (N : ℝ)) ^ 58) atTop
      (𝓝 (teleT 200 + (Ctail : ℝ) / (200 : ℝ) ^ 58)) := by
    have h := (((tendsto_const_nhds (x := teleT 200)).sub teleT_tendsto_zero).add
      (tendsto_const_nhds (x := (Ctail : ℝ) / (200 : ℝ) ^ 58))).sub herr_zero
    simpa only [sub_zero, add_zero] using h
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private def evalTeleT (k : ℕ) : ℕ × ℕ × ℤ × ℤ :=
  Nat.rec (1, 1, 0, 0) (fun i acc =>
    let pwN := acc.1 * 4
    let pwD := acc.2.1 * ((2 * 200 + 1) * (2 * 200 + 1))
    let den := teleD * pwD
    let a := teleNumsAbs.getD i 0
    let q := S * a * pwN / den
    if i % 2 = 0 then
      (pwN, pwD, acc.2.2.1 + (q : ℤ), acc.2.2.2 + (q : ℤ) + 1)
    else
      (pwN, pwD, acc.2.2.1 - (q : ℤ) - 1, acc.2.2.2 - (q : ℤ))) k

private lemma evalTeleT_spec (k : ℕ) :
    (evalTeleT k).1 = 4 ^ k ∧
    (evalTeleT k).2.1 = ((2 * 200 + 1) ^ 2) ^ k ∧
    ((evalTeleT k).2.2.1 : ℝ) ≤
      ∑ i ∈ range k, (S : ℝ) * (((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (i + 1))) ∧
    ∑ i ∈ range k, (S : ℝ) * (((teleCoeff i : ℤ) : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (i + 1))) ≤
      ((evalTeleT k).2.2.2 : ℝ) := by
  induction k with
  | zero => simp [evalTeleT]
  | succ k ih =>
    obtain ⟨hN, hD, hlo, hhi⟩ := ih
    set acc := evalTeleT k
    set pwN := acc.1 * 4
    set pwD := acc.2.1 * ((2 * 200 + 1) * (2 * 200 + 1))
    set den := teleD * pwD
    set a := teleNumsAbs.getD k 0
    have hN' : pwN = 4 ^ (k + 1) := by dsimp only [pwN]; rw [hN, pow_succ]
    have hD' : pwD = ((2 * 200 + 1) ^ 2) ^ (k + 1) := by dsimp only [pwD]; rw [hD, ← sq, ← pow_succ]
    have hden_pos : 0 < den := by
      dsimp only [den]; rw [hD']
      have h1 : 0 < teleD := by unfold teleD; decide
      positivity
    have hterm_eq : ∀ u : ℕ,
        (S : ℝ) * ((u : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (k + 1))) =
        ((S * u * pwN : ℕ) : ℝ) / (den : ℝ) := by
      intro u
      have hhalf : ((200 : ℝ) + 1 / 2) ^ (2 * (k + 1)) =
          ((2 * (200 : ℝ) + 1) ^ 2) ^ (k + 1) / (4 : ℝ) ^ (k + 1) := by
        have h1 : (200 : ℝ) + 1 / 2 = (2 * (200 : ℝ) + 1) / 2 := by ring
        rw [h1, div_pow, pow_mul, pow_mul]; norm_num
      rw [hhalf, show den = teleD * ((2 * 200 + 1) ^ 2) ^ (k + 1) from by rw [← hD'], hN']
      push_cast
      have h1 : (teleD : ℝ) ≠ 0 := by unfold teleD; positivity
      have h2 : ((2 * (200 : ℝ) + 1) ^ 2) ^ (k + 1) ≠ 0 := by positivity
      field_simp [h1, h2]; norm_num
    have hstep_def : evalTeleT (k + 1) =
        if k % 2 = 0 then
          (pwN, pwD, acc.2.2.1 + ((S * a * pwN / den : ℕ) : ℤ),
            acc.2.2.2 + ((S * a * pwN / den : ℕ) : ℤ) + 1)
        else
          (pwN, pwD, acc.2.2.1 - ((S * a * pwN / den : ℕ) : ℤ) - 1,
            acc.2.2.2 - ((S * a * pwN / den : ℕ) : ℤ)) := rfl
    rw [hstep_def]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]
      have ha_eq : ((teleCoeff k : ℤ) : ℝ) = (a : ℝ) := by unfold teleCoeff; rw [if_pos hk]; simp [a]
      refine ⟨hN', hD', ?_, ?_⟩
      · rw [sum_range_succ, ha_eq, hterm_eq a]
        have hq := nat_div_le_real (S * a * pwN) den hden_pos
        simp only [Int.cast_add, Int.cast_natCast]; linarith only [hlo, hq]
      · rw [sum_range_succ, ha_eq, hterm_eq a]
        have hq := real_div_le_nat_div_add_one (S * a * pwN) den hden_pos
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith only [hhi, hq]
    · rw [if_neg hk]
      have ha_eq : ((teleCoeff k : ℤ) : ℝ) = -(a : ℝ) := by unfold teleCoeff; rw [if_neg hk]; simp [a]
      refine ⟨hN', hD', ?_, ?_⟩
      · rw [sum_range_succ, ha_eq]
        have hneg : (S : ℝ) * (-(a : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (k + 1))) =
            -((S : ℝ) * ((a : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (k + 1)))) := by ring
        rw [hneg, hterm_eq a]
        have hq := real_div_le_nat_div_add_one (S * a * pwN) den hden_pos
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith only [hlo, hq]
      · rw [sum_range_succ, ha_eq]
        have hneg : (S : ℝ) * (-(a : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (k + 1))) =
            -((S : ℝ) * ((a : ℝ) / (teleD : ℝ) / ((200 : ℝ) + 1 / 2) ^ (2 * (k + 1)))) := by ring
        rw [hneg, hterm_eq a]
        have hq := nat_div_le_real (S * a * pwN) den hden_pos
        simp only [Int.cast_sub, Int.cast_natCast]; linarith only [hhi, hq]

private def teleTLo : ℤ := 518232776553607730450507026490181452428130193928570690330816058113022126049810597510923
private def teleTHi : ℤ := 518232776553607730450507026490181452428130193928570690330816058113022126049810597510951

private theorem evalTeleT_K :
    ((evalTeleT 28).2.2.1, (evalTeleT 28).2.2.2) = (teleTLo, teleTHi) := by
  dsimp -iota only [evalTeleT, teleNumsAbs, teleD, teleTLo, teleTHi, S]; decide +kernel

private theorem teleT_M_bounds :
    (teleTLo : ℝ) ≤ (S : ℝ) * teleT 200 ∧ (S : ℝ) * teleT 200 ≤ (teleTHi : ℝ) := by
  have h := evalTeleT_spec 28
  have h1 : (evalTeleT 28).2.2.1 = teleTLo := congrArg Prod.fst evalTeleT_K
  have h2 : (evalTeleT 28).2.2.2 = teleTHi := congrArg Prod.snd evalTeleT_K
  have hlo := h.2.2.1; have hhi := h.2.2.2
  rw [h1] at hlo; rw [h2] at hhi
  unfold teleT; rw [mul_sum]; exact ⟨hlo, hhi⟩

theorem phaseConst_83_bounds : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  change (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83 ≤ -Real.log (1 / 2) - ∑' r : ℕ, phaseDefect (1 / ((r : ℝ) + 1)) ∧
    -Real.log (1 / 2) - ∑' r : ℕ, phaseDefect (1 / ((r : ℝ) + 1)) ≤ (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83
  have hc_eq : (S : ℝ) * (-Real.log (1 / 2) - ∑' r : ℕ, phaseDefect (1 / ((r : ℝ) + 1))) =
      (S : ℝ) * angleSum 200 - (S : ℝ) * Real.log ((200 : ℝ) + 1 / 2) -
      (S : ℝ) * ∑' k : ℕ, phaseDefect (1 / (((200 + k : ℕ) : ℝ) + 1)) := by
    have := congrArg ((S : ℝ) * ·) (phaseConst_eq_sub_tsum 200)
    linarith only [this]
  obtain ⟨hang_lo, hang_hi⟩ := angleSum_200_bounds
  obtain ⟨htail_lo, htail_hi⟩ := tail_M_bounds
  obtain ⟨htT_lo, htT_hi⟩ := teleT_M_bounds
  obtain ⟨halo, hahi⟩ := ltBounds_a
  obtain ⟨hblo, hbhi⟩ := ltBounds_b
  obtain ⟨hclo, hchi⟩ := ltBounds_c
  have hlogM : Real.log ((200 : ℝ) + 1 / 2) =
      7 * Real.log 2 + 2 * Real.log ((5 : ℝ) / 4) + Real.log ((401 : ℝ) / 400) := by
    have h1 : ((200 : ℝ) + 1 / 2) = ((2 : ℝ) ^ (7 : ℕ) * ((5 : ℝ) / 4) ^ (2 : ℕ)) * ((401 : ℝ) / 400) := by
      norm_num
    rw [h1, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have herr : (S : ℝ) * ((Ctail : ℝ) / (200 : ℝ) ^ 58) ≤ (1 : ℝ) := by
    have hnat : S * Ctail ≤ 1 * 200 ^ 58 := by dsimp only [S, Ctail]; decide +kernel
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 200) 58)]
    exact_mod_cast hnat
  have hSpos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have htail_lo' := mul_le_mul_of_nonneg_left htail_lo hSpos.le
  have htail_hi' := mul_le_mul_of_nonneg_left htail_hi hSpos.le
  rw [mul_add] at htail_hi'
  have hloZ : (1000000000 : ℤ) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℤ) ≤
      (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116153937 : ℤ) - (7 * (ltHi_a : ℤ) + 2 * (ltHi_b : ℤ) + (ltHi_c : ℤ)) - (teleTHi + 1) := by
    dsimp only [ltHi_a, ltHi_b, ltHi_c, teleTHi]; decide +kernel
  have hhiZ : (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116175021 : ℤ) - (7 * (ltLo_a : ℤ) + 2 * (ltLo_b : ℤ) + (ltLo_c : ℤ)) - teleTLo ≤
      (1000000000 : ℤ) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℤ) := by
    dsimp only [ltLo_a, ltLo_b, ltLo_c, teleTLo]; decide +kernel
  have hloR : (1000000000 : ℝ) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) ≤
      (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116153937 : ℝ) - (7 * (ltHi_a : ℝ) + 2 * (ltHi_b : ℝ) + (ltHi_c : ℝ)) - ((teleTHi : ℝ) + 1) := by
    exact_mod_cast hloZ
  have hhiR : (560245974954192261039828312875833460527686124182523107361624371728980499727506760316116175021 : ℝ) - (7 * (ltLo_a : ℝ) + 2 * (ltLo_b : ℝ) + (ltLo_c : ℝ)) - (teleTLo : ℝ) ≤
      (1000000000 : ℝ) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) := by
    exact_mod_cast hhiZ
  have hS83 : (S : ℝ) / 10 ^ 83 = (1000000000 : ℝ) := by unfold S; norm_num
  constructor
  · refine le_of_mul_le_mul_left ?_ hSpos
    rw [hc_eq, hlogM]
    have hlhs : (S : ℝ) * ((30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83) = (1000000000 : ℝ) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) := by
      rw [show (S : ℝ) * ((30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83) = ((S : ℝ) / 10 ^ 83) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) by ring, hS83]
    rw [hlhs]
    linarith only [hang_lo, hahi, hbhi, hchi, htT_hi, htail_hi', herr, hloR]
  · refine le_of_mul_le_mul_left ?_ hSpos
    rw [hc_eq, hlogM]
    have hrhs : (S : ℝ) * ((30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83) = (1000000000 : ℝ) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) := by
      rw [show (S : ℝ) * ((30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83) = ((S : ℝ) / 10 ^ 83) * (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) by ring, hS83]
    rw [hrhs]
    linarith only [hang_hi, halo, hblo, hclo, htT_lo, htail_lo', hhiR]

end OMA.P_R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.P_R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1.phaseConst_83_bounds
