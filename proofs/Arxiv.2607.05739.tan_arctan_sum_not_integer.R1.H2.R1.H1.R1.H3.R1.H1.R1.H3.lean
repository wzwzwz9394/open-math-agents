import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3

open Finset Filter
open scoped Topology

private def S : ℕ := 10 ^ 92
private def piLo : ℕ := 31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348
private def piHi : ℕ := 31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349
private def cLo : ℕ := 30164032046753319788753165779689654065989977394376523694074400538306058143950295339
private def cHi : ℕ := 30164032046753319788753165779689654065989977394376523694074400538306058143950295340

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

private def logLoop (p q N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
    (fun i acc =>
      let d := 2 * i + 1
      ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
        acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N

private lemma log_div_nat_bounds (p q N : ℕ) (hq : 0 < q) (hpq : p < q) (hN : 1 ≤ N)
    (hrem : S * 2 * p ^ (2 * N + 1) < (2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1)) :
    let st := logLoop p q N
    let x : ℝ := (p : ℝ) / (q : ℝ)
    ((2 * st.2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * st.2.2.2 + 1 : ℕ) : ℝ) := by
  let x : ℝ := (p : ℝ) / (q : ℝ)
  have hloop (M : ℕ) :
      ((logLoop p q M).1 : ℝ) ≤ (S : ℝ) * x ^ (2 * M + 1) ∧
      (S : ℝ) * x ^ (2 * M + 1) ≤ ((logLoop p q M).2.1 : ℝ) ∧
      ((logLoop p q M).2.2.1 : ℝ) ≤ ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
      ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((logLoop p q M).2.2.2 : ℝ) := by
    induction M with
    | zero =>
      change ((S * p / q : ℕ) : ℝ) ≤ (S : ℝ) * x ^ 1 ∧
        (S : ℝ) * x ^ 1 ≤ ((S * p / q + 1 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
        ∑ i ∈ range 0, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((0 : ℕ) : ℝ)
      simp only [range_zero, sum_empty, Nat.cast_zero, pow_one]
      refine ⟨?_, ?_, le_rfl, le_rfl⟩
      · simpa only [x, Nat.cast_mul, mul_div_assoc] using nat_div_le_real (S * p) q hq
      · simpa only [x, Nat.cast_mul, mul_div_assoc, Nat.cast_add, Nat.cast_one] using
          real_div_le_nat_div_add_one (S * p) q hq
    | succ n ih =>
      obtain ⟨hu, hv, hsl, hsh⟩ := ih
      set st := logLoop p q n
      have hq2 : 0 < q * q := Nat.mul_pos hq hq
      have hx2 : x ^ 2 = ((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
        dsimp only [x]; push_cast; ring
      have hpow : x ^ (2 * (n + 1) + 1) = x ^ (2 * n + 1) * x ^ 2 := by ring
      have hu' : (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (2 * (n + 1) + 1) := by
        calc (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ)
            ≤ ((st.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := nat_div_le_real _ _ hq2
          _ = (st.1 : ℝ) * x ^ 2 := by rw [hx2]; push_cast; ring
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
          _ = (S : ℝ) * x ^ (2 * (n + 1) + 1) := by rw [hpow, mul_assoc]
      have hv' : (S : ℝ) * x ^ (2 * (n + 1) + 1) ≤ (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (2 * (n + 1) + 1)
            = ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := by rw [hpow, mul_assoc]
          _ ≤ (st.2.1 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg x)
          _ = ((st.2.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by rw [hx2]; push_cast; ring
          _ ≤ (((st.2.1 * (p * p)) / (q * q) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hq2
          _ = (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) := by push_cast; rfl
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
    dsimp only [x]
    rw [div_lt_one (by exact_mod_cast hq)]
    exact_mod_cast hpq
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
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqp : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    have hq2p2 : (0 : ℝ) < (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by nlinarith
    have h1mx2 : 1 - x ^ 2 = ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
      dsimp only [x]; field_simp [hq_pos.ne']
    have hxp : x ^ (2 * N + 1) = (p : ℝ) ^ (2 * N + 1) / (q : ℝ) ^ (2 * N + 1) := by
      dsimp only [x]; rw [div_pow]
    rw [h1mx2, hxp]
    have hqpow : (q : ℝ) ^ (2 * N + 1) = (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * N - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsimpl : (S : ℝ) * (2 * ((p : ℝ) ^ (2 * N + 1) / (q : ℝ) ^ (2 * N + 1) /
        (((2 * N + 1 : ℕ) : ℝ) * (((q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2)))) =
        ((S * 2 * p ^ (2 * N + 1) : ℕ) : ℝ) / (((2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1) : ℕ) : ℝ) := by
      have hsub_cast : ((q * q - p * p : ℕ) : ℝ) = (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
        have hle : p * p ≤ q * q := Nat.mul_le_mul hpq.le hpq.le
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hqpow]
      push_cast [hsub_cast]
      field_simp [hq_pos.ne', hq2p2.ne', (show (2 * (N : ℝ) + 1) ≠ 0 by positivity)]
    rw [hsimpl]
    have hden_pos : (0 : ℝ) < (((2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1) : ℕ) : ℝ) := by
      have : 0 < q * q - p * p := Nat.sub_pos_of_lt (Nat.mul_lt_mul'' hpq hpq)
      exact_mod_cast (show 0 < (2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1) by positivity)
    rw [div_le_one hden_pos]
    exact_mod_cast hrem.le
  obtain ⟨_, _, hsl, hsh⟩ := hloop N
  change ((2 * (logLoop p q N).2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * (logLoop p q N).2.2.2 + 1 : ℕ) : ℝ)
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

private lemma log_div_one_bounds (q N : ℕ) (hq : 1 < q) (hN : 1 ≤ N)
    (hrem : S * 2 < (2 * N + 1) * (q * q - 1) * q ^ (2 * N - 1)) :
    let st := logLoop 1 q N
    let x : ℝ := (1 : ℝ) / (q : ℝ)
    ((2 * st.2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * st.2.2.2 + 1 : ℕ) : ℝ) := by
  have hrem' : S * 2 * 1 ^ (2 * N + 1) < (2 * N + 1) * (q * q - 1 * 1) * q ^ (2 * N - 1) := by
    simpa only [one_pow, mul_one] using hrem
  have h := log_div_nat_bounds 1 q N (by omega) hq hN hrem'
  simpa only [Nat.cast_one] using h

private lemma log_rem_of_R (p q : ℕ) (hq : 0 < q) (hR : 8000 * p ≤ q) :
    S * 2 * p ^ 25 < 25 * (q * q - p * p) * q ^ 23 := by
  have hbase : S * 2 < 25 * (8000 * 8000 - 1) * 8000 ^ 23 := by
    dsimp only [S]; decide +kernel
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : 0 ^ 25 = 0 := zero_pow (by decide)
    rw [h0, mul_zero]
    have hq2 : 0 < q * q - 0 * 0 := by simpa using Nat.mul_pos hq hq
    positivity
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpp : 8000 * 8000 * (p * p) ≤ q * q := by nlinarith
    have hsub : (8000 * 8000 - 1) * (p * p) ≤ q * q - p * p := by omega
    have hpow : 8000 ^ 23 * p ^ 23 ≤ q ^ 23 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hR 23
    have hmul1 : 25 * ((8000 * 8000 - 1) * (p * p)) *
        (8000 ^ 23 * p ^ 23) ≤
        25 * (q * q - p * p) * q ^ 23 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub) hpow
    have hrearr : 25 * ((8000 * 8000 - 1) * (p * p)) *
        (8000 ^ 23 * p ^ 23) =
        (25 * (8000 * 8000 - 1) * 8000 ^ 23) * p ^ 25 := by
      have hp2 : p * p * p ^ 23 = p ^ 25 := by
        rw [show p * p = p ^ 2 by ring, ← pow_add]
      calc _ = (25 * (8000 * 8000 - 1) * 8000 ^ 23) * (p * p * p ^ 23) := by ring
        _ = _ := by rw [hp2]
    rw [hrearr] at hmul1
    have hstrict := Nat.mul_lt_mul_of_pos_right hbase (pow_pos hp_pos 25)
    exact lt_of_lt_of_le hstrict hmul1

private def log2Lo : ℕ := 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332602
private def log2Hi : ℕ := 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332799

private theorem logLoop_log2 :
    (2 * (logLoop 1 3 94).2.2.1, 2 * (logLoop 1 3 94).2.2.2 + 1) = (log2Lo, log2Hi) := by
  dsimp -iota only [logLoop, log2Lo, log2Hi, S]; decide +kernel

private theorem log2_bounds :
    (log2Lo : ℝ) ≤ (S : ℝ) * Real.log 2 ∧ (S : ℝ) * Real.log 2 ≤ (log2Hi : ℝ) := by
  have hrem : S * 2 < (2 * 94 + 1) * (3 * 3 - 1) * 3 ^ (2 * 94 - 1) := by
    dsimp only [S]; decide +kernel
  have h := log_div_one_bounds 3 94 (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_ofNat] at h
  have h2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2] at h
  obtain ⟨hlo, hhi⟩ := Prod.mk.inj logLoop_log2
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private lemma logStep_of_loop (m q N lo hi : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hq : q = 2 ^ (m + 1) + 1)
    (hrem : S * 2 < (2 * N + 1) * (q * q - 1) * q ^ (2 * N - 1))
    (heval : (2 * (logLoop 1 q N).2.2.1, 2 * (logLoop 1 q N).2.2.2 + 1) = (lo, hi)) :
    (lo : ℝ) ≤ (S : ℝ) * Real.log (((2 ^ m + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ m)) ∧
    (S : ℝ) * Real.log (((2 ^ m + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ m)) ≤ (hi : ℝ) := by
  have h1q : 1 < q := by
    rw [hq]
    have : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h := log_div_one_bounds q N h1q hN hrem
  dsimp only at h
  have hrat : (1 + (1 : ℝ) / (q : ℝ)) / (1 - (1 : ℝ) / (q : ℝ)) =
      ((2 ^ m + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ m) := by
    rw [hq]
    push_cast
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [hpow]
    have hne1 : (2 : ℝ) * (2 : ℝ) ^ m + 1 ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring
  rw [hrat] at h
  obtain ⟨hlo, hhi⟩ := Prod.mk.inj heval
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private def logStepLo_1 : ℕ := 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242726
private def logStepHi_1 : ℕ := 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242867
private theorem logLoop_step_1 : (2 * (logLoop 1 5 65).2.2.1, 2 * (logLoop 1 5 65).2.2.2 + 1) = (logStepLo_1, logStepHi_1) := by
  dsimp -iota only [logLoop, logStepLo_1, logStepHi_1, S]; decide +kernel
private theorem logStep_1_bounds : (logStepLo_1 : ℝ) ≤ (S : ℝ) * Real.log ((3 : ℝ) / ((2 : ℝ) ^ (1 : ℕ))) ∧ (S : ℝ) * Real.log ((3 : ℝ) / ((2 : ℝ) ^ (1 : ℕ))) ≤ (logStepHi_1 : ℝ) := by
  have hrem : S * 2 < (2 * 65 + 1) * (5 * 5 - 1) * 5 ^ (2 * 65 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 1 + 1 : ℕ) : ℝ) = (3 : ℝ) by norm_num] using logStep_of_loop 1 5 65 logStepLo_1 logStepHi_1 (by decide) (by decide) (by decide) hrem logLoop_step_1
private def logStepLo_2 : ℕ := 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722370
private def logStepHi_2 : ℕ := 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722467
private theorem logLoop_step_2 : (2 * (logLoop 1 9 47).2.2.1, 2 * (logLoop 1 9 47).2.2.2 + 1) = (logStepLo_2, logStepHi_2) := by
  dsimp -iota only [logLoop, logStepLo_2, logStepHi_2, S]; decide +kernel
private theorem logStep_2_bounds : (logStepLo_2 : ℝ) ≤ (S : ℝ) * Real.log ((5 : ℝ) / ((2 : ℝ) ^ (2 : ℕ))) ∧ (S : ℝ) * Real.log ((5 : ℝ) / ((2 : ℝ) ^ (2 : ℕ))) ≤ (logStepHi_2 : ℝ) := by
  have hrem : S * 2 < (2 * 47 + 1) * (9 * 9 - 1) * 9 ^ (2 * 47 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 2 + 1 : ℕ) : ℝ) = (5 : ℝ) by norm_num] using logStep_of_loop 2 9 47 logStepLo_2 logStepHi_2 (by decide) (by decide) (by decide) hrem logLoop_step_2
private def logStepLo_3 : ℕ := 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152826
private def logStepHi_3 : ℕ := 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152909
private theorem logLoop_step_3 : (2 * (logLoop 1 17 37).2.2.1, 2 * (logLoop 1 17 37).2.2.2 + 1) = (logStepLo_3, logStepHi_3) := by
  dsimp -iota only [logLoop, logStepLo_3, logStepHi_3, S]; decide +kernel
private theorem logStep_3_bounds : (logStepLo_3 : ℝ) ≤ (S : ℝ) * Real.log ((9 : ℝ) / ((2 : ℝ) ^ (3 : ℕ))) ∧ (S : ℝ) * Real.log ((9 : ℝ) / ((2 : ℝ) ^ (3 : ℕ))) ≤ (logStepHi_3 : ℝ) := by
  have hrem : S * 2 < (2 * 37 + 1) * (17 * 17 - 1) * 17 ^ (2 * 37 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 3 + 1 : ℕ) : ℝ) = (9 : ℝ) by norm_num] using logStep_of_loop 3 17 37 logStepLo_3 logStepHi_3 (by decide) (by decide) (by decide) hrem logLoop_step_3
private def logStepLo_4 : ℕ := 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864155982
private def logStepHi_4 : ℕ := 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156045
private theorem logLoop_step_4 : (2 * (logLoop 1 33 30).2.2.1, 2 * (logLoop 1 33 30).2.2.2 + 1) = (logStepLo_4, logStepHi_4) := by
  dsimp -iota only [logLoop, logStepLo_4, logStepHi_4, S]; decide +kernel
private theorem logStep_4_bounds : (logStepLo_4 : ℝ) ≤ (S : ℝ) * Real.log ((17 : ℝ) / ((2 : ℝ) ^ (4 : ℕ))) ∧ (S : ℝ) * Real.log ((17 : ℝ) / ((2 : ℝ) ^ (4 : ℕ))) ≤ (logStepHi_4 : ℝ) := by
  have hrem : S * 2 < (2 * 30 + 1) * (33 * 33 - 1) * 33 ^ (2 * 30 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 4 + 1 : ℕ) : ℝ) = (17 : ℝ) by norm_num] using logStep_of_loop 4 33 30 logStepLo_4 logStepHi_4 (by decide) (by decide) (by decide) hrem logLoop_step_4
private def logStepLo_5 : ℕ := 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382760
private def logStepHi_5 : ℕ := 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382815
private theorem logLoop_step_5 : (2 * (logLoop 1 65 25).2.2.1, 2 * (logLoop 1 65 25).2.2.2 + 1) = (logStepLo_5, logStepHi_5) := by
  dsimp -iota only [logLoop, logStepLo_5, logStepHi_5, S]; decide +kernel
private theorem logStep_5_bounds : (logStepLo_5 : ℝ) ≤ (S : ℝ) * Real.log ((33 : ℝ) / ((2 : ℝ) ^ (5 : ℕ))) ∧ (S : ℝ) * Real.log ((33 : ℝ) / ((2 : ℝ) ^ (5 : ℕ))) ≤ (logStepHi_5 : ℝ) := by
  have hrem : S * 2 < (2 * 25 + 1) * (65 * 65 - 1) * 65 ^ (2 * 25 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 5 + 1 : ℕ) : ℝ) = (33 : ℝ) by norm_num] using logStep_of_loop 5 65 25 logStepLo_5 logStepHi_5 (by decide) (by decide) (by decide) hrem logLoop_step_5
private def logStepLo_6 : ℕ := 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857932
private def logStepHi_6 : ℕ := 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857983
private theorem logLoop_step_6 : (2 * (logLoop 1 129 21).2.2.1, 2 * (logLoop 1 129 21).2.2.2 + 1) = (logStepLo_6, logStepHi_6) := by
  dsimp -iota only [logLoop, logStepLo_6, logStepHi_6, S]; decide +kernel
private theorem logStep_6_bounds : (logStepLo_6 : ℝ) ≤ (S : ℝ) * Real.log ((65 : ℝ) / ((2 : ℝ) ^ (6 : ℕ))) ∧ (S : ℝ) * Real.log ((65 : ℝ) / ((2 : ℝ) ^ (6 : ℕ))) ≤ (logStepHi_6 : ℝ) := by
  have hrem : S * 2 < (2 * 21 + 1) * (129 * 129 - 1) * 129 ^ (2 * 21 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 6 + 1 : ℕ) : ℝ) = (65 : ℝ) by norm_num] using logStep_of_loop 6 129 21 logStepLo_6 logStepHi_6 (by decide) (by decide) (by decide) hrem logLoop_step_6
private def logStepLo_7 : ℕ := 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446376
private def logStepHi_7 : ℕ := 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446419
private theorem logLoop_step_7 : (2 * (logLoop 1 257 19).2.2.1, 2 * (logLoop 1 257 19).2.2.2 + 1) = (logStepLo_7, logStepHi_7) := by
  dsimp -iota only [logLoop, logStepLo_7, logStepHi_7, S]; decide +kernel
private theorem logStep_7_bounds : (logStepLo_7 : ℝ) ≤ (S : ℝ) * Real.log ((129 : ℝ) / ((2 : ℝ) ^ (7 : ℕ))) ∧ (S : ℝ) * Real.log ((129 : ℝ) / ((2 : ℝ) ^ (7 : ℕ))) ≤ (logStepHi_7 : ℝ) := by
  have hrem : S * 2 < (2 * 19 + 1) * (257 * 257 - 1) * 257 ^ (2 * 19 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 7 + 1 : ℕ) : ℝ) = (129 : ℝ) by norm_num] using logStep_of_loop 7 257 19 logStepLo_7 logStepHi_7 (by decide) (by decide) (by decide) hrem logLoop_step_7
private def logStepLo_8 : ℕ := 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992382
private def logStepHi_8 : ℕ := 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992423
private theorem logLoop_step_8 : (2 * (logLoop 1 513 17).2.2.1, 2 * (logLoop 1 513 17).2.2.2 + 1) = (logStepLo_8, logStepHi_8) := by
  dsimp -iota only [logLoop, logStepLo_8, logStepHi_8, S]; decide +kernel
private theorem logStep_8_bounds : (logStepLo_8 : ℝ) ≤ (S : ℝ) * Real.log ((257 : ℝ) / ((2 : ℝ) ^ (8 : ℕ))) ∧ (S : ℝ) * Real.log ((257 : ℝ) / ((2 : ℝ) ^ (8 : ℕ))) ≤ (logStepHi_8 : ℝ) := by
  have hrem : S * 2 < (2 * 17 + 1) * (513 * 513 - 1) * 513 ^ (2 * 17 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 8 + 1 : ℕ) : ℝ) = (257 : ℝ) by norm_num] using logStep_of_loop 8 513 17 logStepLo_8 logStepHi_8 (by decide) (by decide) (by decide) hrem logLoop_step_8
private def logStepLo_9 : ℕ := 195122013126174943967404953184153850034972552507988665592315188123298399277174888223570512
private def logStepHi_9 : ℕ := 195122013126174943967404953184153850034972552507988665592315188123298399277174888223570549
private theorem logLoop_step_9 : (2 * (logLoop 1 1025 15).2.2.1, 2 * (logLoop 1 1025 15).2.2.2 + 1) = (logStepLo_9, logStepHi_9) := by
  dsimp -iota only [logLoop, logStepLo_9, logStepHi_9, S]; decide +kernel
private theorem logStep_9_bounds : (logStepLo_9 : ℝ) ≤ (S : ℝ) * Real.log ((513 : ℝ) / ((2 : ℝ) ^ (9 : ℕ))) ∧ (S : ℝ) * Real.log ((513 : ℝ) / ((2 : ℝ) ^ (9 : ℕ))) ≤ (logStepHi_9 : ℝ) := by
  have hrem : S * 2 < (2 * 15 + 1) * (1025 * 1025 - 1) * 1025 ^ (2 * 15 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 9 + 1 : ℕ) : ℝ) = (513 : ℝ) by norm_num] using logStep_of_loop 9 1025 15 logStepLo_9 logStepHi_9 (by decide) (by decide) (by decide) hrem logLoop_step_9
private def logStepLo_10 : ℕ := 97608597305545889596082490801718667261183433378453623775859827440037212402587916395162748
private def logStepHi_10 : ℕ := 97608597305545889596082490801718667261183433378453623775859827440037212402587916395162781
private theorem logLoop_step_10 : (2 * (logLoop 1 2049 14).2.2.1, 2 * (logLoop 1 2049 14).2.2.2 + 1) = (logStepLo_10, logStepHi_10) := by
  dsimp -iota only [logLoop, logStepLo_10, logStepHi_10, S]; decide +kernel
private theorem logStep_10_bounds : (logStepLo_10 : ℝ) ≤ (S : ℝ) * Real.log ((1025 : ℝ) / ((2 : ℝ) ^ (10 : ℕ))) ∧ (S : ℝ) * Real.log ((1025 : ℝ) / ((2 : ℝ) ^ (10 : ℕ))) ≤ (logStepHi_10 : ℝ) := by
  have hrem : S * 2 < (2 * 14 + 1) * (2049 * 2049 - 1) * 2049 ^ (2 * 14 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 10 + 1 : ℕ) : ℝ) = (1025 : ℝ) by norm_num] using logStep_of_loop 10 2049 14 logStepLo_10 logStepHi_10 (by decide) (by decide) (by decide) hrem logLoop_step_10
private def logStepLo_11 : ℕ := 48816207950135118853704969264540985031767942700117500541424194776073315226322385415994888
private def logStepHi_11 : ℕ := 48816207950135118853704969264540985031767942700117500541424194776073315226322385415994921
private theorem logLoop_step_11 : (2 * (logLoop 1 4097 13).2.2.1, 2 * (logLoop 1 4097 13).2.2.2 + 1) = (logStepLo_11, logStepHi_11) := by
  dsimp -iota only [logLoop, logStepLo_11, logStepHi_11, S]; decide +kernel
private theorem logStep_11_bounds : (logStepLo_11 : ℝ) ≤ (S : ℝ) * Real.log ((2049 : ℝ) / ((2 : ℝ) ^ (11 : ℕ))) ∧ (S : ℝ) * Real.log ((2049 : ℝ) / ((2 : ℝ) ^ (11 : ℕ))) ≤ (logStepHi_11 : ℝ) := by
  have hrem : S * 2 < (2 * 13 + 1) * (4097 * 4097 - 1) * 4097 ^ (2 * 13 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 11 + 1 : ℕ) : ℝ) = (2049 : ℝ) by norm_num] using logStep_of_loop 11 4097 13 logStepLo_11 logStepHi_11 (by decide) (by decide) (by decide) hrem logLoop_step_11
private def logStepLo_12 : ℕ := 24411082752736270916047908582345369946116427892957552047988517326562406940414034765873848
private def logStepHi_12 : ℕ := 24411082752736270916047908582345369946116427892957552047988517326562406940414034765873879
private theorem logLoop_step_12 : (2 * (logLoop 1 8193 12).2.2.1, 2 * (logLoop 1 8193 12).2.2.2 + 1) = (logStepLo_12, logStepHi_12) := by
  dsimp -iota only [logLoop, logStepLo_12, logStepHi_12, S]; decide +kernel
private theorem logStep_12_bounds : (logStepLo_12 : ℝ) ≤ (S : ℝ) * Real.log ((4097 : ℝ) / ((2 : ℝ) ^ (12 : ℕ))) ∧ (S : ℝ) * Real.log ((4097 : ℝ) / ((2 : ℝ) ^ (12 : ℕ))) ≤ (logStepHi_12 : ℝ) := by
  have hrem : S * 2 < (2 * 12 + 1) * (8193 * 8193 - 1) * 8193 ^ (2 * 12 - 1) := by dsimp only [S]; decide +kernel
  simpa only [show ((2 ^ 12 + 1 : ℕ) : ℝ) = (4097 : ℝ) by norm_num] using logStep_of_loop 12 8193 12 logStepLo_12 logStepHi_12 (by decide) (by decide) (by decide) hrem logLoop_step_12

private def logStepTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 1, logStepLo_1, logStepHi_1),
  (5, 2, logStepLo_2, logStepHi_2),
  (9, 3, logStepLo_3, logStepHi_3),
  (17, 4, logStepLo_4, logStepHi_4),
  (33, 5, logStepLo_5, logStepHi_5),
  (65, 6, logStepLo_6, logStepHi_6),
  (129, 7, logStepLo_7, logStepHi_7),
  (257, 8, logStepLo_8, logStepHi_8),
  (513, 9, logStepLo_9, logStepHi_9),
  (1025, 10, logStepLo_10, logStepHi_10),
  (2049, 11, logStepLo_11, logStepHi_11),
  (4097, 12, logStepLo_12, logStepHi_12)
]

private def maskInfoAux (a b lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ × ℕ
  | [], _ => (a, b, lo, hi)
  | entry :: rest, mask =>
    if mask % 2 = 1 then
      maskInfoAux (a * entry.1) (b + entry.2.1) (lo + entry.2.2.1) (hi + entry.2.2.2) rest (mask / 2)
    else
      maskInfoAux a b lo hi rest (mask / 2)

private def maskInfo (mask : ℕ) : ℕ × ℕ × ℕ × ℕ := maskInfoAux 1 0 0 0 logStepTable mask

private lemma maskInfoAux_spec (tbl : List (ℕ × ℕ × ℕ × ℕ))
    (htbl : ∀ e ∈ tbl, 0 < e.1 ∧
      (e.2.2.1 : ℝ) ≤ (S : ℝ) * Real.log ((e.1 : ℝ) / (2 : ℝ) ^ e.2.1) ∧
      (S : ℝ) * Real.log ((e.1 : ℝ) / (2 : ℝ) ^ e.2.1) ≤ (e.2.2.2 : ℝ))
    (a b lo hi mask : ℕ)
    (ha : 0 < a)
    (hlo : (lo : ℝ) ≤ (S : ℝ) * Real.log ((a : ℝ) / (2 : ℝ) ^ b))
    (hhi : (S : ℝ) * Real.log ((a : ℝ) / (2 : ℝ) ^ b) ≤ (hi : ℝ)) :
    0 < (maskInfoAux a b lo hi tbl mask).1 ∧
    ((maskInfoAux a b lo hi tbl mask).2.2.1 : ℝ) ≤ (S : ℝ) * Real.log (((maskInfoAux a b lo hi tbl mask).1 : ℝ) / (2 : ℝ) ^ (maskInfoAux a b lo hi tbl mask).2.1) ∧
    (S : ℝ) * Real.log (((maskInfoAux a b lo hi tbl mask).1 : ℝ) / (2 : ℝ) ^ (maskInfoAux a b lo hi tbl mask).2.1) ≤ ((maskInfoAux a b lo hi tbl mask).2.2.2 : ℝ) := by
  induction tbl generalizing a b lo hi mask with
  | nil => exact ⟨ha, hlo, hhi⟩
  | cons e rest ih =>
    have he := htbl e (List.mem_cons.mpr (Or.inl rfl))
    have hrest := fun x hx => htbl x (List.mem_cons.mpr (Or.inr hx))
    unfold maskInfoAux
    split_ifs with h
    · obtain ⟨he_pos, hlo_e, hhi_e⟩ := he
      have hmul : ((a * e.1 : ℕ) : ℝ) / (2 : ℝ) ^ (b + e.2.1) =
          ((a : ℝ) / (2 : ℝ) ^ b) * ((e.1 : ℝ) / (2 : ℝ) ^ e.2.1) := by
        rw [Nat.cast_mul, pow_add]; ring
      have hlog : (S : ℝ) * Real.log (((a * e.1 : ℕ) : ℝ) / (2 : ℝ) ^ (b + e.2.1)) =
          (S : ℝ) * Real.log ((a : ℝ) / (2 : ℝ) ^ b) + (S : ℝ) * Real.log ((e.1 : ℝ) / (2 : ℝ) ^ e.2.1) := by
        rw [hmul, Real.log_mul (by positivity) (by positivity), mul_add]
      exact ih hrest (a * e.1) (b + e.2.1) (lo + e.2.2.1) (hi + e.2.2.2) (mask / 2)
        (Nat.mul_pos ha he_pos)
        (by rw [hlog, Nat.cast_add]; linarith only [hlo, hlo_e])
        (by rw [hlog, Nat.cast_add]; linarith only [hhi, hhi_e])
    · exact ih hrest a b lo hi (mask / 2) ha hlo hhi

private lemma maskInfo_spec (mask : ℕ) :
    0 < (maskInfo mask).1 ∧
    ((maskInfo mask).2.2.1 : ℝ) ≤ (S : ℝ) * Real.log (((maskInfo mask).1 : ℝ) / (2 : ℝ) ^ (maskInfo mask).2.1) ∧
    (S : ℝ) * Real.log (((maskInfo mask).1 : ℝ) / (2 : ℝ) ^ (maskInfo mask).2.1) ≤ ((maskInfo mask).2.2.2 : ℝ) := by
  apply maskInfoAux_spec logStepTable _ 1 0 0 0 mask (by decide) (by simp) (by simp)
  intro e he
  simp only [logStepTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, logStep_1_bounds⟩
  · exact ⟨by decide, logStep_2_bounds⟩
  · exact ⟨by decide, logStep_3_bounds⟩
  · exact ⟨by decide, logStep_4_bounds⟩
  · exact ⟨by decide, logStep_5_bounds⟩
  · exact ⟨by decide, logStep_6_bounds⟩
  · exact ⟨by decide, logStep_7_bounds⟩
  · exact ⟨by decide, logStep_8_bounds⟩
  · exact ⟨by decide, logStep_9_bounds⟩
  · exact ⟨by decide, logStep_10_bounds⟩
  · exact ⟨by decide, logStep_11_bounds⟩
  · exact ⟨by decide, logStep_12_bounds⟩

private def evalLogNatOk (u e mask : ℕ) : Bool :=
  match maskInfo mask with
  | (A, B, _, _) =>
    let lhs := u * 2 ^ B
    let rhs := A * 2 ^ e
    let p := if lhs ≥ rhs then lhs - rhs else rhs - lhs
    let q := lhs + rhs
    decide (0 < u ∧ 8000 * p ≤ q)

private def evalLogNat (u e mask : ℕ) : ℤ × ℤ :=
  match maskInfo mask with
  | (A, B, mlo0, mhi0) =>
    let lhs := u * 2 ^ B
    let rhs := A * 2 ^ e
    let mlo : ℤ := (e : ℤ) * (log2Lo : ℤ) + (mlo0 : ℤ)
    let mhi : ℤ := (e : ℤ) * (log2Hi : ℤ) + (mhi0 : ℤ)
    if lhs ≥ rhs then
      match logLoop (lhs - rhs) (lhs + rhs) 12 with
      | (_, _, sl, sh) => (mlo + (2 * sl : ℕ), mhi + (2 * sh + 1 : ℕ))
    else
      match logLoop (rhs - lhs) (lhs + rhs) 12 with
      | (_, _, sl, sh) => (mlo - (2 * sh + 1 : ℕ), mhi - (2 * sl : ℕ))

private lemma evalLogNat_spec (u e mask : ℕ) (hok : evalLogNatOk u e mask = true) :
    ((evalLogNat u e mask).1 : ℝ) ≤ (S : ℝ) * Real.log (u : ℝ) ∧
    (S : ℝ) * Real.log (u : ℝ) ≤ ((evalLogNat u e mask).2 : ℝ) := by
  obtain ⟨hApos, hmlo, hmhi⟩ := maskInfo_spec mask
  rcases hmi : maskInfo mask with ⟨A, B, mlo0, mhi0⟩
  rw [hmi] at hApos hmlo hmhi
  dsimp only at hApos hmlo hmhi
  unfold evalLogNatOk at hok
  rw [hmi] at hok
  dsimp only at hok
  obtain ⟨hu, hR⟩ := of_decide_eq_true hok
  set lhs := u * 2 ^ B
  set rhs := A * 2 ^ e
  have hlhs_pos : 0 < lhs := Nat.mul_pos hu (by positivity)
  have hrhs_pos : 0 < rhs := Nat.mul_pos hApos (by positivity)
  have hq_pos : 0 < lhs + rhs := by omega
  obtain ⟨h2lo, h2hi⟩ := log2_bounds
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  have hbase : (u : ℝ) = (2 : ℝ) ^ e * ((A : ℝ) / (2 : ℝ) ^ B) * ((lhs : ℝ) / (rhs : ℝ)) := by
    dsimp only [lhs, rhs]
    push_cast
    field_simp [hAR.ne']
  have hlog_base : Real.log (u : ℝ) = (e : ℝ) * Real.log 2 + Real.log ((A : ℝ) / (2 : ℝ) ^ B) +
      Real.log ((lhs : ℝ) / (rhs : ℝ)) := by
    conv_lhs => rw [hbase]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hmul2_lo : (e : ℝ) * (log2Lo : ℝ) ≤ (S : ℝ) * ((e : ℝ) * Real.log 2) := by
    have h := mul_le_mul_of_nonneg_left h2lo he_nn
    linarith only [h, show (S : ℝ) * ((e : ℝ) * Real.log 2) = (e : ℝ) * ((S : ℝ) * Real.log 2) by ring]
  have hmul2_hi : (S : ℝ) * ((e : ℝ) * Real.log 2) ≤ (e : ℝ) * (log2Hi : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h2hi he_nn
    linarith only [h, show (S : ℝ) * ((e : ℝ) * Real.log 2) = (e : ℝ) * ((S : ℝ) * Real.log 2) by ring]
  unfold evalLogNat
  rw [hmi]
  dsimp only
  by_cases hge : lhs ≥ rhs
  · rw [if_pos hge] at hR ⊢
    have hp_lt : lhs - rhs < lhs + rhs := by omega
    have hrem := log_rem_of_R (lhs - rhs) (lhs + rhs) hq_pos hR
    have hlb := log_div_nat_bounds (lhs - rhs) (lhs + rhs) 12 hq_pos hp_lt (by decide) hrem
    dsimp only at hlb
    have hrat : (1 + ((lhs - rhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) /
        (1 - ((lhs - rhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) = (lhs : ℝ) / (rhs : ℝ) := by
      have hsub : ((lhs - rhs : ℕ) : ℝ) = (lhs : ℝ) - (rhs : ℝ) := Nat.cast_sub hge
      have hadd : ((lhs + rhs : ℕ) : ℝ) = (lhs : ℝ) + (rhs : ℝ) := Nat.cast_add lhs rhs
      rw [hsub, hadd]
      have h1 : (lhs : ℝ) + (rhs : ℝ) ≠ 0 := by positivity
      have hnum : (1 : ℝ) + ((lhs : ℝ) - (rhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (lhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      have hden : (1 : ℝ) - ((lhs : ℝ) - (rhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (rhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hrat] at hlb
    rcases hll : logLoop (lhs - rhs) (lhs + rhs) 12 with ⟨_, _, sl, sh⟩
    rw [hll] at hlb
    dsimp only at hlb ⊢
    rw [hlog_base, mul_add, mul_add]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    constructor <;> linarith only [hmul2_lo, hmul2_hi, hmlo, hmhi, hlb.1, hlb.2]
  · rw [if_neg hge] at hR ⊢
    have hlt : lhs ≤ rhs := by omega
    have hp_lt : rhs - lhs < lhs + rhs := by omega
    have hrem := log_rem_of_R (rhs - lhs) (lhs + rhs) hq_pos hR
    have hlb := log_div_nat_bounds (rhs - lhs) (lhs + rhs) 12 hq_pos hp_lt (by decide) hrem
    dsimp only at hlb
    have hrat : (1 + ((rhs - lhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) /
        (1 - ((rhs - lhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) = (rhs : ℝ) / (lhs : ℝ) := by
      have hsub : ((rhs - lhs : ℕ) : ℝ) = (rhs : ℝ) - (lhs : ℝ) := Nat.cast_sub hlt
      have hadd : ((lhs + rhs : ℕ) : ℝ) = (lhs : ℝ) + (rhs : ℝ) := Nat.cast_add lhs rhs
      rw [hsub, hadd]
      have h1 : (lhs : ℝ) + (rhs : ℝ) ≠ 0 := by positivity
      have hnum : (1 : ℝ) + ((rhs : ℝ) - (lhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (rhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      have hden : (1 : ℝ) - ((rhs : ℝ) - (lhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (lhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hrat] at hlb
    have hinv : Real.log ((lhs : ℝ) / (rhs : ℝ)) = -Real.log ((rhs : ℝ) / (lhs : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rcases hll : logLoop (rhs - lhs) (lhs + rhs) 12 with ⟨_, _, sl, sh⟩
    rw [hll] at hlb
    dsimp only at hlb ⊢
    rw [hlog_base, hinv, mul_add, mul_add, mul_neg]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    constructor <;> linarith only [hmul2_lo, hmul2_hi, hmlo, hmhi, hlb.1, hlb.2]

private def log1000Lo : ℤ := 690775527898213705205397436405309262280330446588631892809998370290271782903205744070799160472
private def log1000Hi : ℤ := 690775527898213705205397436405309262280330446588631892809998370290271782903205744070799162678

private theorem log1000_eval :
    evalLogNatOk 1000 9 2387 = true ∧ evalLogNat 1000 9 2387 = (log1000Lo, log1000Hi) := by
  dsimp -iota only [evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3, logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6, logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9, logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12, logLoop, log1000Lo, log1000Hi, S]
  decide +kernel

private theorem log1000_bounds :
    (log1000Lo : ℝ) ≤ (S : ℝ) * Real.log (1000 : ℝ) ∧
    (S : ℝ) * Real.log (1000 : ℝ) ≤ (log1000Hi : ℝ) := by
  have h := evalLogNat_spec 1000 9 2387 log1000_eval.1
  rw [log1000_eval.2] at h
  exact h

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let k := row.1
  let n0 := row.2.1
  let fl := row.2.2.1
  let fu := row.2.2.2.1
  let e := row.2.2.2.2.1
  let mask := row.2.2.2.2.2
  let uL := 1000 * n0 + fl
  let uU := 1000 * n0 + fu
  if evalLogNatOk uL e mask && evalLogNatOk uU e mask then
    let bL := evalLogNat uL e mask
    let bU := evalLogNat uU e mask
    decide (1000 ≤ n0 ∧ 0 < fl ∧ fu < 1000 ∧ (fu < 490 ∨ 510 < fl) ∧
      bL.2 - log1000Lo < (10000 : ℤ) * (k : ℤ) * (piLo : ℤ) - (1000000000 : ℤ) * (cHi : ℤ) ∧
      (10000 : ℤ) * (k : ℤ) * (piHi : ℤ) - (1000000000 : ℤ) * (cLo : ℤ) < bU.1 - log1000Hi)
  else false

private lemma checkRow_sound (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hok : checkRow row = true) :
    let k := row.1
    let n0 := row.2.1
    let fl := row.2.2.1
    let fu := row.2.2.2.1
    1000 ≤ n0 ∧ 0 < fl ∧ fu < 1000 ∧ (fu < 490 ∨ 510 < fl) ∧
    Real.log ((n0 : ℝ) + (fl : ℝ) / 1000) <
      (k : ℝ) * (piLo : ℝ) / 10 ^ 88 - (cHi : ℝ) / 10 ^ 83 ∧
    (k : ℝ) * (piHi : ℝ) / 10 ^ 88 - (cLo : ℝ) / 10 ^ 83 <
      Real.log ((n0 : ℝ) + (fu : ℝ) / 1000) := by
  rcases row with ⟨k, n0, fl, fu, e, mask⟩
  dsimp only [checkRow] at hok ⊢
  split_ifs at hok with hcond
  · simp only [Bool.and_eq_true] at hcond
    obtain ⟨hokL, hokU⟩ := hcond
    have hL := evalLogNat_spec (1000 * n0 + fl) e mask hokL
    have hU := evalLogNat_spec (1000 * n0 + fu) e mask hokU
    rcases hBL : evalLogNat (1000 * n0 + fl) e mask with ⟨l1, l2⟩
    rcases hBU : evalLogNat (1000 * n0 + fu) e mask with ⟨u1, u2⟩
    rw [hBL] at hok hL
    rw [hBU] at hok hU
    dsimp only at hok hL hU
    obtain ⟨hn0, hfl, hfu, hgap, hltL, hltU⟩ := of_decide_eq_true hok
    obtain ⟨h1000_lo, h1000_hi⟩ := log1000_bounds
    have hSpos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
    have hlogL : Real.log ((n0 : ℝ) + (fl : ℝ) / 1000) =
        Real.log ((1000 * n0 + fl : ℕ) : ℝ) - Real.log (1000 : ℝ) := by
      have harg : (n0 : ℝ) + (fl : ℝ) / 1000 = ((1000 * n0 + fl : ℕ) : ℝ) / (1000 : ℝ) := by
        push_cast; ring
      rw [harg, Real.log_div (by exact_mod_cast (show 0 < 1000 * n0 + fl by omega) |> ne_of_gt) (by norm_num)]
    have hlogU : Real.log ((n0 : ℝ) + (fu : ℝ) / 1000) =
        Real.log ((1000 * n0 + fu : ℕ) : ℝ) - Real.log (1000 : ℝ) := by
      have harg : (n0 : ℝ) + (fu : ℝ) / 1000 = ((1000 * n0 + fu : ℕ) : ℝ) / (1000 : ℝ) := by
        push_cast; ring
      rw [harg, Real.log_div (by exact_mod_cast (show 0 < 1000 * n0 + fu by omega) |> ne_of_gt) (by norm_num)]
    have hS88 : (S : ℝ) / 10 ^ 88 = (10000 : ℝ) := by
      have h1 : (S : ℝ) = (10000 : ℝ) * (10 : ℝ) ^ 88 := by
        have hn : S = 10000 * 10 ^ 88 := by unfold S; decide
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) hn
      rw [h1, mul_div_cancel_right₀ _ (by positivity)]
    have hS83 : (S : ℝ) / 10 ^ 83 = (1000000000 : ℝ) := by
      have h1 : (S : ℝ) = (1000000000 : ℝ) * (10 : ℝ) ^ 83 := by
        have hn : S = 1000000000 * 10 ^ 83 := by unfold S; decide
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) hn
      rw [h1, mul_div_cancel_right₀ _ (by positivity)]
    have hltL_R : (l2 : ℝ) - (log1000Lo : ℝ) <
        (10000 : ℝ) * (k : ℝ) * (piLo : ℝ) - (1000000000 : ℝ) * (cHi : ℝ) := by
      have h := Int.cast_lt (R := ℝ).mpr hltL
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
    have hltU_R : (10000 : ℝ) * (k : ℝ) * (piHi : ℝ) - (1000000000 : ℝ) * (cLo : ℝ) <
        (u1 : ℝ) - (log1000Hi : ℝ) := by
      have h := Int.cast_lt (R := ℝ).mpr hltU
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
    refine ⟨hn0, hfl, hfu, hgap, ?_, ?_⟩
    · refine lt_of_mul_lt_mul_left ?_ hSpos.le
      have hrhs : (S : ℝ) * ((k : ℝ) * (piLo : ℝ) / 10 ^ 88 - (cHi : ℝ) / 10 ^ 83) =
          (10000 : ℝ) * (k : ℝ) * (piLo : ℝ) - (1000000000 : ℝ) * (cHi : ℝ) := by
        rw [mul_sub, show (S : ℝ) * ((k : ℝ) * (piLo : ℝ) / 10 ^ 88) = ((S : ℝ) / 10 ^ 88) * (k : ℝ) * (piLo : ℝ) by ring,
          show (S : ℝ) * ((cHi : ℝ) / 10 ^ 83) = ((S : ℝ) / 10 ^ 83) * (cHi : ℝ) by ring, hS88, hS83]
      rw [hrhs, hlogL, mul_sub]
      linarith only [hL.2, h1000_lo, hltL_R]
    · refine lt_of_mul_lt_mul_left ?_ hSpos.le
      have hlhs : (S : ℝ) * ((k : ℝ) * (piHi : ℝ) / 10 ^ 88 - (cLo : ℝ) / 10 ^ 83) =
          (10000 : ℝ) * (k : ℝ) * (piHi : ℝ) - (1000000000 : ℝ) * (cLo : ℝ) := by
        rw [mul_sub, show (S : ℝ) * ((k : ℝ) * (piHi : ℝ) / 10 ^ 88) = ((S : ℝ) / 10 ^ 88) * (k : ℝ) * (piHi : ℝ) by ring,
          show (S : ℝ) * ((cLo : ℝ) / 10 ^ 83) = ((S : ℝ) / 10 ^ 83) * (cLo : ℝ) by ring, hS88, hS83]
      rw [hlhs, hlogU, mul_sub]
      linarith only [hU.1, h1000_hi, hltU_R]

private def certRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (29, 2728434514670008403420969168485817598586, 267, 278, 140, 1235),
  (30, 63137864472644943823865524593840637181990, 438, 449, 145, 3462),
  (31, 1461053915251550797968434682107795736938101, 750, 761, 150, 96),
  (32, 33809799572754868008976541824312707081804327, 948, 959, 154, 2742),
  (33, 782382179888992250974416346328542575757944659, 627, 638, 159, 3976),
  (34, 18104865546174987743451021349737741531454029073, 287, 298, 163, 529),
  (35, 418959128761830755230593930918734638606719138264, 389, 400, 168, 2488),
  (36, 9695004424374518104106956562309874098101314208995, 404, 415, 172, 1065),
  (37, 224349117457885828758579882694742381596977990220936, 921, 932, 177, 1620),
  (38, 5191593969528229481548487900637780287379937276848877, 643, 654, 181, 3845),
  (39, 120137080323043180750457658011634704818438097089872254, 325, 336, 186, 620),
  (40, 2780055249555056615744493002961925728371599123159509598, 457, 468, 190, 2357),
  (41, 64332404032098030796494140474480855994120451681669587692, 176, 187, 195, 2658),
  (42, 1488696388034550241280395947227396312636212402637531036057, 356, 367, 199, 285),
  (43, 34449465539036224683967246856722986320942579167912836857854, 178, 189, 204, 586),
  (44, 797184493402358873683880581042750933157550347797954017095781, 567, 578, 208, 2323),
  (45, 18447401333441839767232695669932052264108019175547017146511626, 942, 953, 213, 1978),
  (46, 426885644130700044797522880255764100896100660050931150451703129, 39, 50, 218, 1728),
  (47, 9878429480174523323109858864657427914739692625194159054609821293, 712, 723, 222, 3414),
  (48, 228593700295304135856380962643023440714005904780914625762704974096, 620, 631, 227, 240),
  (49, 5289816556323296626355936363223888671525705711663845776656767648145, 779, 790, 231, 2465),
  (50, 122410019013664313339800588570420008504537909425476925872954836644325, 444, 455, 236, 3928),
  (51, 2832652625167872016831719539304281475924223698125822910574882468891293, 577, 588, 240, 393),
  (52, 65549543734445032137807206325736379894486169397213788571467183392655329, 407, 418, 245, 3556),
  (53, 1516861843777714647572294671241724671983473825430802056831409735622956524, 13, 24, 249, 1209),
  (54, 35101233693250939811703724413083458998068067106374657696909418683399569489, 982, 993, 254, 1484),
  (55, 812266859926875474507771808959105676106337871360724858495286183557818778265, 742, 753, 258, 3989),
  (56, 18796417741360597740045402244804919638148810060682357420886958619943751434333, 625, 636, 263, 3522)
]

private theorem certRows_ok : certRows.all checkRow = true := by
  dsimp -iota only [certRows, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, log1000Lo, log1000Hi, piLo, piHi, cLo, cHi, logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3, logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6, logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9, logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12, logLoop, S]
  decide +kernel

private theorem certRows_covers : ∀ k ∈ List.range' 29 28, ∃ r ∈ certRows, r.1 = k := by
  decide

theorem log_brackets : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro k hk1 hk2
  have hmem : k ∈ List.range' 29 28 := by
    rw [List.mem_range']; exact ⟨k - 29, by omega, by omega⟩
  obtain ⟨r, hr_mem, hr_k⟩ := certRows_covers k hmem
  have hok : checkRow r = true := List.all_eq_true.mp certRows_ok r hr_mem
  have hs := checkRow_sound r hok
  dsimp only at hs
  rw [hr_k] at hs
  refine ⟨r.2.1, r.2.2.1, r.2.2.2.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, ?_⟩
  · simpa only [piLo, cHi, Nat.cast_ofNat] using hs.2.2.2.2.1
  · simpa only [piHi, cLo, Nat.cast_ofNat] using hs.2.2.2.2.2

end OMA.P_R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 :=
  OMA.P_R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3.log_brackets

