import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The fixed-point certificate uses the arctangent and logarithm bounds from the R2 branch. -/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H3

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

private def S : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 105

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

private def piLo : ℕ := 0xc3784ea2d97e87700688f53ab4035d014b50ba58f4f7a8f174197ca7c9460c4659c334470f349313facbff84b843d3b5a65e3a0099621cefdd6de919b3437e5e13bbe1114e095c67126a88b2b776c1d785b38a70b1c4119e7baf6e41d0be2821c2c0818c986e2521de91c80f5eec8876e409634dfc7f94318a02edc1c6bee7d4871f414acef155dc111fb61544ca39a2e72be0f14180f028b7e43f1d63b02835b8d876573707b6dd0fff7bedb23e0a2e9b5bc2f59bcf7113a0287116f6e166dfd57b728691ce8e1e680f07d318d3d21a28fca68dddcf1c96f68a7448050e56d90069ec7323502dc1f7c90a570eb7daeb344191d78fb5eff15c3c5fefac2167738a361dbe0b3acd15e1c589c63901267f452375aab40912b1d3de5ec5bdb28bce5741413518
private def piHi : ℕ := piLo + 8900
private def cLo : ℕ := 0x12c49ff98094ad6cca2409a6e7c18b89fa7872453a5c36e11571d36e70cc186ef1cb137c921594c7e168b4221275d24b604e286793a7a1f8768719d82ecc7881ab08e2eee671184bfa80a9db5ce2babcf3dca9cadbd17c42d24f7ddd6b9e467fccda5243d97fdd0da7fa9e9f0b8e4d46ec3eace453a6dcfe2ebdc0bdbcd2cce0f219d64df074e779aa2ce85dd9fa1f68beb8e4742153ca57383ba1821aea0bdb7df97478849bc095ed8861aad89068ccf35315a8d3b6fcc24d52aef6e73f4c26d388f1752c86a76bccbe047f2be63b32feebd6850b287a09e3668dbdcf12072b53e63ba5bbcc8249b252254cf0cb4135ad8a801549d5edd4636606a83e542471b67f073c45898d114b7ca914a592c0c684cc208857eadec22b0e498f17d89bf042579c2308
private def cHi : ℕ := cLo + 696630
-- Section 4: Pure-integer 16-bit binary-step logarithmic series at scale 10^705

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


private lemma log_rem_of_R (p q : ℕ) (hq : 0 < q) (hR : 250000 * p ≤ q) :
    S * 2 * p ^ 133 < 133 * (q * q - p * p) * q ^ 131 := by
  have hbase : S * 2 < 133 * (250000 * 250000 - 1) * 250000 ^ 131 := by
    dsimp only [S]; decide +kernel
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : 0 ^ 133 = 0 := zero_pow (by decide)
    rw [h0, mul_zero]
    have hq2 : 0 < q * q - 0 * 0 := by simpa using Nat.mul_pos hq hq
    positivity
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpp : 250000 * 250000 * (p * p) ≤ q * q := by nlinarith
    have hsub : (250000 * 250000 - 1) * (p * p) ≤ q * q - p * p := by omega
    have hpow : 250000 ^ 131 * p ^ 131 ≤ q ^ 131 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hR 131
    have hmul1 : 133 * ((250000 * 250000 - 1) * (p * p)) *
        (250000 ^ 131 * p ^ 131) ≤
        133 * (q * q - p * p) * q ^ 131 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub) hpow
    have hrearr : 133 * ((250000 * 250000 - 1) * (p * p)) *
        (250000 ^ 131 * p ^ 131) =
        (133 * (250000 * 250000 - 1) * 250000 ^ 131) * p ^ 133 := by
      have hp2 : p * p * p ^ 131 = p ^ 133 := by
        rw [show p * p = p ^ 2 by ring, ← pow_add]
      calc _ = (133 * (250000 * 250000 - 1) * 250000 ^ 131) * (p * p * p ^ 131) := by ring
        _ = _ := by rw [hp2]
    rw [hrearr] at hmul1
    have hstrict := Nat.mul_lt_mul_of_pos_right hbase (pow_pos hp_pos 133)
    exact lt_of_lt_of_le hstrict hmul1

private def log2Lo : ℕ := 0x2b20ac572663539ab444c2b58407e8a7028ada1414cb9a17df80401b383c275841216720647bf352b4ff9240889bf9edcffc03f6c9b33bdb90d768abf9f37753bebab314a1045d763457e4af6af4d9698b1ddd6278ccb8bdffc542a291efc38a798b2a61581a8e80180cdedb3323900ee6683d159e89d816be3faff1f2e6c48dda8c8d1af71491e786fc98aa1d0adff9f99890dd2b3afa8e99be32e34c7f227ff5a1ae4c83d98429e35e922593b3407e27d0faa3cf4bf7ed24efd12db2be6f40b6dcc36bd0adbdee72b6783eb0f9571a88f5e3a49bd0fe5e34926de48f62a92db052ce89aa816c0e17d14ecfbcd916c7bbe7c25b5bb844304e02a8a7db8682f702c629735f952c787359a10bfb713d3773bca727c7ac3385a37837aa07f01fe3b4e5bae6da
private def log2Hi : ℕ := log2Lo + 1491

private theorem logLoop_log2 :
    (2 * (logLoop 1 3 741).2.2.1, 2 * (logLoop 1 3 741).2.2.2 + 1) = (log2Lo, log2Hi) := by
  dsimp -iota only [logLoop, log2Lo, log2Hi, S]; decide +kernel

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

private theorem log2_bounds :
    (log2Lo : ℝ) ≤ (S : ℝ) * Real.log 2 ∧ (S : ℝ) * Real.log 2 ≤ (log2Hi : ℝ) := by
  have hrem : S * 2 < (2 * 741 + 1) * (3 * 3 - 1) * 3 ^ (2 * 741 - 1) := by
    have hpow : (3 : ℕ) ^ (2 * 741 - 1) = 3 ^ 220 * 3 ^ 220 * 3 ^ 220 * 3 ^ 220 * 3 ^ 220 * 3 ^ 220 * 3 ^ 161 := by rw [← pow_add]; rw [← pow_add]; rw [← pow_add]; rw [← pow_add]; rw [← pow_add]; rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := log_div_one_bounds 3 741 (by decide) (by decide) hrem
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


private def logStepLo_1 : ℕ := 0x193a613b10e90098042f4f2e7426eb638d5b940c428e083474dcdb6f89605a516f7f7cec40bbbc02451a86fc114969ed9afe897f6c6c5be40a89a32677db5d4c6836c7bf184eb9e15214ecd9701134e8ae1dd60691c2b54d45d1f04fc784c9de4632cc84c85a71bd8a83cae500bf71fbaeef010cc111f1f70a06dceaa61d5ed598238e208580298398ec633d60d761902c30c4684b0691b11d826a4d3b05e3fa297ba5deaf0aef4e0e24551e084c3ace95c432d7e3af3a57e9c649b2a1d95e921a208aee5e2af8e89ec1e7bc9711ff5cc9f135307ce48ae05a78e5b7dbecf7f53c4ae6a3c74232898f4eca85cc4ebcaac9712acdde3067690329cda4b6070c9bbd024659de23f1adabad120634da0dfe277b2c6a20c4cf4bae995b42828ada8f7ac378c01a
private def logStepHi_1 : ℕ := logStepLo_1 + 1027
private theorem logLoop_step_1 : (2 * (logLoop 1 5 507).2.2.1, 2 * (logLoop 1 5 507).2.2.2 + 1) = (logStepLo_1, logStepHi_1) := by
  dsimp -iota only [logLoop, logStepLo_1, logStepHi_1, S]; decide +kernel
private theorem logStep_1_bounds : (logStepLo_1 : ℝ) ≤ (S : ℝ) * Real.log ((3 : ℝ) / ((2 : ℝ) ^ (1 : ℕ))) ∧ (S : ℝ) * Real.log ((3 : ℝ) / ((2 : ℝ) ^ (1 : ℕ))) ≤ (logStepHi_1 : ℝ) := by
  have hrem : S * 2 < (2 * 507 + 1) * (5 * 5 - 1) * 5 ^ (2 * 507 - 1) := by
    have hpow : (5 : ℕ) ^ (2 * 507 - 1) = 5 ^ 220 * 5 ^ 220 * 5 ^ 220 * 5 ^ 220 * 5 ^ 133 := by rw [← pow_add]; rw [← pow_add]; rw [← pow_add]; rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 1 5 507 logStepLo_1 logStepHi_1 (by decide) (by decide) (by decide) hrem logLoop_step_1
  simpa only [show 2 ^ 1 + 1 = 3 by decide, Nat.cast_ofNat] using h
private def logStepLo_2 : ℕ := 0xde24d8a4557feb6681070eb9428ecbbe292e66e26462279ad4eeaad2d68c0d9d24af86a42920be4b816bfb5fe8f56950845d5f73955d189a3c152d9ec804d9e42484497a5a77652645e38f5998b4e8fc730fef072f31cdc36476aca681e6aef45a2d3dd3290c353fe52247cab354d7bed82ee6a079c0d9465c672c63a4c808877c5bb034649c57c69d2a594300a9ce78629bc2f4fa22ba98c39093143ab717303e7f7e512853c3781c30d9642dc16ff0f23fb638b49b6e3041e6443f7a1981c30ac10c60ec57b9689b6ce4e9935e6008be14757764de9d9dfb50248e01213d9a3638993e102c8bdd4c3ba171b831a07b339c270a068e66ccf57af680fef837bb85ec8d18d3c6d1f00b2c77235f83cae55d9e8df7693b488a3de558341358647238a4c5e96
private def logStepHi_2 : ℕ := logStepLo_2 + 749
private theorem logLoop_step_2 : (2 * (logLoop 1 9 371).2.2.1, 2 * (logLoop 1 9 371).2.2.2 + 1) = (logStepLo_2, logStepHi_2) := by
  dsimp -iota only [logLoop, logStepLo_2, logStepHi_2, S]; decide +kernel
private theorem logStep_2_bounds : (logStepLo_2 : ℝ) ≤ (S : ℝ) * Real.log ((5 : ℝ) / ((2 : ℝ) ^ (2 : ℕ))) ∧ (S : ℝ) * Real.log ((5 : ℝ) / ((2 : ℝ) ^ (2 : ℕ))) ≤ (logStepHi_2 : ℝ) := by
  have hrem : S * 2 < (2 * 371 + 1) * (9 * 9 - 1) * 9 ^ (2 * 371 - 1) := by
    have hpow : (9 : ℕ) ^ (2 * 371 - 1) = 9 ^ 220 * 9 ^ 220 * 9 ^ 220 * 9 ^ 81 := by rw [← pow_add]; rw [← pow_add]; rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 2 9 371 logStepLo_2 logStepHi_2 (by decide) (by decide) (by decide) hrem logLoop_step_2
  simpa only [show 2 ^ 2 + 1 = 5 by decide, Nat.cast_ofNat] using h
private def logStepLo_3 : ℕ := 0x754161efb6ead955419dba76445ee20182c4e04705076510a3976c3da848d4a9ddd92b81cfb84b1d5357bb799f6d9ed66010f080f257bec843bdda0f5c3434511b2dc698f99164c6fd1f503752d9067d11dceaaaab8b1dc8bde9dfcfd19d03212da6ea8389a54fafcfab6eece5b53e87775c503e39a0bd755ce09e35953f91d55ba8f2613ebc11faadc2dd0a4a3e3265ec8f7f36ad228d3a146a1b7298ca5745d559d70da3c5a7238ea18167ce5351f03b76b0bf8127cc2ae9cc23790f44de37d645270eba833e2cacd573a7d2aa79f0aec86bc5df81762805f5d8b287746bcc842febde402f90506cc463bdbc4628dd6fa934060a88aa1b850f2a190879640773e63405cb2b6e2e40083006e42dec4db39b1ac79dd6b11b9ba7edafd25953b40a1369952
private def logStepHi_3 : ℕ := logStepLo_3 + 585
private theorem logLoop_step_3 : (2 * (logLoop 1 17 288).2.2.1, 2 * (logLoop 1 17 288).2.2.2 + 1) = (logStepLo_3, logStepHi_3) := by
  dsimp -iota only [logLoop, logStepLo_3, logStepHi_3, S]; decide +kernel
private theorem logStep_3_bounds : (logStepLo_3 : ℝ) ≤ (S : ℝ) * Real.log ((9 : ℝ) / ((2 : ℝ) ^ (3 : ℕ))) ∧ (S : ℝ) * Real.log ((9 : ℝ) / ((2 : ℝ) ^ (3 : ℕ))) ≤ (logStepHi_3 : ℝ) := by
  have hrem : S * 2 < (2 * 288 + 1) * (17 * 17 - 1) * 17 ^ (2 * 288 - 1) := by
    have hpow : (17 : ℕ) ^ (2 * 288 - 1) = 17 ^ 220 * 17 ^ 220 * 17 ^ 135 := by rw [← pow_add]; rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 3 17 288 logStepLo_3 logStepHi_3 (by decide) (by decide) (by decide) hrem logLoop_step_3
  simpa only [show 2 ^ 3 + 1 = 9 by decide, Nat.cast_ofNat] using h
private def logStepLo_4 : ℕ := 0x3c5a60dc8644c1e9c52d60c1e5e041b9d8aaf35584ba77870647eda1f340d47cac1f131bd800a4a7d3ebcc218761c3c0f0808550516dc2d60a19878e937b422e4df7b2032046a29a33f33575241e4ae9abb2ca8bd1e49aee38ce49587bcfe035452c938ce283b8d0d4a9b7b0a963deccd73274f619d8baaf4d107abda936636480fa30588e876b08382432fe85e670e0a5eb1af54b905d6591bea2584ce79f6cce01fa327f6738d1bd9525dc6cf5ad333545a25c3205e268d5aa6bc42f5d8a90ac09bce481f8735cb6dff53b6e16b10df1268c15bdebfa204b00614a8d1ce4a41455355c75dc00cdeb9f2d3e7a50a48fa07eed1248ff63126fe5b4b24b553bb5345fe1c105457ed92cbcbd6bc7e6f9c7418c2a0e03ca63581e15bfba4b357edd93abeb594
private def logStepHi_4 : ℕ := logStepLo_4 + 479
private theorem logLoop_step_4 : (2 * (logLoop 1 33 234).2.2.1, 2 * (logLoop 1 33 234).2.2.2 + 1) = (logStepLo_4, logStepHi_4) := by
  dsimp -iota only [logLoop, logStepLo_4, logStepHi_4, S]; decide +kernel
private theorem logStep_4_bounds : (logStepLo_4 : ℝ) ≤ (S : ℝ) * Real.log ((17 : ℝ) / ((2 : ℝ) ^ (4 : ℕ))) ∧ (S : ℝ) * Real.log ((17 : ℝ) / ((2 : ℝ) ^ (4 : ℕ))) ≤ (logStepHi_4 : ℝ) := by
  have hrem : S * 2 < (2 * 234 + 1) * (33 * 33 - 1) * 33 ^ (2 * 234 - 1) := by
    have hpow : (33 : ℕ) ^ (2 * 234 - 1) = 33 ^ 220 * 33 ^ 220 * 33 ^ 27 := by rw [← pow_add]; rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 4 33 234 logStepLo_4 logStepHi_4 (by decide) (by decide) (by decide) hrem logLoop_step_4
  simpa only [show 2 ^ 4 + 1 = 17 by decide, Nat.cast_ofNat] using h
private def logStepLo_5 : ℕ := 0x1ea24163857edbdd0edd28b5e773fc49d33f0bf62cc2cac34ccf5f0fdb0a3b0b2716691c96e94205663aac0afcc5d18318abacecfbce79b13882df7b2965daccefb092e4decee68dc7c11a5a49945667eb683325e6465ac67133c4b4dc9648898c0270a868f8c98466f24808924e90e4c0f412195f9b6aea489ee75d9bd5d43029b1daed1f4285cf74d2036601a01ec0d2b6ce48395db386d8659fa1107c3a53dde196cabb1ee628d86cc0b467cb0f56b021ade9432f9b385dcb31381e6a53ac0922b3468cfe47d926593de5b8d7d8d50879a248d2ccc899c48d8487bda6dee62853d090f7ac603c42d3d7071fb78fb0298063da981a8211a34d4dce69da9e3ab9f6a08158b1df56acddcc9ade97db0cb1e28d62865313b77e479555c902f6b84c5a1d768
private def logStepHi_5 : ℕ := logStepLo_5 + 401
private theorem logLoop_step_5 : (2 * (logLoop 1 65 196).2.2.1, 2 * (logLoop 1 65 196).2.2.2 + 1) = (logStepLo_5, logStepHi_5) := by
  dsimp -iota only [logLoop, logStepLo_5, logStepHi_5, S]; decide +kernel
private theorem logStep_5_bounds : (logStepLo_5 : ℝ) ≤ (S : ℝ) * Real.log ((33 : ℝ) / ((2 : ℝ) ^ (5 : ℕ))) ∧ (S : ℝ) * Real.log ((33 : ℝ) / ((2 : ℝ) ^ (5 : ℕ))) ≤ (logStepHi_5 : ℝ) := by
  have hrem : S * 2 < (2 * 196 + 1) * (65 * 65 - 1) * 65 ^ (2 * 196 - 1) := by
    have hpow : (65 : ℕ) ^ (2 * 196 - 1) = 65 ^ 220 * 65 ^ 171 := by rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 5 65 196 logStepLo_5 logStepHi_5 (by decide) (by decide) (by decide) hrem logLoop_step_5
  simpa only [show 2 ^ 5 + 1 = 33 by decide, Nat.cast_ofNat] using h
private def logStepLo_6 : ℕ := 0xf6f4a9ab6dbc3ef6420236c9ce187769c4e9a2e81a4fdf4e1c4cc0399cf946b235a112107744161ed36362dcd444e243910232f510159522086c596fe07a29a9cf61c7860703dbe6c7123a73d4d8b1f30a10b19ba1204e8d928fda6256dcc3bbe620ede295d21504031dd799bcb4ded9954f89b3decd9b33a38990f8afb0e1d997debf6ae80551903d5f3207ad0e02150b6b2ab547f9e6c5a0406ea8499e2cfd1ce9cb5951ad71327f7c89fad9d70e85caca212c5f4a7729501c626d777ec7cede2f445d71d231fd85551ac9e2e4afa834477a986ab0c3ba3097dc6b42a324a65d0acfb87ff9eb4e433f41d892fe0d94ead06ee6cb96eecbc174a48cd020c44e85bf1d7dd985b1d4cd343ec02024783fd7c0bac5c489b4ead9758a9341aa8cee71ee18f8
private def logStepHi_6 : ℕ := logStepLo_6 + 341
private theorem logLoop_step_6 : (2 * (logLoop 1 129 169).2.2.1, 2 * (logLoop 1 129 169).2.2.2 + 1) = (logStepLo_6, logStepHi_6) := by
  dsimp -iota only [logLoop, logStepLo_6, logStepHi_6, S]; decide +kernel
private theorem logStep_6_bounds : (logStepLo_6 : ℝ) ≤ (S : ℝ) * Real.log ((65 : ℝ) / ((2 : ℝ) ^ (6 : ℕ))) ∧ (S : ℝ) * Real.log ((65 : ℝ) / ((2 : ℝ) ^ (6 : ℕ))) ≤ (logStepHi_6 : ℝ) := by
  have hrem : S * 2 < (2 * 169 + 1) * (129 * 129 - 1) * 129 ^ (2 * 169 - 1) := by
    have hpow : (129 : ℕ) ^ (2 * 169 - 1) = 129 ^ 220 * 129 ^ 117 := by rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 6 129 169 logStepLo_6 logStepHi_6 (by decide) (by decide) (by decide) hrem logLoop_step_6
  simpa only [show 2 ^ 6 + 1 = 65 by decide, Nat.cast_ofNat] using h
private def logStepLo_7 : ℕ := 0x7bf4da7063e92ac4dfa1e280e339eb1374105b4f9f64282dd3569f4304f8b5795e8f1472e351e86c5f0db59411a77644885716cf8e1e577d5435514a6d4387a53b3afeadc472434e199f5dd43b6d6bee36525b98214fbddc2075e7eccb0d21fca2b41b4a9916f439fecb4dd024422a41c47e5f7ceb12a33ec63f3707fecffa4e6c92e4c338a2c77e65190a7bebe1c54a868c9f44df8b2932ca244c96628d6501a42df526ddfe4653700544e55e328b1c11e9c3dd2b7be74ef6f09d284c5ce9966a9f5488f304c0f3c9903967933d4c04f9422fb00510722e446bf5c9addfb3b255edf9020c6310beed1194d23900525ef51d4fcc691f04ab18215bb7d28bb2673661168d6f97d975df60d9117c51e2566d5306687cd108a671cb11c8774c46ab19233ca8
private def logStepHi_7 : ℕ := logStepLo_7 + 307
private theorem logLoop_step_7 : (2 * (logLoop 1 257 148).2.2.1, 2 * (logLoop 1 257 148).2.2.2 + 1) = (logStepLo_7, logStepHi_7) := by
  dsimp -iota only [logLoop, logStepLo_7, logStepHi_7, S]; decide +kernel
private theorem logStep_7_bounds : (logStepLo_7 : ℝ) ≤ (S : ℝ) * Real.log ((129 : ℝ) / ((2 : ℝ) ^ (7 : ℕ))) ∧ (S : ℝ) * Real.log ((129 : ℝ) / ((2 : ℝ) ^ (7 : ℕ))) ≤ (logStepHi_7 : ℝ) := by
  have hrem : S * 2 < (2 * 148 + 1) * (257 * 257 - 1) * 257 ^ (2 * 148 - 1) := by
    have hpow : (257 : ℕ) ^ (2 * 148 - 1) = 257 ^ 220 * 257 ^ 75 := by rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 7 257 148 logStepLo_7 logStepHi_7 (by decide) (by decide) (by decide) hrem logLoop_step_7
  simpa only [show 2 ^ 7 + 1 = 129 by decide, Nat.cast_ofNat] using h
private def logStepLo_8 : ℕ := 0x3e194b9590a00ae5a0592c82e9854280293b76dc49d9bb3a631ec2f2c6869649ba1452b25c021d7c95ced881d65e56744530b58ee861eaa37e22c294fa879d8dee7c3ecae0cee138494adbbebca01a7b7db9a893d78c05a4a939f31a067b0390b708df847e5bdc002e93343cc0ab9162a42a7d6f46487bda8713757d48ec0cea41333e9eb3ab571b6185b07ff85963c5ed9d82116d0356aca5878e31a406bef64ba6382eae34c7298b6d6651a4dead564e355b3c162a3172339957a5c0b8b11831369022038fcab0f99bb4ad5bc9fa8f8eec104a126360ad1789f01fdbcb9e86411db0ddc8d4520cc806f0af889d28005ac22195ca0ab2204fdd07310e1cdeb854f944fe2923d7a3c695de8a00ea4d393ce08ffb3c2f16716b5307205a0c3fe583d506c6
private def logStepHi_8 : ℕ := logStepLo_8 + 271
private theorem logLoop_step_8 : (2 * (logLoop 1 513 132).2.2.1, 2 * (logLoop 1 513 132).2.2.2 + 1) = (logStepLo_8, logStepHi_8) := by
  dsimp -iota only [logLoop, logStepLo_8, logStepHi_8, S]; decide +kernel
private theorem logStep_8_bounds : (logStepLo_8 : ℝ) ≤ (S : ℝ) * Real.log ((257 : ℝ) / ((2 : ℝ) ^ (8 : ℕ))) ∧ (S : ℝ) * Real.log ((257 : ℝ) / ((2 : ℝ) ^ (8 : ℕ))) ≤ (logStepHi_8 : ℝ) := by
  have hrem : S * 2 < (2 * 132 + 1) * (513 * 513 - 1) * 513 ^ (2 * 132 - 1) := by
    have hpow : (513 : ℕ) ^ (2 * 132 - 1) = 513 ^ 220 * 513 ^ 43 := by rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 8 513 132 logStepLo_8 logStepHi_8 (by decide) (by decide) (by decide) hrem logLoop_step_8
  simpa only [show 2 ^ 8 + 1 = 257 by decide, Nat.cast_ofNat] using h
private def logStepLo_9 : ℕ := 0x1f146514e86beb698620b70839f57a54fef129a2f7a42c4557bce147ca1ac298f2680339e990d3deaf8ed03461deacb1fc1f2b7e0f5d71cbe3929ceb1813f3bf9970aa32d228ac2f3139055d4ed1cb775d1b71260cfa5dcdb9719fc24da1fbbfdc1b7f5cae8d4e6317a20343178506a9b9d41e62d304aa63a9e1129f0a376c266b46c0068316f6daeae1d1a11dfa698730be45ce0f8b0db79c5470b7dcab5b18acbf661023b81947266ec126423af0f45a026622f6ad822ff976fc99270d4b0fdbb828f620d5409cec663cf20eac90d988f4856dabdcff05d579543a2066f6c34152c4b33b2dc44bd60d3ed48fff3b8e4fe2506e09f829fc8610f900b3ef89f80e4d95a7584d81b06800eccbdf9fb62478a3c7cf3192432830db9f65aa68913c27993678
private def logStepHi_9 : ℕ := logStepLo_9 + 247
private theorem logLoop_step_9 : (2 * (logLoop 1 1025 119).2.2.1, 2 * (logLoop 1 1025 119).2.2.2 + 1) = (logStepLo_9, logStepHi_9) := by
  dsimp -iota only [logLoop, logStepLo_9, logStepHi_9, S]; decide +kernel
private theorem logStep_9_bounds : (logStepLo_9 : ℝ) ≤ (S : ℝ) * Real.log ((513 : ℝ) / ((2 : ℝ) ^ (9 : ℕ))) ∧ (S : ℝ) * Real.log ((513 : ℝ) / ((2 : ℝ) ^ (9 : ℕ))) ≤ (logStepHi_9 : ℝ) := by
  have hrem : S * 2 < (2 * 119 + 1) * (1025 * 1025 - 1) * 1025 ^ (2 * 119 - 1) := by
    have hpow : (1025 : ℕ) ^ (2 * 119 - 1) = 1025 ^ 220 * 1025 ^ 17 := by rw [← pow_add]
    rw [hpow]
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 9 1025 119 logStepLo_9 logStepHi_9 (by decide) (by decide) (by decide) hrem logLoop_step_9
  simpa only [show 2 ^ 9 + 1 = 513 by decide, Nat.cast_ofNat] using h
private def logStepLo_10 : ℕ := 0xf8c23549826fb215a99d94a93a9eb9db42a2dca559501d881b51cfe8a71bb6728f3d82d07157557d18392da001f757e0882b0e9a1637906dac7885759b3d78701b6ce95f215b233523ba342f3343a361e0ec07d3b3919151d7727e8a90042cce66a843c0ff518c3b06dd1e9b753f6606c0145408f5de8f51e8a9422597d9253766efd3ca2809e2a0deb7e6c2e3dc2d526290f4cfd6daa5cdf10a3e8bab96f48a70ffbb296cfa12066c138d75cfe2dfbe0f577533c129b426684cc6941e652eb50bb53d9209af44a566c3e69e610f6703031de35e92576ce52e0199776f921d3082550f8ecd52003bc9c2ac828e6f9fc560a6f28f721f071d79135fe9b554f76c8f45a209ea1ae1bf025531f74c7674a655f49842977c0d6566725231ce3ec4de2a1ad54
private def logStepHi_10 : ℕ := logStepLo_10 + 223
private theorem logLoop_step_10 : (2 * (logLoop 1 2049 108).2.2.1, 2 * (logLoop 1 2049 108).2.2.2 + 1) = (logStepLo_10, logStepHi_10) := by
  dsimp -iota only [logLoop, logStepLo_10, logStepHi_10, S]; decide +kernel
private theorem logStep_10_bounds : (logStepLo_10 : ℝ) ≤ (S : ℝ) * Real.log ((1025 : ℝ) / ((2 : ℝ) ^ (10 : ℕ))) ∧ (S : ℝ) * Real.log ((1025 : ℝ) / ((2 : ℝ) ^ (10 : ℕ))) ≤ (logStepHi_10 : ℝ) := by
  have hrem : S * 2 < (2 * 108 + 1) * (2049 * 2049 - 1) * 2049 ^ (2 * 108 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 10 2049 108 logStepLo_10 logStepHi_10 (by decide) (by decide) (by decide) hrem logLoop_step_10
  simpa only [show 2 ^ 10 + 1 = 1025 by decide, Nat.cast_ofNat] using h
private def logStepLo_11 : ℕ := 0x7c68dfbdcd8fcc95adb093512f504211f99c33eb09051454899a2f6dabf5469c7b63e17d23e324b6afeabc2f5cbd8c6965bc886f4f76ad1b34d30c9f4324433ca38b36b2940e9dedb43f14c6c361a614209a750dd9c15a137a357d17d51d266ac64ee490da37fa7dfd266bfbac1df1ec3afbb012dbd36014a92084e593bbcbe316e63ee92625e0e98e86f07de2a15090e2cafe30d342b430550b1aef0672514a4374093aa17548f5302f53d4d5fa5a426616b173451b2d8c57b830fd93218fa38a2887354a373bea35baa271739dbf2e0f6bfc0a5d4615bc931e3f90acb4a55f564d790771cf38f990272f426d1a3a3bf7567ef6fd0caad58f61179487ec81a1efbb31264ec6a4a74050ad5a261264541e939c06aaa3940dd77f6980748353a428abc36
private def logStepHi_11 : ℕ := logStepLo_11 + 207
private theorem logLoop_step_11 : (2 * (logLoop 1 4097 99).2.2.1, 2 * (logLoop 1 4097 99).2.2.2 + 1) = (logStepLo_11, logStepHi_11) := by
  dsimp -iota only [logLoop, logStepLo_11, logStepHi_11, S]; decide +kernel
private theorem logStep_11_bounds : (logStepLo_11 : ℝ) ≤ (S : ℝ) * Real.log ((2049 : ℝ) / ((2 : ℝ) ^ (11 : ℕ))) ∧ (S : ℝ) * Real.log ((2049 : ℝ) / ((2 : ℝ) ^ (11 : ℕ))) ≤ (logStepHi_11 : ℝ) := by
  have hrem : S * 2 < (2 * 99 + 1) * (4097 * 4097 - 1) * 4097 ^ (2 * 99 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 11 4097 99 logStepLo_11 logStepHi_11 (by decide) (by decide) (by decide) hrem logLoop_step_11
  simpa only [show 2 ^ 11 + 1 = 2049 by decide, Nat.cast_ofNat] using h
private def logStepLo_12 : ℕ := 0x3e3661634dcb92877b5b2a465f15dfc48f0907027f6ec4170c4856963777d507d93ef11a4293e2dca1459ec85d7a773b561d989b36ac71499a27def2c59cdc63ad385fd73089b848605d146b200ffce9e08ba0231a6cfab166434632d0f6ff2fb57fbbd510d7947bf1137c0151897632e4a7ceb25e8d40c5f8bd4fe90f9a886ec7a7680481f0f6bf97f648b5ad07c7787d27052d9c2d80e276c3a7c23d9a2e1fd496ae351578aac5406b278115a592e0d1cd2dbdbf93f4fa99477d57c3819d861f23e61f820d963627c7b03a63ffe8bc603743b20f38b28c29004768b321e8b20a597b6f9cbb705fc43a0a79e3fdf5639879c740b8b15e469f168ac20b8fc633a0169145aff25683142e0d0d512d80cae91f97566fa74cce10e6834a72d815a62729f64
private def logStepHi_12 : ℕ := logStepLo_12 + 195
private theorem logLoop_step_12 : (2 * (logLoop 1 8193 92).2.2.1, 2 * (logLoop 1 8193 92).2.2.2 + 1) = (logStepLo_12, logStepHi_12) := by
  dsimp -iota only [logLoop, logStepLo_12, logStepHi_12, S]; decide +kernel
private theorem logStep_12_bounds : (logStepLo_12 : ℝ) ≤ (S : ℝ) * Real.log ((4097 : ℝ) / ((2 : ℝ) ^ (12 : ℕ))) ∧ (S : ℝ) * Real.log ((4097 : ℝ) / ((2 : ℝ) ^ (12 : ℕ))) ≤ (logStepHi_12 : ℝ) := by
  have hrem : S * 2 < (2 * 92 + 1) * (8193 * 8193 - 1) * 8193 ^ (2 * 92 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 12 8193 92 logStepLo_12 logStepHi_12 (by decide) (by decide) (by decide) hrem logLoop_step_12
  simpa only [show 2 ^ 12 + 1 = 4097 by decide, Nat.cast_ofNat] using h
private def logStepLo_13 : ℕ := 0x1f1bad1a866a979449d02241a8ae5bea779b8ed8e5ca4f4b19e674bb88bfe6facebae760878e64e08154bc9b1819964bfcdd70c71d6764f531aa52e2794d6d9f053222a5ba531974cd7feae6c79976b9f671714fa4de2b912e8bd6fe2ab186fccad3f2f14611a5ec7d3b6eb709ad62d90636b31908ae3d3bfe5552d0260871a1674dfb275cec13c4d33865b5135483adc970ac5e24ffeab947929048165a6b7b668c85574c6b49d9b75748f4dd764957d5a445afd65017ab44a8b61cfedab098eba8ee1ff4ae4264e09165ae0cfc67a7139e1b8e05ad5b168cdf1258b8483ba7439cde9036817debaaf7aa7b6fe1589cca85f2448c64c5525e2094e2dba88fd198078c8a11a1744387831a89476c66a2a9ff1f226b90b0e5421b8ee738ae327b40428da
private def logStepHi_13 : ℕ := logStepLo_13 + 177
private theorem logLoop_step_13 : (2 * (logLoop 1 16385 85).2.2.1, 2 * (logLoop 1 16385 85).2.2.2 + 1) = (logStepLo_13, logStepHi_13) := by
  dsimp -iota only [logLoop, logStepLo_13, logStepHi_13, S]; decide +kernel
private theorem logStep_13_bounds : (logStepLo_13 : ℝ) ≤ (S : ℝ) * Real.log ((8193 : ℝ) / ((2 : ℝ) ^ (13 : ℕ))) ∧ (S : ℝ) * Real.log ((8193 : ℝ) / ((2 : ℝ) ^ (13 : ℕ))) ≤ (logStepHi_13 : ℝ) := by
  have hrem : S * 2 < (2 * 85 + 1) * (16385 * 16385 - 1) * 16385 ^ (2 * 85 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 13 16385 85 logStepLo_13 logStepHi_13 (by decide) (by decide) (by decide) hrem logLoop_step_13
  simpa only [show 2 ^ 13 + 1 = 8193 by decide, Nat.cast_ofNat] using h
private def logStepLo_14 : ℕ := 0xf8df5a873e3626e42a0d66176c7075d22d44b2ed11b5f8a0fdc5b13b533e859b349eee0f7f49cc00e81d8555ffbf73b176b8ea126753a999c2e001af4b203dbee50de31465a78d0a73a3388beac0021294382983f70c51c9ab985d28de8efdc53f007400512bfee3bd8b6830a51bda470f364ce364db1da93f1872f50d4b4e35be02b59af7bb3e27e7b39cff2427a29bc1b7718492976db6a3c1f384c68ad3f8885ef9c337bb90a35989773277aa3df6f4e70333205fecd290115d06d0c531ab835069b75df9d1f794786d9beb0cd08057bb76dfcfebbb1ffa2e1ddba8e58d95d05b0d9bb313f5ab5da0500a608ecc8b179905d1a56e63e61b4f7b8d43be1a31ab8d742c59fb38edae85d12155afd84e985882172335b8c9ad231809d4e221b9a06724
private def logStepHi_14 : ℕ := logStepLo_14 + 171
private theorem logLoop_step_14 : (2 * (logLoop 1 32769 80).2.2.1, 2 * (logLoop 1 32769 80).2.2.2 + 1) = (logStepLo_14, logStepHi_14) := by
  dsimp -iota only [logLoop, logStepLo_14, logStepHi_14, S]; decide +kernel
private theorem logStep_14_bounds : (logStepLo_14 : ℝ) ≤ (S : ℝ) * Real.log ((16385 : ℝ) / ((2 : ℝ) ^ (14 : ℕ))) ∧ (S : ℝ) * Real.log ((16385 : ℝ) / ((2 : ℝ) ^ (14 : ℕ))) ≤ (logStepHi_14 : ℝ) := by
  have hrem : S * 2 < (2 * 80 + 1) * (32769 * 32769 - 1) * 32769 ^ (2 * 80 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 14 32769 80 logStepLo_14 logStepHi_14 (by decide) (by decide) (by decide) hrem logLoop_step_14
  simpa only [show 2 ^ 14 + 1 = 16385 by decide, Nat.cast_ofNat] using h
private def logStepLo_15 : ℕ := 0x7c7029b253819cb3e8523bcc90032846025b67fc953883c286dc821aea646602e4458a3c5afc6921aad453ac2c8dafe98943a5d7d0e7542ef802b5fe02b9610a81335c329598968b25b8ee00d9c5387e6e7e338aeafb3f32bf89f6d60d3ab331d8f27a2dcc9781a71c61bc751feb5a3d1b812e210f1713f2a539062d26a8524c3f93f429e5cce12c4ae78fbd340cded33c8cccfe1d7a15e8e0a2b59447278505a3de9fc3ae87093c6e138dd157598368ec3322ea0b3be0c12f81a5f23efe9010bea9996a7b03700391450eb79f3700fabdcfdd4a6cf1cb2af1948820c25da091fa139ce88b1b37f97150920ef3e86cd39fefe708db8831a2074e3be16160122af2b2f9ffba24603f3d9292e742d19759cdcae6baab57cca2421d860294c625811962a0
private def logStepHi_15 : ℕ := logStepLo_15 + 165
private theorem logLoop_step_15 : (2 * (logLoop 1 65537 75).2.2.1, 2 * (logLoop 1 65537 75).2.2.2 + 1) = (logStepLo_15, logStepHi_15) := by
  dsimp -iota only [logLoop, logStepLo_15, logStepHi_15, S]; decide +kernel
private theorem logStep_15_bounds : (logStepLo_15 : ℝ) ≤ (S : ℝ) * Real.log ((32769 : ℝ) / ((2 : ℝ) ^ (15 : ℕ))) ∧ (S : ℝ) * Real.log ((32769 : ℝ) / ((2 : ℝ) ^ (15 : ℕ))) ≤ (logStepHi_15 : ℝ) := by
  have hrem : S * 2 < (2 * 75 + 1) * (65537 * 65537 - 1) * 65537 ^ (2 * 75 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 15 65537 75 logStepLo_15 logStepHi_15 (by decide) (by decide) (by decide) hrem logLoop_step_15
  simpa only [show 2 ^ 15 + 1 = 32769 by decide, Nat.cast_ofNat] using h
private def logStepLo_16 : ℕ := 0x3e3833f515117d18f94a8f7e98a02cd20d438a032d3e03cd9e50cac716873fd07d0a9d93a19f587d82a4cc8eb393975825f883e9b8554acd3aadddae90f1dd366c116d550a3fa065fd91fb2a5d11dd9bef78010b0364beb388851abc23eb3dc569fc77aec872fea0b16141bdfa29009b569760c93b89350f7774c1f462850dfe14badfa96684c57a391131e8cd78f5811d08cab8d31f407186bba9e9ea69e0384816986ec6584ca8530a278307303ca113642b659314fba508087765577ce00dfefe70429ccf7997265bdff55d1197b727846967cc8107832be57be44147f13001917fd84b6e5a4517bae166c6fe37a0758a5fb95672d30d4b2183d78af34e2bf5ecee9817332955e030c8fa485490c75d788f8639eba86de99be1e7462610cd465360
private def logStepHi_16 : ℕ := logStepLo_16 + 151
private theorem logLoop_step_16 : (2 * (logLoop 1 131073 70).2.2.1, 2 * (logLoop 1 131073 70).2.2.2 + 1) = (logStepLo_16, logStepHi_16) := by
  dsimp -iota only [logLoop, logStepLo_16, logStepHi_16, S]; decide +kernel
private theorem logStep_16_bounds : (logStepLo_16 : ℝ) ≤ (S : ℝ) * Real.log ((65537 : ℝ) / ((2 : ℝ) ^ (16 : ℕ))) ∧ (S : ℝ) * Real.log ((65537 : ℝ) / ((2 : ℝ) ^ (16 : ℕ))) ≤ (logStepHi_16 : ℝ) := by
  have hrem : S * 2 < (2 * 70 + 1) * (131073 * 131073 - 1) * 131073 ^ (2 * 70 - 1) := by
    dsimp only [S]; decide +kernel
  have h := logStep_of_loop 16 131073 70 logStepLo_16 logStepHi_16 (by decide) (by decide) (by decide) hrem logLoop_step_16
  simpa only [show 2 ^ 16 + 1 = 65537 by decide, Nat.cast_ofNat] using h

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
  (4097, 12, logStepLo_12, logStepHi_12),
  (8193, 13, logStepLo_13, logStepHi_13),
  (16385, 14, logStepLo_14, logStepHi_14),
  (32769, 15, logStepLo_15, logStepHi_15),
  (65537, 16, logStepLo_16, logStepHi_16)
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
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact ⟨by decide, logStep_13_bounds⟩
  · exact ⟨by decide, logStep_14_bounds⟩
  · exact ⟨by decide, logStep_15_bounds⟩
  · exact ⟨by decide, logStep_16_bounds⟩

private def evalLogNatOk (u e mask : ℕ) : Bool :=
  match maskInfo mask with
  | (A, B, _, _) =>
    let lhs := u * 2 ^ B
    let rhs := A * 2 ^ e
    let p := if lhs ≥ rhs then lhs - rhs else rhs - lhs
    let q := lhs + rhs
    decide (0 < u ∧ 250000 * p ≤ q)

private def evalLogNat (u e mask : ℕ) : ℤ × ℤ :=
  match maskInfo mask with
  | (A, B, mlo0, mhi0) =>
    let lhs := u * 2 ^ B
    let rhs := A * 2 ^ e
    let mlo : ℤ := (e : ℤ) * (log2Lo : ℤ) + (mlo0 : ℤ)
    let mhi : ℤ := (e : ℤ) * (log2Hi : ℤ) + (mhi0 : ℤ)
    if lhs ≥ rhs then
      match logLoop (lhs - rhs) (lhs + rhs) 66 with
      | (_, _, sl, sh) => (mlo + (2 * sl : ℕ), mhi + (2 * sh + 1 : ℕ))
    else
      match logLoop (rhs - lhs) (lhs + rhs) 66 with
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
    have hlb := log_div_nat_bounds (lhs - rhs) (lhs + rhs) 66 hq_pos hp_lt (by decide) hrem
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
    rcases hll : logLoop (lhs - rhs) (lhs + rhs) 66 with ⟨_, _, sl, sh⟩
    rw [hll] at hlb
    dsimp only at hlb ⊢
    rw [hlog_base, mul_add, mul_add]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    constructor <;> linarith only [hmul2_lo, hmul2_hi, hmlo, hmhi, hlb.1, hlb.2]
  · rw [if_neg hge] at hR ⊢
    have hlt : lhs ≤ rhs := by omega
    have hp_lt : rhs - lhs < lhs + rhs := by omega
    have hrem := log_rem_of_R (rhs - lhs) (lhs + rhs) hq_pos hR
    have hlb := log_div_nat_bounds (rhs - lhs) (lhs + rhs) 66 hq_pos hp_lt (by decide) hrem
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
    rcases hll : logLoop (rhs - lhs) (lhs + rhs) 66 with ⟨_, _, sl, sh⟩
    rw [hll] at hlb
    dsimp only at hlb ⊢
    rw [hlog_base, hinv, mul_add, mul_add, mul_neg]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    constructor <;> linarith only [hmul2_lo, hmul2_hi, hmlo, hmhi, hlb.1, hlb.2]


private def lMLo : ℤ := 0x24300de94a9f92d5cc9834c8d4d6d3e6e8c32c3f57157786478e52c0bbc4e14b2fb7aa6aa9f6280852a0eef166e1d175ed2edad85b715cc86909afb8a6122df17ed80c956d0d90124b7f7b791b31ceb2caef4cd413f3e4fb122bba0cd6fb87b432997c370ad8d56061844a4f690bc1afebf444678f9df1b27d8f329d4a0e038160977a50857fc36c968b2cdd4553348b0af1a0c6a21b016467afe9770c3e8191f463febf0d764b75abf7304475da930fa644de5d8f54343dbd749a5501a169e68b7a669ffbe6c12d890cad84694f4abd9c11411f5fc011652a46c900f1fdcce755e0422b7543a992080daabd7391783eac5ce2166ea2561e6e01e276d2377003fc09fbe98525afab6d79920d2719b8aa945817da6659b700fb53a2664cf0dcf3cdd5320eddf
private def lMHi : ℤ := lMLo + 22213

private def checkRow (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let k := row.1
  let l := row.2.1
  let e := row.2.2.1
  let mask := row.2.2.2
  if evalLogNatOk (2 * l + 1) e mask then
    match evalLogNat (2 * l + 1) e mask with
    | (lv1, lv2) =>
      let lhi : ℤ := lv2 - (log2Lo : ℤ)
      let rlo : ℤ := lv1 - (log2Hi : ℤ) + ((2 * S / (2 * l + 3) : ℕ) : ℤ)
      let eps : ℤ := (S / (3 * l * l) + 1 : ℕ)
      decide (1 ≤ l ∧
        2 * (lhi + eps + (cHi : ℤ)) < (k : ℤ) * (piLo : ℤ) ∧
        (k : ℤ) * (piHi : ℤ) < 2 * (rlo + (cLo : ℤ)))
  else false


private def certChunk_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (234, 0x39b7eed26c6e766c0119fea1173c2d0971bd27918fe359cbe04c4feac113a838aafe90557ef5c11d7e0e2c337b4aafec56fb0ca803e58a1fadfbf98e9941a1fcb85c0, 530, 4493),
  (236, 0x537a55251e8ba153c0a866bf198f1f2d6c4616399c1ef50a974e191afa69af026796701cb1671681611f8cf786485bec24a8be9c78ff8a6922d08b48d187251bd976f0, 535, 57554),
  (238, 0x78bbc4c50701e20f370b660e8d4ab4a8f26964330955d6ec04edb2b535cc109f82a56239ce2e4534dac0e71f6d17bf1291efb6cbb3b90b828452b78584dbe8b7194f36c, 539, 2435),
  (240, 0xae9db2c825e4e9e58120623b8612c67b8474b55d1279ba572c056e926b681e32f655289018187e7b063bd8e7b6670d09515995564ac11cf27332247d655ad9d86809e564, 544, 26474),
  (242, 0xfc8bc43168bae91104895cdb874e15ff77386fabf99a125baccbafb7130f44b9ec951c7e2a333f102948b876fb1add1567eccc2f25931ac080aedfd7a970d9090d984c765, 548, 52403),
  (244, 0x16d416a768abec12a1f41157f95bcf26c49267c207c554f57bca52f29a8aaa54f431f896d7a1f348856a9af6432bb2fe55c7c109a8e5b9214c2ae49d310de5f93ac243e50f3, 553, 7622),
  (246, 0x2104441692d7474051abe09b68dd516fe7196bc6a6cb5cfe33561e10dbfbe1e2397d0850491e6f320c348343bb42af58721f2cad1756ba17f5f39e62e1268093a32a792ea3ff, 558, 33808),
  (248, 0x2fc0749f209855c4e3ae92a4c84f8403586a971033d700206e3cd8a4fcc28a37d1e577b3e11f65515eeb5d3ecf8d152d5e63f092d52e211643ddf63a80d7f6ec8f5bae8ed7a15, 562, 15094),
  (250, 0x451025e59c2a472f9d4ce460946daae32466977b98a39ef469ec6a600a5496f82d5e5cd8c45273fc3deb0411e08df8f1e68e5081df39b190a749a69c8f8043f61dc579ae39bfd6, 567, 57288),
  (252, 0x63e2adf127c73501b33ac6c2e382107c9146437d05b09632e2fc924827da94fe64702152da3eba587ee400a45d77594d6883eb53f3b89f7fbb7a0e7fba43ea20b580bdb5f7df2ce, 571, 53982)
]
private theorem certChunk_0_ok : certChunk_0.all checkRow = true := by
  dsimp -iota only [certChunk_0, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (254, 0x9076b3bdb80493feb76ecad8366cd8d4d2cc1642fa5eb3642d80189016f3dfb5629a73558a819dfe34bf02cb304ca58129011b58b4c2a43fb05b28c03134b43bd7035f347319cc09, 576, 51972),
  (256, 0xd0efd57a3ab2c95865dc3e8d1ed2327a99adc9832157034ffab6a414d5bb68dfeb1bac7abcfcd831dcbfce9861a7d4a7dafaa1d2006eed2d468fb013fed30824578db06e2ea288128, 580, 37993),
  (258, 0x12e2f18616f7002de57e2f6ff7348e04dd50ade69d0a68fd4ed93a04aaa123164d91c4b9a50e731df6792dac74b4212291343a95a76395df6f60f61bd42342875ad55c12effdcc15740, 585, 28212),
  (260, 0x1b50bf0b93c2e56ff0265f3acb106ec18e911fd221936d125da4fa1d6b050f6f6f3823587ac0ec39f1a77f030fa8f4676c4f9cff92a456a30612a0aa02a7131eae1e23eb07b81282a5fb, 589, 57157),
  (262, 0x27818fdfa6cc829713263e865823242201f0fa9e2b5d7771ad342f145eec9c758ba4f3b47a52da89cb62d3dfb1f45b4fd7800513c47528670c4366d37b1a509cee9ef0306042295a6c833, 594, 42524),
  (264, 0x39232d46e9af06688b724890ab61ff6e16da143baf5480a91f1db57bad1f36f53c8ec8f82320ffef45c2db9b0097e0d74db659df88d9d01581362fd6b1775f1ded0d498e1be30051d4dc07, 598, 63861),
  (266, 0x52a3300fe33317f779b04cf7ed5fb9d912b8620c67ce6de2efff2177f3631b1ef924dbd089945ac8d4fbecb9e874f7a70d90c08f270a8f6455f027675952924f718a0b6b7aeeca9af0dc941, 603, 46610),
  (268, 0x77849b2778428102530958a22e6b93b3112682a6a15c59b2fefc3a23d1f01dd8dc9708492a2dcccce87276a2c39b73d2dba894e851eb49440b26550037c46a469d7f76f03a819c6d6036a10b, 607, 29021),
  (270, 0xacdbaa81d32127ef51f993f32d9a15ab5cff8657196f9a4ce4f6dd4062078ee5e2487a5d6a8d840265e625d7a1705a2a70a675055729f8f3084ac1a40bd7448d454c2b7399135ca73ba44c8a1, 612, 45610),
  (272, 0xfa00e33d0816499a7fde101ab98e6201b1e5e61d224d0f8a23c12ff5ef55017213e05eb5401f39ba78214824ac49e10d2838fbe8108668530068d173d9e86cb6655fe86cb00fb663d618af7fdb, 616, 26963)
]
private theorem certChunk_1_ok : certChunk_1.all checkRow = true := by
  dsimp -iota only [certChunk_1, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (274, 0x169940de8cae1f1ac786da65bdb63772cdfb86383fbefcadb1cf0a16a4d7bd4cfc086bc7f2038ad0142fee13d511dfa9afab9984659faa293b35098eb7987f780566fbd052f5d3e52062f01d15e2, 621, 63622),
  (276, 0x20af2c5486322ca57b08696489264fb017d59845646847e243fe00d8a3540f35dc0e90b96549bb57ea1c802901233650260c62f0ed31b2a7816273f918fd972fb224f9bc8bb96489dfdaeb1db29bb, 626, 52896),
  (278, 0x2f4562eb272f9e76f9e31467fdb3cc256e1e6615d4decc738a7b31b771582a8ca712b9777c749b644b39ae0190647ecf6ed54a5f407efad025a580fc0caafb0d88e3a69066acf187dc0d27d8308f08, 630, 17206),
  (280, 0x445e2768f8ddb13cbe997d3885d005927a29eb94e8cbcf45b749141344497598edeea3a45f65657172333279d5f8b63b4b116bf300b01d2f0c850f02cf05f00bc77c9b3c02c87137e8723739b1f2025, 635, 18056),
  (282, 0x62e13f7015989a3f3dfc8a359bb9329007bbfa148ccc261bbe6f9898682d29d27912c7741e886817095cc0eb80e37e790fb18eb94ab3018f8d848c1bdc63e8064c2698a842c8994da2a8d9ab6be9611f, 639, 36126),
  (284, 0x8f0261643ae7b07033b15855392d087230a3149cae4315912e714836524b4c3888c6996d57a883dac38e42e02c7d040d4627816ee9c3fb564c331ce7e715a10b32056d5e91e3c7101969d5b8897926d83, 644, 41144),
  (286, 0xced558f929264eee5d2a95314ce634a220e1f7f9bd9526799a67839fdd870706dbfb7b3dd0fe5e68beb97f57b8515b8f27003d3190427666526d589b0c9276e49f0378d65c34c08db9bc82a5ed8f61a119, 648, 53705),
  (288, 0x12b24493a975fa69fd96ec92c0a35200372bd044abc67a4ef47d4b17063d43ecd3314f5f91ee3ce71e3bc945b1c6ec312ba848d9cf383399201838d0412ad182153a143a1c6b3cc32f0227a8cef967adc588, 653, 7060),
  (290, 0x1b0a58dc78e83e794e71144119a03d3ffc8d477faab8e7bb5fc22c30f158260953acb910052e33f13a06dcfa94dc5fe8264534b1c2494db77c31276c1314e6f2b9c984eb8d1d8151c518d91f2b6356f7774cb, 657, 17925),
  (292, 0x271bbe8285a2903f17de9f40f99b80bb5bcbc6eb2552998cd5de330115d63ccb03043b7e6ef876592ebdc634ee3346beeafe055cae18405a7cf2c3fb040499a1ef991dc7bb21c41137a7966fd82e6b3b90de1b, 662, 60844)
]
private theorem certChunk_2_ok : certChunk_2.all checkRow = true := by
  dsimp -iota only [certChunk_2, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (294, 0x388feb1dc3bdcb37ae73cacd467728f40d14e170f2abe3c45061951eda1afb651e3e8fd4b859fa326644c64194157b96fe7bc1f66e2572ea98ef5646892c36d6193198aa04bb93cca48f4fd6b8a6af60e8b6d0f, 666, 41013),
  (296, 0x51ce357714c8acf4181f402b946bd88071f9e21fd15dfeee125b7b7d4123fdac6f4fc44d623a2a497b2dff34f42f7e70ce70123c64f695e9da92ce4e8fa9c396cf71d2fef859ba1fb8d76197ecd1d59b11401a20, 671, 64930),
  (298, 0x7650937cf7a99d48bfb5338a9e1db2dd70be9e0d0ea4832242a7a72002615b5ce90386891d4c6306710d30601c98966744edcbd388e5a4b4f4ae6738ee0301f4d9cf4533c3a0ed16be0577aab6efcab6b24df8720, 675, 64493),
  (300, 0xab1e2a1625bd4d8a96f786691848534bb2331fbce50f0f28d8633ab5883086e916568354fac5e43c51aa73a7b4d980dcf8db65a0f78b3e78cb627d910539b5104784fddfd7d7deaee721aee05339f6b9b7efb86005, 680, 30090),
  (302, 0xf77c8fc5e26e476c9b8a5ccaf8c351a6cbb07adf99357aba552dae21a4a86fcafe035c52a0ea0b42736358d2d2284801a52683b20ceafb026143eea92f47ead3e604b902385062193249f3cc21038cd6e0643df8874, 684, 6115),
  (304, 0x165f02b7f3a49590adc0ca76d8d77dddc9fe2f5de249b7fd744f286b28fc5ab2af1e33d2e60f2092ce991516f85b86fca8d5a617afb219bf9b19e13eeab196a440b0fa681ca7b17b0acedcdd0f13ba2c1765efa8bdda2, 689, 35514),
  (306, 0x205aefe110e46e45a5cacccf002e39ca737ac655b88985c7dba51fc70c5fd74f25f708cef7fced9ac776cbf08c42b10cb86d08350df17b01f9cf8905270a6bb89406e232f8d2a6d71419c973e210303506807ee1a37252, 694, 27456),
  (308, 0x2ecb8e65d4e9d6b62f1e0adc1d3b945e18f3e53f8ba2803a43c8dfbaf40f1a1ee861e31fda6a33d2a8b591ddf9a8709f01d5dae3032e2b5c1a0df7d879f1eed831bbda284de520c85b0c77dc500d1011280d3f91330291b, 698, 42070),
  (310, 0x43adf3a966a9592d4779874e57a916cc1afa2f568d62b857fd4587dd995e9ea1b25dc91102252446ef2661fa2df5080b30ed9631a47d4b84024e1a18034c8c4c57c38f5b582fe6acfd9bb908bd6124fd5ba07acfee81313b, 703, 40560),
  (312, 0x61e2686774782db75c8ff93cdee4a433ee24e0c974823688b4216ebfdc254200f082d1b4c1c3a9538d153e780169dfb1eea5e71cd8c81ef7dd8ccd5404aa2a8e0717435123511155f3c98af5d39a1f43b4b1e3fc7744ac6e2, 707, 8302)
]
private theorem certChunk_3_ok : certChunk_3.all checkRow = true := by
  dsimp -iota only [certChunk_3, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (314, 0x8d91ce9d6719a19088cb32a268497474b56b852d9719ccd955eeefbce970e5fdee1334289f3137575f0a956b64546452f1a1e2ea1a98912ad748fbeaac859acf65bcb5d8e3f0312c42bff6b75d67dabceb128aaa7ec83f6c4e, 712, 5720),
  (316, 0xccc0484afecb3008c23d4fe3e9d38f87ab2d241bae0fd45de56660f09ea14fe78cfc64e1a4cf4fb78ead33cbfca21a3c833b9fac7f23870f880a78be6d6fcd898339c37540191bd94dd2b8589306464c0f819b74efe6d0a4937, 716, 36617),
  (318, 0x12821514706a444b183aafb92dc7576e652b80a6309c6beaf1aeb047881ac2466be20beb1d779f05d281ae167c20729dd2af215fbea997942e3147a03dcd1974f49d9411a4e4d0ad8a36caec42d6d8240a6dec1e2878086ad3f11, 721, 54500),
  (320, 0x1ac4a81d5f6cef8ea55a14acdf2a906ed01c669f971b7b21af35d76c369f0921fc84f5a6c5aac6c1207815da3fb4771f207f6cf311d3d0d5bd9a1f6d524ecf35269d7431b0656dba63450aa66a1418f9ed7074a6c9da1f9adfca0b, 725, 10553),
  (322, 0x26b6f38ed4b7f7b543f7787dcbaec39a3f35476ecd16650989df9cecc054943bc78cf3e59bb2830f7386e5077b9efc078892d0bcd0b1c792a9360fb120cc600f47fe1ad58687770aceef6547f760b1e234213f6fbcde1fe65dd1ce4, 730, 22732),
  (324, 0x37fe247ae515f0933059c6546c2cf76ae805d7975508b0f3071139555548cd30c27eba874f22402dfd303aa38a04abcfd1d3133d36019a2a11c586f7ce1390e326bfb9fae7ed243da018d7515ec9b254f403912adb75f2c8230e4378, 734, 59029),
  (326, 0x50fb5fc5a41b4b39740252ddbb1c265b9804d52e1f503d5d09f0f3c6923e6710b7ad801987f03d345666a1bf265d3eb787727c211700a00e046614b4d83a2f48641f840c9c0370532c17b4e7503465f1163adb40b70630acb137905a5, 739, 17602),
  (328, 0x751fa5b2ae7297fc23e11d471f98fc42944482c5be798daa64b88162c52946fc40817d431c1c82d2e124b7021705269a72e5fcc905c01eab1728a6774b825d9758313ed496bab710f630a946d46db203d7d7afdb9115a28002aa0155b5, 743, 25261),
  (330, 0xa96525d7dc5eeb9775866295757e0364487e56744148c401b955102ea27fd4f79c5e296891b5f3c1ab742e3fc09a9dd16b57b1dd95a1e5c37d8ebeb1e171fc9f0def3e308acd324168a0c6d36494e6abe59ed47ffe2638ecec06384545f, 748, 41842),
  (332, 0xf4feb8e8a0c1befa5b71ac80bcabc0bc5526553079876bd1056c57a606b70a06616508d24f59d70677f33085bb68834a260bce3cc52a9001514db5712b4fa629aae1f78a7690faff842714f48021983322beea7c740ae2057511c3b64b7f, 752, 29347)
]
private theorem certChunk_4_ok : certChunk_4.all checkRow = true := by
  dsimp -iota only [certChunk_4, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (334, 0x16255aacd07b1e6840f38b2553156a97f606092b7c41aea4f22844e685ec82daac6032855ba345565b8110bd9d20ade6a6d120e6214307f841113cd97b759fdf268c033da213293675ff64635aea48e598460ffe9061bbb146b81296b4b9d3, 757, 11610),
  (336, 0x20078c86fc675551478e480b4948b3bc2ed9312b9f77b5d5b74df4a0fe9ce811e3107f9850cd1e71b818b5011d2fbf747941fa06201171807f19ba0328ea68184056075c4ed7cb0e14f1e0b6f2e9f6734961651ab6cab16a43eb007e46dbfb6, 762, 15360),
  (338, 0x2e52f3ddb30e14c6a4f8391a1d1c45bc36dbd08ae00b1169c190395b313be641215eb773fc3ae6e773b319b4496bb8f40023fc9866a10507efb433f0fdd6a917687cf013ca4ba38c3e20d5763bd3f91b13560fbf724d887e29f6d9e6d313b5c6, 766, 61158),
  (340, 0x42ff86089ab5d9f953e99931cbffff8f90b9f8e9f64fd31ba7b06cdb5ae98d8645e4419696ded448c74044750108c1378e46b3521d9bb699ccc205687c8c9bf4f28f8bd8e596571ae7d1aa3b22f602b7372fdb686e23655e691fb8ffe4d54b4ca, 771, 23504),
  (342, 0x60e622295360639b4d23e1f3d1f0c73948964d874a6e1b97f99ecbc2a32fd6bff2c752f7c9d5e4621fb0ec7d8002b3f5f4c1a9fbe0ba33623867b18bbe5e21cfd12cd789791bb9391a2c088353508d13595465850f9f99f6536125a51e5e5b58cc, 775, 26318),
  (344, 0x8c24f1c028ea701ab475526c9ce5a743ac12a280b6909e7b1dd134f6c53d15bf5722ff53faa3afb7e1d5e1e26f38398df9f171f4189fb0823f900dc2a53d7bd478b07e1f77336745f3f88f743ce4c1a9563d8a0dfb5d6cc48827b196b64dfed8320, 780, 24040),
  (346, 0xcab09576f03b1357f23540b40e07a2fcaef6f93acdeb3f01d18e81f250c746a4297c68814e5b839f2337f5f400da7a0b19e87f425af347949ef8fa992ba14a01e1bfae1d4158f15838ebf3075d6b87ba2fb1b1620d06ba1f85c3086bc2039cd68779, 784, 4209),
  (348, 0x125261c51a5323ae6a5cac5ff36e3b8ddc5f52c794c1b58de4d3c6777bab5dc17192e80e852c15e308b81671736e4c0ec8445b121c477a34d2946c6de1cf59a712787a296e8058fa0877c65d3bef5c91d44fc01dd6abdb084b125399758c5d3e0bfdc9, 789, 35108),
  (350, 0x1a7faafaaa56fa5a7f9c92360cef0cf1ee43d9948becbf1cf562d52013855c4ef5584c6bbb60a3a161f955223668457653055e6b6ae6ea89203ddc019cb3e17cfce393be2156485cb1799b783cd9aeae0bff40bf87aca16baab4875384e76b635f60920, 793, 28569),
  (352, 0x26532c6045c29ea43ac7f72dcc4ccbb007b37917c885c33da99a45a3487277ef1f8347ac9c42f7981b51355e3cdb48adbb8d7d31dcf20f393a8ffc49590dd422763af69b9111d5cada61569988e297e22a0ff1195712272b3db63bdb4e624191c1f153f9, 798, 268)
]
private theorem certChunk_5_ok : certChunk_5.all checkRow = true := by
  dsimp -iota only [certChunk_5, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (354, 0x376dd58c2ac16f90ab94b3ff9b3bf810a04ad5490602676f6fdece6a6a642809e02341bcbf995f8b87b535c1556226f0a51d8acc5431173dd3c02f3a34069f193af60185d13d620a3b6a598e85266546920d9a3c7c98ac30a1dbdbf60a7e65a1719f9abc9, 802, 23909),
  (356, 0x502aa974e50ba7ae85d681c4e5002fd6f644c9e25aa1149524ccbfa86ff2f08f82303cdc16ab6b29b5ac0dc46114d70db77f0a32f3c446ebca62046e5f5a949b029144c086b591e4dd0842048abce29731fba01011f472721f9fe55bd9c51fa1ddb71e2f52, 807, 50236),
  (358, 0x73f1c9ca94a548dc23f914b287eb4b87db8bcc935f2e34331ed0f618069a3bd537568f57cd2499e064f34b462868167d39cd01e0e3c0ddbe7c9dfea1d3b878f3c8daaf4225941fde16b9ae8d25fcbe037b4fa57f8a9d9d4f05124f62ff28792eb8270d5f983, 811, 38221),
  (360, 0xa7b09237cdc88d3622b34612d39f89010557762fc0dfa2b3508e3638eda7be7444e510ead2689a8f33f48d439e601bdbdfc5596e68d48fb924df19c0bd63d63e19cf75d976e49e2780f2117af1afae88dee13e52e223a47188eb89ad4cd2b98d13bfa4f2706d, 816, 13362),
  (362, 0xf2874ded7277cbdf0e031a8804696ff0fbe7effa51981f7aaca53b2ea8b9e6db1c6830bb7c45301ce5af657cbbd85ea90a1487ab17aa01895fdd1d92cb5aabd35daaea08bf7b122e6a0031429e81ed5e9549665ae1ab59cfe460b774121820ac19f16eb49f586, 820, 36163),
  (364, 0x15ec473a45508dd655053856ff683aa4989c59a20eb76e499696073c6fe1c82ab76ee797b4b79061ac14e7febc5e7c55b93b56c0d0ffb5a81d9fe3b52b68302afaddd53d11d21e594f41516aaf0f48fc5f5ae1709018be7a0a6faa4650996a50abbaf747084b1e5, 825, 55322),
  (366, 0x1fb50016c2e8cc56a055ec71dadb6d3909cbad904d0bb97ea4984a595db75c45989ae6f2aebfe5e24fe8818e207caa9588d4891f8e7b5b8e701e2595a76b806b4c948870d7414654be44850a20067b8f36ed15e3789f4fa10364e2e20af6278a36125ba7c389a4bc, 829, 10867),
  (368, 0x2ddb902985b640d93152cccb1f90900d7905753e5b44b910bd761049afa4ebd2c1e191793b81e53f0119f96e871f46c753fde9d14ef66256534d078e7670c06a8ad78fa330ab93d7e69ba5c88af9d9ee81baf258993aff31ed540845bd10ad4b9f8407af2207306f0, 834, 47910),
  (370, 0x4252d9f431417e59884b874d5848d2bdc080863f648df6ad03a919d072c3f70c4633438f09681cd78a54df409e82218ead04462cc62b825207dc9c040bbb09ad7d326ddd076128778200cc42fda1b206e8a33b69b847118a9ea81f0d56e44dc74c8ad17fe939458914, 839, 33424),
  (372, 0x5fec6618f84619a9ffa86ed2fa064d35fa0a605bdba867734a48acc8a76f6ce90d093132d2a4be345989a37297c14fa3fcbc56b7b07653845c6416e72ce934f3e08d9b9c6738d848e568e311b18c396664f3f086e286f3c798f0e4600395d0aaf2eb01eed7d9d0240ba, 843, 13070)
]
private theorem certChunk_6_ok : certChunk_6.all checkRow = true := by
  dsimp -iota only [certChunk_6, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (374, 0x8abbc13c527294c971e15745d36659de4ed5abb0160897fef3cba65ac1f0b6c7c8c77891b4730662d7f7856648dfb2b21601405a6808a0bb81dc08266b306f9dec6e45292978b228ab88aadb066533a7a960414478fac8a7d4f2d4043f49c2fc3d3a7006c54579e1e188, 848, 33960),
  (376, 0xc8a632a8346ba9388cb281dfcfe5fecb1d18b79ae0f42a9cb55d1cebf969d664d643ab0fe8cc84ee22d830115848f003f2a02193ccbe912bab984add69c821a06a3fc79d0f6e459c01c341fc17de7fda70d0460010e7ae59df24c082553d628d061ba8439f51171ac50a4, 852, 22225),
  (378, 0x1223296596f717dc492a74d191a6a9709d407e4a19c2ce411d11ec05e71502c10d9ac6e2021a711f68919d5fc2ecfcad63f3cbd972e22be3b7b6b0130e29be7639a542dc0dbae0f75e40b75f2d67ba891afc6badabaa45fb7dc6b58ae5c441f36d57939d2d2ca60989cbcbd, 857, 53124),
  (380, 0x1a3b5fa571d68a291b58a193fd6ae46b8ea1463968ef58f052ac72e8f7c88990e88ba06770bf18e23c6e262196c76b51eaea8a52aaaff7a3fc1a0833e772c3e26e99871acbeaf29522b32912069f5b3d2d3bfc20726cb18887c7231f4fd1977b77259e8bac9792d0306f4a6e, 861, 37609),
  (382, 0x25f06659597df348bdc3c78b57b8cacbb194bdde7bb54617634636a2755c95948b92dcb773ca0e1b30b837b9da4bc69a61e8b593250323f5e6aa253c640ea1f164853b61cc94e4d0250f6f77517b6e36f803529d5c8452bccaf8697f3110b58bf54523f4adee02ad2f2a898d3, 866, 27060),
  (384, 0x36defa894ab5e4e6dab49e0bed480df6837a27cee907768f0cef9b215f32f4df7f35d80a9a83cc76a9b1a7c4db483ac4be4e312a01c893568c71233da809ee54f195ef59b14813d88d981a3580d6e4188dd1897e6ab845c50b33f25907ed85f487b722a8f18a9237d2ac40b0c7, 870, 33829),
  (386, 0x4f5c0d0c6977fefcf87820c27ba6fafc7027cffdc4247fe9195702af3ff93e9ab31209987617c203fbc42557815d48069b29bbc045984d337d55a13b059190427a9af3d13e85f88fa7328590c904405c43ad7ce8333e97d8829ea91d2dc221b19352b8edacb55d6969fb648096a, 875, 41372),
  (388, 0x72c6f7db3b75674878cb2c7afdd309efb75028b06d08f8be2b39e3221325d8fcf1b91fa17bec9e35445500fc8f6156f2b967223369968b95dfe834a473bc545f31254a15c2ff6eaf5debd8220f2397bc1e7409c2a8d708bd00c5ef44762bed93eef5e6ba8e76d392248ad390cf70, 879, 2061),
  (390, 0xa60063c49b4a267f70fba661d7ef0fad2d083e8e6e03700d0d85e139b76dff44c9c5aeecabde1ecfd22163e08e63ad9e3cd899f1957c8ae5946bfbe35a2bcc97c60b52d1ebf6b8a86fee81c7a4f16d4e7cda5235ed4d35d74c34ac0ca6e700406af5b126af2890e8582b462d4a0e3, 884, 45458),
  (392, 0xf0163e479d32cf844005110de50feb52142d2b3934a2263acf123eeed85eb82c9424e2f950c8ab3eb025cd08c254eff85d5e730025b304828c17fc68da4afd00e564ce9410f224d0e6523de14c5ef42600bbf775295d79eb702822701ab35de8f0c22f69aaf4c7c742683921fb1209, 888, 6147)
]
private theorem certChunk_7_ok : certChunk_7.all checkRow = true := by
  dsimp -iota only [certChunk_7, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_8 : List (ℕ × ℕ × ℕ × ℕ) := [
  (394, 0x15b3c6e15952eaa54915f89b9086679372942517ecb917ee3dc14bf35ee8d736315f70b93e0bfba69d67b20afdd30df47808619b6878ca3dbe843413ff0f2c34baa51e058d44311fbb6daef1f4e33e50a47e2a8c0c2c7cdcb7f3725c8f8a9264ad4afb622bf6b174dfe19665761bc988, 893, 46762),
  (396, 0x1f63486680a10d02496052eef019d47f48cc92587a192b19afbc71a29104145f5615e9413bcfba7aa711e0539d670bc5081d80ffa9e00ec05d517ed7bd5962a2ffc4b8790f9ebbde445a91ec1a7fcdf3816d0177e0ade172ff3b7106a04b263eea33bfcf06c4d16eb1376079be2b9ab48, 897, 28115),
  (398, 0x2d65602836993b87138b41941c73bf99f51f8609235cc2ab4a3230dfb4ceac3141159cb34778a19e9bfdcc5390219280392dcb5f8ac1f2b345250e585fc763722c6de0ad87b5656ff5c2e03b610dedc13bcc1d69cbf2c67760ffec762d89f03d9121a3c36f785250f0381ad9a930cdfbc3, 902, 582),
  (400, 0x41a7eae58ef3190f498cab8b578884a90a001e590e1a82d043071e03707d7ee57cdbb5400223e9f46429fd3958153c189d347f01da58c919e68e729e6d47fc6b7f8b202a4a0ef209854fc98940b3271a9503501f13fc4bb0c85a4ed01e8469b6e334e0d02210eb151b936093441323e3260, 907, 10592),
  (402, 0x5ef52daab3ba9fff061a881eacdb4a9074615ee035a7d03fbd274c79f93c27a8696efced7e9ab3d42a6c223fd60e9c902e27d3ab3364e05a58f7322dedf6ee1bd0be147aac10948db60fe5ca8b9162e1ad1de4c07700631c9d9fd326b245bb981892c5e82b812c45feacfc2be7843230e7d1, 911, 18358),
  (404, 0x8956339a5b68054a1750f9e429ad739539dca73e2a3108754806c14c180d76776574e302241c683ef60983d4a140c03b0ceacf7cbdff8ecf68cd91fe1e3e9fa6c2d37e5e0fbcf9bda4a845fafca29cc5843c4eb54216139d25526abe86c98886a1835f7e4ef4e7a152ec921c59b1385fc3998, 916, 49480),
  (406, 0xc6a1122da7e07be70c9f98a9c6cd8826022c3e8e2300c6e8c4c9abd3f973c959b3aab944bb3bd7b6ea954b332051f7e975814f52bfd8905526406cced4ed8e65f4e2830b75cff9302f293980f3e48def3beb6c8d76beec8baf82d5435e0807d7b723ca4a6da0079d3e71a523a8ba262d1df680, 920, 2833),
  (408, 0x11f46ab90f0044a2baacdb41c8992b36930cf4655fd75535256f058d8a92777f56d84678d5fb75433e0098dad3e96431d7de14c611eaea9367df0455ab56fd4e72012c731467af6cfffba37320283e29aad9901da35fce5843d83ced39c6a74a7d105db0902efd41b4fc74c94bb2c316d4fea2ae, 925, 25720),
  (410, 0x19f7c4537723eb7ca7524be029c106b26c8878f388fe41dbc5c9fc9bb6e993e047e6c80db2f2d6ea47ec1e5d4972046895e68399a24b8b7bff9715e795e90fa9d25db550dc38b18e2fbbf0fad1bb3d3d920b751c839598b0defc9bccdfac0593a9f1a7f4aa2b458fd8302748e070cd0c1cfe77528, 929, 3369),
  (412, 0x258e9ee34e1eb0676014b5739af9e94bf4bd5dcfdd4b52443c84092036489884fc0d9aed9b15f4b8ca5cd310bf1d6bfa56d54e7069f06fdc8233bcd8dd7390f3d1082afbc23d8684f30d7a87a53d3c9346569803aac4c6c012a8794e0dc1f6a6169c2832d9aaf42b7c3305b8c0e523b70fd3d3b2d1, 934, 40788)
]
private theorem certChunk_8_ok : certChunk_8.all checkRow = true := by
  dsimp -iota only [certChunk_8, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_9 : List (ℕ × ℕ × ℕ × ℕ) := [
  (414, 0x36518fb3ba737a3b3ea2aa51f5a2c71dbbd9c3319dfe7e0da7b10856dc8d708b922945a322d6920fe515b184e6befa8d37fb8479ab9fca2484e8f1d92adf228703f49cfaa50b740813a4d96227f6859ae989f55bac3a71551a7fd90bff569cf6c627e3b8fb81823cfa4ddd7f2a321b83b4536cd1d19, 938, 16773),
  (416, 0x4e8f8521dc876375dd8d715f22bf237ebfd6596aa1bd18fac5148a96bc7a34ad84a95764fa393ead1b84d9764e32472604667ac38fc117557764526731d3d447ec09cf4622b7b00a014709b96c0b8f974ae788f8fed0a0584458b1f889b2d77efa14b88d20cf8286c8449b39ac73f647e844201339ca, 943, 7020),
  (418, 0x719f280f982c297dd991fd39a7f75be7124f0834a0c0566f3668110c5806bdb500434077c2ac05b451906682df884ab6f4b74831ab29cd594bd6e74e14535e59c64c532a834a76d54b970d8edf46775e9481f18bd33835ed661e01f3ec7b5ec6afbc6fd7cf48b9f7ecb30214cb54b412db47d67b4eda2, 947, 42165),
  (420, 0xa4548f2a63f9685dcde2448e10a879ae486ab03e30614b08bd5aeb173bdda2b4387927791e864e848e3053fe00281a2ac0fe470b3624a21a69d36a9b7dd1cc32bf48ab0fede9e9de10b0dcd90eeabb7c352c2a469c92359b01c9dc3a6c129fe46291c50f6d78272a6921541a909adee2e1a946da157037, 952, 1890),
  (422, 0xedab79950dc493213a35c50a2289e9b8f3f7d7131deb28c4cd229a3505969a91567b3ffc1c3a6273b31d8c9187d4268790fd520a1fc951fec165ba5cbc0be37ce36447d6fd82be363ab2654d52b40eed8b8b03e81c0cf1ff5bb8455bbbe35b32f1c9900571150ffeffc0260b369ea0e943d10f6d95f2fa9, 956, 10397),
  (424, 0x157bd826eeb5bdab908da72f247cee137de5f9ff931be70927a6ded79c6e92dcfe739a94961aefa373de89288eda75fb6d57c2f24047ea5610e3b503ae0ddb051066398cb7fbc3f6acdac102206da0f4aa853d86ae617dbb441fecbc1497bc71de3f6276e9d07d4a2495795f895b2932609e98fc59dd47f59, 961, 62282),
  (426, 0x1f126351e54e19c487589d422edee4abaafec5bbb134fe065e07e948004db5faa89277c66cfcc2f87046de29dc2264a624bae1c1f99178a2164b2a40454e6d43fb463d1abe910cd39be329ca78437e6c3ecf9cfc66348b9e538c626880be71a4fc04298921e1b928f65fb144a698367e9ef33a44744dbcc90f, 965, 14483),
  (428, 0x2cf060c0c00bae7bbdb10a85712b21a03f197721ca4bce2ea557cb53710fa10f95acb2372f5bf653d99bcdd777423ecf6241b82373abd5f2fb3fe1612025beb54abd4745dbb07ea49a28ad6db2b01ae795461f9d34397d210bbcd21fa8f34c67b61d8e985d41c8aeaeca33c5542f80183fb8005863de9163df9, 970, 20090),
  (430, 0x40feb461c27becdd3e7486639e40349705306798adc5b8d966af71f1da818dd658d5bceded001eacf543c55832a7bc2fa88d770e851e20049274a53f382dbc6feeb30c8797f9da65a0d3a4458c5ead21b141b6f04bf0a80eaad2a9eabb1358d6a5499c8cc94b50e1c19fe6c584e427b5213c3e0e715e91165697, 975, 28608),
  (432, 0x5e007263b5001a68217e42f5c522c0b440abd67d10518123dad10d0b1744b085b874fead96dcaa78f6f3cd181d8397977160ab8ad32ab103946fb2c1356066ddf91831d14475195867630bde991ab7ca5ce06307691ded43b03bc986fb00a71920f4ef7729adef0a7d660665e22a595e175206800e5d825eb1dab, 979, 41686)
]
private theorem certChunk_9_ok : certChunk_9.all checkRow = true := by
  dsimp -iota only [certChunk_9, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_10 : List (ℕ × ℕ × ℕ × ℕ) := [
  (434, 0x87f43f7b2198a1d7d0f9da68b94d6fe15659bdb1981ca6bfab50ee4d8a966ba187baaee2784ceb44bb8197dc59be5ede0575f85cca6beaf91b9f37a9f074b9fa93c9bf8abc81bdac176097f95c155f96c3190f49626cbe506021e853d24de4d0e94578b7a7239347d139c6c26c8b9c8dabbf8a2c353d548560e1a9, 984, 39408),
  (436, 0xc4a1267970cbeeecb22ffe150edbefea68e2e47acacfe206335bf9a21bc81818ffe75372d86b6f1a49ae1552d3bf8ebbc025e14f14ab2f5b89b31e1e1ba4bbd10a106cef591ec32a542d10828e8e87b8c825b5609b73864844c8a0ed3897725b72362b31031a2de5b08a19677145536c0b5ceb8e8df81d293fd5194, 988, 50273),
  (438, 0x11c62485dbae7c54f4ec063624a9967f6b6666cdda85c4eac7b5f5dbb8b5a51c4d895a0f73b040993844bd95637f57f2f81b5b41be5c60b2e066e2ef35ecfa8e276dde699d2d56804acb50e498f2bbee02fe12d9580b1a1661caf3d7a7a7387fddb5afbc902178682800252b6cb5bdfaabd8336b0dc6d3775748e75d9, 993, 4568),
  (440, 0x19b4d73f187cc8b617721d3ba47c2356fea913af58e82bf882215a76f9b8c049f000e94a5b0453b4de50dfe469f41e9589c6de3dcf9892ba981ab82b9613fae6b8f4e027fcf20ae87a71e7abfb3aadf5b8865f577d83ccded599f57af3db7232208eaee760ca48b93e3af622c1140db4954eea788f82291f5fbb73e1ca, 997, 18505),
  (442, 0x252dd36e0df3daf3eb8fef27e33a697df5221c6f0ad934166d71dd6e3ee56c29d891df83a9d1f9493be8511cd6af52eafa4275c184132d02529a56102cdf22d1a2daaf8ed67494cbe661c018a028e16d947977c654905d153ebaaf37afdd105be08387b183d1b73c39df624b815fa1a06f18d4a28cb840f668f6d47800c, 1002, 64020),
  (444, 0x35c5915695e5382d8ae998e223d1a5fa54ef88289a9cb687b10e5b4f053a3a91cb1b2f628d35f50cff68cb5b0f815bcc890ed0aaf82455c64e0ccb03adbb2bb882288ffd28363023ffa13e09ac1b745426d3b47697bcf09875ed7bc587b956cf447b23c86fea0676c0abc6b840d0427f13ef4415b429301d70889f030b78, 1006, 11705),
  (446, 0x4dc50c58de53a4c4f855be783039ba26aeb1a49b5926a5f2eaabea1dcc9f789f82e4706ecb8a29d5191296f9d36353e14597562e161582c814d76decda8c60593caeda2bac62dec15bcc3088f487cecbe0b7259605709856371e37f37d9ce3a53c21c2a1f68fa6565d05117daa323dbc3bf5218cffc0732fe87047517617c, 1011, 64556),
  (448, 0x707a52a6cf9ab5e023eb0d6a010b7cb05c75027408cfc849d0a58dec650bc98230be15245a44e04ebafe6649ba981bfe12d17ec5ae688a17d1c8c68796e8d9336830622d1177108e002ac1e9f9703aee5912d2480490dbc89be920335dcd0bbb7c06ad2b632130e46d7ddc194fd0157785a3962bfb60aa37ec5db6cc15cba9, 1015, 4437),
  (450, 0xa2ad093278aff657cd60013a6d9b7e632a3ef0b5852a6b8386ad0c62d15261004f38c74cc71aab33b69cc6784352deb1726294775ed33100907cf706828735fc0b09d59f4fc1ef17a663223f91769bfc9c4311ea9a7a635abcb30cb5af8598e617b8ac596b776395002127f6929752999787a2b27bd984740a713b7b35ae2ad, 1020, 57890),
  (452, 0xeb46ef9dea409bf8ebcc85d2857886aa2873fdba70f00d2fa1423c6b066ac5d155176068a90bdd586e325781ce9aa55ab7e5c03c3155f7f6f2d6021427cf1062845b95e46d6ab25fcf1ac16882a31e6d98aeeed347376f55c38a0b05cd0da6b36ff7c24d33e4860a0a2de11090d8c70ede7b994ab4088cdbd44e0a29b7325924, 1024, 58989)
]
private theorem certChunk_10_ok : certChunk_10.all checkRow = true := by
  dsimp -iota only [certChunk_10, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_11 : List (ℕ × ℕ × ℕ × ℕ) := [
  (454, 0x15447993b8c24009dd40f8474f761ccf2cadade5f969a3f7447dff93fcc9730e48d67bd8e078992224aa05e2bd1cad4dd5f2e8bbe79a3f909a266c2d17c09bb71ea3b402311074f7f43e735766b07d88bf7676146b61ff16aad86e87742df22e5f300b8c09eb8c145306b3e3d84a6681f958b29d899bdff6deb6a60f293e5d3104, 1029, 42994),
  (456, 0x1ec24eba25d4a1f1ffeeb135cc794f998ee527fef5246fbf113e71da1db69f733bcc58bdafd8e798a60d2fbaeb513165779ccc4f887289f3d0e2b54a00e579bcc261474a0ae60cb4a0814f5428d52d2b6772ebe0095682997a4580aa246f5e76cc4775045499f9d1a32fb61718b795ef114c08c321ef9551218049e03af983637f9, 1033, 63075),
  (458, 0x2c7c8ee21836fa69efb71bdc29da9518e086ada7b0120cba383d8e83f17e873c45709422f5babcfc6e96e2afc934e94285a1c9e55da83e7893cf137674a312d1f4da015783b97528e51c87a3b0c2e16224be34fcdc3d67ff4c1d26018fb56769a66eb12b5277141a9a8dbad40bb676e4e8d6ff5446f996821c9c1460330e8856880d, 1038, 11226),
  (460, 0x405731f96687d86cfdf75796679915d05eb6137e6eb5169ddb9674989968505ce281a3b4ef9710b71b7172cc3a5f641db27a48c872b0c098d0eab8f7104feecdfcbc3e65943216d199b0cbe6ebc0ba57ce87988bcb5b4c7e797ea56393f33516197e14813a0dd57d970caf4b72e551ef29d33980b638eecb8e923add3cfa2c385abd4, 1043, 14976),
  (462, 0x5d0e2dd9de8f138e43a252882386e517aa34942014902ded38d8b1e17c80342baf041b8742048632f69459e9cb1fed3edfc4a479b6acc21b0c7766e1cdb4914e720c95f0e3603998b7509098d12b45e992709af9686c2bb261859139746fdd4b6e30cd20b99b0097dbd5b4f72079c856934c3560e04f0845dbf1aed849c772bfa9b370, 1047, 54550),
  (464, 0x8695db97aa0859464b1da6a1182985173830f8234ee3c23a28667ea8efffcf061fe7fbdd712e5e506a72eed08c6e1b82d550f106e1be5fd0d33cb4e86eb221034aeb606736e163055db8b1d6fabf2d24fcf78ae7c8dffca7d405e959bc57fc58864bf7440534f2c623b8ad5766c03d8cc3e9b7f313ac6a63775185bb3bebcfbd4221da7, 1052, 65328),
  (466, 0xc2a66220a41d055471a4eefca79bb9ff82aef851fd1c3b638c66234218cf2bdb9df90d9c730de07d275e89f3684c3314b61ad6eabd82d4ef01781542dd0552622f04dcea1df0488bb1b23447a394cf8067b48c5af98c0e5c618455a9a7011556362d692f0fcfa53d0c1b7357a6aa45437bb2d6cbd1e72a53e0def25dfd29e5227470a570, 1056, 41409),
  (468, 0x119855957e9eb0f6e31ddc13e232e8e344c6075c3944d5abf5ebaa941bd7f01fc889dbb90a8d7dfdf17d3b66ad1194fa7667a49fbad819d9bb2e41dc1dc82c8abbecd51da8c09210270305b87e51b49dcd8a94ebaea5acdbb13fff7b91d2520685f35de077dca814f8eae84266b14e6ba553c3b606f562eafb9f5173f974b38676bb7f03db, 1061, 30488),
  (470, 0x197296a745405b3b52deabffae083dd56aa06d5b170b54a30ae5f8cb34b03e3ff912d60030e9e4fde806dca523cd2eae9937a061e09a81cb818965c583a2795a43b8ce9c0fd5dbe8427bce668e2c178bf4145b46e1ac8184e6ef8d76c164e734f6f76f51f8f00e671e9705dede70f4333a5a5c9b90996ccc097b7d88e5e1b1d62c78bed2e0c, 1065, 5361),
  (472, 0x24ce01701e3484dba3c697ece85cae32b6fa58fda2db2a0ece01b9f5e298975fa434eea5d44151fb8db13b15e3e2006cb188ff80bc2619c9b81a2e83b23033c2da035b51b1594c38f87dd46132f626962124f7538e5c65a3d8552f02152a0751e76e0c8642bf7ac39dda4f383aa9db2414fe0847cbf80ff4f253a971c1d2c67b2251d1fa2c05, 1070, 36260)
]
private theorem certChunk_11_ok : certChunk_11.all checkRow = true := by
  dsimp -iota only [certChunk_11, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_12 : List (ℕ × ℕ × ℕ × ℕ) := [
  (474, 0x353afbc68682188d26bb5e95b88f1aae7c4ad28c69f74efc35266ede2e832f08c7c94adc75f625b453d19c55fff184dddec8698dfddfb14c51f68eb49fa80a23418bfc12aa3c51f44acf6d2a9a59cf96d88d210ba8800da7167b8f4e56fdb8218bc98b09b66f74133dad385df49c8df9923217f521087777595e56ecd9bcc4b1ad69f61c987af, 1074, 59609),
  (476, 0x4cfc9d62dff0dda2d4f535b70e62f46aa3395a21a6597a679b032d2f611ce2c057e53e827b818e1b5e0ac3b619cfe4e48994879ed57b3fd52c0f4ae4fbe7c59bed221bb624026afdaf076afbaace563f27b92dab5633612c497b7a6dae3151e26196d4acced006c13c73857d09f853f935975a83fb8bf8f3b011c70bc04e4c3f4df04a75afa895, 1079, 1420),
  (478, 0x6f586ff4021405b2386b0d649ac6a5506f42b253f2c40f152750e702d57bcd81687f8c71c3d43103835605949d5db55537dda5f8e5673c8fa228642af7e47223ac09e532438ccbbee774acdeb062085959fffe465de8d30df8ab561d2c87434791e59ebb0aa7b870bb768856eb0a86bf7557ef6b43c3692c4137d11f653bcc21197e3d1fa2470a7, 1083, 23525),
  (480, 0xa109c6c310cd804d252bf1f188fa7cb9ce338eec7e00db70a7871da197c384d424fad1eec939fd91716a4bae93359a10b745b30fd292b155057b3f822942f7ac3a1b84ea05e682172b0af846b9eea12257af7aad7c6c99644b45f32de899e8ed4bf402e6972b914b127d4e158275bfeff44e8db60b06949f82885040818e86f2dbd8ae7c3c330278, 1088, 49852),
  (482, 0xe8e890542529d03b7b69b373c31834a6b5b8a52899a8f4adc0bf8069c80cc6b884da47d4a4790b1bdd35c41339835f708839959951937bfbfba82a901c683fa68f76889323297100ae90413b71aedd7c3490aca3e7e570d9420cd682cf3f2f9477d9f33346a6cb8126eecc0f8bc21fb8becf632a1aaabe21a96c950860dca368f274ccd028f3732bf, 1092, 37837),
  (484, 0x150da9b4320125843c5095362da6a0cba6137b26f4ad556df2ae5ce98cf9d1de8fcab5286038866a6525e052061354772905697791da61fa51ff5df17bc572a43f16bb78afe52b16d45f6eb689dc4d9e476947a1c004321dcd726db35206fafa1b68254c3dc39238eee7961baf98a6434787812f88aad7f2fa38702f9a3831aabe7336ccc7667f5c4bb, 1097, 12978),
  (486, 0x1e730885ee05eff1812f81491aae80ea1aa3de577fb46e2ff06274d73a8c799e423019284ec0f1dceec88bf66beffed9f8ac05196c618f2c314c852db6993c1be889c1f437f0b8140e85da00b77207ff0d10139b0bdc828edfc1f54a8f3e1d4c34e4146644152fe923873ba0b839ab3ce8191a925f78a23115e663b97452714b8f3bafe0368fbe3e7486, 1101, 35779),
  (488, 0x2c09e7831c85b6d47c5299e2fe8d4f49ade214214485716b3f0d759ca77c6280fe222ad05d885202f3fe56e4066a95532c140aa89df5e17c8c871e60b9a204a2ec4e2c6369ea24aa6e2b62999f35cd5f5ea1fbf06bfd453cba2e37f164e09cfafd8503d5d3114eebe8ee2b5c3cd93530196ef7a62aeb944dbec7554d8f99a1caa077e384228f1be91a4a7, 1106, 56474),
  (490, 0x3fb15f4883fafc6bf4be0c772a8591d5a968a8589ea23b7263daae62713fa77e77eef3a20e1c67bfaf1f50dc68019390961ef7d6e7836e29b1574930189dbd6471eaf7458fc316d50d359de3c208037094c55f48dea1906b83a590f8a83ec727b607b9ac80a1adec9590b7983b1c9257afbbe2b5948372622f78796da729026263059458781921d022c81b, 1110, 12019),
  (492, 0x5c1e59b39b0c1e3663096efeb3e35e8e20e971a7c1a8c71b169414d1384389a6b0c6c022f4eadcfb8ec3c6e2dc4ab57ab6ac310cfccdad2bc62a2ea7d8e27ecf08d936bf52547d9fa06d1995209bfdd29ccda7e4144dc88e1c834d8a774e58d9594474759db8d9fd6d2402d9cb333dd62e1c8831edfb707fcb4d4f861769f28d6f653b3916b56fa5195617c, 1115, 49062)
]
private theorem certChunk_12_ok : certChunk_12.all checkRow = true := by
  dsimp -iota only [certChunk_12, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_13 : List (ℕ × ℕ × ℕ × ℕ) := [
  (494, 0x853afec0e2b15d8d5a8d214a25dd6df57f51386aef1feab890a04d700b3a88ceb82709a41d7c03728a183883db5745dd9c9394df52a8fa18221537403a2b11bc2fd2cf8c12af9de84b54e90acb6d7a028d14c416e93c69a57e0cdf8455793cd97455045a003e657281ff2b48980a0dae654e8a74dd38833fc9239d788462ebf77fdd0011f462a7ad1caa488e, 1120, 18000),
  (496, 0xc0b0b7daeb778c6b57568f50fe13f3311a4328ffbf4afc48ec55f74229810de56c83d92f76a382bcbacd4439bdeec32d528dc02ebb8719607faf50aa8e86c9ba28d5b1ced0c340f391ddb952830aa5cb2b4484cc77514b55b1e1c71a0aec30d10a85bc2efcc5ece285adf4cc8d915b10320923fba351286ce939f3027981c65b7d47bbfdd2b3d5322a97c4133, 1124, 55041),
  (498, 0x116afcb499a7956b64e51d6fc3ac0e2b632f2f936a53dc8958725b282001426b6e48220197a316bbe20182f6b0ce1df6c3530f943ac7147b3ede4a9cc412901d688bdf1cbb7c5b52cba56be0a9909a5b4741d452185bd7553450d5bb1243ec8842fbfd925e3fc3b68692f1cba8f62f9d652116486243c194e384f487716c10b404c3ce66806b03c296d971a327c, 1129, 17000),
  (500, 0x193100cf722a4153324555050d7f91e248d2de7d375a6af29a7ede530e16621fd68b872ac0746712fa51b63925d5143ac90e77f38458cf7275e167b6c6346032063ba2ab613f28b1adc0dbd7ae4ffeac55b4ca46d29d4f8fe5f30d85cb383e32b3d59254506505cfdb815b8c54361054fef91a619f42f960c001f3c821fd7b7d6f293f7ffde63d840ace714f9ae6, 1133, 2494),
  (502, 0x246f26668df9e18ffa9aa4fcea307f07d77180b0222fe023f4c94149505bd7fe3a96b683243ce27c6bc600a1d9a60fd09a89bd1dfaf2fba8619f190ed6bfdc5e7b1298509677de54cb13380ff4d42c5b7d28f8b3bbc389600288408b7c320963a397e9e39f0208f0af526db0aeb27baff8002e98cf3880018d46ca75181dc0ae7772b553e03bc8bfb826e09027268, 1138, 10436),
  (504, 0x34b1cb61aaae31d7892f969f17e01424af35b7f026c57a52d71a260c46606aba6cc529dd2b2ff505ee23e1589a64aa4140d5554c98d70502dcdb349d65d05ce1800684b83e4640de7b69c4d38dde507cf886b6fd60fe913ff1224d3bcf974e259b188c2603392fa4cc7d2738126eac1b05b425675a96336894a35bda39fa5dd4a9c40942e2d3da382bbc203f412b96, 1142, 48665),
  (506, 0x4c3632feffd1b62a4093259d5df44d515848f64bb2b7484eeac815f44ed6bb77506a3021afbf0fda51d1f7104ebdbdbf7070fa0545a94eaeaf26964958eca7d1b341964ac3b1b0051cd2a94c3940ea9abb2d97b1d8fa8c755b69173c570a9a7bfe7364994af252797bc3473358be0e87d01b8b1200c8f7b83b87b9bd7e346023045c4fb09863bcfcc4460fb735fbac2, 1147, 60788),
  (508, 0x6e39785e17ecdc28d07c30cee4d46f960bb6419adc932e3025be373e981de872a77f3fb88cb2ec66944f1510010510d5fdaf0bda8ea31512bad42366b5189e2f9359adf2e787e05b7117804b7b3d73249b22d91d0030b0af73e481f2192e7250d98412de5b7284a09b915366673b35bc900d848a371099b37e6bc1c6cce83a0494c4fcbd84f852cbefdff507b73c7c8d, 1151, 33445),
  (510, 0x9f6abcdeffbbc7495fb948fb67594aaa540b197c52a30f18ee8f5b188158a2325ae5b57880cdcf48f59b7a49378b4937dddc3bce0e1e90da345098592d0366439d906e2cad885f4b78ac991b40130adf75fe1ec3f9c6a877c2c70a55d646c880cc59e074aa66ec929ce4061ca83981abfeecc1e2a76a246b94603390b2c1116d17426a3f5cf5a64a3f41fab080d614f23, 1156, 25948),
  (512, 0xe6904bd311b8925db94b224979f2c131b31c23e1e136f5146f4e4cb89f2703a7f78b6fe4ef25bdd6e307f3836fa3bc7ddbdffdd27015cc1db0ccc12539a3779da07f1f1ae2fb1686cb8da517a5b33b27cf23886f3dba1dec8ccb8ae1c20cb13f67a8d21e2a1958f5a631120e712af5d835bddfe5b211972eb57410aa9e31683b095b5a82f61784b2df9e253a2b5a9d5486, 1160, 3213)
]
private theorem certChunk_13_ok : certChunk_13.all checkRow = true := by
  dsimp -iota only [certChunk_13, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_14 : List (ℕ × ℕ × ℕ × ℕ) := [
  (514, 0x14d76718927dc0f54df73ce58afde81473d232ebbfa7255642d2c0ba3d401b14bda6f92f039a57b3a911552b9d92052da82646df11753a750d0411eb50fe38cc594189f1fcb1a9a82e2e38dd8f31db1c4e1160145dea39192786f314d23e8b6dbb161bf85630f81e567f179a26d12c072610370f3844cc8bcef11b8479fc478beecf9c34ad1ffa6de7cfc0f7943b9ffc8692, 1165, 30034),
  (516, 0x1e248ea1528a8201103b47feab44889e33001a418c04b9a0f95ab78bb6d6d4e0c0e10fe815832cedb2825a7bfd6bfeeee75631f63bce640bd9221ae29b6ec0a76706d5f9088f4d9cc8465bde0ba5b22f5d038ad0d3c6e08920cbadf78dc38b5051dab4b402642da0d7e81482fede849134516a8a20423db2ce8b89e982f836da70ce92e58bc28a4625859430e297b870e8598, 1169, 7299),
  (518, 0x2b9867a27d45399a81206fc5f5f0306b2a5e5e049ea8fa3b833a6cb08ad5f293bddd1d7af56506f620607cc5b91034d17c86d8d7f9ab56b37da8d2f723e5dfbb3ad3fb0634516a1f2c51cdeb673925784bdd6c4874040bafbc5c51f993743913427c15da3e42e290825e1f06522f1ef5a8808b921eac28c5b66d794f910c049b2fa3b9536e451bb1509c63f705a86bacdb5d8a, 1174, 29034),
  (520, 0x3f0d37f6747c143168f6f514a20d24520428ae90a0122b9c296d372a828b447bb7c6205479a683bf439e0b203074c048ac389f28926fd072e2728ce5f3b54a09e185cd5357fd487e59a308a3a660c6b16ca349d74ce7fd82c1c0ba877b0f0a6fdcd2f42b0ae9b893e3a276b26765eb9f0b35b77097fe7df56d318a542bb355d74699b68ab12ed3ded18fc1c8c78650ccc7589dd, 1178, 56115),
  (522, 0x5b30efa7b2ac63ce5e1ca1e411faaabade2b23ea1cf43bc2d0ff6aada34b0db124fbc69472a19f3a55af1ab59785911727029a89b505ff97fd4c7e9a17151c2d22955ba0b688fa9b595b21caf1b9ac5ca8aa1fb918d74f14117fe35c28118cb35e53e3694cbbdb9ada0148a65ddd42578b9153dc918fa4674b87a9e8280c1bb3b72a6fc5e7a73d1c3d452c84c44ab00834772534, 1183, 1734),
  (524, 0x83e39fdf64e4c726a100f4f3bb9d6613ef5dad0a045f73ced192281ad035f33db21e8b05eabdc69b1bc0a53f6d5fd9f71dbe3507a2d40325e4bf5727743cc106c5e4aac67122b4cbd37a38dba858a9c212abf8025ca4a141b260d32f692b2819160785f04b6ccd5cf0f672b1e1ae957147989ca24f826e23e59e605bffef47aba73c1b3a2487ddf8b87ff4dadfc7f6544da15c4c9, 1188, 11744),
  (526, 0xbec01a822c144ef48fcfecf175ac697af02dfbfce8729ec4c0ea134fbeccc588163ac6601383faeb08f3223027c3c1d87e0628694a36aca3f97f03c5b87838b5bc0d05d3ca313fd6f5186aff54f59a5b60d8e3bd69c225444a977bd07320cabecfb159d0262f7a57fbb202f1e78090c6dad944f29001a88183f2b79c59a4adbd8339afede8b06f4eddabae638c1c7dc799d79981f6, 1192, 49398),
  (528, 0x113e18b2e6cb380a2606bf9dbe41a70541379c0601ba5ba3622f625eb277001529313911aa397e4056f3abce600890a8cb6df31792903fef319d43fa800cb102c101644a87577fea297d417e429c45c2dfb559710f9f0f8d14086feda263c0bf85a6032cd6d7dec088160c3b4b9da7ec14865d13c02e363b6ce8e1d038bf0631aa33c1bbab049b3767234f62606aa6b7f71c9c516128, 1197, 50632),
  (530, 0x18f013ff8daba9bd61d8051ff7f6e2450936cbc934c4b897ea8260dfd6bc22a42f1925d67ebc8357ead6491612a1d04a50b68e030c3c506e41f14e9a56016fa838f7204e826790656e87fd576d4348ad5c67bff934061f960f2e32045244cb17cd0da2829e706d9dd1773cb656623896e56eaaef8f26f6e6f39071acd0865838cdab6e2305518275dc8cb1ed4c3d6ca757623d865381c, 1201, 20318),
  (532, 0x24113fd4e5653a18aa337fb1864d84680e41bce5d0c41d0b52862f855e934614c64772ccc556d414136c5fcbe020e366cab02df5aa52beff505abaa59caa78bf070a986812037be6e211ee2b3a81f8e6b153a642a59a8e3413c8505371ba423d945557b26ef4ae8ab1d6a651be0a6bb8283e060e15f419dc4c84cf66259de8c2fdfa58cc0a5b7393156f783fdf60bf253777b6679a2e19, 1206, 25336)
]
private theorem certChunk_14_ok : certChunk_14.all checkRow = true := by
  dsimp -iota only [certChunk_14, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_15 : List (ℕ × ℕ × ℕ × ℕ) := [
  (534, 0x3429fc8f7d5b56cc4f4681cbdc86c8604f76746f7c02dbe03e04247120f786b38e01727ef6f8560d6945961daf4335a3b88447c9e4d2a68a7550e9eae159205ed518bad026e15d26be34b0aa195a7dae8a4993d65092092f7ad3a7705d211d6757f0b6008a3fc41e77e475bb1a16ad54debb45d8ce0424d4621d5be2a5147b9710ec2aaf7a627f525117366ceba3fa76c85f0a2f9d03ceb, 1210, 2985),
  (536, 0x4b71c7f9e6876be3c1648a1bbf2e756981b228d9e9340e2dbbe72044a7c3ac57b82be7328c6db6b8b935278962c8c927db44f10be3112777a493ca129d1ef0d69f93315db813ae58412901d73278e9c1759bdf930f14a818b556f96a39067794070cb3e0186006e7453782b42bf3ba8ab122ba10cb84f333421a87ba0013057d23d9f9b86156fe60d3bad72432f145834c395c31ab450c9a, 1215, 30772),
  (538, 0x6d1d645f8e80784939f19b227e91ec0b8a49a84aba26eebc9142d62e0cb8346f4ff6ba123d96f5c5ee46220c035f4ace401b00669a24aa1f89597f0f689667a628d49d196e785f5e95a5de750d70f9ee830868bbaf2c95f113defad40a77b7d989a21a41e68181c5e0b800a3e55030d584a8794a73fc1dc4ebcc591f0acccbf640522312cc638b4e6a25990320794525731bb3585855f0308, 1219, 50501),
  (540, 0x9dcfe0a56b3299a4b91e5f5d94befd8300d6ee5b2e3bb7b262a292258eb24ed4ea510a7cca49247018bc0742851d5ddbfa4f08f8fc7d695ee483689da1fcae46e2e9bf4cbe451776fb7d18574448555c165b00ef386c6c9086bc316677979d99203cbc42353c00cc7eb6c3efbe706ee9e17fc315afcb3bafb259c5c348fb595ffc3879e588cd1d45791a0a5da4a5459f3ecd95dac35b102480, 1224, 8172),
  (542, 0xe43e125ef93680128b7c36d99c7d0a4530c1b557ccecf99ffaabb83a15e6cae8755461ad6c71b30cafb0ade63d22c687a274183a96785e9d62cf7bb12420d94e8659d7ab76e677976586039873fbdcbfb4b73e9fa630c8f9bcd268880788df528dd0c284f73261fcda37b888e41b30ace4cdb5548fcbdf2799a2f77ab5fc8074c74c58ce705e85c3e3b33c6e86cc7decee7a8d64659a6c5a51d, 1228, 25205),
  (544, 0x14a1b054c6224184dc2f00f22bc5137dc3a76154a5b7421e16a750d7c839f47d82947fec000fe19fc7baccc5318647c053200dc9946fa02278ffb23831ac518f3f9ab2dd35fcd0161742fa01b25c81c982ce27d12e3b5f8c925853b9dc9ee1b20b42fd97d04308954e65ab52549ededdaf7c33f817d2eae292bf8e8b0ecf921966ca39072a6a7d31bc7b36145474ca8533c9a1de5db8d330ae6ca, 1233, 43026),
  (546, 0x1dd6defdc2f0ef127bb66e85d0be934bc16826293375d6f8d6dcf4f0830f9c36ecda8a9dfe03f892d036a5e6f0b8eed28f2e638bc55c93623368052e2b657b8827afdf9fddd40a5b1a3cc527500fc66ce990635cd1487216018759aef6858cccd147fbff966173530683c9d23244f40a7ee4940e3ad0b82461bd9f22e9adba62b28146a51e7d2aeb86ac7254b4ff3f649d57972fcd5279b6ad2c5d, 1237, 44125),
  (548, 0x2b280c46a97b9d9aaf313653b22cb8e695d1f02cfec17909519b733d41569a2dd3e71aeddac006a40e40c58ddcaebc13ebfde3f6beddfb81a42c3d9f6047149f3a88b3dce6edde09bb901f67ffe441637a548ca57720393b5aadc24683e79ccec01487e5b22c760b8fa30e5885a6133a98e7c2099a0e5e4897b059bff8a9580db6591392f317a0134b0da0bbe40cefc16cc5bca56b0a3fe51a74c02, 1242, 63434),
  (550, 0x3e6ab7b5c54abb4224914e2f0a5ede63b4a4f4aabc2fc10fe9f342150cfd8e83d6ef9432aa1fa88b769d4a1d13859ff17ed72530fce719b1e3f590b337046c76219fbd2abfc55427b73a04af711f9bfc4e038f091c0038bd2b3c5397cd4a7652432dea9df72de07be6b601c96c493d9edb2db9c0ce8b5037a7af4cd39c2b3fd3d98fe306db16b1bd4196a1f15b7529a2f5c523c1a63d6a3c30d7f217, 1246, 48211),
  (552, 0x5a45e97d2108026278c75a6f0613169447c918f2fa28ce5af06be20d810e770f4c04aa6b7adc0decba23f5f5b9020b3f9c7c684c95aadd1a33c5ae225b1b616c8f9008fa72d17a3f4ede64dcd8cfb74e186bdeaf323b5e0f1f34553e4fb74f8a7c378fa61ea6f7b26836035b37a1089f7c3280392f8061bf0148ca80d907079de7f762fd8f65a740a53d2f5a8317624474ba60feb8c4fc13edf10401f, 1251, 58118)
]
private theorem certChunk_15_ok : certChunk_15.all checkRow = true := by
  dsimp -iota only [certChunk_15, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_16 : List (ℕ × ℕ × ℕ × ℕ) := [
  (554, 0x828fb5f3384a09c2a64df5e6702df88d94b7c9629a26dc1186dc450aeb385679a60545c0a08da7cd72fe5491cad985c3be8fd2bcce63d608e4a5b0b3d6f7b60ad9b6b001a4b7c3ade302685c60bef9ac31b8fcbe14b351f9d049d0f813f8554c9d951c930d654234495b24da9b3fdcba6d0e607473496a6eafba014d15b81a5b89ed49c8624f0e96b8fa03b4d4aac47a1d35256cd0974d996484c02883, 1256, 55456),
  (556, 0xbcd47d122e86face2bbb2a6e3e00972ef2b9431ada6ca4349c04ec0e6b0b0a58d82a3549e0d936f5154eba4d0950c4a87de42ceb2a5b6fa1e09907771f0d09bec6f372e295e517c941b7a45924371739d4fcf7966fc46b8ac35991aef8f9a52df04d5830397c26f154561020cbd4cfb02b42127c7fbb1634de91c97321b6c4315c4e9d959a1cc34979824a8bdc2a184823ad4be5ec50714033df9473687, 1260, 22070),
  (558, 0x1111a863303d608ea8f44242c1278fb5f4de10b7e2d1b2251f9b53db1dbfa9e1082e301265c62ece0f089b9e6dc0229ba482e1f13a6c7caac49789631ff40a4baeb42dcc1b65aff3840d41ad32212d8fa29229dc8de72488924808548864755af1c91dc33fed3bd67c7186c81ae7d761b63a999e641b0223f7c9e455f1ae34e3f335e0dda3c706afd8ee69f0a6088a2e0fa93d403100b051c97789dacea46, 1265, 20616),
  (560, 0x18afce83f46286d7c58a00793297c20a7bb8cbd8f483bfa5aa72f4e6a5c2cb70b037f90ef1c63cdbe2f13204f5a126be6e8edc523c6663af5482532e405200c03f20dacf2290410243e6a9c634bb9340f70986c1aa0e6f46dc8be298302b6b28314c094f9b60de4af3720e0c637664b7feb906dbe9510aaffe7881115b0e86599a5cd12954da7e7c2763adf477fd5a637824c94ce40e1396603e8b15476c7b, 1269, 39454),
  (562, 0x23b44b4514f14f9a8a34f72c168905e6249fc7796e579ee007104a72ce999e86ee8ae0f222f5e83d97fec104d22ff6d022e97a6623ad4c84a6d55b08db138c62e8f317fa4acdd06ede3b0adbb79b733ea19d3e53a789b8c9f9ca3cf37b8f8057c7bd5ff871ca79551829922ccb8d683f313fd6f73a9a703dd5433df451213aac8f98efac605549cc4183034984c4b8bdccc36b6892a4731539b715803f3fec0, 1274, 46392),
  (564, 0x33a38bc0bde8868dadd48d3eed2ce664cf61fee67b8238e43faa747acbddf0749dea6854b2736279cfc278cf3610902af2d32ad86499863e9faedf25360607b44aba5a51ea33d1afb38cd0299b1daccb8d61e2489561fc0889c939e7d047561deafb7ab900539b0b5e0350ee94ff1621384ea98eeb8ccc34828867131f5f2707ee0b903d0b822107e6a00aeb8b0d9890b142999be48e93007339badb2654f8b1, 1278, 19657),
  (566, 0x4aaf572da3dcb3017555bb0e1ee12d72007485500be9a9904249d236ac80a36ab371416ad0bd51fc48e79a34986484e0c350164d32f2280f35299aa69616e716fc9bd08ca1e140430900a26962a0c4ec8ec35773e03246d1e48fae5ee8bca854ced15a0fec1733f9ebc27e678912a99b4de23fa3735cb64a82ae734146a29496fa3c3489b2e66479db703306d9970fd6df0f2f96acc84b8fdc4725d3f4a52cfaa, 1283, 65172),
  (568, 0x6c042c8645b8ab7f7dd2526b0a4e2680b0b1fd5d7024546fc97324b3f45806615e2dc6e3432b6bd3041da070f6dc48c2492c91bbd8dbb1f98cedbb6d5449c32a59a8dc69ecb0858e6980874001e406dacc0fad370f2970f880b44f55c4a4ccbba55eed1341a4645fb4c956a5b8f8f7a98a241ecb3e263c67757d187feb5fc3fcba3e8d35af66756e34c3d2ae1983600d43c7318b929739b73cee41ce3c587c157e, 1287, 20485),
  (570, 0x9c3927518239d7b3a8f9216eb5450be1f3f55d119ba419aa1c1ab7cfc60e58e89256b3a4e43d30d8a62bcae59f271f8871678118cafb334653981c3d3b973e93e84b4398069cc18ee0b4e53d52140e7170581ace8794a9df762506426f56f83f690da77d5a793837958f3f028a007167b628de5fab1d0307323b9590146ff4b80f3476869e3a2d2d51816226e891eaa824e5fef818acdb4aead813dfc21a9134da9, 1292, 64172),
  (572, 0xe1f1d464b16d095958872c62ae926356d77c39171a918b1516664b01710d395d2d769187bbd815fdf7f4e648570909e8c5eff9b2d5d049978e18353b76cb0acbff2f1cd537a630e328b321a13a52e95ad908eeaa17e48273cc45555c5e6ce6571b78ec7db5b1f56b77ad65fa7f2806042227d63775a42ca65e6077e958c1d793b9311787b542a8ce50eba7c6ac62aea3e14a887262905b208bc7077652547080b3e9, 1296, 5589)
]
private theorem certChunk_16_ok : certChunk_16.all checkRow = true := by
  dsimp -iota only [certChunk_16, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_17 : List (ℕ × ℕ × ℕ × ℕ) := [
  (574, 0x146c8400632cc7f3795ea764e72264435e3851691cb63b75063a3e367e7586b39658e6f3b72dde81453332baa655809e2f5a11fc7ae081c88ef6165e9c46de13a9ee3dd4ea2ae6fd9c7bce8e2ccc03d835ba8faf6f20b2113768928482310bb34dc36c9410ff6caebf5f40b376d49782c2d03d71bfefc942d1afba966c86929d70619f8c0d432398fddf57f0ed90c262e1c66261e0bea3b40d25c49048b010ccaeae5f, 1301, 59042),
  (576, 0x1d89f791fbe0ba333afd3a74b300b625697a59374b3e392dffd0b03874bbb8c8342cc60afc1d4dd62c4370ad6a87058dcc9eb8b7b6b0d0acbe7d9fdabfeff8b3b06383c578b1db6d9059f1320775b38709ae998e537ff800cbfb7dd43ea9f17c6b7b38538f8a381f624485423d5e926b86167492a76a039bc76556259ef6b5b413169b1c42fa485be2952062c2858af155bc4a10e9165acf0ecee29f4990cacfede6ddf, 1305, 57837),
  (578, 0x2ab8d27dbaf1c1217f912aa4372b8ace98e2dccefdb7846e02d05e51604deec88003815822439051bccedb18fc3b8982a3ec8f4a9746e5f4fe84d8a004c2f0ec96027f5ebdc978c2e3ead867df2e0573bea2485b9e551ea8fc9170060e62903027b51760279ee984178114cd67b78ff68fad52d1fedc33caf1c2bd8fd57cba07ad60655cf1a8e3e73e7122e0ecedad321fa01d06e8e788384cb3aaa0106212ca4b5c8392, 1310, 27274),
  (580, 0x3dc9da441a60dc03c0bdeb294c5b31d9d0f2603785c5238d3018f801ee22ce4fd120a927d06b53adf8610abbe77f3db6eb814b4a17df8440cf5a29228765a39b6a22afc9f104e568dfb644863e7d7279faba884d3be364ae69a44cc3994542d986a025ba4f989255cb01322d583e7c60f05a97da2431dc802c2fbf6e952d4bf45638a101ea8831258b8e787407a73fa0f2b9066c06cf856a6bfab8e8007c6d1b07ef539b8, 1314, 61923),
  (582, 0x595d410aeb591ef8cf5643b8b07ad4c0ed5166446a7f6d2e275a399a4c20b877b8e91c4f67fcfa61abc747558e331bdd3dea05284aa0b20e781e55dea3dd7c11e7f0eb768ad0e7a361ce917a056b3b838bacbce4a434eda0c2ab524b1f693fd45c3f769a1e9ccbcc4b73798a795bc74a281ad4220cf5989983fccbdd6016c4f36be1dba9c3689d7b3573ac7ac3759de6a3f1b0f4fe206ffbb5ee9f2234c6aca4818b7f3bc8, 1319, 40762),
  (584, 0x813f3813967ba10484b293e9c1333c8fb376a396d913f9f2de4688db99bdc65dbb3f2615b189b88a33af77db8e499e4bec5b978df906adf7d15c907b982c39dce2085076718f79830d72e4ec807417ee8aa41761ce0a8f26ae7d72da94a0d7795d2862903c86d764fa7ff878c91f7e041aecbd16fadc0da73fda85a267f0ad5527b0bb199d5e8478b9d3ec81270b3019796ca01e983fc92c8c41342c5b0622995e8c508e8a3, 1324, 48704),
  (586, 0xbaedd2a847676908f3b6b8334ae77d7358cb8815ca065b79be1ae711c40437153a6d67b7f0b1d9b2470eff5b3ce85551761cad4e9446e96808412b824dd95c307adeb9af7e57c87177a81806edfed0e725425e9164ba6558fe42429b2698be6cf6b24d46f96aa801db2f6c85dfa729812b5ce53d6a87d311ed7cd0522a2aa3c2e3024cfed948e4709d155cd612b158444d066a8f324b73b114d7ba976805f6737bcbab068d04, 1328, 54166),
  (588, 0x10e5aa9b487e7bdd6fcd221c411f362bcace9442c95066f623affb9c93f70d52f1ed84a499a940afc490625b386e4190b5cea27ee423414d668a52b9be29b1a3efc2267c0621ea1b38e9e19ccb1af28f3a13030cd3e73ea342505268871d323314aad9bc985722b63feb47849d19609dc806eb6f9416f9cab89dbac52395ce1bc5b55b94549c7f71200f49c33cb683f3f0b02c2cb9a40161075ffd23682fbdf23bb7ef7bd51235, 1333, 33904),
  (590, 0x18702ead65ae7bec7c83ece9e598482192d078e13f37ca595cfabb976bcfd0dd67b819a4bbacaef8351f09cad5f183893e9b5a389ea8675c2d060d0a97b0142bb61ee3b7ceb4e5c08b6367e5327e1a9d77ac5bb7d8b88a0d2d00d6d0a63cebd2f1e7466911633cfca338478cd73080aaff37f715a2aebc38ba5a437aa64e883dd94b460667f5e931da3d0b36ae7fcd4ddacddd3b860f41d4c6dae9c04b2cc1411069c6d6b84d2cb, 1337, 54702),
  (592, 0x2358464764eebc63e16def055b390f9c2c83b2341dd62579ccc21adf67306063727ce75d7c0de8708702793a301f34acf288245a0db884d7f67f80d792ef635f79f6d58550f22546c6c776d9ed68ad2b7a29fed79acd532ac9d668365e4ea10b572b7755bd8da67a7c4e7859709a1710ce070bd2e489d8b3488bb6feb4350b45070e1bd6b7eb3c3eeef70f1f0ba96a556e9356d05344d069f9006424e97705822ac9010f5475103d, 1342, 2136)
]
private theorem certChunk_17_ok : certChunk_17.all checkRow = true := by
  dsimp -iota only [certChunk_17, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_18 : List (ℕ × ℕ × ℕ × ℕ) := [
  (594, 0x331e756f583f8b695bc3b67d9e673b09e8d5e07a0819c4f6ce254fc0fc2d6b13969c7c5caa0df4b7d10bef44c30e858e754e8ce6eb32cfd33a6c87e717d19dd8eda83fbf1da74a4a6d1304ab0d816b378418274d2a1bd943bf2e2d900d692dae42f8f019920247f1d8173666f5f05d26ee4394478736a946c9e8d27f5a88ba66ef9e7abdd831a5c5d8486a43be214e630ada43241a7c3b9361643926adc2e65182a6a6ad4e5da9d0d, 1346, 39177),
  (596, 0x49eedb818c4a86a752976bcbed5541610ede322c0c6b226fdedd771261ee3240d8c5d7e9b90f79b728c815224e6c96689fe80ce6a872897300e2549f35fd5302b6529ddd0678bb247de76ffcd38bbc138ccb82c731ae31deac8d7990c3ab7d786a86eb96c205e115d4bc15c3ef6d14e80a5f2b611ce540ea078d08aa08d2a1b920f67cb5e25dcb16dcae78e661eca1dcf121875b2b56a48f6b3b8701dfafb5f6a9af05be67ae53583b, 1351, 19300),
  (598, 0x6aedc9734e18024919a644b13360d7b0b1e8af433bc72add4e63803372cadf73a02958ab6c08eb959082f26612490711dec8a12c96024c9c43222f57e17d85bb5822f0b5ad14e37667a957b4f65983905985cb1ae58b47dd7efb3ab8aaba9cfa8d7884b064f743ce73e35abd44dba7be4004a8a444ba44c05afb0b4cb72d950cddf69fddf7511c87a6125560c894733a54efd37f0c5380f4ec5a31f602ee15c55d05818cc998633be47, 1355, 15417),
  (600, 0x9aa6863a34e79740b59500b9ab64eb05802489aecbd978cac93a035bf2acf5291c8094eb4c0529e1f3cc55d76421692a93c078507412e2b393cfeb63306777be5a9e556010f9e8a27e074a7da6645ef509b0d6a9820da81cc46b651808f0b7cd60bcb54c853e56de05abea8c1e0ce8baa6966c5a33928e32a7832243768a0cc26c7c81a8c7fb66f469233bf574a6bcb3298f29b625c94ed45222493d7755bba0064a72717f93d9b0720e, 1360, 33612),
  (602, 0xdfab827934241b489fbbb531e2186d175a9379ec1dc4c35ce9f43a235d1c839bd542d9e4d99124e1cf13a855622232928945d5705e4eef67987ea69782ecd121496661aa775e1d8facb1451495b7481f9e02fb3f423fc10cbf01f9095baa78c3a56afecd809adc7deb88dc574316915d3d6ca00ff9049d3e785f4165cec587faa18e43ae010f53bba5b7f115fa21716ea55b02e9ec2c694b76355ff6968334c0817f6b013c4e4a59a8e2f, 1364, 61589),
  (604, 0x1437e0b6a0bd13f38388f61933e8e163280ff6a010e4d2d04615d4e44b63e6f5427946c2387f6e46238a9cc2dac2915205fd4610b353c87ae2b836534986e835447d531f703dc0ecfbd5cdca90364bb566617296c078c7483adb14a9f29143af82ae3ca2953604b409d0ed56d071749e16d1982e112253704a7d905973a44abf7ab8dc52d5212bc494fc3fff4660e7f4fd173cdef143ccfc31d3a5e8314658dd46c90ab5e3894722e70c456, 1369, 9852),
  (606, 0x1d3dd659f970b7e47c1c7fcdd47e2746803d3b1304b413b241612bae5a89457edae23bdbc6a4fb593576ab67a27a4add19a90b2950226c2a3246354e902925a6dc662f1a7f9f1983563a4cfc5d1c7ef8729e2ec8f0b7b57a38700feab289c760eaa920692b5b9739d507835cde00aa481ead59d44c60e5998a478e3a654b57097005fbdd238fd0ad1cf517526120778a434d2b8b0ad6ec4be887f19ddfce0d1c374d194cb9f5b5fa7e2c29f4, 1373, 30509),
  (608, 0x2a4ab75d6270b632e20481c782025eb105820a602caa2d64d0fc4a3443d1f7fc3c79de9b94786a2495f0ddad86540ff8fdefad61e65fdcc7a21109324a5496d20ce7b95c9814523fe6e2a392d164a92cb4e5d9a530822b3c49bcb8e6b3d2859a9fb8fff1b3e5d316b6ac59c57dae3778d9860c886792a71159a19fb7941f6f10c44492dd20a47e90434c5aeee5a42dc9da59cc338e9aa159e4243fbe5b249bf3d340b87b58598c3c6c5a214d1, 1378, 46706),
  (610, 0x3d2a9b6a11de85e9df4b7cc98b8e95d65d97bd99b4840699b9b9d57e2a7540f0ef5689dd6813eefdea7097857f3719065d87aa0826caa58223ef515403d78fa6e2f30977942e818fbeec26f0e025fac99e2158a204bcf4f1ff40d9ffc5d844c43edd2b5e76ec718354f94bbb827063a513b82c2d9e39c7be622ebf39bcd3572aad1f5697a53a323df6d01c45c67f6731cda5275e6e386a45f2da685144aec9b64ad841386a4c6ad9e202c38837, 1382, 28451),
  (612, 0x5876f037f72694297e33fb17adfb4e7828871d1c8caa3ad4650f52e5bbf179dbcc8e3950584d3db305e636a0bfa1a3f2d93e096ca84cf9b12c5743805a0c5b8dfc428ad41b9eb02f6399c6be18de728cb9fb1b407fd5c5425f45233042b6839b4d19e011167103c0c60c4fc82fa1800fc20e4f2952b37ade128474f06aac946db0d751777878708d2e5cdaf456203776e8576423dc2d69cbd6cc290226556951468378fcc073441109853d5e8bc, 1387, 14938)
]
private theorem certChunk_18_ok : certChunk_18.all checkRow = true := by
  dsimp -iota only [certChunk_18, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_19 : List (ℕ × ℕ × ℕ × ℕ) := [
  (614, 0x7ff21d6eaf3f6012313f14d55ee2e7784f6478f1c4425aae61e1e55e84981e78ed13ec241449865c03d8dd609828b8f5a5ebcc9e4667b218f766a97f7c56b54bb07b062bcf281d35656688384a89b49ca958eb1d84bcb7501250382cd2d1010b144c484c9559c3983d87d3bcf260458a464b3715b73417ae6626da0b5e66dd451e48e241cda8504b38a92c00e48bfd3394960e0704fe6d94649132be276e164c23eb9ba09e8064f6cfb59afe19bd, 1391, 42763),
  (616, 0xb90c0e8300dbfe6b585a7e8e349cd533098cb3610d9c2b7a07d05eb0abf6a5808d878caba559497741ad965241a104c1cac1f3ff89073a6da3bf27d53dfb850de1c23252042b7332f04d21d9b07b76dfc347e01a7c61a8c88d87972383c07bcafe89ab9683140e32d15d1a80ada1a932cf38aa430bec507731b62025028dc35683ea7b1eb01684c5f5201bad2265331ca9bdec057d5ab81efabbd959ae99aef3d70e6af7033184c58844046b2be8b, 1396, 63718),
  (618, 0x10ba1e34028ae0a619adfddd7cf261590073a5fe31bbe085471645dda02e09365785b63ea6897f00cf6a7f11c188d10f52533103a7c748e882bc555ec8b1400597a5e10c95831e6a95e8690070a9980cf61bea6e74ea1550dfd43f65b1c8c52595435755eace7e099a3503a4f9a910751e64ecad2a19eca243b1dd684298aa767775c3536bd158fa55a992ec2deab887786456efefa479f3e47fdfaff0c78f62a6410e55b694a21b97990c659d4e74f, 1401, 16848),
  (620, 0x183132d0f863380b17e7f402908173b40eb1f884b0a6ffe6c989d3da6858663660ad5996f607abda98289f9f85e1205744879437674df96513eb161efa830405b4e4027685b629aa247b517f702454a6728bbe3b157166cf7718ce52950157434e2f799c30d53b9d78a945b87526a88dab91d84de9377fd578f051dc49283d2b89225c6e0ebdffdc0600b4438b516e27288425a22d6bf1e4343fdb546a1208bf9bd14673b9d9666a1f789e11eab21f54, 1405, 28878),
  (622, 0x22fd2e72652ae4af717651d0d09d804f8504a7689cb7e24f2f04a7a839439811b4c8e368463223370480d85fe3bfafe6790286040ebeb2821d1027924fd56a060db75f6bfcbc32ddd18787e2042cd1c18d48a2d0130ee430a24ffef7916c6608cb3a302f5fba7eb92f3062d310a495efa96815cd823e85da2f6fcdfcaae6ba1eb0b56e985edc93f02bceec2167dcee19ad5454ea9ccd209b7047783581a5e41d457dae500a953593b903ae597e5b7f8e1, 1410, 18152),
  (624, 0x329ab61e4d3028074d1ea68b77658532f515c3fcdd148c34828ea3af0d53dfab99a382f9d11211615bdb928943583776adf51339d6e082323b6fffb856dd5172bc361d3bbf4f459916abc9dac311d1183946e5524cacfc343b2ec3856c025643beff5c362a941482e057c6b1775012ea0091c664d45d455af39f7a40ea7361c2ecdd5552886ba9b405013f70ddd892361969b16cb1fa76d825e1ae3a8f07c7c5894d8bc0006a521bb82151595e0eb51392, 1414, 62897),
  (626, 0x49304fea16c6007736d72cb106e36c6b5f2d1c22d6a0cce7b6683c98bb854bf2c50b33f2dcbc2a35f77a52defb370eb53125b66bee9aaaa952722296961a61be84a99c5339f1f1e8fe6b5ad8ca4d3a9997b559d0e80c92767fb5e4264330bd3b880bb9dc5af5faf76d9c4699978c591cd3b01e8d401a8dafaaaf1f8aff0047475538e89d443a3dbb3029faf48afcb1d5123220341be8bff035133a9583b2dd23d1a9d6d28e9de32d282f259094b2d5bfa8d, 1419, 39972),
  (628, 0x69da33dab744afba342443149cb0203f6a2195b6e14caaab3f828c3048defb73bf9d33ecce38c592d30adf2be857c7886faae0fa2591bb08336ff73b9d31ebb9371023e27b0627a97f010b9f8a2c6866253a23497001de3556e69c7147d33e021520848fb92281b6a6ff9787ad86c32cd732c3ff27f7cb9e56423c0923c47008c4c8c3cd9344213751fde616d41752deefe491b58e8a324b5d2954135b823fccf695bc11810073b438fb142c456d7f314055, 1423, 31129),
  (630, 0x9917f2d1ecd880fa6f811e4ea692b1232fa36f9f4714d8ac97bfbc5298ea6132ed37ee7a1f6b43b4d7dc6b86c510435a6598d949af6864ff75d4f24857e6449bbe6c3eb292a08cf5d1aad4bd6f07ca47f6e6e5157d2f037df0feece4f17814255065526c0565c64ca40853e0b00f67f2a0825882120019156447f03696ffc20545f2604d4ad693a4642bea7234b48cf6517581f05b97cad3a272f31362850ead0c01039a4fe85fa7430547a0188e9d36206f5, 1428, 60404),
  (632, 0xdd6b0d5937ae215d87c49059114d6fd81c746a363fc3fbd98994191197226b73e2e256ec3e9f7f26761d419b769f8efa626b760393acaa19eefec057b842353fbb7363557b04ed991e6068d4e8d51b2bc463874cb60bbe8e5010a159c05bd197bdeb89ad245a962dcb538a238787988eb8ebc8e6cf35db88afb0727d52bdebf4782ad99c532820c10631ce1c00be16b7ea02fb30ce0aa6d250e3e0da6d8948a66704cafc85e94e1d155b7c4820eaf482da1096, 1432, 18021)
]
private theorem certChunk_19_ok : certChunk_19.all checkRow = true := by
  dsimp -iota only [certChunk_19, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_20 : List (ℕ × ℕ × ℕ × ℕ) := [
  (634, 0x1403c5164d7a8a2cee1ec0a59c97808f93e7f4cf2825c491bc4fdfdea469a7f7688e7d77b22074767eed6327fa4adae7e7f7e18de1f854bd885a4031180596fbab4f83dbd49749dcf4d71e36865e7f9245a7229c6fd4d189eab5a5a0ef9f6d9aa5afa0bf18c51b03c7b4cb81b94c9df6a9302b4a4699a6c86268c3e71254da3fae64e382df2cad73e78a8834a797a3606cc89748d63889a4e80d5c9a356d89f8f341694859917ebb188e3f9cf03a1580e9e326ea, 1437, 25564),
  (636, 0x1cf27956e9a0a9b6ee2c2ff11f21e08829b31e214015d37ae298e2fedaee11e26e69181429a10f3aa745fcf1b55a36f1690ebe3be3169eda3fd4e96b5c597d38afc0c0364cbf94227156b6a5d414e077169d48e7fe646ac3b8519ac0b83c23a85756e6d48b28cb9baf7f9965360b2cc503ee47f54188721031160dbc5696ddfc4abbef312e45eb72f6a89ee37b237dc6397bc37e20d3238b1b2a44a89fa8ad019330e9d5f2c1919790d945845290dce97f170cc2a, 1441, 35405),
  (638, 0x29ddb802d43220192422dfe9d2ce0ed8b5d1c3dccea72b7b21da24534502027a1f604605f99c35cac55fc86336e3a662f1cd994fb71f1426d2f98fdb4de895e5e5015f1af6425fa2e8774de271e217fae459cb1ee9e46a5478ddc26ddcc49ceb21ae819608ad25c7cc65ed531cf394a817ca64896997e603caed23fd5f741162f899e109e54b2be614109cbe4d6af6b14a6ef91e025657cbf743bc48ebe4bb786ed90b1d24af7389612fc92d1c7b4ea95ee144b797, 1446, 29650),
  (640, 0x3c8cf6fb27bf6b5adc6d0192c332dda85a9589846301587507fbdb11b2d937308daf9a2e86e5e84db3de946630371da6347d33ad75188aa5266791103d68fb84c45e17e38fa1b33011491765b1e322cdc8f50ebeae9a45bb4f4ceca455caf958e9fe7a64b161cf2f0baf3ae477f0abf42e6fbc8c6bcd00afd7d8093eddea6dbbdab4224d7a179ff40ee5d01950db68b44f4b1f5a20276d8e5e50578a3c23052f10da673dfb9eb56b67838fe9b2a166591119bb3fed4, 1450, 39491),
  (642, 0x5792f0fae159279c4b09173b9146c451d1211c97b1bda97f5e603ec360a201db062ee8dbabef2bc3bb2b7e74e1951e3c131f8a62194005458a176aa142305288d95675afb2cec417d624b38bcb659fbc9c9968cfde90c24b7b2291832ee5c82323d9d61640fd6df17a9f1d0fe600e564da8cf42ee387c9f93b075cee0ba3d96eae43db718c5ece0c797d01f5dfc5a77c9577ce277950b11f4da457a4bcbc31fece7e6275f3a59714f1b380444a1944751e83e1f52630, 1455, 30186),
  (644, 0x7ea85d496d58d2dbb5501cf28f50cec023a43d8a73b959a1eba7ad193e555e8ab831c8bfb34d66d913a48a1cc5972a47bdf132d0f8da78e45eb21312cf282361294ebd56e53e5484993eee67e68f540301046ffa22b6437ab2ae6eebff4ce832e3add4c1fe7c04ce49e4b9f92e0840418de8641cf9d6e6eee04dacc3b9171227ef0e273ec5c35f51908991f31df78a96763c152be8e3f83bbed5704a9e3df46cbdc1955d278be377573e8115265da35c703a379fcab8d, 1459, 57267),
  (646, 0xb72f2401c502e03de6b19346342f800cbc341ed05c8245d0a8dfb412789ab7d26bfcf2a12b881076559d891394931f02a61841e64c482b67df14687e04c84ce116303ad8a6115360eae8374ef5a7967802f1ac19d89f6579c690aa5b2af6e9132a7728b719b852dafb9f79a9b0951278ac102b5265d7993b192faaab0c8fdc066e6467c673cdf55272fdfecf07a81892c314fae6b51e4034ebf9783caccba8d4b5146fad96667fca72d49cf36cb541705ca52f39ac59fb, 1464, 41254),
  (648, 0x108f02092a1e3871d0e6e3bbd80c009d7825ff4984fea4d55375c6fce7617e3935e73fbdb021b4984a5e3fd0a76d290fb9c3ef283bbcbd19c86973ae2bc35fc0aca0510cfc3f10bc5a194a81c6e3fea933aaad4c64fb969989281dcb47d6dcca3baf905cba62610f66befa32c0b5bfbd53c1694bda9d800a824b7bdceef7dfed495a463b00971603314f279ea051237ec2e993467bdbd0b252691f0ea0b21d4eaed75118105f4f5e56e54c13a04f2bfbef3725b6d172d31a, 1469, 38672),
  (650, 0x17f2d9480f97f2950e0bfe8dde58774bedb2ae1c28df1fea1070406a5f6271f84e5599920163e045dd774f734a0057ee9fff47813ff311b8135c25eee40ea9d9480eba45e6746b0bb3681aa65ae37987b89ab83f7c4eccf84ac737cdaaeda7ed6064baff16d44e0a40578462996ebcc321ffe583d2da8d375acdf7b71c12870530d38e64c96f4a630beb493e7900585ec444546ffe53c578627aaad7d8c3e2f6290c0a96f832567f55f3e820f32193bc5e114f5cc8223e259, 1473, 11790),
  (652, 0x22a30162dcc1096d0e74d01ac0258491721d0ed75bfbadb2c8f2f4ff3c971efa8299e0f6039471fbf71eb08267c5a29a33b5f930135bc8a461502a759c0e3073b4b7dcc2e2ee3c96afaae32c2bbb1738be89dd106a3ae116eafe434639b91dcdcbec6baec2c38591afd7e5dcdc8dd7b4a33decb9899137ac01d618846629b2147e3bdcadb833ae5d49b9b1905843299f3f35747c78acd8ee9e598efd81d81a4b593ca5fef1df8f41997776802686ee10cf4e2b5eacee34a4c1, 1478, 4904)
]
private theorem certChunk_20_ok : certChunk_20.all checkRow = true := by
  dsimp -iota only [certChunk_20, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_21 : List (ℕ × ℕ × ℕ × ℕ) := [
  (654, 0x32184a599b083458a00c9f9d51a10ed52e1d92810a5600cdd96e7c63a49139e83eaa7ada11a71b347c8828d80123bc861364c57c4d9ba39f8b3a60bf6ef639c52d15f14b3a8074d352cbf3ea73ca8198c99f1343281d9f42f762c487be343c288b03019569d9abdf11c03844f766c0ebff0d5ac7204403ee0b234a0274d3c2c0e99a5251fe80e016dfb0f84d07a2f5b89e2b82b8c8abb65f65cbf0ffa4f25e63f9a2bb06d36c24c8484397eb99a86160e0809074adfc8b71ddb, 1482, 59454),
  (656, 0x4873af68bae651ed90334d05de433651109678658abea729ed458ddc99b472c4560dba2c47013f8e01e7996c3df9085ba2143a430e58c90d2de27b6cc6eeb1e62718b98312b5ea5922eec82d0faf3a1bef801457e70f348b8bb0c5068dd97260fa35dbd972bd8a89c37a8b6d5b5d267effb71c6feaf81c184adecdf3cbec37196f5fda4e1ce5ddba054e25a450febfbac8b48641ce0ebea88e1283923a153da5dea3ef06887c2079cd958a5530e1e439d667b5a31892000e346b, 1487, 55684),
  (658, 0x68c964835f12f0032e607c81ff145f36353c8329fda30df3b60c0c098a069652898cf86b76287a7ac4c9315075f0479abac0e05cbda83880c27b4288e5610cee7c906afdf35f8a4cb9f556a06fab6f7f02321c1f479611eab49a839d0647d2b29f188f0901cd2c60001d115ec440acf83d19504fe207d5ae6a577603997986a585c1415e6e030eb14ba381cf3212f59e9d43fbf0299832ad7ba8483d2bbc18108bdfafbca789134e4322d15a6e1654e3f8e336526837b7be38fc0, 1491, 36713),
  (660, 0x978d62a6466087e1028039243f4d2f8bac5d204493e0b11e356efee393f2d7b2d55084f3869f8466d1969033cad0f8c01baf7ba318460d4032d654d2313177a35cfd4d4da23f1401d518ee92c98c221c63dd292b1c06076d78785e504a1223ee8e938b7bfbd4bb2f331eee3ebc1e15f4543d519b7ae53cea21b9acd60d1e8e9ef7ae7bc3609c99af870c8908759e524f0aa994174f6c48f9e4cdfa6f9d62789178dff2d2b638aafc9c5ffdc0047737a3bf25a162d18568c6b86030, 1496, 31924),
  (662, 0xdb3065e8c87ea72864db53fc58162a161f553ab655044334c03fc6c1cdc464746a380a73ee731617a2b8c740c00269ef320549702a733fdf7c9108bd42bfe1e83c2e2b8ecc10cfd49ba4f68f893b9140f629823862d8f794fc998856e691731622fe27940119e13afd1721ae74e61ac71cd647c0f404879fa5fcab3c9854ca071a3ac97f196a44b4a3817e1fdfdb55afd24264297573e679211b6537be688ba07a33f1d8d49c79f8ff6c16373e3f7f3b7b6e4b2145bfb25a73a59d2, 1500, 50117),
  (664, 0x13d02fc1c652542c90ed42a4197967484395fbf2d0ed2b8fbbdb79136663812b8ecdfde755e90dca6aa9966447276cf54b92f1709d032c6aa76888156a4b4587f608c8df3abe089f657780275760798f98f088096084fce8a1eda75370a4aecbda332f9ccbcb924529fced7cd0fb15918113d4d77d777ca7d08cd09b49fb9b42ce0a402d543a9902796ee2e2c8ef709e590f9624838e2429722892d7a5700e4ecfcd0b226e898b8325fa739aafa433d8975aed62b5d26002dde3eadc1, 1505, 46236),
  (666, 0x1ca7de8f1ef5b56a1a252560810cb0837dbf09e02b1038829f3a251291d4d3ba310440abd7c3f22c2a41f7c9c43620bf499e29ac367d0f82daf5cccb1384e3539efcad8de08ca9724944981878a28444458d2ab99c441175c03831515776c614a99c3beff7c11a735f045fa323e75f4802cdc7bd29e84768dd0a8f87eea8652f1e2dcfeb01de9f33c24d05aefdddc61d416bb8b3cf47b081d71a42c1cd080ec7959138b9b19b5dbd3e089336a3b6f672d2e52a06ec6fe96c204555c215, 1509, 26357),
  (668, 0x2971d192b482faf8854b47a8bfbf349d47828783b68ab409aa55cad40f45f034b2a6eba9f5c8a519ff65fc06258a56c449441d8a1d11e68bb73ddc2bc108571886ecb27cd077bb4fb40cf1e8ec1b57104aff3a0cc93c171721b1e5f426d581422ffbff397da1cdf1116de034b9a9c895ed55fa55991f198ae959e0f7514d47760cc026a3f31a7c7d2b43dcb1996d15fe1b64955a49a2873f13a4ab5fcaf0960844e78d579e0514470f7a7f934b4a12ce9dd4313510098886467c4f542fc, 1514, 44178),
  (670, 0x3bf0e8d599d94977bac2b36466c5376073487866ee50c8b45363d5df8f2c08c406a858fe125d68da359e2d0af7d603f7e426e2ca9a289c28696e1d6819a2040af4dd690233887f5e4b5d1e0307f4c9d64ad40f00dd4c6a5909252b88495e2f59f5f0cdcd9839dd7fae8b16f1ffd720535cc7dc21e23ef6a82f341f49c59fddea54430e23c482a5c8697ab4a205d59880d212da496bfe4735415792158dd45f1364d2f79e3e8f393a84c181c1fd2ede1b5d8043830a8ab779e629bb176601, 1518, 43741),
  (672, 0x56b13d59d5ba33df63c44d66f4ed683a31fbfa117b8496c009dda858b47cf4851112b9f23063b4c6ddd1db215d5e4bcd18f9341bb92ea4f84a310d5ff53c6a84dfa117ac424c45c82db6a91721a7f3334349778652121ecc58a3c0b4609ef71276cd75163679b3a29f802057cbd617fec82d9c16a13d29e09606bd4340fb96069970669aa92cacfec8a6113b37eade2916f30ccb0cfe0822b767b4102a4f4c7be47d23a5d44ef2e4c83b43b180e253cacd9f56c256d3b4e8c484b8f5560b6, 1523, 10410)
]
private theorem certChunk_21_ok : certChunk_21.all checkRow = true := by
  dsimp -iota only [certChunk_21, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_22 : List (ℕ × ℕ × ℕ × ℕ) := [
  (674, 0x7d61eeff3bf42405769a210a9dc4603ec40f406218320420d3823fb7f2f3e32cabffe405381e75b90b6a50bc3c5d7e21266809195c8bf948b84c487ac6be835b36a7d833bfa8e18e7e8f7973b2ced3681287e32bed7386ec1a8f926d133743492f656f5b03697c9e8231da4e98786a849a44fa766fe34fbbbab12d00a5fe3b62a504f2f898d9efd51e8b6c0362d2c0fe148b03ec6d4cbb7eadaf7c625c5d42a9de5997e770e4b0916997b19707ffa52b387f72d8c024eac74def025f1d2840, 1527, 47827),
  (676, 0xb55706a48937bf16d0d0d83c81e4a22f526deb81a7a5a7d35b294d959be5d9cb6fbc4b161f8353c7bd36ab658e1596214d46d6c53604d24852a5b29ba5d0df444a17fae9993e7ca27ee88c7244f304cd2366e66463b0601e720c53060f8d9bc8dd76f799fa6b2437b13120ba864995b497b863a84f3681ea0b20f7ac74aa2c3e26057ccc2e11061bde0d3c79ef0a7ee182bab0313298371441d69a6beb84e3adef4e1bb66f195410f7458e0009abf5d09796152e1d2463e86efc251e9066213, 1532, 59270),
  (678, 0x106454f97c0ad9348d97a1e1f8a3ffe185db156ed9e44fdd72a384dbaf3142efbde3918f054a34feef7cff2a857d9718b62248fc95da955fcb3ca9b0cdde13afc756a39acc50dffae39c0bd2396868b15c0b0c9f53837e4ff1cc40428db932822b6aab70f6f84df43b77487b3e5e0337db02e47b6ac2215ec0a175301ca0f422c9913ed5035353580d952e633e3de15630a9bea532f10a37d3d2521cd49ea6414b75a81735d063613c998d5407759d460a8a692ede9093c84da5c1126ebb13d4d, 1537, 15456),
  (680, 0x17b520704f93be68eb76bf6c194bfcae53881de43d2f40cd16d024582c7199d4c197d1a99c153b7ba9b4aca8f0026b5efef3bffe938adab947ce63ec5d1be74e149f0ecdff9a3309281298979a4c895349db56564ea78d0df285bd2a7d454dcf1a3916de6c947e0c093d4c136f15317a11172a6a7c1097f199032171cb77795f41f2d03b338c520235911ebb75dd0cd4713daae2cb682cf84722486eabf826a43c80e480c9762fab75f3a7fe007e359f708a3c5a2c7133220469e4013a41818eca, 1541, 20918),
  (682, 0x2249bcbbba1510794a0114bf622f3f0a6e021e7263ac9232a56f9b1f63c8224862a28e178df20ec75045f65c2fdf4f85547f799f5cb8cee4c325f41a8b65b1750bdeb1355564fa607b4668fdeda5611e847cff1ca8c5f205f403055f8d2d97bdb562ede2403ff1ac88772dcb0e900060520a1120561f892e4b0ea22ca7024bd75fce4ed5086dd5d434906d8c09faa76b285ef94edaadf1736b56eb2edce138911520c341acbabef45e4b202e59a619aa3ca09131ab8a69e3a5893146d732f92958f, 1546, 54344),
  (684, 0x31972eb626680d39fd18bf7dfca9182eed6be72022c922db0ec7c00376b682ffae3dd4e4199eb791b2d1a2e38828d2a26d9a1682fef6b0a79b5f15d1f966e78220204b7ab26e5ad70a43c7278239a265c24abbd12a19bc8222d0cf4974444728cb5c2e387231529424a066820e124f23d1aa5e871ea7eb4d190dfb05dd037b099decefc7fe5c2298c42a1259424c38817218f0d75aca810e20ab0ad2ed65e2d104c9314453fb258f8861baea658072bc0991d7233d7c424ce953473a28ac7256366f, 1550, 40606),
  (686, 0x47b8f50bcf61fc6ac5ad9777e187d033a666b9f06c85cfcac8af33f2c9e7021465096451272c176931fd3266900fa1996ba90771d77b261648c24621ba42d119845d80f099bf61e8f116b51b32c4cd59f596a8669718f4a3bc25cf37a7121578a184e6d4d4a13ebc9bc7e297a0bd8e355b59757f62e8ba51e6dc587d885628d8e9e6453d9cf2b108cfe1714f1e9f650293568a8bcfe1053f3281dbe62ccee793770259b2d3c7bf0b4202a82c5a5c6ba90f027d89a9a522cccff9290f90c077e68811f, 1555, 46008),
  (688, 0x67bb5446c10d9973b82d17bede2356849b6eddf98e57d4e6c95f6a2869de48a7abfdd9f5130f946b083e960d6577991aafa51672e2992d73b23473efa81133beb9741d836a8af9241d841e36ac0dc44f1b859ce00292593e9109aacbe890058b9d73e45dab1f15db636fd63c138329ae63ae2666d9ee4368896df4d1e59e1f09c163ac2d091e3dfcd8feb980241074b2ccb8496cce82ff3ad7bbeb8641611208850b8c1750488dbe2a0286a2d6a2c4cbe662ab31f54b91abe2890ff084387332faa97e, 1559, 59945),
  (690, 0x9606cb5fca721f93c2076272caae9251209edf345b29602d91d65a88bad10916a18c8eac9ba888971c06a52cf615f6b8bfc0684440bc12f9199db3a6ec73233223b96ee9398c0477f7c5a82244377920f12fc5a014490ed572e4a2dc7d14dde516e0ed0cc76c545b9ce573d14fc028d373a893d1c5e98ec0dd358431401075eb196ea182a5c4fc0662024dee9ae0f65dafd2a2343b7a66661a04a266ed8a789d8dab168ff171cfdfe35c79cb954ecfe1f9c4b702e2b4e8ec1a2fad822f84b92e8e76395, 1564, 1364),
  (692, 0xd8fb7d32e3c8eb2b3ecdbb18a76719550e81375a477baf4abcc6389d2b297c0864084e91e35a72be5fc69127f93c5fbf07dd9f1297f097b82430d273966fd2fd45509647ac842366cc947074636b09c0c122fbaef94ba49aba2f72aca670257917463b439485cbde00c92fa6b43de1b96ed46fe1525cb27c41cce48a6bd142b7e9e12e9c7e5feddf1bc241527c218226efdda98391f1b4e63f58a18514811e531a5036893b8ae96564ac4014c5b0700713f16139503ec5c6a5f216f0ff7780d1b0c59b1e, 1568, 21637)
]
private theorem certChunk_22_ok : certChunk_22.all checkRow = true := by
  dsimp -iota only [certChunk_22, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_23 : List (ℕ × ℕ × ℕ × ℕ) := [
  (694, 0x139d1f5eed4d5c2171f4bf59405b28d26a081d856f31b2bbb8c350ebb4621c067f81c91b58f459e41720ab81260703070efa605f945f608514663b980a1dbf9eea8e986b96cfc05d690a30d39e1bda7a2176687dc55b4c88b5904f67a42c3111ffdbddc5f5e0740e28302cab090bbcb6d30d176f2819dabc71dcc7b84cc006e2f34247481904da8b68dd397fbfb83548421df0ddbcd747aa4a650a3237e2e7771f5ed3c4eddd5db7c6a16648204a4c4d27d85e01f7bd8852e8c52b92c0c5340e77f77f22d5, 1573, 364),
  (696, 0x1c5e040e03395db8ffdb52132835e25b3accc658ec6e79f1e4070b22a290892d5be5b72306d11c10a252d5c6ce3b03138aa9316f6a18c37085412e4d9b21cb48b015ff3b155f0b6e2e2e8956547cd046c7824e0d5a7ec39681eae0f446becbd6e5362a5523db51a17257b6f5416df8c4234dc7a41e8bf6bc1840543eaec4c0ef0200e63c0953933dd38f4f0a67e98ce00f9c89851fafc62e6cf5e89a527e43c2a178a849a1592053d5acde096df0e6681b047a3696fa0b28602b7d1674e76a1bf89380f3d58, 1577, 45877),
  (698, 0x2907013904984b79318951263a22daf0e13ad10327304e029afe256915681a3c5b8ae94fa6d3da5cc1ce11ce91bf01c0f476f9c8499fcde2a6bf9aba3e3d46388ff788398093443c51dfa879d6127def2d218310f709466a1eb91f2534be726a90d99c73198ee3e68600186d9bd5bab52a6c0e8fee08f5b97b889afc156f85db7d8d8338aa7a5ff6193d0fa684df281164e5dd9b588cdc32120ac2dd2170c87eb50e3472f92ec6d40c227458011d67e535e82a41ad376db6cf2141fb6efcdd9f75e45c666c7d, 1582, 4450),
  (700, 0x3b566ce24c227ddc490d630afae8b7c5eee0d5d7dd7d790e4f1c7ba5f478fa7c9e05adb95c4862facfd1cb2f1c1b1312079360fd730199e2a17b9248815b4753db21c3a4de0eb754ee8400d80f501a5569344ca63f8ade0669b600de5c16773e0776d028c51e2463afb43e575aa21d3424e1d8804540aabfa70f977f723e3f030cfcbca710cf44ad66805377aada48be72c16eeab61dbadccf0c51a8d19d3cfeead33bd0a33d2ba50704a1df9136d1d9a34e8e050cd8a322ce70c66b41a5c9da6d9734b0a5c74, 1586, 15645),
  (702, 0x55d1cf6a66dab6ce5ddffef722adcd15d1c3f6fb086f50c9a7cfc4c7721468bd9fd5d7e816dfb0cd54617e14bd27065683f762f48704d1b8a914a925dd26ebfab5371113d060db05fb71f12ef8f6703e2f86104f25d795103dc8c6ac6568dca75abfadc0bef76edc3a3a344f3654794bbed529636bf5324864bf476f87d50c7a4653f84761bee1f0ca3d762c4b4ab9b30c96aa8852ddc66929536f4d8a5ef2e8f01e4f970f93f268ea9ddc5c11a681d3802bfe2668e4ec1ae2505a18caa791362b849ab4a6d016, 1591, 61002),
  (704, 0x7c1eca01cca7fe610b752b1f21e45e9a77cabf0d16114e5596bc842ad7a3a97bfda719324cbc8d7f1e03e56c69eeacf7105c672134acf4d8dbf7dc40e7831055d75accde0535e11f91e52fc900c5f2060b8e6a9740a799373333afab9c09cc0b925baa88fe057615a8a735d3953dc4cae677c5e7dfd569d79797568b9fe63005520b5c4a0057c9d14ef31edcf8b18af988f3604abd338edbff76d4b016beaf3a2792d668b27c33cebdf17f3dfaaf241341a40d008bd523f002f59ac63119d4c2c9cc65dbf4b30dc, 1595, 8979),
  (706, 0xb383aa0b7a33ff22342cf5161607d72314bbafa033b8dd77ba8290606e1f0a00740dc5d5f5b075938e944e47092a11e46e0a35f03a978611475ec4dcc60129a9b46b7071de3d03e2b3877f67e0d2c77e149325aca5aed14924bba8adbdc948f91e5c6d343323069bf053d5e8173e1002b778151e980bb85acf9bf5cc7c753bf282fe9f1db2323e3353e216cb552e550d10b30c8e3e84d373114a5083bfb9de17e90f0c631cd9cbbd3f5ac3df8f4df9b42d2e23ec23f67854c1e96317163ed61f723bfba83afb72e4, 1600, 22650),
  (708, 0x103a15e69ea4dbfd7ac3b364a8146c4810ed2d343c03ccf8d3b84d795a105824aff053332620b626d38e0fb6752399095f82084e4d44235e3d7f7ee8824761be210c36b49c09c6ea7c415bbbc1439e3c0224f77bd05b92e6ed6d8987cb1f4090e1c4b705ebc6a9a12fff3ba85bcf3cf2ef3935e4a3a6e938c7679dad584bcb9aa0126dcfde5a9cc3b98e3c85d06edbb76fec84e17fc393e76e45584015cbbb8407f3f3e6d97c3eb1a6c9b7bb1c4d296d6c337aa7043fc78834f7892964c307a4c05e2aeb5750281dbf, 1605, 47552),
  (710, 0x177806ab92d66959434c112b45beae64b0b7acb3e28840074a64f57ef1abd9989dfb25fbabda46fef71deb95880d374f6123ccc76177eeea8ee2296d0bb8e1f9b7f041241128522698f484e247c276b61d09f8d07844080de8920ec044a63eb55d1d525597e1355668a3ef260575585183f2e8dcb76b562e3a4b3089724d25af6347b0325b231e21c5611a8b38fb1d8f7f2b5abf029ee43875f73b45b2663bd307d05f38dd3cbc321385d872b8b6d19a998f37fd762eebec1a7f46b056acf5eabe0b63249af1ded7d56, 1609, 14166),
  (712, 0x21f15e2602f796c59437413c4bbba489794d0087c86e3933c2dbb80419e0a1433645a21f523a4c6d57168bdf9a011cd5b5da169f924ad78fcb2f31ee909bb7675e9fe469918b564ae9737b197a5c133ee83d925f4348a2ed81865c41c6a75cd2bc4ff42fbefbae9cbd86f0822b6395596ffd94a07e0dd06dd42993c635ee137045f62af571921dad27491783219b4852bd1e9cbf7c1ce8635325f4f362e6a3b6611764aac9dafbcb54c9b09c8d74645ac0555b35e69e9d179aaa5db770dc972a9c76b4644f1db3488b88, 1614, 33520)
]
private theorem certChunk_23_ok : certChunk_23.all checkRow = true := by
  dsimp -iota only [certChunk_23, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_24 : List (ℕ × ℕ × ℕ × ℕ) := [
  (714, 0x31175fd1a352bb516e8a24469da819d1b4d7ae9134f313add47b0dca7c61a8ba313c4917a2aa04589e14291d44731f303987f000d49a6b9057e0d030736e0053680d1f0b91d8d49a2c21232d10dc3ff05920d54a54a38415a81b6227f76951d20ba6688c01bd468b5502bd3d47e37f10793915f69810f8b4b22a25827c8dc1ca9f798d4cf80333b85a41b36e7c5b263bbc63d4ed109a33010d4d8d683b5d29b16efe864d2706eafa7326b9700935c0288fff76f6b1e472568b1ea7d3394f14938835dc2114495b8b646fa, 1618, 21409),
  (716, 0x47001bee68e2670eeb7fd586e38a68d4f601fa740fb43590dc2af7ce87a3a9e9b4f4af030620dcdd3d9f8493b349e3f6a5050ece44c1077fedbd2d4089abb6dbde9afb4a4a2842c0ad2e41944f17393c537d7886732233122e2e710febc08e14b9872e86cf3ab22d182680c6c7259702c0358d833734548faf64b69eab1a466e2f89bc503ab7c4e3417432c12f1b3f4eef86640f9663b0fad971724da4de962dc764106bad0a3ef8705ea94677efdab01b63a929a70a2151495118bc6cfcc650344f99a8d19501623de9d0, 1623, 3288),
  (718, 0x66affc10c67b96c737acd2f582d631fcd47b88c6a3fc8e8971715b9bcec5fa540bc2408db5457e1ecada192e1279e82a6e87480520966982d14ce9ca23deab8078d893e1d633cd090ae783ce15b3ff224e3214cb722e95419a8e10ac5dc151f7b2685a27270b8685fdb5c314d0d19b9451fb999bd00e276d4246c4fe9a3371ddb26cf9e18487c42b99117e7b1913af2caa95b0515863b93ca1ac4c59becad9f9a1b39dfeddb05c00835b799096f86fe7473280fa21c22acb6a7bec187e311977f5ab7f7c8eb4c1850b0bb0a, 1627, 40329),
  (720, 0x948422c1a93a1b279cc87af4a7f7c0d6d7dfc839b3cf83a7bf2f4a8771f9882d95ba3a03d5f41e40d961dea44f013e9e4b49f0cb034340a09d34475b9edae6896fced5549b9026b56ae45805b885907f27e114895c7fe784dca5b79de82c9740f66aef66317dc6b63edbeb137b9a165fc4495fc9b5111bedbb5d07264d89f4022dda31f8046c44af9f0a28f12674cd3f6a996997afcbaef525dc6ccdb8f8e6c8f6bd8eeac97810d1f3a5bfab613bd9e55abdc7a47e89e17387455263d539c5648d14a4656b5f6be977afc3aa, 1632, 57364),
  (722, 0xd6cc44691323baaa631e61c7d73d7e7e17fd74dc91f5f9a69ed61f840d511458bb8e1d061374d37c1c3af957e65c7fb10735e389d9a544cb7c58fcf785836efddfe26d7e6d2004aa7bc27c7438c1ef97040d321fafa03400cf7cc23bc8c99b0698dbbfd5035c1f5b732b94b32ea14235c159273a013c9c637101752608a33bfd5e91f4c995dc456a5ff8306d4b7ad5e9c77eee2f505e729cd513dffef3b29f37a2251d3d4c73fcece40682491de37780408208bb4132d09847ba025e8d8e05936d5ec84ed1a20b97cc194ddbb, 1636, 15033),
  (724, 0x136a9297207de6ea967ca4c0006aca19dacfd3424a17f832479eba9a5ba6f310be87c996db55b791632ecb478f36e186f35101b98cb12b5cf547225fae4fff3fc3a606ad413024ef0967ef559066a20fba0207c902c3f51248b0d3f146c284607711418567d24cad10cc3e91ee9dc63184e704980dbc48c5366d4d3196252bf8d2138192c98c9835d531a202e34da998fde5090eb14ea42dbdf5c9110a401f4b7348364e5bde215f270f2c71fa0d7797f5b8718797549c3799841ae7d6184ea95bacf3d2f824c44e063c73f4cbb, 1641, 34764),
  (726, 0x1c14e7e40a5aa3e53589d74b736e3362cb7909d03e7a1139dc0401e2d717a1fb2290d679af3c15fe509438a53a3e0227e71e2735b7c39c839226f6d42166d6f5a1573a51625dac8ed828cf2cefb1d0502db863556cc7abec368d3992e58720711b08bdd445c6ca471ae454ed096a8f862304b33d57a78f69f1b067aaaa9940f5b5d34acf738474b3e187250ab2ed93345b6f1749145756e95aecbf71a6d860c1d9fcb6850f04058a1857a807d4ec3a86c5392eebc7808500f93022e515f5a0e77461f12fcc25230baeecfe848c56, 1645, 3157),
  (728, 0x289d44290f9535e83b52a1fbfa8b6cd07ef0af71cd560026c8268dcc4d31b2aabfb6a5aa2c4bcc422101442d2e0e32c6e88eb0be27aa170aeb3c0b48a9b61951fe0936c52c9f95167c5eff5568ea22189f14060dd11af1aab63296573705e843427b228cc128c76f4af317682633f2caf912c031c7e03246c8d9cc6e3bf32bb6e8d3b9cc4c48a4229cca65fa64c0995e06f01587daf0e72a399409fb8bc98146ec87f1c191f3c40a4c47fe09dff2343b7fd9953c818a9c48dad213b8560a05140a31a227423f98df54ff7cd795486, 1650, 41468),
  (730, 0x3abd7f14ad401050d19c6228cde63711516fa63aef7035cb79cd1b9735329c01cf83efc69fd4fc70b046eeab0c2165e947851e9424e5e003ead129484fdb27654f9b1fc601b62a1f15a38b6c01ca5022f204f652bb1e40c4ab6277c27ce089456b5c9e04fc7d79a43f7e775aad7a26472c18ad2526253a8f508179ba988f0e240a4d34448e109bba32ada8ee9c873f985702308ff255205493f65d8cc7f47050bd9201b21c2f44a757291939d554310467ef8465520a4994b3da4c58e6dfce47c3e7126070a87fb138bc4ec6d715db, 1654, 61549),
  (732, 0x54f4a1516661b77d1667e327ad08966ad6f2a4dc17161400d76b6db82a26f5087d17d99e000bf08ac9876b8658473ee18a7824d145ab819464c6a1d6201ae80f54c8622e69ba5687e7b88d920003d219c3f730709be0fb30eaa8cbb46b528f74c9ee955db5cfe3566df9654be9b3f8060ae3fe696b17b262ac3a84b8ed8678c6af160a37d709bbebd0e70c5176f606196d00b31db1d8ae94edd5a7f6916e58ea62d46dad9903461d9195fcca1d3ea9fcc49845b9be9147717e8a890867a6d8c7419ffe1714548ac329df8fe6a75a90f, 1659, 45554)
]
private theorem certChunk_24_ok : certChunk_24.all checkRow = true := by
  dsimp -iota only [certChunk_24, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_25 : List (ℕ × ℕ × ℕ × ℕ) := [
  (734, 0x7adee5d8de0ce4d52bc59464072de6115c34624b7a64d99f327b58630b8be279e4896604d7016eba5c19c25118be65a55d7e4bae763a5a250cdc8e143e53749bbcb261013e9bb692a61e6497d7f4290e730140172bfa53c3bd0264a751ca90c8503b387f0e5d788b4ef7c5415303dc1f44bfd3629497b3ca3dcf0732ea97450b8b5fbe24550105f756ae68c7b6f5e73aa33904cbbb7ce5d1682da3465eec0bb5481eb78d2d3ae9330eed0123f6a0ec91bd9c26fd9d6c7620123c1b6310ccfe6418ab6cbf22a4cd72d9869f64b6cfebfb, 1663, 59491),
  (736, 0xb1b501f6a9070b1dfaadcbb84f72bf375c97671182461c11054b7ce04777df0f23fc4d41814d100c7d50ae95417d93818a85675d9ac8da3126b4b081eea5f913ec0879357edd2410942382a27aa88b956660b70b977f3a0f5e655e9db33f7f714d5a988777ba67ca0bd2b513a82f36b3d0f9b644486cbd8770e36bfb1d850fd14c3cd2078516c00958fa91c9dcc46beb4e1fdacc3784eac2759d3080c27bd8717b324a5fb0aa234b6d18f1a9bfacd7a2ae996fa924650a0b1766b1936e4c48e2d2417c0ac6e9c8016b157d5cb1a45ac3d, 1668, 16090),
  (738, 0x101043b51a40bde73db1372a05ee90d4bc380d3fff5a2703f909b611fafe3d4ad2414086b29492aa6761f773261dd02bbca893156ed165fc6dd70d773aafd801bbd90bcc33f2168ca250a1828df37e5bb382e4994aad9a30ad6c1fcc6f1662786e436e06fea67934d4594c497eb6f3d450d180ccb2a1af53e188b65bfdd621b6a2e12ed6ff2b353c863ece8a2361b3bcd8dc649141a20aca16937555f476f6ee7e86025a1111344ccdc1e8229fe76c1727df1e18ea9f11f0952f825854c27af35b6e3d1bd78bfca08898d79d6116f6b6d4f, 1673, 8320),
  (740, 0x173b8a5fdf3d9e5bee806f13be7d4fc49633030fa74bcf9562da45b52a0540e3357f87e57f4d3b6f57f0abf23210850601731499e016dbd08a1430aa83a7ccfef7084f4c0d74e00a9a73253edcd4339a7f0ae69ef25878f57fb282fda7c635e93c3c43216480bd77c54f527be4e880f9271ba622abaaf15a57dc3b36b9e4b1cd5588fe7d083f121990f269ea568c5e4e1cc8d12cf04d2a7dcffbc0b06e02510ee9d1f4a9856268c5d74462a9ff49e6792ddecb2f1539eb0b3282ecc509a76a38ae903e7f479845fd7426905339f63d9a7b27, 1677, 51734),
  (742, 0x2199e350c4f2e20740eb8a3ca1be1e7c352de38614544cf2c4f512f02e9051d6182327e865f454966bf43a2513d7a4441d27b82013a207726b71a3fc128e6f0636cee04def15f3f95b890ecb49968ddd9790a25275938887593a8b29cd8b9ad63e14f26e06199a936525ec9066062dbd6c3eb946d3edf23461872887fdbab559cdb84872ae6ce2c252549d07b914e636f487bc9c9cd94fdc9bd8bb07fdd18367579902b0e7ff0e8776fa1ed1e15da1a53fcdc18b62472732c5a1ce54a9856f3150daf3820f3fd5521355b45b66212b3a0119c, 1682, 58672),
  (744, 0x3098da527e79374061d113011ad05d8b7041c91bf4ad5daa01a0583c9f8f9173fb473d2d0280370c4bc053fff314d891f18f2eb10444338ddf50ced00f48834468572cb0fbad52205cccc334e08a8d6a89d2efea0ff7529ddb0fd04695d9328783e21a312f0bfe2ebdb40c027171d339b3089966829f73abc7fb3f9d8360c115932a1f506cd02915f07fec48d34d4c7112b5f960c2afd6aa541e063174f2bc4ebed3d514d15ba61a35f3fc19ecd55ae8d96c4c90841dbd6cf2b4ccc7fb21298c87a9f940691612179210864ae5623e1f5fa841, 1686, 46273),
  (746, 0x46491f38392cf3d0d19844adfd527f3563dea2a4fe513c206c40d9eab8350829520344f8a698bed0db096db368dd0d91adef2c874338a44e7a8b2741408dcbf8ee7341fb7530310a64e334842c94cab6d1a3dd0934d070ccd68eb36a954cdfb02fb84b9038ffbb466fb8ee516966a297fcb6c572e874f66a6f00491380ccd3357b06349d68bdf433cd3da922fe7006d8dce3649b21405056c25b91be16965fc201e5d558a723d1490091c9058a0ad1bef6002156b5455d8cd23baa9bb898c72e807b4c12cc3b7c3f4a80e9d35186e42c9ddfe55, 1691, 26904),
  (748, 0x65a754df96e108cc77530175de61e7ae3e9b28afa647c0af0ca2dd5151b33c13e6e771e7d7a7f9541ef52704f17cdc5e2ec437377ec971136d1a7de89f0a0aa527e65cfcb1b4af035aff6192c9bbd5c81792d202b1523c0af1bc0e2e47c11fb0a3fb844e4530236ed7004c791b8fbe84f2f2933bf153d9cc91c523d9b4365fd23900e6837378c57027a45241983273271d537844a50b82ab09391b32f187961d5f8e8775ffcbbb59e3972b4c0bbbfda0b02b973d5ef818d4193128292dae9f515529345613e0045f51defae6390726dcc9a9ba8f, 1695, 35838),
  (750, 0x93055ea9756e62eb94226581072cbc540b3400066b060db0c96d064ccab7c5e4fb49a1a3312fe41d8371520a169a72ed324e22d1e42995e9937de5dd5bfdbe580ebb6a8524314152b1e1eb5e0fd00bc7d64e5ca743ebb1f1ad971d52dd9d9c4d7dba3b382ff62bd2dabe1aac5d361f0e00a6743f900e14c9e152a3a36aec302df2ff0a944815bc5179e64214aada850f99d9d4f8493f646c07435a7e124257eb7ea0262f4e0fc49c81acdbac026f2e0a7d837c6763ebe93352cd8eb54f66dd063be472eb730b023baa005208a3c68682b19eaf5e4, 1700, 39588),
  (752, 0xd4a2ace3092ff5083f3f4a37ed1e47032729837a9f3797703c810df5a6ce4efb875b4a51fc3b6ee3616c08f96adc4bc1194b63d161ad832de6758e4797a0422e2c2e40e20c9a7c4db41aeca3617fff8d90612b1a0d9016fcbd1076116e1d356286cc5c9334a8d9d821367cd5d86f195e44d7781900ba0970cc7ad22a642332d6b8d66c92288be2184b0496855ca3e79e818006fafbbc0ace2b2751817d28372c2e045dccff5ca8023a932befd147cbd43554b5b5c178f454c4c55348950e90be5c52afb96698d555c01786a2ef0cf9bb05bd975e11, 1704, 64857)
]
private theorem certChunk_25_ok : certChunk_25.all checkRow = true := by
  dsimp -iota only [certChunk_25, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_26 : List (ℕ × ℕ × ℕ × ℕ) := [
  (754, 0x1338881731048f9661acb62741878ec378b3e395dec38bd4aa0d4c5ee50150414a1c869459fc4c8a13fe159f929f3179e441562c34d23d17fc42159fe00e074ad66bb540201d62d23c50962a716fb23a68359a1e593a544e722f4e319efed208a5bf59946dd6e8f11b09ced7ba646c84983fc9f30db107a64255337fec2f1712aaa176f26bee3ba12f6453f83ce5583c8af82326aef3e07dd350d890a76b3a340edd908777d0d9fdf881b4c27234573f4d3b4a1550f3bb444eb414fc3e7fdf73a0e8f1fbdc4ca59567e9a9ae620d0cc4bb8b91a140ad, 1709, 4748),
  (756, 0x1bcc8826a570f9f6fc691ab2623a91445bad8b7854fed99ed4ba90be469b02679c7cf46019e0ccf112f367dba966661ce5769a8416b6cb7761ba8306b261a72446733a8cde74a990306c8826003f83dd6feb195e20f6f908a12585f1b9bada223399722a357baa78818e2251093a9ad49a5361ecfdaf0916319e498435b47587d4a1f191a1bcc1a4947d433b2fa3418d85f02af66c53c7bb2445a688f59f35c9bb20b6043e42b7160886c2f58eff5636b2df3d8b45c796fc89788a111c4f79ad6b2fdd30aeee4815f05030d684c8e32e3bdf71265ff64, 1713, 16869),
  (758, 0x2834979d57c1fd7baac76001a0c94c311b7b6b6e64289ced4f10283be713b5de8e98ecd662cde891a2f6dcf48321485df682a16f6ae063229ddbc6f28f29e1766f687e06cf36c6ea38ce3e992e4109833415266811d74afd591a67bb2e52bf02f51a565a42720b7311218ae27507850af6f32c1009748423320fda08116af4ae711bbf985b7fcd8c5369c0971f949f88efb2a48e3cda4a06557fa37a2f045a7c6f57f986fdf7a0e085d42898e3a7088cb6872cc5fe2f758e515090279edd3efdf60cbbf27d3d17d9e1d835fd27371abe046e02baca6ba6, 1718, 55100),
  (760, 0x3a261b6a9b5a784613f88e7d5f48b7b954afcf2a4720429f54b2c4040c57f499844351bf5ade905b861f7601a8b41f88c9f9c9217b8faf295e0755d1272d1df6de716278edc425fec8e200c4268043a6cc47f94bd89d4d1a9279bfe99ccffe2f98cf675090f2b9ced6c2285f4b7701317741cbb530ddfb654ba81f540e80dbd657f574e82387ea2c9ae64e84344b7f89c4f863eb7a95d1d4986b582024a5a34ae507fb401629f80581e5f9391f0d4ea6cbf7af9130a51073b1b2692eb5022387346297e1577edec3283c803ce47957d586983b3b3e7f489, 1722, 36557),
  (762, 0x5419ad42bdc0f94f7c27d834246b05da6dd23639ed6217f14807768904037cbf2306b03cb4e7e488412cbe99f0b64603c67ee53fe4c3f64e4425d99649ac9c9cbded40b9b761fe2e290afaf61ce97efec8d3c90822a182e95d42bab5c4f19fe45b5c8302f093201d3d2eb509d919dfd4407631680c39ece5bbcdb9aa2d4917cc97771d484117e5fb55b22ba4612b5bf617bdac8c38f4851226f43aa66165bbc6064a99c51f812ae25258e4d30d1bcbeb54addf0b7fa16fc83696141b7888883f7a2e1af9448062c65e44ee66e3d0df7b623d5b8e5d45c750, 1727, 53042),
  (764, 0x79a23a2202e87f802e9592011b51a4b92ae309a50f11958bdc8e7d47a9e826eb95de44c10b38f215f56ac5fac3b35b9f445747a6bbc893cb2505726a7c4f532f4fdb42b8b881c64a7fd486f3cb19cff2631a67aab2ebe05370dc278291b658c5fb3c7b35bb61a8a5b6430842b98d0f0e9b880da51110f9a1756c3891c0710cf9588664e858afc6ed748c6ca59467a7a44a9bee63a0042e70fbc3c6c81f12938b109e85262139430905728c299f9b69c953f5d7b54119c9dfce7ef4dd165ad1d79ef9ab647eb85f1d5cb2abce9855bff54319d53e1c942c68c, 1731, 10493),
  (766, 0xafeb0245b8e4a4eaa6a21a480cf399cb76af0155e32b745ffb8fd7eb43c0a764ab25856252136619dc86cb29dd79e1f76fdbe482cd910b2a670ee999546f15528238795db9348df8bb8eaabd29d53dda5c10f74d1faf4b40ffbae7c04a2d2c3e5cfbab179673361121cdce77c9fc5a8d4d6fa651a1de759d5bc13d0babdca36bc70de8b9da0537ff736d6ddb4b6546eb517b2ca5f2051de0931cb76fbd8c1709f8a457d23947c0c990ea097355df8cf2f84525682c361b7a7a87d240405e486e0eb2aa3a89be59cfde406d431fd776192743160afaeb8e3128, 1736, 18202),
  (768, 0xfe6dd4c51c558ebfbcff57d6ef56c8e7974a03eecb22ecc9a1ed11c448a39c1c2cd31caa40aad3ec94560108d2d47e6c64367655964f7592f37ce6d649d6d3f672c227f94d775c7955c28a8e05f8e274e557b0d9681b61d94be47343636c0cb4a838b45851ff00c9e7a48b276284289748c775bdc72bf072b0992aa66adff0a995f60d29f2b48f2e82e42cb2c1c726c32ac06fefebc2cd5001f6322bd4eef69d199ec586c4ad9aa9f9cb5f5efa247d093d30846b2842aa956ebcb678ac3d5cb231bf3003e0b66590f3cf03e669db30d52fd2da2fcfff27ae2da, 1740, 14579),
  (770, 0x16ffa9f75b46019bc9275b94588a5d75ba578ae48a5d03037255309ab5035fc2e91885f7f9c76bc95026634a235b1d3b5a60ba47d208428d50398a15827b816f3a6bf4eb76add3f0684cd6023dd0d637102999037997d4be3806a49d80d2cf4c8b45b502bc6fc04896718ccd2e3da92b838da67a637e5c293ea4d94574a8e1a5aea97279a55e69daaaaea1d8f2133952610fad6cc2426681407fef98f9d7bedc3b677bf81fc961d2eedb94fbcad808a4aa7358d933428ee12a6446d4288b5e12db012dd160a97a9cfd37f9d1aaf2a2091df053ed05c15581b465e, 1745, 42406),
  (772, 0x214349f105c048961fc398c666ace33b06a7af15bd9df49b3f5395ea3190ba57dc70b0236212f430000b46cdb157aaf1e379d435c3a07f7773adfc7cd92a3e7a96b6f01b9183ceec698090f7f04553134cff1cdc5dce95ab92e93a51ebc418f78351c18b19b30b751b65e2c21febcd6307a8e027c9627cdbe74cbacf2b778652fd18b587619ae35e85b8a3e9889560e938b7edea46e4109e39163580c48dc7218e9c49961be7c661c3342f6b022785d9f18aec3748426f24a012deb2871380b51eef3b68e1b2f11a3f75cb9693b82edd58df7bbd0d5e6bb719886b, 1750, 20560)
]
private theorem certChunk_26_ok : certChunk_26.all checkRow = true := by
  dsimp -iota only [certChunk_26, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_27 : List (ℕ × ℕ × ℕ × ℕ) := [
  (774, 0x301b9ae7c6c032cf2c9fe212bf667cc0e02c1d65460f6f46328696373e88bc3c3e403d0e2202532c36937c319a5090503884232be71ee64ae8a64fe6331f17e3c20843628a4822d4111749de8a7f5bbcde16214593709c47426ad61dfc4e5ad4d4b44a97b5650a62fd145cd22d0c2cb028fdcb3b63b419aeaac807b7781fbf98922b2ea2440ecb50dde71797fa13784b2142c00eb9c01416d0ef78f958ed20cca35874903cdc120b4bbc8ec1afe5505eb48dcdc6cd8237cc5b4839a1d4cd6d4ac275d118a09b4c5f9507cde01ddc74bca4f086e5fcf01a1e752f44c, 1754, 51457),
  (776, 0x4593fa1d6ea0b77726db9cfa0c89f5418a3c72a47acf7bb073657f710fe2ff1b61780930710dd5d2b5bbf05a874de73cacc7a2e19c26df16922d33d9dbb444a983d3d66c2f4f679f2ace50e75deedd06010d498317dd8d571424f562125cfd954f6fba4b3b662bea8ec892b8e91f89052e2128baffbf6e55c699dcc85ef57a1fc42efa5f911a24ae0414747d360d9d475fe17be08d02cc7f19a71044c72f0f5a5983c1215ab1b96cef7f8b11efbdf6d00757be0f7bac2e5436185875875da797fcdb03ecca4648c10be7992507ba829c174f474d1716ed9506143260, 1759, 6056),
  (778, 0x64a157c368fad0b840aca90b95fee4e07f9eabf88dc40b82fa526430dba624cdc88e369861e597626380bf171e6a0ca3a4801962a0eac73f9b302e88ae513569da61866e5bf40689709e61f2dd1c8972477072904cc3f0d070d97cf1e794c5788d5c3f24a909e71d23d2f45c52e380a65da7e27d6cee87fed0f2e808de3e02827a558eeaaaf773231e9c9e38d8f3190c6f3175914ef6699d14c059d302f95eb2dd064896dd428031f97b0061f0a22413c11458fa3ae7957cefa3eebebd41fc3bbf5fb05d1cbc2ec36f6b5baf79c387b5f1e39822d549ef697f0162fdc, 1763, 27697),
  (780, 0x918a750ee04db43051885394fb973627097e92907e33fce932b1ef0944d44b5c550aeba2f211a4d967dd976b00a3a397901f468e23348a2d516d61f6a8ceff7a1eb6a67e43fbea48bae4334d7941bf61c113f9a8fbf26bfa011f2039b3be670f881cc9b356b201b01c1d2defefd7e7ab00351742fc914e7e9920fe56a38e0bb10ced4538c04ffbc6bb09bb56a4019e7262f6f6a9f62798cca57dfe024f11a49be2cf60c4f165552aef080638913b28a52a995fe91cccb6136fe1d2fed6d393c46850ecdd2999f6adbe35bdbb98ce89cdd1b573564134625343f4449747, 1768, 15684),
  (782, 0xd27ea81e3f3f1c0d482a6afae83b75c64d0b63617daae8939e9b24f8054015b2a86d3364bd8c39a0f1d235ada3dc1825f776f32f9858d5f9a1e49a92b612fc4f3ecccf994f850532b33615984aa5fb84177676bde8011e7f5615f2d8962eed7550109e5d5045840a80ca5b4a333ff2cff62b3970d311cbf9b5d848ff5cb2a7ea21d18f5eed9d91ae1ba5506ae277f9e3ca798bc3f6e830153be119519c1e30fd6e6aef0ee3b56ebaa24030d45cc3f69e52d3f2eaba76e648c9620d22f644ea275916da06b45d389f46bd44a502fc35cc86811d3ebe3a17068c707ec3936, 1772, 42009),
  (784, 0x1306fe8f5a2c6811687564a655067b04c548ec4f365bd743bc35b0d5e50c5895119fdfa827f46b1f87500ca016453fa6d47cde616121bfca7957bd04992cd49c523748447fb841f7a64542eed262ff4de3577252b9d668fef6ba7a092ca8d07b929879454a403455842403b69317c07735d84ece2371197af3e9a847b10f0da4c97400569361bd090ded23f9fd2d39b5e801d81ce43f94aa763df67f60dae16c937cd12c68e018822ffb11b5acb3abc8cecc8f457aa25162e1b7f71a56b32c9ce25e0be45f230e490b43e91b353a2f2e65054ffd7e317a3e8b1e5266ccdf1, 1777, 64116),
  (786, 0x1b84e2f035e0ae8ba219911c498d40841bbcec4faee26e4182610a12f5fd2baef0075507e466aeb21ae76f3d18ced3aac96ed3b09ec3a3263deee3f634db3f284e0183d0116bdf84f739db6c72bc1f9a4efa13ed4181371a318c00a46bfa40965a83124127ac95aa1054ebf1a09c14420b6f826e5b40e3ddaa64f82efc2772b48400eb206c066a62ae3e0fc1945a1005daf735137ca542168545a9479684609a1d31cf1da00f95b1e899e8c946c567604553c7d5db82890a31ae7d5fc29b93a19e93a3acb0a5980a244d33e0f3ebd4f83800fe8bb0a502f477f1e9d09d23a7, 1781, 5925),
  (788, 0x27ccf8d783f36dade189fa76ed5893320c08a65c0ac5ae2f742c246c6c44d75e152cd2f4fb3fc49f749bef245c7feb86defe726df017a66c8ed9fe4070764a38c750d6cd73c6e3d1b5f8ad2bdeddcaeaeac8831e635ddbde921ac5d7a30de30296a1e5978badddfcccf3e70d3dcd733ff0668e44e875aa41328e027d9e925a8f94774c82cbf2b794ecc69a419284264610b3d5d2766a51911b7ff0ba23910fc2e1fad84e932c601229b8d079ac6056722ce42a325c3cbf314d6c6f4b66fc1ef8ef54cc862fdc9d931cb66185a6d69624ea2002ea8edaae1e2f82fbdfea55c05, 1786, 29276),
  (790, 0x39903dec493867cee61cbfe826a96a1e0de82da9f76e93ce5be69205f3690b99fe03b340c93b9cd977e411f5f22db5432f23fd27a1416140277a4007d3cf3a462d4853882193ee8752c25b285f186285008b4f8dae5347dbb71e03b84f22057619c349d9bd5aaf85a5ecbada2c11c4c84c9195de2818d6881a400c75487b16bbf5295ef8e37b079892d4196d36ef7ddb24ecfa264c1cdef2b54e2ed90143f646279dd9d61cc1d03bb2309bed4f40c7a8ae30be4b3602cfb34e28c2816fbbf339489434087b76adf3ee624d0185532aee6bf912a0077a5ed83d7a9fd4b2eb41b6, 1790, 60173),
  (792, 0x5340ed81474ef495bb38dafd5f8a466c5bb24f70c60c322f98bd61664608940613d8e44cce53359fa10c2d32476d170bbe2110d8a2b92a0beede80be4adfb65ee61ca170dc98444e421132b786152751c397daccbd6972d230f9ae16abada9a1967c3b920cbb64e59d828c269501e5282818a040aa18c6ad087f74e40871462568a3f3f0be0916bc381e7039fa7b4490a6101e3e043540bb3b2ad36647acccfcebf52758a2faddf68115220c063fbe3ecb7c9a23a7504fa2f8e05ad94843792616959e1703eef83b954737f97d76f86807f0ef14a1c61601ff7a1b8720a47b414, 1795, 27218)
]
private theorem certChunk_27_ok : certChunk_27.all checkRow = true := by
  dsimp -iota only [certChunk_27, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_28 : List (ℕ × ℕ × ℕ × ℕ) := [
  (794, 0x7868be9069eb60c14b7dd407ed31faf3cf3be9eeebf9f6bd90a46a82f5f90f54510107d25c2c6a4d74d0dc667af150a7af244b8e7d4b0ae860378cfbaeea4965105ab4557c53ac2f31d0e01b185718506cb8b2cc1bfe2758d1551c3c9769ee0b3c2e3edda4a8a90b864a4b019043cacfa8609dacad6ffe1a5da615e5268fb5246d08b0740a73687f5d1009abab0ba528ce68de96773385e16457a6afbf5da374c5c755e48e1009d5717df9af3da0b020acac83f80274e3ecc53ef1105f0fbc43aee562e8dc6f2a6423e6bd9fb7e3a57a17554be0cb6b66be000dd75c26f43940c2, 1799, 24125),
  (796, 0xae259ef78dc70c2e32a7c75a5f6855ef6de5d9b590a16a952f2a6cc12a02a89e2139c1f6ef6cb3e780c8a79e6e21400fedb73cea7392d37d175b0d36b3859a2912e20ff17aa58f31d8c3ea0febe1195cdc2d3706e54d4abef3541e3bbcb6d898c5cecbea8cb12d2820124903677d5caa688aada6920d70eb001a10da1622b235f18a997e7f14a3cff81eba7df3bfd58c41bc8e69643eadbd55e020b1f240d85563554c5db730b5cfe3798bce98a32c79b53dba5a33691bac2b674c9f1b1ffc2bebdb2f6342dc185cf2b08661a60d1f9ad488ee4cddc7effd4fc368844704e7e9f7f, 1804, 44138),
  (798, 0xfbde1967b5102c2c5e6906a35bfbd49eca92d362c45a610d42bc2c9653e7f43eb3724d08e864fe7d66b5941ece5a891af04b7476e59178ecd6d3fc03a69a5b249b70c04b0edba11a79bc93c2ac2194f9de27b35dd6723bf88bbf8b90a3292d90955101344cc051566f51449b997b8e9c078b328867b72031c6e4894af71b57375806dfe449dbabaa0e844cec1a091288055ad33f812a62bc90770b3e6baef1d3949f5d55c3abd4abfd4caf4a5a026cd58ef678c4b9556e621ce5b7a77fe9fdef6f603a5fe9daf5bd6fe78457a70feb3fd60229ffc5849c13118578efd9910e6cfc6b, 1808, 16691),
  (800, 0x16c463e04367fe52d475ae90269f985557dd756ddba0490ded6ca1f7fb70b0c16992fe0bf4b71b9fce89a25a11b5d5557670a0d7d0c7d31ccf949520335b37837f4b424b43d2eb892e2aa0b8d1609db7a4a2367d8095bc69c3410151c808840201342c4529d3d6dcb629ea304d2f797b4945991e68d1abb4d8f19fbbfb321225e5bb8cdaf35ea05395335bdcbd2287e3fe4956fce4dd24ef1758d9c268c2405dbd8ef2b5b0508718ff7f917d17ccef89219e23d012658497f0db1f5da4cc6d76822b1629a3e75c239d0e736ad7bd504e9428212af6274a95f5b836f6d591b0361a5696, 1813, 4294),
  (802, 0x20ed8fc1b3e5a732d3ff1ad89932643eb4e770782d0fa0b791394f1519c27f34b70bdb0efb6e83a9c7c0d3e28f2c62f176b5b8c7cf6ca1802f07c316afaa4bbfe6059d0b095c2e23a6d2258dff57cae3ddb82a2f9b4fa0ab2aaf25296cf3bb3b1fdd8e58ac4f611e4bbe66c09e5a24df66941586a3f6388ce6fb876e8d6754238c18d09da815940efc91fecc23c66947927698628439630120eb2de72459397f049adedf376f93576abc329359f19e095095946f7ad11a4667e9840068a5397f2b3307201b4dbb9649a476956ebf8a8b7eeaa1c518d30e29c65f693f0c4111a8f8b413f, 1818, 15072),
  (804, 0x2f9f9e4916ffd040179294baa75238510867dc011f3985316ccce23db5ad461eb8b4a7a42dd6d3e2e23b3d2f2bda17ed756b3f209bcc0f8bff04752d1544d3918a5e3c8fcb36d1cedd6b41597da1aa66c9cfb43b2a97524c413d80819981040c310689f021c5044e79537956aa459e19d7f5c229f7c9962b151c984fef0d9c175de3faa4d3ad5b2e02402f7dd420b1cc9c8abb2ce8ed7ac1d1954dca2f27b69ff5d6cf6a6237122075fae33973bee65b135295d66624bf223bbb15cb23eefaac327d6d2416cd83560f9c3e4daeecd4746d918b22515bb7fad2a009a2983b3a64b4ce0f13, 1822, 54646),
  (806, 0x44e0a7de9407fa52519f3914562b614a59c0e543d9d3a520f429e282bd00c2c0164017a53908e22d66bf951d459ca4b6dc7a283696a6dc1719539a666716db3b3011bc547286d6f107f99acf2ee8576e13f874df16552b13b24a4e690b597ce497a1c6d383d5e1fac80d5362d140fb406dc5e1c52b2f4f279b0e9236972bd12c75b40b8e5a8c6c7ef14d4184f638ed170251bdf1da4f9b57ffecfe6240e36e294dfe8c2e786f4953742a50a47f353d2aa66412245969809b5ac5cda4ee47a180e238d565dc79c8da2337e6fddfe82e8d56cc314653a757ab42c5804cd2289d672a7770e3a, 1827, 53960),
  (808, 0x639dfdde543347a7e3130b1c2105404dc070b953898e44b09acd032afbda7515d1cdaeefaf30df4ef36deeb0841b672873d27ee0cd6d7e1aec64fd0b2ecf947c2d5ffb8696379befb43f4036828ca7ab6337a451d60a2e237d1c7c9ebe6bf120ad4bd4bf09f06d13fcde9e5eec1e3406fa8abd8888758ea34b61b1398b1710a57f2623474b5bf678ec5baf67c10ffa5d29323efbde14765811f60f471c27dcc50febae2945d7d5436430f10a5f540dda917465eb6ce8b20d865dd572bf10990cfc5cdb1f71041522cb3c63537bf78e9711fe25ee4cf96ce4b06f9074588b71aa4d91b886dc, 1831, 6545),
  (810, 0x90135c03764ea2cbdc775a81998071a5e99fa429ce9e0aa41de2f12b1e40c12060cdb7fdc2371b53e8f4139d67f20077e87a5d54df2bfe7805b400427168bf31074d5361ea1eb12ebdf3b786b137c44ef424fa2c3b783c904fccc8eccb3f230762afdbbb32352be4a7bc7358afa2d5a32f88587c85264124dcc7bc3913567d17e42066f0894611db5e66f9d5a62caa6226a4420098c6059bd9a1865ad4b16afb0bbe5916bf7b05dab13dc6315cb996b0deec7fad58d724f9c5ad1744f6d1fa4fde1a415f426a79924d5186dbf6d0de4232865fddb16ffb7a8d699ed549bb5cece5200e5fff5, 1836, 30584),
  (812, 0xd06027bd93f75d32c4f11b23219b290da8c0fb1307ec7e1bbbbd2eade728680cba70dd9f1333a5ba29fa610e5867700a70132445c866de17d3a9b80a1ba592e9661219f1fe0de452c423bff18e2bfc7f276823a144d6b493b3695c2b5bb110c286fdc2fb3640dceb63e24006c67d126b15499168931e4761fe7b6f5b63085669f0d2e28f12b145f6f51414aba01835e445a67f6b3f68678022b6533f23162e9a5f7439166469a7de0d36a43361c51bf726e9655ef8d74b4dba029ab46afa4201a9a71c675bc4d8a3809dd6bd22667dba5ee4eaf5b01b4a7cfe1f8cdf2a2b59e8165f1ae68378, 1840, 61097)
]
private theorem certChunk_28_ok : certChunk_28.all checkRow = true := by
  dsimp -iota only [certChunk_28, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_29 : List (ℕ × ℕ × ℕ × ℕ) := [
  (814, 0x12d5f4b3389e035defc11ff6dff24b217ba0706f603e44303a6ea8af2a91f63b16ca35de931e1232d011fb26bb3af72ed1b913ef0b2d82754e079e2af158f161ab1a5b2b075cb40ad82ce0bf5752ac72b0972a5d0cc636a9f91eb772b0a231514dd9ec8fdb19b5c21a835278ed1ba95df6e0c3f06c7ba2c93e5bab8c8ab9ca29879228c57088e646b617b96fd72fc4e39fc8f64103ed8a72b5326f28ed3f1534c5ef58493ebc125b934c67f0ad1e9f37c8559b87667e24a7e7bf59065deb9a50b14232409a0e7ba7903fdf5744bedcb7f1ee25ca75c7bf4b3bb5e81a7f1a9d1ade14a30476505b, 1845, 980),
  (816, 0x1b3df66000a07bec233b2466ab55989d610071b988a6e923506785a9a6c6c102dcfe707cb75f76fa1f99d9b972bdeb8630a8f056150b28df175177e3b0373a4aab9430871dca3d4de1fea0fb4e7b25cd75d1b98cf724abbe275d696dcecb729b673b59f4fa20ff87f364db5b967f0feee1c47ff27f98cac873bf6d98e456b1675f749597efd5f202115cd83591bfe257b76e47eb2ede8d1fe7413dc301ea6c2c3effcbf1a287577c6a0c1ae6a4d274d2a3b0effed095bac33547f2c46c1b950739dd171f627134a194ea4452335eda0d3a6efb4c201e67fa7c9549fd85660005301d772d9163b37, 1849, 53829),
  (818, 0x276665204d2230e96cec0c909a3b78ceb28f115e78ec420390e3aa82d0780ba5449296fbfff1adaf5d71b2dd2269cc57f0873b3ec3a8a77a2b4821ccf8ed88d45b7a53844f099a4f82b8de9c38e98a59c91f932367836f0d1afec32f8c17b01a61dd26cf17a25f054ffa1be946832b372d29f215878d46469f696061e7f2a90d49aa5ce147f58011e50c7675d8e3bf0be3c3228fb2b285dfaf61461b8cff4cb20c5687cbf18e1d35b6ab3b6610575db3efc9a9ac48ae0b7efd7c8b9d0b9477f8193d9ec86e8a87b726c561a68ff32140ae1ae9f6464f78a7646df1ee60154cf2b3e841f953f9a7be, 1854, 1516),
  (820, 0x38fbe2ac239ee7a0b0255a63b6b18ba200d13386456b5cda6a58391787100e774531dd30efd3142e81444999bb7084c1406fb27129659fa18c8f3161b647382ee504feeec8d81929e9cae2dda5f217c5d9ff0942299ea196826bfe483aee4dd73f95963a58969e40a875fd158bdfb42d543ef617af29dd94d4609e504c59f83296de97b3ac0edade95229aa02da29d6ac754b997f457592a2c41163c2d0000c2b4c9d4640c374b95730240357788415973917f009dd462851a399b54b7d3479d3044f985ecbeb503f79b1e9f6eae84eff07fa04a55d8ee585ba313bfbedcdc74392bd98839a17abad, 1858, 47029),
  (822, 0x526a5c5ea7c50fabc5d08d4de5ea321a16bfe47257f1fb980f275c01991748011709c3fdf27263384250f98ac25bfdc00bff070afa85a4819ae6d64e3c0b32c3c10a2efded29f97fad58c2164f38df24c4349da36c58f36350f4297d8f44b9a9aaf72849d15385d63cd8bf859b138341e9e00aeebff405de52da25785ba74a4ae5c0ad5d493b1ce210e348b35f3183d8e4b8fa90967dd194064bc33d680bde1fefb1af26ae31099dceda9247b1374d2958feac379977294d768cf2fe1f3a01b21d10406652b9b8d3c87c40858dbe5428ecc788bf2d16632de47d82ec39d74e00738a063b636d4a29ac, 1863, 5602),
  (824, 0x77326aeca5ffc8ab9f5e65bfe1e7608e7eb021b205824f150dac0b9ba9be6980647fac28a735e3e71c83ec90e32ba4138097f2105b90dc7b17ac48778eac37127b28cbca1519871357339531264c7494facc4eb106f906efd94830db8f22d7c5d44ed3eed1083419cf3346218b9387bd513c63e85a2ed002210444560c150f17251aba29a1e9c21f497143a709091a213be0579eeb4940dac0aa6c4398cd680a9fc727d660c3a46aebfe666b5a477fa2c416876f8a0c06c2e42bd04b697ce19befa7adfab95605d611c602a02ab96e52410fb87ac513c11a9dfd2e83068c3d8eeb51b643aff176e849d, 1867, 15261),
  (826, 0xac64cc29fbe2d91392fead4dfd28f5e94f3fbd17d1ebb9e0e108c448c390d0266320e7963d7274edffde5f52ae5bab6975f43314c3b5f6e79f8305ef2a468ea23cfdb5959a5741323171318cd2472fa1285f5954fbff6f8f9f2099347a5470d290856efe465d4118b0fb52bad9dfbc24362a939ea1877117fdf220dcc80b14a87c01a22b819f567ebac1da3202c8624d706f913192e34ffc8303a430ca34753cab306bc95cfdc4a3c7b3947ab48aed9ec9fe80286c87f136382193f1b25373c913a7de23b1c06168c6a1c50f1fb88c47ace155e28715daa258ac0253b09e694f6f67b928a16fd851d57d, 1872, 59850),
  (828, 0xf954f8098f1a06c8b4373bd3acc880894a61044a9269286d6ea97d2b985eb14f3a3ffc35e440b1082792483d4c86574fdaf651cdfedde7a0d969b0dc9b432bf6876f3a195965642c572461ee5824d6ee1ef22faf37c28750b8cce7d397eb662bb4e7cd66849350d1e7c342e8f0e61a4b116bd707f0a13670cc20b8784bb9a5be48cbabf78520e66f47801c1bdd9c0a9629e9547414bf7989a2a1c909a9980928e1c0cc31a4da575a135a6e3ba86a6161591704f3c7e8b98dd3e427026b682fcbd33eeea1fea18948dccf4445deabe4820d03ad5cb946496b316745f3de86ff2a276d915ed5f261c1dab62, 1876, 10131),
  (830, 0x1689b68cdf8fff0c778a9a5a87ba5758a118728e99a2cacaccc16aa341ac158d4cd70c2d2f00d8e91ee8eabc3bf06dbac7b68fbfab1f5deb1db6e4320bbb857e6a48b21c86355bce9572f128e0186a227819490a5e9f8918a2ae0298696f0f07411db0a166e4ca52156cc55fd07006fbe9798c45c34e11d2ae7be94b24d99935b76a8acd8c3998093ec193c37ab76dbe57fbc1946027e318ebad0d4ca47bb94915be6349020196ebca397e463b2bce3baf1935820df4b322b4f5e541e9f28e202c772367d9744fa4e366b1448522151e0f110049af8b01e2d9037ccb5d6aa9940c57a872a17e4de771b2bb0, 1881, 23802),
  (832, 0x2098b283977a7d79db075c01d50d42a397d9ff4d4791b5b72e6423230ba412133be9c32731e2b92c0523bbe2a3e71cd494e5dda3fc0d4a6a121fb96f5473df9e1289aabfe6ac92f8cf7d1bc3b326df30c9ca667963ea136e46558f7ea625b3e1f648d5691063586c134c99c4771766ad908b5012b765ba23764de150ab93a9cba0779400fac86954b6598ddd63122010423e94951889495fcc2d7fb073b1384b76bccc86f2fffc88ddd962afc20448626afbd9a26cc8df3f0f59c855db638253c99de6c75ef49f8656814bcb223ecea2c26c672700a879d1ae80d766c1745da74d2640ded599903744e89bcb, 1886, 17184)
]
private theorem certChunk_29_ok : certChunk_29.all checkRow = true := by
  dsimp -iota only [certChunk_29, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_30 : List (ℕ × ℕ × ℕ × ℕ) := [
  (834, 0x2f24e1367ffcb27ca49877004fb1e17ede5774c95e69cb3d5a7c3f1b81b994d1f914d4707ecfd70767deb9c496c7639ca60792614ce3e8343676789da38ce2c9e4b220a2b2ea864919ef58b47f1e099aff43fab24a89bdf0e3cae9f3f61a564dcd548ad355b3e829be9f38d45d6f79dfda2549658e282ee99903b93c9cf7efe931540a8e922d6524f723e0e1a57ad3e8118df29d40862f3ad1f0c13be001e4cf7ee80ff846b9440cc49d0c71c9078147ed440785c1412456ad97e9b748cc84c656830d32b51487686eacf40ef9ae04b895cfaa5afece0b2e55c3552b950309dbc3dc65dfb5259080c45acf972, 1890, 18486),
  (836, 0x442f23c870bca9c7cc02dfca1ca96722438a90cf2e701370ec8e2daf66f1d77f73a0e7b4d8f3fd32c3a870a99f772d84abc686851a9ee67d822f0a178bd3af40f3f6c9886a9f800dfd7938797e9a3d8c80a65c264153a373ccb8a3a0fa987264f29577e9a0e6637591f512d6bd6f8c0b46b27aa4bd2fff79800d0da9459109be0bde8025c8dc84effe244e9ddd9b7d4709d62add6f26818b4ecacc80400830055231d0b3d2bf9e3621024a37bd3047769aecd4886d2924f5201412260c377768b42bfacae880e2abf0538498e4046c6aa05c2523be3a5f39d0caee8aaf318f5805b3fa4a868646b2cbff83ebc0, 1895, 36104),
  (838, 0x629d4064228eeb05b957b2a648a641f6f8d904fea329a90cc092296d11e40fb89793d9a620371f8757d9bceb75405cceaa56bbfae0406b0ec957dfd98ce5400ed40fb0045183dc71aa5ed31798a311fb9186303a33c7ec226fee6e01b4cf25ef42f822a1818cd8caa4e014eb2935caec547980cbea459333c66eba632f746e41e88ec04f9ebe1e10e8577904459ccdf86f65bdabc31f196e105ae9efe8b5af59f318d4ccc434c720e9a2327c1ff2734b30c6dba2912d062782f0c0f7a44cdb3a999ed67351cf4453ad57d4fd938879962104992a791cc6725ddfb3b5cfd36b9f8c51f3a4a6ac327ebf882858c6a, 1899, 14318),
  (840, 0x8ea009b25c7c18aa66885000300f4ed293d45135ce65249489158e8620c2583d1927353905086e7b434fee1486035f0b6409e4ca03307241af9cd3d16e937a579a299fc2ce301bfe10d565cb9841d938e088cd1ee7708aa136eb6968967e2d3e225362c5ac9877149160c33a6e08b7f8c6eb26723c3ec201603b03511abffebb2df6112bf9919f9fc1fc4b7ec952c18119d01a1f51dd5a92e41fd34c3bc1de3d44147eb249c2d47acbe5f26d8319c1a956f490d0da73714c604584e2236885329fada28726620cc26c9018b40ad0bcc41c2325f4289571b680d19ea80aeae42c8abc64b00c13074654640f017e68, 1904, 43576),
  (842, 0xce471d88eaf286ac16466b190529dbc5b2aa7d73fe610c644b5bba2c2748496a525b72fb1182d05f82311f4fae1518927675c7dd2ce0d2cf9b097336035f48bd0f280fead01552b4e562cf57a048c397c77f687821792c95112033d82677ead68650c3080c106b14d2455be2b99538f83009fdc5880cbcab166567b36778ade0f73b1dae8e64db78562d136fc5a6bc9dc1ae033c911039f48b66a9210b0fb16ad4cf6b2003336d236fbc5bde5b39f5aa13f9c35c52d7d687418c355bab209596397b1777ee8b0304b4cdd710ab99e0b1066e1ee28d7f29b6b58c8093c416bdd98b0f88075024b0faac36b063ac38a, 1908, 23369),
  (844, 0x12a56939c1a92e4706d71e0b24506e524e165d13ae547fceca400973795e34dc26de7fde9062b9739225c6a9c29e319a113982409ca31a171650f2c4213b051e5600f17824fe72352a6ef521df2e66460f05793d3a4a350c1ce7c3c6e53853c1987de57c14c85953e8ff841aeb529245755d49a6d264fc6ed10a563bc6c2de724202e59d02f069300fc4f3820f4763d5a1c4fd12437f40b3cb8caaa5fe4ae32a43c82a511588f6e264797c6408cbe4e56709b044e38713aa1803f62b46c539ec031f107deaaabdc3453801cdf6e4c3c928e5559891939f993806294cbfebec3ceabf7a37eb2c5b37456ed37d6568d1d, 1913, 58516),
  (846, 0x1af7c09a219fe5045d33ec32a4be31728efb89ec1465cc1d2757077f7f0214db92a8b27044af0bd0d8eb9934e1072922b4a2232168872c91d66e16ee6897b586c83ffb92cbbbba7838298b00bb7387dd904217496800ee92c1828e51a842230031cb7011ca01b9689a0dbacdac00f7d87d8d59ca7a9ddca184667f7f5286d53ce8f8bccf49cbd8e5c06df8e0be261003e7f91db809dd8aaaeb8c83b40f09e2ff8920e533ab78d40d35200d7750536158da17f069c17ee24e14834f5a830dc3ca9af6a5a7a5f376bad4487f67e352c16ed7cd3085a2c8d9e6bfffa039e06f8c0932e731bc886470c874f178eae3083b0a, 1917, 48761),
  (848, 0x2700d9c76c3198fff59b03c0c00611d6ed22403be37bbbce45b86777679fc229681e96c0cbdb02c331ca4b8fa1f9232fc216aa3f7fcbf7f58c173acba0bff2407f5a92a3b7dae226210187ad431477f88dd58a8a336332151a925a0ba9c12e009e9e65e946885c5227f99e023b1896ed7e57243ec599b909fd490046c9084584ef808c23dc44f40c244e49e1b4ab6a0d1c352ddd87bc3df9d4e92b29a4495fe028f202403ceeae17ffcb74b15beb2e5c6bbe9bd7870ac39f3cf7713cb6050af9fad204d53322dbeaf2d336c4fbbc338b0873a9942a123d01bdaa06d96edae3ec1bdbdd9438eaf4ee33a51150a4873415d, 1922, 57516),
  (850, 0x386905c6b6f6117510169cec39d4c5adef13a88a9567f4d53d92fcee105e9b074f1782dc90d40f7064fd997042a38794f977305fc29ddf53026f19c74c6ea5b084bf4b01f0be99a989be4905ed49e765f05472eaf2f4d37bed9ba9f7b97b12610682b46661855527c71233ed04a400cddb0cb3f8b55d6eef1f61fdfb5736f06e456a230ac5aa50caf47b7a707214ded1b83599ebf42bb32eb5f6e3808b24ede0de0f7ecaa27d7cbc8f2f4ae03fa2e105fcbf1b75900e35484368a2941449e9233babc160a187b76659fab28c0970cd161615adbc4c3dfd2e5f82b1e03e2a2f180625cec385f9c7297da6de0fb2094b3042, 1926, 2773),
  (852, 0x5195f43b2821163be39a0a65fb575ebcdd39e4362abaa1c8c7db40e3e7384fa8c186bbbfbd79f1c60be9d15ee9d7cc09a4d7210e5a46806a0f0896eb0bf5427ed5f0c2341d5b26512d2cd8de67559b6f4d24aee05447da285925f13cfbe5584d0f62c6b6c86aa74b3f14a12a1bc1b83da4b3ec59e3080a4f8898968b25fd618bc9a249d926f78dd9178b229e53ca22d9ba311c6d3f0fd17af74447c5eec9c495375ec790d9a621d1827c7d3259002371f3a6835ae7720f06ee25909b82a9c18dd1eab8b39341310f01209d2984995907968e8923ebe54a870934030494851959dd4644c0e0fdc754d0956083d69127555b2, 1931, 61602)
]
private theorem certChunk_30_ok : certChunk_30.all checkRow = true := by
  dsimp -iota only [certChunk_30, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_31 : List (ℕ × ℕ × ℕ × ℕ) := [
  (854, 0x75ff37147727f132d766d28a35e91e07af6b00e26f9533e41d1831a6b9a6468a6fb80c6ff6ad51a59d26b47e6818467051103419a9a6e67a7590daf020f9ca5d082ef193d06a3051ec6adf68a8d920bb835964aaed30bf243d94c038e65004a883c489bb00cfe6970aa5c80c17686a788142d439540e6b0aee855b86f5a66fdfbf70afc115b112ef385a6016060a58b30bfa9f7562cc970cb9c6c3644469b272a2631376239651185e46b410200982208b73163f91d1c02b521f8675b6708cf4774dcb92d857e3634465c851cfdb72d0f918550f3e174fd2cb775777c13dc1cdae119c72e77f89982e615889d5f36075dea1, 1935, 62701),
  (856, 0xaaa87e1977ea6eb07acdf93bd79765fb73e7ffcc3ebf603608ca4cb22d5c6bb589a5aeb3b03a8263e4e86759a9035cfdf4b18df22e1f513c198fa25b25e6ff4b2e94fba2e50b1aa304df465c08b809e4b74c33c2c658908830d3a14ba3c96b3f8839d03d3f476715e42d165c8f431743c0ea8a6cdfb4c50d73614cca1eb1afdbb2758b505a19bd80b8901a0b5f5ecb8402d208e87bba1d39fc525a16577ceea915ae264569a8da4771cbcd57cafdd6d92e5678e1803c579176ba6ca575ce03e1ce8e97ad4acbc7373be1b48fc902d93e2a6f679abb50c0da82914599e518a2bd84c970a7c87487bb9c46fe02f61dde3f7cd69, 1940, 48906),
  (858, 0xf6d25fa716f7d95e88b108bf32dbf08d1e174315be6c516bbc6a48e63cfc430cee110a21c85bede70b597ff00cde27acac07ca1dd952bed57d5fa918b714944a3d46fd9b1085441ffd06c2080a3135e8a777d0793a2b33d39e7eccdae73f1e55e987166fc4e86c30fa684819202d0cb1ec306dfea4459fa390c8f87dfa87428aad937d5c80ec2cad677ba62da9d17a2b52053a97d8aa54cb4b5ca64bb43a0bba374c64885febf7a9b3a8eccc6172e8eeb207015826974e7f4162ef610d3807e9f42ccf19733d0003feb8802900a7b1e2738a5ab2d3ae1fc2df30d11ffa9ad303b5c4b4390f9e62953e779f1ad65f901f5f1d9e, 1944, 60643),
  (860, 0x164fa07378b1c9a78d9f944a546a506120ef04f10ddbe03a820fcb3abc6b94aa3546ee547321f3249b9719e15fe3808ba7999d6e85a51659a374fa09974141b53ae138eba71c0e2648e01edcd75d932fd3b2c05bbd5971ec02fa6b7662b43f2388fbc9a226429adbcad3530c72eeefa7076068cdc0f59d0a96bdb74c9803b4793b874ad969226dc33d0a728e88b1b4c800704541676a5ad65205954782edb2613aafe374fa039599fd1916d2b759301900fecee36a81f37501c853ad3270c548274a18b54bd07428f8c8c713fd1c16aca184d3ccd4b71521f081af1f2ebe6931424c438ee5210dcdabd38afb7c7947c4570e1d90, 1949, 34106),
  (862, 0x2044affd43144ad23e82299622c38b363e53b5a6a677969aa31b8510a29a213bacf2ed61d7a6fec9ee127408fb76122a6d4ae5289ee9e64c60968f077842c41ee392590feb874b44d01cfc277d5d8c109b5e9fa9202fb3416831fa1142da488ca46b48a52d7d9e33ecf84746f2d0301d1bcac35cc63d18b8c307e0c83aab5fa26569f68a2f82f06762d32eda8f70a4d976f00dcb7e8c74066af2fbc3852ce4a2ff877833a81446d958c606300480ba836c5df19148406fd219c29cc36233651d181de980e82732907503fa1785f6a921331fa98ff043a394e5de728a9d78409fa96f660fa56a3a5cdc2ab933cf458e934622d6ad1, 1954, 42048),
  (864, 0x2eab60787299d25091d7c95b44a06a1b385b251102cfa99fc8677dcac748a41a308633e00a2ff57bb84cadb699c393efc00dd2c98853a5797cabf75d79922c4a62eb40a4166f293e6d074bcf930ed4fe701924d21329ce6fc890d6de6ed71f60c8b76906d069c41ce2f014258a8ef8ca9d9868f3c863a1aa750c89974b6db9dd378be267709de8c97ebffdca623cc0250efdb60db255c5fa2c181ae3fd77274847e16a0223ffacc2d00065dba09bf547d1e7a4987efdf531881f53cbb7377a90ac05b018fe03a2f8a91e8200e3c2e13ef80a75fad0767af4e89b58ca2c9335272a989cdd2f7d17c33233361afb6bc195b7fea05662, 1958, 52886),
  (866, 0x437f6933e91ee4ec5822c655f491c75ba61e9a255aaf0ffbbf9beb03f6fc157aac2e739f62ca0dcde87fb33c76c225cc7eb30848e80b62eb343d923991c3a18ab16b0e70b5dee39cac92fd7de62deb68ff82d13068633981be376a8c8410a37e5df839d0b5837408dc4e1c3aa7ddea334fe713639f4c0f04e32b875ed114733a5285e32d255bf5340c4b059deca1b82337c7690acb8faa9ca77800e1854bedcc60ba9b7f61975ea990ccc60e4f109254e9341f1a16d722ec3e698f14375d73f3d570241771cbc02dea27bd920955137e4d76c78ff0ec572b791e43b75f8d7d35d3115db6a2a3c339ac6b00e96cca7e9e2274c1e205f, 1963, 58288),
  (868, 0x619f189a230fc8a6a5e4d37d6813e63e002e6c8647c519b910ea2f2b0be926ee93650ffa1959ddfbd6196bf06dc6c7323c915bc66618df44f5e2ae4ea46e4eaa7b504c982f07a640180f7b314ffb78e1073966c46d0d4c987a7bfb4d8683569cf0b4dfa4b06d2f28123769f6cf3ed9af243f1712d5ca14457532dd3f7486ce1bd4f9826b8d985aa6eea456a46845450aa1b678180f2149bd676cf91de8a975f637bee6a5c8c6ab52897b3ad0824edf7c21044a60c5e39719e6cd5718a25f76444686af7306f5127282c5ad92efec4a89da6a10a80ce89e7c85e99c4a7ac538f8c0624a666392418fb58a25046be1a1b4b03404af835b, 1967, 51886),
  (870, 0x8d3074600e7d94493f66381e52291d588d5f28257b73cfe3cb5cc6348f5289068fec03c8354ecb26bc0c3dfec374550ef0bb2c420c38118d1aa3677435789300ba8a59d325e4464d6cf826b11896e568c8255bca968516aefbbfad0b35269812cca192166b21dc4dbaab6854526fcd2e0d6eec3b286d1a8275927179faea29cbd7cf6f28380f4000802be89e1273fd25698112355911e29fb7e5933cc3a60eb97a8001d0095fd9e5a1e7eebad2958540a12c774b45db0b1a9312bee484de19f055b314a7f4f1e84308098cf59c6a5f4605c2856d0b4d894448d1c81ac13f46de8b3536d8084ab5e976fa0bde2aecddbf56740a7d263bc, 1972, 28056),
  (872, 0xcc337b6ccd55617dba1e44d5b08f5741e43ae6988264844165dc8376cea3f9ba6eda3c70c98926c910ad68db0c995f9ebbf4592a5bdcc0b9e5bd727715d21bd5004bd80114180ddf812e89e355154b2d39891d1390578cd65e523c75ce419ef0082ad62f58396be7328ebee073f0f74a506933dd8e92a3317681fd77b9070c3bd3509031c0bf85d71cd2bd487a45046e788d6f7562554b1f8d47503dd8876cb5904bd7f55d68b3a7c9ca5df6fe36f88c20f592376caf1bf7e6173f9c82b9cf65faff8957d0f1f4bff6c0a8c409c416168fedc9e4e3151b456f8150127acf771da851c7842abd0168a3021237f07ef64794eabc62f238f8, 1976, 33289)
]
private theorem certChunk_31_ok : certChunk_31.all checkRow = true := by
  dsimp -iota only [certChunk_31, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_32 : List (ℕ × ℕ × ℕ × ℕ) := [
  (874, 0x12755add3aa51c1a608d6aa4ea0d51748999b57d3a7ee7001ce75240543ce7e8cbd7f0405f6f523b703280fcb84b278978758db67be379701627b9bbf0b0391b255f83be7844a5f5b573e1c9d6b7e6e29e65c073a80691b2bf46b7c40b6c0508ebacca9a628eac39cfff84aff84dc0013bc9300d6de33b77ecff241bcc9e9b143673ac72de09a03e8490b92adf0b35d22c485681da7b49057938e9bd8428e56d17ca1bce5270e44eeb485fcb83e7355c93b47644c578b8c7c8eb9bb561f1065276533c313cfdc01a0afe8ef4e3872a5fbbbca72442e0a0c81dfc964f184470c58be04c9666d13947ee2a3c2936090e1fc10fd0b901e996b4, 1981, 24164),
  (876, 0x1ab23fc77f4e0baf39c5597af37584372f2fc3ccfb09cc5e089a650e1886c3692ffa769eaea777b3c64023ae67eaaea48dadd018bc9ed9d1df720092710d8ce6d4251fe7efe0d2f4fb63086c07440e064c9eb3b6c3118e842c9ef9895a53a55d27b64de6fd1a7449f31c27f3c5282b96146f489a3863ba9ed33a6a18ff38484573eea1c744255357f37d42db762db671131ea649540a77f96127d33b69815eba3cd8600b0ad4ac9bfa1ed52690d815f101feaa8d0c59735d38d75e9a3a8e65ce8de68881cfe4205628ae2634a30de74bb486d15c935c4f5d34efa7db0cf482c159e6a4854418423f13f7f483aed6d19aef2a33ac0107cd698, 1985, 64473),
  (878, 0x269c542387e55f25549563bcc54dca339c536abf17e7b57deb81b9d889d4a16dbcbed130723633520770710a87d487aba8a6b6429d9ef3c166c7c8f7838e7a7b9137598c16a8768ed7682d2a3cf172d8d9195b0d28bb415f60632963f08f1bc58db450545ddfcd7bd9b9c44d5eda51015c8b7fbc4c4cb717e5eb931656dfa928abbb5b91b5174c3b45a1f0cc17acc85fcfb625780837a23afc6ef0726b4676c7201584fce76a4dd078139af15d1dac8d30e5c6fcb13812f3463f91311a137db4cc1ede4a2b8e82b0cc46f8b8b14bf1465c77e848fc5977c8f927c65137f4afb3e9e8a5ce5c4f5453db06de11b9c5e123427af62f3345459dfb, 1990, 38476),
  (880, 0x37d7a3629531b7f35f5c3f3497421e1bddc9496736127668309c0ce2eb5040a030f4c1764194f6371e1fe9e96cac775dba7d369c2d6fe91adc40acabc4f5a1ae75e53cc2f12ed3b98f7ef9fe10dd3684b8cdf7d29d948820f4739bb22615db406de841d63a3f8fba728131a7a2ca9c7e05b893985913ed87f1d1640ef4c4204ab54665fbc36fbf58e932e21e5d657bd7d5ca629df7b1013b1bb90aa2a47ae71137ca7fa63d0553c29ec3546208c3bb97728d3a45d999167beff96062ef6a8d1de1a1221bb6a0d60abd7f6219f6f235fe8af53f42082c311970dcd50cf0f2b028f0085899ae0750de3496489bb23d2df684ce4dbe2c162d93a19, 1994, 27925),
  (882, 0x50c3af858fe8eeddd895a241dfa292886a86b5bd9929a6ed7556f92b4a4c5154c40dc4fe0d1260b4dc5cd408842df08c87a237ceacd06ec15a5112ac1f287f48f85b7a287e145784844d1411cd0256980b8a78e4a8ca1136c60e2a197845ce78857f75c539661b85912ddd85fc9d77ba8f00668d7e879b2016ce0e1c5070c68cf25d1a994360e1c8b1cbaeeed4256319bf235b5ce319d248adf3635ded46d41076dc61de0e85a188f606a75fb984efbf0c234535685bbf0a8bffb3b08461a1386f00ae76b748713eb53ddb947a60155ddbaccfac7a872f78707e7ae69e2457fc8ce650f8855b53a1761e6f19ee3d75abf3ce7c9bef03ab3786fd, 1999, 36418),
  (884, 0x74cf1afa93ea71247d853e658826eccbea0f776d188dc7ec995b55aacada54c435b3ad8d2cd2eb1f59f236698b2634f7e4ba9dbe39e2ee43e70c19d8f777b0afded03c0916e7db97a4c32dbf5930458d88080977e7d8755b7a31373014cfd4381e2e5f4c7b1ff968185b1c385868e82a83569f4f11e98468f85ea9cab18ab43600207fa167a6fe27144cf38695e709224fcd946d3c0c64aa1bc1b6aae790b0cb111379bd8bc213af717a04805be7b09a23722393de345d46587970bdacd742c944ff5e6065881557afa14a49f3d5bff64beaede8ec4380e2c25f4c8479749fd775ed3fe16679b15572591a63b0eed0917ea044910e59f8ec8d780, 2003, 26925),
  (886, 0xa8f0a920c81eee0bf288ad2ca99697a872ed4df2e3dba0beaf1033923d4ab771d8468fe6e90164f6cddd458b9fa9fe47d050f059c098520290c5ba5ac51a51e2a6a074254f77f52a162779f188977acb50ea3d204af5e7116c8db78c849b79e3268fa91e3261ea089af8720dc25f80e580ebd38186bfded60c922fe5f85b064f7814606e39cc0e132a974f505d1989b4e00e8e8314e1ba5ee6e9ec78bef13806fe3d62a60d9c04d51e5f622419e34cb86c901bcc6aa7138c027e8c454a342dc5f988344c1d090e50c5c63f988a44c48c5cb0469f78e8280c65c0dab6e7a7903fdcecddde7a1134d72d68c54a36190f79d14cf19ba35690c95d8b8f, 2008, 10354),
  (888, 0xf4563f6892ab7710ecad4439c6cb04511f7fa81eae2f4bacebb86c88a5df9f06df192ae9f6a1b8fe4025acd7a6c0f6ede7706661680e4a9342e7d33a83f9db45acfcf52f9741d1a3217f558fb9d93e37731d475dc2e1dba5b12c7d3185386f04a55f3a7255372b070d38503909203fda51c3356a7481d9c039f4710333b26217243435a3f909bb407ccd3cbe08f295138712da050af55b5f92741f705951b544519c7ec342a742059000493cbde9589cc672223521eabd2c03d1a1c4c1f219836804b7751589e078d961d05d100f0be97d6590910335733b28cf41938b0be2a4f65e7080e966bef4f160e1db8744761edc99f8c619d2585b5aa8475, 2012, 31011),
  (890, 0x1616200e4e76b9260ab286559702691cdeb2be0e357a3d612b6138ffaeeb948234f41ca298f66e87cc248a83fa0fd87019749f265dfb49077c22604fc29a5ef273514246fd6f9528877158bb7bdbf9f94be9624b0361b9b9fd4ae54a2f8e911b03906b4fa545071553b9057278eb131b3e0da1e456fd7560f409a90c719089189d52f9f794f0f10ea18ac4ff98c8881931b73fe03eeb906b9b3dcadfc2fc4bb7ced01cdc0b03ad2042747c2eeec8e61ec49c68f0447c7b97bf160b8bd2889c183d94fa983503554b03177038d37d3cac7c49646c3648f72cc2e2e5f5f2fc88e5661df7c5de6602161029337c05714d4087b8f7e127be041b2efd2dd9b, 2017, 49242),
  (892, 0x1ff185fb04d9c6ae4e97dd1a861747f418aca87bb16e41900f38723e96e27a3e248de80aef0c7c62173e6f894bed133879ab1570783285c373b5f81856865f2f83faf9afb47d87709c70d73de087927fa736fd003f0eb502a2018e239a08d89ccf5212ee07198783ba2952ec963f4f751c460ddbd193663e539963e3fd5b48df770cdcfe39272d647a6b60b7d9d85b4b49a116ef1243728c4bc176c536039ba37bcbf56cdfbb6c786e8bcbc3bbc08a5b46acab296280af3326c723fbacd0c46ccb66352cfdc8ce5d33d7a2eace2e525edbf9e43e10e334867ea482af1d4766e92bf4cfb3227b4a15e54166b8541d0c83c03f20ec64791bb21d673f1e2d, 2021, 45323)
]
private theorem certChunk_32_ok : certChunk_32.all checkRow = true := by
  dsimp -iota only [certChunk_32, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_33 : List (ℕ × ℕ × ℕ × ℕ) := [
  (894, 0x2e3318dfaa42866304928e747e2e25879058d9b1de790d44fcc4ce984ab4d5cdacc7ab323088b41dc83aae45dbbf429db24f703cade136d70493695e38ee1ec068c53204d976408d09714536cb88fac72663e725e6a5921e29dc07daccedc03b67588014acc57aa80c29e3df8c68c0c0d5031443f79f51b44023e5705376f8f452b0f6881ddc026ca5177ce4a7b527eb4ad1f222aa14055c57d8c6e63528970c82eb8dab5990a1d9a3e903279d8e6d1801b5cf21c6e3127c5125af773fb3524d61dbe56a0ce185a634b5a5ad24b2079493a5771d576c814f3246c52a309e2987c767e57cf2f86816b30a6c7157624b332dc8ac8491659713b5591887a2c, 2026, 25446),
  (896, 0x42d17385df5cd0914b1dced65ccd36b5f8716125b10da0453723b4461eb3ffec59895e27dc8ce7c3382210063ec1578327919ace92abc32af5251be57c553e80cb5d4218c950f1766c6e56281f3677f98632fb0b56c818571806f7cf1f957be46e1a0b39ebd99aa4ec8ad5aa5905961b8346e0da73587067834f3fc2974477e8d75afb4d7c1d9b54cec4395bdc172c6f86eaba120f182ae86094f7ee89f2152c55f0c4804e2cb2cd43442dd48ba74bfd021bd7ca01049a2b4fbce92082fbef14b3a6439d0309dbb7e9015409c42eedbe08c410470f47d62fde4e58d38f654a39fa93bac8a8c2f1c1c7ec4cd52535d089fdac83bc9a81a610c74f45f96926, 2031, 21712),
  (898, 0x60a37fd6fc8e789446cb1856479b848ad0409972fd923b4f1a6a22e4a5f3d97712cb522572ef676dc0cf5f101621136dd408eab7f3318597b0c5a23e0e9fba35fb5a71a00472c3ef7388cee8bddd062ba6c14f566f390e05e733aaa69da3ced7d2d4921c608516ceab88e2b19eee65b50f9f26a055b8457a3ba5511d717a853d623354f80015ee805bb8b29f8493b353285fd2b3f923d5c038a1b290abd7bf251db5b4191bee1af869f243b981f4449b5edeb85ecc42c367670acb9e35640387cf9dfc0ce1b143bd30c0bf9a242abc03a18b54d8be7e8ce93339b3fb749e9220b639a8cb2cee81561afb350974956bf1c5d5475c6c94234928a91371ec6e2, 2035, 44366),
  (900, 0x8bc4926a1d496b7966725a35433dc2fc19277bd513263a416e175c86240602234cf87b459efd945dea6c3fe33c8d7490406339cfeeb6714b5d6a22d6449d5c86f991cf65cd595bea078b3bb48ac4f931181a8dbfd0a4a4e860d85bc64d5df29abad9b9b91142f443a9671a10ddfb0d51bcd36b2db08da9a93d3d487425a3b9f44d7e4c1e582c7d57a1fa00b6011ded3db5ef78ab47badce52367665cf6d4406217edc0504476812479c9c90890cba830ad795252211caff13d7cc2e696ba448bf48b80e5bfd6d70451758d83481de14147484024dd2530ac3c6bdd140613adc7058ed1c3f7b97f12070069439e9c743f28c857b258a83ebc70f5e32cbfe048, 2040, 37096),
  (902, 0xca25337a0b5cf073fc5c923c9e078bf77c48bbe7189aa2690b771e0103ec0d479fb4fe51a23cfc99e4fd0c10eb2989ad2068b28b30f36bcde9370f44fcfbc2b09bff6b5cc20f59cfec9934d9c9abf9144f2a1711f66cc2ccf26bf3a7526317a4c73925f806bcb2974217f907e1f4e84477db4dd93ab05b5b2d80f5d92adc19884e80d0554d664b4c9c57b646895c5540d87bb1cc2b67e131774069006154decfc5a9744d4030e4790aff985a892acee532b7ee8ce15c9c02a5b32e314268d93a84a08cb3715ed613195ba9c8241df534adc7776770249213bc971e582bdff6be159f3fbae0afad4c9b3c2b558c3bf6cb92c1e2d6b48311d3a7ab32ebc487c32, 2044, 6782),
  (904, 0x1245c85b3066cd8ab6612f4e373fce81507d9ac6f117785a7611870ea85a3c649cd43867245bb1ba3ec4661cbdc37cb546a484ac1ab92715c41e54069e5bc32dc29084b00e71c31966c7f37b8ee7b44d52b95d61b1378c6e4f36dc5023774366dfd76a7f0f9da54abffc32d02a84e9190add390fd706a0614e306c5949cd603759bc20efe063e7e93f9812162a57c02465ace5b46021c8750b8b7bfa9632d912c855e05d3daad26e898d5054bdae09903c757556df9cf5af1361199807a766835dce9c2674e40b7ce9190d663b73549ed4fe20e8602b327daf13bd99e4b965f0f0a4b9f98f560807e7e84cea5280043a6a54a5ab1918e541227f593a19680336a, 2049, 15300),
  (906, 0x1a6d7215be40aca62461dea75b16360e1b35907ff4e931faf8e36ec477df521b7b0f365c6b893a04de8b63aef8ff5c18cb0e0d5dab959881a196f0dd6fc7f0c1a89444296e6fb0b102e1a807dd391c5f2f74c5a036f1ed7450e837d3de384764a8ab0eeb742895524e6db9a53791bc06f2a19f3a257b089eb2906d0cd8e1bb2301432c9abaffc521b6692db4b236cad0b14f6b469cfe993c47cb5769a7c0f2318e0365907289b084c94c522fcb78266c6ac1ceb87911846c8754a82dd56b213ea6be025e142b22e54bc6d9ff6f18d98c3dc646b7dfcc77508812575de91427819014d885394ed50b18dc99d0fe027f24535f732ede4fd6fdfe4352611b49951520, 2053, 41625),
  (908, 0x2638d1922305e262f959096c897766c069f500f6b2b7f1b695594c1aeac6cf4cdaa9c89eecea5d0b5a8865ed3b5295a26044d29b64e6d7ad2c6d316e64dce83b391388ec37f46546469b15bfa64e9f25056f2c4820c3e5d082c1e238bb3efbafc1202a286b001a4dce345f6694100299aa211a1447d1b0b7fc2e62de7bb87e6a36dea918ecd7a911b32db515be58f830ffbfa631f01279c6f2f3783dceff25a18fad0c2f1470af0bfa8e7dd6639b76a7e7189e76d5a24a909950bacb14a1ed62fcb1ebb7de50b5fb49a259dbe960da0230d1ba804533c8b18554be2fd58fe6b350e0150724c57384d7a4fc1d5725210012c9e39e6b82b8f94ef5a4b402140e51206, 2058, 65268),
  (910, 0x3747b7b03bfd4d109d066881f06582a50fa3f035945a39ff3dddb33dae8e37bbdd18e5440b30e5b97e1fe3af23c23144aae7cc53520f39197af485a590392c113ac47842b2de9bf9460846a79051b13102059069db05819cf9d580a50e8d6f87181fc90f3374b9d5034395b6311a87bd0fbe9f3088359b1416a5a320394ca595c6da4e9d15f0beb98e88557fb7ab148b1fce7a10243deaeb751137aa7366b612481aa05fc7430c225253d0e4d0f47171e23dde1a07134055b2dbcbde0663dab728d40a4fc5a54e0b63a36c364e605889c803a13df38fb91066f34a438f8db67080db43e1776cee68df312ce5b2db1f33e074251edc4f0005612e82e774a0814ab5da, 2062, 36965),
  (912, 0x4ff388baffcf91df67fc900a0dd122240bc88b6eb03eaeef8eb04e8a1286c4aa388d051ec41268841eb1e91dba661ae421dac72b99a9910754e29b3ee226e6780e990c16737b35561197322b8384b8397e4268d2c33676044c7400eda7584a109cac09eda03a6cbc48128056bedc2f8838e98e20ebab60487f18380e1669288287fa610542bf96b116d738f07d921998cbe826ae60bf1c81b9d4cee761baf5f9bfaae8d4e23b894c4aa6df5ad1ece7f720f853aa3f97b35e12a56ad93f96b6c7f87d82890ba888b954e5eed06b32909bef841577706a3570990c92ea459b4dbbed5482e7652e7fa2f389c929001b79bcab3ddd4458f35463ec017187d8df9797576c9, 2067, 30428)
]
private theorem certChunk_33_ok : certChunk_33.all checkRow = true := by
  dsimp -iota only [certChunk_33, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_34 : List (ℕ × ℕ × ℕ × ℕ) := [
  (914, 0x73a20ea6734b47ba4745df785a94ba3d4338d963df9563a05d39c955cc767854f58863901699f7752f01403c5bf0e1ca4c74f0a8980d61ca9dcf3462818af4cc449c88ed855505e1529059edddc9fb7dacd689ba352c6582397774cc6433f7e8f3c74af78b228820c8cbd7c1c52dbae67fe1c457bf8c7734fa318cb46305037691433d617b6d6ecddad51160e09b29acf813e66e2c85295e8d5ef4855697cf5391ce5e5ed409611750830a000de944000499db43c85376281f25e5a7c11efc8dbb49838ae81eba24bbbde8556a0998761cff902872ea4f919d002ca5f4390d1332a96b1cd9bb4022107fd971fb8b520d7ad54bf9ef757c756a5742d9ad5a3c1230afcd, 2071, 61325),
  (916, 0xa73d41b8b62c98233156d40a58a73f33aed47ee4bb6e819128d7f1a99a2a3cdbb7f1343d30d698f10e9377114932843516fe23f966311bdb07ace56d5e5a542fd6859b17051075f29d85117f4e5877fe428ab4b32173e8d0340075e03105944a0388affa043ee7ff4a5cf23b740b5b6c64656e0fae338e3e47d13c1fc77a44d716b27b27667c97ac00b6307cd9088529d2799c230c4743d9674dbf64331da60872e816162fb339359009efa74e586ccca23099e31794fdb02aa85c2a554939a130b866e51f5fad29d764b3caf7eb36f40262b38bbe349919e14402f8ddd9826027f4a3f183479e40bbe4e83a42ea3ffb81b83749c2b6c55b6dd2c89e061203a414d3bb0, 2076, 28370),
  (918, 0xf1e086a1b0b0b27a404f3f3818c835da9217fb30ce8863d5e0911a6e304d217c2ab79bd51adb1ddcc86aa04702a3c342da0cee0e5da6c7f459f1711bb2eb76b6210a2d4b818f9bf54dce4aa04fdb3b9d6585bd046d111fbea5f22461d9a02c4869aa6d4b1d461029524df419dc0effa0b35dbc2d39d0147b0ba6320eefa72d8cd94276d6ed76d6af202ac8f1f060e2454e638e71318dae7fdaa26751a2671b4e168655771e022613f0c8148919ebbe2065a12ea020eee2d8f40e897f25611fb474af4dbf2309139d6ef87cfea9b7b8653b9b7b7130482630c0463e14be4991f31d9b935737402f4204fd12a4009ebbe11860d3ade167f2aab847ee6ef8418cb5115501ef, 2080, 65411),
  (920, 0x15dd33db8d06900c44dca58dfad382837d00f972e17b56ec9e35662546907e6735fe391b1fe11f54265f19fee5af9c74d23834b931444878102423fac329b059187aefecf8a2be636e3a34db7848ba943549f80b85f234a65f03c2c059b5d10f6d9c5ae85261b914fa0fca1983aaa712a1805faa00ee8be9667c00c52097ff16d14c50f033c088291bfd7f5c364c1e046cec9abe533808319ca28ea6acc11ed700645f9e3c078bab920fd0dc7d47429f5b3fc2fa33281c2eccdbf2670706ec01d55674ba49b2917ebb118cb1d164e0ace2053243b4d9c3b25ce5688c001355b4bc90290108a8d9c8dd802e6d64e969509e921cce1e5056b64591d2744824c1b5702b804f05, 2085, 43754),
  (922, 0x1f9f324ed7bc8ff97a465fc35bf71ca3f3eab7f1019f381dea8a53e544f411053e5c18c3f5788b42866e71a2f1ac029299d0f3f0116d138b236265a5f67f495d430daae816fc7ad890a5b0f4973423f228c88353a539c53291960aff8bae47b2ca949b034b61c6102743dfecc1ae70f93d80f13b54ebc8e3573190497fbf561657f0a92c8de70e57bfa7022b70b3af1bbaedc7a0429e992bf0404856553b11a145ee031390ea03abb9150adc62fa7a02d7496c083b53616f2082d5b3cb142b0b26cfb4793adaf59253385206058a47f8cafe9a3f582d0b1b2f3170c1682d66b3dc5c41a790add93546170143b42f453cab83c3693e978f26f6abf70ca907dc105792a88546c, 2089, 17843),
  (924, 0x2dbc0745178c2d175ca8bab6c8ce92a83dbbf333c8c4046ec743f4ff93bf3e9421c2c43fc7d78c8f3552d3f8b6750bd12674e0b4446e5beb9d51a0c97ea65ed4360acd5309b061ce479b1b3a16ba6a03d7d6bdcabd401f61843ad0807de0575619a443d33698160eb36280f021b3b72bfa8709fd215a968ef1b42eed147b94941eb9edc293ddaca232e2aecac8cc79e022868859a8c8c8094e3b349bbea88da4568d6b1c2332a14a989490b76a65df468c9fe24cca643f276b537972e31c21e3ff274cdc7ca02f53472d1dc30ea328909ba0984401966f0be7f7009f60473ceae65cacd316562a36c191ce5ce9671385cbdd80c335cfaad81a9b8b369688c7e7b8a10942d5a5, 2094, 46118),
  (926, 0x42253e2f148ae14a8d125d24b3b8ee3bb2ff6fc9b1fb7e68215e4fdd1cb12c2929a7398ac09189ec68e4ef2d7e2f3a8cda0603137cbc029d71686bce7ab3f052c55e2ec7342d96487fccc76c1d0c7a19a4aa4b9510dfb6995e3f88c9821c34a6737cac9054ef9f4f070c82996f37d3a61407d9566f4e4bc917efceb4a91af5d5c5ca41dae7e68af6ebcc2463542672633eb7e9590c2ade991e6a914822d47844d9c4c71365a6f87966e103d6ec764c54975ee6902d521947e6f07965d4621eb433c5d12a973f3cbe33393d959d3ab80004dc5fcd782bb74db0424f48d1fa68e3d35aa9bea7ae70e8bb59fd6da544b2dc84f8f820f50a01e2fa3c0f7f420b336e15c2e5286845d, 2099, 2320),
  (928, 0x5faa6f828107758c67aa44f80160841553909d699ee80adba7d2c4a9af545a47a788a02adf0a611b5fd2bff94060b4d801327c7303581ceff789e96773851bafeabeb49744eda0e89ecc8b7718a84ac12d2452d6fb7f55515dd8a347c99b93b678f3d2d7eaab27bf5343115ab4bd827337abe02d78a0ce974d84de5352a8705d59d474066fcd5c2fcd885e49d2d82e681336da179b1a41142d5dc64146a78fe0d0b1e4f2a69bcbf1f698483e35124ce1636ae77be660386b461764c93c220136061cac23b0a28e2b18888f6d69095f02764e59720aeb707d36e02f67b3d503787867cf93533c641062899165d669d846b1a300a6ff7f69b03c030b78e27254c09ec90bac801d49, 2103, 54262),
  (930, 0x8a5c5a46ee7f5c3bf9dac145566f28ee9ba1bb8b3851b2a93e5ab1f52618e96777d447919a30ecd2aad3903ac1ab07672495070b313b6d77f7a35ef64fcc9b369e1a54783717a5780301f44620dcb9a52b78d5774c139387f21c697a5d55936a361f4d4f83f0aa6dde39619700a70664885074ecce603150bf1e9abfdefeb0d3f1e3458f5b9bb3d860c2e52cbd8e853df4b37f35105254ce1ff9f04d2748bb80ab9c0fdd02ba119c5186df3b217cc09130e83846299a903953f21b8c24821f18a8479889eb20771fcafcd2ea16a264d9db14da8a579c79a9415c260de6ee3f8b065dca3fd0fa667d68cefa0a18787909ae6a1b068a53d92c2ba13e5ebe160af4ef5eda10931deeb, 2108, 3624),
  (932, 0xc81c37e55edf1a3d2febf03dd83b0e695770773bd344c08cd5e96338eabc8edf3a8cb7f9307595593a89e9b582f3eca48a2d345170be047fe1856d1d0a56fbcb68fcfca4c7212eaafe93ee66c858d05528e27815d7582aec5a966a09ade1effb3cea4b243b7dc04c8f6c900d432f3582e84810d3876de18d2f7abf27e3cfa88d8ac2ed983252ae4e5510d9490e3137a02bd682b09391fcd582563a133192c621135c6258d5d976e89ddc91e3fc92b66cff99054679176b09693eff1a646e8b94fa17eea9a3751d86a4fa8401124af1d9c83a703084c4799c6abdf0be17569217615331b45ea84fb720df6004bdcf3629fceeb8c5a9408799d99926b9211dddec07a55715717ccdef, 2112, 24030)
]
private theorem certChunk_34_ok : certChunk_34.all checkRow = true := by
  dsimp -iota only [certChunk_34, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_35 : List (ℕ × ℕ × ℕ × ℕ) := [
  (934, 0x1216b0746ecd7871a4bbf493d0a9916f8b4d915f6be354fdf12d1b9353186525410cdb47ed22582f24d33080121555bf54e104cc024f7e6d2919befd668d728c29cc79ad0edcbc47c43f14fc08fa14ad8c74436cb0ecfe9836ce2c6c18ea7802f8b2613062313b8da48180c18b3edc661e35c351feba6cb22d07d077ff81d69d16678c3fff2f332e52a0f37a605c4f22b8a90dfae589b681c380a931e6c402d84402f3f67c275627c9ae32dbeffef11576e5d2c3b669a13faf27405cc9791c7e000fea608e8a84849fea32d28c04c65fcdc7078054d8f93a8c3d9aae4871239b996dfb6ba2b02186268875ae4b039fc4c3494af5ce2c076f1a0213c33bebee409b0a914d5b9ed17343, 2117, 17028),
  (936, 0x1a2955b734faee39ccf495dd398335a7d4973079d6079172e07a58b88ce4689c9c30ab89318eccdc8f2b49645ea3aea32d5bcb548f5060877683824739468b2eb5110fce2a0e3aa739160503b8bd36005ba333df81565fd60caa0e1858103e10d9d62bbf055d9773fff015f0ce6d5cdf14a5e65a94a6c19803d5dc84b284783123bca6304d5bf792676843198f3b3a969bb380657c61815ee3463f2eeff576aef228d673a31100248d8df0cb0bd8a6d75034947b84a67c7cc538380d5a2c0cc1c858d51b6ab65f9517ed6e421340b12c4625dec5c08fd28a818c3f93c46fe3f6178b5cb1584167f3a2fb30823285f0e6056bd46ac3f7d2802aa1af34a007b888fe316ded957ae7d1ab5, 2121, 6505),
  (938, 0x25d64f778ab26cafc52e3a980415808fc07229f68e3ba53f0cb7b16d2bbb188135fc6c937518e0fb6736e321e698512ec8a14203a1a1b691ed21920d0464b85cc67fe4309a8e4fb50e5e8831877bfc96fa35b0d25893eeb99c596d4df429f03399463308dd7fb071ce351e22aa82b8f039e73ac46c11bc00cc98041b370ea3616f76c27e8920ccaa7d337d92dde1f67f811b40561a4451acfed7b5b1de3ca2066d6ac1f6127394d3c0e23196dbb8c747e69b0f72e907ea98ac34000ed5bb55bab8eabe8b321ec45102dacb5f670f5301418d66bac1a56cfc4db23d8e6e0557976f3a783c00bb16fd8a91ac15458687e449adf3543fcddfdab7724d1531ef09eaba513088ee2134879d5b, 2126, 42804),
  (940, 0x36b93ee9fb2a5997727a4625bb5a56c3db4eecbffc9b1712f87e2531fa5a538bb153b6906c33039d0396a263baf8e050f5d7df5f7688bac4f26017b3345f357c3400b37fe2a037a2636908cbded71832e56428f0e8a869d2ee932b839a03f09ee6cf52142191531fb102f8783bba31df2a38b0ceafe9333e20da610244c300a55b9d6513cc9721a68dd5a9c589240268ff760e3c8ef9440522811c76e4e91f070c9d8084b33c3d5cd5b6900cb208afa28c7b0b3152f6746962eb94b7dfeacd6c63956c1117d922a0c2e1eb1e0218e0fcd39b861b52a6e9bdaf441b1e1e142c59692d1c6e5e07807a96975caaee3739d0bfcb504c1791932dea5a7e2cec0463e171a5cc2cd9c46c9ef9820, 2130, 54981),
  (942, 0x4f257a66ccba468f883505afe1d4b26a680529fb61b99e6537879611e06ef468566b669073dec4ffd9ea2f1ebd4af079c2b3bee40fb08c4b06f413320f39100c8f017c3f5d5ec99e1a24021dd23e1bb484c09937080316035ff8af076ed57423dd6b49262944c8de65798c6c9bf0303e69f991a925f663c9f61decab65fe868e2f22c8cb2db8cca9c1a2e017b4dae113551d0f8bafdb6b6f01997fc31fe7249afb973a0751d561b504e5cbe64c9324104f11056bf73513dc4cbbf403e9b48da34dc9e0eee45211a26431ab2e8af322cda384a72f9d74e2b1a31af2b77483d9d313c62676798a80f9ffa355fa67d198187ba2057915a1761589eaced14edfd577f2bcffe1814f883db4fcf7, 2135, 11036),
  (944, 0x72780a341750264194f4431092c22bd278c61757d1076cbd699f682eaae8d43266d1903bde6638d9bf811429b4af0b9289092e1b88075224824b839e5fe2d6fec93bbd31bfc7274c17706444f2274cc8a2507927acf6aa863f8bea361bbd9a8e242c9f63173ff9b5aa2a4fdb80904c17ffe0c40c554cbddca23dc15241495436520d00007e86a4668432bfd70ad8aa2d0f31af3e61cfd37e3609112c42e66710fb50f309ec6120c9bcfefa8feb5b10094fb8b95cc2da5dfbaeb1ba1b055c2bd99e69d9784a2b0853c376201ea17f9e905fd7201de837a7cd7a17b83b9d34deb94f8b336df6c643e82787247176572b560835f2efe254fc3ed3da0cc60c65c336f436b4b1bf2e973e00f1a1e, 2139, 28917),
  (946, 0xa58e3c77c1d0929f2e5aa7f86d36f87442ad791da8f23cd6320835cb999247fb2844cf26288f0d86e7af92172a201bcbb4d58bab7d8bba2062c1d91cee93e57fe5453f20aab95aea4bea845f125364a3c1c79d888fabc2e11b9f99d2a48ebe6e55828e3ab42b46b0bf787da1fae8a10ae0f5c51b9cd08111392d87b80064ff95e9b5dc27dbfe19ce43f5086f37f7ee7316acec09492635f501872fdb039b521ea4111085f4c0c16c9c59c0bf971048db7716fe934ad42942054629b8aeef8cc8b79521fa693894082d855ed855808d7519c7ac8f5864201928f1f907dbdee6b862304cc39fdc6d0656253cb5f73d1f3f4eb9086bb2050e711fd69b35b3bca77355815fef3cf9fe053cbdc693, 2144, 15122),
  (948, 0xef7124d1181d87fe1b8e7c587b41a1ee4c5fb94e0d8701aaf8160fc09ddfae5946735ed64d6f32c9a52d7f8851cd0110dfbd48d56138b6409537918661909e1bf9627e4edd8329d8477067a3c32358c19d32966f3b286051a982cb779c419ae05cb212bdf521898359c898870f59652b98487ef6d1016e6b8744c16103b8fb1025ad39ee1ca7a177c43a5d719a2e8c2b41abd121db7b63efb9ccd3d056c9ea3182fd3496b6b72dbf226e0591a33e2a4ef8d8c757ec6eef45a2f3e914f2ca98287ab184a5b00db12379af9f4064b0484ce7350e81e6ed16411fa24657d724829d3643d95db6ba539b764f714ccc29bf6544735d5e05881a1d6c317ae5f5ef1a7a49553c4bb848f537088f92e8d, 2148, 48989),
  (950, 0x15a4da5d42ea9ec4650c93ea4f190054538d69e3eda5b0909a857e74bf3a57cd209d7d13c37e681b4c57d5011ff1e77fb8945ea960d6aca9134caab156ff163a078afa22fbb71553cb96d79081095a051f5513da78ffd13db4e18de0e4c0242b3abeda2376c9f6bb66b9016735ea6ad1960c8a400e9fb5795a3b65148c96af3205e5e5b6e390d073d5bbbf2073a5b45e821d6765645672d7738100a4e90e82bd3f9d2c779eb9ebf90bdaeade83ff46c76b4e984d8428f41ac4ba0a363bdb70564c47348b3cb81be551466664e693f88952042c2efe430f4a48601142fb2cd969d32001197e697dae1d07fee1d462ee26338885b7a9c1e88889f7e66b130dfdd5dbeeca371404ac4d7205c36b7f0, 2153, 15658),
  (952, 0x1f4db2d054d8f09074d0be72f7b0a20eb706c74fd102ffe2780ccf7971c51d74d817c40c518a95ed93453a89fcc55501d4d1ebe086bc6cce11f6282b919db476ba1e4268cbcece77b6270a4e9e585ad5eba45d09ac6d5e78714fc77f23734fc7e191a89740757c8564ad2a871d43d074c479e1b67a012aed464b876d450f6c9c4440244dfc18e84378b7f02d6e97b058017599c4a889addbc966e8e6da7626c5426db7d938443f4ce9a43a2ec6b02dd9873efd74846307c68871e97c2b80e0d095b52c83b4fd9f3fe32441545e44dd925e155fd6efc20c78cf4997c71c8f7fabc584bfaa43f573318853b203fc1e455dcb494c43bf4a57312c569dc0b4c7d22f6d3a6a1f20f98dcbebeaa1343950, 2157, 41171)
]
private theorem certChunk_35_ok : certChunk_35.all checkRow = true := by
  dsimp -iota only [certChunk_35, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_36 : List (ℕ × ℕ × ℕ × ℕ) := [
  (954, 0x2d462889cb0ee8f47a9188c881f73090d7342b6dbd5808ad4533c772dcb442190a6a3bd31f8b4ee23b0dc19d0044359404100c589094546484709e7533acca49a9b8f3758f40fc7a6556c9ee46fd6f14ef97df97435aab9e93af7e1d608be384802831f7842fcdb1c0aaa12dd544561b13ad4a22450db5576d29594dec65bff3d264d0008417e1ba855452cc26fbaf7da30ec67338bfe9edff3848327e707fce3a42ee122dd7423ad8858ab75fd04928f68f2471716ba2fd13470fa5841ace2fd7f0b360d98e8c77b96a70dd0138dfdf138f3fb814ef9d1b9cd3b82eb403685378cf99ca254cfcf3dea70109645bbd0dfe10d6b512553198d6b607f5efc5c513115e5a65a188f8a1e62931f4fea59, 2162, 61830),
  (956, 0x417ac4ac0a0bcc0ecdc8bc46d190439581327f0f9b06fa21fb5f7a6a82ac5a173629ca4c51fba40f7f5f7d238e9111c4972036011b0879be6d3435127736ac3da1f0e43dae0869577f81a00659c4e2e2016ed79b556c6ad79ee24685035344fefc9a1a29c2830e669f364585f898ce638e0f213a1be30aa2b87fcc5fc2ffc9576dcf8d34f95852cef9cc603ac0e338b68df2e12a7a4d57aeb19e9b643b047d201bcfba95d5921e9e89bd0e2e2cada1fac64292ba7b6f619bf26023bc85aba3f87b04bfc205b7e134afe826e7878e24b8db6ef07794879db6780c16268082811c0f2030aab425a3c09680bf12d7863154fd12994e174e8c7ec845aacd5b116be6f38bc1cd4ff07f6e4b8be5f4faeecc, 2167, 18336),
  (958, 0x5eb3e115815ba84b0af8d5afe16268272caec545319df00a551c40d3124452727a15c80142782f6e7660009cd07373283a475b4a66d691bcff679be960e4a22024875050ba63f912a6cf0a2b5f20a24503a18e1b16743f2680f6537ec5ed406603b30f56f238d8ebe67ecdaa20d18bff659b46b83f04d7c0ccc4f99d52a209963fa3d2093e255444ee925a6c1cd2ff416e283f9febf3a593cef3a5dfbe44fc90a2c6dfa38b66af2563605c28bc96247fa82c7ae472a15b39cd89bc3d1e77cd60cd02f7fe172ca9c0a32775cff7ac73ba7837a390b1890d8602c10ff88ab86dd51c7d6d910a1440adcab0694656434cd14fc4e83a94fca4cc6f41c8e9e17e2c8974e3861e0b21f25b57d647ab87e1a9b, 2171, 19638),
  (960, 0x88f7c2857c69b9f410c50779dcbbe1584a39a41065347b7d0002bd0ac42821e2a5ed3ab9f60e9da65c7baa94143fb4e30c524a7faee62bec483793a4399d37d81142ae5120954de43364501eaea81181e7e4a5254aa1a5f4f67274262e1f923b499e423e39f6cbc810c251f545573420b13e2aa8c73d341f96705c7c47fbfdd6859c4488a2def4840b85045ea43a0139e3203f8168f8d37b5231dc46b617da6ae8b117f640b5b047f9481b896d9556c826269e88571154b0c4d465efb0aaa66f2de376d2d9c81e5f47fe0ea11a98092829728ebe6fb70abf9842fc2b7102258cebdfc4db17806a2c40aad3d8126a974767ebbbdc82e856af5fe289e75080df3ace33a08683c8d11b6fa71c0e5603a526, 2176, 35720),
  (962, 0xc6187b070ebc4b4c99a95670c27975dba405f5831c92bcbbae7614fa26177569f131fe3bf9433aa242e6f3482462ea718ef9d594d9cb696875ca2a3b6e6f03aca7f393c9cd131ff206802d81ad3f32edb2987bd06616982cf5a708f088b20564fee54d36719c13bd9c41d9a739ee7fcd30c682fcb233c773720b710bc75b30eb3562a63e230f2c70fcd41a2dc8d3666d39fe3569a6a5ef61c443ef7065e3fb8d6ff81e92c1968464bf392af05be99e1faa1281793739f3e95512ad7099cd59dd098aaa9d0f59575a2794e27294fb43d438f71561de70441cb578248ee30a9c5b4d783a2c16e377cfe09181d0382a0c69817716855da73720cdb36b08b514f8f60cd6b77cf98923fb4831aca48dbe55067, 2180, 33950),
  (964, 0x11e811ecf864b7bb937bd71b2cfacaf7016a612e6458f6141ac65290e7a4277b13a30751f736532534eda146f8303bd5c3cf1eacf35ac82f64f1906b3c9d8bb14cb9e9d318485075adaf60810847dec3b876ba75cca609b6529b55c8f619d3b07f6118bd8791fb6dab22065e92d0722da554fde55baf564959ff46ba5569c59c5292ba45f38e2132852f89791a0ae596640dca0dd145b0cedbe666b21a19ff3543e458947284dd8e87b6de9016e9482d92b834fdb6e78d0a9b8a4ff9723bae7d4dc75dc35486861346fc920aebb722c8793092c16a5bf3a074d5d13f1a53589dddc99db425517f4656770f243037a4d3e6e8faefdf92bc1dd91ab8945a47ad787d0dbbe951f6244b25162e4f5cc41dbf2c6, 2185, 44728),
  (966, 0x19e5e8e2dfd3afcfc39fc2e141b9b6765d1c9ba0bd4a514c7c73240ba7b3988f4c47fa14891b718eb1d229ab28bf6b166273cbc5d25cebf805bbf1c6578462d97d815b12a1c575830571f9084999ed59487695fcad7ce66a4804f633b0e609baa59f8a403efb681283f2671f9862c63b52f3f8a110119417ec299941df8b8534bcb82be49fe963df5e9a4c33e6756a7f6d8fdddf1b1c39b3082e0985d5e672c071e567b3ea61e49823b8550bef6c6ca660183c580bb8564cc5512c5420d254c2d0b006b79a0b1d57d6aaeadd8fd2825a3869a641c312f1792f62189791f1fb18aa7307800077f9c6b721a68459e0dd88e4081c38f2bd0071f010e5f668eba23262a94759fd2a69553086917b433599727d18, 2189, 24521),
  (968, 0x2574cb3ec4e1080d535fe68ac0bf5ab31d9b23216dff681facca6669721d0172d1751fd8c53ebaff804544b062ae3eff2e6ddbd220438ac9c9255f2dce6e08d1c94b27f239a416d8e9e4f4b6d05ce0be621ea82bff8761e9cf2e181f481108b3ccfaf6d30556c545d117f69950f94d3565f87afd28eeda6cb0285c4b324672993aab1af4976d6cbf515e836ca8de695d1d5aacb254d1095a3890ed5b130d5d9d642c6e3b5c11dbd4fff127e9bc91adfcbbcd018b2d0d25f7dce51322abc6dd151d7ceb0b3de295dd210f723d69aa97fd2bbed42d2b827c6f60bced472c2de667d418e6e72c5def10b301306dbe66bda0c1ab0caf939340f53c83d0c9a4d28d0584b6ea478163e586163220a0bfe168bf661ca, 2194, 4692),
  (970, 0x362c3553db60da48b023020a93be2cefbcb281a81a221e6e94ce10d40244b6c2b76d05c23bbfbbd9ced0e797223975ca0bd7afc204afb1add20b05cb71a248ffcc15cbf284e27bf175ed8f301f5f52712892f8e626bac36ee3922585d90ca0b5b38271ae568ec31ffdc33401c3d808a9f63d280fd654f92cfc8e39de393d29872ffe0f85dfea86e33e366b65b8fc28b7d599a3cf6fa3dd235f69ad491de9658371fd5ffcaebba8cba27b32846df00b480ae12cdf485823c42592ddeed7b05c65e2fc52ff470fb6534153278a8c094662cb1c0e81290667afa7cb37725e62398016ab6e3ef45c82ea9b3eabe7eab426e18556fd6de9587b79de103ccec4c7ba0da7346eff53ec7b2859e805d6cfc86e49f6602a, 2198, 47609),
  (972, 0x4e597f225b252eeb9b9c949e49eccf26476aee5b89c9090d77a06deffe7f96eb8d179639159d7f9a495909f60a36675fb5ded37d121026c6389585096e089ea7f0349a3fb8b25069e5a2d89d4d418da6bba3382c35a5ad39e4b410c7b640cc465131b03315fb7560ffc14ac5a09685e148bf57a387af546829b4977c9485ab7b9d023b212feafb4d7dae961cd511959c919cc258651e81c91f3f67b811dad834e8bbfadef369449d68c48c3ac5fd6724ef4a61bd51d99a99f85a7bdeffed140745ba3147b4be3b219bd46ddc26cb33767bf2a840f0019bf7e37ed33849fbf73593050c4488369967809f49983d753334fcb4898ace03a41495e460cf185c1f5612022cd2c58c4312ce5330913aa0766bc73729f, 2203, 5228)
]
private theorem certChunk_36_ok : certChunk_36.all checkRow = true := by
  dsimp -iota only [certChunk_36, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_37 : List (ℕ × ℕ × ℕ × ℕ) := [
  (974, 0x715105d3d80e90fa9b2ac905a4441b7549550dc5cdb7358536dbccb156e299b244f1a63594ad0fe862dc75fa9dfac37fe135916d13e755bdaf3e4ae5b3280110659206438134d21c5bc94832f67f408850db5baa3aba14c047b4405ad510f340ac065c5295d4044facc480d22c500fe63ed07df5b0fb939aea3f9db9c18e88f9e560cf881926ad38980b46911961c3d6fec368051f918fea913d79ce4f7776623e8dd2a047406867e2e0401e76e5c6a753f4735c7fdabf76eadba50e2cdc57c2bbcc0219d204f3700ae96158757ff900ef0efdad7f2ed2181e2cbf3647baa25f8b66acbf5e1078bd3d998a5cd6ff22333bdbf4d9b67ce2359d5a78e8ab716ee51bb9a063ce3370a4d667b9d09903cd165e4c06fa, 2207, 44597),
  (976, 0xa3e38e11d4460834a39a5be2095360032f6226b00f607704216197424faa68c297ec6acd56eebabf1ed57b5ed0cceefe08c54d6f5f6469d78bace7fc6797fd28513cbd73588f9181103483b69361a8f62057de5b0936375cd871bce926c949c089c6d3fb48fc6b70a5d1f011b8e803f65093d23ad99f6f94570d82e839f0a326b991c7a7eb752edb919b0eb48276cbf14ac5c2d85730a3c9e223d2673a06f6049fb3709c9f28f2e64b87e43db0505c06c2a0e3d1640fa08ea44342a1a23928ebee2d99463a594114f57b860655689cedde50c04e08cdb4f31d58b0f02fef5586881c97d2f80859797f20f60fc4faf65ee477cf3b219ae97c7408ea9f722639202031e3a7b9926afd7348b3eff7f1e5747ac2bcf6f, 2212, 3170),
  (978, 0xed08099ff9e29ca5b3b3af69417c7eaae4450f5078c4bbb7c6a9b31faffa7d9c06bb91c4751916abc1e8c0de48a3e3054d36aea1d32ad1538644813d170b31d9ddee639650fe0e91f0e35402f241c121ee56f6a76075accd0ccc580d8e2f0bd2313bd34dfcc6bd233774f933819503626f46d60a8ad072afccb24e18fb05b02f13948a28a990438e40d4d471451f8f39493a0bdb9ceaae6d27f3a6c3399068f64e51be6d76a1e1cad9b0b5c533d9b343981f65cfe2d9d04e8e351ef0ac836126a19f6f383a2f8e5d621ec152b373724282b117e20f57b6557a3285eda3a6e29cebc813c8044e4c3c25e4a8c220565c5b8653366bf15c7d400de90fb0446a47b63a17cc552cefd9ae79c2294178e1e3c0b119a618c5, 2216, 9757),
  (980, 0x156d1219570afa2b2a717b6c1f7bd022f58cdf69b7fcbdbfc53de5df765edb9d2ec515a76ec2442fd10c61a3e6c6151f991a421cd639e9575a93c3738cfbc8a1012575f3ca6e1884fce06b78b98100d7dc406cdf3fdaac5b766768c9dc52fcd9575fe0d629b8c3de71cf1fb9e0b6a0755f2e73e30e14bb681f7820ffa88ff81c7e86bc9fe05d2f184c3fb3ba7b0ece75b1e43d51840d92b306cfd0a578974f2fbe723c71765bbddc8fe4dda1f1831c3f8962f37eb020236bb4c14caf9885a14d2c442fe628eb51f2dbdec09cea7b967835639b8ff270301e9ecffd8fc931d449d0b5d98ab4cf715ca5f4d118f1581ee1170ed754bf4aa2da35bf6df3314036903eec8972859351bbbb8cdbcb6d5f78d005de55df7640, 2221, 63562),
  (982, 0x1efd055ca4fb52a0576044bb52e948cd4e52b0d7695170a7c50c59640bac19047a287cb8d4b70a73311581b6f0cc6dc6e350c250f11903d7cfcbd3a573f96a6fc010632df7c6263f5fb5b3417741c741d0cfc3d4f932d158c5f2b7be36314a48c4884511ca6ec524eb8cdf7cc01ab998833aa2340a3445c1d9f4a36e86e88d7c18c46231d75efd59385614590527c1c626e17a6b7c7f1ea242cb83d127ca21cb16399595fe0e6740c7a1291b34c97fb81117989be68f04de34df26293c8a416997600ca97a6da315177a510f48e81f87b2b6cd37f5e4bab8b48b65260a14e70843b88527f55d4219021036841f96dbecf8b32e2152071b2ce57a9c381f693f9eaccc0e228c1165619018b48f5884ce43eeccacd7020a9, 2225, 13843),
  (984, 0x2cd17996e074e1a2c8d44262cd1cefab54bff21b558b7d45fba61a76c427f3a6c0e072765cb4ee7914b06dcc8f0249f98f1515f6b4a8b677ed6b2a96171bc23b5320886347168fd6d660f58f5defb17ee8c8c4340f9996d5554b4a5b4b93ba6ae7787bd030300f410a55a57cfc05fd129002ff616d2202d75c86a172be18203699b2d8de3629a987e2685c7f2dd9c4a2106c1ff192093d675d57f65347ac1dcba4477f34913071e1fcd68685d8fe393f90676f2f81028af6a88f1d7e545e54eb1d572d0ad743528f729de5f1d399b4b53e7e34c39fbaeba74ed4449a621d4f77813a9ea3bede7a560c2cd7bbd723fbb4fa6e2f9b3b9c555bee7431bca4f9b50cfa2faadc25cd4a4bf6faac7fd8db261162661dc5dc220e, 2230, 33722),
  (986, 0x40d20284e3475029dfeb7f6da095c0ee0fd78f55385c2db8415e7874a937299b836561c83e9dfa0a04e6cc1be52d98da5eb5f95f1d5f21019157407c6cda7ec657dbc67c84483f2e3a06747bcde9063f3d797cc7c4c707986b11d8eb51f155931ef9753fb7fbe31166b8954c3bdbbd3b8bd54e462276451ad3d127708fed4066e2a88f085f2bb211898c82bde8659bf1f07d631782f915bfe3649d6f87d2ea3277cd39075413b513c5999236bc76fa96d14850ea2b011cfc4398f60681ebac34884f76b7a8440f977ea42cbe68a5b6208d94cdcc80db9080047721342f0d13201aca01a8d48fe13c1c753d0a3da39984d93a6a4e7bb2823ee7e8ab4746836fd32b3aeb3a86139c6b02471b6bf2232c11ba2f47fff111bc2, 2235, 41664),
  (988, 0x5dbfce19a182fcb95b5f4252be2df04815ecfd49fd666db07f4d05583d77ab8f05cec9b03352f3b4e1f11206cadfbcae6e008dd060d36c2c3dd8dacdf228ff68751605050da676a521a73471a15fc4cc6006b66aebd132d69675b3ebf8c5e2be5f31e10331cf80e6a955aed4415336cf2dff19d694ef2a8833156d3cfc24882b21878828e53d1d2475848cce1ec107c5d8536d9de8583b705172acc6767c9e9ba8a30460ef25a2d963d7cceb0fc30354822bf32b031fdd81728bd9103d2d61a3cb5e9dbee75a24e52b5e6fdf717ec47b449a5642f9a90cdd02fcf8d6d8978f25b8082d61812b695139eca46e178d963ea61d5390a1e95bea1058a117fcb270bf8d5b497388e284993598d77cb6410f2ad91fdafad32b1d22, 2239, 10582),
  (990, 0x8796c1cd16a389877d874ee46dde37068f2ef2675e8f9f0e700b900c0653aef630894c6ca4c43493ae9326035927149088a0a4c39589947cab21d9143bbcfa8035fa9b874a29cf9125e3a1bfe5604945325aab38e6442b6587a19211d12ef9b0de45b212b61f5bfd94dbce955dfcaf927b143d347ecc7d9c73180c7ca02fd26231459fdfdf9069b75eff5e302a89ce3964715b4f25ddf84a2ebf7b127cb3b58d7cfb0abc7247f7af05e5e38ac6484a24245f01ea6169d9c4b6bd736881dc766d2b66cd9d79030332f5bcf745003c2013e04510047a38e1dab8b752a2c51efe26abef7b0f679970d9a5d78c1adf7633d171d45c2c28c913eaa802fc30bf31bf5c358b43f35205dfcd1b23266072d6199516a8ce1ff023c5952, 2244, 6000),
  (992, 0xc419ef5a933fa27c1330d5fc406a540db98919bef872de531a005a33ff55ef072933ed936d7d7776290121a2858569141cb7279124d1975388e67dc24181b5921718cf067496c98e482b1835e978cabc1e5dee3a1d2442df307c845fcacae9490e03e72952a42af9b5b0949d585946def6e20bf1f6a74dc385fc399dc6bc8f6221750fbca3b4d47e71a7d866e4050f31afd8b32b2f934f3529ee98ffe2295bd06dfbb59b4ec7674d547c5c8ebe4e634faa6cfc3b8ffda5035ca03d1a9a9fe65586171c031cb459209ce7584f88a2fd9b8c19a6de2b377d9a10805fcf4b7373b9b7460919591ce5b8cbe86fe818d3e7ee91bd7015b83a6bb1499fad99477167530ab4d9c9a53b1ef32a91d08af5e74edee292d7446fb7ca4ece, 2248, 20129)
]
private theorem certChunk_37_ok : certChunk_37.all checkRow = true := by
  dsimp -iota only [certChunk_37, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_38 : List (ℕ × ℕ × ℕ × ℕ) := [
  (994, 0x11b9eb8bfe1c4b5a6521f2dca46c406478a1bb6d83130bc0c431edc200f02eadf73fd46deaa7971da08d5ad0dbc2ccbc0ca3fc3d8687fcd6344521ba3741487d60c59fbbf6654ca7d54aa18f5b9991414aaaf5188f11ab6ab52b8de268d2552d5599d8c35cbe6cc3cd678b48c25afad02a123abb3585e02b760fd174ec8e61b8e81dc89973bee759ddf99fa8bd2e0ea429670d920032e16af56ca57472740dada240cf92b2cd056083884ef012ca2d19309ef70da94d7fd1ffafd5b5eac1c8bd68c52df87dc5b624c86cfb77ff290e4542eacb6ae6921c7700208433560cae41cd47b815fc45757f92769d5bb0918e86b61692bdad2400563ab07482f80f86d68f9a321b7fe508edf6619754223942f22a43fec7730e5fba0604, 2253, 60248),
  (996, 0x19a329d454fb08f3da770fb9d1a554311e6d05d9499f8dd9bc405c928207097765f8ff38d1199a0c125609ef61e375d8d0422d009b188b089e67389036b73499088378668f2d8120d5a1afd5fc1ff6b6a88dbac11cdabd223cdb48fda8fd6ea0c6c656fe3a079fd2a6131cccb03c4cd1bf16eb651c339a53062c4447f1d7219d5f221c75b9747a0f1ee615b93f4cba636ae355a0e5d29424bc610499d79fb808c03f670554dd121128c7a4c09a36d74855330028c379f390fc159e9bf3ddfba1b83153b00890ae39fca2ed6b930a405be8deb59348c612498eaf36985dd7f3c6d40781dec8a54500d58536362f59a7be1950b5a94bb914bdd9483929528c992473c0d5d3b1cc39c0309dcfcdb34696686c7ea17ab7853174a8b9f, 2257, 34441),
  (998, 0x251442597f0b6e3d5e2f6d4f6aecc4fd368da3ac8db11db9e94bbc0d952b6399aaa65a61b670af35781552e29669aa0ba9be4f4de4abab048814dbf7bfe7149141ca9c265085bf741a67a32080d93949be58923a3a58667eac69d6e53ddc01ace36cbadfb20cc80074c658e811708dc954bceb0d27e0b2b3a264938cfa01980aa208c41e7cda945752843480e629ba3303230975f7c25ed57e48aaf507ea1bd6e625c0eac1a07c0097535f08f2e0c0ecd0e6316ca54cf099123ef56a7336fdc037b444e3493e1afc468cf573f3197175a40f4cbc53669938df7c92335d3772ddb4e781262dcf7ce78b3b0e0f4891cfc381f5f262ee8a0489c305b168f6a6a2af15404e08296ae57fd55824634ce144abec0908b12456d2318db15a, 2262, 23012),
  (1000, 0x35a0973b8510d8bec85f912ee3912b8168dee3f5d3218711aa36fa160bb5696cc385d0bef5887052a63f818760799e1f1dae262860d19f6e9841e62104de0a43e4f1166c087445df0090df7dd11e621512ce8e819deebe028482a25abd444bcf54eaef0a033df365b88140e2a8b22510eca4a84a92e5fd0d5d58e780863cb0a437ba659677ceae629c49f711ac2cbf3f11d89e810e7f08605cffb07a676a685f258d0ac5039530f7c188309a7b390fb95db0fc9f105b8126b9d63904024179792fdf49712b4a0857fe837b5f6c6e8bdc8b757e51d1bc9cbdd1fc42babe2384b3073930e41be1e420721fb08d9755711c780b933d9e6ca4ab6f7e9d8707524f6eb71322d16a22e33d99fa1486fe328f741a89cd8caaabc8e9f89d0e9, 2266, 8377),
  (1002, 0x4d8f9194fae62c0d7fc19b7a36829dbd917d068907227f77ba27404debcf0db36282de731e68841848933f6e6185566d71148445ef6092e44babf5c96c201bed94293fa28345d0f3602fdd4516c97385ae7d36958fe5d797cb426712f5d59b0d858ee0d90936ad30894600e2ffd99229a3c9b1f034c7ed0323ebd8526db9db3ff4bd82808fbd29486e755133d2e5ed92dda60855285912e38d6afa06dd966a21a0f427675afa45fbff6d51c034a4be17b5806e36ad62fa83d78fcb77b9baa0cf2842929a0f7ea842e60624bd0d952d4a769cd993038deba53196572310f69863de258389f0e7d65469e43f2eaf9699e21461bd5aff4c5562ce9ccf7deaff55b0653d8003e126bb6e66a2698520f77ac649585bc5b91e7d95c625dc00, 2271, 37324),
  (1004, 0x702cf9ca2f4273ee9567c7f723f05610301338f1c35f428ba1c5ff24151663b208dd95bc0e9cc417acb17766d641db0d95058aa0fe5e028bd867394a4b055d4239f812afad00be6fb166459482860cfcbd19be4ba30cb157624b7e8a2807e95eff9c76883d9ca0c0a92e41d8342625767445ab5601c6dcea770082e0a6673a26aaf6d6ef147753e62e5728eb87bbf1de81560d04412dc635595b43c044534e84dbfb9134f04266d6931853e1f4acf6bfe8d1c42761f86f5ae78ac6102b2c1e71747c98133433cc67afbd5bf5acf3d3abdd3b2796281aa0499796e8e800ab41d9ba4e903ce18b8bd0ad7078ec6110c406325d70ddb6fc03bf4b3f5d1c7df4707fab2a21e8e87cfd32af9d6b92697d7c8b1210e93406e56b624c9e345d9, 2275, 27541),
  (1006, 0xa23d2b57f478a2e1e6b33c524f6b87afd67b9959b78647a1c203078fa599d81a47a6645842c5de8e158bcb060b8ccc42591d0294e03e588e02007f953c03f852c8729b760dd5e54f92ec841795f627e6e19180a47cfcd6164f768edfb7223f6ee694bc1657989448eee1b932ba88a14f5ee3a741b60d94e3a0c77b3164db287156f6d453ff28c8e12c9755524831e26e0517c8bf8ae69a2c3465f37e4d19dcd5813d2277d50e47c7c0704ceeb227412ed31a74b45161ffe140d68743bb81b52a6431c288846226de08591c98923a99e0960f04bb06cd98282d3017cde497b0f29446ca85a45759f7425d7cb840e992e2b354ffeac5ebc1e417eaff002a3235f051e0fd020966cc968889e98ea9f7dddd57aa606deab834afab5bbda783, 2280, 13564),
  (1008, 0xeaa524e1a3292a6c030b6e77317552707dec717fd658f15e7052cedca0beda065f48568b97b21e853c1821e62f782c5410b1ee5e1c63e8bb04fcb4881eb2c264a3ed3652c70efd9930a9ebd6fcb9e1f04aa42bedb50ed2e08ddba489efc8ccf0796f64bcea6dbf09f99e205e3296ac43b2a3afb9b9d646eb0778ea8d00273227802d6f7fc14f528b28a4277158845095866eeeab8db1b561a7ad1401419089f7234031ac0d453d32e1ac38c12a29f59c0304ffb20c45666870f065823524c0587edd77380909539ca40deaf4a013fba23847d07fff9834d3df219725f1a81caa0a3374974957940ab476c039f82ec76b83220e25f6501411aab09a516bc4ac81cae9d918d13eff317d9106ed873ebae2a3a486646fb322f8ef724770439, 2284, 28077),
  (1010, 0x1535d9997ec57f1a0d2ff036b269e35b4261a89c21051f190eea423c52dee023a78f1ca681cced149044cd03cbe44c7e3d465e1f58b4692d49cfe4f2a0581c3c635b78ed9fdf128bb2920ab96201fda8c16d89e84a9a8a8af639a947e34d6d4b7c656c658e7c5db385ed8105a9e3f28bf5c2e0d7c7a62f273ca6979173b8990225604c31bf6c424c4e84b6efa0974c7840a01a59ef01bee4fc6489d644532aa35e543bef0ced6a349014791ca6587ac35cba946ea75cd6848346e5037e05c46d0108fda0782a0badd15ce794ba9da4a8878f0b284202f8402d921befb3f4ce8b836a6fda5f4322d0c9b279f89aa37d64aff7613058a9e0ae13c121d5a7448abe7285e11ced4418310ad6222bb8bfdf805e88708d9b3edd24600d00697650d, 2289, 11506),
  (1012, 0x1ead27d6724b06c65b736de7467360544870864e92c7dff09affd415f7c19c0d77b191e2fa747bb6f69dddfcd582898470bf105394d90ecc124000b02d3cb0f1fba14af77f36c6f9cbf297cc3c05b566f59dfd9cdf89be2b72c41449692582fee391f9524077b2d2058f3df9401e90246e1782e959246bb5bede3cf6feb2a9c3889ad87978f13b6d090582b1908329b9b3c0b8bd85c3e56f2811f01fb0549c7aaf4dfae9c0b7fdcafc389defd8091b596f7e8b0e4b5ada96db042bf095eade256834d7ea782c83c2d4046d5acadf2931ed076ce00df86c5886a969e5d99cb79ebb25f8cce3e0e8d8a1715aae79ecdbb83c85bebd7b87322378597582606670a295e24b21a9d62ed9c5fb2b92bd441b5d741a41f9562b5c9b674e57a69222c9, 2293, 32163)
]
private theorem certChunk_38_ok : certChunk_38.all checkRow = true := by
  dsimp -iota only [certChunk_38, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def certChunk_39 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1014, 0x2c5df75d69bf7cff28d7dde60762a0c8bfc1439d8b0f1574a46f32b419924a7136c9d70a2ee06fad758f99b2bfd6bb2475a61b48782469c077d511626f608877c126cb1c86fe1743cb24913fedab8e21b00da4ac4fe2d0fd2b1ddad4a5a5d9def73a78ab71a28572715f80f843928bbe082e11c4f3f411da88588fb749a2fc85eea0b336440969994d12d30dda98d1d093981449bdc3848218adee30dbf66a88b00d2e596dc312e43ec7ad62476a9cb34bd96994f7546d2e84b4bd2d220f29b026f6f9dbeb1528e51ef69f315b0b75afb98ab3b88422881ddd3e5f3c98e5bf901272953edc2dceb0679519cce18e860d5d9f71cf41cfda861d07a5db1af2012b758b1412f60aa0baf373b0d38200b7303bae089517019d3eed5a523b2ed005a, 2298, 50394),
  (1016, 0x402af34d47af0f4a3d6e9a12736355a8a2b81d6f424f31b6d7068f99a1b144c467548069cf430e25eafebd76ecb1ee47ab2fd8868facbb2479332a99690913e9377cd544d1837109bb9c5cf05add5ad78c7bdff8df620f40cda2d9107416105b746124ef518d94ddb8ec294ff4ec0b5c8929654dba52371dfd349a4914295cea37e4c231a04858fe52e7b8e2ccecfc12badc73533e13e90d2b622bdb4fc70f4d46e2d993af27fb784963335f82ba5f4a31fa0575c6c84caee78a45d6f12da1f676055aef47cf68b6daf26e739e08b594205cc03ccbcf856ad288e9da89b7ed8fc339ddfcec80db048c7c2a3fd5a68f406cdf3f1fca7dc9391472ff35f471ea0b878a9496286c1cab9206edb9c7c91bd219763b55f2f2f3a531e2fe629eae7e7e, 2303, 13568)
]
private theorem certChunk_39_ok : certChunk_39.all checkRow = true := by
  dsimp -iota only [certChunk_39, checkRow, evalLogNatOk, evalLogNat, maskInfo, maskInfoAux, logStepTable, log2Lo, log2Hi, piLo, piHi, cLo, cHi,
    logStepLo_1, logStepHi_1, logStepLo_2, logStepHi_2, logStepLo_3, logStepHi_3,
    logStepLo_4, logStepHi_4, logStepLo_5, logStepHi_5, logStepLo_6, logStepHi_6,
    logStepLo_7, logStepHi_7, logStepLo_8, logStepHi_8, logStepLo_9, logStepHi_9,
    logStepLo_10, logStepHi_10, logStepLo_11, logStepHi_11, logStepLo_12, logStepHi_12,
    logStepLo_13, logStepHi_13, logStepLo_14, logStepHi_14, logStepLo_15, logStepHi_15,
    logStepLo_16, logStepHi_16, logLoop, S]
  decide +kernel



private def allCertRows : List (ℕ × ℕ × ℕ × ℕ) :=
  certChunk_0 ++ certChunk_1 ++ certChunk_2 ++ certChunk_3 ++ certChunk_4 ++ certChunk_5 ++ certChunk_6 ++ certChunk_7 ++ certChunk_8 ++ certChunk_9 ++ certChunk_10 ++ certChunk_11 ++ certChunk_12 ++ certChunk_13 ++ certChunk_14 ++ certChunk_15 ++ certChunk_16 ++ certChunk_17 ++ certChunk_18 ++ certChunk_19 ++ certChunk_20 ++ certChunk_21 ++ certChunk_22 ++ certChunk_23 ++ certChunk_24 ++ certChunk_25 ++ certChunk_26 ++ certChunk_27 ++ certChunk_28 ++ certChunk_29 ++ certChunk_30 ++ certChunk_31 ++ certChunk_32 ++ certChunk_33 ++ certChunk_34 ++ certChunk_35 ++ certChunk_36 ++ certChunk_37 ++ certChunk_38 ++ certChunk_39

private theorem checked_append {l r : List (ℕ × ℕ × ℕ × ℕ)}
    (hl : ∀ row ∈ l, checkRow row = true) (hr : ∀ row ∈ r, checkRow row = true) :
    ∀ row ∈ l ++ r, checkRow row = true := by
  intro row h
  exact (List.mem_append.mp h).elim (hl row) (hr row)

private theorem allCertRows_ok : ∀ row ∈ allCertRows, checkRow row = true := by
  unfold allCertRows
  exact (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (checked_append (List.all_eq_true.mp certChunk_0_ok)
    (List.all_eq_true.mp certChunk_1_ok))
    (List.all_eq_true.mp certChunk_2_ok))
    (List.all_eq_true.mp certChunk_3_ok))
    (List.all_eq_true.mp certChunk_4_ok))
    (List.all_eq_true.mp certChunk_5_ok))
    (List.all_eq_true.mp certChunk_6_ok))
    (List.all_eq_true.mp certChunk_7_ok))
    (List.all_eq_true.mp certChunk_8_ok))
    (List.all_eq_true.mp certChunk_9_ok))
    (List.all_eq_true.mp certChunk_10_ok))
    (List.all_eq_true.mp certChunk_11_ok))
    (List.all_eq_true.mp certChunk_12_ok))
    (List.all_eq_true.mp certChunk_13_ok))
    (List.all_eq_true.mp certChunk_14_ok))
    (List.all_eq_true.mp certChunk_15_ok))
    (List.all_eq_true.mp certChunk_16_ok))
    (List.all_eq_true.mp certChunk_17_ok))
    (List.all_eq_true.mp certChunk_18_ok))
    (List.all_eq_true.mp certChunk_19_ok))
    (List.all_eq_true.mp certChunk_20_ok))
    (List.all_eq_true.mp certChunk_21_ok))
    (List.all_eq_true.mp certChunk_22_ok))
    (List.all_eq_true.mp certChunk_23_ok))
    (List.all_eq_true.mp certChunk_24_ok))
    (List.all_eq_true.mp certChunk_25_ok))
    (List.all_eq_true.mp certChunk_26_ok))
    (List.all_eq_true.mp certChunk_27_ok))
    (List.all_eq_true.mp certChunk_28_ok))
    (List.all_eq_true.mp certChunk_29_ok))
    (List.all_eq_true.mp certChunk_30_ok))
    (List.all_eq_true.mp certChunk_31_ok))
    (List.all_eq_true.mp certChunk_32_ok))
    (List.all_eq_true.mp certChunk_33_ok))
    (List.all_eq_true.mp certChunk_34_ok))
    (List.all_eq_true.mp certChunk_35_ok))
    (List.all_eq_true.mp certChunk_36_ok))
    (List.all_eq_true.mp certChunk_37_ok))
    (List.all_eq_true.mp certChunk_38_ok))
    (List.all_eq_true.mp certChunk_39_ok))

private theorem certTable_covers (j : ℕ) (hj1 : 234 ≤ j) (hj2 : j ≤ 1016)
    (heven : j % 2 = 0) : ∃ row ∈ allCertRows, row.1 = j := by
  have h : allCertRows.map Prod.fst = (List.range 392).map (fun i => 234+2*i) := by
    decide +kernel
  have hm : j ∈ allCertRows.map Prod.fst := by
    rw [h]
    exact List.mem_map.mpr ⟨(j-234)/2, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hm
  exact ⟨row, hrow, heq⟩

private lemma log_plus_inv_sq_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (a + 1 / 2) + 1 / (3 * a ^ 2) ≤ Real.log (b + 1 / 2) + 1 / (3 * b ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.log (x + 1 / 2) + 1 / (3 * x ^ 2)
  let g : ℝ → ℝ := fun x => 1 / (x + 1 / 2) - 2 / (3 * x ^ 3)
  have hd : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt f (g x) x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    have h1 : HasDerivAt (fun y : ℝ => Real.log (y + 1 / 2)) (1 / (x + 1 / 2)) x := by
      have := ((hasDerivAt_id' x).add_const (1 / 2 : ℝ)).log (by linarith)
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ => 1 / (3 * y ^ 2)) (-(2 / (3 * x ^ 3))) x := by
      have hden : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hdiv := hden.inv (by positivity : 3 * x ^ 2 ≠ 0)
      have heq : (fun y : ℝ => 1 / (3 * y ^ 2)) = fun y : ℝ => (3 * y ^ 2)⁻¹ := by ext y; simp [one_div]
      rw [heq]
      refine hdiv.congr_deriv ?_
      field_simp [show x ≠ 0 by linarith]; ring
    convert h1.add h2 using 1 <;> rfl
  have hg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ g x := by
    intro x hx; have hx1 : (1 : ℝ) ≤ x := hx; dsimp only [g]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hx3 : x ^ 3 ≥ x := by nlinarith [sq_nonneg x]
    nlinarith
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))
    ha (ha.trans hab) hab

theorem finite : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H3]
  intro anchor bound k n hk1 hk2 heven hn lo hi
  let d : ℝ → ℝ := fun y => Real.log (1+y/2) - Real.log (1-y/2) - Real.arctan y
  let c : ℝ := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  change 0 < (k:ℝ)*(Real.pi/2) - c - Real.log ((n:ℝ)+1/2) at lo
  change (k:ℝ)*(Real.pi/2) - c - Real.log ((n:ℝ)+1/2) < 1/(3*(n:ℝ)^2) at hi
  have hlo : Real.log ((n:ℝ)+1/2) < (k:ℝ)*(Real.pi/2)-c := by linarith only [lo]
  have hhi : (k:ℝ)*(Real.pi/2)-c < Real.log ((n:ℝ)+1/2)+1/(3*(n:ℝ)^2) := by
    linarith only [hi]
  obtain ⟨row, hmem, hk_eq⟩ := certTable_covers k hk1 hk2 heven
  subst hk_eq
  have hrow := allCertRows_ok row hmem
  unfold checkRow at hrow; dsimp only at hrow
  set l := row.2.1
  set e := row.2.2.1
  set mask := row.2.2.2
  have hcond : evalLogNatOk (2 * l + 1) e mask = true := by
    by_contra h
    have hf : evalLogNatOk (2 * l + 1) e mask = false := by
      cases h1 : evalLogNatOk (2 * l + 1) e mask <;> simp_all
    rw [hf] at hrow
    simp at hrow
  rw [if_pos hcond] at hrow
  rcases hel : evalLogNat (2 * l + 1) e mask with ⟨lv1, lv2⟩
  rw [hel] at hrow
  dsimp only at hrow
  rcases of_decide_eq_true hrow with ⟨hl1, hleftI, hrightI⟩
  obtain ⟨hl1_lo, hl1_hi⟩ := evalLogNat_spec (2 * l + 1) e mask hcond
  rw [hel] at hl1_lo hl1_hi
  dsimp only at hl1_lo hl1_hi
  obtain ⟨h2lo, h2hi⟩ := log2_bounds
  change (piLo : ℝ) ≤ (S : ℝ) * Real.pi ∧
    (S : ℝ) * Real.pi ≤ (piHi : ℝ) at anchor
  obtain ⟨hpi_lo, hpi_hi⟩ := anchor
  obtain ⟨hc_lo, hc_hi⟩ := bound
  change (cLo : ℝ) ≤ (S : ℝ) * c at hc_lo
  change (S : ℝ) * c ≤ (cHi : ℝ) at hc_hi
  have hlog_l_eq : Real.log ((l : ℝ) + 1 / 2) = Real.log ((2 * l + 1 : ℕ) : ℝ) - Real.log 2 := by
    have h1 : (l : ℝ) + 1 / 2 = ((2 * l + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    rw [h1, Real.log_div (by positivity) (by norm_num)]
  have hlog_l_hi : (S : ℝ) * Real.log ((l : ℝ) + 1 / 2) ≤
      ((lv2 - (log2Lo : ℤ) : ℤ) : ℝ) := by
    rw [hlog_l_eq, mul_sub, Int.cast_sub, Int.cast_natCast]
    linarith only [hl1_hi, h2lo]
  have hlog_step : (2 : ℝ) / ((2 * l + 3 : ℕ) : ℝ) ≤
      Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((l : ℝ) + 1 / 2) := by
    have h1 : (((l + 1 : ℕ) : ℝ) + 1 / 2) / ((l : ℝ) + 1 / 2) =
        ((2 * l + 3 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have hpos : (0 : ℝ) < ((2 * l + 3 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    rw [← h1, Real.log_div (by positivity) (by positivity), h1] at hlog
    have hsub : 1 - (((2 * l + 3 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ))⁻¹ =
        (2 : ℝ) / ((2 * l + 3 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hstep_nat : ((2 * S / (2 * l + 3) : ℕ) : ℝ) ≤ (S : ℝ) * ((2 : ℝ) / ((2 * l + 3 : ℕ) : ℝ)) := by
    have h := nat_div_le_real (2 * S) (2 * l + 3) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    linarith only [h, show (2 : ℝ) * (S : ℝ) / ((2 * l + 3 : ℕ) : ℝ) = (S : ℝ) * ((2 : ℝ) / ((2 * l + 3 : ℕ) : ℝ)) by ring]
  have hlog_r_lo : (((lv1 - (log2Hi : ℤ) + ((2 * S / (2 * l + 3) : ℕ) : ℤ)) : ℤ) : ℝ) ≤
      (S : ℝ) * Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) := by
    have hsc_nn : (0 : ℝ) ≤ (S : ℝ) := by positivity
    have hmul_step := mul_le_mul_of_nonneg_left hlog_step hsc_nn
    rw [mul_sub] at hmul_step
    have hlog_l_lo : (((lv1 - (log2Hi : ℤ)) : ℤ) : ℝ) ≤ (S : ℝ) * Real.log ((l : ℝ) + 1 / 2) := by
      rw [hlog_l_eq, mul_sub, Int.cast_sub, Int.cast_natCast]
      linarith only [hl1_lo, h2hi]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at hlog_l_lo ⊢
    linarith only [hlog_l_lo, hstep_nat, hmul_step]
  have hsc_pos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  by_cases hnl : n ≤ l
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnlR : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hnl
    have hmono := log_plus_inv_sq_mono hn1 hnlR
    have heps : (S : ℝ) * (1 / (3 * (l : ℝ) ^ 2)) ≤ ((S / (3 * l * l) + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < 3 * (l : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        positivity
      rw [mul_one_div, div_le_iff₀ hden_pos]
      have hl_pos : 0 < l := by omega
      have hnat : S ≤ (S / (3 * l * l) + 1) * (3 * l * l) := by
        rw [Nat.add_one_mul]; exact (Nat.lt_div_mul_add (by positivity : 0 < 3 * l * l)).le
      have hnatR : (S : ℝ) ≤ ((S / (3 * l * l) + 1 : ℕ) : ℝ) * (3 * (l : ℝ) * (l : ℝ)) := by
        exact_mod_cast hnat
      linarith [show (3 : ℝ) * (l : ℝ) ^ 2 = 3 * (l : ℝ) * (l : ℝ) by ring]
    have hleftR : 2 * (((lv2 - (log2Lo : ℤ) : ℤ) : ℝ) +
        ((S / (3 * l * l) + 1 : ℕ) : ℝ) + (cHi : ℝ)) < (row.1 : ℝ) * (piLo : ℝ) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hleftI
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using h
    have hmul_hi := mul_lt_mul_of_pos_left hhi hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hmono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_lo hk_nn
    linarith only [hleftR, hlog_l_hi, heps, hc_hi, hmul_hi, hmul_mono, hkpi]
  · have hnr : l + 1 ≤ n := by omega
    have hnrR : ((l + 1 : ℕ) : ℝ) + 1 / 2 ≤ (n : ℝ) + 1 / 2 := by
      have : ((l + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnr
      linarith
    have hlog_mono : Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) ≤ Real.log ((n : ℝ) + 1 / 2) :=
      Real.log_le_log (by positivity) hnrR
    have hrightR : (row.1 : ℝ) * (piHi : ℝ) <
        2 * ((((lv1 - (log2Hi : ℤ) + ((2 * S / (2 * l + 3) : ℕ) : ℤ)) : ℤ) : ℝ) + (cLo : ℝ)) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hrightI
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using h
    have hmul_lo := mul_lt_mul_of_pos_left hlo hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hlog_mono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_hi hk_nn
    linarith only [hrightR, hlog_r_lo, hc_lo, hmul_lo, hmul_mono, hkpi]



end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H3.finite
