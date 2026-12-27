import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The cubic positive-discriminant curve count, including the axis. -/
-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

open private ReducedPair goodPairs density height_eq count_le from OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private positiveLocus from OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open private cubicScale curveCount from OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open Finset Filter ArithmeticFunction
open scoped Classical Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

-- The area and Möbius sieve below come from the sibling lower-density proof.
private noncomputable def rawPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 n ×ˢ Ioc 0 (n ^ 2)).filter fun z => 27 * z.2 ^ 2 < 4 * z.1 ^ 3)

private lemma mem_raw {n a b : ℕ} :
    (a, b) ∈ rawPairs n ↔ 0 < a ∧ a ≤ n ∧ 0 < b ∧ 27 * b ^ 2 < 4 * a ^ 3 := by
  simp only [rawPairs, mem_filter, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨ha, han⟩, ⟨hb, _⟩⟩, h⟩
    exact ⟨ha, han, hb, h⟩
  · rintro ⟨ha, han, hb, h⟩
    refine ⟨⟨⟨ha, han⟩, ⟨hb, ?_⟩⟩, h⟩
    have hn : 1 ≤ n := ha.trans_le han
    have hn34 : n ^ 3 ≤ (n ^ 2) ^ 2 := by
      rw [← pow_mul]
      calc
        n ^ 3 = n ^ 3 * 1 := (mul_one _).symm
        _ ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn
        _ = n ^ (2 * 2) := by ring
    have ha34 : a ^ 3 ≤ (n ^ 2) ^ 2 := (Nat.pow_le_pow_left han 3).trans hn34
    by_contra! hgt
    have hsq := Nat.pow_le_pow_left hgt.le 2
    omega

private noncomputable def coefficientSlope : ℝ := Real.sqrt (4 / 27)
private noncomputable def leading : ℝ := coefficientSlope * (2 / 5)
private noncomputable def row (a : ℕ) : ℕ := ⌈coefficientSlope * (a : ℝ) ^ (3 / 2 : ℝ)⌉₊ - 1

private lemma leading_pos : 0 < leading := by unfold leading coefficientSlope; positivity

private lemma ordinate_iff (a b : ℕ) :
    (b : ℝ) < coefficientSlope * (a : ℝ) ^ (3 / 2 : ℝ) ↔ 27 * b ^ 2 < 4 * a ^ 3 := by
  rw [← sq_lt_sq₀ (Nat.cast_nonneg b) (by unfold coefficientSlope; positivity)]
  have hp : ((a : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (a : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg a), show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num]
    exact Real.rpow_natCast a 3
  rw [mul_pow, hp, coefficientSlope, Real.sq_sqrt (by norm_num)]
  have he : (b : ℝ) ^ 2 < 4 / 27 * (a : ℝ) ^ 3 ↔
      (27 : ℝ) * (b : ℝ) ^ 2 < 4 * (a : ℝ) ^ 3 := by constructor <;> intro h <;> linarith
  rw [he]
  exact_mod_cast (Iff.rfl : 27 * b ^ 2 < 4 * a ^ 3 ↔ 27 * b ^ 2 < 4 * a ^ 3)

private lemma row_spec (a b : ℕ) (hb : 0 < b) : b ≤ row a ↔ 27 * b ^ 2 < 4 * a ^ 3 := by
  unfold row
  rw [← ordinate_iff, ← Nat.lt_ceil]
  omega

private lemma row_bounds (a : ℕ) (ha : 0 < a) :
    coefficientSlope * (a : ℝ) ^ (3 / 2 : ℝ) - 1 ≤ (row a : ℝ) ∧
      (row a : ℝ) ≤ coefficientSlope * (a : ℝ) ^ (3 / 2 : ℝ) := by
  have h : 0 < coefficientSlope * (a : ℝ) ^ (3 / 2 : ℝ) := by
    have hcast : 0 < (a : ℝ) := by exact_mod_cast ha
    unfold coefficientSlope
    positivity
  rw [row, Nat.cast_sub (Nat.one_le_ceil_iff.mpr h), Nat.cast_one]
  exact ⟨sub_le_sub_right (Nat.le_ceil _) 1, by linarith [Nat.ceil_lt_add_one h.le]⟩

private lemma raw_card (n : ℕ) : (rawPairs n).card = ∑ i ∈ range n, row (i + 1) := by
  classical
  let S := (range n).sigma fun i => Ioc 0 (row (i + 1))
  have h : S.card = (rawPairs n).card := by
    refine Finset.card_bij (fun z _ => (z.1 + 1, z.2)) ?_ ?_ ?_
    · rintro ⟨i, b⟩ hz
      have h := Finset.mem_sigma.mp hz
      have hi := Finset.mem_range.mp h.1
      have hb := Finset.mem_Ioc.mp h.2
      exact mem_raw.mpr ⟨by omega, by omega, hb.1, (row_spec _ _ hb.1).mp hb.2⟩
    · rintro ⟨i, b⟩ _ ⟨j, c⟩ _ e
      obtain ⟨h, hbc⟩ : i + 1 = j + 1 ∧ b = c := Prod.mk.inj e
      have hij : i = j := by omega
      subst j
      subst c
      rfl
    · rintro ⟨a, b⟩ hz
      obtain ⟨ha, hn, hb, hr⟩ := mem_raw.mp hz
      have hi : a - 1 + 1 = a := by omega
      refine ⟨⟨a - 1, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show a - 1 < n by omega), ?_⟩, ?_⟩
      · rw [hi]
        exact Finset.mem_Ioc.mpr ⟨hb, (row_spec _ _ hb).mpr hr⟩
      · simp [hi]
  rw [← h, Finset.card_sigma]
  simp

private lemma raw_bounds (n : ℕ) :
    leading * (n : ℝ) ^ (5 / 2 : ℝ) - n ≤ ((rawPairs n).card : ℝ) ∧
      ((rawPairs n).card : ℝ) ≤ leading * ((n : ℝ) + 1) ^ (5 / 2 : ℝ) := by
  have hmono (x : ℝ) (hx : 0 ≤ x) :
      MonotoneOn (fun t : ℝ => t ^ (3 / 2 : ℝ)) (Set.Icc x (x + (n : ℝ))) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow (hx.trans ha.1) hab (by norm_num)
  have hlo := (hmono 0 (by norm_num)).integral_le_sum
  have hhi := (hmono 1 (by norm_num)).sum_le_integral
  rw [integral_rpow (Or.inl (by norm_num))] at hlo hhi
  norm_num at hlo hhi
  simp only [add_comm (1 : ℝ)] at hhi
  have hlow := Finset.sum_le_sum (s := range n) fun i _ => (row_bounds (i + 1) (by omega)).1
  have hhigh := Finset.sum_le_sum (s := range n) fun i _ => (row_bounds (i + 1) (by omega)).2
  simp only [Nat.cast_add, Nat.cast_one] at hlow hhigh
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hlow
  rw [← Finset.mul_sum] at hhigh
  rw [raw_card, Nat.cast_sum]
  have hs : 0 ≤ coefficientSlope := Real.sqrt_nonneg _
  constructor
  · dsimp [leading]
    linarith [mul_le_mul_of_nonneg_left hlo hs]
  · dsimp [leading]
    linarith [mul_le_mul_of_nonneg_left hhi hs]

private lemma raw_uniform (n : ℕ) :
    ((rawPairs n).card : ℝ) ≤ coefficientSlope * (n : ℝ) ^ (5 / 2 : ℝ) := by
  rw [raw_card, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ range n, coefficientSlope * (n : ℝ) ^ (3 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun i hi => (row_bounds (i + 1) (by omega)).2.trans ?_
      have h : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
        ← show (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) =
          (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add_of_nonneg (Nat.cast_nonneg n)
          (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num

private lemma raw_tendsto :
    Tendsto (fun n : ℕ => ((rawPairs n).card : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ))
      atTop (𝓝 leading) := by
  have hl : Tendsto (fun n : ℕ => leading - (n : ℝ) ^ (-(3 / 2) : ℝ)) atTop (𝓝 leading) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop)
  have base : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa [add_comm] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add_const 1
  have hu : Tendsto (fun n : ℕ => leading * (1 + 1 / (n : ℝ)) ^ (5 / 2 : ℝ)) atTop (𝓝 leading) := by
    simpa using ((Real.continuousAt_rpow_const 1 (5 / 2) (Or.inl one_ne_zero)).tendsto.comp
      base).const_mul leading
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpow := Real.rpow_pos_of_pos hp (5 / 2)
    have h := (div_le_div_iff_of_pos_right hpow).2 (raw_bounds n).1
    have hr : (n : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [show (-(3 / 2) : ℝ) = 1 - 5 / 2 by norm_num, Real.rpow_sub hp, Real.rpow_one]
    rw [sub_div, mul_div_assoc, div_self hpow.ne', mul_one, hr] at h
    exact h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpow := Real.rpow_pos_of_pos hp (5 / 2)
    have h := (div_le_div_iff_of_pos_right hpow).2 (raw_bounds n).2
    rw [mul_div_assoc, ← Real.div_rpow (by positivity) hp.le,
      add_div, div_self hp.ne'] at h
    exact h

-- The divisor-sum argument uses the same Möbius identity as the height box count.

private lemma scaled_discr (d a b : ℕ) (hd : 0 < d) :
    27 * (d ^ 6 * b) ^ 2 < 4 * (d ^ 4 * a) ^ 3 ↔ 27 * b ^ 2 < 4 * a ^ 3 := by
  rw [show 27 * (d ^ 6 * b) ^ 2 = d ^ 12 * (27 * b ^ 2) by ring,
    show 4 * (d ^ 4 * a) ^ 3 = d ^ 12 * (4 * a ^ 3) by ring]
  exact Nat.mul_lt_mul_left (Nat.pow_pos hd)

private lemma scaled_count (n d : ℕ) (hd : 0 < d) :
    ((rawPairs n).filter fun z => d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2).card =
      (rawPairs (n / d ^ 4)).card := by
  have h4 : 0 < d ^ 4 := Nat.pow_pos hd
  have h6 : 0 < d ^ 6 := Nat.pow_pos hd
  symm
  refine Finset.card_bij (fun z _ => (d ^ 4 * z.1, d ^ 6 * z.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, han, hb, hdisc⟩ := mem_raw.mp hz
    refine mem_filter.mpr ⟨mem_raw.mpr ⟨Nat.mul_pos h4 ha, ?_, Nat.mul_pos h6 hb,
      (scaled_discr d a b hd).2 hdisc⟩, dvd_mul_right .., dvd_mul_right ..⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le h4).mp han
  · rintro ⟨a, b⟩ _ ⟨c, e⟩ _ heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left h4 ha) (Nat.eq_of_mul_eq_mul_left h6 hb)
  · rintro ⟨A, B⟩ hz
    obtain ⟨hAB, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := mem_filter.mp hz
    obtain ⟨ha, han, hb, hdisc⟩ := mem_raw.mp hAB
    have ha' : 0 < a := Nat.pos_of_ne_zero fun h => by subst a; simp at ha
    have hb' : 0 < b := Nat.pos_of_ne_zero fun h => by subst b; simp at hb
    refine ⟨(a, b), mem_raw.mpr ⟨ha', ?_, hb', (scaled_discr d a b hd).1 hdisc⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le h4).mpr (by simpa [Nat.mul_comm] using han)

private def commonRoot (a b : ℕ) := (Nat.floorRoot 4 a).gcd (Nat.floorRoot 6 b)

private lemma root_dvd (a b d : ℕ) : d ∣ commonRoot a b ↔ d ^ 4 ∣ a ∧ d ^ 6 ∣ b := by
  simp [commonRoot, Nat.dvd_gcd_iff, Nat.pow_dvd_iff_dvd_floorRoot]

private lemma reduced_iff (a b : ℕ) : ReducedPair a b ↔ commonRoot a b = 1 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd ne
    exact h p prime ((root_dvd a b p).mp div)
  · intro eq p prime hp
    have h := (root_dvd a b p).mpr hp
    rw [eq] at h
    exact prime.not_dvd_one h

private lemma weight (n a b : ℕ) (ha : 0 < a) (han : a ≤ n) :
    (if ReducedPair a b then 1 else 0 : ℝ) =
      ∑ d ∈ Ioc 0 n, if d ^ 4 ∣ a ∧ d ^ 6 ∣ b then (μ d : ℝ) else 0 := by
  let g := commonRoot a b
  have gn : g ≠ 0 := Nat.gcd_ne_zero_left (Nat.floorRoot_ne_zero.mpr ⟨(by decide : 4 ≠ 0), ha.ne'⟩)
  have hd : (Ioc 0 n).filter (fun d => d ^ 4 ∣ a ∧ d ^ 6 ∣ b) = g.divisors := by
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors, ← root_dvd]
    constructor
    · exact fun h => ⟨h.2, gn⟩
    · rintro ⟨dvd, _⟩
      have h := ((root_dvd a b d).mp dvd).1
      have dle : d ^ 4 ≤ a := Nat.le_of_dvd ha h
      have pos : d ≠ 0 := fun z => gn (by simpa [z] using dvd)
      have de := Nat.le_self_pow (a := d) (by decide : 4 ≠ 0)
      exact ⟨⟨Nat.pos_of_ne_zero pos, by omega⟩, dvd⟩
  rw [← sum_filter, hd]
  have mi : ∑ d ∈ g.divisors, μ d = (if g = 1 then 1 else 0 : ℤ) := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [reduced_iff]
  by_cases h : g = 1
  · have h' : commonRoot a b = 1 := h
    simp only [if_pos h] at mi
    simp only [if_pos h']
    exact_mod_cast mi.symm
  · have h' : commonRoot a b ≠ 1 := h
    simp only [if_neg h] at mi
    simp only [if_neg h']
    exact_mod_cast mi.symm

private lemma sieve_count (n : ℕ) : ((goodPairs n).card : ℝ) =
    ∑ d ∈ Ioc 0 n, (μ d : ℝ) * (rawPairs (n / d ^ 4)).card := by
  have heq : goodPairs n = (rawPairs n).filter (fun z => ReducedPair z.1 z.2) := by
    ext z
    simp only [goodPairs, rawPairs, mem_filter]
    tauto
  calc
    _ = ∑ z ∈ rawPairs n, (if ReducedPair z.1 z.2 then 1 else 0 : ℝ) := by simp [heq]
    _ = ∑ z ∈ rawPairs n, ∑ d ∈ Ioc 0 n, (if d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2 then (μ d : ℝ) else 0) := by
      apply sum_congr rfl
      rintro ⟨a, b⟩ hz
      obtain ⟨ha, han, _, _⟩ := mem_raw.mp hz
      exact weight n a b ha han
    _ = ∑ d ∈ Ioc 0 n, ∑ z ∈ rawPairs n, (if d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2 then (μ d : ℝ) else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, scaled_count n d (mem_Ioc.mp hd).1, mul_comm]
private lemma mobius_series : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ)^10) = 1 / (riemannZeta 10).re := by
  let s := ∑' d : ℕ, (μ d : ℝ) / (d : ℝ)^10
  have castS : (s : ℂ) = LSeries (fun n : ℕ => (μ n : ℂ)) 10 := by
    rw [show (s : ℂ) = _ from Complex.ofReal_tsum (fun d : ℕ => (μ d : ℝ) / (d : ℝ)^10)]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n; simp [LSeries.term]
    · rw [LSeries.term,if_neg hn]
      push_cast
      rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num,Complex.cpow_natCast]
  have eq := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num),← castS] at eq
  have re := congrArg Complex.re eq
  simp [Complex.mul_re] at re
  change s = _
  apply (eq_div_iff (show (riemannZeta 10).re ≠ 0 by intro z; rw [z,zero_mul] at re; norm_num at re)).mpr
  simpa [mul_comm] using re

private noncomputable def ratio (k d A : ℕ) : ℝ := ((A / d^k : ℕ) : ℝ) / (A : ℝ)

private lemma ratio_le (k d A : ℕ) : ratio k d A ≤ 1 / (d : ℝ)^k := by
  by_cases ha : A = 0
  · simp [ratio,ha]
  by_cases hd : d^k = 0
  · have hz : (d : ℝ)^k = 0 := by exact_mod_cast hd
    simp [ratio,hd,hz]
  have hA : 0 < (A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hD : 0 < (d : ℝ)^k := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [ratio,div_le_div_iff₀ hA hD,one_mul]
  exact_mod_cast Nat.div_mul_le_self A (d^k)

private lemma ratio_lim (k d : ℕ) : Tendsto (ratio k d) atTop (𝓝 (1 / (d : ℝ)^k)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ)
    (a := 1 / (d : ℝ)^k) (by positivity)).comp tendsto_natCast_atTop_atTop
  apply h.congr
  intro a
  simp only [Function.comp_apply,ratio]
  rw [one_div_mul_eq_div,← Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast]

-- Scaling the two coefficients by fourth and sixth powers preserves the region.

private lemma raw_zero : (rawPairs 0).card = 0 := by simp [rawPairs]

private lemma ratio_power (d : ℕ) :
    (1 / (d : ℝ) ^ (4 : ℕ)) ^ (5 / 2 : ℝ) = 1 / (d : ℝ) ^ (10 : ℕ) := by
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_natCast_mul (Nat.cast_nonneg d)]
  norm_num [Real.rpow_natCast]

private noncomputable def weighted (n d : ℕ) : ℝ :=
  (μ d : ℝ) * ((rawPairs (n / d ^ 4)).card : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ)

private lemma weighted_factor (n d : ℕ) :
    weighted n d =
      (μ d : ℝ) *
        (((rawPairs (n / d ^ 4)).card : ℝ) / ((n / d ^ 4 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) *
        ratio 4 d n ^ (5 / 2 : ℝ) := by
  by_cases h : n / d ^ 4 = 0
  · simp [weighted, h, raw_zero]
  have hpos : 0 < ((n / d ^ 4 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hne := (Real.rpow_pos_of_pos hpos (5 / 2)).ne'
  rw [ratio, Real.div_rpow hpos.le (Nat.cast_nonneg n)]
  unfold weighted
  field_simp

private lemma weighted_tendsto (d : ℕ) :
    Tendsto (fun n => weighted n d) atTop (𝓝 (leading * ((μ d : ℝ) / (d : ℝ) ^ (10 : ℕ)))) := by
  by_cases hd : d = 0
  · subst d
    simp [weighted]
  have hraw := raw_tendsto.comp (Nat.tendsto_div_const_atTop (pow_ne_zero 4 hd))
  have hr := (Real.continuousAt_rpow_const (1 / (d : ℝ) ^ (4 : ℕ)) (5 / 2)
    (Or.inr (by norm_num))).tendsto.comp (ratio_lim 4 d)
  have h := (hraw.const_mul (μ d : ℝ)).mul hr
  rw [ratio_power] at h
  apply (show Tendsto (fun n => (μ d : ℝ) *
    (((rawPairs (n / d ^ 4)).card : ℝ) / ((n / d ^ 4 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) *
    ratio 4 d n ^ (5 / 2 : ℝ)) atTop _ from ?_).congr
  · intro n
    exact (weighted_factor n d).symm
  · rwa [show (μ d : ℝ) * leading * (1 / (d : ℝ) ^ (10 : ℕ)) =
      leading * ((μ d : ℝ) / (d : ℝ) ^ (10 : ℕ)) by ring] at h

private lemma weighted_bound (n d : ℕ) :
    ‖weighted n d‖ ≤ coefficientSlope * (1 / (d : ℝ) ^ (10 : ℕ)) := by
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hn : 0 ≤ ((rawPairs (n / d ^ 4)).card : ℝ) := Nat.cast_nonneg _
  have hr : 0 ≤ ratio 4 d n := by unfold ratio; positivity
  have hs : 0 ≤ coefficientSlope := Real.sqrt_nonneg _
  calc
    _ = |(μ d : ℝ)| * ((rawPairs (n / d ^ 4)).card : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ) := by
      simp [weighted, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    _ ≤ (coefficientSlope * ((n / d ^ 4 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) / (n : ℝ) ^ (5 / 2 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      exact (mul_le_of_le_one_left hn hμ).trans (raw_uniform _)
    _ = coefficientSlope * ratio 4 d n ^ (5 / 2 : ℝ) := by
      rw [mul_div_assoc, ratio, Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg n)]
    _ ≤ _ := by
      rw [← ratio_power d]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr (ratio_le 4 d n) (by norm_num)) hs

private lemma good_tendsto :
    Tendsto (fun n : ℕ => ((goodPairs n).card : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ))
      atTop (𝓝 (leading / (riemannZeta 10).re)) := by
  have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 10)).mul_left coefficientSlope
  have ht := tendsto_tsum_of_dominated_convergence hsum weighted_tendsto
    (Eventually.of_forall weighted_bound)
  rw [tsum_mul_left, mobius_series] at ht
  simp only [mul_one_div] at ht
  apply ht.congr
  intro n
  have hzero (d : ℕ) (hd : d ∉ Ioc 0 n) : weighted n d = 0 := by
    by_cases h : d = 0
    · simp [weighted, h]
    have hgt : n < d := by simpa [mem_Ioc, Nat.pos_of_ne_zero h] using hd
    have hdiv : n / d ^ 4 = 0 := Nat.div_eq_of_lt (hgt.trans_le (Nat.le_self_pow (by decide) d))
    simp [weighted, hdiv, raw_zero]
  rw [tsum_eq_sum hzero, sieve_count, sum_div]
  rfl

private lemma coeff_inj : Function.Injective (fun E : RatEllipticCurve => (E.A, E.B)) := by
  intro E F h
  cases E
  cases F
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private lemma neg_A {E : RatEllipticCurve} (h : 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) : E.A < 0 := by
  by_contra! ha
  exact (not_lt_of_ge (by positivity : 0 ≤ 4 * E.A ^ 3 + 27 * E.B ^ 2)) h

private lemma A_bounds {n : ℕ} (E : positiveLocus (4 * n ^ 3)) :
    0 < E.val.A.natAbs ∧ E.val.A.natAbs ≤ n := by
  rcases E.property with ⟨hH, hd⟩
  change E.val.naiveHeight ≤ 4 * n ^ 3 at hH
  rw [height_eq hd] at hH
  have ha := neg_A hd
  have hpow : E.val.A.natAbs ^ 3 ≤ n ^ 3 := by omega
  refine ⟨by omega, (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp hpow⟩

private def onAxis (n : ℕ) : Set RatEllipticCurve :=
  {E ∈ positiveLocus (4 * n ^ 3) | E.B = 0}

private def offAxis (n : ℕ) : Set RatEllipticCurve :=
  {E ∈ positiveLocus (4 * n ^ 3) | E.B ≠ 0}

private lemma axis_le (n : ℕ) : (onAxis n).ncard ≤ n := by
  let encode (E : onAxis n) : ↥(Ioc 0 n) :=
    ⟨E.val.A.natAbs, mem_Ioc.mpr (A_bounds (⟨E.val, E.property.1⟩ : positiveLocus (4 * n ^ 3)))⟩
  have hinj : Function.Injective encode := by
    intro E F h
    have hA := congrArg Subtype.val h
    change E.val.A.natAbs = F.val.A.natAbs at hA
    have he := neg_A E.property.1.2
    have hf := neg_A F.property.1.2
    apply Subtype.ext
    apply coeff_inj
    have hEq : E.val.A = F.val.A := by omega
    exact Prod.ext hEq (E.property.2.trans F.property.2.symm)
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := ↥(Ioc 0 n)),
    Fintype.card_coe, Nat.card_Ioc, Nat.sub_zero] using Nat.card_le_card_of_injective encode hinj

private lemma good_coeffs {n : ℕ} (E : offAxis n) :
    (E.val.A.natAbs, E.val.B.natAbs) ∈ goodPairs n := by
  have hd := E.property.1.2
  have ha := neg_A hd
  have habs : (E.val.A.natAbs : ℤ) = -E.val.A := by omega
  have hbabs : (E.val.B.natAbs : ℤ) ^ 2 = E.val.B ^ 2 := by
    by_cases hb : 0 ≤ E.val.B
    · rw [show (E.val.B.natAbs : ℤ) = E.val.B by omega]
    · rw [show (E.val.B.natAbs : ℤ) = -E.val.B by omega]
      ring
  have hdiscr : 27 * E.val.B.natAbs ^ 2 < 4 * E.val.A.natAbs ^ 3 := by
    exact_mod_cast (show 27 * (E.val.B.natAbs : ℤ) ^ 2 < 4 * (E.val.A.natAbs : ℤ) ^ 3 by
      rw [habs, hbabs]
      rw [neg_pow]
      norm_num
      linarith)
  obtain ⟨hApos, hAle⟩ := A_bounds (⟨E.val, E.property.1⟩ : positiveLocus (4 * n ^ 3))
  have hBpos : 0 < E.val.B.natAbs := Int.natAbs_pos.mpr E.property.2
  have hraw := mem_raw.mpr ⟨hApos, hAle, hBpos, hdiscr⟩
  have hr : ReducedPair E.val.A.natAbs E.val.B.natAbs := by
    intro p hp h
    apply E.val.reduced p hp
    constructor
    · apply Int.natAbs_dvd_natAbs.mp
      simpa using h.1
    · apply Int.natAbs_dvd_natAbs.mp
      simpa using h.2
  simpa only [rawPairs, goodPairs, mem_filter, and_assoc] using (And.intro hraw hr)

private noncomputable def encodeOff {n : ℕ} (E : offAxis n) : Bool × ↥(goodPairs n) :=
  (decide (0 < E.val.B), ⟨(E.val.A.natAbs, E.val.B.natAbs), good_coeffs E⟩)

private lemma offAxis_le (n : ℕ) : (offAxis n).ncard ≤ 2 * (goodPairs n).card := by
  have hi : Function.Injective (encodeOff (n := n)) := by
    intro E F h
    have hsign := congrArg Prod.fst h
    change decide (0 < E.val.B) = decide (0 < F.val.B) at hsign
    have ha := congrArg (fun q : Bool × ↥(goodPairs n) => q.2.val.1) h
    change E.val.A.natAbs = F.val.A.natAbs at ha
    have hb := congrArg (fun q : Bool × ↥(goodPairs n) => q.2.val.2) h
    change E.val.B.natAbs = F.val.B.natAbs at hb
    have he := neg_A E.property.1.2
    have hf := neg_A F.property.1.2
    have hpos : (0 < E.val.B) ↔ (0 < F.val.B) := by simpa using hsign
    apply Subtype.ext
    apply coeff_inj
    have hAeq : E.val.A = F.val.A := by omega
    have hBeq : E.val.B = F.val.B := by omega
    exact Prod.ext hAeq hBeq
  have h := Nat.card_le_card_of_injective encodeOff hi
  simpa only [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Nat.card_eq_fintype_card (α := ↥(goodPairs n)), Fintype.card_coe, Fintype.card_bool] using h

private lemma full_count_le (n : ℕ) :
    curveCount n ≤ 2 * ((goodPairs n).card : ℝ) + n := by
  have hsplit : positiveLocus (4 * n ^ 3) = offAxis n ∪ onAxis n := by
    ext E
    change _ ↔ (_ ∧ E.B ≠ 0) ∨ (_ ∧ E.B = 0)
    tauto
  unfold curveCount
  rw [hsplit]
  have h := (Set.ncard_union_le (offAxis n) (onAxis n)).trans
    (Nat.add_le_add (offAxis_le n) (axis_le n))
  exact_mod_cast h

private lemma axis_error_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) / cubicScale n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < (3 / 2 : ℝ) by norm_num)).comp
    tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change (n : ℝ) ^ (-(3 / 2) : ℝ) = (n : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ)
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (-(3 / 2) : ℝ) = 1 - 5 / 2 by norm_num, Real.rpow_sub hp, Real.rpow_one]

theorem full_density : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  change Tendsto (fun n => curveCount n / cubicScale n) atTop (𝓝 density)
  have hl : Tendsto (fun n : ℕ => (2 * ((goodPairs n).card : ℝ)) / cubicScale n)
      atTop (𝓝 density) := by
    convert good_tendsto.const_mul 2 using 1
    · ext n
      unfold cubicScale
      ring
    · unfold density leading coefficientSlope
      ring
  have hu := hl.add axis_error_tendsto
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    exact div_le_div_of_nonneg_right (count_le n) (by unfold cubicScale; positivity)
  · intro n
    change curveCount n / cubicScale n ≤
      (2 * ((goodPairs n).card : ℝ)) / cubicScale n + (n : ℝ) / cubicScale n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (full_count_le n) (by unfold cubicScale; positivity)

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.full_density
