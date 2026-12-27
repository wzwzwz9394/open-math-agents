import OMAReductions.R_oeis_a395412_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a395412_R1_H2_R1_H2
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- For squarefree `a`, the squares dividing `b ^ 2 * a` are those of divisors of `b`. -/
theorem sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) a⟩
  obtain ⟨m, n, hc, hd, hb'⟩ := Nat.exists_coprime d b
  have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_right _ hb
  generalize Nat.gcd d b = g at hd hb' hg
  subst hd hb'
  have h2 : m ^ 2 ∣ n ^ 2 * a :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < g ^ 2) (by convert h using 1 <;> ring)
  rw [Nat.isUnit_iff.mp (ha m (by rw [← sq]; exact (Nat.Coprime.pow 2 2 hc).dvd_of_dvd_mul_left h2))]
  exact mul_dvd_mul_right (one_dvd n) g

/-- The squarefree indicator as a Möbius sum over square divisors. -/
theorem indicator (M n : ℕ) (h : n ∈ Ioc 0 M) :
    (if Squarefree n then 1 else 0) = ∑ d ∈ Icc 1 M, if d ^ 2 ∣ n then μ d else 0 := by
  obtain ⟨hn, hM⟩ := mem_Ioc.1 h
  obtain ⟨a, b, -, hb, hab, ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (Icc 1 M).filter (· ^ 2 ∣ n) = b.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors, ← hab, sq_dvd_iff ha hb]
    exact ⟨fun h => ⟨h.2, hb.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hb,
      (Nat.le_of_dvd hb h.1).trans ((Nat.le_of_dvd hn ⟨b * a, by rw [← hab]; ring⟩).trans hM)⟩, h.1⟩⟩
  rw [← sum_filter, hset, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]
  exact if_congr ⟨fun h => Nat.isUnit_iff.1 (h b ⟨a, by rw [← hab]; ring⟩),
    fun h => by simpa [← hab, h] using ha⟩ rfl rfl

theorem count (M : ℕ) :
    (((Ioc 0 M).filter Squarefree).card : ℤ) = ∑ d ∈ Icc 1 M, μ d * ((M / d ^ 2 : ℕ) : ℤ) := by
  rw [card_filter]
  push_cast
  rw [sum_congr rfl (indicator M), sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  simp

theorem count_range (M : ℕ) :
    (((range (M + 1)).filter Squarefree).card : ℝ) = ∑' d : ℕ, (μ d : ℝ) * ((M / d ^ 2 : ℕ) : ℝ) := by
  have hset : (range (M + 1)).filter Squarefree = (Ioc 0 M).filter Squarefree := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor <;> rintro ⟨h, s⟩ <;> exact ⟨by have := s.ne_zero; omega, s⟩
  rw [tsum_eq_sum (s := Icc 1 M), hset]
  · rw [← Int.cast_natCast, count]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  intro d hd
  rcases d.eq_zero_or_pos with rfl | h
  · simp
  have : M < d := by rw [mem_Icc] at hd; omega
  simp [Nat.div_eq_of_lt (by nlinarith : M < d ^ 2)]

theorem quotient_bounds (n d : ℕ) (hd : 0 < d) :
    1 / (d : ℝ) ^ 2 - 1 / (n + 1) ≤ ((n / d ^ 2 : ℕ) : ℝ) / (n + 1) ∧
    ((n / d ^ 2 : ℕ) : ℝ) / (n + 1) ≤ 1 / (d : ℝ) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), sub_le_iff_le_add, ← add_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> norm_cast <;>
    linarith [Nat.div_mul_le_self n (d ^ 2), Nat.lt_div_mul_add (a := n) (pow_pos hd 2)]

theorem value : ∑' d : ℕ, (μ d : ℝ) * (1 / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h
  have hL : LSeries (fun n : ℕ => ((μ n : ℤ) : ℂ)) 2 =
      ((∑' d : ℕ, (μ d : ℝ) * (1 / (d : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    refine tsum_congr fun d => ?_
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    rw [LSeries.term_of_ne_zero hd.ne', Complex.cpow_ofNat]
    push_cast
    ring
  rw [hL] at h
  norm_cast at h
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

theorem limit :
    Tendsto (fun N : ℕ => (((range N).filter Squarefree).card : ℝ) / N) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  rw [← value, ← tendsto_add_atTop_iff_nat 1]
  simp only [count_range, ← tsum_div_const, mul_div_assoc, Nat.cast_add_one]
  apply tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2)
  · exact Real.summable_one_div_nat_pow.mpr one_lt_two
  · intro d
    apply Tendsto.const_mul
    rcases d.eq_zero_or_pos with rfl | h
    · simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds (fun n => (quotient_bounds n d h).1) fun n => (quotient_bounds n d h).2
  · filter_upwards with n d
    rcases d.eq_zero_or_pos with rfl | h
    · simp
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by exact_mod_cast abs_moebius_le_one : |(μ d : ℝ)| ≤ 1)).trans
      ((Real.norm_of_nonneg (by positivity)).trans_le (quotient_bounds n d h).2)

end OMA.P_oeis_a395412_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a395412_R1_H2_R1.H2 := by
  exact OMA.P_oeis_a395412_R1_H2_R1_H2.limit.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
