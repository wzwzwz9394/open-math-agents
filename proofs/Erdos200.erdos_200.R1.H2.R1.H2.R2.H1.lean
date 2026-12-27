import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic

/-
Proof of `Erdos200.erdos_200.R1.H2.R1.H2.R2.H1`:
Using the degree-6 integer polynomial `Q(x) = (x * (1 - x) * (2 * x - 1)) ^ 2`, which satisfies
`0 ≤ Q(x) ≤ 1 / 108` on `[0, 1]` and is strictly positive at `x = 1/4`, integrating `Q(x)^m` over
`[0, 1]` shows `108 ^ m ≤ Nat.lcmUpto (6 * m + 1)`.
Combining this with `Chebyshev.psi_eq_log_lcmUpto`, `Chebyshev.psi_sub_theta_le`, and
`Chebyshev.theta_eq_log_primorial` gives `2 ^ k ≤ primorial (k - 1)` for all sufficiently large
`k`, making the hypothesis `a + (k - 1) * (primorial (k - 1) * b) < 2 ^ k` vacuously false.
-/

open MeasureTheory Polynomial Finset Real
open scoped Chebyshev

namespace Erdos200R2H1Aux

private lemma sq_poly_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x * (1 - x) * (2 * x - 1)) ^ 2 ≤ 1 / 108 := by
  set t : ℝ := 2 * x - 1
  have ht : t ^ 2 ≤ 1 := by nlinarith
  have hfact : 4 - 27 * t ^ 2 * (1 - t ^ 2) ^ 2 = (3 * t ^ 2 - 1) ^ 2 * (4 - 3 * t ^ 2) := by ring
  have hnn : 0 ≤ (3 * t ^ 2 - 1) ^ 2 * (4 - 3 * t ^ 2) := by nlinarith [sq_nonneg (3 * t ^ 2 - 1)]
  have hx_eq : x * (1 - x) * (2 * x - 1) = t * (1 - t ^ 2) / 4 := by dsimp [t]; ring
  rw [hx_eq]
  nlinarith

private lemma lcmUpto_ge_pow (m : ℕ) : (108 : ℕ) ^ m ≤ Nat.lcmUpto (6 * m + 1) := by
  let P : ℤ[X] := (X * (1 - X) * (2 * X - 1)) ^ (2 * m)
  have hdeg : P.natDegree ≤ 6 * m := by
    have h1 : (X * (1 - X) * (2 * X - 1) : ℤ[X]).natDegree ≤ 3 := by compute_degree!
    calc P.natDegree ≤ (2 * m) * (X * (1 - X) * (2 * X - 1) : ℤ[X]).natDegree :=
          natDegree_pow_le
      _ ≤ (2 * m) * 3 := Nat.mul_le_mul_left _ h1
      _ = 6 * m := by ring
  let f : ℝ → ℝ := fun x => (x * (1 - x) * (2 * x - 1)) ^ (2 * m)
  have hf_eq (x : ℝ) : f x = ∑ j ∈ range (6 * m + 1), (P.coeff j : ℝ) * x ^ j := by
    have h1 : f x = (P.map (Int.castRingHom ℝ)).eval x := by simp [P, f]
    have hdeg' : (P.map (Int.castRingHom ℝ)).natDegree < 6 * m + 1 :=
      lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hdeg) (Nat.lt_succ_self _)
    rw [h1, Polynomial.eval_eq_sum_range' hdeg']
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.coeff_map]
  have hint_eq : ∫ x in (0 : ℝ)..1, f x =
      ∑ j ∈ range (6 * m + 1), (P.coeff j : ℝ) / (j + 1) := by
    rw [intervalIntegral.integral_congr (fun x _ => hf_eq x)]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    · intro j _
      exact ((continuous_pow j).const_mul _).intervalIntegrable _ _
  have hcont : Continuous f := by fun_prop
  have hpos : 0 < ∫ x in (0 : ℝ)..1, f x := by
    apply intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
    · intro x _
      dsimp [f]
      rw [pow_mul]
      positivity
    · refine ⟨1 / 4, by norm_num, ?_⟩
      dsimp [f]
      rw [pow_mul]
      have hne : (1 / 4 : ℝ) * (1 - 1 / 4) * (2 * (1 / 4) - 1) ≠ 0 := by norm_num
      exact pow_pos (sq_pos_of_ne_zero hne) m
  have hub : ∫ x in (0 : ℝ)..1, f x ≤ (1 / 108 : ℝ) ^ m := by
    calc ∫ x in (0 : ℝ)..1, f x
        ≤ ∫ _x in (0 : ℝ)..1, (1 / 108 : ℝ) ^ m := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hcont.intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
          dsimp [f]
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) (sq_poly_le x hx.1 hx.2) m
      _ = (1 / 108 : ℝ) ^ m := by simp
  set d : ℕ := Nat.lcmUpto (6 * m + 1)
  have hd_int : ∃ z : ℤ, (d : ℝ) * (∫ x in (0 : ℝ)..1, f x) = (z : ℝ) := by
    rw [hint_eq, Finset.mul_sum]
    have hterm (j : ℕ) (hj : j ∈ range (6 * m + 1)) :
        ∃ q : ℕ, d = (j + 1) * q := by
      have hmem : j + 1 ∈ Icc 1 (6 * m + 1) := by
        simp only [mem_range] at hj
        simp only [mem_Icc]
        omega
      exact Finset.dvd_lcm hmem
    choose q hq using hterm
    refine ⟨∑ j ∈ range (6 * m + 1), if hj : j ∈ range (6 * m + 1) then P.coeff j * (q j hj : ℤ) else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos hj]
    have hqj : (d : ℝ) = ((j : ℝ) + 1) * (q j hj : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) (hq j hj)
      push_cast at this
      exact this
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [hqj]
    field_simp
    push_cast
    ring
  obtain ⟨z, hz⟩ := hd_int
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (6 * m + 1)
  have hz_pos : 0 < z := by
    have : (0 : ℝ) < (z : ℝ) := by rw [← hz]; exact mul_pos hd_pos hpos
    exact_mod_cast this
  have hz_ge : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
  have hreal : (108 : ℝ) ^ m ≤ (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) * (1 / 108 : ℝ) ^ m := by
      calc (1 : ℝ) ≤ (z : ℝ) := hz_ge
        _ = (d : ℝ) * (∫ x in (0 : ℝ)..1, f x) := hz.symm
        _ ≤ (d : ℝ) * (1 / 108 : ℝ) ^ m := mul_le_mul_of_nonneg_left hub hd_pos.le
    rw [one_div, inv_pow] at h1
    have hpos108 : (0 : ℝ) < (108 : ℝ) ^ m := by positivity
    calc (108 : ℝ) ^ m = 1 * (108 : ℝ) ^ m := (one_mul _).symm
      _ ≤ ((d : ℝ) * ((108 : ℝ) ^ m)⁻¹) * (108 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h1 hpos108.le
      _ = (d : ℝ) := by field_simp
  exact_mod_cast hreal

private lemma two_pow_le_primorial_of_large {k : ℕ} (hk : 6 * 10 ^ 8 + 7 ≤ k) :
    2 ^ k ≤ primorial (k - 1) := by
  let m : ℕ := (k - 1 - 1) / 6
  have hm_ge : 10 ^ 8 ≤ m := by dsimp [m]; omega
  have hn_le : 6 * m + 1 ≤ k - 1 := by dsimp [m]; omega
  have hk_le : k ≤ 6 * m + 7 := by dsimp [m]; omega
  let n : ℕ := 6 * m + 1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpsi_lb : (m : ℝ) * Real.log 108 ≤ ψ (n : ℝ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast lcmUpto_ge_pow m)
  have hdiff : ψ (n : ℝ) - θ (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    Chebyshev.psi_sub_theta_le hn_ge1
  have htheta_lb : (m : ℝ) * Real.log 108 - 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ θ (n : ℝ) := by
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog108_sub : (11 / 27 : ℝ) ≤ Real.log 108 - 6 * Real.log 2 := by
    have h1 : Real.log 108 - 6 * Real.log 2 = Real.log (27 / 16) := by
      have : (6 : ℝ) * Real.log 2 = Real.log (2 ^ 6) := by rw [Real.log_pow]; norm_num
      rw [this, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h1]
    have h2 : Real.log (16 / 27) ≤ (16 / 27 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : Real.log (16 / 27) = -Real.log (27 / 16) := by
      rw [show (16 / 27 : ℝ) = (27 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  set y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (by linarith) _
  have hy4 : y ^ 4 = (n : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hsqrt_eq : Real.sqrt (n : ℝ) = y ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hlogn_le : Real.log (n : ℝ) ≤ 4 * y := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log y := by
      rw [← hy4, Real.log_pow]
      norm_num
    have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have herr_le : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 8 * y ^ 3 := by
    rw [hsqrt_eq]
    nlinarith [sq_nonneg y]
  have hy_ge : (140 : ℝ) ≤ y := by
    have h1 : (140 : ℝ) ^ 4 ≤ (n : ℝ) := by
      exact_mod_cast (show 140 ^ 4 ≤ n by dsimp [n]; omega)
    rw [← hy4] at h1
    by_contra hlt
    push Not at hlt
    have : y ^ 4 < (140 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hy_pos.le (by norm_num)
    linarith
  have hn_le_7m : (n : ℝ) ≤ 7 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 7 * m by dsimp [n]; omega)
  have hkey : (k : ℝ) * Real.log 2 ≤ θ (n : ℝ) := by
    have hk_bound : (k : ℝ) * Real.log 2 ≤ (6 * (m : ℝ) + 7) * Real.log 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hlog2_pos.le
      exact_mod_cast hk_le
    nlinarith [pow_nonneg hy_pos.le 3]
  have hprim_log : (k : ℝ) * Real.log 2 ≤ Real.log (primorial n : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial] at hkey
    simpa [Nat.floor_natCast] using hkey
  have hpow_le_n : 2 ^ k ≤ primorial n := by
    have hreal : (2 : ℝ) ^ k ≤ (primorial n : ℝ) := by
      rw [← Real.log_pow] at hprim_log
      exact (Real.log_le_log_iff (by positivity) (by exact_mod_cast primorial_pos n)).mp hprim_log
    exact_mod_cast hreal
  exact hpow_le_n.trans (primorial_mono hn_le)

end Erdos200R2H1Aux

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R2.H1 := by
  refine ⟨6 * 10 ^ 8 + 7, by omega, ?_⟩
  intro a b k hk _ hb _ hlt
  have hge : 2 ^ k ≤ primorial (k - 1) := Erdos200R2H1Aux.two_pow_le_primorial_of_large hk
  have hmul : primorial (k - 1) ≤ (k - 1) * (primorial (k - 1) * b) := by
    calc primorial (k - 1) = 1 * (primorial (k - 1) * 1) := by ring
      _ ≤ (k - 1) * (primorial (k - 1) * b) := by
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hb)
  omega
