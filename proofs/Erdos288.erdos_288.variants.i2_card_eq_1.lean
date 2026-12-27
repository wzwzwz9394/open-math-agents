import FormalConjectures.ErdosProblems.«288»

/-!
# Erdős 288 的单点区间情形

根据 Ao Yuan 和 Qikai Gao 的形式化证明改编，合并模块并适配 Lean 4.33.1。
https://github.com/AOZHIER/erdos-288-log-bounds/tree/e508a616b1cac39b558ec2a605777626738bb9f9/erdos288-singleton

闭区间求和参考同一仓库的 singleton-interval/SingletonInterval.lean。
先证明调和数间距下界，再利用素数整除性限制单点分母，最后将闭区间解单射到调和数解集。
-/

/-
MIT License

Copyright (c) 2026 Yuan Ao

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
/-
# Local identities for the singleton problem
数学论证见原仓库的 erdos288-singleton/paper.md。
-/

open scoped BigOperators
open Finset

namespace Erdos288.SingletonForm

/- ## Section 1: Harmonic Sums, Linear-Form Contradiction & Reduction A → B -/

/-- Rational harmonic number `H_n = ∑_{k=0}^{n-1} 1 / (k + 1)`. -/
def harmonicRat (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1)

lemma harmonicRat_zero : harmonicRat 0 = 0 := by simp [harmonicRat]

lemma harmonicRat_succ (n : ℕ) :
    harmonicRat (n + 1) = harmonicRat n + (1 : ℚ) / ((n : ℚ) + 1) := by
  simp [harmonicRat, Finset.sum_range_succ]

/-- `D = lcm(1..M)` clears the denominator of `H_x` for every `x ≤ M`. -/
theorem lcm_mul_harmonicRat_isInt {M x : ℕ} (hx : x ≤ M) :
    let D : ℕ := (Finset.Icc 1 M).lcm id
    ∃ dx : ℤ, (D : ℚ) * harmonicRat x = (dx : ℚ) := by
  intro D
  have hterm : ∀ k ∈ Finset.range x, ∃ t : ℤ, (D : ℚ) * ((1 : ℚ) / ((k : ℚ) + 1)) = (t : ℚ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hmem : k + 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdvd : k + 1 ∣ D := Finset.dvd_lcm hmem
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ), ?_⟩
    have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hD_cast : (D : ℚ) = ((k : ℚ) + 1) * (q : ℚ) := by
      have : (D : ℚ) = (((k + 1) * q : ℕ) : ℚ) := by exact_mod_cast hq
      push_cast at this
      exact this
    rw [hD_cast]
    field_simp [hk1_ne]
    push_cast
    rfl
  classical
  choose f hf using hterm
  refine ⟨∑ k ∈ (Finset.range x).attach, f k.1 k.2, ?_⟩
  unfold harmonicRat
  rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range x)]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => hf k.1 k.2)

/-- Main §1 linear-form contradiction (eqs. (2)–(3) → Theorem A for `x ≤ 3a` and `a ≥ 70`). -/
theorem linear_form_contradiction_small_x {a b x D G : ℕ} {Q m : ℤ} {P : ℚ} {I : ℝ}
    (ha : 70 ≤ a) (hab : 7 * a ≤ b) (hD : 0 < D) (hG : 0 < G)
    (hI_eq : I = (Q : ℝ) * (harmonicRat b : ℝ) - (P : ℝ))
    (hGQ : (G : ℤ) ∣ Q)
    (hGDP : ∃ dp : ℤ, (D : ℚ) * P = (G : ℚ) * (dp : ℚ))
    (hDx : ∃ dx : ℤ, (D : ℚ) * harmonicRat x = (dx : ℚ))
    (hI_lo : Real.exp (-(34 / 100 : ℝ) * (a : ℝ)) < I)
    (hI_hi : I < Real.exp (-(32 / 100 : ℝ) * (a : ℝ)))
    (hQ_hi : |(Q : ℝ)| < Real.exp ((655 / 100 : ℝ) * (a : ℝ)))
    (hG_lo : (270 / 100 : ℝ) * (a : ℝ) < Real.log (G : ℝ))
    (hD_hi : Real.log (D : ℝ) < (301 / 100 : ℝ) * (a : ℝ)) :
    Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) <
      |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)| := by
  by_contra hle
  push Not at hle
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have ha_real : (70 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  -- Express `J = (D / G) * (I - Q * (H_b - H_x - m))` as an integer
  obtain ⟨q0, hq0⟩ := hGQ
  obtain ⟨dp, hdp⟩ := hGDP
  obtain ⟨dx, hdx⟩ := hDx
  set J_int : ℤ := q0 * (dx + (D : ℤ) * m) - dp
  have hJ_eq : ((D : ℝ) / (G : ℝ)) *
      (I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ))) = (J_int : ℝ) := by
    have hq0_r : (Q : ℝ) = (G : ℝ) * (q0 : ℝ) := by exact_mod_cast hq0
    have hdp_r : (D : ℝ) * (P : ℝ) = (G : ℝ) * (dp : ℝ) := by exact_mod_cast hdp
    have hdx_r : (D : ℝ) * (harmonicRat x : ℝ) = (dx : ℝ) := by exact_mod_cast hdx
    have hJ_cast : (J_int : ℝ) = (q0 : ℝ) * ((dx : ℝ) + (D : ℝ) * (m : ℝ)) - (dp : ℝ) := by
      dsimp only [J_int]; push_cast; ring
    rw [hJ_cast, hI_eq]
    have hinner :
        ((Q : ℝ) * (harmonicRat b : ℝ) - (P : ℝ)) -
          (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) =
        (Q : ℝ) * ((harmonicRat x : ℝ) + (m : ℝ)) - (P : ℝ) := by ring
    rw [hinner]
    field_simp [hG_pos.ne']
    calc
      (D : ℝ) * ((Q : ℝ) * ((harmonicRat x : ℝ) + (m : ℝ)) - (P : ℝ))
          = (Q : ℝ) * ((D : ℝ) * (harmonicRat x : ℝ) + (D : ℝ) * (m : ℝ)) - (D : ℝ) * (P : ℝ) := by ring
      _ = ((G : ℝ) * (q0 : ℝ)) * ((dx : ℝ) + (D : ℝ) * (m : ℝ)) - (G : ℝ) * (dp : ℝ) := by
            rw [hq0_r, hdx_r, hdp_r]
      _ = (G : ℝ) * ((q0 : ℝ) * ((dx : ℝ) + (D : ℝ) * (m : ℝ)) - (dp : ℝ)) := by ring
  -- Bound `|Q * (H_b - H_x - m)| < exp(-0.38 a)`
  have hQerr :
      |(Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ))| <
        Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) := by
    have hb_ge : (7 : ℝ) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hexp_b : Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) ≤ Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdiff_le : |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)| ≤
        Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) := hle.trans hexp_b
    rw [abs_mul]
    calc
      |(Q : ℝ)| * |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)|
          < Real.exp ((655 / 100 : ℝ) * (a : ℝ)) * Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) := by
        have hpos : 0 < Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) := Real.exp_pos _
        calc
          |(Q : ℝ)| * |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)|
              ≤ |(Q : ℝ)| * Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
          _ < Real.exp ((655 / 100 : ℝ) * (a : ℝ)) * Real.exp (-(693 / 100 : ℝ) * (a : ℝ)) :=
            mul_lt_mul_of_pos_right hQ_hi hpos
      _ = Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hQerr_bounds := abs_lt.mp hQerr
  -- Strict positivity `0 < J_int`
  have hJ_pos : (0 : ℝ) < (J_int : ℝ) := by
    rw [← hJ_eq]
    have hdiff_pos : 0 < I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) := by
      have h34_gt_38 : Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) < Real.exp (-(34 / 100 : ℝ) * (a : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact mul_pos (div_pos hD_pos hG_pos) hdiff_pos
  -- Strict upper bound `J_int < 1`
  have hDG_lt : (D : ℝ) / (G : ℝ) < Real.exp ((31 / 100 : ℝ) * (a : ℝ)) := by
    have hlog : Real.log ((D : ℝ) / (G : ℝ)) < (31 / 100 : ℝ) * (a : ℝ) := by
      rw [Real.log_div hD_pos.ne' hG_pos.ne']
      linarith
    calc
      (D : ℝ) / (G : ℝ) = Real.exp (Real.log ((D : ℝ) / (G : ℝ))) :=
        (Real.exp_log (div_pos hD_pos hG_pos)).symm
      _ < Real.exp ((31 / 100 : ℝ) * (a : ℝ)) := Real.exp_lt_exp.mpr hlog
  have hJ_lt1 : (J_int : ℝ) < 1 := by
    rw [← hJ_eq]
    have hinner_lt :
        I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) <
          Real.exp (-(32 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) := by
      linarith
    have hinner_pos : 0 < I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)) := by
      have h34_gt_38 : Real.exp (-(38 / 100 : ℝ) * (a : ℝ)) < Real.exp (-(34 / 100 : ℝ) * (a : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hmul :
        ((D : ℝ) / (G : ℝ)) *
          (I - (Q : ℝ) * ((harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ))) <
        Real.exp ((31 / 100 : ℝ) * (a : ℝ)) *
          (Real.exp (-(32 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(38 / 100 : ℝ) * (a : ℝ))) :=
      mul_lt_mul'' hDG_lt hinner_lt (div_pos hD_pos hG_pos).le hinner_pos.le
    have hexp_sum :
        Real.exp ((31 / 100 : ℝ) * (a : ℝ)) *
          (Real.exp (-(32 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(38 / 100 : ℝ) * (a : ℝ))) =
        Real.exp (-(1 / 100 : ℝ) * (a : ℝ)) + Real.exp (-(7 / 100 : ℝ) * (a : ℝ)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    have he1 : Real.exp (-(1 / 100 : ℝ) * (a : ℝ)) ≤ Real.exp (-(7 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-(7 / 100 : ℝ) * (a : ℝ)) ≤ Real.exp (-(49 / 10 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    -- `exp (7/10) > 1 + 7/10 + (7/10)^2/2 = 1.945 > 19/10`, and `exp (49/10) > 1 + 49/10 > 5`
    have h19 : (19 / 10 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h5 : (5 : ℝ) < Real.exp (49 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 49 / 10 by norm_num) 2
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have he1_val : Real.exp (-(7 / 10 : ℝ)) < 10 / 19 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have he2_val : Real.exp (-(49 / 10 : ℝ)) < 1 / 5 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have h1 : (1 : ℤ) ≤ J_int := Int.lt_iff_add_one_le.mp (by exact_mod_cast hJ_pos)
  have h2 : J_int < 1 := by exact_mod_cast hJ_lt1
  omega

/-- Upper integral comparison (§1): for `1 ≤ x ≤ b`, `H_b - H_x ≤ log (b / x)`. -/
theorem harmonicReal_diff_le_log {x b : ℕ} (hx : 1 ≤ x) (hxb : x ≤ b) :
    (harmonicRat b : ℝ) - (harmonicRat x : ℝ) ≤ Real.log ((b : ℝ) / (x : ℝ)) := by
  induction b, hxb using Nat.le_induction with
  | base =>
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    rw [div_self hx_pos.ne', Real.log_one, sub_self]
  | succ k hxk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hstep : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hinv := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hneg : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = -Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_div hk1_pos.ne' hk_pos.ne']; ring
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    have htel :
        Real.log ((((k + 1 : ℕ) : ℝ)) / (x : ℝ)) =
          Real.log ((k : ℝ) / (x : ℝ)) + Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hmul : (((k + 1 : ℕ) : ℝ)) / (x : ℝ) =
          ((k : ℝ) / (x : ℝ)) * (((k : ℝ) + 1) / (k : ℝ)) := by
        push_cast; field_simp [hk_pos.ne', hx_pos.ne']
      rw [hmul, Real.log_mul (div_pos hk_pos hx_pos).ne' (div_pos hk1_pos hk_pos).ne']
    have hh : (harmonicRat (k + 1) : ℝ) - (harmonicRat x : ℝ) =
        ((harmonicRat k : ℝ) - (harmonicRat x : ℝ)) + (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [harmonicRat_succ]; push_cast; ring
    rw [htel, hh]
    linarith

/-- Large-`x` case of Theorem A (§1, line 50): for `a ≥ 10`, `3a < x < b ≤ 7a + 6`,
    we have `1 / b ≤ H_b - H_x < 9 / 10`, hence `|H_b - H_x - m| > exp(-0.99 b)` for all `m : ℤ`. -/
theorem large_x_distance_bound {a x b : ℕ} (ha : 10 ≤ a) (hax : 3 * a < x)
    (hxb : x < b) (hb : b ≤ 7 * a + 6) :
    (1 : ℝ) / (b : ℝ) ≤ (harmonicRat b : ℝ) - (harmonicRat x : ℝ) ∧
    (harmonicRat b : ℝ) - (harmonicRat x : ℝ) < (9 / 10 : ℝ) ∧
    ∀ m : ℤ, Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) <
      |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ)| := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlo : (1 : ℝ) / (b : ℝ) ≤ (harmonicRat b : ℝ) - (harmonicRat x : ℝ) := by
    have hsplit : (harmonicRat b : ℝ) - (harmonicRat x : ℝ) =
        ∑ k ∈ Finset.Ico x b, (1 : ℝ) / ((k : ℝ) + 1) := by
      unfold harmonicRat
      push_cast
      have h := Finset.sum_range_add_sum_Ico (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
        (le_of_lt hxb)
      linarith
    rw [hsplit]
    have hmem : b - 1 ∈ Finset.Ico x b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h1 := Finset.single_le_sum (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
      (fun _ _ => by positivity) hmem
    have hb1 : (((b - 1 : ℕ) : ℝ) + 1) = (b : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ b)
    rwa [hb1] at h1
  have hhi : (harmonicRat b : ℝ) - (harmonicRat x : ℝ) < (9 / 10 : ℝ) := by
    have hlog := harmonicReal_diff_le_log (by omega) (le_of_lt hxb)
    have hratio : (b : ℝ) / (x : ℝ) ≤ (76 / 31 : ℝ) := by
      rw [div_le_iff₀ hx_pos]
      have ha_r : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hx_r : (3 : ℝ) * (a : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (show 3 * a + 1 ≤ x by omega)
      have hb_r : (b : ℝ) ≤ (7 : ℝ) * (a : ℝ) + 6 := by exact_mod_cast hb
      nlinarith
    have hexp9 : (76 / 31 : ℝ) < Real.exp (9 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hlog_lt : Real.log ((b : ℝ) / (x : ℝ)) < (9 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (div_pos hb_pos hx_pos)]
      exact lt_of_le_of_lt hratio hexp9
    exact lt_of_le_of_lt hlog hlog_lt
  refine ⟨hlo, hhi, fun m => ?_⟩
  have hb_ge32 : (32 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 32 ≤ b by omega)
  have hexp_lt_inv : Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) < (1 : ℝ) / (b : ℝ) := by
    have hgt : (b : ℝ) < Real.exp ((99 / 100 : ℝ) * (b : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (99 / 100 : ℝ) * (b : ℝ) by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith
    rw [show -(99 / 100 : ℝ) * (b : ℝ) = -((99 / 100 : ℝ) * (b : ℝ)) by ring,
      Real.exp_neg, one_div]
    exact inv_strictAnti₀ hb_pos hgt
  have hexp_lt_tenth : Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) < (1 / 10 : ℝ) := by
    calc
      Real.exp (-(99 / 100 : ℝ) * (b : ℝ)) < (1 : ℝ) / (b : ℝ) := hexp_lt_inv
      _ < (1 / 10 : ℝ) := by rw [div_lt_iff₀ hb_pos]; linarith
  by_cases hm0 : m ≤ 0
  · have hm_r : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / (b : ℝ) := by positivity
    have hnonneg : 0 ≤ (harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hneg : (harmonicRat b : ℝ) - (harmonicRat x : ℝ) - (m : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith

/-- Floor quotient separation (§1, line 52): for `x ≤ 3 * (b / 7)` and `0 < p ≤ b`, `x / p < b / p`. -/
theorem floor_div_lt_of_small_x {b x p : ℕ} (hx : x ≤ 3 * (b / 7)) (hp : 0 < p) (hpb : p ≤ b) :
    x / p < b / p := by
  by_cases hhalf : b < 2 * p
  · have hbp : b / p = 1 := by
      have h1 : 1 ≤ b / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have h2 : b / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      omega
    have hxp : x / p = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hkp : b - p < (b / p) * p := by
      have hmod := Nat.div_add_mod b p
      have hlt := Nat.mod_lt b hp
      rw [mul_comm] at hmod
      omega
    have hxp : x < (b / p) * p := by omega
    exact (Nat.div_lt_iff_lt_mul hp).mpr hxp

/-- Exact reduced denominator of `H_b - H_x` in Corollary B (§1, line 58):
    if `H_b - H_x + 1 / c = m` with `c ≥ 1`, then `(H_b - H_x).den = c`. -/
theorem singleton_reduced_denom_eq_c {q : ℚ} {c : ℕ} {m : ℤ} (hc : 1 ≤ c)
    (heq : q + (1 : ℚ) / (c : ℚ) = (m : ℚ)) :
    q.den = c := by
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : q = ((m * (c : ℤ) - 1 : ℤ) : ℚ) / (c : ℚ) := by
    have h1 : q = (m : ℚ) - (1 : ℚ) / (c : ℚ) := by linarith
    rw [h1]
    push_cast
    field_simp [hc_ne]
  have hcop : Nat.Coprime (m * (c : ℤ) - 1).natAbs c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ m * (c : ℤ) - 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdvd2 : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ (c : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hdvd_mc : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ m * (c : ℤ) :=
      dvd_mul_of_dvd_right hdvd2 m
    have hdvd_one : (Nat.gcd (m * (c : ℤ) - 1).natAbs c : ℤ) ∣ 1 := by
      have hsub := dvd_sub hdvd_mc hdvd1
      rwa [show m * (c : ℤ) - (m * (c : ℤ) - 1) = 1 by ring] at hsub
    have hnat : Nat.gcd (m * (c : ℤ) - 1).natAbs c ∣ 1 := Int.ofNat_dvd.mp hdvd_one
    exact Nat.eq_one_of_dvd_one hnat
  -- Direct check via `q.num * c = (m*c - 1) * q.den` and coprimality
  have hcross : q.num * (c : ℤ) = (m * (c : ℤ) - 1) * (q.den : ℤ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = ((m * (c : ℤ) - 1 : ℤ) : ℚ) / (c : ℚ) := by
      rw [Rat.num_div_den, hq]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_mul : (q.num : ℚ) * (c : ℚ) = ((m * (c : ℤ) - 1 : ℤ) : ℚ) * (q.den : ℚ) := by
      field_simp [hden_ne, hc_ne] at hq_eq
      linarith
    exact_mod_cast hq_mul
  have hdvd_c : q.den ∣ c := by
    have h1 : (q.den : ℤ) ∣ q.num * (c : ℤ) := ⟨m * (c : ℤ) - 1, by linarith⟩
    have h2 : q.den ∣ q.num.natAbs * c := by
      have := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_left h2
  have hc_dvd : c ∣ q.den := by
    have h1 : (c : ℤ) ∣ (m * (c : ℤ) - 1) * (q.den : ℤ) := ⟨q.num, by linarith⟩
    have h2 : c ∣ (m * (c : ℤ) - 1).natAbs * q.den := by
      have := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h2
  exact Nat.dvd_antisymm hdvd_c hc_dvd

/-- Exact `p`-multiple splitting of `p * H_n` when `n < p²` (§1 line 55 & §3.2 line 166):
    `p * H_n = H_{n / p} + p * ∑_{1 ≤ t ≤ n, p ∤ t} 1 / t`, and the remainder sum has
    denominator coprime to `p`. -/
theorem prime_mul_harmonicRat_split {p n : ℕ} (hp : Nat.Prime p) :
    (p : ℚ) * harmonicRat n =
      harmonicRat (n / p) +
        (p : ℚ) * ∑ t ∈ (Finset.Icc 1 n).filter (fun t => ¬ p ∣ t), (1 : ℚ) / (t : ℚ) := by
  have h1 : harmonicRat n = ∑ t ∈ Finset.Icc 1 n, (1 : ℚ) / (t : ℚ) := by
    unfold harmonicRat
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; omega
    · intro t ht; rw [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; push_cast; rfl
  have h2 : harmonicRat (n / p) = ∑ r ∈ Finset.Icc 1 (n / p), (1 : ℚ) / (r : ℚ) := by
    unfold harmonicRat
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; push_cast; rfl
  rw [h1, h2]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun t => p ∣ t)
    (fun t => (1 : ℚ) / (t : ℚ))).symm
  rw [hpart, mul_add]
  congr 1
  rw [Finset.mul_sum]
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine (Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_).symm
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right p r⟩
    have hle : r * p ≤ n := (Nat.le_div_iff_mul_le hp_pos).mp hr.2
    linarith
  · intro r1 _ r2 _ heq
    exact Nat.eq_of_mul_eq_mul_left hp_pos heq
  · intro t ht
    obtain ⟨ht_icc, r, rfl⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_Icc] at ht_icc
    refine ⟨r, Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hp_ne, hr_ne]

/-- Large-`x` impossibility in Corollary B (§1, line 60): if `0 < H_b - H_x < 9/10`,
    `H_b - H_x + 1/c = m`, `c ≥ 1`, and there is a prime `p` with `x < p ≤ b < 2 * p` and
    `10 ≤ p`, then contradiction! -/
theorem corollaryB_large_x_impossible {x b c p : ℕ} {m : ℤ}
    (hc : 1 ≤ c) (hp : Nat.Prime p) (hp10 : 10 ≤ p)
    (hxp : x < p) (hpb : p ≤ b) (hb2p : b < 2 * p)
    (hpos : (0 : ℚ) < harmonicRat b - harmonicRat x)
    (hhi : harmonicRat b - harmonicRat x < (9 / 10 : ℚ))
    (heq : harmonicRat b - harmonicRat x + (1 : ℚ) / (c : ℚ) = (m : ℚ)) : False := by
  -- First deduce `m = 1` and `c < 10`, hence `p ∤ c`
  have hc_lt10 : c < 10 := by
    by_cases hc1 : c = 1
    · subst hc1
      have h1 : harmonicRat b - harmonicRat x = ((m - 1 : ℤ) : ℚ) := by push_cast; linarith
      have hgt : (0 : ℤ) < m - 1 := by exact_mod_cast (h1 ▸ hpos)
      have hlt : (m - 1 : ℤ) < 1 := by
        have : ((m - 1 : ℤ) : ℚ) < (1 : ℚ) := lt_trans (h1 ▸ hhi) (by norm_num)
        exact_mod_cast this
      omega
    · have hc2 : (2 : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show 2 ≤ c by omega)
      have hinv_le : (1 : ℚ) / (c : ℚ) ≤ (1 / 2 : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hm_gt : (0 : ℤ) < m := by
        have : (0 : ℚ) < (m : ℚ) := by linarith [show (0 : ℚ) < (1 : ℚ) / (c : ℚ) by positivity]
        exact_mod_cast this
      have hm_lt : m < 2 := by
        have : (m : ℚ) < (2 : ℚ) := by linarith
        exact_mod_cast this
      have hm1 : m = 1 := by omega
      subst hm1
      have hinv_gt : (1 / 10 : ℚ) < (1 : ℚ) / (c : ℚ) := by push_cast at heq; linarith
      have hc_r : (c : ℚ) < 10 := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hinv_gt
        linarith
      exact_mod_cast hc_r
  -- Now `p` divides `c = (H_b - H_x).den` because `p` appears uniquely in `(x, b]`
  have hp_dvd_c : p ∣ c := by
    have hden_c : (harmonicRat b - harmonicRat x).den = c :=
      singleton_reduced_denom_eq_c hc heq
    have hb_lt_p2 : b < p ^ 2 := by nlinarith
    have hx_lt_p2 : x < p ^ 2 := lt_trans (lt_of_lt_of_le hxp hpb) hb_lt_p2
    have hbp : b / p = 1 := by
      have h1 : 1 ≤ b / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 : b / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hxp0 : x / p = 0 := Nat.div_eq_of_lt hxp
    have hsp_b := prime_mul_harmonicRat_split (n := b) hp
    have hsp_x := prime_mul_harmonicRat_split (n := x) hp
    rw [hbp] at hsp_b
    rw [hxp0] at hsp_x
    set S_b := ∑ t ∈ (Finset.Icc 1 b).filter (fun t => ¬ p ∣ t), (1 : ℚ) / (t : ℚ)
    set S_x := ∑ t ∈ (Finset.Icc 1 x).filter (fun t => ¬ p ∣ t), (1 : ℚ) / (t : ℚ)
    have hdiff_p : (p : ℚ) * (harmonicRat b - harmonicRat x) = 1 + (p : ℚ) * (S_b - S_x) := by
      have hH1 : harmonicRat 1 = 1 := by simp [harmonicRat]
      have hH0 : harmonicRat 0 = 0 := harmonicRat_zero
      rw [hH1] at hsp_b
      rw [hH0] at hsp_x
      linarith
    -- Every term in `S_b` and `S_x` has denominator coprime to `p`
    have hndvd_sum : ∀ s : Finset ℕ, (∀ t ∈ s, ¬ p ∣ t) →
        ¬ p ∣ (∑ t ∈ s, (1 : ℚ) / (t : ℚ)).den := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp [hp.not_dvd_one]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        intro hdvd
        have hmul := dvd_trans hdvd (Rat.add_den_dvd _ _)
        rcases hp.dvd_mul.mp hmul with h1 | h2
        · have hden_a : ((1 : ℚ) / (a : ℚ)).den ∣ a := by
            have hq : (1 : ℚ) / (a : ℚ) = Rat.divInt 1 a := by rw [Rat.divInt_eq_div]; rfl
            rw [hq]
            exact Int.ofNat_dvd.mp (Rat.den_dvd 1 a)
          exact hs a (Finset.mem_insert_self a s') (dvd_trans h1 hden_a)
        · exact ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) h2
    have hSb_ndvd : ¬ p ∣ S_b.den := hndvd_sum _ (fun t ht => (Finset.mem_filter.mp ht).2)
    have hSx_ndvd : ¬ p ∣ S_x.den := hndvd_sum _ (fun t ht => (Finset.mem_filter.mp ht).2)
    have hS_ndvd : ¬ p ∣ (S_b - S_x).den := by
      intro hdvd
      have hmul := dvd_trans hdvd (Rat.sub_den_dvd S_b S_x)
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · exact hSb_ndvd h1
      · exact hSx_ndvd h2
    -- From `p * (num / c) = 1 + p * (S.num / S.den)`, cross-multiply to get `p ∣ c * S.den`
    set q := harmonicRat b - harmonicRat x
    set S := S_b - S_x
    have hcross : (p : ℤ) * q.num * (S.den : ℤ) =
        (c : ℤ) * (S.den : ℤ) + (p : ℤ) * S.num * (c : ℤ) := by
      have hq_rat : q = (q.num : ℚ) / (c : ℚ) := by rw [← hden_c, Rat.num_div_den]
      have hS_rat : S = (S.num : ℚ) / (S.den : ℚ) := (Rat.num_div_den S).symm
      have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hSden_ne : (S.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.den_nz
      have hrat : (p : ℚ) * ((q.num : ℚ) / (c : ℚ)) =
          1 + (p : ℚ) * ((S.num : ℚ) / (S.den : ℚ)) := by
        rw [← hq_rat, ← hS_rat]; exact hdiff_p
      have hmul : (p : ℚ) * (q.num : ℚ) * (S.den : ℚ) =
          (c : ℚ) * (S.den : ℚ) + (p : ℚ) * (S.num : ℚ) * (c : ℚ) := by
        field_simp [hc_ne, hSden_ne] at hrat
        linarith
      exact_mod_cast hmul
    have hp_dvd_prod : p ∣ c * S.den := by
      have hz : (p : ℤ) ∣ ((c * S.den : ℕ) : ℤ) := by
        refine ⟨q.num * (S.den : ℤ) - S.num * (c : ℤ), ?_⟩
        push_cast
        linarith
      exact Int.ofNat_dvd.mp hz
    rcases hp.dvd_mul.mp hp_dvd_prod with h1 | h2
    · exact h1
    · exact False.elim (hS_ndvd h2)
  have hle : p ≤ c := Nat.le_of_dvd (by omega) hp_dvd_c
  omega


/- ## Section 2: Generalized Binomial Coefficients, Residues & Vandermonde Clearing -/

/-- Exact integer generalized binomial coefficient `C(n, k)` for any `n : ℤ` and `k : ℕ`. -/
def zChoose (n : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ n then (Nat.choose n.toNat k : ℤ)
  else (-1 : ℤ) ^ k * (Nat.choose (k + (-n).toNat - 1) k : ℤ)

@[simp] lemma zChoose_zero_right (n : ℤ) : zChoose n 0 = 1 := by
  unfold zChoose
  split_ifs <;> simp

lemma zChoose_natCast (n k : ℕ) : zChoose (n : ℤ) k = (Nat.choose n k : ℤ) := by
  simp [zChoose]

lemma zChoose_neg_succ (n k : ℕ) :
    zChoose (-(n : ℤ) - 1) k = (-1 : ℤ) ^ k * (Nat.choose (n + k) k : ℤ) := by
  unfold zChoose
  have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
  simp only [hlt, ite_false]
  have hto : ((-( -(n : ℤ) - 1)).toNat) = n + 1 := by omega
  rw [hto, show k + (n + 1) - 1 = n + k by omega]

lemma zChoose_eq_zero_of_nat_lt {n k : ℕ} (h : n < k) : zChoose (n : ℤ) k = 0 := by
  rw [zChoose_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- Universal Pascal identity for `zChoose` over all `n : ℤ` and `k : ℕ`. -/
theorem zChoose_pascal (n : ℤ) (k : ℕ) :
    zChoose (n + 1) (k + 1) = zChoose n (k + 1) + zChoose n k := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zChoose_natCast, zChoose_natCast, zChoose_natCast, Nat.choose_succ_succ]
    push_cast; ring
  | negSucc m =>
    cases m with
    | zero =>
      -- `n = -1`, `n + 1 = 0`
      have h0 : Int.negSucc 0 + 1 = (0 : ℕ) := by omega
      have hn : Int.negSucc 0 = -(0 : ℕ) - 1 := by omega
      rw [h0, zChoose_natCast, Nat.choose_zero_succ, Nat.cast_zero, hn,
        zChoose_neg_succ, zChoose_neg_succ]
      simp [pow_succ]
    | succ m' =>
      have h1 : Int.negSucc (m' + 1) + 1 = -(m' : ℤ) - 1 := by omega
      have h2 : Int.negSucc (m' + 1) = -((m' + 1 : ℕ) : ℤ) - 1 := by omega
      rw [h1, h2, zChoose_neg_succ, zChoose_neg_succ, zChoose_neg_succ]
      have hpas : Nat.choose (m' + 1 + (k + 1)) (k + 1) =
          Nat.choose (m' + (k + 1)) (k + 1) + Nat.choose (m' + 1 + k) k := by
        rw [show m' + 1 + (k + 1) = (m' + (k + 1)) + 1 by omega,
          show m' + 1 + k = m' + (k + 1) by omega]
        exact (Nat.choose_succ_succ (m' + (k + 1)) k).trans (add_comm _ _)
      rw [hpas]
      push_cast
      rw [pow_succ]
      ring

/-- Universal Vandermonde convolution for `zChoose` over all `M : ℤ` and `a k : ℕ`. -/
theorem zChoose_vandermonde (M : ℤ) (a : ℕ) :
    ∀ k : ℕ, zChoose (M + (a : ℤ)) k =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose a r : ℤ) * zChoose M (k - r) := by
  induction a with
  | zero =>
    intro k
    rw [Nat.cast_zero, add_zero, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      cases r with
      | zero => exact absurd rfl hr0
      | succ r' => simp [Nat.choose_zero_succ]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
  | succ a ih =>
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      rw [show M + ((a + 1 : ℕ) : ℤ) = (M + (a : ℤ)) + 1 by push_cast; ring,
        zChoose_pascal, ih (k' + 1), ih k']
      rw [Finset.sum_range_succ' _ (k' + 1)]
      have hshift :
          (∑ r ∈ Finset.range (k' + 1), (Nat.choose a (r + 1) : ℤ) * zChoose M (k' - r)) +
          (∑ r ∈ Finset.range (k' + 1), (Nat.choose a r : ℤ) * zChoose M (k' - r)) =
          ∑ r ∈ Finset.range (k' + 1),
            (Nat.choose (a + 1) (r + 1) : ℤ) * zChoose M (k' - r) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      have hfinal :
          ∑ r ∈ Finset.range (k' + 2), (Nat.choose (a + 1) r : ℤ) * zChoose M (k' + 1 - r) =
            (∑ r ∈ Finset.range (k' + 1),
              (Nat.choose (a + 1) (r + 1) : ℤ) * zChoose M (k' - r)) +
            (Nat.choose (a + 1) 0 : ℤ) * zChoose M (k' + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.add_sub_add_right]
      rw [hfinal]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.add_sub_add_right] at hshift ⊢
      linarith

/-- Universal polynomial identity `k! * zChoose n k = ∏_{t=0}^{k-1} (n - t)` for all `n : ℤ`. -/
theorem zChoose_mul_factorial (n : ℤ) (k : ℕ) :
    (k.factorial : ℤ) * zChoose n k = ∏ t ∈ Finset.range k, (n - (t : ℤ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hprod_split :
        ∏ t ∈ Finset.range (k + 1), (n - (t : ℤ)) =
          n * ∏ t ∈ Finset.range k, ((n - 1) - (t : ℤ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun t _ => by ring)
    rw [hprod_split, ← ih (n - 1)]
    have hstep : ((k + 1 : ℕ) : ℤ) * zChoose n (k + 1) = n * zChoose (n - 1) k := by
      cases n with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast]
        cases m with
        | zero =>
          simp only [Nat.cast_zero, zero_mul]
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zChoose_natCast,
            Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
        | succ m' =>
          rw [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by push_cast; ring,
            zChoose_natCast, zChoose_natCast]
          have h := Nat.add_one_mul_choose_eq m' k
          have h' : ((k + 1 : ℕ) : ℤ) * (Nat.choose (m' + 1) (k + 1) : ℤ) =
              ((m' + 1 : ℕ) : ℤ) * (Nat.choose m' k : ℤ) := by
            have hnat : (k + 1) * Nat.choose (m' + 1) (k + 1) = (m' + 1) * Nat.choose m' k := by
              rw [mul_comm]; exact h.symm
            exact_mod_cast hnat
          exact h'
      | negSucc m =>
        have h1 : Int.negSucc m = -(m : ℤ) - 1 := by omega
        have h2 : Int.negSucc m - 1 = -((m + 1 : ℕ) : ℤ) - 1 := by omega
        rw [h2, h1, zChoose_neg_succ, zChoose_neg_succ]
        have hident : (k + 1) * Nat.choose (m + (k + 1)) (k + 1) =
            (m + 1) * Nat.choose (m + 1 + k) k := by
          have h2 := Nat.choose_succ_right_eq (m + 1 + k) k
          have hsub : m + 1 + k - k = m + 1 := by omega
          have hadd : m + (k + 1) = m + 1 + k := by omega
          rw [hsub] at h2
          rw [hadd]
          linarith
        have hcast : ((k + 1 : ℕ) : ℤ) * (Nat.choose (m + (k + 1)) (k + 1) : ℤ) =
            ((m + 1 : ℕ) : ℤ) * (Nat.choose (m + 1 + k) k : ℤ) := by exact_mod_cast hident
        push_cast at hcast ⊢
        rw [pow_succ]
        linear_combination ((-1 : ℤ) ^ k * (-1)) * hcast
    rw [Nat.factorial_succ]
    push_cast
    calc
      ((k + 1 : ℤ) * (k.factorial : ℤ)) * zChoose n (k + 1)
          = (k.factorial : ℤ) * (((k + 1 : ℕ) : ℤ) * zChoose n (k + 1)) := by push_cast; ring
      _ = (k.factorial : ℤ) * (n * zChoose (n - 1) k) := by rw [hstep]
      _ = n * ((k.factorial : ℤ) * zChoose (n - 1) k) := by ring

/-- Exact residue coefficient `C_i` of the rational function `R(z)` (§2, eq. (88)). -/
def residueCoeff (b i : ℕ) : ℤ :=
  let a := b / 7
  let g := b - 6 * a - 1
  (-1 : ℤ) ^ (i + a) * (Nat.choose b i : ℤ) * (Nat.choose (i + a) a : ℤ) *
    zChoose ((b : ℤ) - 3 * (a : ℤ) - 1 - (i : ℤ)) g

/-- Middle-pole cancellation (§2, line 91): `C_i = 0` for all `3a + 1 ≤ i ≤ b - 3a - 1`. -/
theorem residueCoeff_middle_zero {b i : ℕ}
    (hlo : 3 * (b / 7) + 1 ≤ i) (hhi : i ≤ b - 3 * (b / 7) - 1) :
    residueCoeff b i = 0 := by
  unfold residueCoeff
  dsimp only
  set a := b / 7
  set g := b - 6 * a - 1
  have hnonneg : ((b : ℤ) - 3 * (a : ℤ) - 1 - (i : ℤ)) = ((b - 3 * a - 1 - i : ℕ) : ℤ) := by
    omega
  rw [hnonneg, zChoose_eq_zero_of_nat_lt (by omega : b - 3 * a - 1 - i < g), mul_zero]

/-- Exact Vandermonde harmonic clearing identity (§2, eqs. (104–105)):
    for ALL `j ≤ b`, `C(b, j) * (H_b - H_{b-j}) = ∑_{l=1}^j ((-1)^{l-1} / l) * C(b, j - l)`. -/
theorem vandermonde_harmonic_clearing :
    ∀ b j : ℕ, j ≤ b →
      (Nat.choose b j : ℚ) * (harmonicRat b - harmonicRat (b - j)) =
        ∑ l ∈ Finset.Icc 1 j,
          ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j - l) : ℚ) := by
  intro b
  induction b with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ b ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j' =>
      by_cases hjb : j' + 1 ≤ b
      · -- Interior step `j = j' + 1 ≤ b`: both sides satisfy Pascal `F(b+1, j) = F(b, j) + F(b, j-1)`
        have ih1 := ih (j' + 1) hjb
        have ih2 := ih j' (by omega)
        have hLHS :
            (Nat.choose (b + 1) (j' + 1) : ℚ) * (harmonicRat (b + 1) - harmonicRat (b - j')) =
              (Nat.choose b (j' + 1) : ℚ) * (harmonicRat b - harmonicRat (b - (j' + 1))) +
              (Nat.choose b j' : ℚ) * (harmonicRat b - harmonicRat (b - j')) := by
          have hb_sub : b - j' = (b - (j' + 1)) + 1 := by omega
          have hH_sub : harmonicRat (b - j') =
              harmonicRat (b - (j' + 1)) + (1 : ℚ) / (((b - (j' + 1) : ℕ) : ℚ) + 1) := by
            rw [hb_sub, harmonicRat_succ]
          have hbin_eq :
              (Nat.choose (b + 1) (j' + 1) : ℚ) / ((b : ℚ) + 1) =
                (Nat.choose b (j' + 1) : ℚ) / (((b - (j' + 1) : ℕ) : ℚ) + 1) := by
            have hnat : Nat.choose (b + 1) (j' + 1) * (b - (j' + 1) + 1) =
                Nat.choose b (j' + 1) * (b + 1) := by
              have h1 := Nat.choose_mul_factorial_mul_factorial (show j' + 1 ≤ b + 1 by omega)
              have h2 := Nat.choose_mul_factorial_mul_factorial hjb
              have hsub1 : b + 1 - (j' + 1) = b - (j' + 1) + 1 := by omega
              rw [hsub1, Nat.factorial_succ (b - (j' + 1)), Nat.factorial_succ b] at h1
              have hfac_pos : 0 < (j' + 1).factorial * (b - (j' + 1)).factorial :=
                Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
              have hmul :
                  (Nat.choose (b + 1) (j' + 1) * (b - (j' + 1) + 1)) *
                    ((j' + 1).factorial * (b - (j' + 1)).factorial) =
                  (Nat.choose b (j' + 1) * (b + 1)) *
                    ((j' + 1).factorial * (b - (j' + 1)).factorial) := by
                calc
                  (Nat.choose (b + 1) (j' + 1) * (b - (j' + 1) + 1)) *
                      ((j' + 1).factorial * (b - (j' + 1)).factorial)
                      = Nat.choose (b + 1) (j' + 1) * (j' + 1).factorial *
                          ((b - (j' + 1) + 1) * (b - (j' + 1)).factorial) := by ring
                  _ = (b + 1) * b.factorial := h1
                  _ = (b + 1) * (Nat.choose b (j' + 1) * (j' + 1).factorial *
                          (b - (j' + 1)).factorial) := by rw [← h2]
                  _ = (Nat.choose b (j' + 1) * (b + 1)) *
                          ((j' + 1).factorial * (b - (j' + 1)).factorial) := by ring
              exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
            have hq : (Nat.choose (b + 1) (j' + 1) : ℚ) * (((b - (j' + 1) : ℕ) : ℚ) + 1) =
                (Nat.choose b (j' + 1) : ℚ) * ((b : ℚ) + 1) := by exact_mod_cast hnat
            have hne1 : ((b : ℚ) + 1) ≠ 0 := by positivity
            have hne2 : (((b - (j' + 1) : ℕ) : ℚ) + 1) ≠ 0 := by positivity
            rw [div_eq_div_iff hne1 hne2]
            exact hq
          rw [harmonicRat_succ b, hH_sub, Nat.choose_succ_succ]
          push_cast
          have heq1 : (Nat.choose (b + 1) (j' + 1) : ℚ) =
              (Nat.choose b j' : ℚ) + (Nat.choose b (j' + 1) : ℚ) := by
            rw [Nat.choose_succ_succ]; push_cast; rfl
          rw [heq1] at hbin_eq
          have hne1 : ((b : ℚ) + 1) ≠ 0 := by positivity
          have hne2 : (((b - (j' + 1) : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have h1 : ((Nat.choose b j' : ℚ) + (Nat.choose b (j' + 1) : ℚ)) *
              ((1 : ℚ) / ((b : ℚ) + 1)) =
              (Nat.choose b (j' + 1) : ℚ) * ((1 : ℚ) / (((b - (j' + 1) : ℕ) : ℚ) + 1)) := by
            simpa [mul_one_div, div_eq_mul_inv] using hbin_eq
          linarith
        have hRHS :
            ∑ l ∈ Finset.Icc 1 (j' + 1),
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) (j' + 1 - l) : ℚ) =
            (∑ l ∈ Finset.Icc 1 (j' + 1),
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' + 1 - l) : ℚ)) +
            (∑ l ∈ Finset.Icc 1 j',
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' - l) : ℚ)) := by
          have hsplit : Finset.Icc 1 (j' + 1) = insert (j' + 1) (Finset.Icc 1 j') := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
          have hrest :
              ∑ l ∈ Finset.Icc 1 j',
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) (j' + 1 - l) : ℚ) =
              (∑ l ∈ Finset.Icc 1 j',
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' + 1 - l) : ℚ)) +
              (∑ l ∈ Finset.Icc 1 j',
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (j' - l) : ℚ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [Finset.mem_Icc] at hl
            have hsub : j' + 1 - l = (j' - l) + 1 := by omega
            rw [hsub, Nat.choose_succ_succ]
            push_cast; ring
          linarith
        have hsub0 : b + 1 - (j' + 1) = b - j' := by omega
        rw [hsub0, hLHS, ih1, ih2, hRHS]
      · -- Boundary case `j' + 1 = b + 1`: `H_{b+1} = ∑_{l=1}^{b+1} ((-1)^{l-1} / l) * C(b+1, l)`
        have hjb_eq : j' = b := by omega
        subst j'
        have ihb := ih b le_rfl
        simp only [Nat.sub_self, harmonicRat_zero, sub_zero, Nat.choose_self, Nat.cast_one,
          one_mul] at ihb ⊢
        rw [harmonicRat_succ, ihb]
        have hsymm : ∀ n : ℕ,
            ∑ l ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose n (n - l) : ℚ) =
            ∑ l ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose n l : ℚ) := by
          intro n
          refine Finset.sum_congr rfl (fun l hl => ?_)
          rw [Finset.mem_Icc] at hl
          rw [Nat.choose_symm hl.2]
        rw [hsymm b, hsymm (b + 1)]
        have hdiff :
            (∑ l ∈ Finset.Icc 1 (b + 1), ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) l : ℚ)) -
            (∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b l : ℚ)) =
            (1 : ℚ) / ((b : ℚ) + 1) := by
          have hsplit : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hcomb :
              (∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose (b + 1) l : ℚ)) -
              (∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b l : ℚ)) =
              ∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [Finset.mem_Icc] at hl
            have hpas : Nat.choose (b + 1) l = Nat.choose b (l - 1) + Nat.choose b l := by
              cases l with
              | zero => omega
              | succ l' => exact Nat.choose_succ_succ b l'
            rw [hpas]
            push_cast; ring
          have hput :
              ((-1 : ℚ) ^ (b + 1 - 1) / ((b + 1 : ℕ) : ℚ)) * (Nat.choose (b + 1) (b + 1) : ℚ) +
              ∑ l ∈ Finset.Icc 1 b, ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) =
              ∑ l ∈ Finset.Icc 1 (b + 1),
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) := by
            rw [hsplit, Finset.sum_insert (by simp)]
            simp
          have habs :
              ∑ l ∈ Finset.Icc 1 (b + 1),
                ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ) =
              ((1 : ℚ) / ((b : ℚ) + 1)) *
                ∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l hl => ?_)
            rw [Finset.mem_Icc] at hl
            have hnat : l * Nat.choose (b + 1) l = (b + 1) * Nat.choose b (l - 1) := by
              have hl_eq : l = (l - 1) + 1 := by omega
              conv_lhs => rw [hl_eq]
              have h := Nat.add_one_mul_choose_eq b (l - 1)
              linarith
            have hq : (l : ℚ) * (Nat.choose (b + 1) l : ℚ) =
                ((b : ℚ) + 1) * (Nat.choose b (l - 1) : ℚ) := by exact_mod_cast hnat
            have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hb1_ne : ((b : ℚ) + 1) ≠ 0 := by positivity
            have hdiv : (Nat.choose b (l - 1) : ℚ) / (l : ℚ) =
                (Nat.choose (b + 1) l : ℚ) / ((b : ℚ) + 1) := by
              rw [div_eq_div_iff hl_ne hb1_ne]
              linarith
            calc
              ((-1 : ℚ) ^ (l - 1) / (l : ℚ)) * (Nat.choose b (l - 1) : ℚ)
                  = (-1 : ℚ) ^ (l - 1) * ((Nat.choose b (l - 1) : ℚ) / (l : ℚ)) := by ring
              _ = (-1 : ℚ) ^ (l - 1) * ((Nat.choose (b + 1) l : ℚ) / ((b : ℚ) + 1)) := by rw [hdiv]
              _ = ((1 : ℚ) / ((b : ℚ) + 1)) * ((-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ)) := by ring
          have halt : ∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ) = 1 := by
            have hbin := add_pow (-1 : ℚ) (1 : ℚ) (b + 1)
            rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero b)] at hbin
            have hsplit0 : Finset.range (b + 2) = insert 0 (Finset.Icc 1 (b + 1)) := by
              ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsplit0, Finset.sum_insert (by simp)] at hbin
            simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
            have hneg :
                ∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ l * (Nat.choose (b + 1) l : ℚ) =
                -(∑ l ∈ Finset.Icc 1 (b + 1), (-1 : ℚ) ^ (l - 1) * (Nat.choose (b + 1) l : ℚ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun l hl => ?_)
              rw [Finset.mem_Icc] at hl
              have hpow : (-1 : ℚ) ^ l = -((-1 : ℚ) ^ (l - 1)) := by
                cases l with
                | zero => omega
                | succ l' => rw [Nat.add_sub_cancel, pow_succ]; ring
              rw [hpow]
              ring
            have hbin' : (1 : ℚ) + ∑ l ∈ Finset.Icc 1 (b + 1),
                (-1 : ℚ) ^ l * (Nat.choose (b + 1) l : ℚ) = 0 := by
              simpa [one_pow, mul_one] using hbin.symm
            linarith
          rw [habs, halt, mul_one] at hput
          linarith
        linarith


/- ## Section 3.1: Universal Five-Zone Affine Inequalities (All `p > 10^6`, `0 ≤ r ≤ 6`) -/

/-- Row I₁ universal remainder inequalities (§3.1 Table, `1/5 + 10⁻⁴ ≤ u/p ≤ 2/7 - 10⁻⁴`). -/
theorem section3_zone_I1 {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 2001 * p ≤ 10000 * u) (hhi : 70000 * u ≤ 19993 * p) :
    let e := u + r - 1
    let v := 7 * u + r - p
    let w := 3 * u
    1 ≤ u + r ∧ e < p ∧ p < 7 * u + r ∧ 7 * u + r < 2 * p ∧
    v < p ∧ w < p ∧ u + e < v ∧ p - 1 ≤ w + e + u ∧ p ≤ 5 * u + r := by
  dsimp only
  omega

/-- Row I₂ universal remainder inequalities (§3.1 Table, `2/5 + 10⁻⁴ ≤ u/p ≤ 3/7 - 10⁻⁴`). -/
theorem section3_zone_I2 {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 4001 * p ≤ 10000 * u) (hhi : 70000 * u ≤ 29993 * p) :
    let e := u + r - 1
    let v := 7 * u + r - 2 * p
    let w := 3 * u - p
    1 ≤ u + r ∧ e < p ∧ 2 * p ≤ 7 * u + r ∧ 7 * u + r < 3 * p ∧
    p ≤ 3 * u ∧ 3 * u < 2 * p ∧ v < p ∧ w < p ∧ u + e < v ∧ p - 1 ≤ w + e + u := by
  dsimp only
  omega

/-- Row II & Row III universal remainder inequalities (§3.1 Table). -/
theorem section3_zone_II_III {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 70000 * u ≥ 40007 * p) (hhi : 30000 * u ≤ 19997 * p) :
    let e := u + r - 1
    let v := 7 * u + r - 4 * p
    let w := 3 * u - p
    let z := 4 * u + r - 1 - 2 * p
    1 ≤ u + r ∧ e < p ∧ 4 * p ≤ 7 * u + r ∧ 7 * u + r < 5 * p ∧
    p ≤ 3 * u ∧ 3 * u < 2 * p ∧ 2 * p ≤ 4 * u + r - 1 ∧ 4 * u + r - 1 < 3 * p ∧
    v < z ∧ z < e ∧ v < w ∧
    (6001 * p ≤ 10000 * u →
      p - 1 - u ≤ z ∧ z - v = e - 1 - z ∧ z - v = 2 * p - 3 * u - 1 ∧
      2 * (z - v) < p - 1 - u) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, fun hIII => ?_⟩
  omega

/-- Row IV universal remainder inequalities (§3.1 Table, `4/5 + 10⁻⁴ ≤ u/p ≤ 1 - 10⁻⁴`). -/
theorem section3_zone_IV {p u r : ℕ} (hp : 10 ^ 6 < p) (hr : r ≤ 6)
    (hlo : 8001 * p ≤ 10000 * u) (hhi : 10000 * u ≤ 9999 * p) :
    let e := u + r - 1
    let w := 3 * u - 2 * p
    let z := 4 * u + r - 1 - 3 * p
    1 ≤ u + r ∧ e < p ∧ 2 * p ≤ 3 * u ∧ 3 * u < 3 * p ∧ w < p ∧
    3 * p ≤ 4 * u + r - 1 ∧ 4 * u + r - 1 < 4 * p ∧
    p - 1 - u ≤ z ∧ z < e := by
  dsimp only
  omega


/- ## Section 4 & 5: Generalized Lucas (7), First-Order Lift mod `p²` (9) & Block Sums -/

/-- Helper: descending factorial `(p - 1 - s + e)` choose `e` equals `(-1)^e * C(s, e) (mod p)`. -/
private lemma choose_p_sub_one_sub_add_modP {p s e : ℕ} [hp : Fact p.Prime]
    (hs : s < p) (he : e < p) (_hes : e ≤ s) :
    ((Nat.choose (p - 1 - s + e) e : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ e * (Nat.choose s e : ZMod p) := by
  have he_fac_ne : (e.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.Prime.dvd_factorial hp.out).mp hdvd
    omega
  apply mul_right_cancel₀ he_fac_ne
  have h1 : (Nat.choose (p - 1 - s + e) e : ZMod p) * (e.factorial : ZMod p) =
      ∏ t ∈ Finset.range e, (((p - 1 - s + e : ℕ) : ZMod p) - (t : ZMod p)) := by
    have hz := zChoose_mul_factorial (p - 1 - s + e : ℕ) e
    rw [zChoose_natCast] at hz
    have hcast := congrArg (Int.cast (R := ZMod p)) hz
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at hcast
    rw [mul_comm]
    exact hcast
  have h2 : (Nat.choose s e : ZMod p) * (e.factorial : ZMod p) =
      ∏ t ∈ Finset.range e, ((s : ZMod p) - (t : ZMod p)) := by
    have hz := zChoose_mul_factorial (s : ℕ) e
    rw [zChoose_natCast] at hz
    have hcast := congrArg (Int.cast (R := ZMod p)) hz
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at hcast
    rw [mul_comm]
    exact hcast
  rw [h1, mul_assoc, h2]
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hbase : ((p - 1 - s + e : ℕ) : ZMod p) = -(s : ZMod p) + (e : ZMod p) - 1 := by
    set m := p - 1 - s + e
    have hnat : m + s + 1 = p + e := by omega
    have hc := congrArg (Nat.cast (R := ZMod p)) hnat
    simp only [Nat.cast_add, Nat.cast_one] at hc
    rw [hp0, zero_add] at hc
    linear_combination hc
  rw [hbase]
  have hrev :
      ∏ t ∈ Finset.range e, (-(s : ZMod p) + (e : ZMod p) - 1 - (t : ZMod p)) =
        ∏ t ∈ Finset.range e, -((s : ZMod p) - (t : ZMod p)) := by
    refine Finset.prod_bij (fun t _ => e - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
    · intro u hu; rw [Finset.mem_range] at hu
      exact ⟨e - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      have ht_cast : ((e - 1 - t : ℕ) : ZMod p) = (e : ZMod p) - 1 - (t : ZMod p) := by
        set r := e - 1 - t
        have hnat : r + 1 + t = e := by omega
        have hc := congrArg (Nat.cast (R := ZMod p)) hnat
        simp only [Nat.cast_add, Nat.cast_one] at hc
        linear_combination hc
      rw [ht_cast]
      ring
  rw [hrev]
  trans (∏ t ∈ Finset.range e, (-1 : ZMod p) * ((s : ZMod p) - (t : ZMod p)))
  · refine Finset.prod_congr rfl (fun t _ => by ring)
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Generalized Lucas theorem for ALL `M : ℤ` (§4, eq. (7)):
    for every prime `p`, `M : ℤ`, `l : ℕ`, `0 ≤ s, e < p`,
    `zChoose (M * p + s) (l * p + e) ≡ zChoose M l * choose s e (mod p)`. -/
theorem zChoose_lucas_modP {p : ℕ} [hp : Fact p.Prime] (M : ℤ) (l s e : ℕ)
    (hs : s < p) (he : e < p) :
    (zChoose (M * (p : ℤ) + (s : ℤ)) (l * p + e) : ZMod p) =
      (zChoose M l : ZMod p) * (Nat.choose s e : ZMod p) := by
  have hp_pos : 0 < p := hp.out.pos
  cases M with
  | ofNat K =>
    rw [Int.ofNat_eq_natCast]
    have harg : (K : ℤ) * (p : ℤ) + (s : ℤ) = ((K * p + s : ℕ) : ℤ) := by push_cast; ring
    rw [harg, zChoose_natCast, zChoose_natCast]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := K * p + s) (k := l * p + e)
    have hmod1 : (K * p + s) % p = s := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hdiv1 : (K * p + s) / p = K := by
      rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hs, add_zero]
    have hmod2 : (l * p + e) % p = e := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
    have hdiv2 : (l * p + e) / p = l := by
      rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt he, add_zero]
    rw [hmod1, hdiv1, hmod2, hdiv2] at hluc
    have hcast : ((Nat.choose (K * p + s) (l * p + e) : ℤ) : ZMod p) =
        (((Nat.choose s e * Nat.choose K l : ℕ) : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff _ _ p).mpr hluc
    push_cast at hcast ⊢
    rw [hcast, mul_comm]
  | negSucc K =>
    have hM : Int.negSucc K = -(K : ℤ) - 1 := by omega
    have harg : (Int.negSucc K) * (p : ℤ) + (s : ℤ) =
        -((K * p + (p - 1 - s) : ℕ) : ℤ) - 1 := by
      rw [hM]
      have h1 : ((p - 1 - s : ℕ) : ℤ) = (p : ℤ) - 1 - (s : ℤ) := by omega
      push_cast
      rw [h1]
      ring
    rw [harg, hM, zChoose_neg_succ, zChoose_neg_succ]
    push_cast
    have hneg_pow : (-1 : ZMod p) ^ (l * p + e) = (-1 : ZMod p) ^ l * (-1 : ZMod p) ^ e := by
      rw [pow_add, mul_comm l p, pow_mul]
      have hp_pow : (-1 : ZMod p) ^ p = (-1 : ZMod p) := by
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · have h2 : (-1 : ZMod 2) = 1 := rfl
          rw [h2, one_pow]
        · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
      rw [hp_pow]
    rw [hneg_pow]
    by_cases hes : e ≤ s
    · -- No carry: `(p - 1 - s) + e < p`
      have htop : K * p + (p - 1 - s) + (l * p + e) = (K + l) * p + (p - 1 - s + e) := by ring
      rw [htop]
      have hlt : p - 1 - s + e < p := by omega
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := p)
        (n := (K + l) * p + (p - 1 - s + e)) (k := l * p + e)
      have hmod1 : ((K + l) * p + (p - 1 - s + e)) % p = p - 1 - s + e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdiv1 : ((K + l) * p + (p - 1 - s + e)) / p = K + l := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hlt, add_zero]
      have hmod2 : (l * p + e) % p = e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have hdiv2 : (l * p + e) / p = l := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt he, add_zero]
      rw [hmod1, hdiv1, hmod2, hdiv2] at hluc
      have hcast : ((Nat.choose ((K + l) * p + (p - 1 - s + e)) (l * p + e) : ℕ) : ZMod p) =
          (Nat.choose (p - 1 - s + e) e : ZMod p) * (Nat.choose (K + l) l : ZMod p) := by
        have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hluc
        simpa using this
      rw [hcast, choose_p_sub_one_sub_add_modP hs he hes]
      have hsq : (-1 : ZMod p) ^ e * (-1 : ZMod p) ^ e = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ZMod p) ^ l * (-1 : ZMod p) ^ e *
            ((-1 : ZMod p) ^ e * (Nat.choose s e : ZMod p) * (Nat.choose (K + l) l : ZMod p))
            = (-1 : ZMod p) ^ l * ((-1 : ZMod p) ^ e * (-1 : ZMod p) ^ e) *
                (Nat.choose (K + l) l : ZMod p) * (Nat.choose s e : ZMod p) := by ring
        _ = (-1 : ZMod p) ^ l * (Nat.choose (K + l) l : ZMod p) * (Nat.choose s e : ZMod p) := by
              rw [hsq, mul_one]
    · -- Carry: `s < e`, so both sides are `0` mod `p`
      have htop : K * p + (p - 1 - s) + (l * p + e) = (K + l + 1) * p + (e - s - 1) := by
        have h1 : (K + l + 1) * p = K * p + l * p + p := by ring
        omega
      rw [htop]
      have hlt : e - s - 1 < p := by omega
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div (p := p)
        (n := (K + l + 1) * p + (e - s - 1)) (k := l * p + e)
      have hmod1 : ((K + l + 1) * p + (e - s - 1)) % p = e - s - 1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hmod2 : (l * p + e) % p = e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      rw [hmod1, hmod2, Nat.choose_eq_zero_of_lt (by omega : e - s - 1 < e), Nat.cast_zero,
        zero_mul] at hluc
      have hzero : ((Nat.choose ((K + l + 1) * p + (e - s - 1)) (l * p + e) : ℕ) : ZMod p) = 0 := by
        have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hluc
        simpa using this
      rw [hzero, mul_zero, Nat.choose_eq_zero_of_lt (by omega : s < e), Nat.cast_zero, mul_zero]

/-- Exact base evaluation for `(p + s).choose e / p` when `0 ≤ s < e < p` (§5, line 215). -/
private lemma choose_p_add_s_div_p {p s e : ℕ} [hp : Fact p.Prime] (hse : s < e) (hep : e < p) :
    p ∣ Nat.choose (p + s) e ∧
    (((Nat.choose (p + s) e / p : ℕ) : ZMod p) * (e.factorial : ZMod p) =
      (-1 : ZMod p) ^ (e - 1 - s) * (s.factorial : ZMod p) * ((e - 1 - s).factorial : ZMod p)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hprod_eq : (Nat.choose (p + s) e : ℤ) * (e.factorial : ℤ) =
      ∏ t ∈ Finset.range e, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
    have := zChoose_mul_factorial (p + s : ℕ) e
    rw [zChoose_natCast, mul_comm] at this
    exact this
  -- Factor out `t = s` (which equals `p`) from the product
  have hs_mem : s ∈ Finset.range e := Finset.mem_range.mpr hse
  have hsplit : ∏ t ∈ Finset.range e, (((p + s : ℕ) : ℤ) - (t : ℤ)) =
      (p : ℤ) * ∏ t ∈ (Finset.range e).erase s, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
    rw [← Finset.mul_prod_erase (Finset.range e) _ hs_mem]
    congr 1
    push_cast; ring
  have hdvd : p ∣ Nat.choose (p + s) e := by
    have hdvd_mul : p ∣ Nat.choose (p + s) e * e.factorial := by
      have hz : (p : ℤ) ∣ ((Nat.choose (p + s) e * e.factorial : ℕ) : ℤ) := by
        push_cast
        rw [hprod_eq, hsplit]
        exact dvd_mul_right _ _
      exact Int.ofNat_dvd.mp hz
    have hndvd_fac : ¬ p ∣ e.factorial := by
      rw [Nat.Prime.dvd_factorial hp.out]; omega
    exact (hp.out.dvd_mul.mp hdvd_mul).resolve_right hndvd_fac
  refine ⟨hdvd, ?_⟩
  have hdiv_z : ((Nat.choose (p + s) e / p : ℕ) : ℤ) * (e.factorial : ℤ) =
      ∏ t ∈ (Finset.range e).erase s, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
    have hmul : (p : ℤ) * (((Nat.choose (p + s) e / p : ℕ) : ℤ) * (e.factorial : ℤ)) =
        (p : ℤ) * ∏ t ∈ (Finset.range e).erase s, (((p + s : ℕ) : ℤ) - (t : ℤ)) := by
      rw [← hsplit, ← hprod_eq]
      have hcancel : p * (Nat.choose (p + s) e / p) = Nat.choose (p + s) e :=
        Nat.mul_div_cancel' hdvd
      have hcast : (p : ℤ) * ((Nat.choose (p + s) e / p : ℕ) : ℤ) = (Nat.choose (p + s) e : ℤ) := by
        exact_mod_cast hcancel
      calc
        (p : ℤ) * (((Nat.choose (p + s) e / p : ℕ) : ℤ) * (e.factorial : ℤ))
            = ((p : ℤ) * ((Nat.choose (p + s) e / p : ℕ) : ℤ)) * (e.factorial : ℤ) := by ring
        _ = (Nat.choose (p + s) e : ℤ) * (e.factorial : ℤ) := by rw [hcast]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hmul
  have hcast := congrArg (Int.cast (R := ZMod p)) hdiv_z
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_sub] at hcast
  have hcast' : ((Nat.choose (p + s) e / p : ℕ) : ZMod p) * (e.factorial : ZMod p) =
      ∏ t ∈ (Finset.range e).erase s, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) := by
    rw [hcast]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rw [Nat.cast_add]
  rw [hcast']
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hfac_prod : ∀ m : ℕ, m.factorial = ∏ r ∈ Finset.Icc 1 m, r := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), Nat.factorial_succ, ih]
  -- Partition `(range e).erase s` into `range s` and `Ico (s + 1) e`
  have hdisj : Disjoint (Finset.range s) (Finset.Ico (s + 1) e) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_range] at ht1
    rw [Finset.mem_Ico] at ht2
    omega
  have hunion : (Finset.range e).erase s = Finset.range s ∪ Finset.Ico (s + 1) e := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.prod_union hdisj]
  have hleft :
      ∏ t ∈ Finset.range s, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) = (s.factorial : ZMod p) := by
    have hfac : (s.factorial : ZMod p) = ∏ r ∈ Finset.Icc 1 s, (r : ZMod p) := by
      rw [hfac_prod s, Nat.cast_prod]
    rw [hfac]
    refine Finset.prod_bij (fun t _ => s - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨s - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [hp0, zero_add, Nat.cast_sub (le_of_lt ht)]
  have hright :
      ∏ t ∈ Finset.Ico (s + 1) e, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) =
        (-1 : ZMod p) ^ (e - 1 - s) * ((e - 1 - s).factorial : ZMod p) := by
    have hfac : ((e - 1 - s).factorial : ZMod p) =
        ∏ r ∈ Finset.Icc 1 (e - 1 - s), (r : ZMod p) := by
      rw [hfac_prod (e - 1 - s), Nat.cast_prod]
    rw [hfac]
    have hbij :
        ∏ t ∈ Finset.Ico (s + 1) e, ((p : ZMod p) + (s : ZMod p) - (t : ZMod p)) =
          ∏ r ∈ Finset.Icc 1 (e - 1 - s), ((-1 : ZMod p) * (r : ZMod p)) := by
      refine Finset.prod_bij (fun t _ => t - s) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        rw [hp0, zero_add, Nat.cast_sub (by omega : s ≤ t)]
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.Icc 1 (e - 1 - s)).card = e - 1 - s := by simp
    rw [hcard]
  rw [hleft, hright]
  ring

/-- **First-order Lucas lift modulo `p²` for ALL `M : ℤ`** (§5, eq. (9)):
    for every prime `p`, every `M : ℤ`, every `j : ℕ`, and `0 ≤ s < e < p`,
    1. `p ∣ zChoose (M * p + s) (j * p + e)`, and
    2. `(zChoose (M * p + s) (j * p + e) / p) * e! ≡
        M * zChoose (M - 1) j * (-1)^(e - 1 - s) * s! * (e - 1 - s)! (mod p)`. -/
theorem first_order_lucas_lift {p : ℕ} [hp : Fact p.Prime] {s e : ℕ}
    (hse : s < e) (hep : e < p) :
    ∀ (j : ℕ) (M : ℤ),
      (p : ℤ) ∣ zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) ∧
      ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) * (e.factorial : ZMod p) =
        (M : ZMod p) * (zChoose (M - 1) j : ZMod p) *
          (-1 : ZMod p) ^ (e - 1 - s) * (s.factorial : ZMod p) * ((e - 1 - s).factorial : ZMod p) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_ne_z : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨hbase_dvd, hbase_mod⟩ := choose_p_add_s_div_p (p := p) hse hep
  -- First prove the universal divisibility `p ∣ zChoose (M*p + s) (j*p + e)` directly from Lucas (7)
  have hdvd_all : ∀ (j : ℕ) (M : ℤ), (p : ℤ) ∣ zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) := by
    intro j M
    have h0 : (zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) : ZMod p) = 0 := by
      rw [zChoose_lucas_modP M j s e (lt_trans hse hep) hep,
        Nat.choose_eq_zero_of_lt hse, Nat.cast_zero, mul_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  -- Key Vandermonde recurrence step for `L_j(M) := zChoose (M*p + s) (j*p + e) / p` mod `p`
  set Cval : ZMod p := ((Nat.choose (p + s) e / p : ℕ) : ZMod p)
  have hCsum :
      (∑ r ∈ Finset.Icc 1 e, ((Nat.choose p r / p : ℕ) : ZMod p) * (Nat.choose s (e - r) : ZMod p)) =
        Cval := by
    have hv := zChoose_vandermonde (s : ℤ) p e
    rw [show (s : ℤ) + (p : ℤ) = ((p + s : ℕ) : ℤ) by push_cast; ring, zChoose_natCast] at hv
    have hsplit : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hv
    simp only [Nat.sub_zero, zChoose_natCast, Nat.choose_eq_zero_of_lt hse, Nat.cast_zero,
      mul_zero, zero_add] at hv
    have hdiv_eq : ((Nat.choose (p + s) e / p : ℕ) : ℤ) =
        ∑ r ∈ Finset.Icc 1 e, ((Nat.choose p r / p : ℕ) : ℤ) * (Nat.choose s (e - r) : ℤ) := by
      apply mul_left_cancel₀ hp_ne_z
      have h1 : (p : ℤ) * ((Nat.choose (p + s) e / p : ℕ) : ℤ) = (Nat.choose (p + s) e : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hbase_dvd
      rw [h1, hv, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_Icc] at hr
      have hpr : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
      have h2 : (p : ℤ) * ((Nat.choose p r / p : ℕ) : ℤ) = (Nat.choose p r : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hpr
      rw [← mul_assoc, h2]
    have hcast := congrArg (Int.cast (R := ZMod p)) hdiv_eq
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hcast
    exact hcast.symm
  -- Prove the step identity `L_j(M + 1) - L_j(M) - (if j = 0 then 0 else L_{j-1}(M)) = zChoose M j * Cval`
  have hstep : ∀ (j : ℕ) (M : ℤ),
      ((zChoose ((M + 1) * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) =
        ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) +
        (if j = 0 then 0
          else ((zChoose (M * (p : ℤ) + (s : ℤ)) ((j - 1) * p + e) / (p : ℤ) : ℤ) : ZMod p)) +
        (zChoose M j : ZMod p) * Cval := by
    intro j M
    have hv := zChoose_vandermonde (M * (p : ℤ) + (s : ℤ)) p (j * p + e)
    rw [show M * (p : ℤ) + (s : ℤ) + (p : ℤ) = (M + 1) * (p : ℤ) + (s : ℤ) by ring] at hv
    have hdiv_vand :
        ((zChoose ((M + 1) * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) =
          ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) +
          (if j = 0 then 0
            else ((zChoose (M * (p : ℤ) + (s : ℤ)) ((j - 1) * p + e) / (p : ℤ) : ℤ) : ZMod p)) +
          ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
            ((Nat.choose p r / p : ℕ) : ZMod p) *
              (zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) : ZMod p) := by
      have hsum_z :
          zChoose ((M + 1) * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) =
            zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) +
            (if j = 0 then 0 else zChoose (M * (p : ℤ) + (s : ℤ)) ((j - 1) * p + e) / (p : ℤ)) +
            ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
              ((Nat.choose p r / p : ℕ) : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) := by
        apply mul_left_cancel₀ hp_ne_z
        rw [Int.mul_ediv_cancel' (hdvd_all j (M + 1)), hv, mul_add, mul_add,
          Int.mul_ediv_cancel' (hdvd_all j M), Finset.mul_sum]
        have hmid_mul :
            (∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
              (p : ℤ) * (((Nat.choose p r / p : ℕ) : ℤ) *
                zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r))) =
            ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
              (Nat.choose p r : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [Finset.mem_Icc] at hr
          have hpr : p ∣ Nat.choose p r := Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
          have h2 : (p : ℤ) * ((Nat.choose p r / p : ℕ) : ℤ) = (Nat.choose p r : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' hpr
          rw [← mul_assoc, h2]
        rw [hmid_mul]
        cases j with
        | zero =>
          simp only [zero_mul, zero_add, ite_true, mul_zero, add_zero]
          have hmin : min (p - 1) e = e := Nat.min_eq_right (by omega)
          rw [hmin]
          have hsp : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          simp
        | succ j' =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [Int.mul_ediv_cancel' (hdvd_all j' M)]
          have hp_le : p - 1 ≤ (j' + 1) * p + e := by
            have : p ≤ (j' + 1) * p := by rw [add_mul, one_mul]; omega
            omega
          have hmin : min (p - 1) ((j' + 1) * p + e) = p - 1 := Nat.min_eq_left hp_le
          rw [hmin]
          have hsub_zero :
              ∑ r ∈ Finset.range ((j' + 1) * p + e + 1),
                (Nat.choose p r : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) ((j' + 1) * p + e - r) =
              ∑ r ∈ Finset.range (p + 1),
                (Nat.choose p r : ℤ) * zChoose (M * (p : ℤ) + (s : ℤ)) ((j' + 1) * p + e - r) := by
            have hp_le_all : p + 1 ≤ (j' + 1) * p + e + 1 := by
              have : p ≤ (j' + 1) * p := by rw [add_mul, one_mul]; omega
              omega
            refine (Finset.sum_subset (Finset.range_mono hp_le_all) ?_).symm
            intro r _ hr_not
            rw [Finset.mem_range] at hr_not
            rw [Nat.choose_eq_zero_of_lt (by omega : p < r), Nat.cast_zero, zero_mul]
          have hsub_p : (j' + 1) * p + e - p = j' * p + e := by
            rw [add_mul, one_mul]; omega
          rw [hsub_zero, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hsub_p]
          have hsp : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          ring
      have hcast := congrArg (Int.cast (R := ZMod p)) hsum_z
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hcast
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true, Int.cast_zero] at hcast ⊢; exact hcast
      · simp only [hj0, ite_false] at hcast ⊢; exact hcast
    rw [hdiv_vand]
    congr 1
    -- Evaluate the middle sum `∑_{r=1}^{min(p-1, jp+e)}` mod `p`: only `1 ≤ r ≤ e` survives
    have hsum_eval :
        ∑ r ∈ Finset.Icc 1 (min (p - 1) (j * p + e)),
          ((Nat.choose p r / p : ℕ) : ZMod p) *
            (zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e - r) : ZMod p) =
        ∑ r ∈ Finset.Icc 1 e,
          ((Nat.choose p r / p : ℕ) : ZMod p) *
            ((zChoose M j : ZMod p) * (Nat.choose s (e - r) : ZMod p)) := by
      have hsub : Finset.Icc 1 e ⊆ Finset.Icc 1 (min (p - 1) (j * p + e)) := by
        intro r hr
        rw [Finset.mem_Icc] at hr ⊢
        refine ⟨hr.1, le_min (by omega) (by omega)⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        rw [Finset.mem_Icc] at hr
        have harg : j * p + e - r = j * p + (e - r) := by omega
        rw [harg, zChoose_lucas_modP M j s (e - r) (lt_trans hse hep) (by omega)]
      · intro r hr hr_not
        rw [Finset.mem_Icc] at hr hr_not
        have hre : e < r := by omega
        cases j with
        | zero => omega
        | succ j' =>
          have harg : (j' + 1) * p + e - r = j' * p + (p + e - r) := by
            rw [add_mul, one_mul]; omega
          rw [harg, zChoose_lucas_modP M j' s (p + e - r) (lt_trans hse hep) (by omega),
            Nat.choose_eq_zero_of_lt (by omega : s < p + e - r), Nat.cast_zero, mul_zero, mul_zero]
    rw [hsum_eval, ← hCsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  -- Now prove `L_j(M) = M * zChoose (M - 1) j * Cval` by induction on `j`, then `Int.induction_on M`
  have hmain_Cval : ∀ (j : ℕ) (M : ℤ),
      ((zChoose (M * (p : ℤ) + (s : ℤ)) (j * p + e) / (p : ℤ) : ℤ) : ZMod p) =
        (M : ZMod p) * (zChoose (M - 1) j : ZMod p) * Cval := by
    intro j
    induction j with
    | zero =>
      intro M
      induction M using Int.induction_on with
      | zero =>
        simp only [zero_mul, zero_add, Int.cast_zero]
        rw [zChoose_natCast, Nat.choose_eq_zero_of_lt hse, Nat.cast_zero, Int.zero_ediv,
          Int.cast_zero]
      | succ K ih =>
        have h := hstep 0 (K : ℤ)
        simp only [ite_true, add_zero] at h
        rw [h, ih]
        simp only [zChoose_zero_right, Int.cast_one, mul_one, one_mul]
        push_cast; ring
      | pred K ih =>
        have h := hstep 0 (-(K : ℤ) - 1)
        simp only [ite_true, add_zero, sub_add_cancel] at h
        rw [ih] at h
        simp only [zChoose_zero_right, Int.cast_one, mul_one, one_mul] at h ⊢
        push_cast at h ⊢
        linear_combination -h
    | succ j' ihj =>
      intro M
      have hpas_R : ∀ m : ℤ,
          ((m + 1 : ℤ) : ZMod p) * (zChoose m (j' + 1) : ZMod p) =
            (m : ZMod p) * (zChoose (m - 1) (j' + 1) : ZMod p) +
            (m : ZMod p) * (zChoose (m - 1) j' : ZMod p) +
            (zChoose m (j' + 1) : ZMod p) := by
        intro m
        have hp1 := zChoose_pascal (m - 1) j'
        rw [sub_add_cancel] at hp1
        have hc := congrArg (Int.cast (R := ZMod p)) hp1
        push_cast at hc ⊢
        linear_combination (m : ZMod p) * hc
      induction M using Int.induction_on with
      | zero =>
        simp only [zero_mul, zero_add, Int.cast_zero]
        rw [zChoose_natCast, Nat.choose_eq_zero_of_lt (by nlinarith : s < (j' + 1) * p + e),
          Nat.cast_zero, Int.zero_ediv, Int.cast_zero]
      | succ K ih =>
        have h := hstep (j' + 1) (K : ℤ)
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h
        rw [h, ih, ihj (K : ℤ)]
        have hp := hpas_R (K : ℤ)
        simp only [add_sub_cancel_right]
        linear_combination -hp * Cval
      | pred K ih =>
        have h := hstep (j' + 1) (-(K : ℤ) - 1)
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sub_add_cancel] at h
        rw [ih, ihj (-(K : ℤ) - 1)] at h
        have hp := hpas_R (-(K : ℤ) - 1)
        rw [sub_add_cancel] at hp
        linear_combination -h + hp * Cval
  intro j M
  refine ⟨hdvd_all j M, ?_⟩
  rw [hmain_Cval j M, mul_assoc, hbase_mod]
  ring

/-- Higher-order finite-difference vanishing (§4 line 202 & §5 line 238):
    for any commutative ring `R` and any polynomial `P : Polynomial R` with `P.natDegree < N`
    (or `P = 0`), `∑_{y=0}^N (-1)^y * C(N, y) * P(y) = 0`. -/
theorem finite_diff_poly_eq_zero {R : Type*} [CommRing R] {N : ℕ}
    (P : Polynomial R) (hdeg : ∀ d, N ≤ d → P.coeff d = 0) :
    ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (Nat.choose N y : R) * P.eval (y : R) = 0 := by
  -- First prove the monomial case `∑_{y=0}^N (-1)^y * C(N, y) * y^d = 0` for `d < N` by strong induction on `d`
  have hmono : ∀ d N : ℕ, d < N →
      ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (Nat.choose N y : R) * (y : R) ^ d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro N hN
      cases d with
      | zero =>
        have hbin := add_pow (-1 : R) (1 : R) N
        rw [neg_add_cancel, zero_pow (by omega)] at hbin
        simpa [pow_zero, one_pow, mul_one] using hbin.symm
      | succ d' =>
        cases N with
        | zero => omega
        | succ N' =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d'), mul_zero, add_zero]
          have hstep :
              ∑ y ∈ Finset.range (N' + 1),
                (-1 : R) ^ (y + 1) * (Nat.choose (N' + 1) (y + 1) : R) * ((y + 1 : ℕ) : R) ^ (d' + 1) =
              -((N' + 1 : ℕ) : R) *
                ∑ y ∈ Finset.range (N' + 1),
                  (-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hnat : (y + 1) * Nat.choose (N' + 1) (y + 1) = (N' + 1) * Nat.choose N' y := by
              rw [mul_comm]; exact (Nat.add_one_mul_choose_eq N' y).symm
            have hcast : ((y + 1 : ℕ) : R) * (Nat.choose (N' + 1) (y + 1) : R) =
                ((N' + 1 : ℕ) : R) * (Nat.choose N' y : R) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
            rw [pow_succ ((y + 1 : ℕ) : R) d', pow_succ (-1 : R) y]
            push_cast at hcast ⊢
            calc
              (-1 : R) ^ y * -1 * (Nat.choose (N' + 1) (y + 1) : R) *
                  (((y : R) + 1) ^ d' * ((y : R) + 1))
                  = -((-1 : R) ^ y * (((y : R) + 1) * (Nat.choose (N' + 1) (y + 1) : R)) *
                      ((y : R) + 1) ^ d') := by ring
              _ = -((-1 : R) ^ y * ((((N' : R) + 1) * (Nat.choose N' y : R))) *
                      ((y : R) + 1) ^ d') := by rw [hcast]
              _ = -((N' : R) + 1) * ((-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d') := by ring
          rw [hstep]
          have hexp :
              ∑ y ∈ Finset.range (N' + 1),
                (-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d' = 0 := by
            have hrw :
                ∑ y ∈ Finset.range (N' + 1),
                  (-1 : R) ^ y * (Nat.choose N' y : R) * ((y : R) + 1) ^ d' =
                ∑ k ∈ Finset.range (d' + 1), (Nat.choose d' k : R) *
                  ∑ y ∈ Finset.range (N' + 1),
                    (-1 : R) ^ y * (Nat.choose N' y : R) * (y : R) ^ k := by
              trans (∑ y ∈ Finset.range (N' + 1), ∑ k ∈ Finset.range (d' + 1),
                (Nat.choose d' k : R) * ((-1 : R) ^ y * (Nat.choose N' y : R) * (y : R) ^ k))
              · refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [add_pow, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [one_pow, mul_one]; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
            rw [hrw]
            refine Finset.sum_eq_zero (fun k hk => ?_)
            rw [Finset.mem_range] at hk
            rw [ih k (by omega) N' (by omega), mul_zero]
          rw [hexp, mul_zero]
  -- Expand `P.eval y = ∑_{d < N} P.coeff d * y^d`
  by_cases hN0 : N = 0
  · subst hN0
    have hP0 : P = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      exact hdeg d (Nat.zero_le d)
    rw [hP0]
    simp
  have hP_deg : P.natDegree < N := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.natDegree_zero]; omega
    · by_contra hle
      push Not at hle
      have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      exact hne (hdeg P.natDegree hle)
  have heval : ∀ x : R, P.eval x = ∑ d ∈ Finset.range N, P.coeff d * x ^ d := fun x =>
    Polynomial.eval_eq_sum_range' hP_deg x
  trans (∑ d ∈ Finset.range N, P.coeff d *
      ∑ y ∈ Finset.range (N + 1), (-1 : R) ^ y * (Nat.choose N y : R) * (y : R) ^ d)
  · trans (∑ y ∈ Finset.range (N + 1), ∑ d ∈ Finset.range N,
        P.coeff d * ((-1 : R) ^ y * (Nat.choose N y : R) * (y : R) ^ d))
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [heval, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => (Finset.mul_sum _ _ _).symm)
  · refine Finset.sum_eq_zero (fun d hd => ?_)
    rw [Finset.mem_range] at hd
    rw [hmono d N hd, mul_zero]

/-- Exact block partition vanishing (§4 line 202 & §5 line 241 — certifies shared-block splits):
    if `C_i = 0` on `(3a, b - 3a)`, then `∑_{B⁻} C_i + ∑_{B⁺} C_i = ∑_B C_i`, so
    `M ∣ ∑_B C_i` and `M ∣ ∑_{B⁻} C_i` imply `M ∣ ∑_{B⁺} C_i`. -/
theorem block_partition_vanishing {C : ℕ → ℤ} {a b : ℕ} {M : ℤ}
    (hab : 3 * a < b - 3 * a)
    (hmid : ∀ i, 3 * a < i → i < b - 3 * a → C i = 0)
    (B : Finset ℕ) :
    (∑ i ∈ B.filter (· ≤ 3 * a), C i) + (∑ i ∈ B.filter (b - 3 * a ≤ ·), C i) = ∑ i ∈ B, C i ∧
    (M ∣ ∑ i ∈ B, C i → M ∣ ∑ i ∈ B.filter (· ≤ 3 * a), C i →
      M ∣ ∑ i ∈ B.filter (b - 3 * a ≤ ·), C i) := by
  have hdisj : Disjoint (B.filter (· ≤ 3 * a)) (B.filter (b - 3 * a ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    omega
  have heq : (∑ i ∈ B.filter (· ≤ 3 * a), C i) + (∑ i ∈ B.filter (b - 3 * a ≤ ·), C i) =
      ∑ i ∈ B, C i := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · intro i hi hnot
      have h1 : ¬ i ≤ 3 * a := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      have h2 : ¬ b - 3 * a ≤ i := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      exact hmid i (by omega) (by omega)
  refine ⟨heq, fun hB hL => ?_⟩
  have hr : ∑ i ∈ B.filter (b - 3 * a ≤ ·), C i =
      (∑ i ∈ B, C i) - ∑ i ∈ B.filter (· ≤ 3 * a), C i := by linarith
  rw [hr]
  exact dvd_sub hB hL

/-- Exact §5 binomial-factorial identity (eq. (231)):
    for `y ≤ v`, `z = v + ell`, `e - 1 = z + ell`,
    `C(v, y) * (z - y)! * (e - 1 - z + y)! = v! * (ell!)² * C(z - y, ell) * C(ell + y, ell)`. -/
theorem section5_binom_factorial_identity {v y z e ell : ℕ}
    (hyv : y ≤ v) (hz : z = v + ell) (he : e - 1 = z + ell) :
    Nat.choose v y * (z - y).factorial * (e - 1 - z + y).factorial =
      v.factorial * ell.factorial ^ 2 * Nat.choose (z - y) ell * Nat.choose (ell + y) ell := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hyv
  have h2 := Nat.choose_mul_factorial_mul_factorial (show ell ≤ z - y by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show ell ≤ ell + y by omega)
  have hsub1 : z - y - ell = v - y := by omega
  have hsub2 : ell + y - ell = y := by omega
  have heq_e : e - 1 - z + y = ell + y := by omega
  rw [hsub1] at h2
  rw [hsub2] at h3
  rw [heq_e]
  have hpos : 0 < y.factorial * (v - y).factorial :=
    Nat.mul_pos (Nat.factorial_pos y) (Nat.factorial_pos (v - y))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    Nat.choose v y * (z - y).factorial * (ell + y).factorial * (y.factorial * (v - y).factorial)
        = (Nat.choose v y * y.factorial * (v - y).factorial) *
            (z - y).factorial * (ell + y).factorial := by ring
    _ = v.factorial * (Nat.choose (z - y) ell * ell.factorial * (v - y).factorial) *
            (Nat.choose (ell + y) ell * ell.factorial * y.factorial) := by rw [h1, ← h2, ← h3]
    _ = v.factorial * ell.factorial ^ 2 * Nat.choose (z - y) ell * Nat.choose (ell + y) ell *
            (y.factorial * (v - y).factorial) := by ring

/-- Exact §5 upper-binomial congruence (eq. (232)):
    for prime `p`, `u < p`, `N = p - 1 - u`, `y ≤ N`,
    `C(u + y, u) ≡ (-1)^y * C(N, y) (mod p)`. -/
theorem section5_upper_binom_modP {p u y : ℕ} [hp : Fact p.Prime]
    (hu : u < p) (hy : y ≤ p - 1 - u) :
    (Nat.choose (u + y) u : ZMod p) = (-1 : ZMod p) ^ y * (Nat.choose (p - 1 - u) y : ZMod p) := by
  have hsym : Nat.choose (u + y) u = Nat.choose (u + y) y := by
    rw [← Nat.choose_symm_add, add_comm]
  rw [hsym]
  have hy_lt : y < p := by omega
  have hN_lt : p - 1 - u < p := by omega
  have h := choose_p_sub_one_sub_add_modP (p := p) (s := p - 1 - u) (e := y) hN_lt hy_lt hy
  have hrew : p - 1 - (p - 1 - u) + y = u + y := by omega
  rwa [hrew] at h


/- ## Section 6: Large-Prime Harmonic Shift & Pairing Cancellation -/

/-- Exact §6 harmonic shift (§6, line 255): for prime `p` and `0 ≤ y ≤ v < p`,
    `(H_{p+y} - H_{p+v}) - (H_y - H_v)` is `p`-divisible in `ℤ_{(p)}`, i.e., there exists
    `q : ℚ` with `p ∤ q.den` such that `(H_{p+y} - H_{p+v}) - (H_y - H_v) = p * q`. -/
theorem section6_harmonic_shift_pDiv {p y v : ℕ} (hp : Nat.Prime p) (hyv : y ≤ v) (hvp : v < p) :
    ∃ q : ℚ, ¬ p ∣ q.den ∧
      (harmonicRat (p + y) - harmonicRat (p + v)) - (harmonicRat y - harmonicRat v) =
        (p : ℚ) * q := by
  have hdiff_sum : ∀ a b : ℕ, a ≤ b →
      harmonicRat b - harmonicRat a = ∑ t ∈ Finset.Icc (a + 1) b, (1 : ℚ) / (t : ℚ) := by
    intro a b hab
    have h1 := Finset.sum_range_add_sum_Ico (f := fun k : ℕ => (1 : ℚ) / ((k : ℚ) + 1)) hab
    have h2 : harmonicRat b - harmonicRat a =
        ∑ k ∈ Finset.Ico a b, (1 : ℚ) / ((k : ℚ) + 1) := by
      unfold harmonicRat; linarith
    rw [h2]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; omega
    · intro t ht; rw [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; push_cast; rfl
  have h1 := hdiff_sum (p + y) (p + v) (by omega)
  have h2 := hdiff_sum y v hyv
  have hshift :
      ∑ t ∈ Finset.Icc (p + y + 1) (p + v), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc (y + 1) v, (1 : ℚ) / ((p : ℚ) + (t : ℚ)) := by
    refine (Finset.sum_bij (fun t _ => p + t) ?_ ?_ ?_ ?_).symm
    · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t1 _ t2 _ heq; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨s - p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t _; push_cast; rfl
  set q : ℚ := ∑ t ∈ Finset.Icc (y + 1) v, (1 : ℚ) / ((t : ℚ) * ((p : ℚ) + (t : ℚ)))
  refine ⟨q, ?_, ?_⟩
  · -- Each denominator `t * (p + t)` is coprime to `p` since `1 ≤ t ≤ v < p`
    have hndvd : ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t ∧ t < p) →
        ¬ p ∣ (∑ t ∈ s, (1 : ℚ) / ((t : ℚ) * ((p : ℚ) + (t : ℚ)))).den := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp [hp.not_dvd_one]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        intro hdvd
        have hmul := dvd_trans hdvd (Rat.add_den_dvd _ _)
        rcases hp.dvd_mul.mp hmul with h1 | h2
        · obtain ⟨ha1, hap⟩ := hs a (Finset.mem_insert_self a s')
          have hden_a : ((1 : ℚ) / ((a : ℚ) * ((p : ℚ) + (a : ℚ)))).den ∣ a * (p + a) := by
            have hq_eq : (1 : ℚ) / ((a : ℚ) * ((p : ℚ) + (a : ℚ))) =
                Rat.divInt 1 (a * (p + a)) := by
              rw [Rat.divInt_eq_div]; push_cast; rfl
            rw [hq_eq]
            exact Int.ofNat_dvd.mp (Rat.den_dvd 1 (a * (p + a)))
          have hp_mul := dvd_trans h1 hden_a
          rcases hp.dvd_mul.mp hp_mul with hpa | hppa
          · have := Nat.le_of_dvd (by omega) hpa; omega
          · have hpa : p ∣ a := (Nat.dvd_add_right (dvd_refl p)).mp hppa
            have := Nat.le_of_dvd (by omega) hpa; omega
        · exact ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) h2
    exact hndvd _ (fun t ht => by rw [Finset.mem_Icc] at ht; omega)
  · have hcomb :
        (harmonicRat (p + y) - harmonicRat (p + v)) - (harmonicRat y - harmonicRat v) =
          (harmonicRat v - harmonicRat y) - (harmonicRat (p + v) - harmonicRat (p + y)) := by ring
    rw [hcomb, h1, h2, hshift, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.mem_Icc] at ht
    have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt_ne : ((p : ℚ) + (t : ℚ)) ≠ 0 := by positivity
    field_simp [ht_ne, hpt_ne]
    ring

/-- Exact §6 pairing cancellation identity (§6, eqs. (257–259)). -/
theorem section6_pairing_cancel {R : Type*} [CommRing R] (v : ℕ) (C H : ℕ → R) :
    (∑ y ∈ Finset.range (v + 1), C y * H y) +
      (∑ y ∈ Finset.range (v + 1), (-C y) * (H y - H v)) =
      H v * ∑ y ∈ Finset.range (v + 1), C y := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => by ring)


/- ## Section 7 & 8: Stirling Derivative Root, `|F'| < 24`, & Contour Decay Bound -/

/-- Exact §7 derivative polynomial identity & unique root `t_* = (√541 - 11) / 10 ∈ (1.2259, 1.2260)`. -/
theorem section7_derivative_poly_identity :
    (∀ t : ℝ, t ^ 2 * (t + 4) - (t - 1) * (t + 3) * (t + 7) = -5 * t ^ 2 - 11 * t + 21) ∧
    (let tstar : ℝ := (Real.sqrt 541 - 11) / 10;
     -5 * tstar ^ 2 - 11 * tstar + 21 = 0 ∧
     (12259 / 10000 : ℝ) < tstar ∧ tstar < (12260 / 10000 : ℝ)) := by
  refine ⟨fun t => by ring, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hsq : Real.sqrt 541 ^ 2 = 541 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h1 : (23259 / 1000 : ℝ) < Real.sqrt 541 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · have h2 : Real.sqrt 541 < (23260 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- Exact §7 derivative bound (§7, line 286): for every `t ∈ [1.2259, 1.2261]`,
    `|2 log t - log (t - 1) - log (t + 3) + log (t + 4) - log (t + 7)| < 24`. -/
theorem section7_F_deriv_bound {t : ℝ}
    (ht1 : (12259 / 10000 : ℝ) ≤ t) (ht2 : t ≤ (12261 / 10000 : ℝ)) :
    |2 * Real.log t - Real.log (t - 1) - Real.log (t + 3) +
      Real.log (t + 4) - Real.log (t + 7)| < 24 := by
  have hexp4 : (9 : ℝ) < Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hlog_bd : ∀ u : ℝ, (1 / 5 : ℝ) < u → u < 9 → |Real.log u| < 4 := by
    intro u hu1 hu2
    have hu_pos : 0 < u := by linarith
    rw [abs_lt]
    constructor
    · rw [Real.lt_log_iff_exp_lt hu_pos, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hu_pos]
      have h5 : (5 : ℝ) < Real.exp 4 := by linarith
      have hu_inv : u⁻¹ < 5 := by
        rw [inv_lt_comm₀ hu_pos (by norm_num)]
        linarith
      linarith
    · rw [Real.log_lt_iff_lt_exp hu_pos]
      linarith
  have hb1 : |Real.log t| < 4 := hlog_bd t (by linarith) (by linarith)
  have hb2 : |Real.log (t - 1)| < 4 := hlog_bd (t - 1) (by linarith) (by linarith)
  have hb3 : |Real.log (t + 3)| < 4 := hlog_bd (t + 3) (by linarith) (by linarith)
  have hb4 : |Real.log (t + 4)| < 4 := hlog_bd (t + 4) (by linarith) (by linarith)
  have hb5 : |Real.log (t + 7)| < 4 := hlog_bd (t + 7) (by linarith) (by linarith)
  have h1 := abs_lt.mp hb1
  have h2 := abs_lt.mp hb2
  have h3 := abs_lt.mp hb3
  have h4 := abs_lt.mp hb4
  have h5 := abs_lt.mp hb5
  rw [abs_lt]
  constructor <;> linarith

/-- Exact §8 pointwise contour-decay bound along `Re z = -B + i y` (eqs. (305–307)):
    for `a ≥ 1` and `3a < B`, the squared modulus ratio satisfies
    `((∏_{j=1}^a ((B+j)² + y²)) / (∏_{i=0}^{3a} ((B-i)² + y²))²) * (1 + (y/B)²)² ≤
      (∏_{j=1}^a (B+j)²) / (∏_{i=0}^{3a} (B-i)²)²`,
    whose square root is precisely `|R(-B + iy)| ≤ |R(-B)| / (1 + (y / B)²)`. -/
theorem section8_contour_pointwise_bound {a : ℕ} {B y : ℝ}
    (ha : 1 ≤ a) (hB : 3 * (a : ℝ) < B) :
    ((∏ j ∈ Finset.Icc 1 a, ((B + (j : ℝ)) ^ 2 + y ^ 2)) /
      (∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2)) ^ 2) *
      (1 + (y / B) ^ 2) ^ 2 ≤
    (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) /
      (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 := by
  have hB_pos : 0 < B := by
    have : (0 : ℝ) ≤ 3 * (a : ℝ) := by positivity
    linarith
  have hc_ge1 : 1 ≤ 1 + (y / B) ^ 2 := by nlinarith [sq_nonneg (y / B)]
  have hc_pos : 0 < 1 + (y / B) ^ 2 := by linarith
  -- Numerator bound: each factor `(B + j)² + y² ≤ (B + j)² * (1 + (y / B)²)`
  have hnum :
      ∏ j ∈ Finset.Icc 1 a, ((B + (j : ℝ)) ^ 2 + y ^ 2) ≤
        (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) * (1 + (y / B) ^ 2) ^ a := by
    have hpow : (1 + (y / B) ^ 2) ^ a = ∏ _j ∈ Finset.Icc 1 a, (1 + (y / B) ^ 2) := by
      rw [Finset.prod_const, Nat.card_Icc]; simp
    rw [hpow, ← Finset.prod_mul_distrib]
    gcongr with j hj
    rw [Finset.mem_Icc] at hj
    have hBj : B ≤ B + (j : ℝ) := by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
    have hsq : B ^ 2 ≤ (B + (j : ℝ)) ^ 2 := by nlinarith
    have hdiv : y ^ 2 ≤ (B + (j : ℝ)) ^ 2 * (y / B) ^ 2 := by
      have heq : (B + (j : ℝ)) ^ 2 * (y / B) ^ 2 = ((B + (j : ℝ)) ^ 2 / B ^ 2) * y ^ 2 := by
        field_simp [hB_pos.ne']
      rw [heq]
      have h1 : 1 ≤ (B + (j : ℝ)) ^ 2 / B ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hB_pos)]; exact hsq
      nlinarith [sq_nonneg y]
    linarith
  -- Denominator bound: each factor `(B - i)² * (1 + (y / B)²) ≤ (B - i)² + y²`
  have hden :
      (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) * (1 + (y / B) ^ 2) ^ (3 * a + 1) ≤
        ∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2) := by
    have hpow : (1 + (y / B) ^ 2) ^ (3 * a + 1) =
        ∏ _i ∈ Finset.range (3 * a + 1), (1 + (y / B) ^ 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    gcongr with i hi
    rw [Finset.mem_range] at hi
    have hi_le : (i : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (show i ≤ 3 * a by omega)
    have hBi_pos : 0 < B - (i : ℝ) := by linarith
    have hBi_le : B - (i : ℝ) ≤ B := by linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
    have hsq : (B - (i : ℝ)) ^ 2 ≤ B ^ 2 := by nlinarith
    have hdiv : (B - (i : ℝ)) ^ 2 * (y / B) ^ 2 ≤ y ^ 2 := by
      have heq : (B - (i : ℝ)) ^ 2 * (y / B) ^ 2 = ((B - (i : ℝ)) ^ 2 / B ^ 2) * y ^ 2 := by
        field_simp [hB_pos.ne']
      rw [heq]
      have h1 : (B - (i : ℝ)) ^ 2 / B ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hB_pos)]; exact hsq
      nlinarith [sq_nonneg y]
    linarith
  have hden0_pos : 0 < ∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2 := by
    refine Finset.prod_pos (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hi_le : (i : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (show i ≤ 3 * a by omega)
    exact sq_pos_of_pos (by linarith)
  have hden1_pos : 0 < ∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2) :=
    lt_of_lt_of_le (mul_pos hden0_pos (pow_pos hc_pos _)) hden
  have hden_sq :
      (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 *
          (1 + (y / B) ^ 2) ^ (6 * a + 2) ≤
        (∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hden 2
    rw [mul_pow, ← pow_mul] at h1
    simpa [show (3 * a + 1) * 2 = 6 * a + 2 by ring] using h1
  have hpow_le : (1 + (y / B) ^ 2) ^ (a + 2) ≤ (1 + (y / B) ^ 2) ^ (6 * a + 2) :=
    pow_le_pow_right₀ hc_ge1 (by omega)
  have hnum0_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2 :=
    Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hden1_pos) (sq_pos_of_pos hden0_pos)]
  calc
    (∏ j ∈ Finset.Icc 1 a, ((B + (j : ℝ)) ^ 2 + y ^ 2)) * (1 + (y / B) ^ 2) ^ 2 *
        (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2
        ≤ ((∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) * (1 + (y / B) ^ 2) ^ a) *
            (1 + (y / B) ^ 2) ^ 2 *
            (∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 := by
          gcongr
    _ = (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) *
          ((∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 *
            (1 + (y / B) ^ 2) ^ (a + 2)) := by rw [pow_add]; ring
    _ ≤ (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) *
          ((∏ i ∈ Finset.range (3 * a + 1), (B - (i : ℝ)) ^ 2) ^ 2 *
            (1 + (y / B) ^ 2) ^ (6 * a + 2)) := by
          gcongr
    _ ≤ (∏ j ∈ Finset.Icc 1 a, (B + (j : ℝ)) ^ 2) *
          (∏ i ∈ Finset.range (3 * a + 1), ((B - (i : ℝ)) ^ 2 + y ^ 2)) ^ 2 := by
          gcongr

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm

open Filter

def Solutions : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
    harmonicRat t.2.1 - harmonicRat t.1 + 1 / (t.2.2 : ℚ) = m}

/-- The witnesses required by (2) and (3) of the paper. -/
def FormAt (b : ℕ) : Prop :=
  let a := b / 7
  let D := (Finset.Icc 1 (3*a)).lcm id
  ∃ (G : ℕ) (Q : ℤ) (P : ℚ) (I : ℝ),
    0 < D ∧ 0 < G ∧ I = Q * (harmonicRat b : ℝ) - P ∧
    (G : ℤ) ∣ Q ∧ (∃ d : ℤ, (D : ℚ) * P = G * (d : ℚ)) ∧
    Real.exp (-(34/100 : ℝ) * a) < I ∧ I < Real.exp (-(32/100 : ℝ) * a) ∧
    |(Q : ℝ)| < Real.exp (655/100 * a) ∧ 270/100 * a < Real.log G ∧
    Real.log D < 301/100 * a

theorem separation_of_form {b x : ℕ} (hb : 490 ≤ b) (hf : FormAt b)
    (hx : x < b) (m : ℤ) :
    Real.exp (-(99/100 : ℝ) * b) <
      |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - m| := by
  by_cases h : x ≤ 3 * (b / 7)
  · obtain ⟨G,Q,P,I,d,g,e,u,v,l,r,q,s,t⟩ := hf
    exact linear_form_contradiction_small_x (a := b / 7) (by omega) (by omega)
      d g e u v (lcm_mul_harmonicRat_isInt h) l r q s t
  · exact (large_x_distance_bound (a := b / 7) (by omega) (by omega) hx (by omega)).2.2 m

/-- Each pair (x,b) determines c, even when c lies inside the interval. -/
theorem finite_bounded (B : ℕ) :
    {t ∈ Solutions | t.2.1 ≤ B}.Finite := by
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun u =>
    (u.1, u.2, (harmonicRat u.2 - harmonicRat u.1).den)
  refine (((Finset.range (B+1) ×ˢ Finset.range (B+1)).finite_toSet).image f).subset ?_
  rintro ⟨x,b,c⟩ ⟨⟨hx,hc,m,he⟩,hb⟩
  change x < b at hx
  change b ≤ B at hb
  refine ⟨(x,b), ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · exact congrArg (fun d => (x,b,d)) (singleton_reduced_denom_eq_c hc he)

private theorem harmonic_strict : StrictMono harmonicRat := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [harmonicRat_succ]
  exact lt_add_of_pos_right _ (by positivity)

def cutoff : ℕ :=
  ∑ k ∈ Finset.range 201, ∑ l ∈ Finset.range 201, (harmonicRat k - harmonicRat l).num.natAbs

private theorem avoids {p k l : ℕ} (h : cutoff < p) (hl : l < k) (hk : k ≤ 200) :
    ¬ p ∣ (harmonicRat k - harmonicRat l).num.natAbs := by
  have ne : (harmonicRat k - harmonicRat l).num ≠ 0 := by
    simpa using (sub_pos.mpr (harmonic_strict hl)).ne'
  intro hd
  apply h.not_ge
  apply le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd)
  unfold cutoff
  exact le_trans (Finset.single_le_sum (f := fun j => (harmonicRat k - harmonicRat j).num.natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show l < 201 by omega)))
    (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range 201, (harmonicRat i - harmonicRat j).num.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show k < 201 by omega)))

private lemma away_sum {p : ℕ} (hp : p.Prime) : ∀ s : Finset ℕ, (∀ t ∈ s, ¬ p ∣ t) →
      ¬ p ∣ (∑ t ∈ s, (1 : ℚ) / (t : ℚ)).den := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      intro hdvd
      have hmul := dvd_trans hdvd (Rat.add_den_dvd _ _)
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · have hden_a : ((1 : ℚ) / (a : ℚ)).den ∣ a := by
          have hq : (1 : ℚ) / (a : ℚ) = Rat.divInt 1 a := by rw [Rat.divInt_eq_div]; rfl
          rw [hq]
          exact Int.ofNat_dvd.mp (Rat.den_dvd 1 a)
        exact hs a (Finset.mem_insert_self a s') (dvd_trans h1 hden_a)
      · exact ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) h2

private def Good (q : ℚ) : Prop := ¬ 2 ∣ q.den

private lemma Good.sub {a b : ℚ} (ha : Good a) (hb : Good b) : Good (a-b) :=
  fun h => (Nat.prime_two.dvd_mul.mp (dvd_trans h (Rat.sub_den_dvd a b))).elim ha hb

private lemma Good.scale {a : ℚ} (ha : Good a) (n : ℕ) : Good (n*a) := by
  intro h
  have hd := Nat.prime_two.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd (n:ℚ) a))
  exact ha (hd.resolve_left (by simp))

private lemma halve (x b : ℕ) :
    Good ((harmonicRat b - harmonicRat x) - (harmonicRat (b/2) - harmonicRat (x/2))/2) := by
  let S := fun (n : ℕ) => ∑ t ∈ (Finset.Icc 1 n).filter (fun t => ¬ 2 ∣ t), (1 : ℚ) / t
  have hn (n : ℕ) : Good (S n) :=
    away_sum Nat.prime_two _ (fun _ h => (Finset.mem_filter.mp h).2)
  have e (n : ℕ) : (2:ℚ) * harmonicRat n = harmonicRat (n/2) + 2 * S n := by
    simpa [S] using (prime_mul_harmonicRat_split (n := n) Nat.prime_two)
  convert (hn b).sub (hn x) using 1
  linarith [e b, e x]

private lemma half_even {b x c : ℕ} (hx : x < b)
    (h : Good (c * (harmonicRat b - harmonicRat x) / 2)) : 2 ∣ c := by
  induction b using Nat.strong_induction_on generalizing x with
  | h b ih =>
    by_cases lt : x/2 < b/2
    · apply ih (b/2) (by omega) lt
      convert (h.scale 2).sub ((halve x b).scale c) using 1
      push_cast
      ring
    · have e : b = x+1 := by omega
      rw [e, harmonicRat_succ] at h
      have g : Good ((c:ℚ)/2) := by
        convert h.scale (x+1) using 1
        push_cast
        field_simp
        ring
      let r := (c:ℚ)/2
      have cr : (c:ℤ) * r.den = 2 * r.num := by
        have he : (c:ℚ) / 2 = (r.num:ℚ) / r.den := (Rat.num_div_den r).symm
        have z := (div_eq_div_iff (by norm_num) (by positivity)).mp he
        rw [mul_comm (r.num:ℚ)] at z
        exact_mod_cast z
      have d : 2 ∣ c * r.den := by
        apply Int.ofNat_dvd.mp
        push_cast
        exact ⟨r.num,cr⟩
      exact (Nat.prime_two.dvd_mul.mp d).resolve_right g

private lemma length_bound {b x c : ℕ} (hx : x < b) (hc : 1 ≤ c)
    (h : Good (c * (harmonicRat b - harmonicRat x))) : b - x < 2*c := by
  induction b using Nat.strong_induction_on generalizing x c with
  | h b ih =>
    by_cases lt : x/2 < b/2
    · have g : Good (c * (harmonicRat (b/2) - harmonicRat (x/2)) / 2) := by
        convert h.sub ((halve x b).scale c) using 1
        ring
      obtain ⟨d,hd⟩ := half_even lt g
      rw [hd] at g
      push_cast at g
      have gd : Good (d * (harmonicRat (b/2) - harmonicRat (x/2))) := by
        convert g using 1
        ring
      have := ih (b/2) (by omega) lt (by omega : 1 ≤ d) gd
      omega
    · omega

/-- A dyadic obstruction, independent of any prime asymptotic. -/
theorem singleton_length_bound {b x c : ℕ} {m : ℤ} (hx : x < b) (hc : 1 ≤ c)
    (he : harmonicRat b - harmonicRat x + 1 / (c : ℚ) = m) : b - x < 2*c := by
  apply length_bound hx hc
  rw [show (c:ℚ) * (harmonicRat b - harmonicRat x) = ((c:ℤ) * m - 1 : ℤ) by
    push_cast
    field_simp at he
    linarith]
  unfold Good
  rw [Rat.den_intCast]
  decide

theorem band_prime_dvd {b x p : ℕ} (hx : x ≤ 3 * (b / 7)) (hp : p.Prime)
    (ht : cutoff < p) (hl : b < 200*p) (hu : p ≤ b) :
    p ∣ (harmonicRat b - harmonicRat x).den := by
  let S := fun (n : ℕ) => ∑ t ∈ (Finset.Icc 1 n).filter (fun t => ¬ p ∣ t), (1 : ℚ) / t
  let q := harmonicRat b - harmonicRat x
  let r := harmonicRat (b/p) - harmonicRat (x/p)
  let z := q - (S b - S x)
  have eq : r = (p : ℚ) * z := by
    have e : (p : ℚ) * harmonicRat b = harmonicRat (b/p) + p * S b :=
      prime_mul_harmonicRat_split hp
    have f : (p : ℚ) * harmonicRat x = harmonicRat (x/p) + p * S x :=
      prime_mul_harmonicRat_split hp
    unfold z q r
    linarith
  have cross : r.num * (z.den : ℤ) = (p : ℤ) * z.num * r.den := by
    have e : (r.num : ℚ) / r.den = (p : ℚ) * ((z.num : ℚ) / z.den) := by
      rw [Rat.num_div_den, Rat.num_div_den, eq]
    rw [← mul_div_assoc] at e
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp e
  have hd : (p : ℤ) ∣ r.num * z.den := by rw [cross]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd' : p ∣ r.num.natAbs * z.den := by
    simpa [Int.natAbs_mul] using (Int.natCast_dvd.mp hd)
  have hz : p ∣ z.den := (hp.dvd_mul.mp hd').resolve_left
    (avoids ht (floor_div_lt_of_small_x hx hp.pos hu)
      (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp.pos).mpr hl)))
  have hn (n : ℕ) : ¬ p ∣ (S n).den := away_sum hp _ (fun _ h => (Finset.mem_filter.mp h).2)
  refine (hp.dvd_mul.mp (dvd_trans hz (Rat.sub_den_dvd q (S b - S x)))).resolve_right ?_
  intro h
  exact (hp.dvd_mul.mp (dvd_trans h (Rat.sub_den_dvd (S b) (S x)))).elim (hn b) (hn x)

/-- A sufficient prime distribution estimate, separated from the form construction. -/
def PrimeSupply (b : ℕ) : Prop :=
  Real.exp (99/100 * (b : ℝ)) <
    ((∏ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ b < 200*p), p : ℕ) : ℝ)

theorem no_large_start {b x c : ℕ} {m : ℤ} (hb : 490 ≤ b) (hx : x < b)
    (h : 3 * (b / 7) < x) (hc : 1 ≤ c)
    (he : harmonicRat b - harmonicRat x + 1 / (c : ℚ) = m) : False := by
  obtain ⟨l,u,_⟩ := large_x_distance_bound (a := b / 7) (by omega) h hx (by omega)
  have pos : (0 : ℝ) < (harmonicRat b : ℝ) - harmonicRat x := lt_of_lt_of_le (by positivity) l
  have hl := singleton_length_bound hx hc he
  have er := congrArg (fun t : ℚ => (t : ℝ)) he
  push_cast at er
  have smallC : c < 10 := by
    by_contra! hn
    have le : (1:ℝ) / c ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    have a : (0:ℤ) < m := by
      exact_mod_cast (show (0:ℝ) < m by linarith [show (0:ℝ) < 1/c by positivity])
    have d : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega
  have hx1 : 1 ≤ x := by omega
  have xp : (0 : ℝ) < x := by positivity
  have rat : (b : ℝ) / x < 3 / 2 := by
    rw [div_lt_div_iff₀ xp (by norm_num)]
    exact_mod_cast (show b * 2 < 3 * x by omega)
  have small : (harmonicRat b : ℝ) - harmonicRat x < 1/2 :=
    lt_of_le_of_lt (harmonicReal_diff_le_log hx1 hx.le)
      (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (b:ℝ)/x by positivity)])
  by_cases one : c = 1
  · subst c
    norm_num at er
    have a : (1:ℤ) < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
    have d : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith)
    omega
  · have le : (1:ℝ) / c ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ c by omega))
    have a : (0:ℤ) < m := by
      exact_mod_cast (show (0:ℝ) < m by linarith [show (0:ℝ) < 1/c by positivity])
    have d : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega

/-- Unconditional finiteness in the large-start region, with b < 490. -/
theorem large_start_finite :
    {t ∈ Solutions | 3 * (t.2.1 / 7) < t.1}.Finite := by
  refine (finite_bounded 489).subset ?_
  rintro ⟨x,b,c⟩ ⟨sol,h⟩
  refine ⟨sol, ?_⟩
  change b ≤ 489
  by_contra! hb
  obtain ⟨hx,hc,m,he⟩ := sol
  exact no_large_start (by omega : 490 ≤ b) hx h hc he

theorem no_solution_of_inputs {b x c : ℕ} {m : ℤ} (hb : 490 ≤ b)
    (ht : 200 * cutoff ≤ b) (hf : FormAt b) (hp : PrimeSupply b)
    (hx : x < b) (hc : 1 ≤ c)
    (he : harmonicRat b - harmonicRat x + 1 / (c : ℚ) = m) : False := by
  by_cases h : x ≤ 3 * (b / 7)
  · let s := (Finset.Icc 1 b).filter (fun p => p.Prime ∧ b < 200*p)
    have hd : (∏ p ∈ s, p) ∣ c := by
      apply Finset.prod_primes_dvd
      · exact fun p hmem => (Finset.mem_filter.mp hmem).2.1.prime
      intro p hmem
      obtain ⟨hi,pr,lt⟩ := Finset.mem_filter.mp hmem
      rw [← singleton_reduced_denom_eq_c hc he]
      exact band_prime_dvd h pr (by omega) lt (Finset.mem_Icc.mp hi).2
    have big : Real.exp (99/100 * (b:ℝ)) < c :=
      lt_of_lt_of_le hp (by exact_mod_cast Nat.le_of_dvd hc hd)
    have sep := separation_of_form hb hf hx m
    have er := congrArg (fun t : ℚ => (t : ℝ)) he
    push_cast at er
    rw [show (harmonicRat b : ℝ) - harmonicRat x - m = -(1/(c:ℝ)) by linarith,
      abs_neg, abs_of_pos (by positivity), neg_mul, Real.exp_neg, ← one_div] at sep
    exact (one_div_lt_one_div_of_lt (Real.exp_pos _) big).asymm sep
  · exact no_large_start hb hx (by omega) hc he

theorem singleton_finite_of_inputs
    (forms : ∀ᶠ b in atTop, FormAt b)
    (primes : ∀ᶠ b in atTop, PrimeSupply b) : Solutions.Finite := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (forms.and primes)
  refine (finite_bounded (max B (max 490 (200 * cutoff)))).subset ?_
  rintro ⟨x,b,c⟩ sol
  refine ⟨sol, ?_⟩
  change b ≤ _
  by_contra! high
  obtain ⟨hx,hc,m,he⟩ := sol
  obtain ⟨hf,hp⟩ := hB b (by omega)
  exact no_solution_of_inputs (by omega) (by omega) hf hp hx hc he

def primeProduct (b : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, p

/-- A fixed-precision consequence of the prime number theorem. -/
def PrimeEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, Real.exp (999/1000 * (n : ℝ)) < primeProduct n ∧
    (primeProduct n : ℝ) < Real.exp (1001/1000 * (n : ℝ))

private theorem split_product {k b : ℕ} (h : k ≤ b) :
    primeProduct b = primeProduct k *
      ∏ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ k < p), p := by
  unfold primeProduct
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p ≤ k)]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨l,_⟩,pr⟩,u⟩ => ⟨⟨l,u⟩,pr⟩,
      fun ⟨⟨l,u⟩,pr⟩ => ⟨⟨⟨l,u.trans h⟩,pr⟩,u⟩⟩
  · simp only [Finset.filter_filter, not_le]

private theorem product_gap {k b : ℕ} {t : ℝ} (h : k ≤ b)
    (lo : Real.exp (999/1000 * (b : ℝ)) < primeProduct b)
    (hi : (primeProduct k : ℝ) < Real.exp (1001/1000 * (k : ℝ)))
    (gap : 1001/1000 * (k : ℝ) + t ≤ 999/1000 * (b : ℝ)) :
    Real.exp t < ((∏ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ k < p), p : ℕ) : ℝ) := by
  rw [split_product h, Nat.cast_mul] at lo
  by_contra! bad
  exact lo.not_ge ((mul_le_mul hi.le bad (by positivity) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr gap))

theorem primeSupply_of_estimate (est : PrimeEstimate) : ∀ᶠ b in atTop, PrimeSupply b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 est
  refine eventually_atTop.2 ⟨200*N, fun b hb => ?_⟩
  have low := (hN b (by omega)).1
  have gap := product_gap (k := b/200) (b := b) (t := 99/100 * (b : ℝ)) (by omega) low
    (hN _ (by omega)).2 (by
      have h : 200 * ((b/200 : ℕ) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast (show 200 * (b/200) ≤ b by omega)
      linarith [(Nat.cast_nonneg (α := ℝ) b)])
  simp_rw [Nat.div_lt_iff_lt_mul (show 0 < 200 by decide), mul_comm _ 200] at gap
  exact gap

/-- Paper Theorem A, conditional on the linear-form construction. -/
theorem eventual_separation_of_forms (forms : ∀ᶠ b in atTop, FormAt b) :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℕ, x < b → ∀ m : ℤ,
      Real.exp (-(99/100 : ℝ) * b) <
        |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - m| := by
  filter_upwards [forms, eventually_ge_atTop 490] with b hf hb x hx m
  exact separation_of_form hb hf hx m

/-- Paper Corollary B with both remaining inputs explicit. -/
theorem singleton_finite_of_form_and_prime_estimate
    (forms : ∀ᶠ b in atTop, FormAt b) (est : PrimeEstimate) : Solutions.Finite :=
  singleton_finite_of_inputs forms (primeSupply_of_estimate est)

end Erdos288.SingletonForm
end

/-
## 素数定理

本节取自 open-math-agents 已合并的 Erdős 1094 证明的素数定理部分，保留到所需的两个极限。
https://github.com/lefttosolve2/open-math-agents/blob/b454b84e83c4c4183c6059668dc21700a18ffe0e/proofs/Erdos1094.erdos_1094.R1.H2.lean
Apache-2.0，作者和版权声明见下文。
-/
section S153_Part_PNT
/-
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin H. Wilson, Alastair Irving
-/
/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/
/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Yury Kudryashov
-/
/-
Copyright (c) 2021 Vladimir Goryachev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Vladimir Goryachev, Kyle Miller, Kim Morrison, Eric Rodriguez
-/
/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Patrick Massot
-/
/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne
-/
/-
Copyright (c) 2022 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
/-
Copyright (c) 2022 Dylan MacKenzie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan MacKenzie
-/
noncomputable section
open Set Filter MeasureTheory Finset Real Complex Asymptotics
open scoped Topology ContDiff RealInnerProductSpace FourierTransform
namespace FourierTransform
set_option maxHeartbeats 1000000 in
lemma fourier_sub {E F:Type*} [AddCommGroup E] [AddCommGroup F]
    [FourierTransform E F] [FourierAdd E F] (f g:E):
    𝓕 (f - g)=𝓕 f - 𝓕 g:=
  map_sub (AddMonoidHom.mk' 𝓕 fourier_add) f g
end FourierTransform
set_option maxHeartbeats 1000000 in
lemma hasCompactSupport_indicator {α E:Type*} [TopologicalSpace α] [Zero E]
    {s:Set α} {f:α→E} (hs:IsCompact (closure s)):
    HasCompactSupport (s.indicator f):=
  hs.of_isClosed_subset isClosed_closure (closure_mono support_indicator_subset)
set_option maxHeartbeats 1000000 in
lemma HasCompactSupport.comp_exp {E:Type*} [Zero E] {f:ℝ→E}
    (hf:HasCompactSupport f) (h:0∉tsupport f):HasCompactSupport (f ∘ Real.exp):=by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hf ⊢
  exact ⟨Real.tendsto_exp_atBot <| notMem_tsupport_iff_eventuallyEq.mp h,
    Real.tendsto_exp_atTop hf.2⟩
set_option maxHeartbeats 1000000 in
lemma HasCompactSupport.exists_bound_iteratedFDeriv
    {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f:E→F}
    (hc:HasCompactSupport f) (hf:ContDiff ℝ ∞ f) (n:ℕ):
    ∃ A:ℝ, 0 ≤ A∧ ∀ i ≤ n, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ A:=by
  have hb (i:ℕ): ∃ A:ℝ, 0 ≤ A∧ ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ A:=by
    have hi:Continuous (fun x↦‖_root_.iteratedFDeriv ℝ i f x‖):=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨x, hx⟩:=hi.exists_forall_ge_of_hasCompactSupport ((hc.iteratedFDeriv i).norm)
    exact ⟨_, norm_nonneg _, hx⟩
  induction n with
  | zero=>
      obtain ⟨A, hA, hb⟩:=hb 0
      refine ⟨A, hA, ?_⟩
      intro i hi x
      have hi0:i=0:=Nat.eq_zero_of_le_zero hi
      subst i
      exact hb x
  | succ n ih=>
      obtain ⟨A, hA, hA'⟩:=ih
      obtain ⟨B, hB, hB'⟩:=hb (n+1)
      refine ⟨max A B, hA.trans (le_max_left _ _), fun i hi x↦ ?_⟩
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact (hA' i hi x).trans (le_max_left _ _)
      · exact (hB' x).trans (le_max_right _ _)
namespace SchwartzMap
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 1000000 in
theorem continuous_seminorm (k n:ℕ):
    Continuous (SchwartzMap.seminorm ℝ k n:𝓢(E, F)→ℝ):=
  (schwartz_withSeminorms ℝ E F).continuous_seminorm (k, n)
end SchwartzMap
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
-/
set_option maxHeartbeats 1000000 in
theorem MeasureTheory.eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero
    {μ:Measure ℝ} {f:ℝ→E} {a:ℝ} (hf:f=ᶠ[𝓝 a] 0):
    ∀ᶠ b in 𝓝 a, ∫ x in Set.Ioi b, f x ∂μ= ∫ x in Set.Ioi a, f x ∂μ:=by
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ hf] with b hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  simp only [Set.indicator_apply, Set.mem_Ioi]
  by_cases hx:x∈Set.uIcc a b
  · simp [show f x=0 from hb hx]
  split_ifs with h₁ h₂ h₂ <;> first
    | rfl
    | exact (hx (Set.mem_uIcc.mpr (.inr ⟨h₁.le, not_lt.mp h₂⟩))).elim
    | exact (hx (Set.mem_uIcc.mpr (.inl ⟨h₂.le, not_lt.mp h₁⟩))).elim
set_option maxHeartbeats 1000000 in
theorem MeasureTheory.integrable_comp_exp (g:ℝ→E):
    Integrable (fun x↦Real.exp x • g (Real.exp x))↔IntegrableOn g (Ioi 0):=by
  rw [← integrableOn_univ, ← Real.range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _↦(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
set_option maxHeartbeats 1000000 in
theorem MeasureTheory.integrableOn_comp_log_Ioi_zero (g:ℝ→E):
    IntegrableOn (fun x↦x⁻¹ • g (Real.log x)) (Ioi 0)↔Integrable g:=by
  simpa using (MeasureTheory.integrable_comp_exp (fun x↦x⁻¹ • g (Real.log x))).symm
end
section
open intervalIntegral
variable {x₀:ℝ} {a:ℕ} {f:ℝ→ℝ}
set_option maxHeartbeats 1000000 in
private theorem intervalIntegrable_subset_of_integrableOn
    (hfi:IntegrableOn f (Icc x₀ (x₀+a)))
    (k:ℕ) (hk:k+1 ≤ a):IntervalIntegrable f volume (x₀+k) (x₀+ ↑(k+1)):=by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by simp)]
  apply Set.Icc_subset_Icc <;> simp [-Nat.cast_add, hk]
set_option maxHeartbeats 1000000 in
theorem AntitoneOn.sum_le_integral_of_integrableOn (hf:AntitoneOn f (Ioc x₀ (x₀+a)))
    (hfi:IntegrableOn f (Icc x₀ (x₀+a))):
    ∑ i∈ .range a, f (x₀+ ↑(i+1)) ≤ ∫ x in x₀..x₀+a, f x:=
  have hii:=intervalIntegrable_subset_of_integrableOn hfi
  calc
  _= ∑ i∈ .range a, ∫ _ in x₀+i..x₀+ ↑(i+1), f (x₀+ ↑(i+1)):=by simp
  _ ≤ ∑ i∈ .range a, ∫ x in x₀+i..x₀+ ↑(i+1), f x:=by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have:=hii _ hi
    rify at hi this ⊢
    exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _↦by apply hf <;> grind
  _=_:=by
    convert sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]
end
set_option maxHeartbeats 1000000 in
theorem integrable_inv_one_add_mul_sq {b:ℝ} (hb:b ≠ 0):
    Integrable fun x↦(1+(b*x)^2)⁻¹:=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)
set_option maxHeartbeats 1000000 in
theorem LSeriesSummable_of_sum_range_le_and_nonneg {s:ℂ} {f:ℕ→ℝ} {C:ℝ}
    (hO: ∀ n, ∑ k∈range n, f k ≤ C*n) (hf: ∀ n, 0 ≤ f n) (hs:1 < s.re):
    LSeriesSummable (fun n↦f n) s:=by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r:=1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c:=2*C) _ fun n↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _↦hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k∈range (2*n), f k:=sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _↦hf k
    _ ≤ _:=(hO (2*n)).trans_eq (by grind)
set_option maxHeartbeats 1000000 in
theorem Real.fourierChar_mul_log_div_two_pi {x:ℝ} (hx:0 < x) (t:ℝ):
    (𝐞 (t*Real.log x/(2*π)):ℂ)=(x:ℂ)^(t*I):=by
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 1
  push_cast
  field
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
set_option maxHeartbeats 1000000 in
theorem Real.tendsto_integral_cpow_mul_I_smul_atTop (f:ℝ→E):
    Tendsto (fun x:ℝ↦ ∫ t:ℝ, (x:ℂ)^(t*I) • f t) atTop (𝓝 0):=by
  have h:Tendsto (fun x↦ -(log x/(2*π))) atTop (cocompact ℝ):=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, fourierChar_mul_log_div_two_pi hx]
end
set_option maxHeartbeats 1000000 in
lemma integral_cexp_neg_mul_Ioi_neg_log {x:ℝ} (hx:0 < x) {s:ℂ} (hs:0 < s.re):
    ∫ u in Ioi (-Real.log x), Complex.exp (-s*u)=(x:ℂ)^s/s:=by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]
namespace Finset
set_option maxHeartbeats 1000000 in
theorem sum_range_by_parts' {R M:Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f:ℕ→R) (g:ℕ→M) (n:ℕ):
    ∑ i∈range n, f i • g i=
      (∑ i∈range n, f i) • g (n - 1) -
        ∑ i∈range (n - 1), (∑ j∈range (i+1), f j) • (g (i+1) - g i):=by
  cases n with
  | zero=> simp
  | succ n=>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero=> simp
    | succ n ih=>
      rw [sum_range_succ (f:=fun i↦f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel
end Finset
namespace Finset
variable {R:Type*} {f c g:ℕ→R} {n:ℕ}
variable [Ring R] [PartialOrder R] [IsOrderedRing R]
set_option maxHeartbeats 1000000 in
theorem sum_mul_le_sum_mul_of_sum_range_le
    (hfc: ∀ k ≤ n, ∑ i∈range k, f i ≤ ∑ i∈range k, c i) (hg₀:0 ≤ g)
    (hg:AntitoneOn g (Set.Iio n)):
    ∑ i∈range n, f i*g i ≤ ∑ i∈range n, c i*g i:=by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk:k ≤ n):0 ≤ ∑ i∈range k, (c i - f i):=by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, sum_range_by_parts' (fun i↦c i - f i) g n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi↦ ?_).trans (mul_nonneg (hD n le_rfl) (hg₀ (n - 1)))
  have hi':i < n - 1:=mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i+1) (by lia))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (Nat.le_succ i)))
end Finset
set_option maxHeartbeats 1000000 in
theorem Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo {a b c d:ℝ} (hab:a < b)
    (hbc:b ≤ c) (hcd:c < d):
    ∃ ψ:ℝ→ℝ, ContDiff ℝ ∞ ψ∧HasCompactSupport ψ∧tsupport ψ ⊆ Ioo a d∧
      (Icc b c).indicator 1 ≤ ψ∧ψ ≤ (Ioo a d).indicator 1∧
      ∫ x, ψ x∈Icc (c - b) (d - a):=by
  let ψ:ContDiffBump ((b+c)/2):=
    ⟨(c - b)/2+min (b - a) (d - c)/3, (c - b)/2+2*min (b - a) (d - c)/3,
      by grind, by grind⟩
  have hts:tsupport ψ ⊆ Ioo a d:=by
    grind [ψ.tsupport_eq, Real.closedBall_eq_Icc]
  have hle:(Icc b c).indicator 1 ≤ ψ:=fun x↦by
    by_cases hx:x∈Icc b c
    · rw [indicator_of_mem hx, Pi.one_apply, ψ.one_of_mem_closedBall ?h]
      case h=> grind [Real.closedBall_eq_Icc]
    · simpa [indicator_of_notMem hx] using ψ.nonneg
  have hle': ⇑ψ ≤ (Ioo a d).indicator 1:=fun x↦by
    by_cases hx:x∈Ioo a d
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact ψ.le_one
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h↦hx (hts h)]
  have hint:Integrable ψ:=ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hind {s:Set ℝ} (hs:MeasurableSet s) (hs':volume s ≠ ⊤):
      Integrable (s.indicator (1:ℝ→ℝ)):=
    (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts, hle, hle', ?_, ?_⟩
  · rw [← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (hind measurableSet_Icc (by simp)) hint hle
  · rw [← volume_real_Ioo_of_le (by linarith), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono hint (hind measurableSet_Ioo (by simp)) hle'
section
variable {R:Type*} [TopologicalSpace R] {g:ℝ→R} (u v:ℝ) (f:ℕ→R) {x:ℝ}
set_option maxHeartbeats 1000000 in
theorem HasCompactSupport.summable_mul_natCast_div [NonUnitalNonAssocSemiring R]
    (hg:HasCompactSupport g) (hx:x ≠ 0):Summable fun n:ℕ↦f n*g (n/x):=by
  obtain ⟨M, hM⟩:=hg.isCompact.isBounded.subset_closedBall 0
  refine summable_of_hasFiniteSupport <| (Set.finite_Iic ⌈M* |x|⌉₊).subset fun n hn↦ ?_
  have:=hM (subset_tsupport _ (right_ne_zero_of_mul hn))
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_div, Nat.abs_cast,
    div_le_iff₀ (abs_pos.mpr hx)] at this
  exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))
set_option maxHeartbeats 1000000 in
theorem tsum_mul_indicator_Ico_natCast_div [NonAssocSemiring R] (hx:0 < x):
    ∑' n:ℕ, f n*(Set.Ico u v).indicator 1 (n/x)= ∑ n∈Ico ⌈u*x⌉₊ ⌈v*x⌉₊, f n:=by
  rw [tsum_eq_sum (s:=Ico ⌈u*x⌉₊ ⌈v*x⌉₊)]
  · refine sum_congr rfl fun n hn↦ ?_
    simp_all [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀]
  · simp+contextual [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, hx]
end
end
section
/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open scoped Nat.Prime
open Asymptotics Filter MeasureTheory
namespace Chebyshev
set_option maxHeartbeats 1000000 in
theorem sum_range_vonMangoldt_le (N:ℕ): ∑ i∈range N, Λ i ≤ (log 4+4)*N:=by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp:N - 1=⌊(N:ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith:(N:ℝ) - 1 ≤ N)]
set_option maxHeartbeats 1000000 in
theorem isLittleO_psi_sub_theta_id:(ψ - θ)=o[atTop] id:=by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto (by intro x hx; simpa using congrArg Real.sqrt hx)]
  apply Tendsto.congr (fun x=> (Real.sqrt_div_self' (x:=x)).symm)
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_sqrt_atTop)
end Chebyshev
end
/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
noncomputable section
open scoped Topology ContDiff
open Filter Metric Real Finset Function
namespace SchwartzMap
variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {φ:E→ℝ} (hφ:ContDiff ℝ ∞ φ) (hφc:HasCompactSupport φ) (hφ1:φ=ᶠ[𝓝 0] 1)
  (f:𝓢(E, F))
set_option maxHeartbeats 1000000 in
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (hφ:ContDiff ℝ ∞ φ) (hφc:HasCompactSupport φ)
    (hφ1:φ=ᶠ[𝓝 0] 1) (f:𝓢(E, F)) (k n:ℕ):
    Tendsto
      (fun ε:ℝ↦(smulLeftCLM F (fun x↦φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0):=by
  obtain ⟨r, hr, hφr⟩:=eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩:=hφc.exists_bound_iteratedFDeriv hφ n
  have hψ: ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z↦φ z - 1) y‖ ≤ A+1:=by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g:=fun ε↦
      ‖ε‖*(∑ i∈range (n+1), n.choose i*(A+1)*f.seminorm ℝ (k+1) (n - i))/r)
    (.of_forall fun _↦apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0:ℝ) one_pos] with ε hε
  have hg: ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y↦φ (ε • y) - 1) x‖ ≤ A+1:=by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f:=fun z↦φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul: ⇑(smulLeftCLM F (fun x↦φ (ε • x)) f - f)=fun x↦(φ (ε • x) - 1) • f x:=by
    ext x
    simp [show (fun x↦φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have:(fun y↦(φ (ε • y) - 1) • f y)=ᶠ[𝓝 x] 0:=by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _=(0:ℝ):=by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _:=by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖^k*‖iteratedFDeriv ℝ n (fun y↦(φ (ε • y) - 1) • f y) x‖*(‖ε‖*‖x‖):=by
          gcongr
      _ ≤ ‖ε‖* ∑ i∈range (n+1), n.choose i*
            ‖iteratedFDeriv ℝ i (fun y↦φ (ε • y) - 1) x‖*
            (‖x‖^(k+1)*‖iteratedFDeriv ℝ (n - i) f x‖):=by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _↦by ring).le
      _ ≤ _:=by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x
set_option maxHeartbeats 1000000 in
theorem tendsto_smulLeftCLM_comp_smul (hφ:ContDiff ℝ ∞ φ) (hφc:HasCompactSupport φ)
    (hφ1:φ=ᶠ[𝓝 0] 1) (f:𝓢(E, F)):
    Tendsto (fun ε:ℝ↦smulLeftCLM F (fun x↦φ (ε • x)) f) (𝓝 0) (𝓝 f):=by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)
set_option maxHeartbeats 1000000 in
theorem dense_hasCompactSupport [FiniteDimensional ℝ E]:
    Dense {f:𝓢(E, F) | HasCompactSupport (f:E→F)}:=by
  intro f
  set b:ContDiffBump (0:E):=⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs:HasCompactSupport (fun x↦b (ε • x)):=b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right
end SchwartzMap
end
/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/
noncomputable section
open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap Function
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1000000 in
structure IsWienerIkehara (f:ℕ→ℝ) (C A:ℝ) (G:ℂ→ℂ):Prop where
  nonneg:0 ≤ f
  sum_range_le (n:ℕ): ∑ i∈ .range n, f i ≤ C*n
  continuousOn:ContinuousOn G {s | 1 ≤ s.re}
  eqOn:EqOn G (fun s↦LSeries (fun n↦(f n:ℂ)) s - A/(s - 1)) {s | 1 < s.re}
namespace IsWienerIkehara
variable {f:ℕ→ℝ} {C A:ℝ} {G:ℂ→ℂ}
set_option maxHeartbeats 1000000 in
lemma C_nonneg (h:IsWienerIkehara f C A G):0 ≤ C:=
  (h.nonneg 0).trans (by simpa using h.sum_range_le 1)
end IsWienerIkehara
namespace WienerIkehara
section FourierSeminorm
variable (ψ:𝓢(ℝ, ℂ)) (u:ℝ)
set_option maxHeartbeats 1000000 in
abbrev fourierSeminorm:ℝ:=(𝓕 ψ).seminorm ℝ 0 0+(𝓕 ψ).seminorm ℝ 2 0
set_option maxHeartbeats 1000000 in
lemma fourierSeminorm_nonneg:0 ≤ fourierSeminorm ψ:=by
  positivity
set_option maxHeartbeats 1000000 in
lemma continuous_fourierSeminorm:Continuous fourierSeminorm:=by
  exact ((SchwartzMap.continuous_seminorm 0 0).comp FourierTransform.continuous_fourier).add
    ((SchwartzMap.continuous_seminorm 2 0).comp FourierTransform.continuous_fourier)
set_option maxHeartbeats 1000000 in
lemma norm_fourier_le_fourierSeminorm_mul:‖𝓕 ψ u‖ ≤ fourierSeminorm ψ*(1+u^2)⁻¹:=by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity:(0:ℝ) < 1+u^2), fourierSeminorm]
  have h:=norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]
set_option maxHeartbeats 1000000 in
lemma norm_term_mul_le (x:ℝ) (f:ℕ→ℂ) (n:ℕ):
    ‖term f 1 n*𝓕 ψ ((2*π)⁻¹*log (n/x))‖ ≤
      fourierSeminorm ψ*(‖f n‖/n*(1+((2*π)⁻¹*log (n/x))^2)⁻¹):=by
  rw [term_of_ne_zero' one_ne_zero, cpow_one, norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (‖f n‖/n)*
        (fourierSeminorm ψ*(1+((2*π)⁻¹*log (n/x))^2)⁻¹):=
      mul_le_mul_of_nonneg_left
        (norm_fourier_le_fourierSeminorm_mul ψ ((2*π)⁻¹*log (n/x))) (by positivity)
    _=_:=by ring
set_option maxHeartbeats 1000000 in
lemma norm_setIntegral_fourier_le (x:ℝ):
    ‖∫ u in Ici (-log x), 𝓕 ψ ((2*π)⁻¹*u)‖ ≤
      fourierSeminorm ψ* ∫ u, (1+((2*π)⁻¹*u)^2)⁻¹:=by
  have hint:Integrable fun u:ℝ↦fourierSeminorm ψ*(1+((2*π)⁻¹*u)^2)⁻¹:=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u↦norm_fourier_le_fourierSeminorm_mul ψ _)).trans
    (setIntegral_le_integral hint
      (.of_forall fun _↦mul_nonneg (fourierSeminorm_nonneg ψ) (by positivity)))
end FourierSeminorm
section Weight
set_option maxHeartbeats 1000000 in
def weight (t:ℝ):ℝ:=(t*(1+((2*π)⁻¹*log t)^2))⁻¹
variable {a c t x:ℝ} {n:ℕ}
set_option maxHeartbeats 1000000 in
lemma weight_nonneg (ht:0 ≤ t):0 ≤ weight t:=by rw [weight]; positivity
set_option maxHeartbeats 1000000 in
lemma hasDerivAt_weight (ht:t ≠ 0):HasDerivAt weight
    (-((2*π)⁻¹^2*(log t+1)^2+(1 - (2*π)⁻¹)*(1+(2*π)⁻¹))*weight t^2) t:=by
  have hden:=(hasDerivAt_id t).mul
    ((((hasDerivAt_log ht).const_mul ((2*π)⁻¹)).pow 2).const_add 1)
  have hn:t*(1+((2*π)⁻¹*log t)^2) ≠ 0:=
    mul_ne_zero ht (ne_of_gt (by positivity))
  convert! hden.inv hn using 1 <;>
    simp only [weight, id_eq, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, one_mul]
  field_simp [ht, Real.pi_ne_zero]
  ring_nf
  simp [Real.pi_ne_zero]
set_option maxHeartbeats 1000000 in
lemma antitoneOn_weight:AntitoneOn weight (Ioi 0):=by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _↦(hasDerivAt_weight (by grind)).continuousAt.continuousWithinAt)
    (fun _ _↦(hasDerivAt_weight (fun _↦by simp_all)).hasDerivWithinAt)
    fun x _↦ ?_
  have:0 < 1 - (2*π)⁻¹:=by grind [two_le_pi, inv_lt_one_of_one_lt₀]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity
set_option maxHeartbeats 1000000 in
lemma integrableOn_mul_weight_div (hc:0 < c):
    IntegrableOn (fun t↦a*weight (t/c)) (Ici 0):=by
  have (t) (ht:0 < t):
      t⁻¹ • (a*c*(1+((2*π)⁻¹*(log t - log c))^2)⁻¹)=a*weight (t/c):=by
    simp [weight, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    (fun t ht↦this t (Set.mem_Ioi.mp ht)) measurableSet_Ioi
set_option maxHeartbeats 1000000 in
lemma antitoneOn_inv_mul_weight_div (hx:0 < x):
    AntitoneOn (fun t↦x⁻¹*weight (t/x)) (Ioc 0 n):=by
  intro u hu v hv huv
  dsimp only
  gcongr
  exact antitoneOn_weight (div_pos hu.1 hx) (div_pos hv.1 hx) (by gcongr)
set_option maxHeartbeats 1000000 in
lemma integrableOn_inv_mul_weight_div (hx:0 < x):
    IntegrableOn (fun t↦x⁻¹*weight (t/x)) (Icc 0 n):=
  .mono_set (integrableOn_mul_weight_div (by positivity)) Icc_subset_Ici_self
set_option maxHeartbeats 1000000 in
lemma inv_mul_weight_div (hx:x ≠ 0):
    x⁻¹*weight (t/x)=(t*(1+((2*π)⁻¹*log (t/x))^2))⁻¹:=by
  grind [weight]
set_option maxHeartbeats 1000000 in
lemma inv_mul_weight_div_le_one (hx:x ≠ 0) (ht:1 ≤ t):x⁻¹*weight (t/x) ≤ 1:=by
  rw [inv_mul_weight_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)
set_option maxHeartbeats 1000000 in
lemma antitone_ite_weight (hx:0 < x):
    Antitone fun i:ℕ↦if i=0 then (1:ℝ) else x⁻¹*weight (i/x):=by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · grind
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_weight_div_le_one hx.ne' (mod_cast by grind)
  · gcongr
    exact antitoneOn_weight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) (by gcongr)
set_option maxHeartbeats 1000000 in
lemma sum_range_ite_weight_le (hx:1 ≤ x):
    ∑ i∈ .range n, (if i=0 then 1 else x⁻¹*weight (i/x)) ≤
      1+ ∫ t in Ioi 0, weight t:=by
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using add_nonneg zero_le_one
      (setIntegral_nonneg measurableSet_Ioi fun t ht↦weight_nonneg ht.le)
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1:ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹*weight (t/x):=by
      simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t↦x⁻¹*weight (t/x))
        (by simpa using antitoneOn_inv_mul_weight_div hx₀)
        (by simpa using integrableOn_inv_mul_weight_div hx₀)
    _= ∫ t in 0..m/x, weight t:=by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div weight hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, weight t:=by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using
          (integrableOn_mul_weight_div (a:=1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht↦weight_nonneg ht.le)
        (Filter.Eventually.of_forall fun _ hx↦hx.1)
end Weight
section Statistics
variable (f:ℕ→ℝ) (A:ℝ) (σ:ℝ) (φ:𝓢(ℝ, ℂ)) (x:ℝ)
set_option maxHeartbeats 1000000 in
def smoothedSum:ℂ:= ∑' n, term (fun n↦(f n:ℂ)) σ n*φ ((2*π)⁻¹*log (n/x))
set_option maxHeartbeats 1000000 in
def poleTerm:ℂ:=
  A* ↑(x^(1 - σ))* ∫ u in Ici (-log x), rexp (-u*(σ - 1))*φ ((2*π)⁻¹*u)
set_option maxHeartbeats 1000000 in
def remainder:ℂ:=smoothedSum f σ φ x - poleTerm A σ φ x
set_option maxHeartbeats 1000000 in
lemma poleTerm_one:poleTerm A 1 φ x=A* ∫ u in Ici (-log x), φ ((2*π)⁻¹*u):=by
  simp [poleTerm]
end Statistics
variable {f:ℕ→ℝ} {C A:ℝ} {G:ℂ→ℂ} (h:IsWienerIkehara f C A G)
section FourierIdentities
variable {x σ:ℝ} (ψ:𝓢(ℝ, ℂ)) (hx:0 < x) (hσ:1 < σ)
set_option maxHeartbeats 1000000 in
lemma smoothedSum_fourier_eq (h:IsWienerIkehara f C A G) (ψ:𝓢(ℝ, ℂ)) (hx:0 < x) (hσ:1 < σ):
    smoothedSum f σ (𝓕 ψ) x= ∫ t:ℝ, LSeries (fun n↦(f n:ℂ)) (σ+t*I)*ψ t*x^(t*I):=
  calc
    _= ∑' n, ∫ t, term (fun n↦(f n:ℂ)) σ n*𝐞 (-((2*π)⁻¹*log (n/x)*t)) • ψ t:=by
      simp [smoothedSum, fourier_coe, fourier_eq, integral_const_mul]
    _= ∫ t, ∑' n, _:=by
      refine integral_tsum_of_summable_integral_norm (fun n↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n↦(f n:ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t↦by simp)
      · simpa [integral_const_mul] using (LSeriesSummable_of_sum_range_le_and_nonneg
          h.sum_range_le h.nonneg (by simpa using hσ)).norm.mul_right (∫ t, ‖ψ t‖)
    _=_:=by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn:n=0
      · simp_all
      have hn':(0:ℝ) < n:=by positivity
      have harg: -((2*π)⁻¹*log (n/x)*t)=t*log x/(2*π) - t*log n/(2*π):=by
        rw [log_div hn'.ne' hx.ne']
        ring
      rw [harg, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
        fourierChar_mul_log_div_two_pi hx, fourierChar_mul_log_div_two_pi hn']
      simp [cpow_add, field, *]
set_option maxHeartbeats 1000000 in
lemma poleTerm_fourier_eq (ψ:𝓢(ℝ, ℂ)) (hx:0 < x) (hσ:1 < σ):
    poleTerm A σ (𝓕 ψ) x=A* ∫ t, (1/(σ+t*I - 1))*ψ t*x^(t*I):=by
  have hint:IntegrableOn (fun u↦rexp (-u*(σ - 1))) (Ici (-log x)):=by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [neg_mul, mul_neg, mul_comm] using
      exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [poleTerm, mul_assoc]
  congr 1
  calc
    _= ↑(x^(1 - σ))* ∫ u in Ici (-log x),
        ∫ t, (rexp (-u*(σ - 1)):ℂ) • 𝐞 (-(t*((2*π)⁻¹*u))) • ψ t:=by
      simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
    _= ↑(x^(1 - σ))* ∫ t, ∫ u in Ici (-log x), _:=
      congr(_* $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
        (by fun_prop) (.of_forall fun ⟨u, t⟩↦by simp [Complex.norm_exp]))))
    _=_:=by
      rw [← integral_const_mul]
      congr with t
      simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
      have hI: ∫ u in Ici (-log x), (rexp (-u*(σ - 1)):ℂ)*𝐞 (-(t*((2*π)⁻¹*u)))=
          ∫ u in Ioi (-log x), cexp (-(σ - 1+t*I)*u):=by
        rw [integral_Ici_eq_integral_Ioi]
        congr with u
        push_cast [fourierChar_apply, ← Complex.exp_add]
        congr
        field
      have hx':(x:ℂ) ≠ 0:=mod_cast hx.ne'
      rw [← mul_assoc, hI, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ),
        ofReal_cpow hx.le, mul_div_assoc', ← cpow_add _ _ hx']
      push_cast
      rw [show 1 - (σ:ℂ)+(σ - 1+t*I)=t*I by ring]
      ring
variable {ψ} in
set_option maxHeartbeats 1000000 in
lemma remainder_fourier_eq (h:IsWienerIkehara f C A G) (hx:0 < x) (hσ:1 < σ) (hψ:HasCompactSupport ψ):
    remainder f A σ (𝓕 ψ) x= ∫ t:ℝ, G (σ+t*I)*ψ t*x^(t*I):=by
  have hσt (t:ℝ):1 < (σ+t*I).re:=by simpa using hσ
  have (t:ℝ):(σ:ℂ)+t*I - 1 ≠ 0:=ne_zero_of_re_pos (by simpa using hσ)
  have hcpow:Continuous fun t:ℝ↦(x:ℂ)^(t*I):=
    (continuous_ofReal.mul continuous_const).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have hGc:Continuous fun t:ℝ↦G (σ+t*I):=
    h.continuousOn.comp_continuous (by fun_prop) fun t↦(hσt t).le
  have hint₁:Integrable fun t:ℝ↦G (σ+t*I)*ψ t*x^(t*I):=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂:Integrable fun t:ℝ↦A*(1/(σ+t*I - 1)*ψ t*x^(t*I)):=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [remainder, smoothedSum_fourier_eq h ψ hx hσ, poleTerm_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  exact integral_congr_ae (.of_forall fun t↦by grind [h.eqOn (hσt t)])
end FourierIdentities
section LimitingFourierIdentity
variable {x:ℝ} (Ψ:𝓢(ℝ, ℂ)) (hx:1 ≤ x)
set_option maxHeartbeats 1000000 in
lemma bound_sum_log_range (h:IsWienerIkehara f C A G) (hx:1 ≤ x) (n:ℕ):
    ∑ i∈ .range n, ‖f i‖/i*(1+((2*π)⁻¹*log (i/x))^2)⁻¹ ≤
      C*(1+ ∫ t in Ioi 0, weight t):=by
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  have:=h.C_nonneg
  calc
    _ ≤ ∑ i∈ .range n, ‖f i‖*(if i=0 then 1 else x⁻¹*weight (i/x)):=by
      gcongr 1 with i
      by_cases i=0 <;> simp [*, weight, field]
    _ ≤ ∑ i∈ .range n, C*(if i=0 then 1 else x⁻¹*weight (i/x)):=
      Finset.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _↦by simpa [mul_comm, Real.norm_of_nonneg (h.nonneg _)] using h.sum_range_le k)
        (fun i↦by
          unfold weight
          simp only [Pi.zero_apply]
          positivity)
        ((antitone_ite_weight hx₀).antitoneOn _)
    _ ≤ C*(1+ ∫ t in Ioi 0, weight t):=by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_weight_le hx
set_option maxHeartbeats 1000000 in
lemma summable_sum_log_range (h:IsWienerIkehara f C A G) (hx:1 ≤ x):
    Summable fun n↦‖f n‖/n*(1+((2*π)⁻¹*log (n/x))^2)⁻¹:=
  summable_of_sum_range_le (fun _↦by positivity)
    fun n↦by simpa using bound_sum_log_range h hx n
set_option maxHeartbeats 1000000 in
lemma tendsto_smoothedSum (h:IsWienerIkehara f C A G) (Ψ:𝓢(ℝ, ℂ)) (hx:1 ≤ x):
    Tendsto (smoothedSum f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (smoothedSum f 1 (𝓕 Ψ) x)):=by
  simp only [smoothedSum]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range h hx).mul_left (fourierSeminorm Ψ)) (fun n↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      exact continuous_const.div (continuous_ofReal.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
        (fun σ↦cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))) |>.mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ:1 < σ) n↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n↦(f n:ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n
set_option maxHeartbeats 1000000 in
lemma tendsto_poleTerm (Ψ:𝓢(ℝ, ℂ)) (hx:1 ≤ x):
    Tendsto (poleTerm A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (poleTerm A 1 (𝓕 Ψ) x)):=by
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch:=simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t↦x*‖𝓕 Ψ ((2*π)⁻¹*t)‖)
    (.of_forall fun _↦Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t↦(Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht: -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t*(σ - 1)) ≤ rexp (log x):=exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _=x:=exp_log hx₀
set_option maxHeartbeats 1000000 in
lemma tendsto_remainder_one_fourier_of_hasCompactSupport (h:IsWienerIkehara f C A G) (Ψ:𝓢(ℝ, ℂ)) (hΨ:HasCompactSupport Ψ):
    Tendsto (remainder f A 1 (𝓕 Ψ)) atTop (𝓝 0):=by
  refine (tendsto_integral_cpow_mul_I_smul_atTop fun t↦G (1+t*I)*Ψ t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hcpow:Continuous fun t:ℝ↦(x:ℂ)^(t*I):=
    (continuous_ofReal.mul continuous_const).const_cpow
      (Or.inl (ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'))
  have hcont:ContinuousOn (fun σ:ℝ↦ ∫ t:ℝ, G (σ+t*I)*Ψ t*x^(t*I)) (Ici 1):=by
    refine continuousOn_integral_of_compact_support hΨ.isCompact ?_ fun σ t _ ht↦by
      simp [image_eq_zero_of_notMem_tsupport ht]
    refine ((h.continuousOn.comp (by fun_prop) fun p hp↦ ?_).mul
      (Ψ.continuous.comp continuous_snd).continuousOn).mul (hcpow.comp continuous_snd).continuousOn
    simpa using (mem_prod.mp hp).1
  rw [remainder, tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_smoothedSum h Ψ hx).sub (tendsto_poleTerm Ψ hx))
    ((hcont 1 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventuallyEq_nhdsWithin_iff.mpr <| .of_forall fun σ hσ↦
      remainder_fourier_eq h (by linarith) hσ hΨ)]
  simp only [ofReal_one, smul_eq_mul]
  congr with t
  ring
end LimitingFourierIdentity
section LimitingFourierIdentitySchwartz
variable (Ψ:𝓢(ℝ, ℂ)) {x:ℝ} (hx:1 ≤ x)
set_option maxHeartbeats 1000000 in
lemma summable_term_mul (h:IsWienerIkehara f C A G) (Ψ:𝓢(ℝ, ℂ)) (hx:1 ≤ x):Summable fun n↦‖term (fun n↦(f n:ℂ)) 1 n*𝓕 Ψ ((2*π)⁻¹*log (n/x))‖:=
  .of_nonneg_of_le (fun _↦norm_nonneg _) (norm_term_mul_le Ψ x (fun n↦(f n:ℂ)))
    (by simpa using (summable_sum_log_range h hx).const_smul (fourierSeminorm Ψ))
set_option maxHeartbeats 1000000 in
lemma remainder_one_fourier_sub (h:IsWienerIkehara f C A G) (hx:1 ≤ x) (φ φ':𝓢(ℝ, ℂ)):
    remainder f A 1 (𝓕 (φ - φ')) x=remainder f A 1 (𝓕 φ) x - remainder f A 1 (𝓕 φ') x:=by
  have hs (ψ:𝓢(ℝ, ℂ)):=(summable_term_mul h ψ hx).of_norm
  have hi (ψ:𝓢(ℝ, ℂ)):IntegrableOn (fun u↦𝓕 ψ ((2*π)⁻¹*u)) (Ici (-log x)):=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  simp only [remainder, smoothedSum, poleTerm_one, fourier_sub, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring
set_option maxHeartbeats 1000000 in
lemma exists_norm_remainder_one_le (h:IsWienerIkehara f C A G):
    ∃ K, ∀ (φ:𝓢(ℝ, ℂ)) {x:ℝ}, 1 ≤ x→‖remainder f A 1 (𝓕 φ) x‖ ≤ fourierSeminorm φ*K:=by
  refine ⟨C*(1+ ∫ t in Ioi 0, weight t)+ |A| * ∫ u, (1+((2*π)⁻¹*u)^2)⁻¹,
    fun φ x hx↦ ?_⟩
  have h₁:‖smoothedSum f 1 (𝓕 φ) x‖ ≤
      fourierSeminorm φ*(C*(1+ ∫ t in Ioi 0, weight t)):=by
    rw [smoothedSum, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul h φ hx)).trans ?_
    calc
      _ ≤ ∑' n, fourierSeminorm φ*(‖f n‖/n*(1+((2*π)⁻¹*log (n/x))^2)⁻¹):=
        (summable_term_mul h φ hx).tsum_mono
          ((summable_sum_log_range h hx).mul_left _)
          fun n↦(norm_term_mul_le φ x (fun n↦(f n:ℂ)) n).trans_eq (by simp)
      _ ≤ _:=by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _↦by positivity)
          (bound_sum_log_range h hx)) (fourierSeminorm_nonneg φ)
  have h₂:‖poleTerm A 1 (𝓕 φ) x‖ ≤
      fourierSeminorm φ*(|A| * ∫ u, (1+((2*π)⁻¹*u)^2)⁻¹):=by
    simp only [poleTerm_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  grind [remainder, norm_sub_le]
set_option maxHeartbeats 1000000 in
lemma tendsto_remainder_one_fourier (h:IsWienerIkehara f C A G) (Ψ:𝓢(ℝ, ℂ)):Tendsto (remainder f A 1 (𝓕 Ψ)) atTop (𝓝 0):=by
  obtain ⟨K, hK⟩:=exists_norm_remainder_one_le h
  refine Metric.tendsto_nhds.mpr fun ε hε↦ ?_
  obtain ⟨φ, hφQ:_ < ε/2, hφcs⟩:=SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | fourierSeminorm (Ψ - φ)*K < ε/2}
    (isOpen_lt ((continuous_fourierSeminorm.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [fourierSeminorm] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_remainder_one_fourier_of_hasCompactSupport h φ hφcs) (ε/2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  grind [remainder_one_fourier_sub h hx Ψ φ, norm_sub_norm_le, hK (Ψ - φ) hx]
end LimitingFourierIdentitySchwartz
section Smooth
variable {ψ:ℝ→ℂ} (hsmooth:ContDiff ℝ ∞ ψ) (hsupp:HasCompactSupport ψ)
    (hplus:tsupport ψ ⊆ Ioi 0)
set_option maxHeartbeats 1000000 in
lemma exists_fourier_eq (hsmooth:ContDiff ℝ ∞ ψ) (hsupp:HasCompactSupport ψ)
    (hplus:tsupport ψ ⊆ Ioi 0): ∃ g:𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g ((2*π)⁻¹*log y)=y*ψ y:=by
  let k x:=rexp (2*π*x)*ψ (exp (2*π*x))
  have hk:ContDiff ℝ ∞ k:=by
    have:ContDiff ℝ ∞ fun x↦rexp (2*π*x):=by fun_prop
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have hk':HasCompactSupport k:=by
    have:=(hsupp.comp_exp fun h₀↦lt_irrefl 0 (Set.mem_Ioi.mp (hplus h₀))).comp_smul two_pi_pos.ne'
    simpa using! this.mul_left
  refine ⟨𝓕⁻ (hk'.toSchwartzMap hk), fun y hy↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, k]
  field_simp
  simp [exp_log hy]
set_option maxHeartbeats 1000000 in
lemma tendsto_sum_div_smooth (h:IsWienerIkehara f C A G) (hsmooth:ContDiff ℝ ∞ ψ) (hsupp:HasCompactSupport ψ)
    (hplus:tsupport ψ ⊆ Ioi 0):Tendsto (fun x↦(∑' n, f n*ψ (n/x))/x)
    atTop (𝓝 (A* ∫ y in Ioi 0, ψ y)):=by
  have hψ₀:ψ=ᶠ[𝓝 0] 0:=notMem_tsupport_iff_eventuallyEq.mp fun h₀↦lt_irrefl 0 (Set.mem_Ioi.mp (hplus h₀))
  obtain ⟨g, hg⟩:=exists_fourier_eq hsmooth hsupp hplus
  have key: ∀ᶠ x in atTop,
      remainder f A 1 (𝓕 g) x= ∑' n, f n*ψ (n/x)/x - A* ∫ y in Ioi 0, ψ y:=by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually
      (eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero (μ:=volume) hψ₀)] with x hx hint
    simp only [remainder, smoothedSum, poleTerm_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hψ₀.self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹=rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_* $(setIntegral_congr_fun measurableSet_Ioi fun u _↦by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_remainder_one_fourier h g).congr' key
end Smooth
set_option maxHeartbeats 1000000 in
lemma tendsto_sum_div_smooth_real (h:IsWienerIkehara f C A G) {Ψ:ℝ→ℝ} (hsmooth:ContDiff ℝ ∞ Ψ)
    (hsupp:HasCompactSupport Ψ) (hplus:tsupport Ψ ⊆ Ioi 0):
    Tendsto (fun x↦(∑' n, f n*Ψ (n/x))/x) atTop (𝓝 (A* ∫ y in Ioi 0, Ψ y)):=by
  have:=(continuous_re.tendsto _).comp (tendsto_sum_div_smooth h
    (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
    (by rwa [tsupport, support_comp_eq]; simp))
  simp only [comp_apply, ofRealCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at this
  exact_mod_cast this
set_option maxHeartbeats 1000000 in
lemma exists_cutoff {a b c d:ℝ} (ha:0 ≤ a) (hab:a < b) (hbc:b ≤ c) (hcd:c < d):
    ∃ ψ:ℝ→ℝ, ContDiff ℝ ∞ ψ∧HasCompactSupport ψ∧tsupport ψ ⊆ Ioi 0∧
      (Icc b c).indicator 1 ≤ ψ∧ψ ≤ (Ioo a d).indicator 1∧
      ∫ y in Ioi 0, ψ y∈Icc (c - b) (d - a):=by
  obtain ⟨ψ, hψ, hcs, hts, hle, hle', hint⟩:=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hab hbc hcd
  have hts':tsupport ψ ⊆ Ioi 0:=hts.trans fun y hy↦ha.trans_lt hy.1
  refine ⟨ψ, hψ, hcs, hts', hle, hle', ?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy↦image_eq_zero_of_notMem_tsupport fun h'↦hy (hts' h')]
set_option maxHeartbeats 1000000 in
theorem _root_.IsWienerIkehara.A_nonneg (h:IsWienerIkehara f C A G):0 ≤ A:=by
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨hint, -⟩⟩:=
    exists_cutoff zero_le_one one_lt_two (by norm_num:(2:ℝ) ≤ 3) (by norm_num:(3:ℝ) < 4)
  have hψ₀ (y:ℝ):0 ≤ ψ y:=(indicator_nonneg (fun _ _↦zero_le_one) y).trans (hle y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real h hψ hcs hts) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n↦mul_nonneg (h.nonneg n) (hψ₀ _)) hx
set_option maxHeartbeats 1000000 in
lemma eventually_lt_sum_range_div (h:IsWienerIkehara f C A G) {c:ℝ} (hc:c < A):
    ∀ᶠ N:ℕ in atTop, c < (∑ i∈ .range N, f i)/N:=by
  have hg: ∀ᶠ ε in 𝓝[>] (0:ℝ), c < A*(1 - 3*ε):=by
    have:ContinuousWithinAt (fun ε↦A*(1 - 3*ε)) (Ioi 0) 0:=by fun_prop
    exact this (Ioi_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩:=(hg.and (Ioc_mem_nhdsGT (by norm_num:(0:ℝ) < 1/3))).exists
  obtain ⟨ψ, hψ, hcs, hts, -, hle, ⟨hint, -⟩⟩:=
    exists_cutoff hε.le (by linarith:ε < 2*ε) (by linarith) (by linarith:1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [h.A_nonneg])
    (a:=c)), eventually_gt_atTop 0] with N hN _
  have hN₀:(0:ℝ) < N:=by norm_cast
  refine hN.trans_le ?_
  simp only [comp_apply]
  grw [(hle.trans (indicator_le_indicator_of_subset (by grind:Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico_natCast_div (hx:=hN₀), zero_mul, one_mul, Nat.ceil_zero,
    Nat.ceil_natCast, Nat.Ico_zero_eq_range]
  exacts [h.nonneg _, hcs.summable_mul_natCast_div f hN₀.ne', (hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self)).summable_mul_natCast_div f hN₀.ne']
set_option maxHeartbeats 1000000 in
lemma eventually_sum_range_div_lt (h:IsWienerIkehara f C A G) {c:ℝ} (hc:A < c):
    ∀ᶠ N:ℕ in atTop, (∑ i∈ .range N, f i)/N < c:=by
  have hg: ∀ᶠ ε in 𝓝[>] (0:ℝ), A+2*C*ε+ε < c:=by
    have:ContinuousWithinAt (fun ε↦A+2*C*ε+ε) (Ioi 0) 0:=by fun_prop
    exact this (Iio_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩:=(hg.and (Ioc_mem_nhdsGT (by norm_num:(0:ℝ) < 1/4))).exists
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨-, hint⟩⟩:=
    exists_cutoff hε.le (by linarith:ε < 2*ε) (by linarith) (by linarith:1 < 1+ε)
  have hcψ:A* ∫ y in Ioi 0, ψ y < c - 2*C*ε - ε:=by nlinarith [h.A_nonneg]
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN _ hN'
  have hN₀:(0:ℝ) < N:=by norm_cast
  have hsum: ∑ i∈ .Ico ⌈2*ε*N⌉₊ N, f i= ∑' n, f n*indicator (Ico (2*ε) 1) 1 (n/N):=by
    rw [tsum_mul_indicator_Ico_natCast_div (hx:=hN₀), one_mul, Nat.ceil_natCast]
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith:⌈2*ε*N⌉₊ ≤ N),
    add_div, hsum, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans hle) _, (by exact hN:(∑' n, f n*ψ (n/N))/N < _),
    h.sum_range_le, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN']
  · field_simp
    grind
  · exact h.C_nonneg
  · positivity
  exacts [h.nonneg _, (hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self)).summable_mul_natCast_div f hN₀.ne',
    hcs.summable_mul_natCast_div f hN₀.ne']
set_option maxHeartbeats 1000000 in
theorem tendsto_sum_range_div (h:IsWienerIkehara f C A G):Tendsto (fun N↦(∑ i∈ .range N, f i)/N) atTop (𝓝 A):=
  tendsto_order.mpr ⟨fun _↦eventually_lt_sum_range_div h, fun _↦eventually_sum_range_div_lt h⟩
set_option maxHeartbeats 1000000 in
theorem tendsto_sum_div (h:IsWienerIkehara f C A G):Tendsto (fun x↦(∑ n∈ .Icc 0 ⌊x⌋₊, f n)/x) atTop (𝓝 A):=by
  have:Tendsto (fun x↦(∑ i∈ .range (⌊x⌋₊ +1), f i)/(⌊x⌋₊ +1)*((⌊x⌋₊ +1)/x)) atTop
      (𝓝 A):=by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div h).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R:=ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have:(⌊x⌋₊ :ℝ)+1 ≠ 0:=by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]
end WienerIkehara
end
/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/
section
open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q:ℕ} [NeZero q]
    {a:ZMod q} (ha:IsUnit a):
    Tendsto (fun x:ℝ↦(∑ n∈Icc 0 ⌊x⌋₊, residueClass a n)/x) atTop (𝓝 (φ q)⁻¹):=
  WienerIkehara.tendsto_sum_div (C:=log 4+4) (G:=LFunctionResidueClassAux a)
    { nonneg:=residueClass_nonneg a
      sum_range_le N:=
        (sum_le_sum fun i _↦residueClass_le a i).trans (sum_range_vonMangoldt_le N)
      continuousOn:=continuousOn_LFunctionResidueClassAux a
      eqOn s hs:=by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring }
set_option maxHeartbeats 1000000 in
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a:ℕ} [NeZero q]
    (ha:a.Coprime q):
    Tendsto (fun x:ℝ↦(∑ n∈Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n)/x) atTop (𝓝 (φ q)⁻¹):=by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]
namespace Chebyshev
set_option maxHeartbeats 1000000 in
theorem tendsto_psi_div_atTop:Tendsto (fun x↦ψ x/x) atTop (𝓝 1):=by
  simpa [Nat.modEq_one, totient_one, psi_eq_sum_Icc] using
    tendsto_sum_modEq_div_atTop (q:=1) (a:=0) (by simp)
set_option maxHeartbeats 1000000 in
theorem tendsto_theta_div_atTop:Tendsto (fun x↦θ x/x) atTop (𝓝 1):=by
  simpa using (tendsto_psi_div_atTop.sub isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr
    fun x↦by grind [Pi.sub_apply]
end Chebyshev
end
end S153_Part_PNT

section
namespace Erdos288.SingletonForm

open Filter Topology

theorem prime_estimate : PrimeEstimate := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (Ioo_mem_nhds (show (999:ℝ)/1000 < 1 by norm_num)
    (show (1:ℝ) < 1001/1000 by norm_num)), eventually_gt_atTop 0] with n hn hn0
  change 999/1000 < Chebyshev.theta n / (n:ℝ) ∧ Chebyshev.theta n / (n:ℝ) < 1001/1000 at hn
  have e : primeProduct n = primorial n := by
    unfold primeProduct primorial
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_,u⟩,pr⟩ => ⟨by omega,pr⟩,
      fun ⟨l,pr⟩ => ⟨⟨pr.pos,by omega⟩,pr⟩⟩
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hn
  have pos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [e, ← Real.lt_log_iff_exp_lt pos, ← Real.log_lt_iff_lt_exp pos]
  exact ⟨(lt_div_iff₀ (by positivity)).mp hn.1,(div_lt_iff₀ (by positivity)).mp hn.2⟩

theorem lcm_estimate : ∀ᶠ a : ℕ in atTop,
    Real.log (Nat.lcmUpto (3*a)) < 301/100 * (a:ℝ) := by
  have h := Chebyshev.tendsto_psi_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (1:ℝ) < 1001/1000 by norm_num)))
  refine eventually_atTop.2 ⟨N+1, fun a ha => ?_⟩
  have he : Chebyshev.psi (↑(3*a : ℕ)) / (↑(3*a : ℕ) : ℝ) < 1001/1000 := hN (3*a) (by omega)
  rw [Chebyshev.psi_eq_log_lcmUpto] at he
  have hp : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  push_cast at he
  linarith [(div_lt_iff₀ (by positivity)).mp he]

theorem finite_of_forms (forms : ∀ᶠ b in atTop, FormAt b) : Solutions.Finite :=
  singleton_finite_of_form_and_prime_estimate forms prime_estimate

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Filter Topology

noncomputable def lower : Fin 5 → ℝ := ![1/5,2/5,4/7,3/5,4/5]
noncomputable def upper : Fin 5 → ℝ := ![2/7,3/7,2/3,2/3,1]

noncomputable def leftRate (i : Fin 5) (j : ℕ) : ℝ :=
  1 / (j + upper i - 1/10000)
noncomputable def rightRate (i : Fin 5) (j : ℕ) : ℝ :=
  1 / (j + lower i + 1/10000)

private lemma rates (i : Fin 5) (j : ℕ) :
    0 < leftRate i j ∧ leftRate i j ≤ rightRate i j := by
  have h : 0 < lower i + 1/10000 ∧ lower i + 1/10000 < upper i - 1/10000 := by
    fin_cases i <;> norm_num [lower, upper]
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by linarith) (by linarith)⟩

/-- Primes in (a/(j+U-ε),a/(j+L+ε)]. Endpoints on the left may be dropped. -/
noncomputable def band (a : ℕ) (i : Fin 5) (j : ℕ) : ℕ :=
  primorial ⌊rightRate i j * a⌋₊ / primorial ⌊leftRate i j * a⌋₊

noncomputable def commonFactor (a : ℕ) : ℕ :=
  ∏ i : Fin 5, ∏ j ∈ Finset.range 32, band a i j

private theorem band_spec (a : ℕ) (i : Fin 5) (j : ℕ) :
    0 < band a i j ∧ Real.log (band a i j) =
      Chebyshev.theta (rightRate i j * a) - Chebyshev.theta (leftRate i j * a) := by
  have hd := primorial_dvd_primorial (Nat.floor_mono
    (mul_le_mul_of_nonneg_right (rates i j).2 (Nat.cast_nonneg (α := ℝ) a)))
  have e : band a i j * primorial ⌊leftRate i j * a⌋₊ = primorial ⌊rightRate i j * a⌋₊ :=
    Nat.div_mul_cancel hd
  have pos : 0 < band a i j := Nat.pos_of_ne_zero (by
    intro h
    rw [h, zero_mul] at e
    exact (primorial_ne_zero _) e.symm)
  refine ⟨pos, ?_⟩
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial, ← e,
    Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast primorial_ne_zero _)]
  ring

private theorem scaled_theta {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a : ℕ => Chebyshev.theta (t * a) / a) atTop (𝓝 t) := by
  have h := (Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ht)).mul_const t
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  simp only [Function.comp_apply]
  field_simp

noncomputable def bandMass : ℝ :=
  ∑ i : Fin 5, ∑ j ∈ Finset.range 32, (rightRate i j - leftRate i j)

theorem commonFactor_limit :
    Tendsto (fun a : ℕ => Real.log (commonFactor a) / a) atTop (𝓝 bandMass) := by
  have hp (a : ℕ) (i : Fin 5) (j : ℕ) : (band a i j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (band_spec a i j).1.ne'
  have e (a : ℕ) : Real.log (commonFactor a) / a =
      ∑ i : Fin 5, ∑ j ∈ Finset.range 32,
        (Chebyshev.theta (rightRate i j * a) / a - Chebyshev.theta (leftRate i j * a) / a) := by
    simp only [commonFactor, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hp a i j)), Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.log_prod (fun j _ => hp a i j), Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [(band_spec a i j).2, sub_div]
  simp_rw [e]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (scaled_theta ((rates i j).1.trans_le (rates i j).2)).sub (scaled_theta (rates i j).1)

set_option maxHeartbeats 4000000 in
theorem mass_lower : 270/100 < bandMass := by
  norm_num [bandMass, Fin.sum_univ_succ, Finset.sum_range_succ, leftRate, rightRate, lower, upper]

theorem commonFactor_growth : ∀ᶠ a : ℕ in atTop,
    270/100 * a < Real.log (commonFactor a) := by
  filter_upwards [commonFactor_limit.eventually (lt_mem_nhds mass_lower),
    eventually_gt_atTop 0] with a h ha
  exact (lt_div_iff₀ (by positivity : (0:ℝ) < a)).mp h

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Filter

def paperQ (b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (3*(b/7)+1), residueCoeff b i

/-- The second sum indexes the right poles by j = b - i. -/
def paperP (b : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (3*(b/7)+1), (residueCoeff b i : ℚ) * harmonicRat i) +
  ∑ j ∈ Finset.range (3*(b/7)+1),
    (residueCoeff b (b-j) : ℚ) * (harmonicRat (b-j) - harmonicRat b)

def cleared (b : ℕ) : ℚ := (Nat.lcmUpto (3*(b/7)) : ℚ) * paperP b

private theorem int_sum {s : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  choose! z hz using h
  refine ⟨∑ i ∈ s, z i, ?_⟩
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl hz

private theorem right_clear {b j : ℕ} (hj : j ≤ 3*(b/7)) :
    ∃ z : ℤ, (Nat.lcmUpto (3*(b/7)) : ℚ) * ((residueCoeff b (b-j) : ℚ) *
      (harmonicRat (b-j) - harmonicRat b)) = z := by
  let a := b/7
  let D := Nat.lcmUpto (3*a)
  let w : ℤ := (-1 : ℤ) ^ (b-j+a) * (Nat.choose (b-j+a) a : ℤ) *
    zChoose ((b : ℤ) - 3 * (a : ℤ) - 1 - ((b-j : ℕ) : ℤ)) (b-6*a-1)
  have he : residueCoeff b (b-j) = w * (Nat.choose b j : ℤ) := by
    unfold residueCoeff w a
    dsimp only
    rw [Nat.choose_symm (by omega : j ≤ b)]
    ring
  have hc : ∃ z : ℤ, (D:ℚ) * ((Nat.choose b j : ℚ) *
      (harmonicRat b - harmonicRat (b-j))) = z := by
    rw [vandermonde_harmonic_clearing b j (by omega), Finset.mul_sum]
    apply int_sum
    intro l hl
    obtain ⟨hl1,hlj⟩ := Finset.mem_Icc.mp hl
    have hd : l ∣ D := Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨hl1,hlj.trans hj⟩)
    obtain ⟨d,hd⟩ := hd
    refine ⟨(d : ℤ) * (-1) ^ (l-1) * (Nat.choose b (j-l) : ℤ), ?_⟩
    rw [hd]
    push_cast
    field_simp
  obtain ⟨z,hz⟩ := hc
  refine ⟨-w*z, ?_⟩
  rw [he]
  push_cast
  rw [← hz]
  unfold D a
  ring

theorem cleared_integral (b : ℕ) : ∃ z : ℤ, cleared b = z := by
  unfold cleared paperP
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have left : ∃ z : ℤ, (∑ i ∈ Finset.range (3*(b/7)+1),
      (Nat.lcmUpto (3*(b/7)) : ℚ) * ((residueCoeff b i : ℚ) * harmonicRat i)) = z := by
    apply int_sum
    intro i hi
    obtain ⟨d,hd⟩ := lcm_mul_harmonicRat_isInt (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    refine ⟨residueCoeff b i * d, ?_⟩
    rw [Int.cast_mul, ← hd]
    unfold Nat.lcmUpto
    ring
  obtain ⟨l,hl⟩ := left
  obtain ⟨r,hr⟩ := int_sum (s := Finset.range (3*(b/7)+1))
    (f := fun j => (Nat.lcmUpto (3*(b/7)) : ℚ) * ((residueCoeff b (b-j) : ℚ) *
      (harmonicRat (b-j) - harmonicRat b)))
    (fun j hj => right_clear (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  exact ⟨l+r, by rw [hl,hr,Int.cast_add]⟩

noncomputable def paperI (b : ℕ) : ℝ :=
  (paperQ b : ℝ) * (harmonicRat b : ℝ) - (paperP b : ℝ)

/-- The two remaining arithmetic requirements for the concrete coefficients. -/
def Divisibility (b : ℕ) : Prop :=
  (commonFactor (b/7) : ℤ) ∣ paperQ b ∧
  (commonFactor (b/7) : ℤ) ∣ (cleared b).num

/-- The remaining analytic inequalities, with the actual finite sums fixed. -/
def SizeBounds (b : ℕ) : Prop :=
  let a : ℝ := ↑(b/7 : ℕ)
  Real.exp (-(34/100 : ℝ)*a) < paperI b ∧ paperI b < Real.exp (-(32/100 : ℝ)*a) ∧
    |(paperQ b : ℝ)| < Real.exp (655/100*a)

theorem forms_of_bounds (divs : ∀ᶠ b in atTop, Divisibility b)
    (sizes : ∀ᶠ b in atTop, SizeBounds b) : ∀ᶠ b in atTop, FormAt b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lcm_estimate.and commonFactor_growth)
  filter_upwards [divs, sizes, eventually_ge_atTop (7*N)] with b hd hs hb
  obtain ⟨d,g⟩ := hN (b/7) (by omega)
  have gp : 0 < commonFactor (b/7) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.log_zero] at g
    exact (by positivity : (0:ℝ) ≤ 270/100 * (↑(b/7 : ℕ) : ℝ)).not_gt g
  obtain ⟨z,hz⟩ := cleared_integral b
  obtain ⟨hq,hp⟩ := hd
  rw [hz, Rat.num_intCast] at hp
  obtain ⟨t,ht⟩ := hp
  refine ⟨commonFactor (b/7), paperQ b, paperP b, paperI b, Nat.lcmUpto_pos _, gp,
    rfl,hq,⟨t,?_⟩,hs.1,hs.2.1,hs.2.2,g,d⟩
  change cleared b = _
  rw [hz,ht]
  push_cast
  rfl

theorem singleton_finite_of_bounds (divs : ∀ᶠ b in atTop, Divisibility b)
    (sizes : ∀ᶠ b in atTop, SizeBounds b) : Solutions.Finite :=
  finite_of_forms (forms_of_bounds divs sizes)

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Real Finset

/-- Bound one binomial coefficient with a fixed Bernoulli weight. -/
theorem choose_upper {L M : ℝ} (h : exp (-L) + exp (-M) ≤ 1) {n k : ℕ} (hk : k ≤ n) :
    log (n.choose k : ℝ) ≤ L*k + M*((n:ℝ)-k) := by
  have ht : (exp (-L))^k * (exp (-M))^(n-k) * (n.choose k:ℝ) ≤ 1 := by
    have hs := single_le_sum (f := fun i => (exp (-L))^i * (exp (-M))^(n-i) * (n.choose i:ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [← add_pow] at hs
    exact hs.trans (pow_le_one₀ (by positivity) h)
  have ne := Nat.choose_pos hk
  apply (log_le_iff_le_exp (by positivity)).2
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,Nat.cast_sub hk,
    show (k:ℝ)*(-L)+((n:ℝ)-k)*(-M) = -(L*k+M*((n:ℝ)-k)) by ring,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),mul_one] at ht
  exact ht


private theorem mode_bound {n k : ℕ} (h : 0 < k) (hk : k < n) :
    (n:ℝ)^n ≤ (n+1:ℝ) * ((k:ℝ)^k * (n-k:ℝ)^(n-k) * (n.choose k:ℝ)) := by
  let T (i : ℕ) := (k:ℝ)^i * (n-k:ℝ)^(n-i) * (n.choose i:ℝ)
  have pos : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have eq (i : ℕ) (hi : i < n) :
      T (i+1) * (((i:ℝ)+1)*(n-k:ℝ)) = T i * ((n-i:ℝ)*k) := by
    have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n i)
    simp only [Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_add,Nat.cast_one] at e
    unfold T
    rw [show n-i = n-(i+1)+1 by omega,pow_succ,pow_succ]
    linear_combination (k:ℝ)^i * (n-k:ℝ)^(n-(i+1)) * k * ((n:ℝ)-k) * e
  have max (i : ℕ) (hi : i ≤ n) : T i ≤ T k := by
    rcases le_total i k with le|le
    · clear hi
      induction le using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih =>
        apply le_trans _ ih
        apply (mul_le_mul_iff_of_pos_right (show 0 < ((i:ℝ)+1)*(n-k:ℝ) by positivity)).mp
        rw [eq i (by omega)]
        apply mul_le_mul_of_nonneg_left _ (by unfold T; positivity)
        have t : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
        nlinarith
    · induction i, le using Nat.le_induction with
      | base => exact le_rfl
      | succ i le ih =>
        apply le_trans _ (ih (by omega))
        apply (mul_le_mul_iff_of_pos_right (show 0 < ((i:ℝ)+1)*(n-k:ℝ) by positivity)).mp
        rw [eq i hi]
        apply mul_le_mul_of_nonneg_left _ (by unfold T; positivity)
        have t : (k:ℝ) ≤ i := by exact_mod_cast le
        nlinarith
  have sum := sum_le_card_nsmul (range (n+1)) T (T k) fun i hi => max i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold T at sum
  rw [← add_pow, add_sub_cancel,card_range,nsmul_eq_mul,Nat.cast_add_one] at sum
  exact sum

theorem choose_lower {L M : ℝ} {n k : ℕ} (h : 0 < k) (hk : k < n)
    (hl : exp L * k ≤ n) (hm : exp M * ((n:ℝ)-k) ≤ n) :
    L*k + M*((n:ℝ)-k) - log (n+1:ℝ) ≤ log (n.choose k:ℝ) := by
  have kp : (0:ℝ) < k := by positivity
  have np : (0:ℝ) < n := by exact_mod_cast h.trans hk
  have pos : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have c := Nat.choose_pos hk.le
  have t := log_le_log (by positivity) (mode_bound h hk)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_sub hk.le] at t
  have l := log_le_log (by positivity) hl
  have m := log_le_log (by positivity) hm
  rw [log_mul (by positivity) kp.ne', log_exp] at l
  rw [log_mul (by positivity) pos.ne', log_exp] at m
  linarith [mul_le_mul_of_nonneg_left l kp.le,mul_le_mul_of_nonneg_left m pos.le]

theorem log_loss {a x : ℝ} (h : 10^12 ≤ a) (hx : 0 < x) (hu : x ≤ 10*a) :
    log x ≤ a/100000 := by
  apply (log_le_iff_le_exp hx).mpr
  apply le_trans _ (quadratic_le_exp_of_nonneg (show 0 ≤ a/100000 by linarith))
  nlinarith

theorem exp_pair {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (h : (∑ i ∈ range 12, L^i / i.factorial)⁻¹ +
         (∑ i ∈ range 12, M^i / i.factorial)⁻¹ ≤ 1)
    (p : 0 < ∑ i ∈ range 12, L^i / i.factorial)
    (q : 0 < ∑ i ∈ range 12, M^i / i.factorial) :
    exp (-L) + exp (-M) ≤ 1 := by
  rw [exp_neg,exp_neg]
  exact le_trans (add_le_add (inv_anti₀ p (sum_le_exp_of_nonneg hl 12))
    (inv_anti₀ q (sum_le_exp_of_nonneg hm 12))) h

theorem exp_cap {L R : ℝ} (h : 0 ≤ L/2) (u : L/2 ≤ 1)
    (b : ((∑ i ∈ range 9, (L/2)^i / i.factorial) + (L/2)^9 * (↑(9:ℕ)+1) /
      ((Nat.factorial 9:ℝ)*↑(9:ℕ)))^2 ≤ R) : exp L ≤ R := by
  have t := Real.exp_bound' h u (by decide : 0 < 9)
  rw [show L = L/2+L/2 by ring,exp_add,← sq]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le t 2) b

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Real

theorem weight0 : exp (-((2563:ℝ)/10000)) + exp (-((14877:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight1 : exp (-((22022:ℝ)/10000)) + exp (-((1174:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight2 : exp (-((5552:ℝ)/10000)) + exp (-((8537:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight3 : exp (-((2039:ℝ)/10000)) + exp (-((16911:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight4 : exp (-((16538:ℝ)/10000)) + exp (-((2125:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight5 : exp (-((1615:ℝ)/10000)) + exp (-((19037:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap0 : exp ((16134:ℝ)/100000) ≤ 1175104/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap1 : exp ((190340:ℝ)/100000) ≤ 6708685/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap2 : exp ((20360:ℝ)/100000) ≤ 1225827/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap3 : exp ((169050:ℝ)/100000) ≤ 5422211/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap4 : exp ((165350:ℝ)/100000) ≤ 5225256/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap5 : exp ((21230:ℝ)/100000) ≤ 1236538/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset

private theorem binom_expand (a i : ℕ) :
    ((i+a).choose a : ℤ) =
    ∑ l ∈ range (a+1), (i.choose l : ℤ) * (a.choose l : ℤ) := by
  rw [add_comm, ← zChoose_natCast, Nat.cast_add,zChoose_vandermonde]
  apply sum_congr rfl
  intro l hl
  rw [zChoose_natCast,Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hl))]

private theorem left_coeff {b i : ℕ} (hb : 7 ≤ b) (hi : i ≤ 3*(b/7)) :
    let a := b/7
    let g := b-6*a-1
    residueCoeff b i = (b.choose i : ℤ) * ((i+a).choose a : ℤ) *
      zChoose (-(g:ℤ)-1) (3*a-i) := by
  let a := b/7
  let g := b-6*a-1
  have h : (b:ℤ)-3*(a:ℤ)-1-i = ↑(g+(3*a-i):ℕ) := by unfold g a; omega
  have hsign : (-1:ℤ)^(i+a) = (-1:ℤ)^(3*a-i) := by
    have e : i+a+(3*a-i) = 2*(2*a) := by unfold a; omega
    have sq : ∀ n : ℕ, (-1:ℤ)^n * (-1)^n = 1 := fun n => by rw [← mul_pow]; simp
    apply mul_right_cancel₀ (pow_ne_zero (3*a-i) (by decide : (-1:ℤ) ≠ 0))
    rw [← pow_add,e,pow_mul,sq]
    norm_num
  change (-1:ℤ)^(i+a) * (b.choose i:ℤ) * ((i+a).choose a:ℤ) *
    zChoose ((b:ℤ)-3*a-1-i) g = _ * _ * zChoose (-(g:ℤ)-1) (3*a-i)
  rw [h,zChoose_natCast,zChoose_neg_succ,hsign,
    show (g+(3*a-i)).choose g = (g+(3*a-i)).choose (3*a-i) by
      simpa using (Nat.choose_symm (by omega : g ≤ g+(3*a-i))).symm]
  ring

private theorem inner_Q {b m l g : ℕ} (h : b = 2*m+g+1) (hl : l ≤ m) :
    ∑ i ∈ range (m+1), (b.choose i : ℤ) * (i.choose l : ℤ) *
      zChoose (-(g:ℤ)-1) (m-i) =
    (b.choose l : ℤ) * ((2*m-l).choose m : ℤ) := by
  have e : (2*m-l).choose m = (2*m-l).choose (m-l) := by
    simpa only [show 2*m-l-m = m-l by omega] using
      (Nat.choose_symm (by omega : m ≤ 2*m-l)).symm
  rw [e, ← zChoose_natCast (2*m-l), show (↑(2*m-l:ℕ):ℤ) = -(g:ℤ)-1+↑(b-l:ℕ) by omega,
    zChoose_vandermonde,mul_sum]
  rw [show m+1 = l+(m-l+1) by omega,sum_range_add]
  rw [sum_eq_zero (s := range l) (by
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]), zero_add]
  refine sum_congr rfl fun r _ => ?_
  rw [← Nat.cast_mul, Nat.choose_mul (by omega : l ≤ l+r), Nat.add_sub_cancel_left,
    Nat.cast_mul, Nat.sub_add_eq, mul_assoc]

/-- The alternating sum of residues has an exact positive Vandermonde expansion. -/
theorem paperQ_positive_sum {b : ℕ} (hb : 7 ≤ b) :
    let a := b/7
    paperQ b = ∑ l ∈ range (a+1), (a.choose l : ℤ) * (b.choose l : ℤ) *
      ((6*a-l).choose (3*a) : ℤ) := by
  let a := b/7
  let m := 3*a
  let g := b-6*a-1
  let F (i l : ℕ) := (b.choose i:ℤ) * (i.choose l:ℤ) * zChoose (-(g:ℤ)-1) (m-i)
  have h : paperQ b = ∑ i ∈ range (m+1), ∑ l ∈ range (a+1), (a.choose l:ℤ)*F i l := by
    refine sum_congr rfl fun i hi => ?_
    rw [left_coeff hb (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [binom_expand,mul_sum,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    unfold F m g a
    ring
  rw [h,sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum]
  unfold F
  rw [inner_Q (by unfold m g a; omega : b = 2*m+g+1)
    (by unfold m; have := mem_range.mp hl; omega : l ≤ m),← mul_assoc,
    show 2*m = 6*a by unfold m; omega]

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset Real

private theorem summand {a b i : ℕ} (ha : 10^12 ≤ a) (h : a = b/7) (hi : i ≤ a) :
    (a.choose i:ℝ) * (b.choose i:ℝ) * ((6*a-i).choose (3*a):ℝ) ≤ exp (6.54*a) := by
  have bi : i ≤ b := by omega
  have mi : 3*a ≤ 6*a-i := by omega
  have h1 := choose_upper weight0 hi
  have h2 := choose_upper weight1 bi
  have h3 := choose_upper weight2 mi
  rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 6*a),Nat.cast_mul] at h3
  have a1 := Nat.choose_pos hi
  have a2 := Nat.choose_pos bi
  have a3 := Nat.choose_pos mi
  have ta : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have tb : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by omega)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  norm_num at h3
  linarith [Nat.cast_nonneg (α := ℝ) i, (show (i:ℝ) ≤ a by exact_mod_cast hi)]

theorem paperQ_bound {b : ℕ} (h : 10^12 ≤ b/7) :
    |(paperQ b:ℝ)| < exp (655/100 * (↑(b/7:ℕ):ℝ)) := by
  let a := b/7
  have ha : (10:ℝ)^12 ≤ a := by exact_mod_cast h
  have hl := log_loss ha (show 0 < (a:ℝ)+1 by positivity) (by linarith)
  rw [paperQ_positive_sum (by omega : 7 ≤ b)]
  push_cast
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))]
  apply lt_of_le_of_lt (sum_le_card_nsmul _ _ (exp (6.54*a)) (fun i hi =>
    summand h rfl (Nat.le_of_lt_succ (mem_range.mp hi))))
  rw [card_range,nsmul_eq_mul,Nat.cast_add_one,← log_lt_iff_lt_exp (by positivity),
    log_mul (by positivity) (by positivity),log_exp]
  change log ((a:ℝ)+1) + 6.54*a < 655/100*a
  linarith

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Polynomial

noncomputable def falling (u : ℤ) (n : ℕ) : ℤ[X] :=
  ∏ t ∈ Finset.range n, (C u - X - C (t:ℤ))

theorem falling_degree (u : ℤ) (n : ℕ) : (falling u n).natDegree ≤ n := by
  unfold falling
  refine le_trans (natDegree_prod_le _ _) ?_
  calc
    _ ≤ ∑ _t ∈ Finset.range n, (1:ℕ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact le_trans (natDegree_sub_le _ _) (max_le
        (le_trans (natDegree_sub_le _ _) (by simp)) (by simp))
    _ = n := by simp

theorem falling_eval (u x : ℤ) (n : ℕ) :
    (falling u n).eval x = (n.factorial:ℤ) * zChoose (u-x) n := by
  rw [zChoose_mul_factorial]
  change (evalRingHom x) (falling u n) = _
  simp [falling, map_prod]

/-- Cancellation in (4) by the b-th finite difference of a polynomial of degree < b. -/
theorem residue_sum_zero {b : ℕ} (hb : 7 ≤ b) :
    ∑ i ∈ Finset.range (b+1), residueCoeff b i = 0 := by
  let a := b/7
  let g := b - 6*a - 1
  let u : ℤ := b - 3*(a:ℤ) - 1
  let F := falling (-1) a * falling u g
  have hd : F.natDegree < b := by
    have h := (natDegree_mul_le (p := falling (-1) a) (q := falling u g)).trans
      (Nat.add_le_add (falling_degree _ _) (falling_degree _ _))
    exact lt_of_le_of_lt h (by unfold g a; omega)
  have hz := finite_diff_poly_eq_zero (N := b) F
    (fun _ h => coeff_eq_zero_of_natDegree_lt (hd.trans_le h))
  have hn : (a.factorial:ℤ) * g.factorial ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [mul_zero, Finset.mul_sum, ← hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [eval_mul, falling_eval, falling_eval,
    show (-1:ℤ) - i = -(i:ℤ) - 1 by ring, zChoose_neg_succ]
  change _ * ((-1:ℤ) ^ (i+a) * (Nat.choose b i : ℤ) * (Nat.choose (i+a) a : ℤ) *
    zChoose (u-i) g) = _
  rw [pow_add]
  ring

private theorem split_poles {b : ℕ} (hb : 7 ≤ b) (f : ℕ → ℚ)
    (hz : ∀ i, 3*(b/7) < i → i < b - 3*(b/7) → f i = 0) :
    ∑ i ∈ Finset.range (b+1), f i =
      (∑ i ∈ Finset.range (3*(b/7)+1), f i) +
      ∑ j ∈ Finset.range (3*(b/7)+1), f (b-j) := by
  let B := Finset.range (b+1)
  let a := b/7
  rw [← Finset.sum_filter_add_sum_filter_not B (fun i => i ≤ 3*a)]
  have l : B.filter (fun i => i ≤ 3*a) = Finset.range (3*(b/7)+1) := by
    ext i
    simp only [B,a,Finset.mem_filter,Finset.mem_range]
    omega
  rw [l]
  congr 1
  let T := B.filter (fun i => ¬ i ≤ 3*a)
  rw [← Finset.sum_filter_of_ne (s := T) (p := fun i => b - 3*a ≤ i) (by
    intro i hi hn
    have h := (Finset.mem_filter.mp hi).2
    by_contra! hu
    exact hn (hz i (by omega) hu))]
  symm
  refine Finset.sum_bij (fun j _ => b-j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [T,B,a,Finset.mem_filter,Finset.mem_range] at *
    omega
  · intro i hi j hj he
    simp only [Finset.mem_range] at hi hj
    omega
  · intro i hi
    simp only [T,B,a,Finset.mem_filter,Finset.mem_range] at hi
    exact ⟨b-i,Finset.mem_range.mpr (by omega),by omega⟩

theorem finite_form_identity {b : ℕ} (hb : 7 ≤ b) :
    (paperQ b : ℚ) * harmonicRat b - paperP b =
      -∑ i ∈ Finset.range (b+1), (residueCoeff b i : ℚ) * harmonicRat i := by
  have h := congrArg (fun z : ℤ => (z:ℚ)) (residue_sum_zero hb)
  push_cast at h
  rw [split_poles hb (fun i => (residueCoeff b i : ℚ)) (fun i l u => by
    rw [residueCoeff_middle_zero (by omega : 3*(b/7)+1 ≤ i) (by omega : i ≤ b - 3*(b/7)-1)]
    simp)] at h
  rw [split_poles hb (fun i => (residueCoeff b i : ℚ) * harmonicRat i) (fun i l u => by
    rw [residueCoeff_middle_zero (by omega : 3*(b/7)+1 ≤ i) (by omega : i ≤ b - 3*(b/7)-1)]
    simp)]
  unfold paperP paperQ
  rw [Int.cast_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination harmonicRat b * h

open Finset in
/-- The finite difference used for both the ordinary and double rows. -/
theorem shifted_zero (n u e z : ℕ) (hd : u+e < n) :
    ∑ y ∈ range (n+1), (-1 : ℤ)^y * (n.choose y : ℤ) * ((u+y).choose u : ℤ) *
      zChoose ((z:ℤ)-y) e = 0 := by
  let P := falling (-1) u * falling z e
  have h : P.natDegree < n :=
    lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (falling_degree _ _) (falling_degree _ _))) hd
  have ne : (u.factorial:ℤ)*e.factorial*(-1)^u ≠ 0 := by
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (by decide))
  apply mul_left_cancel₀ ne
  rw [mul_zero, ← finite_diff_poly_eq_zero (N := n) P
    (fun _ h' => coeff_eq_zero_of_natDegree_lt (h.trans_le h')), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold P
  rw [eval_mul, falling_eval, falling_eval, show (-1:ℤ)-y = -(y:ℤ)-1 by ring,
    zChoose_neg_succ, add_comm y u]
  ring

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset Polynomial Filter Topology

private noncomputable def beta (b n : ℕ) : ℝ :=
  ∑ i ∈ range (b+1), (-1:ℝ)^i * (b.choose i : ℝ) / (n+1+i:ℝ)

private theorem beta_step (b n : ℕ) :
    ((n:ℝ)+1)*beta (b+1) n = ((b:ℝ)+1)*beta b (n+1) := by
  have zero : ∑ i ∈ range (b+1+1), (-1:ℝ)^i * ((b+1).choose i:ℝ) = 0 := by
    have z := finite_diff_poly_eq_zero (N := b+1) (1 : ℝ[X])
      (fun _ hd => coeff_eq_zero_of_natDegree_lt (by simp; omega))
    simpa using z
  let f (i : ℕ) := (-1:ℝ)^i * ((b+1).choose i:ℝ)
  have step : ((n:ℝ)+1)*beta (b+1) n =
      ∑ i ∈ range (b+1+1), -(f i * i / (n+1+i:ℝ)) := by
    unfold beta
    rw [← sub_zero (((n:ℝ)+1)*_),← zero,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    field_simp
    ring
  rw [step,sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,zero_div,neg_zero,add_zero]
  unfold beta
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  have eq := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq b i)
  simp only [Nat.cast_mul] at eq
  rw [pow_succ,mul_assoc _ (↑((b+1).choose (i+1)):ℝ),← eq]
  push_cast
  ring

private theorem beta_eq (b n : ℕ) :
    beta b n * (((n:ℝ)+b+1) * ((n+b).choose b:ℝ)) = 1 := by
  induction b generalizing n with
  | zero => simp [beta,show (n:ℝ)+1 ≠ 0 by positivity]
  | succ b ih =>
    have c := Nat.choose_succ_right_eq (n+(b+1)) b
    rw [show n+(b+1)-b = n+1 by omega,show n+(b+1) = n+1+b by omega] at c
    have d := congrArg (Nat.cast (R := ℝ)) c
    push_cast at d
    have t := ih (n+1)
    push_cast at t
    rw [show n+(b+1) = n+1+b by omega]
    push_cast
    apply mul_right_cancel₀ (show (b:ℝ)+1 ≠ 0 by positivity)
    rw [mul_assoc, mul_assoc, d]
    linear_combination
      ((n:ℝ)+1+b+1) * ((n+1+b).choose b : ℝ) * beta_step b n + ((b:ℝ)+1) * t


/-- The term R(n+1) after cancellation, with no division by a binomial equal to zero. -/
noncomputable def term (b n : ℕ) : ℝ :=
  let a := b/7
  let g := b-6*a-1
  (n.choose a:ℝ) * ((n+(b-3*a)).choose g:ℝ) /
    (((n:ℝ)+b+1) * ((n+b).choose b:ℝ))

private theorem diff_quotient {b : ℕ} (n : ℕ) (P : ℤ[X]) (hd : P.natDegree < b) :
    ∑ i ∈ range (b+1), (-1:ℝ)^i * (b.choose i:ℝ) * ((P.eval (i:ℤ):ℤ):ℝ) / (n+1+i:ℝ) =
      ((P.eval (-(n:ℤ)-1):ℤ):ℝ) * beta b n := by
  let t : ℤ := -(n:ℤ)-1
  obtain ⟨Q,hq⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := P)
  have deg : Q.natDegree < b := by
    by_cases z : Q = 0
    · rw [z,natDegree_zero]; omega
    have u := natDegree_sub_le P (C (P.eval t))
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C,natDegree_C] at u
    omega
  have zero := congrArg (Int.cast (R := ℝ)) (finite_diff_poly_eq_zero (N := b) Q
    (fun _ hi => coeff_eq_zero_of_natDegree_lt (deg.trans_le hi)))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Int.cast_zero] at zero
  apply sub_eq_zero.mp
  unfold beta
  rw [mul_sum,← sum_sub_distrib,← zero]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (eval (i:ℤ)) hq
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at e
  have d := congrArg (Int.cast (R := ℝ)) e
  unfold t at d
  simp only [Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_one] at d
  rw [← mul_div_assoc,← sub_div,div_eq_iff (by positivity)]
  linear_combination ((-1:ℝ)^i * (b.choose i:ℝ)) * d

theorem term_fraction {b : ℕ} (hb : 7 ≤ b) (n : ℕ) :
    term b n = ∑ i ∈ range (b+1), (residueCoeff b i : ℝ) / (n+1+i:ℝ) := by
  let a := b/7
  let g := b-6*a-1
  let u : ℤ := b-3*(a:ℤ)-1
  let P := falling (-1) a * falling u g
  have hd : P.natDegree < b :=
    lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (falling_degree _ _) (falling_degree _ _))) (by unfold g a; omega)
  let A : ℤ := (a.factorial:ℤ) * g.factorial
  have hh (i : ℕ) :
      (-1:ℤ)^i * (b.choose i:ℤ) * P.eval (i:ℤ) = A * residueCoeff b i := by
    unfold P
    rw [eval_mul,falling_eval,falling_eval,show (-1:ℤ)-i = -(i:ℤ)-1 by ring,zChoose_neg_succ]
    unfold residueCoeff A u g a
    dsimp only
    rw [pow_add]
    ring
  have he : P.eval (-(n:ℤ)-1) = A * (n.choose a:ℤ) * ((n+(b-3*a)).choose g:ℤ) := by
    unfold P A
    rw [eval_mul,falling_eval,falling_eval,show (-1:ℤ)-(-(n:ℤ)-1) = n by ring,
      show u - (-(n:ℤ)-1) = ↑(n+(b-3*a):ℕ) by unfold u a; omega,zChoose_natCast,zChoose_natCast]
    ring
  have ne : (A:ℝ) ≠ 0 := by unfold A; push_cast; positivity
  apply mul_left_cancel₀ ne
  rw [mul_sum]
  calc
    _ = ((P.eval (-(n:ℤ)-1):ℤ):ℝ)*beta b n := by
      rw [he]
      have t := beta_eq b n
      have d : 0 < (n+b).choose b := Nat.choose_pos (by omega)
      change (A:ℝ) * ((n.choose a:ℝ) * ((n+(b-3*a)).choose g:ℝ) / _) = _
      simp only [Int.cast_mul,Int.cast_natCast]
      rw [← mul_div_assoc,
        div_eq_iff (by positivity)]
      linear_combination -((A:ℝ)*(n.choose a:ℝ)*((n+(b-3*a)).choose g:ℝ)) * t
    _ = _ := by
      rw [← diff_quotient n P hd]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_div_assoc]
      congr 1
      exact_mod_cast hh i


private theorem harm_shift (i : ℕ) :
    Tendsto (fun N : ℕ => (harmonicRat (N+i):ℝ) - (harmonicRat N:ℝ)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have t : Tendsto (fun N : ℕ => (↑(N+i:ℕ):ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat i))
    have h := ih.add (tendsto_inv_atTop_zero.comp t)
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun N => ?_)
    change _ = (harmonicRat (N+i+1):ℝ) - harmonicRat N
    rw [harmonicRat_succ]
    simp only [Function.comp_apply,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    rw [one_div]
    ring

private theorem harm_range (i N : ℕ) :
    ∑ n ∈ range N, (1:ℝ)/(n+1+i:ℝ) =
    (harmonicRat (N+i):ℝ) - (harmonicRat i:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,show N+1+i = N+i+1 by omega,harmonicRat_succ]
    push_cast
    rw [show (N:ℝ)+1+i = N+i+1 by ring]
    ring

theorem paperI_limit {b : ℕ} (hb : 7 ≤ b) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, term b n) atTop (𝓝 (paperI b)) := by
  let C (i : ℕ) := (residueCoeff b i:ℝ)
  have zero : ∑ i ∈ range (b+1), C i = 0 := by
    unfold C
    rw [← Int.cast_sum,residue_sum_zero hb,Int.cast_zero]
  have eq : paperI b = ∑ i ∈ range (b+1), C i * (0-(harmonicRat i:ℝ)) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (finite_form_identity hb)
    push_cast at h
    simpa [paperI,C,sum_neg_distrib] using h
  rw [eq]
  let f (i N : ℕ) := C i * (((harmonicRat (N+i):ℝ) - harmonicRat N) - harmonicRat i)
  have lim : Tendsto (fun N => ∑ i ∈ range (b+1), f i N) atTop
      (𝓝 (∑ i ∈ range (b+1), C i * (0-(harmonicRat i:ℝ)))) :=
    tendsto_finsetSum _ (fun i _ => ((harm_shift i).sub_const _).const_mul _)
  refine lim.congr' (Eventually.of_forall fun N => ?_)
  simp_rw [term_fraction hb]
  rw [sum_comm]
  have z : (∑ i ∈ range (b+1), C i * (harmonicRat N:ℝ)) = 0 := by rw [← sum_mul,zero,zero_mul]
  rw [← add_zero (∑ i ∈ range (b+1), f i N),← z,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [show ∀ n : ℕ, (residueCoeff b i:ℝ)/(n+1+i:ℝ) =
      C i * (1/(n+1+i:ℝ)) by intro n; unfold C; ring,← mul_sum,harm_range]
  unfold f
  ring

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset Real

/-- Weight chosen so that the reciprocal majorant telescopes. -/
noncomputable def mass (b n : ℕ) : ℝ :=
  let a := b/7
  (n+b:ℝ) * (n.choose a:ℝ) * ((n+(b-3*a)).choose (b-6*a-1):ℝ) / ((n+b).choose b:ℝ)

theorem term_mass {b : ℕ} (hb : 0 < b) (n : ℕ) :
    term b n = mass b n / (((n:ℝ)+b)*((n:ℝ)+b+1)) := by
  have c : 0 < (n+b).choose b := Nat.choose_pos (by omega)
  unfold term mass
  dsimp only
  field_simp

private theorem choose_next {n k : ℕ} (h : k ≤ n) :
    ((n+1).choose k:ℝ) * ((n:ℝ)+1-k) = (n.choose k:ℝ) * (n+1:ℝ) := by
  have t := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_add_one] at t
  exact t.symm

theorem mass_ratio {b n a : ℕ} (hb : 7 ≤ b) (h : a = b/7) (hn : a ≤ n) :
    mass b (n+1)*(((n:ℝ)+1-a)*(n+3*(a:ℝ)+2)*(n+b:ℝ)) =
    mass b n * (((n:ℝ)+1)^2*((n:ℝ)+b-3*a+1)) := by
  let g := b-6*a-1
  let t := n+(b-3*a)
  have h1 := choose_next hn
  have h2 := choose_next (show g ≤ t by unfold g t; omega)
  have h3 := choose_next (show b ≤ n+b by omega)
  have eq : (t:ℝ)+1-g = (n:ℝ)+3*a+2 := by
    unfold t g
    rw [Nat.cast_add, Nat.cast_sub (by omega : 3*a ≤ b), Nat.cast_sub (by omega : 1 ≤ b-6*a),
      Nat.cast_sub (by omega : 6*a ≤ b)]
    push_cast
    ring
  rw [eq] at h2
  have eq' : (t:ℝ)+1 = (n:ℝ)+b-3*a+1 := by
    unfold t
    rw [Nat.cast_add,Nat.cast_sub (by omega : 3*a ≤ b)]
    push_cast
    ring
  rw [eq'] at h2
  rw [Nat.cast_add,show (n:ℝ)+b+1-b = n+1 by ring] at h3
  have c1 : 0 < (n+b+1).choose b := Nat.choose_pos (by omega)
  have c2 : 0 < (n+b).choose b := Nat.choose_pos (by omega)
  unfold mass
  dsimp only
  rw [← h,show n+1+(b-3*a) = t+1 by unfold t; omega,
    show n+1+b = n+b+1 by omega, Nat.cast_add_one,show (n:ℝ)+1+b = n+b+1 by ring]
  change _ * ((n+1).choose a:ℝ) * ((t+1).choose g:ℝ) / _ * _ =
    _ * (n.choose a:ℝ) * (t.choose g:ℝ) / _ * _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  have d := congrArg₂ (· * ·) h1 h2
  calc
    _ = (((n+1).choose a:ℝ) * ((n:ℝ)+1-a) * (((t+1).choose g:ℝ) * (n+3*(a:ℝ)+2))) *
        (((n+b).choose b:ℝ) * (n+b+1:ℝ)) * (n+b:ℝ) := by ring
    _ = _ := by rw [d,← h3]; ring


private theorem direction {a b t : ℝ} (ha : 10^12 ≤ a)
    (hl : 7*a ≤ b) (hu : b ≤ 7*a+6) (ht : 0 ≤ t) :
    let R := t^2*(t+b-3*a)
    let L := (t-a)*(t+3*a+1)*(t+b-1)
    (t ≤ 1.22591*a → L ≤ R) ∧ (1.2261*a ≤ t → R ≤ L) := by
  dsimp only
  have ap : 0 < a := by linarith
  have r : 0 ≤ b-7*a := by linarith
  have rr : 0 ≤ 6-(b-7*a) := by linarith
  constructor
  · intro h
    have q : 0.0007*a^2 ≤ 21*a^2-11*a*t-5*t^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 11*a+5*(1.22591*a+t) by positivity)]
    have small : 0 ≤ 0.0007*a^3+4*a^2-a-(16*a+5)*t := by
      have m : 100*a^2 ≤ 0.0007*a^3 := by
        nlinarith [mul_nonneg (show 0 ≤ 0.0007*a-100 by linarith) (sq_nonneg a)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 16*a+5 by positivity)]
    linarith only [small,mul_le_mul_of_nonneg_left q ap.le,
      mul_nonneg r (show 0 ≤ 3*a^2+a by positivity),
      mul_nonneg rr (show 0 ≤ (2*a+1)*t by positivity)]
  · intro h
    have q : 21*a^2-11*a*t-5*t^2 ≤ -0.003*a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 11*a+5*(1.2261*a+t) by positivity)]
    have m : 100*a^2 ≤ 0.003*a^3 := by
      nlinarith [mul_nonneg (show 0 ≤ 0.003*a-100 by linarith) (sq_nonneg a)]
    have small : -0.003*a^3+22*a^2+5*a ≤ 0 := by nlinarith
    linarith only [small,mul_le_mul_of_nonneg_left q ap.le,
      mul_nonneg rr (show 0 ≤ 3*a^2+a by positivity),
      mul_nonneg r (show 0 ≤ (2*a+1)*t by positivity),
      mul_nonneg (show 0 ≤ 4*a-1 by linarith) ht]

private theorem mass_step {b a n : ℕ} (ha : 10^12 ≤ a) (h : a = b/7) (hn : a ≤ n) :
    (100000*(n+1) ≤ 122591*a → mass b n ≤ mass b (n+1)) ∧
    (12261*a ≤ 10000*(n+1) → mass b (n+1) ≤ mass b n) := by
  have ta : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have hb : 7 ≤ b := by omega
  have tb : (7:ℝ)*a ≤ b := by exact_mod_cast (show 7*a ≤ b by omega)
  have ub : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by omega)
  have dir := direction ta tb ub (show (0:ℝ) ≤ n+1 by positivity)
  have ratio := mass_ratio hb h hn
  have hn' : (a:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < ((n:ℝ)+1-a)*(n+3*(a:ℝ)+2)*(n+b:ℝ) := by
    have : 0 < (n:ℝ)+1-a := by linarith
    positivity
  have mass0 : 0 ≤ mass b n := by unfold mass; dsimp only; positivity
  have l : ((n:ℝ)+1-a)*(n+1+3*(a:ℝ)+1)*(n+1+b-1:ℝ) =
      ((n:ℝ)+1-a)*(n+3*(a:ℝ)+2)*(n+b:ℝ) := by ring
  dsimp only at dir
  rw [l,show (n:ℝ)+1+b-3*a = n+b-3*a+1 by ring] at dir
  constructor <;> intro ht <;> apply (mul_le_mul_iff_of_pos_right pos).mp <;>
    rw [ratio] <;> apply mul_le_mul_of_nonneg_left _ mass0
  · apply dir.1
    have z : (100000:ℝ)*(n+1) ≤ 122591*a := by exact_mod_cast ht
    linarith
  · apply dir.2
    have z : (12261:ℝ)*a ≤ 10000*(n+1) := by exact_mod_cast ht
    linarith


/-- Only the narrow peak interval needs a numerical bound, even for the infinite tail. -/
theorem mass_global {a b : ℕ} {B : ℝ} (ha : 10^12 ≤ a) (h : a = b/7) (pos : 0 ≤ B)
    (bd : ∀ n : ℕ, 12259*a ≤ 10000*n → 10000*n ≤ 12261*a → mass b n ≤ B)
    (n : ℕ) : mass b n ≤ B := by
  by_cases hn : n < a
  · unfold mass
    simp [Nat.choose_eq_zero_of_lt (show n < b/7 by omega),pos]
  by_cases small : n ≤ 12259*a/10000+1
  · induction small using Nat.decreasingInduction with
    | self => exact bd _ (by omega) (by omega)
    | of_succ i hi ih =>
      exact ((mass_step ha h (by omega : a ≤ i)).1 (by omega)).trans (ih (by omega))
  by_cases big : 12261*a/10000 ≤ n
  · induction n, big using Nat.le_induction with
    | base => exact bd _ (by omega) (by omega)
    | succ i hi ih =>
      exact ((mass_step ha h (by omega : a ≤ i)).2 (by omega)).trans (ih (by omega) (by omega))
  exact bd _ (by omega) (by omega)

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Filter

noncomputable def multiplicity (a p : ℕ) : ℕ :=
  ∑ i : Fin 5, ∑ j ∈ Finset.range 32,
    if ⌊leftRate i j * a⌋₊ < p ∧ p ≤ ⌊rightRate i j * a⌋₊ then 1 else 0

private theorem primorial_count (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (primorial n).factorization p = if p ≤ n then 1 else 0 := by
  split_ifs with h
  · have hi := (Nat.squarefree_iff_factorization_le_one (primorial_ne_zero n)).mp
      (squarefree_primorial n) p
    have lo := hp.factorization_pos_of_dvd (primorial_ne_zero n) (hp.dvd_primorial_iff.mpr h)
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_primorial_iff.mp h)

private theorem band_div (a : ℕ) (i : Fin 5) (j : ℕ) :
    primorial ⌊leftRate i j * a⌋₊ ∣ primorial ⌊rightRate i j * a⌋₊ := by
  apply primorial_dvd_primorial
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold leftRate rightRate
  apply one_div_le_one_div_of_le
  · fin_cases i <;> norm_num [lower] <;> positivity
  · fin_cases i <;> norm_num [lower, upper] <;> linarith

theorem commonFactor_ne_zero (a : ℕ) : commonFactor a ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  intro h
  have he := Nat.div_mul_cancel (band_div a i j)
  unfold band at h
  rw [h,zero_mul] at he
  exact primorial_ne_zero _ he.symm

theorem multiplicity_eq (a : ℕ) {p : ℕ} (hp : p.Prime) :
    (commonFactor a).factorization p = multiplicity a p := by
  unfold commonFactor multiplicity
  have hn := Finset.prod_ne_zero_iff.mp (commonFactor_ne_zero a)
  rw [Nat.factorization_prod_apply hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.factorization_prod_apply (Finset.prod_ne_zero_iff.mp (hn i hi))]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold band
  rw [Nat.factorization_div (band_div a i j), Finsupp.tsub_apply,
    primorial_count _ hp, primorial_count _ hp]
  split_ifs <;> omega

theorem commonFactor_dvd_iff {a : ℕ} {z : ℤ} :
    (commonFactor a : ℤ) ∣ z ↔
      ∀ p : ℕ, p.Prime → 0 < multiplicity a p → (p : ℤ) ^ multiplicity a p ∣ z := by
  constructor
  · intro h p hp _
    have hd : p ^ multiplicity a p ∣ commonFactor a :=
      (hp.pow_dvd_iff_le_factorization (commonFactor_ne_zero a)).mpr (multiplicity_eq a hp).ge
    exact dvd_trans (by exact_mod_cast hd : (p : ℤ) ^ multiplicity a p ∣ (commonFactor a : ℤ)) h
  · intro h
    apply Int.natCast_dvd.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    have he := (hp.pow_dvd_iff_le_factorization (commonFactor_ne_zero a)).mp hk
    rw [multiplicity_eq a hp] at he
    by_cases h0 : k = 0
    · simp [h0]
    have hd := h p hp (by omega)
    rw [← Nat.cast_pow] at hd
    exact dvd_trans (pow_dvd_pow _ he) (Int.natCast_dvd.mp hd)

def LocalDivisibility (b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 < multiplicity (b/7) p →
    (p : ℤ) ^ multiplicity (b/7) p ∣ paperQ b ∧
    (p : ℤ) ^ multiplicity (b/7) p ∣ (cleared b).num

theorem local_iff (b : ℕ) : LocalDivisibility b ↔ Divisibility b := by
  unfold LocalDivisibility Divisibility
  rw [commonFactor_dvd_iff, commonFactor_dvd_iff]
  exact ⟨fun h => ⟨fun p hp hm => (h p hp hm).1, fun p hp hm => (h p hp hm).2⟩,
    fun h p hp hm => ⟨h.1 p hp hm, h.2 p hp hm⟩⟩

theorem singleton_finite_of_local_bounds (localDvd : ∀ᶠ b in atTop, LocalDivisibility b)
    (sizes : ∀ᶠ b in atTop, SizeBounds b) : Solutions.Finite :=
  singleton_finite_of_bounds (localDvd.mono fun b h => (local_iff b).mp h) sizes

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset

private def hit (a p : ℕ) (i : Fin 5) (j : ℕ) : Prop :=
  ⌊leftRate i j * a⌋₊ < p ∧ p ≤ ⌊rightRate i j * a⌋₊

private theorem bounds {a p j : ℕ} {i : Fin 5} (h : hit a p i j) :
    a / p = j ∧
    (lower i + 1/10000) * (p:ℝ) ≤ (a % p : ℕ) ∧
    ((a % p : ℕ):ℝ) < (upper i - 1/10000) * p := by
  have lim : 0 < lower i + 1/10000 ∧ lower i + 1/10000 < upper i - 1/10000 ∧
      upper i - 1/10000 < 1 := by fin_cases i <;> norm_num [upper,lower]
  have pp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) h.1
  have l : 0 < (j:ℝ) + lower i + 1/10000 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have r : 0 < (j:ℝ) + upper i - 1/10000 := by linarith
  unfold hit leftRate rightRate at h
  rw [one_div (_ + upper i - _), inv_mul_eq_div, one_div (_ + lower i + _), inv_mul_eq_div,
    Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity),
    div_lt_iff₀ r, le_div_iff₀ l] at h
  have pos : (0:ℝ) < p := by positivity
  have eq : a / p = j := Nat.div_eq_of_lt_le
    (by exact_mod_cast (show (j:ℝ)*p ≤ a by nlinarith [mul_pos lim.1 pos]))
    (by exact_mod_cast (show (a:ℝ) < (j+1:ℝ)*p by nlinarith [lim.2.2]))
  have t := Nat.div_add_mod a p
  rw [eq] at t
  have tt : (p:ℝ)*j + (a%p:ℕ) = a := by exact_mod_cast t
  exact ⟨eq,by linarith,by linarith⟩

private theorem row {a p : ℕ} (i : Fin 5) :
    ∑ j ∈ range 32, (if ⌊leftRate i j * a⌋₊ < p ∧ p ≤ ⌊rightRate i j * a⌋₊ then 1 else 0 : ℕ) =
    if a/p < 32 ∧ ⌊leftRate i (a/p) * a⌋₊ < p ∧ p ≤ ⌊rightRate i (a/p) * a⌋₊ then 1 else 0 := by
  by_cases ht : a/p < 32
  · rw [sum_eq_single_of_mem (a/p) (mem_range.mpr ht)]
    · simp [ht]
    · intro j _ ne
      exact if_neg (fun h => ne (bounds (i := i) (a := a) (p := p) (j := j) h).1.symm)
  · rw [if_neg (by tauto)]
    exact sum_eq_zero fun j hj => if_neg fun h => ht ((bounds (i := i) (a := a) (p := p)
      (j := j) h).1.symm ▸ mem_range.mp hj)

/-- Arithmetic data used by the block calculations. -/
def Rows (p u e w z v s : ℕ) : Prop :=
  (s = 1 ∧ u+e < v ∧ p-1 ≤ w+e+u ∧ z = (w+e)%p) ∨
  (s = 1 ∧ z < e ∧ (v ≤ z ∨ p-1-u ≤ z)) ∨
  (s = 2 ∧ v < z ∧ z < e ∧ v < w ∧ p-1-u ≤ z ∧
    z-v = e-1-z ∧ 2*(z-v) < p-1-u)

private theorem selected {a p : ℕ} (hp : 0 < p) (hm : 0 < multiplicity a p) :
    a/p < 32 ∧
    let u := a%p
    let s := multiplicity a p
    (s = 1 ∧ 2001*p ≤ 10000*u ∧ 70000*u ≤ 19993*p) ∨
    (s = 1 ∧ 4001*p ≤ 10000*u ∧ 70000*u ≤ 29993*p) ∨
    ((s = 1 ∨ s = 2 ∧ 6001*p ≤ 10000*u) ∧ 40007*p ≤ 70000*u ∧ 30000*u ≤ 19997*p) ∨
    (s = 1 ∧ 8001*p ≤ 10000*u ∧ 10000*u ≤ 9999*p) := by
  let f (i : Fin 5) := if a/p < 32 ∧ ⌊leftRate i (a/p) * a⌋₊ < p ∧
    p ≤ ⌊rightRate i (a/p) * a⌋₊ then 1 else 0
  have eq : multiplicity a p = f 0 + f 1 + f 2 + f 3 + f 4 := by
    unfold multiplicity
    simp_rw [row (a := a) (p := p)]
    exact Fin.sum_univ_five f
  have h (i : Fin 5) : f i = 0 ∨ (f i = 1 ∧ a/p < 32 ∧
      (lower i + 1/10000) * (p:ℝ) ≤ (a%p:ℕ) ∧
      ((a%p:ℕ):ℝ) < (upper i - 1/10000) * p) := by
    unfold f
    split_ifs with h
    · exact Or.inr ⟨rfl,h.1,(bounds (a := a) (p := p) (j := a/p) (i := i) h.2).2⟩
    · exact Or.inl rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  rw [show lower 2 = 4/7 from rfl, show upper 2 = 2/3 from rfl] at h2
  rw [show lower 3 = 3/5 from rfl, show upper 3 = 2/3 from rfl] at h3
  rw [show lower 4 = 4/5 from rfl, show upper 4 = 1 from rfl] at h4
  norm_num [lower,upper] at h0 h1
  norm_num at h2 h3 h4
  have u0 : f 0 = 0 ∨ f 0 = 1 ∧ a/p < 32 ∧ 2001*p ≤ 10000*(a%p) ∧ 70000*(a%p) ≤ 19993*p := by
    rcases h0 with h0|⟨e,t,l,r⟩
    · exact .inl h0
    exact .inr ⟨e,t,by exact_mod_cast (show 2001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 70000*((a%p:ℕ):ℝ) ≤ 19993*p by linarith)⟩
  have u1 : f 1 = 0 ∨ f 1 = 1 ∧ a/p < 32 ∧ 4001*p ≤ 10000*(a%p) ∧ 70000*(a%p) ≤ 29993*p := by
    rcases h1 with h1|⟨e,t,l,r⟩
    · exact .inl h1
    exact .inr ⟨e,t,by exact_mod_cast (show 4001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 70000*((a%p:ℕ):ℝ) ≤ 29993*p by linarith)⟩
  have u2 : f 2 = 0 ∨ f 2 = 1 ∧ a/p < 32 ∧ 40007*p ≤ 70000*(a%p) ∧ 30000*(a%p) ≤ 19997*p := by
    rcases h2 with h2|⟨e,t,l,r⟩
    · exact .inl h2
    exact .inr ⟨e,t,by exact_mod_cast (show 40007*(p:ℝ) ≤ 70000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 30000*((a%p:ℕ):ℝ) ≤ 19997*p by linarith)⟩
  have u3 : f 3 = 0 ∨ f 3 = 1 ∧ a/p < 32 ∧ 6001*p ≤ 10000*(a%p) ∧ 30000*(a%p) ≤ 19997*p := by
    rcases h3 with h3|⟨e,t,l,r⟩
    · exact .inl h3
    exact .inr ⟨e,t,by exact_mod_cast (show 6001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 30000*((a%p:ℕ):ℝ) ≤ 19997*p by linarith)⟩
  have u4 : f 4 = 0 ∨ f 4 = 1 ∧ a/p < 32 ∧ 8001*p ≤ 10000*(a%p) ∧ 10000*(a%p) ≤ 9999*p := by
    rcases h4 with h4|⟨e,t,l,r⟩
    · exact .inl h4
    exact .inr ⟨e,t,by exact_mod_cast (show 8001*(p:ℝ) ≤ 10000*(a%p:ℕ) by linarith),
      by exact_mod_cast (show 10000*((a%p:ℕ):ℝ) ≤ 9999*p by linarith)⟩
  clear h h0 h1 h2 h3 h4
  dsimp only
  omega

private theorem remainder {n p t q : ℕ} (he : n = q*p+t) (ht : t < p) : n%p = t := by
  rw [he,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]

/-- All selected primes eventually satisfy the cutoff and exactly the row conditions.
The last clause isolates primes absent from the clearing LCM. -/
theorem selected_rows {b p : ℕ} (hb : 224000224 ≤ b) (hp : p.Prime)
    (hm : 0 < multiplicity (b/7) p) :
    let a := b/7
    10^6 < p ∧ b+a < p^2 ∧
    Rows p (a%p) ((b-6*a-1)%p) ((3*a)%p) ((b-3*a-1)%p) (b%p) (multiplicity a p) ∧
    (3*a < p → multiplicity a p = 1 ∧ p ≤ b ∧ b < 2*p ∧ p ≤ b-2*a) := by
  let a := b/7
  let j := a/p
  let u := a%p
  let r := b%7
  have ha : a = j*p+u := by rw [mul_comm]; exact (Nat.div_add_mod a p).symm
  have hr : b = 7*a+r := (Nat.div_add_mod b 7).symm
  have hr' : r ≤ 6 := by unfold r; omega
  obtain ⟨hj,hh⟩ := selected (a := a) hp.pos hm
  have lt : a < 32*p := (Nat.div_lt_iff_lt_mul hp.pos).mp hj
  have big : 10^6 < p := by unfold a at lt; omega
  have hu : u ≤ a := Nat.mod_le _ _
  dsimp only at hh ⊢
  change 10^6 < p ∧ b+a < p^2 ∧ Rows p u ((b-6*a-1)%p) ((3*a)%p)
    ((b-3*a-1)%p) (b%p) (multiplicity a p) ∧ (3*a < p → multiplicity a p = 1 ∧ p ≤ b ∧ b < 2*p ∧ p ≤ b-2*a)
  refine ⟨big,by nlinarith [show 256*p+6 < p^2 by nlinarith],?_⟩
  have hE : 1 ≤ u+r ∧ u+r-1 < p := by unfold u; omega
  have eg : (b-6*a-1)%p = u+r-1 := remainder (q := j) (by omega) hE.2
  rw [eg]
  have zw : (b-3*a-1)%p = ((3*a)%p+(u+r-1))%p := by
    rw [← eg, ← Nat.add_mod, show 3*a+(b-6*a-1) = b-3*a-1 by omega]
  rcases hh with ⟨s,l,h⟩|⟨s,l,h⟩|⟨s,l,h⟩|⟨s,l,h⟩
  · have q := section3_zone_I1 big hr' l h
    dsimp only at q
    have short : 3*a < p → u = a := fun h => Nat.mod_eq_of_lt (by omega)
    have ev : b%p = 7*u+r-p := remainder (q := 7*j+1) (by rw [add_mul,mul_assoc]; unfold u at *; omega)
      (by unfold u; omega)
    have ew : (3*a)%p = 3*u := remainder (q := 3*j) (by rw [ha]; ring) (by unfold u; omega)
    refine ⟨Or.inl ⟨s,?_,?_,zw⟩,?_⟩ <;> unfold u at * <;> omega
  · have q := section3_zone_I2 big hr' l h
    dsimp only at q
    have ev : b%p = 7*u+r-2*p := remainder (q := 7*j+2)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    have ew : (3*a)%p = 3*u-p := remainder (q := 3*j+1)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    refine ⟨Or.inl ⟨s,?_,?_,zw⟩,?_⟩ <;> unfold u at * <;> omega
  · have q := section3_zone_II_III big hr' l h
    dsimp only at q
    have ev : b%p = 7*u+r-4*p := remainder (q := 7*j+4)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    have ew : (3*a)%p = 3*u-p := remainder (q := 3*j+1)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    have ez : (b-3*a-1)%p = 4*u+r-1-2*p := remainder (q := 4*j+2)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    unfold Rows; unfold u at *
    omega
  · have q := section3_zone_IV big hr' l h
    dsimp only at q
    have ez : (b-3*a-1)%p = 4*u+r-1-3*p := remainder (q := 4*j+3)
      (by rw [add_mul,mul_assoc]; unfold u at *; omega) (by unfold u; omega)
    unfold Rows; unfold u at *
    omega

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem factor_ne {n : ℕ} (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hn.not_ge ((hp.out.dvd_factorial).mp h)

theorem low_digit {n : ℕ} {x y : ℤ} (hn : n < p) (h : (x : ZMod p) = y) :
    (zChoose x n : ZMod p) = zChoose y n := by
  apply mul_left_cancel₀ (factor_ne hn)
  rw [← Int.cast_natCast (R := ZMod p), ← Int.cast_mul, ← Int.cast_mul,
    zChoose_mul_factorial, zChoose_mul_factorial]
  simp only [Int.cast_prod, Int.cast_sub,h]

private theorem decomp (n p : ℕ) : n = n/p*p+n%p := by
  rw [mul_comm]; exact (Nat.div_add_mod n p).symm

theorem digit_B (b h y : ℕ) (hy : y < p) :
    (b.choose (h*p+y) : ZMod p) =
      ((b/p).choose h : ZMod p) * ((b%p).choose y : ZMod p) := by
  have t := zChoose_lucas_modP (p := p) (b/p : ℕ) h (b%p) y
    (Nat.mod_lt _ hp.out.pos) hy
  rw [← Nat.cast_mul, ← Nat.cast_add, ← decomp, zChoose_natCast,zChoose_natCast] at t
  simpa only [Int.cast_natCast] using t

theorem digit_A (a h y : ℕ) (hy : y < p) :
    ((h*p+y+a).choose a : ZMod p) =
      ((h+a/p).choose (a/p) : ZMod p) * ((a%p+y).choose (a%p) : ZMod p) := by
  have hu := Nat.mod_lt a hp.out.pos
  have eq : h*p+y+a = (h+a/p)*p+(a%p+y) := by
    rw [add_mul]; have := decomp a p; omega
  by_cases le : a%p+y < p
  · have t := zChoose_lucas_modP (p := p) (↑(h+a/p) : ℤ) (a/p) (a%p+y) (a%p) le hu
    rw [← Nat.cast_mul, ← Nat.cast_add, ← eq, ← decomp, zChoose_natCast,zChoose_natCast] at t
    simpa only [Int.cast_natCast] using t
  · have eq' : h*p+y+a = (h+a/p+1)*p+(a%p+y-p) := by rw [eq,add_mul (h+a/p) 1,one_mul]; omega
    have t := zChoose_lucas_modP (p := p) (↑(h+a/p+1) : ℤ) (a/p) (a%p+y-p) (a%p)
      (by omega) hu
    rw [← Nat.cast_mul, ← Nat.cast_add, ← eq', ← decomp, zChoose_natCast,
      Nat.choose_eq_zero_of_lt (by omega : a%p+y-p < a%p), Nat.cast_zero,
      mul_zero,Int.cast_natCast] at t
    have z := low_digit (p := p) (x := ↑(a%p+y)) (y := ↑(a%p+y-p:ℕ)) hu (by
      rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero])
    rw [zChoose_natCast,zChoose_natCast,Int.cast_natCast,Int.cast_natCast,
      Nat.choose_eq_zero_of_lt (by omega : a%p+y-p < a%p), Nat.cast_zero] at z
    rw [t,z,mul_zero]

theorem upper_zero {u y : ℕ} (hu : u < p) (hy : y < p) (h : p-1-u < y) :
    ((u+y).choose u : ZMod p) = 0 := by
  have z := low_digit (p := p) (x := ↑(u+y)) (y := ↑(u+y-p:ℕ)) hu (by
    rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero])
  rw [zChoose_natCast,zChoose_natCast,Int.cast_natCast,Int.cast_natCast,
    Nat.choose_eq_zero_of_lt (by omega : u+y-p < u),Nat.cast_zero] at z
  exact z

def lastDigit (b i : ℕ) : ℤ :=
  zChoose ((b:ℤ)-3*(↑(b/7:ℕ):ℤ)-1-i) (b-6*(b/7)-1)

def highDigit (b p h : ℕ) : ℤ := ↑((b-3*(b/7)-1)/p : ℕ) - h

omit hp in
theorem last_eq {b h y : ℕ} (hb : 7 ≤ b) :
    lastDigit b (h*p+y) = zChoose (highDigit b p h * p +
      (↑((b-3*(b/7)-1)%p:ℕ) - (y:ℤ))) (((b-6*(b/7)-1)/p)*p+(b-6*(b/7)-1)%p) := by
  unfold lastDigit highDigit
  rw [← decomp]
  congr 1
  have q := decomp (b-3*(b/7)-1) p
  rw [Nat.cast_add, Nat.cast_mul, sub_mul, ← Nat.cast_mul]
  omega

theorem last_small {b h y : ℕ} (hb : 7 ≤ b)
    (hy : y ≤ (b-3*(b/7)-1)%p) (ht : (b-3*(b/7)-1)%p-y < (b-6*(b/7)-1)%p) :
    (p:ℤ) ∣ lastDigit b (h*p+y) := by
  rw [last_eq hb, ← Nat.cast_sub hy]
  exact (first_order_lucas_lift ht (Nat.mod_lt _ hp.out.pos) _ _).1


def headDigit (b i : ℕ) : ℤ :=
  (-1 : ℤ)^(i+b/7) * (b.choose i : ℤ) * ((i+b/7).choose (b/7) : ℤ)

def headScale (b p h : ℕ) : ℤ :=
  (-1 : ℤ)^(h*p+b/7) * ((b/p).choose h : ℤ) * ((h+(b/7)/p).choose ((b/7)/p) : ℤ)

theorem head_eq {b h y : ℕ} (hy : y < p) :
    (headDigit b (h*p+y) : ZMod p) = (headScale b p h : ZMod p) *
      ((-1 : ZMod p)^y * ((b%p).choose y : ZMod p) *
      (((b/7)%p+y).choose ((b/7)%p) : ZMod p)) := by
  unfold headDigit headScale
  push_cast
  rw [digit_A _ _ _ hy,digit_B _ _ _ hy, show h*p+y+b/7 = h*p+b/7+y by omega, pow_add _ (h*p+b/7)]
  ring

theorem head_vanish {b h y : ℕ} (hy : y < p)
    (hz : b%p < y ∨ p-1-(b/7)%p < y) : (p:ℤ) ∣ headDigit b (h*p+y) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, head_eq hy]
  rcases hz with hz | hz
  · simp [Nat.choose_eq_zero_of_lt hz]
  · rw [upper_zero (Nat.mod_lt _ hp.out.pos) hy hz,mul_zero,mul_zero]

theorem head_double {b h y : ℕ} (hy : y < p)
    (hv : b%p < y) (hu : p-1-(b/7)%p < y) : (p:ℤ)^2 ∣ headDigit b (h*p+y) := by
  unfold headDigit
  rw [sq]
  apply mul_dvd_mul
  · apply dvd_mul_of_dvd_right
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,digit_B _ _ _ hy,
      Nat.choose_eq_zero_of_lt hv,Nat.cast_zero,mul_zero]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,digit_A _ _ _ hy,
      upper_zero (Nat.mod_lt _ hp.out.pos) hy hu,mul_zero]

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset

/-- Padded blocks, including the last partial block. The last clause permits
cutting at the left endpoint group without losing divisibility. -/
def BlockLaw (b p s : ℕ) : Prop :=
  ∀ h : ℕ,
    (∀ y < p, (p:ℤ)^(s-1) ∣ residueCoeff b (h*p+y)) ∧
    (p:ℤ)^s ∣ ∑ y ∈ range p, residueCoeff b (h*p+y) ∧
    ∀ y < p, (3*(b/7))%p < y → (p:ℤ)^s ∣ residueCoeff b (h*p+y)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem shifted_sum {u e z n : ℕ} (hd : u+e < n) (hn : n < p) :
    ∑ y ∈ range p, (-1 : ZMod p)^y * (n.choose y : ZMod p) *
      ((u+y).choose u : ZMod p) * (zChoose ((z:ℤ)-y) e : ZMod p) = 0 := by
  have h := congrArg (Int.cast (R := ZMod p)) (shifted_zero n u e z hd)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast,Int.cast_zero] at h
  refine Eq.trans (sum_subset (s₁ := range (n+1)) (range_mono hn) ?_).symm h
  intro i _ hi
  simp [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi; omega : n < i)]

private theorem normalize {z e y : ℕ} (M : ℤ) (j : ℕ)
    (hz : z < p) (he : e < p) (hy : y < p) (h : y ≤ z ∨ z < e) :
    (zChoose (M*p+((z:ℤ)-y)) (j*p+e) : ZMod p) =
      (zChoose (if z < e then M-1 else M) j : ZMod p) * (zChoose ((z:ℤ)-y) e : ZMod p) := by
  by_cases le : y ≤ z
  · rw [← Nat.cast_sub le,zChoose_lucas_modP M j _ e (by omega) he,
      zChoose_natCast,Int.cast_natCast]
    split_ifs with t
    · rw [Nat.choose_eq_zero_of_lt (by omega : z-y < e), Nat.cast_zero,mul_zero,mul_zero]
    · rfl
  · have ll : y ≤ p+z := by omega
    have eq : M*p+((z:ℤ)-y) = (M-1)*p+↑(p+z-y:ℕ) := by
      rw [Nat.cast_sub ll,Nat.cast_add]; ring
    have t : (zChoose ((z:ℤ)-y) e : ZMod p) = ((p+z-y).choose e : ZMod p) := by
      rw [low_digit (y := ↑(p+z-y:ℕ)) he (by
        rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Nat.cast_sub ll,
          Nat.cast_add,ZMod.natCast_self,zero_add]),zChoose_natCast,Int.cast_natCast]
    rw [eq,zChoose_lucas_modP _ _ _ _ (by omega) he, t,if_pos (by omega)]

private theorem row_one {b : ℕ} (hb : 7 ≤ b)
    (hd : (b/7)%p + (b-6*(b/7)-1)%p < b%p)
    (hm : p-1 ≤ (3*(b/7))%p + (b-6*(b/7)-1)%p + (b/7)%p)
    (hz : (b-3*(b/7)-1)%p = ((3*(b/7))%p+(b-6*(b/7)-1)%p)%p) :
    BlockLaw b p 1 := by
  intro h
  let u := (b/7)%p
  let e := (b-6*(b/7)-1)%p
  let w := (3*(b/7))%p
  let z := (b-3*(b/7)-1)%p
  let v := b%p
  let j := (b-6*(b/7)-1)/p
  let M := highDigit b p h
  let K : ZMod p := (headScale b p h : ZMod p) * (zChoose (if z < e then M-1 else M) j : ZMod p)
  change p-1 ≤ w+e+u at hm
  change z = (w+e)%p at hz
  have hw : w < p := Nat.mod_lt _ hp.out.pos
  have he : e < p := Nat.mod_lt _ hp.out.pos
  have hu : u < p := Nat.mod_lt _ hp.out.pos
  have hz' : z < p := Nat.mod_lt _ hp.out.pos
  have val (y : ℕ) (hy : y < p) : (residueCoeff b (h*p+y) : ZMod p) =
      K*((-1:ZMod p)^y * (v.choose y : ZMod p) * ((u+y).choose u : ZMod p) *
        (zChoose ((z:ℤ)-y) e : ZMod p)) := by
    change ((headDigit b (h*p+y) * lastDigit b (h*p+y) : ℤ) : ZMod p) = _
    rw [Int.cast_mul,head_eq hy]
    by_cases t : p-1-u < y
    · have q := upper_zero hu hy t
      unfold u at *
      rw [q]; ring
    have alt : y ≤ z ∨ z < e := by
      by_cases hwe : w+e < p
      · rw [Nat.mod_eq_of_lt hwe] at hz; omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ w+e),Nat.mod_eq_of_lt (by omega)] at hz
        omega
    rw [last_eq hb, normalize M j hz' he hy alt]
    unfold K v u
    ring
  refine ⟨fun y _ => by simp,?_,?_⟩
  · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum,
      sum_congr rfl (fun y hy => val y (mem_range.mp hy)), ← mul_sum,
      shifted_sum (z := z) hd (Nat.mod_lt _ hp.out.pos), mul_zero]
  · intro y hy ht
    change w < y at ht
    rw [pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd,val y hy]
    by_cases t : p-1-u < y
    · rw [upper_zero hu hy t]; ring
    have le : y ≤ w+e := by omega
    have eq : ((z:ℤ) : ZMod p) = ((↑(w+e:ℕ):ℤ) : ZMod p) := by
      rw [Int.cast_natCast,Int.cast_natCast,hz,ZMod.natCast_mod]
    rw [low_digit (y := ↑(w+e-y:ℕ)) he (by
      rw [Int.cast_sub,eq,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Nat.cast_sub le]),
      zChoose_eq_zero_of_nat_lt (by omega : w+e-y < e),Int.cast_zero,mul_zero,mul_zero]

private theorem trivial_row {b : ℕ} (hb : 7 ≤ b)
    (hze : (b-3*(b/7)-1)%p < (b-6*(b/7)-1)%p)
    (hlim : b%p ≤ (b-3*(b/7)-1)%p ∨ p-1-(b/7)%p ≤ (b-3*(b/7)-1)%p) :
    BlockLaw b p 1 := by
  intro h
  have div (y : ℕ) (hy : y < p) : (p:ℤ) ∣ residueCoeff b (h*p+y) := by
    change (p:ℤ) ∣ headDigit b (h*p+y)*lastDigit b (h*p+y)
    by_cases t : y ≤ (b-3*(b/7)-1)%p
    · exact dvd_mul_of_dvd_right (last_small hb t (by omega)) _
    exact dvd_mul_of_dvd_left (head_vanish hy (by omega)) _
  simp only [pow_one]
  exact ⟨fun _ _ => by simp,dvd_sum fun y hy => div y (mem_range.mp hy),fun y hy _ => div y hy⟩

private theorem double_eval {u v z e y : ℕ} (hu : u < p) (hep : e < p)
    (_hv : v < z) (he : z < e) (hl : z-v = e-1-z)
    (hy : y ≤ z) :
    let l := z-v
    ((-1 : ZMod p)^y * (v.choose y : ZMod p) * ((u+y).choose u : ZMod p)) *
      ((-1:ZMod p)^(e-1-(z-y)) * ((z-y).factorial : ZMod p) *
        ((e-1-(z-y)).factorial : ZMod p)) =
    ((-1:ZMod p)^l * (v.factorial:ZMod p) * (l.factorial:ZMod p)^2) *
      ((-1 : ZMod p)^y * ((p-1-u).choose y : ZMod p) *
        ((l+y).choose l : ZMod p) * (zChoose ((z:ℤ)-y) l : ZMod p)) := by
  dsimp only
  rw [← Nat.cast_sub hy,zChoose_natCast,Int.cast_natCast]
  by_cases ht : y ≤ p-1-u
  · rw [section5_upper_binom_modP hu ht]
    by_cases ty : y ≤ v
    · have f := congrArg (Nat.cast (R := ZMod p))
        (section5_binom_factorial_identity (ell := z-v) (z := z) (e := e) ty (by omega) (by omega))
      simp only [Nat.cast_mul,Nat.cast_pow] at f
      have s : (-1:ZMod p)^y * (-1)^y = 1 := by rw [← mul_pow]; simp
      rw [show e-1-(z-y) = e-1-z+y by omega,pow_add _ (e-1-z), ← hl]
      rw [← hl] at f
      linear_combination
        ((-1:ZMod p)^y * (-1)^(z-v) * ((p-1-u).choose y : ZMod p)) * f +
        ((-1:ZMod p)^y * (-1)^(z-v) * ((p-1-u).choose y : ZMod p) *
          (v.choose y : ZMod p) * ((z-y).factorial : ZMod p) * ((z-v+y).factorial : ZMod p)) * s
    · rw [Nat.choose_eq_zero_of_lt (by omega : v < y),Nat.choose_eq_zero_of_lt (by omega : z-y < z-v)]
      simp
  · rw [upper_zero hu (by omega) (by omega),Nat.choose_eq_zero_of_lt (by omega : p-1-u < y)]
    simp


private theorem row_two {b : ℕ} (hb : 7 ≤ b)
    (hv : b%p < (b-3*(b/7)-1)%p)
    (he : (b-3*(b/7)-1)%p < (b-6*(b/7)-1)%p)
    (hw : b%p < (3*(b/7))%p)
    (hn : p-1-(b/7)%p ≤ (b-3*(b/7)-1)%p)
    (hl : (b-3*(b/7)-1)%p-b%p = (b-6*(b/7)-1)%p-1-(b-3*(b/7)-1)%p)
    (hd : 2*((b-3*(b/7)-1)%p-b%p) < p-1-(b/7)%p) :
    BlockLaw b p 2 := by
  intro h
  let u := (b/7)%p
  let e := (b-6*(b/7)-1)%p
  let w := (3*(b/7))%p
  let z := (b-3*(b/7)-1)%p
  let v := b%p
  let j := (b-6*(b/7)-1)/p
  let M := highDigit b p h
  let l := z-v
  let N := p-1-u
  let C (y : ℕ) := residueCoeff b (h*p+y)
  let K : ZMod p := (headScale b p h : ZMod p) *
    ((M:ZMod p) * (zChoose (M-1) j : ZMod p)) *
    ((-1:ZMod p)^l * (v.factorial:ZMod p) * (l.factorial:ZMod p)^2)
  change v < z at hv
  change z < e at he
  change v < w at hw
  change N ≤ z at hn
  change z-v = e-1-z at hl
  change 2*l < N at hd
  have hep : e < p := Nat.mod_lt _ hp.out.pos
  have hu : u < p := Nat.mod_lt _ hp.out.pos
  have high (y : ℕ) (hy : y < p) (hh : z < y) : (p:ℤ)^2 ∣ C y :=
    dvd_mul_of_dvd_left (head_double (b := b) (h := h) hy (hv.trans hh) (hn.trans_lt hh))
      (lastDigit b (h*p+y))
  have low (y : ℕ) (hh : y ≤ z) : (p:ℤ) ∣ lastDigit b (h*p+y) :=
    last_small hb hh (lt_of_le_of_lt (Nat.sub_le _ _) he)
  have div (y : ℕ) (hy : y < p) : (p:ℤ) ∣ C y := by
    by_cases hh : y ≤ z
    · exact dvd_mul_of_dvd_right (low y hh) (headDigit b (h*p+y))
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (high y hy (by omega))
  refine ⟨fun y hy => by simpa using div y hy, ?_, ?_⟩
  case refine_2 =>
    intro y hy ht
    by_cases hh : y ≤ z
    · rw [sq]
      exact mul_dvd_mul (head_vanish (b := b) (h := h) hy (.inl (hw.trans ht))) (low y hh)
    exact high y hy (by omega)
  have val (y : ℕ) (hy : y < p) :
      ((C y / p : ℤ) : ZMod p) * (e.factorial : ZMod p) =
        K * ((-1 : ZMod p)^y * (N.choose y : ZMod p) * ((l+y).choose l : ZMod p) *
          (zChoose ((z:ℤ)-y) l : ZMod p)) := by
    by_cases hh : y ≤ z
    · have lift : ((lastDigit b (h*p+y) / p : ℤ) : ZMod p) * (e.factorial : ZMod p) =
          (M:ZMod p) * (zChoose (M-1) j : ZMod p) *
          (-1:ZMod p)^(e-1-(z-y)) * ((z-y).factorial : ZMod p) *
          ((e-1-(z-y)).factorial : ZMod p) := by
        rw [last_eq hb, ← Nat.cast_sub hh]
        exact (first_order_lucas_lift (lt_of_le_of_lt (Nat.sub_le z y) he) hep j M).2
      change (((headDigit b (h*p+y) * lastDigit b (h*p+y)) / p : ℤ) : ZMod p) * _ = _
      rw [Int.mul_ediv_assoc _ (low y hh),Int.cast_mul,mul_assoc,lift,head_eq hy]
      have t := double_eval hu hep hv he hl hh
      unfold K l N
      change (headScale b p h : ZMod p) * ((-1:ZMod p)^y * (v.choose y:ZMod p) *
        ((u+y).choose u:ZMod p)) * _ = _
      linear_combination ((headScale b p h : ZMod p) * M * (zChoose (M-1) j : ZMod p)) * t
    · obtain ⟨m,hm⟩ := high y hy (by omega)
      have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [hm,sq,mul_assoc,Int.mul_ediv_cancel_left _ ne,Int.cast_mul,
        Int.cast_natCast,ZMod.natCast_self, Nat.choose_eq_zero_of_lt (by omega : N < y)]
      simp
  have eq : (∑ y ∈ range p, C y) = (p:ℤ) * ∑ y ∈ range p, C y / p := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => (Int.mul_ediv_cancel' (div y (mem_range.mp hy))).symm
  change (p:ℤ)^2 ∣ ∑ y ∈ range p, C y
  rw [eq,sq]
  apply mul_dvd_mul_left
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
  apply mul_right_cancel₀ (factor_ne hep)
  rw [zero_mul,sum_mul,sum_congr rfl (fun y hy => val y (mem_range.mp hy)),← mul_sum,
    shifted_sum (z := z) (show l+l < N by omega) (show N < p by omega),mul_zero]

theorem blocks_of_rows {b s : ℕ} (hb : 7 ≤ b)
    (hr : Rows p ((b/7)%p) ((b-6*(b/7)-1)%p) ((3*(b/7))%p) ((b-3*(b/7)-1)%p) (b%p) s) :
    BlockLaw b p s := by
  rcases hr with ⟨rfl,d,m,z⟩|⟨rfl,e,l⟩|⟨rfl,v,e,w,n,l,d⟩
  · exact row_one hb d m z
  · exact trivial_row hb e l
  · exact row_two hb v e w n l d

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Finset

theorem blocks_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n p : ℕ) :
    ∑ i ∈ range (n*p), f i = ∑ h ∈ range n, ∑ y ∈ range p, f (h*p+y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem window {n p : ℕ} (hp : 0 < p) :
    n/p*p ≤ n ∧ n < (n/p+1)*p := by
  rw [add_mul,one_mul]
  have := Nat.mod_lt n hp
  have ht := Nat.div_add_mod n p
  rw [mul_comm p] at ht
  omega

theorem block_Q {b p s : ℕ} (hp : 0 < p) (H : BlockLaw b p s) :
    (p:ℤ)^s ∣ paperQ b := by
  let n := 3*(b/7)
  let f := residueCoeff b
  let m := n/p
  have hw : m*p ≤ n ∧ n < (m+1)*p := window hp
  have main : (p:ℤ)^s ∣ ∑ i ∈ range ((m+1)*p), f i := by
    rw [blocks_sum]
    exact dvd_sum (fun h _ => (H h).2.1)
  rw [← sum_range_add_sum_Ico f (show n+1 ≤ (m+1)*p by omega)] at main
  refine (dvd_add_left ?_).mp main
  apply dvd_sum
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  rw [add_mul,one_mul] at hr
  have hn : m*p+n%p = n := by rw [mul_comm]; exact Nat.div_add_mod n p
  have ht := (H m).2.2 (i-m*p) (by omega) (show n%p < i-m*p by omega)
  rwa [Nat.add_sub_of_le (by omega : m*p ≤ i)] at ht


theorem padded_P {b m : ℕ} (hb : 7 ≤ b) (hm : b < m) :
    paperP b = (paperQ b : ℚ) * harmonicRat b +
      ∑ i ∈ range m, (residueCoeff b i : ℚ) * harmonicRat i := by
  have he := finite_form_identity hb
  have hs : ∑ i ∈ range (b+1), (residueCoeff b i : ℚ) * harmonicRat i =
      ∑ i ∈ range m, (residueCoeff b i : ℚ) * harmonicRat i := by
    apply sum_subset (range_mono hm)
    intro i _ hi
    rw [mem_range] at hi
    simp [residueCoeff,Nat.choose_eq_zero_of_lt (by omega : b < i)]
  rw [← hs]; linarith

/-- A rational equal to p^s times a rational with denominator prime to p. -/
def Val (p s : ℕ) (x : ℚ) : Prop := ∃ t : ℚ, ¬p ∣ t.den ∧ x = (p:ℚ)^s*t

namespace Val
variable {p s : ℕ} [hp : Fact p.Prime] {x y : ℚ}

theorem add (hx : Val p s x) (hy : Val p s y) : Val p s (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,fun t => (hp.out.dvd_mul.mp (dvd_trans t (Rat.add_den_dvd a b))).elim ha hb,
    (mul_add _ _ _).symm⟩

theorem sub (hx : Val p s x) (hy : Val p s y) : Val p s (x-y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a-b,fun t => (hp.out.dvd_mul.mp (dvd_trans t (Rat.sub_den_dvd a b))).elim ha hb,
    (mul_sub _ _ _).symm⟩

omit hp in
theorem scale (hx : Val p s x) (n : ℤ) : Val p s (n*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨n*a,?_,by ring⟩
  intro h
  have t := dvd_trans h (Rat.mul_den_dvd n a)
  rw [Rat.den_intCast,one_mul] at t
  exact ha t

theorem sum (I : Finset ℕ) {f : ℕ → ℚ} (h : ∀ i ∈ I, Val p s (f i)) :
    Val p s (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hp.out.not_dvd_one, by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit hp in
theorem of_dvd {n : ℤ} (hn : (p:ℤ)^s ∣ n) (hx : ¬p ∣ x.den) : Val p s (n*x) := by
  obtain ⟨m,rfl⟩ := hn
  refine ⟨m*x,?_,by push_cast; ring⟩
  intro h
  have t := dvd_trans h (Rat.mul_den_dvd m x)
  rw [Rat.den_intCast,one_mul] at t
  exact hx t

theorem dvd {n : ℤ} (hn : Val p s n) : (p:ℤ)^s ∣ n := by
  obtain ⟨t,ht,eq⟩ := hn
  have e : n*(t.den:ℤ) = (p:ℤ)^s*t.num := by
    have q := congrArg (fun r : ℚ => r*t.den) eq
    rw [mul_assoc,Rat.mul_den_eq_num] at q
    exact_mod_cast q
  have d : (p:ℤ)^s ∣ n*(t.den:ℤ) := ⟨_,e⟩
  rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at d
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact ((hp.out.coprime_iff_not_dvd.mpr ht).pow_left s).dvd_of_dvd_mul_right d

private theorem unit_den (i : ℕ) : ((1:ℚ) / (i:ℚ)).den ∣ i := by
  rw [show (1:ℚ) / (i:ℚ) = Rat.divInt 1 i by rw [Rat.divInt_eq_div]; rfl]
  exact Int.ofNat_dvd.mp (Rat.den_dvd 1 i)

theorem harmonic {n : ℕ} (hn : n < p) : ¬p ∣ (harmonicRat n).den := by
  have hr : Val p 0 (harmonicRat n) := by
    unfold harmonicRat
    apply sum
    intro i hi
    refine ⟨_,?_,by rw [pow_zero,one_mul]⟩
    rw [← Nat.cast_add_one]
    exact fun d => (Nat.le_of_dvd (by omega : 0 < i+1) (dvd_trans d (unit_den _))).not_gt
      (lt_of_le_of_lt (mem_range.mp hi) hn)
  obtain ⟨t,ht,eq⟩ := hr
  rw [eq,pow_zero,one_mul]; exact ht

theorem rest (n : ℕ) : ∃ r : ℚ, ¬p ∣ r.den ∧
    (p:ℚ)*harmonicRat n = harmonicRat (n/p)+(p:ℚ)*r := by
  refine ⟨_,?_,prime_mul_harmonicRat_split hp.out⟩
  have t : Val p 0 (∑ i ∈ (Icc 1 n).filter (fun i => ¬p ∣ i), (1:ℚ) / (i:ℚ)) := by
    apply sum
    intro i hi
    refine ⟨_,?_,by rw [pow_zero,one_mul]⟩
    exact fun d => (mem_filter.mp hi).2 (dvd_trans d (unit_den i))
  obtain ⟨r,hr,eq⟩ := t
  rw [eq,pow_zero,one_mul]
  exact hr

theorem scaled_harmonic {n : ℕ} (hn : n < p^2) :
    ¬p ∣ ((p:ℚ)*harmonicRat n).den := by
  obtain ⟨r,hr,eq⟩ := rest (p := p) n
  rw [eq]
  have low := harmonic (p := p) (n := n/p) ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr
    (by rwa [sq] at hn))
  have h : ¬p ∣ ((p:ℚ)*r).den := by
    intro t
    have d := dvd_trans t (Rat.mul_den_dvd p r)
    rw [Rat.den_natCast,one_mul] at d
    exact hr d
  exact fun t => (hp.out.dvd_mul.mp (dvd_trans t (Rat.add_den_dvd _ _))).elim low h

end Val

variable {b p s : ℕ} [hp : Fact p.Prime]

private theorem scaled_block (H : BlockLaw b p s) {h : ℕ} (hh : h < p) :
    Val p s (∑ y ∈ range p, (residueCoeff b (h*p+y):ℚ) * ((p:ℚ)*harmonicRat (h*p+y))) := by
  let C (y : ℕ) := residueCoeff b (h*p+y)
  let F (y : ℕ) := (C y:ℚ)*((p:ℚ)*harmonicRat (h*p+y))
  have a := Val.of_dvd (H h).2.1 (Val.harmonic hh)
  rw [Int.cast_sum,sum_mul] at a
  let G (y : ℕ) := (C y:ℚ)*harmonicRat h
  have d : Val p s (∑ y ∈ range p, (F y - G y)) := by
    apply Val.sum
    intro y hy
    have l := mem_range.mp hy
    obtain ⟨r,hr,eq⟩ := Val.rest (p := p) (h*p+y)
    rw [add_comm (h*p) y,Nat.add_mul_div_right _ _ hp.out.pos,Nat.div_eq_of_lt l,zero_add,
        add_comm y (h*p)] at eq
    have hd : (p:ℤ)^s ∣ (p:ℤ)*C y :=
      dvd_trans (pow_dvd_pow _ (by omega : s ≤ (s-1)+1)) (by
        rw [pow_succ']; exact mul_dvd_mul_left _ ((H h).1 y l))
    convert Val.of_dvd hd hr using 1
    unfold F G
    rw [eq]
    push_cast
    ring
  rw [sum_sub_distrib] at d
  have t := d.add a
  change Val p s ((∑ y ∈ range p, F y) - (∑ y ∈ range p, G y) + (∑ y ∈ range p, G y)) at t
  rwa [sub_add_cancel] at t

theorem cleared_small (hb : 7 ≤ b) (hb2 : b < p^2) (hl : p ≤ 3*(b/7)) (H : BlockLaw b p s) :
    (p:ℤ)^s ∣ (cleared b).num := by
  have hv : Val p s ((p:ℚ)*paperP b) := by
    rw [padded_P hb (window (n := b) hp.out.pos).2,blocks_sum,mul_add,mul_left_comm]
    apply (Val.of_dvd (block_Q hp.out.pos H) (Val.scaled_harmonic hb2)).add
    rw [mul_sum]
    apply Val.sum
    intro h hh
    rw [mul_sum]
    simp_rw [mul_left_comm (p:ℚ) (↑(residueCoeff b _) : ℚ)]
    exact scaled_block H (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hh))
      ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr (by rwa [sq] at hb2)))
  have hd : p ∣ Nat.lcmUpto (3*(b/7)) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.out.pos,hl⟩)
  obtain ⟨n,hn⟩ := hd
  have hc : Val p s (cleared b) := by
    unfold cleared
    rw [hn,Nat.cast_mul,mul_comm (p:ℚ),mul_assoc,← Int.cast_natCast (R := ℚ) n]
    exact hv.scale n
  obtain ⟨m,hm⟩ := cleared_integral b
  rw [hm] at hc ⊢
  rw [Rat.num_intCast]
  exact hc.dvd

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Filter Finset
variable {b p v y : ℕ} [hp : Fact p.Prime]

private theorem pair_coeff (hb : 7 ≤ b) (ha : 3*(b/7) < p)
    (hbv : b = p+v) (hv : v < p) (hy : y < p) :
    (p:ℤ) ∣ residueCoeff b y + residueCoeff b (p+y) := by
  have odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have base : b/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have q : (b/7)/p = 0 := Nat.div_eq_of_lt (by omega)
  have e : b-6*(b/7)-1 < p := by omega
  have last : (lastDigit b (p+y) : ZMod p) = lastDigit b y := by
    unfold lastDigit
    apply low_digit e
    simp
  have first : (headDigit b (p+y) : ZMod p) = -(headDigit b y : ZMod p) := by
    have f := head_eq (b := b) (h := 1) hy
    have g := head_eq (b := b) (h := 0) hy
    simp only [one_mul,zero_mul,zero_add] at f g
    rw [f,g]
    simp [headScale,base,q,pow_add,odd.neg_one_pow]
  change (p:ℤ) ∣ headDigit b y * lastDigit b y + headDigit b (p+y) * lastDigit b (p+y)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_mul,last,first]
  ring

private theorem pair_val (hb : 7 ≤ b) (ha : 3*(b/7) < p)
    (hbv : b = p+v) (hv : v < p) (hy : y < p) :
    Val p 1 ((residueCoeff b y:ℚ)*(harmonicRat y-harmonicRat v) +
      (residueCoeff b (p+y):ℚ)*(harmonicRat (p+y)-harmonicRat b)) := by
  have reg : ¬p ∣ (harmonicRat y-harmonicRat v).den := fun d =>
    (hp.out.dvd_mul.mp (dvd_trans d (Rat.sub_den_dvd _ _))).elim (Val.harmonic hy) (Val.harmonic hv)
  have div := pair_coeff hb ha hbv hv hy
  by_cases le : y ≤ v
  · have diff : Val p 1 ((harmonicRat (p+y)-harmonicRat b)-(harmonicRat y-harmonicRat v)) := by
      rw [hbv]
      obtain ⟨r,hr,eq⟩ := section6_harmonic_shift_pDiv hp.out le hv
      exact ⟨r,hr,by rw [pow_one,eq]⟩
    have h := Val.of_dvd (s := 1) (by rwa [pow_one] : (p:ℤ)^1 ∣
      residueCoeff b y + residueCoeff b (p+y)) reg
    convert h.add (diff.scale (residueCoeff b (p+y))) using 1
    push_cast
    ring
  · have z : residueCoeff b (p+y) = 0 := by
      simp [residueCoeff,Nat.choose_eq_zero_of_lt (by omega : b < p+y)]
    rw [z,add_zero] at div
    rw [z,Int.cast_zero,zero_mul,add_zero]
    exact Val.of_dvd (by rwa [pow_one]) reg


private theorem tail_div (hb : 7 ≤ b) (ha : 3*(b/7) < p) (h1 : p ≤ b)
    (h2 : b < 2*p) (h3 : p ≤ b-2*(b/7)) :
    (p:ℤ)^2 ∣ (∑ y ∈ range p, residueCoeff b y) - paperQ b := by
  rw [← sum_range_add_sum_Ico (residueCoeff b) (show 3*(b/7)+1 ≤ p by omega),
    show paperQ b = ∑ i ∈ range (3*(b/7)+1), residueCoeff b i from rfl,add_sub_cancel_left]
  apply dvd_sum
  intro i hi
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  by_cases t : i < b-3*(b/7)
  · rw [residueCoeff_middle_zero l (by omega)]; simp
  have v : b%p = b-p := by
    rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt (by omega)]
  have hd := head_double (b := b) (h := 0) u (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega : b/7 < p)]; omega)
  rw [zero_mul,zero_add] at hd
  exact dvd_mul_of_dvd_left hd (lastDigit b i)

omit hp in
private theorem pair_total (hb : 7 ≤ b) (hbv : b = p+v) (hv : v < p) :
    let L := ∑ i ∈ range p, residueCoeff b i
    paperP b = (paperQ b - (L:ℚ)) * harmonicRat b + (L:ℚ)*harmonicRat v +
      ∑ y ∈ range p, ((residueCoeff b y:ℚ)*(harmonicRat y-harmonicRat v) +
        (residueCoeff b (p+y):ℚ)*(harmonicRat (p+y)-harmonicRat b)) := by
  have z : (∑ i ∈ range (p+p), (residueCoeff b i:ℚ)) = 0 := by
    rw [← sum_subset (s₁ := range (b+1)) (range_mono (by omega)) (by
      intro i _ hi
      rw [mem_range] at hi
      simp [residueCoeff,Nat.choose_eq_zero_of_lt (by omega : b < i)]),
      ← Int.cast_sum,residue_sum_zero hb,Int.cast_zero]
  rw [sum_range_add] at z
  dsimp only
  rw [padded_P hb (show b < p+p by omega),sum_range_add,Int.cast_sum,sum_add_distrib]
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  linear_combination harmonicRat b * z

theorem cleared_large (hb : 7 ≤ b) (ha : 3*(b/7) < p) (h1 : p ≤ b)
    (h2 : b < 2*p) (h3 : p ≤ b-2*(b/7)) (H : BlockLaw b p 1) :
    (p:ℤ)^1 ∣ (cleared b).num := by
  let v := b-p
  have hv : v < p := by unfold v; omega
  have hbv : b = p+v := by unfold v; omega
  let L := ∑ i ∈ range p, residueCoeff b i
  have hvp : Val p 1 (paperP b) := by
    rw [pair_total hb hbv hv]
    refine Val.add (Val.add ?_ ?_) (Val.sum _ fun y hy => pair_val hb ha hbv hv (mem_range.mp hy))
    · have hdiv : (p:ℤ)^2 ∣ paperQ b - L :=
        by rw [← neg_sub,dvd_neg]; exact tail_div hb ha h1 h2 h3
      obtain ⟨m,hm⟩ := hdiv
      have he : (paperQ b:ℚ) - L = (p:ℚ)^2*m := by exact_mod_cast hm
      have hs := Val.scaled_harmonic (p := p) (n := b) (by nlinarith [hp.out.two_le])
      rw [he]
      convert Val.of_dvd (dvd_mul_right ((p:ℤ)^1) m) hs using 1
      push_cast
      ring
    · have hl := (H 0).2.1
      simp only [zero_mul,zero_add] at hl
      exact Val.of_dvd hl (Val.harmonic hv)
  have t := hvp.scale (Nat.lcmUpto (3*(b/7)))
  rw [Int.cast_natCast] at t
  change Val p 1 (cleared b) at t
  obtain ⟨m,hm⟩ := cleared_integral b
  rw [hm] at t ⊢
  rw [Rat.num_intCast]
  exact t.dvd

theorem local_divisibility {b : ℕ} (hb : 224000224 ≤ b) : LocalDivisibility b := by
  intro p hp hm
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,cut,rows,large⟩ := selected_rows hb hp hm
  have H := blocks_of_rows (by omega : 7 ≤ b) rows
  refine ⟨block_Q hp.pos H,?_⟩
  rcases le_or_gt p (3*(b/7)) with h|h
  · exact cleared_small (by omega) (by omega) h H
  obtain ⟨s,h1,h2,h3⟩ := large h
  rw [s] at H ⊢
  exact cleared_large (by omega) h h1 h2 h3 H

theorem local_eventually : ∀ᶠ b in atTop, LocalDivisibility b :=
  (eventually_ge_atTop 224000224).mono fun _ hb => local_divisibility hb

theorem singleton_finite_of_sizes (sizes : ∀ᶠ b in atTop, SizeBounds b) : Solutions.Finite :=
  singleton_finite_of_local_bounds local_eventually sizes

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Filter Finset Real

private theorem near_peak {a b n : ℕ} (ha : 10^12 ≤ a) (h : a = b/7)
    (lo : 12259*a ≤ 10000*n) (hi : 10000*n ≤ 12261*a) :
    exp (-0.33*a) ≤ mass b n ∧ mass b n ≤ exp (-0.323*a) := by
  let g := b-6*a-1
  let t := n+(b-3*a)
  let m := n+b
  have gp : 0 < g := by unfold g; omega
  have gt : g < t := by unfold g t; omega
  have na : a < n := by omega
  have bm : b < m := by unfold m; omega
  have ap : 0 < a := by omega
  have bp : 0 < b := by omega
  have ta : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have tb : (7:ℝ)*a ≤ b := by exact_mod_cast (show 7*a ≤ b by omega)
  have ub : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by omega)
  have tl : (12259:ℝ)*a ≤ 10000*n := by exact_mod_cast lo
  have tu : (10000:ℝ)*n ≤ 12261*a := by exact_mod_cast hi
  have tg : (g:ℝ) = (b:ℝ)-6*a-1 := by
    unfold g
    rw [Nat.cast_sub (by omega : 1 ≤ b-6*a),Nat.cast_sub (by omega : 6*a ≤ b)]
    push_cast
    rfl
  have tt : (t:ℝ) = (n:ℝ)+b-3*a := by
    unfold t
    rw [Nat.cast_add,Nat.cast_sub (by omega : 3*a ≤ b)]
    push_cast
    ring
  have tm : (m:ℝ) = n+b := Nat.cast_add _ _
  have u1 := choose_upper weight3 na.le
  have u2 := choose_upper weight4 gt.le
  have u3 := choose_upper weight5 bm.le
  have l1 := choose_lower (L := 20360/100000) (M := 169050/100000) ap na
    ((mul_le_mul_of_nonneg_right cap2 (by positivity : 0 ≤ (a:ℝ))).trans (by linarith))
    ((mul_le_mul_of_nonneg_right cap3 (by linarith : 0 ≤ (n:ℝ)-a)).trans (by linarith))
  have l2 := choose_lower (L := 165350/100000) (M := 21230/100000) gp gt
    ((mul_le_mul_of_nonneg_right cap4 (by positivity : 0 ≤ (g:ℝ))).trans (by linarith))
    ((mul_le_mul_of_nonneg_right cap5 (by linarith : 0 ≤ (t:ℝ)-g)).trans (by linarith))
  have l3 := choose_lower (L := 16134/100000) (M := 190340/100000) bp bm
    ((mul_le_mul_of_nonneg_right cap0 (by positivity : 0 ≤ (b:ℝ))).trans (by linarith))
    ((mul_le_mul_of_nonneg_right cap1 (by linarith : 0 ≤ (m:ℝ)-b)).trans (by linarith))
  have dl := log_loss ta (show 0 < (n:ℝ)+1 by positivity) (by linarith)
  have dt := log_loss ta (show 0 < (t:ℝ)+1 by positivity) (by linarith)
  have dm := log_loss ta (show 0 < (m:ℝ)+1 by positivity) (by linarith)
  have du := log_loss ta (show 0 < (m:ℝ) by positivity) (by linarith)
  have pd := log_natCast_nonneg m
  have ca := Nat.choose_pos na.le
  have cg := Nat.choose_pos gt.le
  have cb := Nat.choose_pos bm.le
  have em : mass b n = (m:ℝ) * (n.choose a:ℝ) * (t.choose g:ℝ) / (m.choose b:ℝ) := by
    rw [tm]
    unfold t g m
    rw [h]
    rfl
  rw [em,← le_log_iff_exp_le (by positivity),← log_le_iff_le_exp (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  constructor <;> linarith


private theorem partial_bound {b : ℕ} {B : ℝ} (hb : 0 < b) (pos : 0 ≤ B)
    (bd : ∀ n, mass b n ≤ B) (N : ℕ) : ∑ n ∈ range N, term b n ≤ B := by
  let f (n : ℕ) := -(B/((n:ℝ)+b))
  calc
    _ ≤ ∑ n ∈ range N, (f (n+1)-f n) := by
      refine sum_le_sum fun n _ => ?_
      rw [term_mass hb]
      refine le_trans (div_le_div_of_nonneg_right (bd n) (by positivity)) (le_of_eq ?_)
      unfold f
      rw [Nat.cast_add_one,show (n:ℝ)+1+b = n+b+1 by ring]
      field_simp
      ring
    _ = f N - f 0 := sum_range_sub f _
    _ ≤ B := by
      unfold f
      rw [Nat.cast_zero,zero_add]
      have h : B / (b:ℝ) ≤ B := div_le_self pos (by exact_mod_cast hb)
      linarith [show 0 ≤ B/((N:ℝ)+b) by positivity]

theorem paperI_bounds {b : ℕ} (ha : 10^12 ≤ b/7) :
    let a := b/7
    exp (-(34/100:ℝ)*a) < paperI b ∧ paperI b < exp (-(32/100:ℝ)*a) := by
  let a := b/7
  have hb : 7 ≤ b := by omega
  have hp : 0 < b := by omega
  have ap : (10:ℝ)^12 ≤ a := by exact_mod_cast ha
  have bp : (b:ℝ) ≤ 7*a+6 := by exact_mod_cast (show b ≤ 7*a+6 by unfold a; omega)
  have lim := paperI_limit hb
  constructor
  · let n := 1226*a/1000
    have l : 12259*a ≤ 10000*n := by unfold n a; omega
    have u : 10000*n ≤ 12261*a := by unfold n a; omega
    have lower : term b n ≤ paperI b := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop (n+1)] with N hN
      apply single_le_sum _ (mem_range.mpr hN)
      intro i _
      unfold term
      dsimp only
      positivity
    apply lt_of_lt_of_le _ lower
    have upper : (10000:ℝ)*n ≤ 12261*a := by exact_mod_cast u
    have d := log_loss ap (show 0 < (n:ℝ)+b by positivity) (by linarith)
    have e := log_loss ap (show 0 < (n:ℝ)+b+1 by positivity) (by linarith)
    rw [term_mass hp, lt_div_iff₀ (by positivity)]
    apply lt_of_lt_of_le _ (near_peak ha rfl l u).1
    rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp]
    change -(34/100:ℝ)*a + (log (n+b:ℝ) + log (n+b+1:ℝ)) < -0.33*a
    linarith
  · have bd := mass_global ha rfl (exp_pos (-0.323*a)).le
      (fun _ l u => (near_peak ha rfl l u).2)
    apply lt_of_le_of_lt (le_of_tendsto lim (Eventually.of_forall
      (partial_bound hp (exp_pos _).le bd)))
    apply exp_lt_exp.mpr
    change -0.323*(a:ℝ) < -(32/100:ℝ)*a
    linarith

theorem size_bounds {b : ℕ} (h : 10^12 ≤ b/7) : SizeBounds b := by
  obtain ⟨l,u⟩ := paperI_bounds h
  exact ⟨l,u,paperQ_bound h⟩

theorem sizes_eventually : ∀ᶠ b in atTop, SizeBounds b :=
  (eventually_ge_atTop (7*10^12)).mono fun _ h => size_bounds (by omega)

/-- Theorem A, uniformly over the full left interval and all integers. -/
theorem eventual_separation :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℕ, x < b → ∀ m : ℤ,
      exp (-(99/100:ℝ)*b) < |(harmonicRat b:ℝ) - harmonicRat x - m| :=
  eventual_separation_of_forms (forms_of_bounds
    (local_eventually.mono fun b h => (local_iff b).mp h) sizes_eventually)

/-- Corollary B. No order condition on the extra denominator. -/
theorem singleton_finite : Solutions.Finite :=
  singleton_finite_of_sizes sizes_eventually

theorem singleton_finite_explicit :
    {t : ℕ × ℕ × ℕ | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
      harmonicRat t.2.1 - harmonicRat t.1 + 1 / (t.2.2:ℚ) = m}.Finite :=
  singleton_finite

end Erdos288.SingletonForm
end

section
namespace Erdos288.SingletonForm
open Filter

theorem harmonicRat_eq_harmonic (n : ℕ) : harmonicRat n = harmonic n := by
  simp [harmonicRat, harmonic, one_div]

/-- The full positive singleton statement in Mathlib notation. -/
theorem singleton_finite_harmonic :
    {t : ℕ × ℕ × ℕ | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
      harmonic t.2.1 - harmonic t.1 + 1 / (t.2.2:ℚ) = m}.Finite := by
  simpa only [harmonicRat_eq_harmonic] using singleton_finite_explicit

end Erdos288.SingletonForm
end

namespace Erdos288

private theorem interval_harmonic (a b : ℕ+) (hab : a ≤ b) :
    (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) = harmonic b.val - harmonic (a.val - 1) := by
  have ha := a.pos
  change a.val ≤ b.val at hab
  unfold harmonic
  rw [← Finset.sum_Ico_eq_sub _ (by omega : a.val - 1 ≤ b.val)]
  refine Finset.sum_bij (fun i _ => i.val - 1) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨l,u⟩ := Set.mem_Icc.mp (Set.mem_toFinset.mp hi)
    change a.val ≤ i.val at l
    change i.val ≤ b.val at u
    exact Finset.mem_Ico.mpr (by omega)
  · intro i _ j _ he
    have := i.pos
    have := j.pos
    apply PNat.eq
    omega
  · intro i hi
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hi
    refine ⟨⟨i+1, by omega⟩, Set.mem_toFinset.mpr (Set.mem_Icc.mpr ?_), rfl⟩
    change a.val ≤ i+1 ∧ i+1 ≤ b.val
    omega
  · intro i _
    rw [Nat.sub_add_cancel i.pos]

end Erdos288

theorem OMA.solution : type_of% @Erdos288.erdos_288.variants.i2_card_eq_1 := by
  let f : (ℕ+ × ℕ+) × ℕ+ → ℕ × ℕ × ℕ :=
    fun t => (t.1.1.val - 1, t.1.2.val, t.2.val)
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,g⟩ he
    simp only [f, Prod.mk.injEq] at he
    have h : a.val = d.val := by
      simpa only [Nat.sub_add_cancel a.pos, Nat.sub_add_cancel d.pos] using
        congrArg (fun k : ℕ => k + 1) he.1
    exact Prod.ext (Prod.ext (PNat.eq h) (PNat.eq he.2.1)) (PNat.eq he.2.2)
  refine Set.Finite.of_injOn (f := f) ?_ hf.injOn Erdos288.SingletonForm.singleton_finite_harmonic
  rintro ⟨⟨a,b⟩,c⟩ ⟨hab,n,hn⟩
  change a ≤ b at hab
  have := a.pos
  have h := (PNat.coe_le_coe a b).mpr hab
  refine ⟨show a.val - 1 < b.val by omega, c.pos, (n.val : ℤ), ?_⟩
  change (∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)) + (c⁻¹ : ℚ) = n.val at hn
  rw [Erdos288.interval_harmonic a b hab] at hn
  simpa only [f, one_div, Int.cast_natCast] using hn
