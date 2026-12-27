import OMAStatements.S_mo_103668
import Mathlib

open Finset Real OMA.S_mo_103668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103668.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (100 * |C| + 4) (by norm_num : (1 : ℝ) < 2)
  set M : ℝ := 2 ^ m
  have hM : 4 ≤ M := by linarith [abs_nonneg C]
  have hMp : 0 < M := by linarith
  set e := M⁻¹
  have hMe : M * e = 1 := mul_inv_cancel₀ hMp.ne'
  have he0 : 0 < e := inv_pos.2 hMp
  have he4 : e ≤ 1 / 4 := by nlinarith only [hM, hMe, he0]
  have hCe : 100 * |C| * e < 1 := by nlinarith [mul_lt_mul_of_pos_right hm he0]
  set N := M ^ 4
  have hcard : (Fintype.card (Fin (4 * m) → ZMod 2) : ℝ) = N := by
    simp [ZMod.card, N, M, ← pow_mul, mul_comm]
  have hNe : N * e ^ 4 = 1 := by rw [show N = M ^ 4 from rfl, ← mul_pow, hMe, one_pow]
  have hN4 : 4 ≤ N := by nlinarith [sq_nonneg M, sq_nonneg (M ^ 2 - 4)]
  have S (u v : ℝ) (g : ℝ → ℝ) :
      ∑ x : Fin (4 * m) → ZMod 2, g (if x = 0 then u else v) = g u + (N - 1) * g v := by
    rw [← add_sum_erase _ _ (mem_univ 0), if_pos rfl,
      sum_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx)],
      sum_const, card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨0⟩), hcard]
    simp
  set b := e ^ 3
  set t := (N - 1) * b ^ 2
  have ht : t = e ^ 2 - e ^ 6 := by
    change (N - 1) * (e ^ 3) ^ 2 = e ^ 2 - e ^ 6
    linear_combination e ^ 2 * hNe
  have he2 : e ^ 2 ≤ 1 / 16 := by nlinarith only [he0, he4]
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith only [he0, he2, pow_pos he0 2, pow_pos he0 4]
  have ht1 : t ≤ e ^ 2 := by rw [ht]; nlinarith only [pow_pos he0 6]
  set a := √(1 - t)
  have ha2 : a ^ 2 = 1 - t := sq_sqrt (by linarith only [ht1, he2])
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha1 : a ≤ 1 := by nlinarith only [ha2, ha0, ht0]
  let f : (Fin (4 * m) → ZMod 2) → ℝ := fun x => if x = 0 then a else b
  have hsum : ∑ x, f x ^ 2 = 1 := by rw [S a b (· ^ 2), ha2]; ring
  have hL : 1 ≤ log M := by
    linarith [log_exp 1, log_lt_log (exp_pos 1) (exp_one_lt_d9.trans_le (by linarith : (2.7182818286 : ℝ) ≤ M))]
  have hHf : entropy f = -(a ^ 2 * log (a ^ 2)) + t * (6 * log M) := by
    rw [entropy, S a b fun u => u ^ 2 * log (u ^ 2),
      show log (b ^ 2) = -(6 * log M) by simp [b, e, log_pow, log_inv]; ring]
    ring
  have hfa : 0 ≤ -(a ^ 2 * log (a ^ 2)) ∧ -(a ^ 2 * log (a ^ 2)) ≤ t := by
    refine ⟨by nlinarith [log_nonpos (sq_nonneg a) (by nlinarith)], ?_⟩
    rcases eq_or_lt_of_le (sq_nonneg a) with h0 | h0
    · simp [← h0, ht0]
    · have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h0) h0.le
      rw [mul_sub, mul_inv_cancel₀ h0.ne'] at this; linarith
  have hsf : ∑ x, f x = a + (N - 1) * b := S a b id
  set c := 2 * a * b + (N - 2) * b ^ 2
  have hcv : ∀ x, conv f x = if x = 0 then 1 else c := fun x => by
    by_cases hx : x = 0
    · simp [hx, conv, ← sq, hsum]
    · rw [if_neg hx, conv,
        show ∑ y, f y * f (x + y) =
          ∑ y, (b * f (x + y) + if y = 0 then (a - b) * f (x + y) else 0) from
          sum_congr rfl fun y _ => by (by_cases hy : y = 0 <;> simp [f, hy, hx]); ring,
        sum_add_distrib, ← mul_sum,
        show ∑ i, f (x + i) = ∑ i, f i from Equiv.sum_comp (Equiv.addLeft x) f]
      simp [hsf, f, hx, c]; ring
  have hNb : N * b ^ 2 = e ^ 2 := by
    change N * (e ^ 3) ^ 2 = e ^ 2; linear_combination e ^ 2 * hNe
  have hc1 : e ^ 2 / 2 ≤ c := by
    change e ^ 2 / 2 ≤ 2 * a * b + (N - 2) * b ^ 2
    nlinarith [mul_nonneg ha0 (pow_pos he0 3).le, pow_pos he0 6]
  have hc2 : c ≤ 2 * e ^ 2 := by
    change 2 * a * b + (N - 2) * b ^ 2 ≤ 2 * e ^ 2
    nlinarith [pow_pos he0 3, pow_pos he0 6]
  set W := (N - 1) * c ^ 2
  have hW1 : 1 / 8 ≤ W := by
    have h1 : e ^ 4 / 4 ≤ c ^ 2 := by nlinarith only [hc1, pow_pos he0 2]
    have h2 : (N - 1) * (e ^ 4 / 4) ≤ W := mul_le_mul_of_nonneg_left h1 (by linarith only [hN4])
    have h3 : e ^ 4 ≤ 1 / 256 := by nlinarith only [he2, pow_pos he0 2]
    linarith only [h2, h3, hNe]
  have hW2 : W ≤ 4 := by
    have h1 : c ^ 2 ≤ 4 * e ^ 4 := by nlinarith only [hc1, hc2, pow_pos he0 2]
    have h2 : W ≤ (N - 1) * (4 * e ^ 4) := mul_le_mul_of_nonneg_left h1 (by linarith only [hN4])
    linarith only [h2, hNe, pow_pos he0 4]
  set Z := 1 + W
  have hZp : 0 < Z := by linarith
  have hZ : l2norm (conv f) = √Z := by
    rw [l2norm]; congr 1
    simp_rw [hcv]
    rw [S 1 c (· ^ 2)]; ring
  have hHq : 3 / 40 * log M ≤ entropy fun x => conv f x / l2norm (conv f) := by
    rw [entropy]; simp_rw [hcv, hZ]
    rw [S 1 c fun u => (u / √Z) ^ 2 * log ((u / √Z) ^ 2)]
    simp only [div_pow, sq_sqrt hZp.le, one_pow]
    have hq1 : 0 ≤ -(1 / Z * log (1 / Z)) := by
      have := log_nonpos (by positivity : 0 ≤ 1 / Z) (by rw [div_le_one hZp]; linarith only [hW1])
      nlinarith only [this, div_nonneg zero_le_one hZp.le]
    have hlc : log (c ^ 2 / Z) ≤ -(3 * log M) := by
      have h1 : c ^ 2 / Z ≤ e ^ 3 := by
        rw [div_le_iff₀ hZp]
        have hc2s : c ^ 2 ≤ 4 * e ^ 4 := by nlinarith only [hc1, hc2, pow_pos he0 2]
        have h4e : 4 * e ^ 4 ≤ e ^ 3 := by nlinarith only [he4, pow_pos he0 3]
        nlinarith only [hc2s, h4e, hW1, pow_pos he0 3]
      calc log (c ^ 2 / Z) ≤ log (e ^ 3) :=
            log_le_log (div_pos (pow_pos (by linarith only [hc1, pow_pos he0 2]) 2) hZp) h1
        _ = -(3 * log M) := by simp [e, log_pow, log_inv]
    have hWZ : 1 / 40 ≤ W / Z := by rw [le_div_iff₀ hZp]; linarith only [hW1, hW2]
    have : (N - 1) * (c ^ 2 / Z * log (c ^ 2 / Z)) = W / Z * log (c ^ 2 / Z) := by
      change (N - 1) * _ = (N - 1) * c ^ 2 / Z * _; ring
    rw [neg_add, this]
    have hpos : 0 ≤ -log (c ^ 2 / Z) := by linarith only [hlc, hL]
    nlinarith only [hq1, hL, hlc, mul_le_mul_of_nonneg_right hWZ hpos]
  have hkey := hC (4 * m) f hsum
  have hHf0 : 0 ≤ entropy f := by nlinarith only [hHf, hfa.1, ht0, hL]
  have hHf1 : entropy f ≤ 7 * e ^ 2 * log M := by nlinarith only [hHf, hfa.2, ht1, hL]
  have h1 : C * entropy f ≤ |C| * (7 * e ^ 2 * log M) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hHf0).trans (mul_le_mul_of_nonneg_left hHf1 (abs_nonneg C))
  have h2 : |C| * (7 * e ^ 2) < 3 / 40 := by nlinarith only [hCe, he4, he0, abs_nonneg C]
  have h3 : |C| * (7 * e ^ 2 * log M) < 3 / 40 * log M := by
    have := mul_lt_mul_of_pos_right h2 (by linarith only [hL] : 0 < log M)
    linarith only [this]
  linarith only [hHq, hkey, h1, h3]
