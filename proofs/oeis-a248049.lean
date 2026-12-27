import OMAStatements.S_oeis_a248049
import Mathlib

open OMA.S_oeis_a248049 Filter Topology Real

-- With b = 1/c, f n = log (term (n + 11)) * b ^ n satisfies a linear recurrence with a tiny positive error. Its
-- differences contract geometrically (`C`), so f converges; W is nearly constant along f, and logarithms of four
-- terms (`B`) locate the limit.
theorem R (n : ℕ) : term (n + 4) = (term (n + 1) + term (n + 2)) * (term (n + 2) + term (n + 3)) / term n := by
  simp [term, frame]

theorem G (n : ℕ) : 0 < term (n + 11) ∧ term (n + 11) ≤ term (n + 12) ∧ 1e5 * term (n + 12) ≤ term (n + 13) ∧ 1e5 * term (n + 13) ≤ term (n + 14) := by
  induction n with
  | zero => norm_num [term, frame]
  | succ n i =>
    obtain ⟨a, b, c, d⟩ := i
    refine ⟨by linarith, by linarith, d, ?_⟩
    rw [R (n + 11), le_div_iff₀ a]
    nlinarith

theorem U (x y : ℝ) (h : 0 < x) (g : 0 < y) : log x ≤ log y + x / y - 1 := by
  linarith [log_div h.ne' g.ne', log_le_sub_one_of_pos (div_pos h g)]

theorem N (x p q : ℝ) (a b : ℕ) (_ : 0 < x) (_ : 0 < p) (_ : 0 < q) : a * log p + b * log q + 1 - p ^ a * q ^ b / x ≤ log x ∧ log x ≤ a * log p + b * log q + x / (p ^ a * q ^ b) - 1 := by
  have h : log (p ^ a * q ^ b) = a * log p + b * log q := by rw [log_mul, log_pow, log_pow] <;> positivity
  have : 0 < p ^ a * q ^ b := by positivity
  constructor <;> linarith [U x (p ^ a * q ^ b) ‹_› this, U (p ^ a * q ^ b) x this ‹_›]

theorem B : |log (term 11) - 23.98619| ≤ 1e-5 ∧ |log (term 12) - 33.02205| ≤ 1e-5 ∧ |log (term 13) - 44.88259| ≤ 1e-5 ∧ |log (term 14) - 60.59175| ≤ 1e-5 := by
  have := N (term 11) 2 5 23 5
  have := N (term 12) 2 5 43 2
  have := N (term 13) 2 3 60 3
  have := N (term 14) 2 3 5 52
  norm_num [term, frame, abs_le] at *
  and_intros <;> linarith [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

theorem C (b g x y z t P : ℝ) (_ : 0.754 < b) (_ : b < 0.755) (_ : 0.324 < g ∧ g < 0.325) (_ : |x| ≤ P ∧ |y| ≤ P * 0.98 ∧ |z| ≤ P * 0.98 ^ 2) (_ : 0 ≤ t - (b - 1) * z - g * (x + y) ∧ t - (b - 1) * z - g * (x + y) ≤ P / 100) :
    |t| ≤ P * 0.98 ^ 3 := by
  simp only [abs_le] at *
  constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a248049.main := by
  intro c h k
  obtain ⟨b, rfl⟩ : ∃ b, c = b⁻¹ := ⟨c⁻¹, by simp⟩
  have b0 := inv_pos.1 (one_pos.trans h)
  field_simp at k
  have ⟨h, g⟩ : 0.7548776 < b ∧ b < 0.7548777 := by constructor <;> by_contra! H <;> nlinarith [mul_nonneg (sub_nonneg.2 H) (sq_nonneg b)]
  have J : b ^ 4 = b ^ 2 + b - 1 := by grind
  let f n := log (term (n + 11)) * b ^ n
  let d n := f (n + 1) - f n
  have e n : 0 ≤ d (n + 3) - (b - 1) * d (n + 2) - b ^ 4 * (d n + d (n + 1)) ∧ d (n + 3) - (b - 1) * d (n + 2) - b ^ 4 * (d n + d (n + 1)) ≤ 2e-5 * b ^ (n + 4) := by
    obtain ⟨x, _, y, z⟩ := G n
    have L x y (_ : 0 < x) (_ : 1e5 * x ≤ y) : log y ≤ log (x + y) ∧ log (x + y) ≤ log y + 1e-5 := by
      have h : 0 < y := by linarith
      have : (x + y) / y ≤ 1 + 1e-5 := by
        rw [div_le_iff₀] <;> linarith
      exact ⟨by gcongr; linarith, by linarith [U (x + y) y (by linarith) h]⟩
    have p := L _ _ (by linarith) y
    have q := L _ _ (by linarith) z
    simp only [d, f, R (n + 11), add_assoc, Nat.reduceAdd] at *
    rw [log_div, log_mul]
    · constructor
      · linear_combination b ^ (n + 4) * (p.1 + q.1) + b ^ (n + 2) * log (term (n + 13)) * J
      · linear_combination b ^ (n + 4) * (p.2 + q.2) - b ^ (n + 2) * log (term (n + 13)) * J
    all_goals nlinarith
  obtain ⟨R, l, j⟩ : ∃ R ≥ 1, |d 0| ≤ R ∧ |d 1| ≤ R * 0.98 ∧ |d 2| ≤ R * 0.98 ^ 2 := ⟨|d 0| + 2 * |d 1| + 2 * |d 2| + 1, by grind⟩
  have q n : |d n| ≤ R * 0.98 ^ n ∧ |d (n + 1)| ≤ R * 0.98 ^ (n + 1) ∧ |d (n + 2)| ≤ R * 0.98 ^ (n + 2) := by
    induction n with
    | zero => simpa using j
    | succ n i =>
      refine ⟨i.2.1, i.2.2, ?_⟩
      have : b ^ n * b ^ 4 ≤ R * 0.98 ^ n * 1 := by
        gcongr
        · exact .trans (by gcongr; linarith) (le_mul_of_one_le_left (by positivity) l)
        · nlinarith
      have := e n
      exact (C b (b ^ 4) _ _ _ _ (R * 0.98 ^ n) (by linarith) (by linarith) (by rw [J]; constructor <;> nlinarith) (by simpa [pow_add, mul_assoc] using i) ⟨this.1, by linarith [pow_add b n 4]⟩).trans_eq (by ring)
  obtain ⟨K, t⟩ := cauchySeq_tendsto_of_complete (u := f) (cauchySeq_of_le_geometric 0.98 R (by norm_num) fun n => by rw [dist_comm]; exact (q n).1)
  have s i := t.comp (tendsto_add_atTop_nat i)
  have u := (s 3).add (((s 2).const_mul (1 - b)).sub (((s 1).add (s 0)).const_mul (b ^ 4)))
  rw [show K + ((1 - b) * K - b ^ 4 * (K + K)) = K * (4 - 3 * b - 2 * b ^ 2) by rw [J]; ring] at u
  let W n := f (n + 3) + ((1 - b) * f (n + 2) - b ^ 4 * (f (n + 1) + f n))
  have v n : W 0 ≤ W n ∧ W n ≤ W 0 + 3e-5 * (1 - b ^ n) := by
    induction n with
    | zero => simp
    | succ n i =>
      have m := mul_nonneg (pow_pos b0 n).le (by nlinarith : 0 ≤ 3 * (1 - b) - 2 * b ^ 4)
      have := e n
      simp only [d, W] at *
      exact ⟨by linarith, by linear_combination i.2 + this.2 + 1e-5 * m⟩
  have v1 := ge_of_tendsto' u fun n => (v n).1
  have v2 := le_of_tendsto' u fun n => (v n).2.trans (by linarith [pow_pos b0 n] : _ ≤ W 0 + 3e-5)
  have z : W 0 = log (term 14) * (1 - b ^ 2) + log (term 13) * (2 * b ^ 2 - 1) - log (term 12) * (1 - b) - log (term 11) * (b ^ 2 + b - 1) := by
    simp [W, f]
    linear_combination (log (term 13) + log (term 12) - log (term 14)) * k - (b * log (term 12) + log (term 11)) * J
  have w : b ^ 11 * (5 * b ^ 2 + 7 * b + 5) = 4 - 3 * b - 2 * b ^ 2 := by grind
  have ⟨x0, x1, x2, x3⟩ := B
  rw [abs_le] at *
  have c1 : 0.5698401 < b ^ 2 := by nlinarith
  have c2 : b ^ 2 < 0.5698404 := by nlinarith
  rw [z] at v1 v2
  refine ⟨K * b ^ 11, (tendsto_add_atTop_iff_nat 11).1 ?_, ?_, ?_⟩
  · convert t.mul_const (b ^ 11) using 2
    simp [f]
    ring
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 5 * b ^ 2 + 7 * b + 5)
    rw [mul_assoc, w]
    nlinarith only [v1, c1, c2, h, g, x0.2, x1.2, x2.1, x3.1]
  · refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 5 * b ^ 2 + 7 * b + 5)
    rw [mul_assoc, w]
    nlinarith only [v2, c1, c2, h, g, x0.1, x1.1, x2.2, x3.2]
