import OMAStatements.S_oeis_a285353
import Mathlib

open OMA.S_oeis_a285353
open List hiding iter

-- `b m = 1` exactly when letters 2m+1, 2m+2 of the fixed point are 0 0; `b` is 3-automatic with exactly one 1 in each
-- block {3t, 3t+1, 3t+2}, at 3t or 3t+1, and `A285351 m = 0 ↔ b m = 1`. That is the conjecture.
def b (n : ℕ) : ℕ := if n < 1 ∨ n % 3 = 2 then 0 else if n % 3 = 0 then b (n / 3) else 1 - b (n / 3)

def W (i : ℕ) := if i % 2 = 0 then 1 - b (i / 2) else b (i / 2 + 1)

abbrev q (i : ℕ) := 1 ≤ i ∧ A285345 i = 0

theorem h (n : ℕ) : (b n = 0 ∨ b n = 1 ∧ 0 < n) ∧ b (3 * n) = b n ∧ b (3 * n + 1) = 1 - b n ∧ b (3 * n + 2) = 0 := ⟨by fun_induction b n <;> omega, by
  and_intros <;> rw [b] <;> simp [Nat.mul_add_div]
  grind [b]⟩

theorem e (n : ℕ) : (map W (range (2 * n))).flatMap sigma = map W (range (2 * (3 * n + b n))) := by
  induction n with
  | zero => simp [b]
  | succ n i =>
    obtain ⟨j | j, _⟩ := h n <;> obtain ⟨k | k, _⟩ := h (n + 1) <;> simp_all [mul_add, range_succ, sigma, W, Nat.mul_add_div]

theorem f (k : ℕ) : ∃ n > k, b n = 0 ∧ iter (k + 1) = map W (range (2 * n)) := by
  induction k with
  | zero => exact ⟨2, by simp [iter, sigma, range_succ, W, b]⟩
  | succ k i =>
    obtain ⟨n, a, c, i⟩ := i
    refine ⟨3 * n, by omega, by grind [h n], ?_⟩
    rw [iter, Function.iterate_succ_apply', ← iter, i, e, c]
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a285353.main := by
  have g i : A285345 (i + 1) = W i := by
    obtain ⟨n, a, c, e⟩ := f i
    grind [A285345]
  have c m : Nat.count q (2 * m + 1) = m - b m := by
    induction m <;> simp_all [mul_add, Nat.count_succ, q, W, Nat.mul_add_div]
    grind [h ‹ℕ›, h (‹ℕ› + 1)]
  have p i : (1 ≤ i ∧ A285351 i = 0) = (b i = 1) := by
    have x := @Nat.nth_count q _ (2 * i + 1)
    have y := @Nat.nth_mem_of_ne_zero q (i - 1)
    simp [c, A285351, A285346] at *
    grind [h i, W]
  have t n : Nat.count (b · = 1) (3 * n) = n := by
    induction n <;> simp_all [mul_add, Nat.count_succ]
    grind [h ‹ℕ›]
  intro n _
  have q x := @Nat.nth_count (b · = 1) _ (3 * (n - 1) + x)
  have := q 0
  have := q 1
  have := h (n - 1)
  simp [a, p, t, Nat.count_succ] at *
  grind
