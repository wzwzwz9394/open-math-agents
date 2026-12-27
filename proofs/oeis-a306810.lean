import OMAStatements.S_oeis_a306810
import Mathlib
open Finset OMA.S_oeis_a306810

def A (j n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (-1) ^ (n + k) * (n.choose k : ℤ) * b (k + j)

lemma pas (j n : ℕ) : A (j + 1) n = A j (n + 1) + A j n := by
  have e : ∀ k, (-1 : ℤ) ^ (n + 1 + (k + 1)) = (-1) ^ (n + k) := fun k => by
    rw [show n + 1 + (k + 1) = n + k + 2 by ring, pow_add]; norm_num
  have e2 : ∀ x, x + 1 + j = x + (j + 1) := fun x => by omega
  have h : ∑ x ∈ range (n + 1), (-1 : ℤ) ^ (n + 1 + (x + 1)) * (n.choose x.succ : ℤ) * b (x + 1 + j) +
      (-1) ^ (n + 1 + 0) * (n.choose 0 : ℤ) * b (0 + j) =
      -∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * b (k + j) := by
    rw [sum_range_succ, sum_range_succ' (fun k => (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * b (k + j))]
    simp [pow_succ, pow_add]
    ring
  simp only [A]
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib, e, e2] at h ⊢
  simp only [Nat.choose_zero_right, Nat.cast_one] at h ⊢
  linear_combination -h

lemma key (n : ℕ) : A 6 n - 2 * A 3 n + A 0 n = (-1) ^ n := by
  have bd : ∀ k, (b (k + 6) : ℤ) - 2 * b (k + 3) + b (k + 0) = if k = 0 then 1 else 0 := by
    rintro (_ | j)
    · simp [b]
    · simp only [b, Nat.add_one_ne_zero, if_false]
      split_ifs <;> omega
  simp only [A, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (sum_congr rfl fun k _ => (?_ : _ = (-1 : ℤ) ^ (n + k) * n.choose k * ite (k = 0) 1 0)).trans ?_
  · linear_combination ((-1 : ℤ) ^ (n + k) * n.choose k) * bd k
  · simp [mul_ite]

theorem OMA.solution : type_of% @OMA.S_oeis_a306810.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h0 := key m
  have h1 := key (m + 1)
  have ha : ∀ n, a n = A 0 n := fun _ => rfl
  simp only [pas, ha, Nat.reduceSubDiff, pow_succ] at *
  ring_nf at *
  linear_combination h1 + h0
