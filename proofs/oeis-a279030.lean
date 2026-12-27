import OMAStatements.S_oeis_a279030
import Mathlib

open OMA.S_oeis_a279030 PowerSeries Finset

theorem l {n} (h : ∀ x y, cell 129 n x y → 2∣x∧2∣y) x y : cell 129 (n+1) x y ↔ ¬(cell 129 n x y ∨ cell 129 n (x+1) y ∨ cell 129 n (x-1) y ∨ cell 129 n x (y+1) ∨ cell 129 n x (y-1)) := by
  rw [cell]; grind [Bool.toNat]

theorem s (n : ℕ) : ∀ x y : ℤ, x+n<0 → (cell 129 n x y ↔ ¬2∣n) := by
  induction n <;> simp [cell] <;> grind

theorem p : ∀ n, 2∣n → ∀ x y, cell 129 n x y → 2∣x∧2∣y
  | 0 | 1 => by simp [cell]
  | n+2 => fun _ x y => by
    have h := p n (by grind)
    have := l h
    rw [cell]; grind [Bool.toNat]

theorem r : ∀ n:ℕ, 2∣n → ∀ x:ℤ, cell 129 n x 0 ∨ x+n<0 ∨ 0<x ∨ ¬2∣x
  | 0 | 1 => by grind [cell]
  | n+2 => fun _ x => by
    have d : 2∣n := by grind
    rw [cell]; grind [s n, p n, l (p n d), r n]

theorem OMA.solution : type_of% @OMA.S_oeis_a279030.main := by
  have t (n:ℕ) : (a n : ℚ) = if 2∣n then (2^(n+2)-1)/3 else 0 := by
    have : a n = ∑ k∈range (n+1), if 2∣n∧2∣k then 2^k else 0 := by
      rw [a, ← sum_flip]
      apply sum_congr rfl
      by_cases d : 2∣n-1
      · cases n <;> grind [p, r, l (p _ d)]
      grind [p n, r n]
    have g m : ∑ k∈range m, (if 2∣k then (2:ℚ)^k else 0) = (2^m*(if 2∣m then 1 else 2)-1)/3 := by
      induction m <;> simp [sum_range_succ] <;> grind
    split_ifs <;> simp [*]; grind
  and_intros
  on_goal 3 => ext n; revert n
  all_goals rintro (_|_|_|_|n) <;> simp [t, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind [Even.neg_one_pow, Odd.neg_one_pow]
