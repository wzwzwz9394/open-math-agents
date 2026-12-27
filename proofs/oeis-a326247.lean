import OMAStatements.S_oeis_a326247
import Mathlib
-- Credit: @ivillar

open Finset OMA.S_oeis_a326247
def F (b d : ℕ) := if b < d then b * (1 + d - b) else if d < b then d * (1 + b - d) else b * b
theorem s (n : ℕ) : a n = ∑ b ∈ range n, ∑ d ∈ range n, F b d := by
  rw [a, card_eq_sum_card_fiberwise (f := fun e => (e.1.2, e.2.2)) (t := range n ×ˢ range n), sum_product]
  · refine sum_congr rfl fun b hb => sum_congr rfl fun d hd => ?_
    rw [F]
    split_ifs
    · rw [← card_range b, ← card_range (1 + d - _), ← card_product]
      apply card_nbij' (fun e => (e.1.1, if e.2.1 = e.1.1 then 0 else e.2.1 - b + 1)) fun p => ((p.1, b), if p.2 = 0 then p.1 else b + p.2 - 1, d) <;> intro <;> simp <;> grind
    · rw [← card_range d, ← card_range (1 + b - _), ← card_product]
      apply card_nbij' (fun e => (e.2.1, if e.2.1 = e.1.1 then 0 else e.1.1 - d + 1)) fun p => ((if p.2 = 0 then p.1 else d + p.2 - 1, b), p.1, d) <;> intro <;> simp <;> grind
    · rw [← card_range b, ← card_product]
      apply card_nbij' (fun e => (e.1.1, e.2.1)) fun p => ((p.1, b), p.2, d) <;> intro <;> simp <;> grind
  · intro e
    simp
    grind
theorem u (n m : ℕ) : m ≤ n → 3 * ∑ b ∈ range m, (F b n + F n b : ℤ) = m * (m - 1) * (3 * n + 4 - 2 * m) := by
  induction m with
  | zero => simp
  | succ m =>
    intro h
    have ⟨c, _⟩ := Nat.exists_eq_add_of_lt h
    simp_all [sum_range_succ, F, show m + c + 1 = m + (c + 1) by ring]
    grind
theorem f (n : ℕ) : 12 * (a n : ℤ) = n * (12 - 19 * n + 6 * n ^ 2 + n ^ 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := u n n le_rfl
    simp [s, sum_range_succ, sum_add_distrib] at *
    grind [F]
theorem OMA.solution : type_of% @OMA.S_oeis_a326247.main := by
  refine ⟨f, fun n h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp
  grind [f m, f (m + 1), f (m + 2), f (m + 3), f (m + 4), f (m + 5)]
