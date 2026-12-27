import OMAStatements.S_oeis_a200166
import Mathlib
-- Source: https://oeis.org/A200166
-- Credit: @ali-hamdan-007

open OMA.S_oeis_a200166 Finset

def f (n b : ℤ) := (2 * n - 1) ^ 2 - 4 * n + 1 + 3 * |b| + if 2 * |b| ≤ n then 4 else 0

noncomputable abbrev E (n b) := (alphabet n).erase b

theorem T {n b s} (h : b ∈ alphabet n) (k : s = 2 * b ∨ s = -b) : (#{x ∈ E n b | s - x ∈ E n b} : ℤ) = 2 * n - |s| - (if s = -b then 1 else 0) - if 2 * |b| ≤ n then 2 else 0 := by
  rw [show {x ∈ E n b | s - x ∈ E n b} = ((((Icc (max (-n : ℤ) (s - n)) (min n (s + n))).erase 0).erase s).erase b).erase (s - b) by ext; simp [alphabet]; grind]
  simp [card_erase_eq_ite, alphabet] at h ⊢
  grind

theorem A (n) : (a n : ℤ) = ∑ b ∈ alphabet n, f n b := by
  trans ∑ b ∈ alphabet n, ∑ x ∈ E n b, (#(((E n b).erase (2 * b - x)).erase (-b - x)) : ℤ)
  · simp only [← Nat.cast_sum, ← card_sigma, a]
    congr 1
    apply card_nbij' (fun p => ⟨p.2.1, p.1, p.2.2⟩) (fun q => (q.2.1, q.1, q.2.2)) <;> intro <;> simp [goodSet, baseSet] <;> grind
  apply sum_congr rfl
  intro b h
  have : #(alphabet n) = 2 * n := by simp [alphabet]; lia
  have m (x) : x ∈ alphabet n ↔ x ≠ 0 ∧ -n ≤ x ∧ x ≤ n := by simp [alphabet]
  trans ∑ x ∈ E n b, (2 * n - 1 - (if 2 * b - x ∈ E n b then 1 else 0) - if -b - x ∈ E n b then 1 else 0 : ℤ)
  · apply sum_congr rfl
    intro x g
    simp [card_erase_eq_ite, this, h] at g ⊢
    grind
  · rw [sum_sub_distrib, sum_sub_distrib, sum_boole, sum_boole, T h (.inl rfl), T h (.inr rfl)]
    simp [card_erase_of_mem h, this, f]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a200166.main := by
  have h (n : ℕ) : (a n : ℤ) = 8 * n ^ 3 - 13 * n ^ 2 + 7 * n + 8 * (n / 2) := by
    have k (m : ℕ) : 2 * ∑ b ∈ range (m + 1), f n b = 2 * (m + 1) * ((2 * n - 1) ^ 2 - 4 * n + 1) + 3 * m * (m + 1) + 8 * min m (n / 2) + 8 := by
      induction m with
      | zero => simp [f]; grind
      | succ m ih =>
        rw [sum_range_succ, mul_add, ih, f]
        grind
    have := k n
    rw [A, alphabet, sum_erase_eq_sub (by simp), sum_Icc_of_even_eq_range (fun _ => by simp [f])]
    simp [f] at this ⊢
    grind
  have s (j) : seriesCoeff j = if 0 ≤ j then 8 * j ^ 3 - 13 * j ^ 2 + 7 * j + 8 * (j / 2) else 0 := by
    simp [seriesCoeff, h]
    grind
  refine ⟨?_, by grind, by grind⟩
  rintro (_ | _ | _ | _ | _ | n) <;> simp [s, numeratorCoeff]
  clear h s
  grind
