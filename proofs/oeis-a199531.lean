import OMAStatements.S_oeis_a199531
import Mathlib

open OMA.S_oeis_a199531 Finset PowerSeries

def f (n s : ℤ) := if s = 0 then 4 * n ^ 2 else (2 * n + 1 - |s|) ^ 2 - if |s| ≤ n then 1 else 0

noncomputable abbrev P (n s : ℤ) := Icc (max (-n) (s - n)) (min n (s + n))

theorem A (n) : (a n : ℤ) = ∑ s ∈ Icc (-(2 * n : ℕ) : ℤ) (2 * n : ℕ), f n s := by
  classical
  trans ∑ s ∈ Icc (-(2 * n : ℕ) : ℤ) (2 * n : ℕ), (#{q ∈ P n s ×ˢ P n s | q ≠ (s, s) ∧ (s = 0 → q.1 ≠ 0 ∧ q.2 ≠ 0)} : ℤ)
  · rw [← Nat.cast_sum, ← card_sigma, a]
    congr 1
    apply card_nbij' (fun x => ⟨x 0 + x 1, x 0, -x 3⟩) (fun q => ![q.2.1, q.1 - q.2.1, q.2.2 - q.1, -q.2.2]) <;> intro <;> simp [Good, Fin.sum_univ_succ, Fin.forall_fin_succ, funext_iff] <;> grind
  apply sum_congr rfl
  intro s h
  have : #(P n s) = 2 * n + 1 - |s| := by
    simp at h ⊢
    grind
  by_cases k : s = 0
  · rw [show {q ∈ P n s ×ˢ P n s | q ≠ (s, s) ∧ (s = 0 → q.1 ≠ 0 ∧ q.2 ≠ 0)} = (P n s).erase 0 ×ˢ (P n s).erase 0 by ext; simp; grind]
    simp [k, f]
    grind
  · have l : s ∈ P n s ↔ |s| ≤ n := by
      simp at h ⊢
      grind
    simp only [k, f, false_imp_iff, and_true, filter_ne', card_erase_eq_ite, mem_product, and_self, l, card_product, ← this, if_false]
    have : 0 < #(P n s) := by simp at h; grind
    have := Nat.mul_pos this this
    grind

theorem K (n m : ℕ) : 6 * ∑ s ∈ range (m + 1), f n s = 24 * n ^ 2 + 2 * n * (2 * n + 1) * (4 * n + 1) - (2 * n - m) * (2 * n + 1 - m) * (4 * n + 1 - 2 * m) - 6 * min m n := by
  induction m with
  | zero => simp [f]; grind
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, f, Nat.abs_cast]
    grind

theorem B (n) : 3 * (a n : ℚ) = 16 * n ^ 3 + 24 * n ^ 2 - 4 * n := by
  have : 3 * (a n : ℤ) = 16 * n ^ 3 + 24 * n ^ 2 - 4 * n := by
    have := K n (2 * n)
    rw [A, sum_Icc_of_even_eq_range (fun _ => by simp [f])]
    simp [f] at this ⊢
    grind
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_oeis_a199531.main := by
  have h := B
  generalize a = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C] <;> grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  grind
