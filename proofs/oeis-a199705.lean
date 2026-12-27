import OMAStatements.S_oeis_a199705
import Mathlib

open OMA.S_oeis_a199705 Finset PowerSeries

def f (n b : ℤ) := 2 * n + 1 - |b| - (if 2 * |b| ≤ n then 2 else 0) + if b = 0 then 1 else 0

theorem A (n) : (a n : ℤ) = ∑ b ∈ Icc (-n : ℤ) n, f n b := by
  trans ∑ b ∈ Icc (-n : ℤ) n, #(((Icc (max (-n : ℤ) (-n - b)) (min n (n - b))).erase b).erase (-2 * b))
  · rw [← Nat.cast_sum, ← card_sigma, a]
    congr 1
    apply card_nbij' (fun p => ⟨p.2.1, p.1⟩) (fun q => (q.2, q.1, -q.1 - q.2)) <;> intro <;> simp <;> grind
  apply sum_congr rfl
  intro b h
  simp [card_erase_eq_ite, f] at h ⊢
  grind

theorem K (n m : ℕ) : 2 * ∑ b ∈ range (m + 1), f n b = 2 * (2 * n + 1) * (m + 1) - m * (m + 1) - 4 * min m (n / 2) - 2 := by
  induction m with
  | zero => simp [f]; lia
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, f]
    grind

theorem B (n) : (a n : ℤ) = 3 * n ^ 2 + 3 * n - 4 * (n / 2 : ℕ) := by
  have := K n n
  rw [A, sum_Icc_of_even_eq_range (fun _ => by simp [f])]
  simp [f] at this ⊢
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a199705.main := by
  have h := B
  have g (n) : (a n : ℚ) = 3 * n ^ 2 + 3 * n - 4 * (n / 2 : ℕ) := by exact_mod_cast h n
  have k (n) : (n + 4) / 2 = n / 2 + 2 ∧ (n + 3) / 2 = (n + 1) / 2 + 1 := by lia
  generalize a = f at h g ⊢
  refine ⟨(eq_mul_inv_iff_mul_eq ?_).2 ?_, by grind, by grind⟩
  · simp
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, g, k] <;> ring
