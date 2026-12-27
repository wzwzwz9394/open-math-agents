import OMAStatements.S_oeis_a200431
import Mathlib
-- Source: https://oeis.org/A200431
-- Credit: @ali-hamdan-007

open OMA.S_oeis_a200431 Finset PowerSeries

def p (n s : ℤ) := 2 * n - |s| + if n < |s| then 1 else 0

theorem A (n) : a n = ∑ s ∈ (Icc (-(2 * n : ℕ) : ℤ) (2 * n : ℕ)).erase 0, (p n s * p n s - p n s) := by
  trans ∑ s ∈ (Icc (-(2 * n : ℕ) : ℤ) (2 * n : ℕ)).erase 0, (#((Icc (max (-n : ℤ) (s - n)) (min n (s + n))).erase 0).offDiag : ℤ)
  · rw [← Nat.cast_sum, ← card_sigma, a, quadruples]
    congr 1
    apply card_nbij' (fun p => ⟨p.1 + p.2.1, p.1, -p.2.2.2⟩) (fun q => (q.2.1, q.1 - q.2.1, q.2.2 - q.1, -q.2.2)) <;> intro <;> simp <;> grind
  apply sum_congr rfl
  intro s h
  have : #((Icc (max (-n : ℤ) (s - n)) (min n (s + n))).erase 0) = p n s := by
    simp [card_erase_eq_ite, p] at h ⊢
    grind
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, this]

theorem K (n m : ℕ) : 3 * ∑ s ∈ range (m + 1), (p n s * p n s - p n s) = (2 * n + 1) * (2 * n) * (2 * n - 1) - if m ≤ n then (2 * n - m) * (2 * n - m - 1) * (2 * n - m - 2 : ℤ) else (2 * n - m + 1) * (2 * n - m) * (2 * n - m - 1) - 3 * n * (n - 1) := by
  induction m with
  | zero => simp [p]; grind
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, p]
    grind

theorem B (n) : 3 * a n = 16 * n ^ 3 - 18 * n ^ 2 + 2 * n := by
  have := K n (2 * n)
  rw [A, sum_erase_eq_sub (by simp), sum_Icc_of_even_eq_range (fun _ => by simp [p])]
  simp [p] at this ⊢
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a200431.main := by
  have h := B
  generalize a = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  grind
