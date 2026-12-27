import OMAStatements.S_oeis_a267475
import Mathlib

open OMA.S_oeis_a267475 Fin Finset PowerSeries Matrix

variable {n : ℕ}

theorem G {r} (v w : Fin (n + 1)) (y : Fin r → Fin (n + 1)) : good (vecCons v (vecCons w y)) ↔ if w = v then ∀ j, y j ≤ v else good (vecCons w y) := by
  simp [good, forall_fin_succ (n := r + 1), forall_fin_succ (n := r), one_lt_succ_succ]
  grind

def D (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, v => ∑ w ∈ range (n + 1), if w = v then (v + 1) ^ r else D n r w

theorem N {m} (f : (Fin (m + 1) → Fin (n + 1)) → ℕ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem P : ∀ r (v : Fin (n + 1)), ∑ y : Fin r → Fin (n + 1), (if good (vecCons v y) then 1 else 0) = D n r v
  | 0, v => by simp [D, good]
  | r + 1, v => by
    rw [N, D, sum_range]
    congr with w
    have : ({x | ∀ j, x j ≤ v} : Finset (Fin r → Fin (n + 1))) = Fintype.piFinset fun _ => Iic v := by ext; simp
    simp only [G, ← P r]
    split_ifs <;> simp_all [Fin.ext_iff]

theorem T (r) : (∑ v ∈ range (n + 1), D n (r + 1) v : ℚ) = n * ∑ v ∈ range (n + 1), (D n r v : ℚ) + ∑ v ∈ range (n + 1), (v + 1 : ℚ) ^ r := by
  have (v) (h : v ∈ range (n + 1)) : (D n (r + 1) v : ℚ) = ∑ w ∈ range (n + 1), (D n r w : ℚ) - D n r v + (v + 1) ^ r := by
    rw [D, ← add_sum_erase _ _ h, ← add_sum_erase _ _ h]
    simp
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    simp +contextual
  rw [sum_congr rfl this]
  simp [sum_add_distrib]
  ring

theorem S : ∀ n : ℕ, ∑ v ∈ range (n + 1), (v + 1 : ℚ) = (n ^ 2 + 3 * n + 2) / 2 ∧ ∑ v ∈ range (n + 1), (v + 1 : ℚ) ^ 2 = (2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6) / 6 ∧ ∑ v ∈ range (n + 1), (v + 1 : ℚ) ^ 3 = (n ^ 4 + 6 * n ^ 3 + 13 * n ^ 2 + 12 * n + 4) / 4 ∧ ∑ v ∈ range (n + 1), (v + 1 : ℚ) ^ 4 = (6 * n ^ 5 + 45 * n ^ 4 + 130 * n ^ 3 + 180 * n ^ 2 + 119 * n + 30) / 30 ∧ ∑ v ∈ range (n + 1), (v + 1 : ℚ) ^ 5 = (2 * n ^ 6 + 18 * n ^ 5 + 65 * n ^ 4 + 120 * n ^ 3 + 119 * n ^ 2 + 60 * n + 12) / 12
  | 0 => by norm_num
  | n + 1 => by
    simp [sum_range_succ _ (n + 1), S n]
    grind

theorem B (n) : (a n : ℚ) = (60 * n ^ 7 + 207 * n ^ 6 + 510 * n ^ 5 + 970 * n ^ 4 + 1200 * n ^ 3 + 893 * n ^ 2 + 360 * n + 60) / 60 := by
  rw [a, card_filter, N]
  simp only [P, ← sum_range, Nat.cast_sum, T]
  simp [S n, D]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267475.main := by
  have h := B
  generalize a = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, h] <;> ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  simp [h]
  ring
