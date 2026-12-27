import OMAStatements.S_oeis_a199532
import Mathlib

open OMA.S_oeis_a199532 Fin Finset PowerSeries Matrix

variable {n : ℕ}

abbrev V (n : ℕ) := Fin (2 * n + 1)

abbrev M : ℚ⟦X⟧ := .mk 1

def c : V n := ⟨n, by lia⟩

noncomputable def F (m : ℕ) (v : V n) : ℚ⟦X⟧ := ∑ x : Fin m → V n, if ∀ i : Fin m, vecCons v x i.castSucc = c → x i ≠ c then X ^ ∑ i, (x i).val else 0

noncomputable def G (n m) := ∑ v, X ^ v.val * F (n := n) m v

theorem N {α} [Fintype α] {m} (f : (Fin (m + 1) → α) → ℚ⟦X⟧) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem P m (v : V n) : F (m + 1) v = G n m - if v = c then X ^ n * F m v else 0 := by
  rw [F, N]
  simp [F, G, forall_fin_succ (n := m), Fin.sum_univ_succ (n := m), mul_sum, pow_add, ite_and, Finset.sum_ite_irrel]
  split_ifs with h <;> simp [h, ← sum_filter]
  simp [sum_ite, filter_ne', sum_erase_eq_sub, show c.val = n from rfl]

theorem A : a n = coeff (5 * n) (G n 4) := by
  have : G n 4 = ∑ x : Fin 5 → V n, if ∀ i : Fin 4, x i.castSucc = c → x i.succ ≠ c then X ^ ∑ i, (x i).val else 0 := by
    simp [N, G, F, mul_sum, Fin.sum_univ_succ (n := 4), pow_add]
  have h : Icc (-n : ℤ) n = univ.image fun y : V n => (y.val : ℤ) - n := by
    ext z
    simp [Fin.exists_iff]
    exact ⟨fun h => ⟨(z + n).toNat, by lia⟩, by grind⟩
  rw [this, map_sum, a, arrays, h, Fintype.piFinset_image, filter_image, card_image_of_injective _ fun x y h => ?_, card_filter, Nat.cast_sum]
  · simp [apply_ite, coeff_X_pow, ← ite_and, ← Nat.cast_sum]
    congr! 2 with x
    rw [and_comm]
    congr! 3 <;> grind [c]
  · simpa [funext_iff, Fin.ext_iff] using h

theorem U (n) : ∑ i : Fin n, X ^ i.val = (1 - X ^ n) * M := by
  rw [← geom_sum_mul_neg, mul_assoc, mul_comm (1 - X), mk_one_mul_one_sub_eq_one, mul_one, sum_range]

theorem K (m) : G n (m + 1) = (1 - X ^ (2 * n + 1)) * M * G n m - X ^ (2 * n) * F (n := n) m c := by
  rw [G]
  simp [P, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_assoc, U, two_mul, pow_add, mul_ite, show c.val = n from rfl]

theorem R {d e j : ℕ} (h : e < d + j) (g : 1 < j) : coeff d (X ^ e * M ^ j) = (descPochhammer ℚ (j - 1)).eval (d + (j - 1 : ℕ) - e : ℚ) / (j - 1).factorial := by
  obtain _ | j := j
  · lia
  have := Nat.cast_choose_eq_descPochhammer_div ℚ (d + j - e) j
  rw [Nat.cast_sub (by lia), Nat.cast_add] at this
  rw [mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul', j.add_sub_cancel, ← this]
  split_ifs with k
  · simp
    congr 1
    lia
  · simp [Nat.choose_eq_zero_of_lt (show d + j - e < j by lia)]

theorem S {d e : ℕ} (f : ℚ⟦X⟧) (h : d < e) : coeff d (X ^ e * f) = 0 := by
  simp [coeff_X_pow_mul', h]

theorem Z (n) : (a n : ℚ) = (115 * n ^ 4 + 230 * n ^ 3 + 41 * n ^ 2 - 2 * n) / 12 := by
  have h : G n 0 = (1 - X ^ (2 * n + 1)) * M := by simp [G, F, U]
  have g : F (n := n) 0 c = 1 := by simp [F]
  simp only [A, K, h, g, P, if_true]
  ring_nf
  have r := @R (n * 5) 0 5 (by lia) (by lia)
  simp at r
  simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r, coeff_X_pow]
  simp [coeff_X_pow_mul', Nat.mul_le_mul_left]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a199532.main := by
  have h := Z
  generalize a = f at h ⊢
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> qify <;> simp [h] <;> ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  simp [h]
  ring
