import OMAStatements.S_oeis_a199899
import Mathlib

open OMA.S_oeis_a199899 Fin Finset PowerSeries Matrix

variable {n : ℕ}

abbrev V (n : ℕ) := Fin (n + 1 + n)

abbrev M : ℚ⟦X⟧ := .mk 1

theorem U (n) : ∑ i : Fin n, X ^ i.val = (1 - X ^ n) * M := by
  rw [← geom_sum_mul_neg, mul_assoc, mul_comm (1 - X), mk_one_mul_one_sub_eq_one, mul_one, sum_range]

noncomputable def E (n : ℕ) : ℕ → SignType → ℚ⟦X⟧
  | 0, _ => 1
  | m + 1, s => (1 - X ^ n) * M * ((if s = -1 then 0 else E n m (-1)) + X ^ (n + 1) * if s = 1 then 0 else E n m 1) + X ^ n * E n m 0

noncomputable def s (y : V n) := SignType.sign ((y.val : ℤ) - n)

theorem Q (g : SignType → ℚ⟦X⟧) : ∑ v : V n, X ^ v.val * g (s v) = (1 - X ^ n) * M * (g (-1) + X ^ (n + 1) * g 1) + X ^ n * g 0 := by
  have h (i : Fin n) : SignType.sign ((i.val : ℤ) - n) = -1 := by simp
  have k (i : Fin n) : SignType.sign (n + 1 + (i.val : ℤ) - n) = 1 := by
    rw [sign_eq_one_iff]
    lia
  simp [Fin.sum_univ_add, Fin.sum_univ_castSucc, s, h, k, pow_add, mul_assoc, ← sum_mul, ← mul_sum, U]
  ring

theorem P : ∀ m (v : V n), ∑ x : Fin m → V n, (if ∀ i : Fin m, s ((cons v x : Fin (m + 1) → V n) i.castSucc) * s (x i) ≠ 1 then X ^ ∑ i, (x i).val else 0) = E n m (s v)
  | 0, v => by simp [E]
  | m + 1, v => by
    trans ∑ w : V n, X ^ w.val * if s v * s w ≠ 1 then E n m (s w) else 0
    · rw [← (consEquiv fun _ => V n).sum_comp, Fintype.sum_prod_type]
      congr with w
      simp [forall_fin_succ (n := m), Fin.sum_univ_succ (n := m), pow_add, ite_and, ← P m, mul_sum, Finset.sum_ite_irrel]
      done
    · rw [Q fun t => if s v * t ≠ 1 then E n m t else 0]
      cases s v <;> simp [E]
      done

theorem A : a n = coeff (4 * n) (E n 4 0) := by
  have h : s (⟨n, by lia⟩ : V n) = 0 := by simp [s]
  have k (v w : V n) : s v * s w = 1 ↔ n < v.val ∧ n < w.val ∨ v.val < n ∧ w.val < n := by
    rw [s, s, ← sign_mul, sign_eq_one_iff, mul_pos_iff]
    omega
  rw [← h, ← P, map_sum, a]
  simp [forall_fin_succ, h, k, apply_ite, coeff_X_pow, ← ite_and, Fin.sum_univ_succ]
  symm
  apply card_nbij fun x => ((x 0 : ℤ) - n, (x 1 : ℤ) - n, (x 2 : ℤ) - n, (x 3 : ℤ) - n)
  · intro x
    simp
    lia
  · intro x _ y _
    simp [funext_iff, forall_fin_succ, Fin.ext_iff]
  · rintro ⟨a, b, c, d⟩ h
    simp at h
    exact ⟨![⟨(a + n).toNat, by lia⟩, ⟨(b + n).toNat, by lia⟩, ⟨(c + n).toNat, by lia⟩, ⟨(d + n).toNat, by lia⟩], by simp; lia, by simp; lia⟩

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

theorem Z (n) : (a n : ℚ) = (4 * n ^ 3 + 18 * n ^ 2 + 20 * n + 3) / 3 := by
  simp [A, E]
  ring_nf
  have r := @R (n * 4) 0 4 (by lia) (by lia)
  simp at r
  simp (disch := lia) [← pow_add, ← pow_succ', ← map_ofNat C, S, R, descPochhammer_succ_right, Nat.factorial, r, coeff_X_pow]
  simp [coeff_X_pow_mul', Nat.mul_le_mul_left]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a199899.main := by
  have h := Z
  generalize a = f at h ⊢
  refine ⟨(eq_mul_inv_iff_mul_eq ?_).2 ?_, fun n k => ?_⟩
  · simp
  · ring_nf
    ext (_ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, h] <;> ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  qify
  simp [h]
  ring
