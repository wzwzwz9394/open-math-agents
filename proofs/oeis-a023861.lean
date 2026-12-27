import OMAStatements.S_oeis_a023861
import Mathlib.Tactic

open Finset PowerSeries OMA.S_oeis_a023861

theorem OMA.solution : type_of% @OMA.S_oeis_a023861.main := by
  have ps (n m : ℕ) : weightedSum n (m + 1) = weightedSum n m + (m + 1 : ℕ) * lucas (n - m) := by
    simp only [weightedSum, Finset.sum_range_succ]
  have pr (n m : ℕ) (hm : m ≤ n + 1) : weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
    unfold weightedSum; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_range] at hk
      rw [show n + 2 - k = (n - k) + 2 by omega, lucas, show n + 1 - k = (n - k) + 1 by omega, mul_add]
  let d (n : ℕ) : ℤ := a (n + 2) - a (n + 1) - a n
  have de (n : ℕ) : d (2 * n) = (n + 1 : ℕ) * lucas n := by
    dsimp [d]; unfold a
    rw [show (2 * n + 2 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
      show (2 * n + 1) / 2 = n by omega, ps (2 * n + 2), ps (2 * n + 1), pr (2 * n) n (by omega),
      show 2 * n + 2 - n = n + 2 by omega, show 2 * n + 1 - n = n + 1 by omega, lucas]; push_cast; ring
  have dod (n : ℕ) : d (2 * n + 1) = (n + 2 : ℕ) * lucas (n + 2) := by
    dsimp [d]; unfold a
    rw [show (2 * n + 1 + 2 + 1) / 2 = (n + 1) + 1 by omega, show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, ps, pr (2 * n + 1) (n + 1) (by omega),
      show 2 * n + 1 + 2 - (n + 1) = n + 2 by omega]; push_cast; ring
  have dr (n : ℕ) : d (n + 8) = 2 * d (n + 6) + d (n + 4) - 2 * d (n + 2) - d n := by
    obtain ⟨k,rfl|rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
    · rw [show 2*k+8=2*(k+4) by omega,show 2*k+6=2*(k+3) by omega,show 2*k+4=2*(k+2) by omega,show 2*k+2=2*(k+1) by omega]
      simp only [de,Nat.cast_add,Nat.cast_one,lucas.eq_3 (k+2),lucas.eq_3 (k+1),lucas.eq_3 k]
      ring
    · simp only [show ∀ j, 2*k+1+j=2*k+j+1 from fun j => by omega]
      rw [show 2*k+8=2*(k+4) by omega,show 2*k+6=2*(k+3) by omega,show 2*k+4=2*(k+2) by omega,show 2*k+2=2*(k+1) by omega]
      simp only [dod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,lucas.eq_3 (k+4),lucas.eq_3 (k+3),lucas.eq_3 (k+2)]
      ring
  have fc (n : ℕ) : coeff n (((1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk a)) =
      a n - (if 1 ≤ n then a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0) := by
    rw [show (1 - X - X ^ 2 : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 2 by simp]
    simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
  have fs (n : ℕ) : coeff (n + 2) (((1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk a)) = d n := by
    rw [fc, if_pos (by omega), if_pos (by omega), show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  rw [mul_comm (1 - X - X ^ 2 : ℤ⟦X⟧), mul_assoc]; ext n
  have sc (P : ℤ⟦X⟧) : coeff n (((1 - X ^ 2 - X ^ 4 : ℤ⟦X⟧) ^ 2) * P) =
      coeff n P - 2 * (if 2 ≤ n then coeff (n - 2) P else 0) - (if 4 ≤ n then coeff (n - 4) P else 0) +
        2 * (if 6 ≤ n then coeff (n - 6) P else 0) + (if 8 ≤ n then coeff (n - 8) P else 0) := by
    rw [show ((1 - X ^ 2 - X ^ 4 : ℤ⟦X⟧) ^ 2) = 1 - C 2 * X ^ 2 - X ^ 4 + C 2 * X ^ 6 + X ^ 8 by simp; ring]
    simp only [sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [sc]
  by_cases hn : n < 10
  · interval_cases n <;> simp only [map_add, map_sub, coeff_X, coeff_X_pow, coeff_C_mul] <;>
      norm_num [fc, a, weightedSum, lucas, Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 10 := ⟨n - 10, by omega⟩
    simp (disch := omega) only [if_pos,if_neg,Nat.add_sub_assoc,Nat.reduceSub,map_add,map_sub,coeff_X,coeff_C_mul,coeff_X_pow]
    rw [fs (k+8),fs (k+6),fs (k+4),fs (k+2),fs k,dr]
    ring
