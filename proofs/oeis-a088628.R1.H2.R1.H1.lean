import OMAReductions.R_oeis_a088628_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a088628_R1_H2_R1.H1 := by
  intro k d u hk hd hu
  have hd_bounds : 0 < d ∧ d < 10 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have h10k : 10 * k = (10 * k - 1) + 1 := by omega
  have hlt : 10 * u + d < 10 ^ (10 * k) := by
    rw [h10k, pow_succ']
    omega
  refine ⟨hlt, ?_⟩
  have hpos : 0 < 10 * u + d := by omega
  have hmod : (10 * u + d) % 10 = d := by omega
  have hdiv : (10 * u + d) / 10 = u := by omega
  have hdig : Nat.digits 10 (10 * u + d) = d :: Nat.digits 10 u := by
    rw [Nat.digits_def' (by decide : 1 < 10) hpos, hmod, hdiv]
  have hsub : 10 * k - (d :: Nat.digits 10 u).length = (10 * k - 1) - (Nat.digits 10 u).length := by
    simp
    omega
  simp only [Nat.digitsAppend, hdig, hsub, List.cons_append]
  rfl
