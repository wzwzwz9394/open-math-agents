import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @xterLeVrai
-- H1 of the reduction by @bigdegenenergy (PR #376689).

open Finset Polynomial

private noncomputable def expansion (m : ℕ) (a : Fin (m+1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (m+1), C (a i) * X ^ (i : ℕ) * (1-X) ^ (m - (i : ℕ))

-- Pad the first vector on the right and the second on the left.
private theorem combine (m : ℕ) (a b : Fin (m+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ c : Fin (m+2) → ℝ, (∀ i, 0 < c i) ∧
      expansion m a * (1-X) + expansion m b * X = expansion (m+1) c := by
  let l : Fin (m+2) → ℝ := Fin.snoc a 0
  let r : Fin (m+2) → ℝ := Fin.cons 0 b
  have hr (i) : 0 ≤ r i := by
    cases i using Fin.cases with
    | zero => simp [r]
    | succ j => simpa [r] using (hb j).le
  refine ⟨fun i => l i + r i, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [l,r] using hb (Fin.last m)
    | cast j =>
      exact add_pos_of_pos_of_nonneg (by simpa [l] using ha j) (hr _)
  · unfold expansion
    simp only [map_add, add_mul, sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul, Fin.sum_univ_castSucc (n := m+1)]
      simp only [l, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, map_zero,
        zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      rw [show m + 1 - i.val = (m - i.val) + 1 by omega, pow_succ, mul_assoc]
    · rw [Finset.sum_mul, Fin.sum_univ_succ (n := m+1)]
      simp only [r, Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add,
        Fin.val_succ, Nat.add_sub_add_right]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m
  induction m with
  | zero =>
    intro M A h
    simp at h
    exact ⟨fun _ => M 0 - A,fun _ => sub_pos.mpr h,by simp⟩
  | succ m ih =>
    intro M A h
    have h0 : A < M 0 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)) h
    rw [sum_range_succ'] at h
    -- P = (M₀-A)(1-X) + X((M₀-A) + M₁ + M₂X + ...).
    obtain ⟨a,ha,ea⟩ := ih (fun _ => 0) (A - M 0) (by simp; linarith)
    obtain ⟨b,hb,eb⟩ := ih (fun j => M (j+1)) (A - M 0)
      (by dsimp; linarith [le_max_left (-M 1) (0 : ℝ)])
    obtain ⟨c,hc,ec⟩ := combine m a b ha hb
    refine ⟨c,hc,Eq.trans ?_ ec⟩
    change _ = expansion m a at ea
    change _ = expansion m b at eb
    rw [← ea, ← eb, sum_range_succ']
    simp only [map_zero, zero_mul, sum_const_zero, map_sub, pow_zero, mul_one,
      pow_succ X, ← mul_assoc, ← Finset.sum_mul]
    ring
