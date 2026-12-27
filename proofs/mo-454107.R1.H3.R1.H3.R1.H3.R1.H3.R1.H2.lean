import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @remuonageru

open Finset

-- Pair an expansion with a finite atomic measure in either order.
private lemma pairing {m : ℕ} (s : Finset ℕ) (c : ℕ → ℝ) (L : ℕ → ℝ → ℝ)
    (x w : Fin m → ℝ) :
    (∑ k ∈ s, c k * ∑ i, w i * (L k (x i) * Real.exp (-(x i / 2)))) =
    ∑ i, w i * Real.exp (-(x i / 2)) * (∑ k ∈ s, c k * L k (x i)) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  intro L B _ h m n x α y β a b M hx hα hy hβ hcols
  let X (k : ℕ) := ∑ i, α i * (L k (x i) * Real.exp (-(x i / 2)))
  let Y (k : ℕ) := ∑ j, β j * (L k (y j) * Real.exp (-(y j / 2)))
  let F (k : ℕ) := a + (-1:ℝ)^k * b - X k + (-1:ℝ)^k * Y k
  change ∀ k, |F k| ≤ M * ((k:ℝ)+1)^4 at hcols
  have hM : 0 ≤ M := by simpa using (abs_nonneg _).trans (hcols 0)
  by_contra! hbad
  let δ := (a + b - B*M) / (|a| + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨N,c,hcost,happrox,hnorm,hneg,hpos⟩ := h δ hδ
  let s := range (N+1)
  have hX : (∑ k ∈ s, c k * X k) ≤ 0 := by
    unfold X
    rw [pairing]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hα i) (Real.exp_pos _).le) (hneg _ (hx i))
  have hY : 0 ≤ ∑ k ∈ s, (-1:ℝ)^k * c k * Y k := by
    unfold Y
    rw [pairing s (fun k => (-1:ℝ)^k * c k)]
    exact sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (hβ j) (Real.exp_pos _).le) (hpos _ (hy j))
  have hupper : (∑ k ∈ s, c k * F k) ≤ B*M := by
    calc
      _ ≤ ∑ k ∈ s, ((k:ℝ)+1)^4 * |c k| * M := by
        refine sum_le_sum fun k _ => ?_
        calc
          _ ≤ |c k * F k| := le_abs_self _
          _ = |c k| * |F k| := abs_mul _ _
          _ ≤ |c k| * (M * ((k:ℝ)+1)^4) := mul_le_mul_of_nonneg_left (hcols k) (abs_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcost hM
  have hpair : (∑ k ∈ s, c k * F k) =
      a * (∑ k ∈ s, c k) + b * (∑ k ∈ s, (-1:ℝ)^k * c k) -
        (∑ k ∈ s, c k * X k) + (∑ k ∈ s, (-1:ℝ)^k * c k * Y k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by unfold F; ring
  rw [hpair, show (∑ k ∈ s, (-1:ℝ)^k * c k) = 1 from hnorm] at hupper
  have herr : a * (1 - ∑ k ∈ s, c k) ≤ |a| * δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left happrox (abs_nonneg _)
  have hgap : δ * (|a| + 1) = a + b - B*M :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hX, hY, hupper, herr, hgap, hδ]
