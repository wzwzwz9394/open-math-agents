import OMAReductions.R_oeis_a256963_R1_H3_R1_H2_R1

-- Step oeis-a256963.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a256963.R1.H3.R1.H2.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ (d : ℕ) (X : ℕ → (Fin d → Bool) × Bool) (w : (Fin d → Bool) × Bool → ℝ),     (∑ p, w p) = 0 → ∀ n : ℕ, 0 < n →     ((∑ i ∈ range n, w (X i)) / (n:ℝ))^2 ≤ (∑ p, (w p)^2) *       ((∑ p : (Fin d → Bool) × Bool,           ((∑ i ∈ range n, if X i = p then (1:ℝ) else 0) / n)^2) -         1 / (Fintype.card ((Fin d → Bool) × Bool):ℝ))

open Finset

-- Subtracting the uniform distribution removes exactly its squared norm.
private lemma center (T : Type) [Fintype T] [Nonempty T] (p : T → ℝ)
    (h : ∑ x, p x = 1) :
    ∑ x, (p x - 1 / (Fintype.card T : ℝ))^2 =
      ∑ x, (p x)^2 - 1 / (Fintype.card T : ℝ) := by
  have hc : (Fintype.card T : ℝ) ≠ 0 := by positivity
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    h, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1_H2_R1.H1 := by
  classical
  intro d X w hw n hn
  let T := (Fin d → Bool) × Bool
  let p : T → ℝ := fun x => (∑ i ∈ range n, if X i = x then (1:ℝ) else 0) / n
  let u := 1 / (Fintype.card T : ℝ)
  have mass : ∑ x, p x = 1 := by
    dsimp only [p]
    rw [← sum_div, sum_comm]
    have single (i : ℕ) : (∑ x : T, if X i = x then (1 : ℝ) else 0) = 1 :=
      Fintype.sum_ite_eq (X i) (fun _ => (1 : ℝ))
    simp only [single, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact div_self (by positivity : (n : ℝ) ≠ 0)
  have mean : ∑ x, w x * (p x - u) = (∑ i ∈ range n, w (X i)) / (n:ℝ) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, zero_mul, sub_zero]
    dsimp only [p]
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    simp
  have cs := sum_mul_sq_le_sq_mul_sq univ w (fun x => p x - u)
  rw [mean, center T p mass] at cs
  exact cs
