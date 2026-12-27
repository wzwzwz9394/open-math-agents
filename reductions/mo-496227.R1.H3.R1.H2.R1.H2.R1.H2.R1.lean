import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups OMA.S_mo_496227 MeasureTheory Set Finset

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- The nonconstant moments form an absolutely convergent series. Its signed sum
is the endpoint value minus the central moment. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → ∀ (f : LevelOneCuspForm k) (c : ℝ),
    let D (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
    let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
      ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
    let J := ∫ t in Ioi (0 : ℝ), D t * Real.cosh (|Real.log t| / 2)
    Summable (fun j : ℕ ↦ |M (j + 1)|) ∧
      HasSum (fun j : ℕ ↦ M (j + 1)) (J - M 0)

/-- For one normalized eigenform, the absolute value of the sum of its central
and endpoint values exceeds the total absolute value of its nonconstant moments. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ f : LevelOneCuspForm k, IsNormalizedHeckeEigenform f ∧
      let D (t : ℝ) := (1 : ℝ) * (t ^ ((k : ℝ) / 2 - 1) *
        (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
      let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
        ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
      let J := ∫ t in Ioi (0 : ℝ), D t * Real.cosh (|Real.log t| / 2)
      (∑' j : ℕ, |M (j + 1)|) < |M 0 + J|

private theorem series (M : ℕ → ℝ) (J A : ℝ)
    (habs : Summable (fun j : ℕ ↦ |M (j + 1)|))
    (hs : HasSum (fun j : ℕ ↦ M (j + 1)) (J - M 0))
    (hmargin : (∑' j : ℕ, |M (j + 1)|) < M 0 + J) :
    ∃ m : ℕ, (1 / 4 : ℝ) ^ (m + 1) * A +
      (∑ j ∈ range m, max (-M (j + 1)) 0) < M 0 := by
  let N (j : ℕ) := max (-M (j + 1)) 0
  have hn (j : ℕ) : (|M (j + 1)| - M (j + 1)) / 2 = N j := by
    dsimp [N]
    rcases le_total 0 (M (j + 1)) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]
      ring
  have hN : Summable N := by
    simpa only [hn] using (habs.sub hs.summable).div_const 2
  have hNsum : ∑' j, N j = ((∑' j : ℕ, |M (j + 1)|) - (J - M 0)) / 2 := by
    simp_rw [← hn]
    rw [tsum_div_const, habs.tsum_sub hs.summable, hs.tsum_eq]
  have hNlt : (∑' j, N j) < M 0 := by rw [hNsum]; linarith
  let δ := M 0 - ∑' j, N j
  have hδ : 0 < δ := sub_pos.mpr hNlt
  have hA : 0 < |A| + 1 := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ hA) (by norm_num : (1 / 4 : ℝ) < 1)
  have he : (1 / 4 : ℝ) ^ (m + 1) * A < δ := by
    have hc : (1 / 4 : ℝ) * A ≤ |A| + 1 := by nlinarith [le_abs_self A, abs_nonneg A]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_lt ((lt_div_iff₀ hA).mp hm)
  have hsum := hN.sum_le_tsum (range m) (fun j _ ↦ show 0 ≤ N j from le_max_right _ _)
  exact ⟨m, by dsimp [δ] at he; change _ + (∑ j ∈ range m, N j) < _; linarith⟩

theorem main : H1 → H2 → OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hSeries hBound k hk hdim hk4
  obtain ⟨f, hf, hmargin⟩ := hBound k hk hdim hk4
  let D (c t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  let M (c : ℝ) (j : ℕ) := ∫ t in Ioi (0 : ℝ), D c t *
    ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
  let J (c : ℝ) := ∫ t in Ioi (0 : ℝ), D c t * Real.cosh (|Real.log t| / 2)
  change (∑' j : ℕ, |M 1 (j + 1)|) < |M 1 0 + J 1| at hmargin
  have hsigned : ∃ c : ℝ, (∑' j : ℕ, |M c (j + 1)|) < M c 0 + J c := by
    rcases le_total 0 (M 1 0 + J 1) with hp | hp
    · exact ⟨1, (abs_of_nonneg hp) ▸ hmargin⟩
    · have hD (t : ℝ) : D (-1) t = -D 1 t := by simp [D]
      have hM (j : ℕ) : M (-1) j = -M 1 j := by
        simp_rw [M, hD, neg_mul, integral_neg]
      have hJ : J (-1) = -J 1 := by
        simp_rw [J, hD, neg_mul, integral_neg]
      refine ⟨-1, ?_⟩
      simp_rw [hM, hJ, abs_neg]
      rw [abs_of_nonpos hp] at hmargin
      simpa only [neg_add] using hmargin
  obtain ⟨c, hc⟩ := hsigned
  obtain ⟨habs, hs⟩ := hSeries k hk f c
  let A := ∫ t in Ioi (0 : ℝ), |D c t| * Real.cosh |Real.log t|
  obtain ⟨m, hm⟩ := series (M c) (J c) A habs hs hc
  exact ⟨f, c, m, hf, hm⟩

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1
