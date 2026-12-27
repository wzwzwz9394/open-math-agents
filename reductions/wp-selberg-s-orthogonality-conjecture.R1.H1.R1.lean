import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1

/-!
# Stability under approximate doubling in log-log coordinates

Separate integral leading growth with sublinear remainder from
a slope-free doubling estimate for the graph of the diagonal sum.
Penalizing the error norm by epsilon times the coordinate norm makes
its supremum finite. Doubling bounds that supremum independently
of the additive constant. This allows bounded oscillations without
summability of successive differences.

Credit: @TheBeems
-/

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H1_R1

open OMA.S_wp_selberg_s_orthogonality_conjecture

private lemma squeeze (z : ℕ → ℝ) (K B : ℝ)
    (hK : ∀ x : ℕ, 2 ≤ x → z x ≤ K)
    (step : ∀ x : ℕ, 2 ≤ x → ∃ y : ℕ, 2 ≤ y ∧ 2 * z x ≤ z y + B) :
    ∀ x : ℕ, 2 ≤ x → z x ≤ B := by
  let S : Set ℝ := {r | ∃ x : ℕ, 2 ≤ x ∧ r = z x}
  have mem {x : ℕ} (hx : 2 ≤ x) : z x ∈ S := ⟨x, hx, rfl⟩
  have ne : S.Nonempty := ⟨z 2, mem le_rfl⟩
  have bd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hK x hx
  have upper (x : ℕ) (hx : 2 ≤ x) : z x ≤ sSup S := le_csSup bd (mem hx)
  have half : sSup S ≤ (sSup S + B) / 2 := by
    refine csSup_le ne ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h⟩ := step x hx
    linarith only [h, upper y hy]
  exact fun x hx => (upper x hx).trans (by linarith only [half])

private lemma twice (w : ℂ) : ‖w + w‖ = 2 * ‖w‖ := by
  rw [← two_mul, norm_mul]
  simp

def H1 : Prop :=
  ∀ F : SelbergSeries, ∃ m : ℤ, (Primitive F → m = 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
      ‖primeCorrelation F F x - (m : ℂ) * (Real.log (Real.log x) : ℂ)‖ ≤
        ε * ‖(Real.log (Real.log x) : ℂ)‖ + K

def H2 : Prop :=
  ∀ F : SelbergSeries, ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℕ, 2 ≤ x →
    ∃ y : ℕ, 2 ≤ y ∧
      ‖primeCorrelation F F y - (primeCorrelation F F x + primeCorrelation F F x)‖ ≤ D ∧
      ‖(Real.log (Real.log y) : ℂ) -
        ((Real.log (Real.log x) : ℂ) + (Real.log (Real.log x) : ℂ))‖ ≤ D

theorem main : H1 → H2 → OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H1 := by
  intro h1 h2 F
  obtain ⟨m, hm, sub⟩ := h1 F
  obtain ⟨D, hD, dbl⟩ := h2 F
  let L : ℕ → ℂ := fun x => (Real.log (Real.log x) : ℂ)
  let A : ℕ → ℂ := primeCorrelation F F
  let R : ℕ → ℂ := fun x => A x - (m : ℂ) * L x
  let C := D + ‖(m : ℂ)‖ * D
  refine ⟨m, C + 1, hm, ?_⟩
  intro t ht
  change ‖R t‖ ≤ C + 1
  let ε := 1 / (‖L t‖ + D + 1)
  have pos : 0 < ‖L t‖ + D + 1 := by positivity
  have he : 0 < ε := one_div_pos.mpr pos
  obtain ⟨K, hK⟩ := sub ε he
  let z := fun x => ‖R x‖ - ε * ‖L x‖
  have bd : ∀ x : ℕ, 2 ≤ x → z x ≤ K := by
    intro x hx
    have h : ‖R x‖ ≤ ε * ‖L x‖ + K := hK x hx
    dsimp only [z]
    linarith only [h]
  have step : ∀ x : ℕ, 2 ≤ x → ∃ y : ℕ, 2 ≤ y ∧ 2 * z x ≤ z y + (C + ε * D) := by
    intro x hx
    obtain ⟨y, hy, ha, hl⟩ := dbl x hx
    change ‖A y - (A x + A x)‖ ≤ D at ha
    change ‖L y - (L x + L x)‖ ≤ D at hl
    have coord : ‖L y‖ ≤ D + 2 * ‖L x‖ := by
      have h := norm_add_le (L y - (L x + L x)) (L x + L x)
      rw [sub_add_cancel, twice] at h
      exact h.trans (add_le_add hl le_rfl)
    have defect : ‖R y - (R x + R x)‖ ≤ C := by
      rw [show R y - (R x + R x) = (A y - (A x + A x)) -
          (m : ℂ) * (L y - (L x + L x)) by dsimp [R]; ring]
      refine (norm_sub_le _ _).trans (add_le_add ha ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    have h := norm_sub_le (R y) (R y - (R x + R x))
    rw [sub_sub_cancel, twice] at h
    refine ⟨y, hy, ?_⟩
    dsimp only [z]
    linarith only [h, defect, mul_le_mul_of_nonneg_left coord he.le]
  have bound := squeeze z K (C + ε * D) bd step t ht
  dsimp only [z] at bound
  have eq : ε * (‖L t‖ + D + 1) = 1 := div_mul_cancel₀ _ pos.ne'
  linarith only [bound, eq, he]

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H1_R1
