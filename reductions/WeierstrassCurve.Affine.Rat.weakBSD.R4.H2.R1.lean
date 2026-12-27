import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R4

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H2_R1

/-- Absolute convergence, accessible from the Hasse bounds on Euler factors. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (σ : ℝ), 3 / 2 < σ →
    Summable (fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ σ)

/-- The imaginary-axis consequence of modularity. With q = exp(-t), the dual
function absorbs the conductor and the change of scale in Fricke inversion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ P : WeakFEPair ℂ, IsStrongFEPair P ∧ P.k = 2 ∧
      ∀ t ∈ Set.Ioi (0 : ℝ), HasSum
        (fun n : ℕ ↦ (E.LFunction n : ℂ) * Real.exp (-(n : ℝ) * t)) (P.f t)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H2 := by
  intro h1 h2 E hE
  obtain ⟨P, hP, _, hf⟩ := h2 E
  refine ⟨fun s ↦ (Complex.Gamma s)⁻¹ * P.Λ s, ?_, ?_⟩
  · exact fun z ↦ ((Complex.differentiable_one_div_Gamma.mul
      hP.differentiable_Λ).analyticAt z).meromorphicAt
  intro s hs
  have hpos : 0 < s.re := by linarith
  let a : ℕ → ℂ := fun n ↦ E.LFunction n
  have ha : a 0 = 0 := by simp [a]
  have hp : ∀ n : ℕ, a n = 0 ∨ 0 < (n : ℝ) := by
    intro n
    cases n with
    | zero => exact Or.inl ha
    | succ n => exact Or.inr (by positivity)
  have hm := hasSum_mellin (p := fun n : ℕ ↦ (n : ℝ)) hp hpos hf (h1 E s.re hs)
  have heq : P.Λ s = Complex.Gamma s * LSeries a s := by
    rw [hP.Λ_eq, ← hm.tsum_eq, LSeries, ← tsum_mul_left]
    simp only [LSeries.term_def₀ ha, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, mul_assoc]
  change (Complex.Gamma s)⁻¹ * P.Λ s = LSeries a s
  rw [heq, inv_mul_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos hpos)]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H2_R1
