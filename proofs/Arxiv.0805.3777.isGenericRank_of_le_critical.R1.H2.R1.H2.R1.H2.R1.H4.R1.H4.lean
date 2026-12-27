import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Two- and three-slice components span all odd cross blocks. -/

namespace OMA.OddCross

private def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

private def x₁2 : Fin 2 → Fin 2 → ℂ := ![![0, 1], ![0, 1]]
private def x₂2 : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, 1]]
private def y2 : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, 0]]
private def z2 : Fin 2 → Fin 2 → ℂ := ![![0, 1], ![1, 0]]
private lemma cross2 : Cross 2 2 2 := by
  refine ⟨x₁2, x₂2, y2, z2, ?_⟩
  intro T
  let v : Fin 2 → Fin 2 → ℂ := ![![T 0 0 1, T 0 1 1], ![T 0 0 0, T 0 1 0]]
  let w : Fin 2 → Fin 2 → ℂ := ![![(-1) * T 0 1 0 + T 1 1 0, (-1) * T 0 1 1 + T 1 1 1], ![(-1) * T 0 0 0 + T 0 1 0 + T 1 0 0 + (-1) * T 1 1 0, (-1) * T 0 0 1 + T 0 1 1 + T 1 0 1 + (-1) * T 1 1 1]]
  refine ⟨v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [x₁2, x₂2, y2, z2, v, w, Fin.sum_univ_succ] <;> ring
private def x₁3 : Fin 3 → Fin 3 → ℂ := ![![0, 1, 1], ![0, 1, 0], ![1, 0, 1]]
private def x₂3 : Fin 3 → Fin 3 → ℂ := ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]
private def y3 : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 1]]
private def z3 : Fin 3 → Fin 2 → ℂ := ![![0, 1], ![1, 1], ![1, 0]]
private lemma cross3 : Cross 3 2 3 := by
  refine ⟨x₁3, x₂3, y3, z3, ?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![![T 0 0 1 + (-1) * T 1 0 1 + T 2 0 1 + (-2) * T 2 1 1, (-1) * T 0 1 0 + T 0 1 1 + T 2 1 0 + (-1) * T 2 1 1], ![T 1 0 1 + (-1) * T 2 0 1 + T 2 1 1, T 0 1 0 + (-1) * T 2 1 0], ![T 0 0 0 + T 1 0 0 + (-2) * T 1 0 1 + (-1) * T 2 0 0 + (2) * T 2 0 1 + (-2) * T 2 1 1, T 1 0 0 + (-1) * T 1 0 1 + (-1) * T 2 0 0 + T 2 0 1 + T 2 1 0 + (-1) * T 2 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![![(-1) * T 0 0 0 + T 1 0 1 + T 2 0 0 + (-1) * T 2 0 1 + T 2 1 1, T 2 0 1 + (-1) * T 2 1 1], ![(-1) * T 0 1 0 + (-1) * T 1 0 0 + T 1 0 1 + T 1 1 0 + T 2 0 0 + (-1) * T 2 0 1 + T 2 1 1, (-1) * T 0 1 0 + T 1 1 1 + T 2 1 0], ![(-1) * T 1 0 0 + T 1 0 1 + T 2 0 0 + (-1) * T 2 0 1 + T 2 1 1, T 2 1 1]]
  refine ⟨v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [x₁3, x₂3, y3, z3, v, w, Fin.sum_univ_succ] <;> ring

private theorem crossAdd {a b : ℕ} (ha : Cross a 2 a) (hb : Cross b 2 b) :
    Cross (a + b) 2 (a + b) := by
  obtain ⟨x₁, x₂, y₁, z₁, h₁⟩ := ha
  obtain ⟨x₃, x₄, y₂, z₂, h₂⟩ := hb
  let extend (f : Fin a → Fin a → ℂ) (g : Fin b → Fin b → ℂ) :
      Fin (a+b) → Fin (a+b) → ℂ :=
    Fin.addCases (fun t => Fin.addCases (f t) 0) (fun t => Fin.addCases 0 (g t))
  refine ⟨extend x₁ x₃, extend x₂ x₄, Fin.addCases y₁ y₂, Fin.addCases z₁ z₂, ?_⟩
  intro T
  obtain ⟨v₁, w₁, hv₁⟩ := h₁ (fun i => T (Fin.castAdd b i))
  obtain ⟨v₂, w₂, hv₂⟩ := h₂ (fun i => T (Fin.natAdd a i))
  refine ⟨Fin.addCases v₁ v₂, Fin.addCases w₁ w₂, ?_⟩
  intro i
  refine Fin.addCases (fun l j k => ?_) (fun r j k => ?_) i
  · rw [Fin.sum_univ_add]
    simpa [extend, Fin.addCases_left, Fin.addCases_right] using hv₁ l j k
  · rw [Fin.sum_univ_add]
    simpa [extend, Fin.addCases_left, Fin.addCases_right] using hv₂ r j k

private theorem crossOdd (n : ℕ) : Cross (2 * (n + 1) + 1) 2 (2 * (n + 1) + 1) := by
  induction n with
  | zero => exact cross3
  | succ n ih =>
    have he : 2 * (n + 1 + 1) + 1 = (2 * (n + 1) + 1) + 2 := by omega
    rw [he]
    exact crossAdd ih cross2

end OMA.OddCross

open OMA.OddCross
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro k hk
  change Cross (2 * k + 1) 2 (2 * k + 1)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  exact crossOdd n

