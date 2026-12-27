import OMAStatements.S_wp_baum_connes_conjecture
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_wp_baum_connes_conjecture

theorem OMA.solution : type_of% @OMA.S_wp_baum_connes_conjecture.main := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ _ _ _ _ _ _ i₁ p₁ i₂ p₂ μA μB μC
  intro hi₂ ex₁ ex₂ hp₁ left right hA hC
  constructor
  · intro x y hxy
    have hp : p₁ x = p₁ y := hC.1 (by rw [right x, right y, hxy])
    have hz : p₁ (x - y) = 0 := by rw [map_sub, hp, sub_self]
    obtain ⟨a, ha⟩ := (ex₁ (x - y)).mp hz
    have hi : i₂ (μA a) = i₂ 0 := by
      rw [← left a, ha, map_sub, hxy, sub_self, map_zero]
    have hμ : μA a = μA 0 := by rw [map_zero]; exact hi₂ hi
    have ha₀ : a = 0 := hA.1 hμ
    rw [ha₀, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · intro b
    obtain ⟨c, hc⟩ := hC.2 (p₂ b)
    obtain ⟨x, hx⟩ := hp₁ c
    have hz : p₂ (b - μB x) = 0 := by
      rw [map_sub, ← right x, hx, hc, sub_self]
    obtain ⟨a₂, ha₂⟩ := (ex₂ (b - μB x)).mp hz
    obtain ⟨a, ha⟩ := hA.2 a₂
    refine ⟨i₁ a + x, ?_⟩
    rw [map_add, left a, ha, ha₂, sub_add_cancel]
