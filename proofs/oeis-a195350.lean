import OMAStatements.S_oeis_a195350
import Mathlib

namespace OMA.A195350proof

open OMA.S_oeis_a195350 PowerSeries

noncomputable def α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma α_cube : α ^ 3 = 2 := by
  unfold α
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma αb : (1.259921 : ℝ) < α ∧ α < 1.259922 := by
  have p : 0 < α := by unfold α; positivity
  constructor <;> by_contra! h
  · have := pow_le_pow_left₀ p.le h 3
    norm_num [α_cube] at this
  · have := pow_le_pow_left₀ (by norm_num) h 3
    norm_num [α_cube] at this

noncomputable def θ : ℝ := 1 / (α - 1)

lemma θb : (3.847321 : ℝ) < θ ∧ θ < 3.847326 := by
  have h : θ = α ^ 2 + α + 1 := by
    unfold θ
    have h : α - 1 ≠ 0 := by linarith [αb.1]
    field_simp
    linear_combination (-1 : ℝ) * α_cube
  rw [h]
  constructor <;> nlinarith [αb.1, αb.2]

lemma fl (m k : ℤ) (h : (k : ℝ) ≤ m * θ ∧ m * θ < k + 1) : ⌊(m : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ = k := by
  have : (m : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) = m * θ := by unfold θ α; ring
  rw [this, Int.floor_eq_iff]
  exact h

lemma f4 : a301483 4 = 42 := by
  have f2 : a301483 2 = 3 := fl 1 3 (by push_cast; constructor <;> nlinarith [θb.1, θb.2])
  have f3 : a301483 3 = 11 := fl (a301483 2) 11 (by rw [f2]; push_cast; constructor <;> nlinarith [θb.1, θb.2])
  exact fl (a301483 3) 42 (by rw [f3]; push_cast; constructor <;> nlinarith [θb.1, θb.2])

lemma c2 : a303647 2 = 5 := by
  rw [show a303647 2 = ⌈((1 : ℤ) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) + 1⌉ from rfl]
  have : ((1 : ℤ) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) = θ := by unfold θ α; push_cast; ring
  rw [this, Int.ceil_eq_iff]
  constructor <;> push_cast <;> nlinarith [θb.1, θb.2]

lemma coeffs : a 4 = 37 ∧ a195339 0 = 1 := by
  set D : ℚ⟦X⟧ := 1 - 4 * X + 2 * X ^ 3 + X ^ 4 with hD
  have hc : constantCoeff D ≠ 0 := by simp [hD]
  have hDG : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hc
  set G := D⁻¹
  have hexp : D * G = G - C 4 * (X ^ 1 * G) + C 2 * (X ^ 3 * G) + X ^ 4 * G := by
    rw [hD]; simp only [map_ofNat]; ring
  rw [hexp] at hDG
  have e : ∀ k, coeff k (G - C 4 * (X ^ 1 * G) + C 2 * (X ^ 3 * G) + X ^ 4 * G) = coeff k (1 : ℚ⟦X⟧) :=
    fun k => by rw [hDG]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one] at e0 e1 e2 e3 e4
  norm_num at e0 e1 e2 e3 e4
  have ha : a 4 = coeff 4 (G - C 3 * (X ^ 1 * G) - X ^ 2 * G) := by
    unfold a; congr 1; simp only [map_ofNat]; ring
  rw [ha]
  simp only [map_sub, coeff_C_mul, coeff_X_pow_mul']
  norm_num
  constructor
  · linarith
  · unfold a195339; rw [coeff_zero_eq_constantCoeff_apply]; exact e0

theorem a195350_false : ¬ (type_of% @OMA.S_oeis_a195350.main) := by
  intro h
  have h4 := h 4 (le_refl _)
  obtain ⟨ha, hb⟩ := coeffs
  rw [ha, show 4 - 2 = 2 from rfl, show 4 - 4 = 0 from rfl, f4, c2, hb] at h4
  norm_num at h4

end OMA.A195350proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195350.main) := OMA.A195350proof.a195350_false
