import OMAReductions.R_Erdos423_erdos_423_R2

/-!
# Proof of `Erdos423.erdos_423.R2.H1`

Converts the two-sided integer bounds `k * n ≤ (k + 1) * a n ≤ (k + 2) * n` (for all `k`)
into the real little-o bound `(a n : ℝ) - n = o(n)`.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R2.H1 := by
  intro h a ha
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hck : (1 : ℝ) ≤ c * ((k : ℝ) + 1) := by
    have h1 : c * c⁻¹ < c * (k : ℝ) := mul_lt_mul_of_pos_left hk hc
    rw [mul_inv_cancel₀ hc.ne'] at h1
    linarith
  obtain ⟨N, hN⟩ := h a ha k
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hup, hlo⟩ := hN n hn
  have hupR : ((k : ℝ) + 1) * (a n : ℝ) ≤ ((k : ℝ) + 2) * (n : ℝ) := by exact_mod_cast hup
  have hloR : (k : ℝ) * (n : ℝ) ≤ ((k : ℝ) + 1) * (a n : ℝ) := by exact_mod_cast hlo
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul1 : ((k : ℝ) + 1) * (-(c * (n : ℝ))) ≤ ((k : ℝ) + 1) * ((a n : ℝ) - (n : ℝ)) := by
    nlinarith
  have hmul2 : ((k : ℝ) + 1) * ((a n : ℝ) - (n : ℝ)) ≤ ((k : ℝ) + 1) * (c * (n : ℝ)) := by
    nlinarith
  have hle1 : -(c * (n : ℝ)) ≤ (a n : ℝ) - (n : ℝ) := le_of_mul_le_mul_left hmul1 hkpos
  have hle2 : (a n : ℝ) - (n : ℝ) ≤ c * (n : ℝ) := le_of_mul_le_mul_left hmul2 hkpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn0, abs_le]
  exact ⟨hle1, hle2⟩
