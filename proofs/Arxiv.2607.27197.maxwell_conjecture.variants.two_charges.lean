import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

-- Shorter proof that two nonzero point charges in ℝ³ have at most one equilibrium.

open InnerProductSpace Arxiv.«2607.27197»
open scoped RealInnerProductSpace Gradient

private lemma bal (q : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) {x}
    (hx : x ∈ equilibria q a) :
    (q 1 / ‖x - a 1‖ ^ 3) • (x - a 1) = -((q 0 / ‖x - a 0‖ ^ 3) • (x - a 0)) := by
  have g (j : Fin 2) : HasFDerivAt (fun y => q j / dist y (a j))
      ((-q j / ‖x - a j‖ ^ 3) • innerSL ℝ (x - a j)) x := by
    have hn : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hx.1 ⟨j, h.symm⟩)
    have hd : HasFDerivAt (fun y => ‖y - a j‖) (‖x - a j‖⁻¹ • innerSL ℝ (x - a j)) x := by
      convert! (by simpa using ((hasFDerivAt_id x).sub_const (a j)).norm_sq :
        HasFDerivAt (fun y => ‖y - a j‖ ^ 2) (2 • innerSL ℝ (x - a j)) x).sqrt
        (pow_ne_zero 2 hn) using 1
      · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
      · simp [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul (q j) using 1
    ext v; simp [div_eq_mul_inv]; field_simp [hn]
  have hf : potential q a = (fun y => q 0 / dist y (a 0)) + (fun y => q 1 / dist y (a 1)) := by
    funext y; exact Fin.sum_univ_two _
  have hd : HasGradientAt (potential q a)
      ((-q 0 / ‖x - a 0‖ ^ 3) • (x - a 0) + (-q 1 / ‖x - a 1‖ ^ 3) • (x - a 1)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (by rw [hf, map_add, map_smul, map_smul]; exact (g 0).add (g 1))
  have h0 : (q 0 / ‖x - a 0‖ ^ 3) • (x - a 0) + (q 1 / ‖x - a 1‖ ^ 3) • (x - a 1) = 0 := by
    simpa only [neg_div, neg_smul, ← neg_add, neg_eq_zero] using hd.gradient.symm.trans hx.2
  rw [add_comm] at h0
  exact eq_neg_iff_add_eq_zero.mpr h0

theorem OMA.solution : type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.two_charges := by
  intro q a ha hq
  rw [Set.encard_le_one_iff]
  intro x y hx hy
  have rel {z} (hz : z ∈ equilibria q a) :
      (‖z - a 1‖ / ‖z - a 0‖) ^ 2 = |q 1| / |q 0| ∧
      z - a 1 = (-(q 0 / q 1) * (‖z - a 1‖ / ‖z - a 0‖) ^ 3) • (z - a 0) := by
    have h0 : ‖z - a 0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz.1 ⟨0, h.symm⟩)
    have h1 : ‖z - a 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz.1 ⟨1, h.symm⟩)
    have hb := bal q a hz
    refine ⟨?_, ?_⟩
    · have hn := congrArg norm hb
      simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_pow, abs_norm] at hn
      field_simp [h0, h1, abs_ne_zero.mpr (hq 0)] at hn ⊢; nlinarith only [hn]
    · have h' := congrArg ((q 1 / ‖z - a 1‖ ^ 3)⁻¹ • ·) hb
      simp only [smul_smul, inv_mul_cancel₀ (div_ne_zero (hq 1) (pow_ne_zero 3 h1)), one_smul,
        ← neg_smul] at h'
      exact h'.trans (congrArg (· • _) (by field_simp [h0, h1, hq 1]))
  have hr : ‖x - a 1‖ / ‖x - a 0‖ = ‖y - a 1‖ / ‖y - a 0‖ :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp ((rel hx).1.trans (rel hy).1.symm)
  set k := -(q 0 / q 1) * (‖x - a 1‖ / ‖x - a 0‖) ^ 3
  have hxv : x - a 1 = k • (x - a 0) := (rel hx).2
  have hyv : y - a 1 = k • (y - a 0) := by simpa [k, hr] using (rel hy).2
  have hz : (1 - k) • (x - y) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    calc x - y = (x - a 1) - (y - a 1) := by abel
      _ = k • (x - a 0) - k • (y - a 0) := by rw [hxv, hyv]
      _ = k • (x - y) := by rw [← smul_sub]; congr 1; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left <| sub_ne_zero.mpr fun h =>
    ha.ne (by decide : (0 : Fin 2) ≠ 1) (by simpa [← h] using hxv : a 1 = a 0).symm)
