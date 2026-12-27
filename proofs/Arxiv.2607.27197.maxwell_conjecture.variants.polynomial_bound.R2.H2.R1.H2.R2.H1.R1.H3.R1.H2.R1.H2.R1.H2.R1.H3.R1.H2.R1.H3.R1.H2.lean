import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of H2: Quantitative algebraic Taylor remainder bound, boundary field
lower bound, and pairwise-disjoint isolation balls of radius r(x) / (320 * kappa(x)).
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2

open scoped RealInnerProductSpace BigOperators

private noncomputable def mulVecLp (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => ∑ c : Fin 3, M i c * v c)

private lemma inner_eq_sum3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma scalar_inv_cube_bounds (d τ s : ℝ)
    (hd_lo : 3 / 4 ≤ d) (hd_hi : d ≤ 5 / 4)
    (hτ_nn : 0 ≤ τ) (hτ_le : τ ≤ 1 / 4)
    (hsq : d ^ 2 = 1 + 2 * s + τ ^ 2) (hs : |s| ≤ τ) :
    |d⁻¹ ^ 3 - 1| ≤ 13 * τ ∧ |d⁻¹ ^ 3 - 1 + 3 * s| ≤ 58 * τ ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have hd_sq_sub : |d ^ 2 - 1| ≤ (9 / 4 : ℝ) * τ := by
    have h1 : d ^ 2 - 1 = 2 * s + τ ^ 2 := by linarith
    rw [h1]
    have h2 : |2 * s + τ ^ 2| ≤ |2 * s| + |τ ^ 2| := abs_add_le _ _
    have h3 : |2 * s| ≤ 2 * τ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h4 : |τ ^ 2| ≤ (1 / 4 : ℝ) * τ := by
      rw [abs_of_nonneg (sq_nonneg τ)]
      nlinarith
    linarith
  have hd_sub : |d - 1| ≤ (9 / 7 : ℝ) * τ := by
    have hfac : |d ^ 2 - 1| = |d - 1| * (d + 1) := by
      rw [show d ^ 2 - 1 = (d - 1) * (d + 1) by ring, abs_mul,
        abs_of_pos (show (0 : ℝ) < d + 1 by linarith)]
    have h74 : (7 / 4 : ℝ) * |d - 1| ≤ |d - 1| * (d + 1) := by
      nlinarith [abs_nonneg (d - 1)]
    linarith
  have hterm2 : |d⁻¹ ^ 3 - 1| ≤ 13 * τ := by
    have hfac : d⁻¹ ^ 3 - 1 = -(d - 1) * (d ^ 2 + d + 1) / d ^ 3 := by
      field_simp [hd_pos.ne']
      ring
    rw [hfac, abs_div, abs_mul, abs_neg,
      abs_of_pos (show 0 < d ^ 2 + d + 1 by positivity),
      abs_of_pos (pow_pos hd_pos 3)]
    have hnum : d ^ 2 + d + 1 ≤ 61 / 16 := by nlinarith
    have hden : 27 / 64 ≤ d ^ 3 := by nlinarith
    have hfrac : (d ^ 2 + d + 1) / d ^ 3 ≤ 10 := by
      rw [div_le_iff₀ (pow_pos hd_pos 3)]
      linarith
    calc |d - 1| * (d ^ 2 + d + 1) / d ^ 3
        = |d - 1| * ((d ^ 2 + d + 1) / d ^ 3) := by ring
      _ ≤ |d - 1| * 10 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ ≤ (9 / 7 : ℝ) * τ * 10 := by nlinarith
      _ ≤ 13 * τ := by linarith
  have hterm1 : |d⁻¹ ^ 3 - 1 + 3 * s| ≤ 58 * τ ^ 2 := by
    have hsplit : d⁻¹ ^ 3 - 1 + 3 * s =
        (d⁻¹ ^ 3 - 1 + (3 / 2 : ℝ) * (d ^ 2 - 1)) - (3 / 2 : ℝ) * τ ^ 2 := by
      linarith
    rw [hsplit]
    have htri : |(d⁻¹ ^ 3 - 1 + (3 / 2 : ℝ) * (d ^ 2 - 1)) - (3 / 2 : ℝ) * τ ^ 2| ≤
        |d⁻¹ ^ 3 - 1 + (3 / 2 : ℝ) * (d ^ 2 - 1)| + |(3 / 2 : ℝ) * τ ^ 2| := abs_sub _ _
    have hfac : d⁻¹ ^ 3 - 1 + (3 / 2 : ℝ) * (d ^ 2 - 1) =
        (d - 1) ^ 2 * (3 * d ^ 3 + 6 * d ^ 2 + 4 * d + 2) / (2 * d ^ 3) := by
      field_simp [hd_pos.ne']
      ring
    have hpoly_pos : 0 < 3 * d ^ 3 + 6 * d ^ 2 + 4 * d + 2 := by positivity
    have hpoly_le : 3 * d ^ 3 + 6 * d ^ 2 + 4 * d + 2 ≤ 23 := by nlinarith
    have hden_ge : 27 / 32 ≤ 2 * d ^ 3 := by nlinarith
    have hfrac : (3 * d ^ 3 + 6 * d ^ 2 + 4 * d + 2) / (2 * d ^ 3) ≤ 28 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * d ^ 3)]
      linarith
    have hd_sq_le : (d - 1) ^ 2 ≤ 2 * τ ^ 2 := by
      have h1 : |d - 1| ^ 2 ≤ ((9 / 7 : ℝ) * τ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hd_sub 2
      rw [sq_abs] at h1
      nlinarith [sq_nonneg τ]
    have hmain : |d⁻¹ ^ 3 - 1 + (3 / 2 : ℝ) * (d ^ 2 - 1)| ≤ 56 * τ ^ 2 := by
      rw [hfac, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hpoly_pos,
        abs_of_pos (by positivity : 0 < 2 * d ^ 3)]
      calc (d - 1) ^ 2 * (3 * d ^ 3 + 6 * d ^ 2 + 4 * d + 2) / (2 * d ^ 3)
          = (d - 1) ^ 2 * ((3 * d ^ 3 + 6 * d ^ 2 + 4 * d + 2) / (2 * d ^ 3)) := by ring
        _ ≤ (d - 1) ^ 2 * 28 := mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
        _ ≤ (2 * τ ^ 2) * 28 := by linarith
        _ = 56 * τ ^ 2 := by ring
    have htau_abs : |(3 / 2 : ℝ) * τ ^ 2| = (3 / 2 : ℝ) * τ ^ 2 :=
      abs_of_nonneg (by positivity)
    nlinarith [sq_nonneg τ]
  exact ⟨hterm2, hterm1⟩

private lemma kernel_remainder_bound (v b : EuclideanSpace ℝ (Fin 3))
    (hv : 0 < ‖v‖) (hb : ‖b‖ ≤ (1 / 4 : ℝ) * ‖v‖) :
    (3 / 4 : ℝ) * ‖v‖ ≤ ‖v + b‖ ∧ ‖v + b‖ ≤ (5 / 4 : ℝ) * ‖v‖ ∧
    ‖(‖v + b‖⁻¹ ^ 3) • (v + b) - (‖v‖⁻¹ ^ 3) • v -
      ((‖v‖⁻¹ ^ 3) • b - (3 * ‖v‖⁻¹ ^ 5 * ⟪v, b⟫) • v)‖ ≤
      80 * ‖v‖⁻¹ ^ 4 * ‖b‖ ^ 2 := by
  have hlow : (3 / 4 : ℝ) * ‖v‖ ≤ ‖v + b‖ := by
    have htri : ‖v‖ ≤ ‖v + b‖ + ‖b‖ := by
      calc ‖v‖ = ‖(v + b) - b‖ := by abel_nf
        _ ≤ ‖v + b‖ + ‖b‖ := norm_sub_le _ _
    linarith
  have hhigh : ‖v + b‖ ≤ (5 / 4 : ℝ) * ‖v‖ := by
    have htri : ‖v + b‖ ≤ ‖v‖ + ‖b‖ := norm_add_le v b
    linarith
  refine ⟨hlow, hhigh, ?_⟩
  set u : ℝ := ‖v‖⁻¹
  set u' : ℝ := ‖v + b‖⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hv
  have huv : u * ‖v‖ = 1 := inv_mul_cancel₀ hv.ne'
  set d : ℝ := u * ‖v + b‖
  have hd_lo : 3 / 4 ≤ d := by
    have h1 := mul_le_mul_of_nonneg_left hlow hu_pos.le
    calc (3 / 4 : ℝ) = (3 / 4 : ℝ) * (u * ‖v‖) := by rw [huv]; ring
      _ = u * ((3 / 4 : ℝ) * ‖v‖) := by ring
      _ ≤ d := h1
  have hd_hi : d ≤ 5 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hhigh hu_pos.le
    calc d ≤ u * ((5 / 4 : ℝ) * ‖v‖) := h1
      _ = (5 / 4 : ℝ) * (u * ‖v‖) := by ring
      _ = 5 / 4 := by rw [huv]; ring
  have hu'_eq : u' = d⁻¹ * u := by
    have hd_mul : d * ‖v‖ = ‖v + b‖ := by
      calc d * ‖v‖ = (u * ‖v‖) * ‖v + b‖ := by dsimp only [d]; ring
        _ = ‖v + b‖ := by rw [huv, one_mul]
    show ‖v + b‖⁻¹ = d⁻¹ * ‖v‖⁻¹
    rw [← hd_mul, mul_inv]
  set τ : ℝ := u * ‖b‖
  set s : ℝ := u ^ 2 * ⟪v, b⟫
  have hτ_nn : 0 ≤ τ := mul_nonneg hu_pos.le (norm_nonneg b)
  have hτ_le : τ ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hb hu_pos.le
    calc τ ≤ u * ((1 / 4 : ℝ) * ‖v‖) := h1
      _ = (1 / 4 : ℝ) * (u * ‖v‖) := by ring
      _ = 1 / 4 := by rw [huv]; ring
  have hd_sq : d ^ 2 = 1 + 2 * s + τ ^ 2 := by
    have hsq : u ^ 2 * ‖v‖ ^ 2 = 1 := by
      calc u ^ 2 * ‖v‖ ^ 2 = (u * ‖v‖) ^ 2 := by ring
        _ = 1 := by rw [huv]; norm_num
    have h1 : d ^ 2 = u ^ 2 * ‖v + b‖ ^ 2 := by dsimp only [d]; ring
    rw [h1, norm_add_sq_real]
    dsimp only [s, τ]
    linear_combination hsq
  have hs_le : |s| ≤ τ := by
    have hcs : |⟪v, b⟫| ≤ ‖v‖ * ‖b‖ := abs_real_inner_le_norm v b
    dsimp only [s, τ]
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc u ^ 2 * |⟪v, b⟫| ≤ u ^ 2 * (‖v‖ * ‖b‖) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg u)
      _ = (u * ‖v‖) * (u * ‖b‖) := by ring
      _ = u * ‖b‖ := by rw [huv, one_mul]
  obtain ⟨hterm2, hterm1⟩ := scalar_inv_cube_bounds d τ s hd_lo hd_hi hτ_nn hτ_le hd_sq hs_le
  set c1 : ℝ := u ^ 3 * (d⁻¹ ^ 3 - 1 + 3 * s)
  set c2 : ℝ := u ^ 3 * (d⁻¹ ^ 3 - 1)
  have hR_eq : (u' ^ 3) • (v + b) - (u ^ 3) • v - ((u ^ 3) • b - (3 * u ^ 5 * ⟪v, b⟫) • v) =
      c1 • v + c2 • b := by
    have hu'3 : u' ^ 3 = d⁻¹ ^ 3 * u ^ 3 := by rw [hu'_eq, mul_pow]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu'3, c1, c2, s]
    ring
  rw [hR_eq]
  have htri : ‖c1 • v + c2 • b‖ ≤ |c1| * ‖v‖ + |c2| * ‖b‖ := by
    calc ‖c1 • v + c2 • b‖ ≤ ‖c1 • v‖ + ‖c2 • b‖ := norm_add_le _ _
      _ = |c1| * ‖v‖ + |c2| * ‖b‖ := by simp only [norm_smul, Real.norm_eq_abs]
  have hc1_le : |c1| ≤ u ^ 3 * (58 * τ ^ 2) := by
    dsimp only [c1]
    rw [abs_mul, abs_of_pos (pow_pos hu_pos 3)]
    exact mul_le_mul_of_nonneg_left hterm1 (pow_pos hu_pos 3).le
  have hc2_le : |c2| ≤ u ^ 3 * (13 * τ) := by
    dsimp only [c2]
    rw [abs_mul, abs_of_pos (pow_pos hu_pos 3)]
    exact mul_le_mul_of_nonneg_left hterm2 (pow_pos hu_pos 3).le
  have h1 : |c1| * ‖v‖ ≤ 58 * u ^ 4 * ‖b‖ ^ 2 := by
    calc |c1| * ‖v‖ ≤ u ^ 3 * (58 * τ ^ 2) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hc1_le (norm_nonneg v)
      _ = 58 * (u * ‖v‖) * u ^ 4 * ‖b‖ ^ 2 := by dsimp only [τ]; ring
      _ = 58 * u ^ 4 * ‖b‖ ^ 2 := by rw [huv]; ring
  have h2 : |c2| * ‖b‖ ≤ 13 * u ^ 4 * ‖b‖ ^ 2 := by
    calc |c2| * ‖b‖ ≤ u ^ 3 * (13 * τ) * ‖b‖ :=
          mul_le_mul_of_nonneg_right hc2_le (norm_nonneg b)
      _ = 13 * u ^ 4 * ‖b‖ ^ 2 := by dsimp only [τ]; ring
  have hnn : 0 ≤ u ^ 4 * ‖b‖ ^ 2 := by positivity
  linarith

private lemma mulVecLp_hess_eq_sum {n : ℕ} (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) (x b : EuclideanSpace ℝ (Fin 3)) :
    let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c =>
      (if r = c then ∑ j, q j * u j ^ 3 else 0) -
      3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))
    mulVecLp M b = ∑ j : Fin n, q j • ((u j ^ 3) • b - (3 * u j ^ 5 * ⟪x - a j, b⟫) • (x - a j)) := by
  intro u M
  ext i
  have hsum_apply : ∀ (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s' hj ih => simp [Finset.sum_cons]
  rw [hsum_apply]
  simp only [mulVecLp, M, Matrix.of_apply, WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, inner_eq_sum3]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;>
  · simp [Fin.sum_univ_three, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2

open OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2
open scoped RealInnerProductSpace BigOperators

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hn q a U r κ ha hq hU F ρ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmain : ∀ x ∈ U,
      let A : ℝ := ∑ j, |q j| * ‖x - a j‖⁻¹ ^ 2
      0 < ρ x ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), ‖y - x‖ ≤ 2 * ρ x →
        (∀ j, 3 / 4 * ‖x - a j‖ ≤ ‖y - a j‖ ∧ ‖y - a j‖ ≤ 5 / 4 * ‖x - a j‖) ∧
        A / (2 * κ x * r x) * ‖y - x‖ ≤ ‖F y‖) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), ‖y - x‖ = ρ x →
        A / (640 * κ x ^ 2) ≤ ‖F y‖) := by
    intro x hx A
    obtain ⟨hx1, hFx, hrx_pos, hrx_le, hκ_ge, hcond⟩ := hU x hx
    have hκ_pos : 0 < κ x := by linarith
    have hρ_pos : 0 < ρ x := by
      dsimp only [ρ]
      positivity
    have hdist_pos : ∀ j : Fin n, 0 < ‖x - a j‖ := fun j => lt_of_lt_of_le hrx_pos (hrx_le j)
    have h2ρ : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y - x‖ ≤ 2 * ρ x →
        (∀ j, 3 / 4 * ‖x - a j‖ ≤ ‖y - a j‖ ∧ ‖y - a j‖ ≤ 5 / 4 * ‖x - a j‖) ∧
        A / (2 * κ x * r x) * ‖y - x‖ ≤ ‖F y‖ := by
      intro y hy
      let b : EuclideanSpace ℝ (Fin 3) := y - x
      have hb_le_rx : ‖b‖ ≤ r x / (160 * κ x) := by
        calc ‖b‖ ≤ 2 * ρ x := hy
          _ = r x / (160 * κ x) := by dsimp only [ρ]; ring
      have hb_le_q : ∀ j : Fin n, ‖b‖ ≤ (1 / 4 : ℝ) * ‖x - a j‖ := by
        intro j
        have h1 : r x / (160 * κ x) ≤ (1 / 4 : ℝ) * r x := by
          rw [div_le_iff₀ (by positivity : 0 < 160 * κ x)]
          nlinarith
        have h2 : (1 / 4 : ℝ) * r x ≤ (1 / 4 : ℝ) * ‖x - a j‖ := by linarith [hrx_le j]
        linarith
      have hterm : ∀ j : Fin n,
          (3 / 4 : ℝ) * ‖x - a j‖ ≤ ‖y - a j‖ ∧ ‖y - a j‖ ≤ (5 / 4 : ℝ) * ‖x - a j‖ ∧
          ‖(‖y - a j‖⁻¹ ^ 3) • (y - a j) - (‖x - a j‖⁻¹ ^ 3) • (x - a j) -
            ((‖x - a j‖⁻¹ ^ 3) • b - (3 * ‖x - a j‖⁻¹ ^ 5 * ⟪x - a j, b⟫) • (x - a j))‖ ≤
            80 * ‖x - a j‖⁻¹ ^ 4 * ‖b‖ ^ 2 := by
        intro j
        have hya : (x - a j) + b = y - a j := by
          dsimp only [b]
          abel
        have hk := kernel_remainder_bound (x - a j) b (hdist_pos j) (hb_le_q j)
        simpa only [hya] using hk
      refine ⟨fun j => ⟨(hterm j).1, (hterm j).2.1⟩, ?_⟩
      let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r' c' =>
        (if r' = c' then ∑ j, q j * u j ^ 3 else 0) -
        3 * ∑ j, q j * u j ^ 5 * (x r' - a j r') * (x c' - a j c'))
      have hFx' : F x = 0 := hFx
      have hdiff : F y - mulVecLp M b =
          ∑ j : Fin n, q j • ((‖y - a j‖⁻¹ ^ 3) • (y - a j) - (u j ^ 3) • (x - a j) -
            ((u j ^ 3) • b - (3 * u j ^ 5 * ⟪x - a j, b⟫) • (x - a j))) := by
        rw [show F y - mulVecLp M b = F y - F x - mulVecLp M b by rw [hFx', sub_zero]]
        rw [mulVecLp_hess_eq_sum q a x b]
        dsimp only [F, u]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [smul_sub, smul_smul]
      have hrem : ‖F y - mulVecLp M b‖ ≤ 80 * (A / r x ^ 2) * ‖b‖ ^ 2 := by
        rw [hdiff]
        calc ‖∑ j : Fin n, q j • ((‖y - a j‖⁻¹ ^ 3) • (y - a j) - (u j ^ 3) • (x - a j) -
              ((u j ^ 3) • b - (3 * u j ^ 5 * ⟪x - a j, b⟫) • (x - a j)))‖
            ≤ ∑ j : Fin n, ‖q j • ((‖y - a j‖⁻¹ ^ 3) • (y - a j) - (u j ^ 3) • (x - a j) -
                ((u j ^ 3) • b - (3 * u j ^ 5 * ⟪x - a j, b⟫) • (x - a j)))‖ :=
              norm_sum_le _ _
          _ = ∑ j : Fin n, |q j| * ‖(‖y - a j‖⁻¹ ^ 3) • (y - a j) - (u j ^ 3) • (x - a j) -
                ((u j ^ 3) • b - (3 * u j ^ 5 * ⟪x - a j, b⟫) • (x - a j))‖ := by
              refine Finset.sum_congr rfl (fun j _ => by rw [norm_smul, Real.norm_eq_abs])
          _ ≤ ∑ j : Fin n, |q j| * (80 * u j ^ 4 * ‖b‖ ^ 2) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact mul_le_mul_of_nonneg_left (hterm j).2.2 (abs_nonneg _)
          _ ≤ ∑ j : Fin n, 80 * (|q j| * u j ^ 2 / r x ^ 2) * ‖b‖ ^ 2 := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have huj : u j ≤ (r x)⁻¹ := inv_anti₀ hrx_pos (hrx_le j)
              have huj2 : u j ^ 2 ≤ (r x ^ 2)⁻¹ := by
                have h1 : u j ^ 2 ≤ (r x)⁻¹ ^ 2 :=
                  pow_le_pow_left₀ (inv_nonneg.mpr (hdist_pos j).le) huj 2
                simpa [inv_pow] using h1
              have hrewrite : |q j| * (80 * u j ^ 4 * ‖b‖ ^ 2) =
                  80 * (|q j| * u j ^ 2) * u j ^ 2 * ‖b‖ ^ 2 := by ring
              have hrewrite2 : 80 * (|q j| * u j ^ 2 / r x ^ 2) * ‖b‖ ^ 2 =
                  80 * (|q j| * u j ^ 2) * (r x ^ 2)⁻¹ * ‖b‖ ^ 2 := by rw [div_eq_mul_inv]; ring
              rw [hrewrite, hrewrite2]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left huj2 (by positivity)) (sq_nonneg _)
          _ = 80 * (A / r x ^ 2) * ‖b‖ ^ 2 := by
              dsimp only [A, u]
              rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => by rw [div_eq_mul_inv])
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => by positivity)
      have hrem2 : ‖F y - mulVecLp M b‖ ≤ A / (2 * κ x * r x) * ‖b‖ := by
        calc ‖F y - mulVecLp M b‖
            ≤ 80 * (A / r x ^ 2) * ‖b‖ ^ 2 := hrem
          _ = 80 * (A / r x ^ 2) * ‖b‖ * ‖b‖ := by ring
          _ ≤ 80 * (A / r x ^ 2) * (r x / (160 * κ x)) * ‖b‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb_le_rx (by positivity)) (norm_nonneg b)
          _ = A / (2 * κ x * r x) * ‖b‖ := by
              field_simp [hrx_pos.ne', hκ_pos.ne']
              ring
      have hlin : A / (κ x * r x) * ‖b‖ ≤ ‖mulVecLp M b‖ := by
        have h1 : A * ‖b‖ ≤ κ x * r x * ‖mulVecLp M b‖ := hcond b
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hκ_pos hrx_pos)]
        linarith
      have hrev : ‖mulVecLp M b‖ - ‖F y - mulVecLp M b‖ ≤ ‖F y‖ := by
        have htri : ‖mulVecLp M b‖ ≤ ‖F y‖ + ‖F y - mulVecLp M b‖ := by
          calc ‖mulVecLp M b‖ = ‖F y - (F y - mulVecLp M b)‖ := by abel_nf
            _ ≤ ‖F y‖ + ‖F y - mulVecLp M b‖ := norm_sub_le _ _
        linarith
      have hhalf : A / (κ x * r x) * ‖b‖ - A / (2 * κ x * r x) * ‖b‖ =
          A / (2 * κ x * r x) * ‖b‖ := by
        field_simp [hrx_pos.ne', hκ_pos.ne']
        ring
      linarith
    refine ⟨hρ_pos, h2ρ, ?_⟩
    intro y hy
    have hy2 : ‖y - x‖ ≤ 2 * ρ x := by linarith
    have hlow := (h2ρ y hy2).2
    rw [hy] at hlow
    have heq : A / (2 * κ x * r x) * ρ x = A / (640 * κ x ^ 2) := by
      dsimp only [ρ]
      field_simp [hrx_pos.ne', hκ_pos.ne']
      ring
    linarith
  refine ⟨hmain, ?_⟩
  intro x hx y hy hne_xy
  by_contra hle
  have hle' : ‖x - y‖ ≤ ρ x + ρ y := le_of_not_gt hle
  have hA_pos : ∀ z ∈ U, 0 < ∑ j : Fin n, |q j| * ‖z - a j‖⁻¹ ^ 2 := by
    intro z hz
    have hrz : 0 < r z := (hU z hz).2.2.1
    have hrz_le : ∀ j, r z ≤ ‖z - a j‖ := (hU z hz).2.2.2.1
    refine Finset.sum_pos (fun j _ => ?_) hne
    have hzj : 0 < ‖z - a j‖ := lt_of_lt_of_le hrz (hrz_le j)
    exact mul_pos (abs_pos.mpr (hq j)) (pow_pos (inv_pos.mpr hzj) 2)
  rcases le_total (ρ y) (ρ x) with hρ_le | hρ_le
  · have hdist : ‖y - x‖ ≤ 2 * ρ x := by
      rw [norm_sub_rev]
      linarith
    have hlow := ((hmain x hx).2.1 y hdist).2
    have hFy : F y = 0 := (hU y hy).2.1
    rw [hFy, norm_zero] at hlow
    have hAx : 0 < ∑ j : Fin n, |q j| * ‖x - a j‖⁻¹ ^ 2 := hA_pos x hx
    have hrx : 0 < r x := (hU x hx).2.2.1
    have hκx : 0 < κ x := by linarith [(hU x hx).2.2.2.2.1]
    have hynx : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_xy.symm)
    have hpos : 0 < (∑ j : Fin n, |q j| * ‖x - a j‖⁻¹ ^ 2) / (2 * κ x * r x) * ‖y - x‖ :=
      mul_pos (div_pos hAx (by positivity)) hynx
    exact not_lt_of_ge hlow hpos
  · have hdist : ‖x - y‖ ≤ 2 * ρ y := by linarith
    have hlow := ((hmain y hy).2.1 x hdist).2
    have hFx : F x = 0 := (hU x hx).2.1
    rw [hFx, norm_zero] at hlow
    have hAy : 0 < ∑ j : Fin n, |q j| * ‖y - a j‖⁻¹ ^ 2 := hA_pos y hy
    have hry : 0 < r y := (hU y hy).2.2.1
    have hκy : 0 < κ y := by linarith [(hU y hy).2.2.2.2.1]
    have hxny : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_xy)
    have hpos : 0 < (∑ j : Fin n, |q j| * ‖y - a j‖⁻¹ ^ 2) / (2 * κ y * r y) * ‖x - y‖ :=
      mul_pos (div_pos hAy (by positivity)) hxny
    exact not_lt_of_ge hlow hpos
