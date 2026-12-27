import OMAReductions.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1
import Mathlib

/-!
# Proof of quantum-zhang-yeung-inequality-von-neumann-entropy.R1.H1

Proves the quantum Zhang-Yeung inequality whenever at least one of the four
subsystems `A, B, C, D` (indexed `0, 1, 2, 3`) is trivial (`d k = 1`).

The proof establishes Strong Subadditivity of von Neumann entropy
  `S(X ∪ Y ∪ Z) + S(Z) ≤ S(X ∪ Z) + S(Y ∪ Z)`
for disjoint `X, Y, Z` from scratch using:
1. The exact scalar integral
   `a * (log a - log b) = ∫ t in Set.Ioi 0, a * (a - b) / ((a + t * b) * (1 + t))`
   for `a, b > 0`.
2. The matrix quadratic form identity
   `∑ i j, |⟨u i, v j⟩|^2 * a i * (a i - b j) / ((a i + t * b j) * (1 + t))`
   `= (1 / t) * (Re Tr(A * X) - Tr(A) / (1 + t))` where `A * X + t * X * B = A`.
3. Variational convexity of `(A, B) ↦ Re Tr(A * (L_A + t R_B)⁻¹ A)` for `A, B > 0`
   (completing the square with `Re Tr(Zᴴ * A * Z) ≥ 0` and `Re Tr(Zᴴ * Z * B) ≥ 0`),
   yielding joint convexity of quantum relative entropy `D(A ‖ B)`.
4. Discrete Weyl-Heisenberg twirling on subsystem `X` to prove monotonicity under
   partial trace and hence SSA for strictly positive density matrices.
5. Diagonal perturbation `ρ_ε = (1 - ε) ρ + ε (I / d)` (which commutes with every
   marginal of `ρ`) to pass to general positive semidefinite density matrices.
6. Exact decomposition of the four degenerate cases:
   - `d 2 = 1` or `d 3 = 1`: `LHS = 0 ≤ I(A:B) + I(A:CD)`;
   - `d 0 = 1`: `RHS - LHS = I(C:D) + I(C:D|B) ≥ 0`;
   - `d 1 = 1`: `RHS - LHS = 2 * I(C:D|A) + I(A:D|C) + I(A:C|D) ≥ 0`.
-/

namespace OMA.P_quantum_zhang_yeung_inequality_von_neumann_entropy_R1_H1

open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
open Matrix MeasureTheory
open scoped ComplexOrder BigOperators Matrix

/-! ## Section 1: Scalar integral representation of `a * (log a - log b)` -/

private lemma scalar_rel_ent_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => a * (a - b) / ((a + t * b) * (1 + t))) (Set.Ioi 0) := by
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < a + t * b := fun t ht => by
    have : 0 < t := ht; positivity
  have h2 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < 1 + t := fun t ht => by
    have : 0 < t := ht; positivity
  have hcont : ContinuousOn (fun t : ℝ => a * (a - b) / ((a + t * b) * (1 + t))) (Set.Ioi 0) := by
    refine continuousOn_const.div ?_ (fun t ht => mul_ne_zero (h1 t ht).ne' (h2 t ht).ne')
    exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).mul
      (continuousOn_const.add continuousOn_id)
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  have hdom : IntegrableOn (fun t : ℝ => (|a * (a - b)| / c) / (1 + t) ^ 2) (Set.Ioi 0) := by
    have hshift : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have hbase : IntegrableOn (fun t : ℝ => (1 + t) ^ (-2 : ℝ)) (Set.Ioi 0) := by
      have h1_ind : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ (-2 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hshift
      have h2_ind : Integrable (fun t : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ (-2 : ℝ)) (t + 1)) volume :=
        h1_ind.comp_add_right 1
      have hset : (fun t : ℝ => t + 1) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi 0 := by
        ext t; simp [Set.mem_Ioi]
      have h3_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => (t + 1) ^ (-2 : ℝ))) volume := by
        refine h2_ind.congr (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : (0 : ℝ) < t
        · simp [Set.indicator_of_mem (show t + 1 ∈ Set.Ioi (1 : ℝ) from by change (1 : ℝ) < t + 1; linarith),
                Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
        · simp [Set.indicator_of_notMem (show t + 1 ∉ Set.Ioi (1 : ℝ) by simp; linarith),
                Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht)]
      have h4 := (integrable_indicator_iff measurableSet_Ioi).mp h3_ind
      exact h4.congr_fun (fun t _ => by rw [add_comm]) measurableSet_Ioi
    refine IntegrableOn.congr_fun (hbase.const_mul (|a * (a - b)| / c)) (fun t ht => ?_) measurableSet_Ioi
    have htp : 0 < 1 + t := h2 t ht
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htp.le, Real.rpow_natCast]
    ring
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hp1 : 0 < a + t * b := h1 t ht
  have hp2 : 0 < 1 + t := h2 t ht
  have hlb : c * (1 + t) ≤ a + t * b := by
    have ha_ge : c ≤ a := min_le_left a b
    have hb_ge : c ≤ b := min_le_right a b
    nlinarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hp1 hp2)]
  have hle : c * (1 + t) ^ 2 ≤ (a + t * b) * (1 + t) := by nlinarith
  rw [div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle

private lemma scalar_rel_ent_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), a * (a - b) / ((a + t * b) * (1 + t)) =
      a * (Real.log a - Real.log b) := by
  let F : ℝ → ℝ := fun t => a * (Real.log (1 + t) - Real.log (a + t * b))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (a * (a - b) / ((a + t * b) * (1 + t))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hp1 : 0 < 1 + t := by linarith
    have hp2 : 0 < a + t * b := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h := (hasDerivAt_id t).const_add 1
      simpa using h.log hp1.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (a + x * b)) (b / (a + t * b)) t := by
      have h : HasDerivAt (fun x : ℝ => a + x * b) b t := by
        simpa using ((hasDerivAt_id t).mul_const b).const_add a
      simpa using h.log hp2.ne'
    have hd := (hd1.sub hd2).const_mul a
    refine hd.congr_deriv ?_
    rw [div_sub_div _ _ hp1.ne' hp2.ne']
    field_simp [hp1.ne', hp2.ne']
    ring
  have hlim : Filter.Tendsto F Filter.atTop (nhds (-a * Real.log b)) := by
    have hrat : Filter.Tendsto (fun t : ℝ => (1 + t) / (a + t * b)) Filter.atTop (nhds (1 / b)) := by
      have hnum : Filter.Tendsto (fun t : ℝ => t⁻¹ + 1) Filter.atTop (nhds (0 + 1)) :=
        tendsto_inv_atTop_zero.add tendsto_const_nhds
      have hden : Filter.Tendsto (fun t : ℝ => a * t⁻¹ + b) Filter.atTop (nhds (a * 0 + b)) :=
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds
      have hdiv := hnum.div hden (by linarith)
      simp only [zero_add, mul_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have h1t : (t : ℝ) ≠ 0 := ht.ne'
      change (t⁻¹ + 1) / (a * t⁻¹ + b) = (1 + t) / (a + t * b)
      field_simp [h1t]
    have hlog := (Real.continuousAt_log (div_pos one_pos hb).ne').tendsto.comp hrat
    have hmul := hlog.const_mul a
    have hval : a * Real.log (1 / b) = -a * Real.log b := by
      rw [one_div, Real.log_inv]; ring
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hp1 : 0 < 1 + t := by linarith
    have hp2 : 0 < a + t * b := by positivity
    dsimp only [F, Function.comp_apply]
    rw [Real.log_div hp1.ne' hp2.ne']
  have h0 : F 0 = -a * Real.log a := by
    dsimp only [F]
    simp [Real.log_one]
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hca : ContinuousAt F 0 := by
      dsimp only [F]
      refine continuousAt_const.mul (((Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.add continuousAt_id)).sub ?_)
      exact (Real.continuousAt_log (by simpa using ha.ne')).comp
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    exact hca.continuousWithinAt
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    (scalar_rel_ent_integrable ha hb) hlim
  rw [hint, h0]
  ring

/-! ## Section 2: Relative entropy and joint convexity for positive definite matrices -/

private noncomputable def relEnt {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : ℝ := by
  classical
  exact if hA : A.IsHermitian then
    if hB : B.IsHermitian then
      ∑ i : ι, ∑ j : ι,
        ‖∑ k : ι, star (hA.eigenvectorBasis i k) * hB.eigenvectorBasis j k‖ ^ 2 *
          (hA.eigenvalues i * (Real.log (hA.eigenvalues i) - Real.log (hB.eigenvalues j)))
    else 0
  else 0

private lemma inner_prod_sum_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    (b1 b2 : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i : ι) :
    ∑ j : ι, ‖∑ k : ι, star (b1 i k) * b2 j k‖ ^ 2 = 1 := by
  have h := b2.sum_sq_norm_inner_right (b1 i)
  have hnorm : ‖b1 i‖ ^ 2 = 1 := by rw [b1.orthonormal.1 i]; norm_num
  rw [hnorm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq : inner ℂ (b2 j) (b1 i) = star (∑ k : ι, star (b1 i k) * b2 j k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [heq, norm_star]

private lemma inner_prod_sum_sq_left {ι : Type} [Fintype ι] [DecidableEq ι]
    (b1 b2 : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j : ι) :
    ∑ i : ι, ‖∑ k : ι, star (b1 i k) * b2 j k‖ ^ 2 = 1 := by
  have h := b1.sum_sq_norm_inner_right (b2 j)
  have hnorm : ‖b2 j‖ ^ 2 = 1 := by rw [b2.orthonormal.1 j]; norm_num
  rw [hnorm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  congr 2
  refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]

private lemma relEnt_eq_neg_vnEntropy_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    relEnt A B = -vnEntropy A -
      ∑ i : ι, ∑ j : ι,
        ‖∑ k : ι, star (hA.eigenvectorBasis i k) * hB.eigenvectorBasis j k‖ ^ 2 *
          (hA.eigenvalues i * Real.log (hB.eigenvalues j)) := by
  unfold relEnt vnEntropy
  simp only [hA, hB, ↓reduceDIte]
  have hsplit : ∀ i j : ι,
      ‖∑ k : ι, star (hA.eigenvectorBasis i k) * hB.eigenvectorBasis j k‖ ^ 2 *
        (hA.eigenvalues i * (Real.log (hA.eigenvalues i) - Real.log (hB.eigenvalues j))) =
      ‖∑ k : ι, star (hA.eigenvectorBasis i k) * hB.eigenvectorBasis j k‖ ^ 2 *
        (hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
      ‖∑ k : ι, star (hA.eigenvectorBasis i k) * hB.eigenvectorBasis j k‖ ^ 2 *
        (hA.eigenvalues i * Real.log (hB.eigenvalues j)) := fun i j => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hfirst :
      ∑ i : ι, ∑ j : ι,
        ‖∑ k : ι, star (hA.eigenvectorBasis i k) * hB.eigenvectorBasis j k‖ ^ 2 *
          (hA.eigenvalues i * Real.log (hA.eigenvalues i)) =
      -∑ i : ι, Real.negMulLog (hA.eigenvalues i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, inner_prod_sum_sq hA.eigenvectorBasis hB.eigenvectorBasis i, one_mul]
    simp [Real.negMulLog]
  rw [hfirst]

private lemma relEnt_integral_rep {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    relEnt A B = ∫ t in Set.Ioi (0 : ℝ),
      ∑ i : ι, ∑ j : ι,
        ‖∑ k : ι, star (hA.isHermitian.eigenvectorBasis i k) *
          hB.isHermitian.eigenvectorBasis j k‖ ^ 2 *
          (hA.isHermitian.eigenvalues i *
            (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) /
            ((hA.isHermitian.eigenvalues i + t * hB.isHermitian.eigenvalues j) * (1 + t))) := by
  have hAh := hA.isHermitian
  have hBh := hB.isHermitian
  unfold relEnt
  simp only [hAh, hBh, ↓reduceDIte]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul,
        scalar_rel_ent_integral (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)]
    · intro j _
      exact (scalar_rel_ent_integrable (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      (scalar_rel_ent_integrable (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).const_mul _

private noncomputable def hsRe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) : ℝ :=
  ((Xᴴ * Y).trace).re

private lemma hsRe_add_left {ι : Type*} [Fintype ι] [DecidableEq ι] (X1 X2 Y : Matrix ι ι ℂ) :
    hsRe (X1 + X2) Y = hsRe X1 Y + hsRe X2 Y := by
  simp [hsRe, conjTranspose_add, add_mul, Matrix.trace_add]

private lemma hsRe_sum_right {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (X : Matrix ι ι ℂ) (Y : α → Matrix ι ι ℂ) :
    hsRe X (∑ k ∈ s, Y k) = ∑ k ∈ s, hsRe X (Y k) := by
  simp [hsRe, Finset.mul_sum, Matrix.trace_sum]

private lemma trace_conj_mul_psd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (Z : Matrix ι ι ℂ) :
    0 ≤ ((Zᴴ * A * Z).trace).re := by
  have h := (hA.conjTranspose_mul_mul_same Z).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

private lemma trace_mul_psd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (Z : Matrix ι ι ℂ) :
    0 ≤ ((Zᴴ * Z * B).trace).re := by
  have hcyc : (Zᴴ * Z * B).trace = (Z * B * Zᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hcyc]
  have h := hB.mul_mul_conjTranspose_same Z
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

private lemma quad_form_identity {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 < t) :
    ∃ X : Matrix ι ι ℂ,
      A * X + (t : ℂ) • (X * B) = A ∧
      (1 / t) * (hsRe A X - (A.trace).re / (1 + t)) =
        ∑ i : ι, ∑ j : ι,
          ‖∑ k : ι, star (hA.isHermitian.eigenvectorBasis i k) *
            hB.isHermitian.eigenvectorBasis j k‖ ^ 2 *
            (hA.isHermitian.eigenvalues i *
              (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) /
              ((hA.isHermitian.eigenvalues i + t * hB.isHermitian.eigenvalues j) * (1 + t))) := by
  let hAh := hA.isHermitian
  let hBh := hB.isHermitian
  let UA : Matrix ι ι ℂ := hAh.eigenvectorUnitary
  let UB : Matrix ι ι ℂ := hBh.eigenvectorUnitary
  let a : ι → ℝ := hAh.eigenvalues
  let b : ι → ℝ := hBh.eigenvalues
  let W : Matrix ι ι ℂ := UAᴴ * UB
  have hW_entry : ∀ i j : ι, W i j =
      ∑ k : ι, star (hAh.eigenvectorBasis i k) * hBh.eigenvectorBasis j k := by
    intro i j
    simp [W, UA, UB, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let Xhat : Matrix ι ι ℂ := Matrix.of fun i j =>
    ((a i / (a i + t * b j) : ℝ) : ℂ) * W i j
  let X : Matrix ι ι ℂ := UA * Xhat * UBᴴ
  have hUA_mul : UA * UAᴴ = 1 := hAh.eigenvectorUnitary.2.2
  have hUA_hmul : UAᴴ * UA = 1 := hAh.eigenvectorUnitary.2.1
  have hUB_mul : UB * UBᴴ = 1 := hBh.eigenvectorUnitary.2.2
  have hUB_hmul : UBᴴ * UB = 1 := hBh.eigenvectorUnitary.2.1
  have hAspec : A = UA * diagonal (fun i => (a i : ℂ)) * UAᴴ := by
    simpa [UA, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hAh.spectral_theorem
  have hBspec : B = UB * diagonal (fun j => (b j : ℂ)) * UBᴴ := by
    simpa [UB, b, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hBh.spectral_theorem
  have hlin : A * X + (t : ℂ) • (X * B) = A := by
    have h1 : A * X = UA * (diagonal (fun i => (a i : ℂ)) * Xhat) * UBᴴ := by
      calc A * X = UA * diagonal (fun i => (a i : ℂ)) * (UAᴴ * UA) * Xhat * UBᴴ := by
            rw [hAspec]; simp [X, Matrix.mul_assoc]
        _ = UA * (diagonal (fun i => (a i : ℂ)) * Xhat) * UBᴴ := by
            rw [hUA_hmul]; simp [Matrix.mul_assoc]
    have h2 : X * B = UA * (Xhat * diagonal (fun j => (b j : ℂ))) * UBᴴ := by
      calc X * B = UA * Xhat * (UBᴴ * UB) * diagonal (fun j => (b j : ℂ)) * UBᴴ := by
            rw [hBspec]; simp [X, Matrix.mul_assoc]
        _ = UA * (Xhat * diagonal (fun j => (b j : ℂ))) * UBᴴ := by
            rw [hUB_hmul]; simp [Matrix.mul_assoc]
    have hmid : diagonal (fun i => (a i : ℂ)) * Xhat +
        (t : ℂ) • (Xhat * diagonal (fun j => (b j : ℂ))) =
        diagonal (fun i => (a i : ℂ)) * W := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Xhat, Matrix.of_apply]
      have hden : (a i + t * b j : ℝ) ≠ 0 := by
        have := hA.eigenvalues_pos i; have := hB.eigenvalues_pos j; positivity
      have hdC : ((a i : ℂ) + (t : ℂ) * (b j : ℂ)) ≠ 0 := by exact_mod_cast hden
      push_cast
      field_simp [hdC]
    calc A * X + (t : ℂ) • (X * B)
        = UA * (diagonal (fun i => (a i : ℂ)) * Xhat +
            (t : ℂ) • (Xhat * diagonal (fun j => (b j : ℂ)))) * UBᴴ := by
          rw [h1, h2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = UA * (diagonal (fun i => (a i : ℂ)) * W) * UBᴴ := by rw [hmid]
      _ = UA * diagonal (fun i => (a i : ℂ)) * UAᴴ * (UB * UBᴴ) := by
          simp [W, Matrix.mul_assoc]
      _ = A := by rw [hUB_mul, Matrix.mul_one, ← hAspec]
  have htr_AX : hsRe A X =
      ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * (a i ^ 2 / (a i + t * b j)) := by
    have hc : (Aᴴ * X).trace = ∑ i : ι, ∑ j : ι,
        ((‖W i j‖ ^ 2 * (a i ^ 2 / (a i + t * b j)) : ℝ) : ℂ) := by
      rw [hAh.eq, hAspec]
      calc (UA * diagonal (fun i => (a i : ℂ)) * UAᴴ * (UA * Xhat * UBᴴ)).trace
          = (UA * (diagonal (fun i => (a i : ℂ)) * (UAᴴ * UA) * Xhat) * UBᴴ).trace := by
            simp [Matrix.mul_assoc]
        _ = (UBᴴ * UA * (diagonal (fun i => (a i : ℂ)) * Xhat)).trace := by
            rw [hUA_hmul, Matrix.mul_one, Matrix.trace_mul_cycle]
        _ = (Wᴴ * (diagonal (fun i => (a i : ℂ)) * Xhat)).trace := by
            simp [W, conjTranspose_mul]
        _ = ∑ i : ι, ∑ j : ι, star (W i j) * ((a i : ℂ) * Xhat i j) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
            exact Finset.sum_comm
        _ = ∑ i : ι, ∑ j : ι, ((‖W i j‖ ^ 2 * (a i ^ 2 / (a i + t * b j)) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Xhat, Matrix.of_apply]
            have hconj : star (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc star (W i j) * ((a i : ℂ) * (((a i / (a i + t * b j) : ℝ) : ℂ) * W i j))
                = (star (W i j) * W i j) * ((a i : ℂ) * ((a i / (a i + t * b j) : ℝ) : ℂ)) := by ring
              _ = ((‖W i j‖ ^ 2 : ℝ) : ℂ) * ((a i : ℂ) * ((a i / (a i + t * b j) : ℝ) : ℂ)) := by
                rw [hconj]
              _ = ((‖W i j‖ ^ 2 * (a i ^ 2 / (a i + t * b j)) : ℝ) : ℂ) := by
                push_cast; ring
    unfold hsRe
    rw [hc]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have htr_A : (A.trace).re = ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * a i := by
    have htr1 : (A.trace).re = ∑ i : ι, a i := by
      rw [hAspec, Matrix.trace_mul_cycle, hUA_hmul, Matrix.one_mul, Matrix.trace_diagonal]
      simp
    rw [htr1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    have h1 : ∑ j : ι, ‖W i j‖ ^ 2 = 1 := by
      simp_rw [hW_entry]
      exact inner_prod_sum_sq hAh.eigenvectorBasis hBh.eigenvectorBasis i
    rw [h1, one_mul]
  refine ⟨X, hlin, ?_⟩
  rw [htr_AX, htr_A, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hW_entry]
  have hd : 0 < a i + t * b j := by
    have := hA.eigenvalues_pos i; have := hB.eigenvalues_pos j; positivity
  have ht1 : 0 < 1 + t := by linarith
  dsimp only [a, b] at hd ⊢
  field_simp [ht.ne', hd.ne', ht1.ne']
  ring

private lemma hsRe_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (X : Matrix ι ι ℂ) :
    hsRe A X = hsRe X A := by
  unfold hsRe
  have h : (Xᴴ * A).trace = star ((Aᴴ * X).trace) := by
    have hM : (Aᴴ * X)ᴴ = Xᴴ * A := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← hM, Matrix.trace_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma hsRe_mul_left_selfAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (X Y : Matrix ι ι ℂ) :
    hsRe X (A * Y) = hsRe (A * X) Y := by
  unfold hsRe
  rw [conjTranspose_mul, hA.eq, Matrix.mul_assoc]

private lemma hsRe_mul_right_selfAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (X Y : Matrix ι ι ℂ) :
    hsRe X (Y * B) = hsRe (X * B) Y := by
  unfold hsRe
  rw [conjTranspose_mul, hB.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]

private lemma sylvester_unique {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 < t)
    {Z : Matrix ι ι ℂ} (hZ : A * Z + (t : ℂ) • (Z * B) = 0) : Z = 0 := by
  have hpos : hsRe Z (A * Z + (t : ℂ) • (Z * B)) = 0 := by
    rw [hZ]; simp [hsRe]
  rw [hsRe, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    Matrix.mul_smul, Matrix.trace_smul] at hpos
  have ht_re : ((t : ℂ) * (Zᴴ * (Z * B)).trace).re = t * ((Zᴴ * Z * B).trace).re := by
    simp [Complex.mul_re, Matrix.mul_assoc]
  have hsmul_re : ((t : ℂ) • (Zᴴ * (Z * B)).trace).re = t * ((Zᴴ * Z * B).trace).re := by
    change ((t : ℂ) * (Zᴴ * (Z * B)).trace).re = _; exact ht_re
  rw [hsmul_re] at hpos
  have h1 : 0 ≤ ((Zᴴ * (A * Z)).trace).re := by
    simpa [Matrix.mul_assoc] using trace_conj_mul_psd_nonneg hA.posSemidef Z
  have h2 : 0 ≤ ((Zᴴ * Z * B).trace).re := trace_mul_psd_nonneg hB.posSemidef Z
  have h1z : ((Zᴴ * A * Z).trace).re = 0 := by
    rw [Matrix.mul_assoc]; nlinarith
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let a : ι → ℝ := hA.isHermitian.eigenvalues
  let Y : Matrix ι ι ℂ := Uᴴ * Z
  have hspec : A = U * diagonal (fun i => (a i : ℂ)) * Uᴴ := by
    simpa [U, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.isHermitian.spectral_theorem
  have htr_eq : ((Zᴴ * A * Z).trace).re = ∑ i : ι, ∑ j : ι, ‖Y i j‖ ^ 2 * a i := by
    have hc : (Zᴴ * A * Z).trace = ∑ i : ι, ∑ j : ι, ((‖Y i j‖ ^ 2 * a i : ℝ) : ℂ) := by
      have hmul : Zᴴ * A * Z = Yᴴ * diagonal (fun i => (a i : ℂ)) * Y := by
        rw [hspec]; simp [Y, conjTranspose_mul, Matrix.mul_assoc]
      rw [hmul, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hconj : star (Y i j) * Y i j = ((‖Y i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (Y i j) * (a i : ℂ) * Y i j
          = (star (Y i j) * Y i j) * (a i : ℂ) := by ring
        _ = ((‖Y i j‖ ^ 2 * a i : ℝ) : ℂ) := by rw [hconj]; push_cast; ring
    rw [hc]; simp only [Complex.re_sum, Complex.ofReal_re]
  rw [htr_eq] at h1z
  have hY0 : Y = 0 := by
    ext i j
    have hi : ∑ j' : ι, ‖Y i j'‖ ^ 2 * a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ =>
          mul_nonneg (sq_nonneg _) (hA.eigenvalues_pos i').le)).mp h1z i (Finset.mem_univ i)
    have hj : ‖Y i j‖ ^ 2 * a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        mul_nonneg (sq_nonneg _) (hA.eigenvalues_pos i).le)).mp hi j (Finset.mem_univ j)
    have hns : ‖Y i j‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hj).resolve_right (hA.eigenvalues_pos i).ne'
    have hn : ‖Y i j‖ = 0 := by nlinarith
    exact norm_eq_zero.mp hn
  have hU : U * Uᴴ = 1 := hA.isHermitian.eigenvectorUnitary.2.2
  calc Z = (U * Uᴴ) * Z := by rw [hU, Matrix.one_mul]
    _ = U * Y := by simp [Y, Matrix.mul_assoc]
    _ = 0 := by rw [hY0, Matrix.mul_zero]

private noncomputable def relEntKernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ X : Matrix ι ι ℂ, A * X + (t : ℂ) • (X * B) = A then
    (1 / t) * (hsRe A h.choose - (A.trace).re / (1 + t))
  else 0

private lemma relEntKernel_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B X : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 < t)
    (hX : A * X + (t : ℂ) • (X * B) = A) :
    relEntKernel A B t = (1 / t) * (hsRe A X - (A.trace).re / (1 + t)) := by
  unfold relEntKernel
  have hex : ∃ Y : Matrix ι ι ℂ, A * Y + (t : ℂ) • (Y * B) = A := ⟨X, hX⟩
  simp only [hex, ↓reduceDIte]
  have hdiff : A * (hex.choose - X) + (t : ℂ) • ((hex.choose - X) * B) = 0 := by
    rw [mul_sub, sub_mul, smul_sub]
    calc A * hex.choose - A * X + ((t : ℂ) • (hex.choose * B) - (t : ℂ) • (X * B))
        = (A * hex.choose + (t : ℂ) • (hex.choose * B)) - (A * X + (t : ℂ) • (X * B)) := by abel
      _ = A - A := by rw [hex.choose_spec, hX]
      _ = 0 := sub_self A
  have heq : hex.choose = X := sub_eq_zero.mp (sylvester_unique hA hB ht hdiff)
  rw [heq]

private lemma relEnt_eq_integral_kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    relEnt A B = ∫ t in Set.Ioi (0 : ℝ), relEntKernel A B t ∧
      IntegrableOn (relEntKernel A B) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t =>
    ∑ i : ι, ∑ j : ι,
      ‖∑ k : ι, star (hA.isHermitian.eigenvectorBasis i k) *
        hB.isHermitian.eigenvectorBasis j k‖ ^ 2 *
        (hA.isHermitian.eigenvalues i *
          (hA.isHermitian.eigenvalues i - hB.isHermitian.eigenvalues j) /
          ((hA.isHermitian.eigenvalues i + t * hB.isHermitian.eigenvalues j) * (1 + t)))
  have hcongr : Set.EqOn (relEntKernel A B) g (Set.Ioi 0) := by
    intro t ht
    obtain ⟨X, hX, hval⟩ := quad_form_identity hA hB ht
    rw [relEntKernel_eq hA hB ht hX, hval]
  have hint_g : IntegrableOn g (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      (scalar_rel_ent_integrable (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)).const_mul _
  have hint_k : IntegrableOn (relEntKernel A B) (Set.Ioi 0) :=
    IntegrableOn.congr_fun hint_g hcongr.symm measurableSet_Ioi
  refine ⟨?_, hint_k⟩
  rw [relEnt_integral_rep hA hB]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hcongr ht).symm)

private lemma posDef_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hA : A.PosDef) (hU2 : U * Uᴴ = 1) :
    (U * A * Uᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, conjTranspose_mul, hA.isHermitian.eq, Matrix.mul_assoc],
    fun v hv => ?_⟩
  have hw : Uᴴ.mulVec v ≠ 0 := by
    intro hz; apply hv
    calc v = (U * Uᴴ).mulVec v := by rw [hU2, Matrix.one_mulVec]
      _ = U.mulVec (Uᴴ.mulVec v) := (Matrix.mulVec_mulVec v U Uᴴ).symm
      _ = 0 := by rw [hz, Matrix.mulVec_zero]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hw
  have heq : star v ⬝ᵥ (U * A * Uᴴ).mulVec v =
      star (Uᴴ.mulVec v) ⬝ᵥ A.mulVec (Uᴴ.mulVec v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    congr 1
    ext l
    simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Matrix.mulVec, mul_comm]
  rw [heq]; exact hpos

private lemma relEnt_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B U : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    relEnt (U * A * Uᴴ) (U * B * Uᴴ) = relEnt A B := by
  have hAU := posDef_conj_unitary hA hU2
  have hBU := posDef_conj_unitary hB hU2
  rw [(relEnt_eq_integral_kernel hAU hBU).1, (relEnt_eq_integral_kernel hA hB).1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  obtain ⟨X, hX, _⟩ := quad_form_identity hA hB ht
  have hXU : (U * A * Uᴴ) * (U * X * Uᴴ) + (t : ℂ) • ((U * X * Uᴴ) * (U * B * Uᴴ)) =
      U * A * Uᴴ := by
    calc (U * A * Uᴴ) * (U * X * Uᴴ) + (t : ℂ) • ((U * X * Uᴴ) * (U * B * Uᴴ))
        = U * (A * (Uᴴ * U) * X) * Uᴴ + (t : ℂ) • (U * (X * (Uᴴ * U) * B) * Uᴴ) := by
          simp [Matrix.mul_assoc]
      _ = U * (A * X + (t : ℂ) • (X * B)) * Uᴴ := by
          rw [hU1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = U * A * Uᴴ := by rw [hX]
  rw [relEntKernel_eq hAU hBU ht hXU, relEntKernel_eq hA hB ht hX]
  have h1 : hsRe (U * A * Uᴴ) (U * X * Uᴴ) = hsRe A X := by
    unfold hsRe
    have hconj : (U * A * Uᴴ)ᴴ * (U * X * Uᴴ) = U * (Aᴴ * (Uᴴ * U) * X) * Uᴴ := by
      simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj, hU1, Matrix.mul_one, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  have h2 : (U * A * Uᴴ).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  rw [h1, h2]

private lemma relEnt_avg_le {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (A B : α → Matrix ι ι ℂ)
    (hA : ∀ k, (A k).PosDef) (hB : ∀ k, (B k).PosDef)
    (hAavg : ((((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : α, A k).PosDef)
    (hBavg : ((((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : α, B k).PosDef) :
    let w : ℝ := (Fintype.card α : ℝ)⁻¹
    relEnt ((w : ℂ) • ∑ k : α, A k) ((w : ℂ) • ∑ k : α, B k) ≤
      w * ∑ k : α, relEnt (A k) (B k) := by
  intro w
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw_pos : 0 < w := inv_pos.mpr hcard_pos
  let Am : Matrix ι ι ℂ := (w : ℂ) • ∑ k : α, A k
  let Bm : Matrix ι ι ℂ := (w : ℂ) • ∑ k : α, B k
  have hAm_pd : Am.PosDef := hAavg
  have hBm_pd : Bm.PosDef := hBavg
  rw [(relEnt_eq_integral_kernel hAm_pd hBm_pd).1]
  have hsum_int :
      w * ∑ k : α, relEnt (A k) (B k) =
        ∫ t in Set.Ioi (0 : ℝ), w * ∑ k : α, relEntKernel (A k) (B k) t := by
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => (relEnt_eq_integral_kernel (hA k) (hB k)).1
    · intro k _; exact (relEnt_eq_integral_kernel (hA k) (hB k)).2
  rw [hsum_int]
  refine setIntegral_mono_on (relEnt_eq_integral_kernel hAm_pd hBm_pd).2
    ((integrable_finsetSum _ fun k _ => (relEnt_eq_integral_kernel (hA k) (hB k)).2).const_mul w)
    measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  obtain ⟨X, hX, _⟩ := quad_form_identity hAm_pd hBm_pd ht0
  rw [relEntKernel_eq hAm_pd hBm_pd ht0 hX]
  have hterm : ∀ k : α,
      2 * hsRe X (A k) - hsRe X (A k * X + (t : ℂ) • (X * B k)) ≤
        hsRe (A k) (quad_form_identity (hA k) (hB k) ht0).choose := by
    intro k
    let Xk := (quad_form_identity (hA k) (hB k) ht0).choose
    have hXk : A k * Xk + (t : ℂ) • (Xk * B k) = A k :=
      (quad_form_identity (hA k) (hB k) ht0).choose_spec.1
    let Z : Matrix ι ι ℂ := Xk - X
    have h1 : 0 ≤ ((Zᴴ * A k * Z).trace).re := trace_conj_mul_psd_nonneg (hA k).posSemidef Z
    have h2 : 0 ≤ ((Zᴴ * Z * B k).trace).re := trace_mul_psd_nonneg (hB k).posSemidef Z
    have hnn : 0 ≤ hsRe Z (A k * Z + (t : ℂ) • (Z * B k)) := by
      have : hsRe Z (A k * Z + (t : ℂ) • (Z * B k)) =
          ((Zᴴ * A k * Z).trace).re + t * ((Zᴴ * Z * B k).trace).re := by
        unfold hsRe
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul]
        simp [Complex.mul_re, Matrix.mul_assoc]
      rw [this]; nlinarith
    have hexp :
        hsRe Z (A k * Z + (t : ℂ) • (Z * B k)) =
          hsRe (A k) Xk - 2 * hsRe X (A k) + hsRe X (A k * X + (t : ℂ) • (X * B k)) := by
      have hlinZ : A k * Z + (t : ℂ) • (Z * B k) =
          (A k * Xk + (t : ℂ) • (Xk * B k)) - (A k * X + (t : ℂ) • (X * B k)) := by
        simp only [Z, mul_sub, sub_mul, smul_sub]; abel
      rw [hlinZ, hXk]
      have hsub1 : hsRe Z (A k - (A k * X + (t : ℂ) • (X * B k))) =
          hsRe Xk (A k) - hsRe Xk (A k * X + (t : ℂ) • (X * B k)) -
            hsRe X (A k) + hsRe X (A k * X + (t : ℂ) • (X * B k)) := by
        simp only [hsRe, Z, conjTranspose_sub, sub_mul, mul_sub, Matrix.trace_sub,
          Complex.sub_re]
        ring
      rw [hsub1]
      have hs1 : hsRe Xk (A k) = hsRe (A k) Xk := (hsRe_symm (hA k).isHermitian Xk).symm
      have hs2 : hsRe Xk (A k * X + (t : ℂ) • (X * B k)) = hsRe X (A k) := by
        have hadd : hsRe Xk (A k * X + (t : ℂ) • (X * B k)) =
            hsRe Xk (A k * X) + t * hsRe Xk (X * B k) := by
          simp [hsRe, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
            Complex.mul_re]
        have hadd2 : hsRe (A k * Xk + (t : ℂ) • (Xk * B k)) X =
            hsRe (A k * Xk) X + t * hsRe (Xk * B k) X := by
          simp [hsRe, conjTranspose_add, add_mul, Matrix.trace_add, conjTranspose_smul,
            smul_mul, Matrix.trace_smul, Complex.mul_re]
        rw [hadd, hsRe_mul_left_selfAdj (hA k).isHermitian,
          hsRe_mul_right_selfAdj (hB k).isHermitian, ← hadd2, hXk,
          hsRe_symm (hA k).isHermitian]
      linarith
    linarith
  have hsum_ineq :
      w * ∑ k : α, (2 * hsRe X (A k) - hsRe X (A k * X + (t : ℂ) • (X * B k))) ≤
        w * ∑ k : α, hsRe (A k) (quad_form_identity (hA k) (hB k) ht0).choose :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) hw_pos.le
  have hlhs :
      w * ∑ k : α, (2 * hsRe X (A k) - hsRe X (A k * X + (t : ℂ) • (X * B k))) = hsRe Am X := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsRe_sum_right, ← hsRe_sum_right]
    have hs1 : ∑ k : α, (A k * X + (t : ℂ) • (X * B k)) =
        (∑ k : α, A k) * X + (t : ℂ) • (X * ∑ k : α, B k) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.smul_sum, ← Finset.mul_sum]
    rw [hs1]
    have hsmul1 : w * (2 * hsRe X (∑ k : α, A k)) = 2 * hsRe X Am := by
      have : hsRe X Am = w * hsRe X (∑ k : α, A k) := by
        simp [hsRe, Am, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re]
      linarith
    have hsmul2 : w * hsRe X ((∑ k : α, A k) * X + (t : ℂ) • (X * ∑ k : α, B k)) =
        hsRe X (Am * X + (t : ℂ) • (X * Bm)) := by
      have : Am * X + (t : ℂ) • (X * Bm) =
          (w : ℂ) • ((∑ k : α, A k) * X + (t : ℂ) • (X * ∑ k : α, B k)) := by
        simp only [Am, Bm, Matrix.smul_mul, Matrix.mul_smul, smul_add]
        rw [smul_comm (t : ℂ) (w : ℂ)]
      rw [this]
      simp only [hsRe, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_sub, hsmul1, hsmul2, hX, hsRe_symm hAm_pd.isHermitian]
    ring
  have htr_avg : (Am.trace).re = w * ∑ k : α, ((A k).trace).re := by
    simp [Am, Matrix.trace_smul, Matrix.trace_sum, Complex.mul_re]
  have hrhs :
      w * ∑ k : α, relEntKernel (A k) (B k) t =
        (1 / t) * (w * ∑ k : α, hsRe (A k) (quad_form_identity (hA k) (hB k) ht0).choose -
          (Am.trace).re / (1 + t)) := by
    have hker : ∀ k : α,
        relEntKernel (A k) (B k) t =
          (1 / t) * (hsRe (A k) (quad_form_identity (hA k) (hB k) ht0).choose -
            ((A k).trace).re / (1 + t)) :=
      fun k => relEntKernel_eq (hA k) (hB k) ht0 (quad_form_identity (hA k) (hB k) ht0).choose_spec.1
    simp_rw [hker, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, htr_avg]
    ring
  rw [hrhs]
  rw [hlhs] at hsum_ineq
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one ht0.le)

/-! ## Section 3: Discrete Weyl-Heisenberg twirling and partial trace -/

private noncomputable def rootOfUnity (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

private lemma rootOfUnity_pow_self {m : ℕ} (hm : 0 < m) : rootOfUnity m ^ m = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hmC]
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_rootOfUnity (m : ℕ) : ‖rootOfUnity m‖ = 1 := by
  unfold rootOfUnity
  have h : 2 * (Real.pi : ℂ) * Complex.I / (m : ℂ) =
      ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma rootOfUnity_char_sum {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    ∑ q : Fin m, rootOfUnity m ^ (q.val * a.val) * star (rootOfUnity m ^ (q.val * b.val)) =
      if a = b then (m : ℂ) else 0 := by
  have hstar : ∀ n : ℕ, star (rootOfUnity m ^ n) = rootOfUnity m ^ (m - n % m) := by
    intro n
    have hmul : rootOfUnity m ^ n * rootOfUnity m ^ (m - n % m) = 1 := by
      have hdiv := Nat.div_add_mod n m
      have hpow : rootOfUnity m ^ n = rootOfUnity m ^ (n % m) := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul, rootOfUnity_pow_self hm, one_pow, one_mul]
      rw [hpow, ← pow_add, Nat.add_sub_of_le (Nat.mod_lt n hm).le, rootOfUnity_pow_self hm]
    have hmul2 : rootOfUnity m ^ n * star (rootOfUnity m ^ n) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_pow, norm_rootOfUnity, one_pow]
      norm_num
    have hne : rootOfUnity m ^ n ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hmul; norm_num at hmul
    exact mul_left_cancel₀ hne (hmul2.trans hmul.symm)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have ht : ∀ q : Fin m,
        rootOfUnity m ^ (q.val * a.val) * star (rootOfUnity m ^ (q.val * a.val)) = 1 := by
      intro q
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_pow, norm_rootOfUnity, one_pow]
      norm_num
    simp_rw [ht]; simp
  · simp only [hab, ↓reduceIte]
    let d : ℕ := (a.val + m - b.val) % m
    have hd_pos : 0 < d := by
      have hlt_a := a.isLt; have hlt_b := b.isLt
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      by_contra h0
      have hd0 : d = 0 := by omega
      dsimp only [d] at hd0
      have := Nat.dvd_of_mod_eq_zero hd0
      obtain ⟨k, hk⟩ := this
      match k with
      | 0 => omega
      | 1 => omega
      | k + 2 =>
        have hmul : 2 * m ≤ m * (k + 2) := by
          have := Nat.mul_le_mul_left m (show 2 ≤ k + 2 by omega); linarith
        omega
    have hd_lt : d < m := Nat.mod_lt _ hm
    have hne1 : rootOfUnity m ^ d ≠ 1 := by
      intro heq
      unfold rootOfUnity at heq
      rw [← Complex.exp_nat_mul] at heq
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hre := congrArg Complex.re heq
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
          ((2 * Real.pi * (d : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have htheta_pos : 0 < 2 * Real.pi * (d : ℝ) / (m : ℝ) := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        positivity
      have htheta_lt : 2 * Real.pi * (d : ℝ) / (m : ℝ) < 2 * Real.pi := by
        have hdR : (d : ℝ) < (m : ℝ) := by exact_mod_cast hd_lt
        rw [div_lt_iff₀ hmR]; nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (2 * Real.pi * (d : ℝ) / (m : ℝ)) < 1 := by
        by_contra hge
        have h1 : Real.cos (2 * Real.pi * (d : ℝ) / (m : ℝ)) = 1 :=
          le_antisymm (Real.cos_le_one _) (not_lt.mp hge)
        rw [Real.cos_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have : (k : ℝ) * (2 * Real.pi) = 2 * Real.pi * (d : ℝ) / (m : ℝ) := hk
        have hpi : 0 < 2 * Real.pi := by positivity
        have hk_gt : (0 : ℝ) < k := by nlinarith
        have hk_lt : (k : ℝ) < 1 := by nlinarith
        have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
        have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
        omega
      rw [hre] at hcos_lt; linarith
    have hpow_eq : ∀ q : Fin m,
        rootOfUnity m ^ (q.val * a.val) * star (rootOfUnity m ^ (q.val * b.val)) =
          (rootOfUnity m ^ d) ^ q.val := by
      intro q
      rw [hstar, ← pow_add, ← pow_mul]
      have hmod : (q.val * a.val + (m - q.val * b.val % m)) % m = (d * q.val) % m := by
        have h1 := Nat.mod_lt (q.val * b.val) hm
        have h2 := Nat.div_add_mod (q.val * b.val) m
        have h3 := Nat.div_add_mod (a.val + m - b.val) m
        have : (q.val * a.val + (m - q.val * b.val % m)) + q.val * b.val =
            q.val * a.val + m + m * (q.val * b.val / m) := by omega
        have hcong : (q.val * a.val + (m - q.val * b.val % m)) + q.val * b.val ≡
            d * q.val + q.val * b.val [MOD m] := by
          change _ % m = _ % m
          rw [this]
          have h4 : d * q.val + q.val * b.val ≡ (a.val + m - b.val) * q.val + q.val * b.val [MOD m] := by
            exact (Nat.mod_modEq _ _).mul_right q.val |>.add_right _
          change (q.val * a.val + m + m * (q.val * b.val / m)) % m = _
          have h5 : (a.val + m - b.val) * q.val + q.val * b.val =
              q.val * a.val + m * q.val := by
            have := b.isLt
            zify [show b.val ≤ a.val + m by omega]; ring
          rw [show (d * q.val + q.val * b.val) % m = ((a.val + m - b.val) * q.val + q.val * b.val) % m from h4, h5]
          rw [show q.val * a.val + m + m * (q.val * b.val / m) = q.val * a.val + m * (1 + q.val * b.val / m) by ring,
            Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
        exact Nat.ModEq.add_right_cancel' (q.val * b.val) hcong
      have hp1 : rootOfUnity m ^ (q.val * a.val + (m - q.val * b.val % m)) =
          rootOfUnity m ^ ((q.val * a.val + (m - q.val * b.val % m)) % m) := by
        conv_lhs => rw [← Nat.div_add_mod (q.val * a.val + (m - q.val * b.val % m)) m,
          pow_add, pow_mul, rootOfUnity_pow_self hm, one_pow, one_mul]
      have hp2 : rootOfUnity m ^ (d * q.val) = rootOfUnity m ^ ((d * q.val) % m) := by
        conv_lhs => rw [← Nat.div_add_mod (d * q.val) m,
          pow_add, pow_mul, rootOfUnity_pow_self hm, one_pow, one_mul]
      rw [hp1, hmod, ← hp2]
    simp_rw [hpow_eq]
    have hsum : ∑ q : Fin m, (rootOfUnity m ^ d) ^ q.val =
        ∑ k ∈ Finset.range m, (rootOfUnity m ^ d) ^ k := by
      refine Finset.sum_bij (fun q _ => q.val) ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_range.mpr q.isLt
      · intro q1 _ q2 _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsum, geom_sum_eq hne1, ← pow_mul, mul_comm d m, pow_mul,
      rootOfUnity_pow_self hm, one_pow, sub_self, zero_div]

private noncomputable def weylShift {m : ℕ} (hm : 0 < m) (p q : Fin m) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if i.val = (j.val + p.val) % m then rootOfUnity m ^ (q.val * j.val) else 0

private lemma weylShift_unitary {m : ℕ} (hm : 0 < m) (p q : Fin m) :
    (weylShift hm p q)ᴴ * weylShift hm p q = 1 ∧
      weylShift hm p q * (weylShift hm p q)ᴴ = 1 := by
  have hnorm : ∀ n : ℕ, star (rootOfUnity m ^ n) * rootOfUnity m ^ n = 1 := fun n => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, norm_rootOfUnity, one_pow]
    norm_num
  have hnorm' : ∀ n : ℕ, rootOfUnity m ^ n * star (rootOfUnity m ^ n) = 1 := fun n => by
    rw [mul_comm, hnorm n]
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylShift, Matrix.of_apply,
      Matrix.one_apply]
    let k0 : Fin m := ⟨(i.val + p.val) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single k0]
    · have hi : k0.val = (i.val + p.val) % m := rfl
      simp only [hi, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact hnorm _
      · have hne : (i.val + p.val) % m ≠ (j.val + p.val) % m := by
          intro heq
          apply hij; apply Fin.ext
          have := Nat.ModEq.add_right_cancel' p.val heq
          rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
        simp [hij, hne]
    · intro k _ hne
      have : k.val ≠ (i.val + p.val) % m := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylShift, Matrix.of_apply,
      Matrix.one_apply]
    let k0 : Fin m := ⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩
    have hk0 : (k0.val + p.val) % m = i.val := by
      have hi := i.isLt; have hp := p.isLt
      change ((i.val + m - p.val) % m + p.val) % m = i.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + m - p.val + p.val = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [Finset.sum_eq_single k0]
    · simp only [hk0, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact hnorm' _
      · have hne : j.val ≠ (k0.val + p.val) % m := by
          rw [hk0]; exact fun h => hij (Fin.ext h.symm)
        have hne' : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp only [hij, hne', ↓reduceIte, star_zero, mul_zero]
    · intro k _ hne
      have hne' : i.val ≠ (k.val + p.val) % m := by
        intro heq; apply hne; apply Fin.ext
        have hp := p.isLt; have hk := k.isLt
        have : (k.val + p.val + (m - p.val)) % m = (i.val + (m - p.val)) % m := by
          rw [← Nat.mod_add_mod, ← heq]
        rw [show k.val + p.val + (m - p.val) = k.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk, show i.val + (m - p.val) = i.val + m - p.val by omega] at this
        exact this
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ k0) h

private lemma weyl_twirl_prod {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (hm : 0 < m) (M : Matrix (Fin m × β) (Fin m × β) ℂ) :
    let U : Fin m × Fin m → Matrix (Fin m × β) (Fin m × β) ℂ := fun pq =>
      Matrix.of fun x y => if x.2 = y.2 then weylShift hm pq.1 pq.2 x.1 y.1 else 0
    (((m * m : ℕ) : ℝ)⁻¹ : ℂ) • ∑ pq : Fin m × Fin m, U pq * M * (U pq)ᴴ =
      Matrix.of fun x y =>
        if x.1 = y.1 then ((m : ℂ)⁻¹) * ∑ a : Fin m, M (a, x.2) (a, y.2) else 0 := by
  intro U
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply]
  have hterm : ∀ pq : Fin m × Fin m,
      (U pq * M * (U pq)ᴴ) (i, u) (j, v) =
        M (⟨(i.val + m - pq.1.val) % m, Nat.mod_lt _ hm⟩, u)
          (⟨(j.val + m - pq.1.val) % m, Nat.mod_lt _ hm⟩, v) *
        (rootOfUnity m ^ (pq.2.val * ((i.val + m - pq.1.val) % m)) *
          star (rootOfUnity m ^ (pq.2.val * ((j.val + m - pq.1.val) % m)))) := by
    intro ⟨p, q⟩
    let i' : Fin m := ⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩
    let j' : Fin m := ⟨(j.val + m - p.val) % m, Nat.mod_lt _ hm⟩
    have hi' : (i'.val + p.val) % m = i.val := by
      change ((i.val + m - p.val) % m + p.val) % m = i.val
      have := i.isLt; have := p.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + m - p.val + p.val = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hj' : (j'.val + p.val) % m = j.val := by
      change ((j.val + m - p.val) % m + p.val) % m = j.val
      have := j.isLt; have := p.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j.val + m - p.val + p.val = j.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, weylShift]
    rw [Finset.sum_eq_single (j', v)]
    · rw [Finset.sum_eq_single (i', u)]
      · simp only [↓reduceIte, hi', hj']; ring
      · intro ⟨a, u'⟩ _ hne
        by_cases hu : u = u'
        · subst hu
          have ha : i.val ≠ (a.val + p.val) % m := by
            intro heq; apply hne; refine Prod.ext (Fin.ext ?_) rfl
            have := p.isLt; have := a.isLt
            have h1 : ((a.val + p.val) + (m - p.val)) % m = (i.val + (m - p.val)) % m := by
              rw [← Nat.mod_add_mod, ← heq]
            rw [show a.val + p.val + (m - p.val) = a.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt a.isLt, show i.val + (m - p.val) = i.val + m - p.val by omega] at h1
            exact h1
          simp [ha]
        · simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨b, v'⟩ _ hne
      by_cases hv : v = v'
      · subst hv
        have hb : j.val ≠ (b.val + p.val) % m := by
          intro heq; apply hne; refine Prod.ext (Fin.ext ?_) rfl
          have := p.isLt; have := b.isLt
          have h1 : (b.val + p.val + (m - p.val)) % m = (j.val + (m - p.val)) % m := by
            rw [← Nat.mod_add_mod, ← heq]
          rw [show b.val + p.val + (m - p.val) = b.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt b.isLt, show j.val + (m - p.val) = j.val + m - p.val by omega] at h1
          exact h1
        simp [hb]
      · simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p : Fin m,
      ∑ q : Fin m,
        M (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩, u)
          (⟨(j.val + m - p.val) % m, Nat.mod_lt _ hm⟩, v) *
        (rootOfUnity m ^ (q.val * ((i.val + m - p.val) % m)) *
          star (rootOfUnity m ^ (q.val * ((j.val + m - p.val) % m)))) =
      if i = j then (m : ℂ) * M (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩, u)
        (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩, v) else 0 := by
    intro p
    rw [← Finset.mul_sum]
    have hcs := rootOfUnity_char_sum hm ⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩ ⟨(j.val + m - p.val) % m, Nat.mod_lt _ hm⟩
    dsimp only at hcs
    rw [hcs]
    have hiff : (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨(j.val + m - p.val) % m, Nat.mod_lt _ hm⟩ ↔ i = j := by
      constructor
      · intro h
        have hv : (i.val + m - p.val) % m = (j.val + m - p.val) % m := congrArg Fin.val h
        apply Fin.ext
        have := p.isLt; have := i.isLt; have := j.isLt
        have h1 : ((i.val + m - p.val) % m + p.val) % m = ((j.val + m - p.val) % m + p.val) % m := by
          rw [hv]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + m - p.val + p.val = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show j.val + m - p.val + p.val = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at h1
        exact h1
      · intro h; subst h; rfl
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · have : (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠
          ⟨(j.val + m - p.val) % m, Nat.mod_lt _ hm⟩ := fun h => hij (hiff.mp h)
      simp [hij, this]
  simp_rw [hinner]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Finset.mul_sum]
    have hbij : ∑ p : Fin m, M (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩, u)
          (⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩, v) =
        ∑ a : Fin m, M (a, u) (a, v) := by
      refine Finset.sum_bij (fun p _ => ⟨(i.val + m - p.val) % m, Nat.mod_lt _ hm⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 _ p2 _ h
        have hv : (i.val + m - p1.val) % m = (i.val + m - p2.val) % m := congrArg Fin.val h
        apply Fin.ext
        have := p1.isLt; have := p2.isLt; have := i.isLt
        have h1 : (i.val + m - p1.val) % m + p1.val = (i.val + m - p1.val) % m + p1.val := rfl
        have hsub : ∀ p : Fin m, (i.val + m - (i.val + m - p.val) % m) % m = p.val := fun p => by
          have := p.isLt; have := i.isLt
          have hmod := Nat.div_add_mod (i.val + m - p.val) m
          by_cases hle : p.val ≤ i.val
          · have : (i.val + m - p.val) % m = i.val - p.val := by
              rw [show i.val + m - p.val = (i.val - p.val) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this, show i.val + m - (i.val - p.val) = p.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
          · have : (i.val + m - p.val) % m = i.val + m - p.val := Nat.mod_eq_of_lt (by omega)
            rw [this, show i.val + m - (i.val + m - p.val) = p.val by omega,
              Nat.mod_eq_of_lt p.isLt]
        rw [← hsub p1, ← hsub p2, hv]
      · intro a _
        refine ⟨⟨(i.val + m - a.val) % m, Nat.mod_lt _ hm⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        have := a.isLt; have := i.isLt
        by_cases hle : a.val ≤ i.val
        · have : (i.val + m - a.val) % m = i.val - a.val := by
            rw [show i.val + m - a.val = (i.val - a.val) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h_eq : i.val + m - (i.val + m - a.val) % m = a.val + m := by omega
          dsimp only; rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        · have : (i.val + m - a.val) % m = i.val + m - a.val := Nat.mod_eq_of_lt (by omega)
          have h_eq : i.val + m - (i.val + m - a.val) % m = a.val := by omega
          dsimp only; rw [h_eq, Nat.mod_eq_of_lt a.isLt]
      · intro _ _; rfl
    rw [hbij]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp [hmC]
  · simp [hij]

/-! ## Section 4: Tensor-product entropy identities and SSA -/

private lemma vnEntropy_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    vnEntropy (Matrix.reindex e e M) = vnEntropy M := by
  by_cases hM : M.IsHermitian
  · have hM' : (Matrix.reindex e e M).IsHermitian := by
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact congr_fun (congr_fun hM.eq (e.symm x)) (e.symm y)
    unfold vnEntropy
    simp only [hM, hM', ↓reduceDIte]
    -- Reindexing conjugates by a unitary permutation matrix, preserving characteristic polynomial and eigenvalues
    have hpoly : (Matrix.reindex e e M).charpoly = M.charpoly :=
      Matrix.charpoly_reindex e M
    have hsort : Multiset.map hM'.eigenvalues Finset.univ.val =
        Multiset.map hM.eigenvalues Finset.univ.val := by
      have h1 := hM'.charpoly_eq
      have h2 := hM.charpoly_eq
      rw [hpoly] at h1
      have heq := h1.symm.trans h2
      have hroots := congrArg Polynomial.roots heq
      have hr : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ),
          (∏ i : α, (Polynomial.X - Polynomial.C (f i : ℂ))).roots =
            Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
        intro α _ _ f
        rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
        simp [Polynomial.roots_X_sub_C]
      have hroots' : Multiset.map (fun i => (hM'.eigenvalues i : ℂ)) Finset.univ.val =
          Multiset.map (fun i => (hM.eigenvalues i : ℂ)) Finset.univ.val :=
        (hr hM'.eigenvalues).symm.trans (hroots.trans (hr hM.eigenvalues))
      have hmap := congrArg (Multiset.map Complex.re) hroots'
      simpa [Multiset.map_map, Function.comp_def] using hmap
    have hsum := congrArg (fun ms => (ms.map Real.negMulLog).sum) hsort
    simp only [Multiset.map_map, Function.comp_def] at hsum
    exact hsum
  · have hM' : ¬ (Matrix.reindex e e M).IsHermitian := by
      intro h; apply hM
      ext i j
      have := congr_fun (congr_fun h.eq (e i)) (e j)
      simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
    unfold vnEntropy; simp [hM, hM']

private lemma relEnt_partialTrace_tensor_one
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosDef)
    (hpt : (Matrix.of fun a a' : α => ∑ b : β, M (a, b) (a', b)).PosDef) :
    let Mα : Matrix α α ℂ := Matrix.of fun a a' => ∑ b : β, M (a, b) (a', b)
    let B : Matrix (α × β) (α × β) ℂ :=
      Matrix.of fun x y => if x.2 = y.2 then Mα x.1 y.1 else 0
    relEnt M B = -vnEntropy M + vnEntropy Mα := by
  intro Mα B
  have hMh := hM.isHermitian
  have hαh := hpt.isHermitian
  have hBh : B.IsHermitian := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply]
    by_cases hbb : b = b'
    · subst hbb; simpa [Mα, Matrix.conjTranspose_apply] using congr_fun (congr_fun hαh.eq a) a'
    · have : b' ≠ b := Ne.symm hbb; simp [hbb, this]
  -- Build explicit orthonormal eigenbasis of B: w (r, s) = (v r) ⊗ e_s with eigenvalue b_r
  let Uα : Matrix α α ℂ := hαh.eigenvectorUnitary
  let bα : α → ℝ := hαh.eigenvalues
  let UB : Matrix (α × β) (α × β) ℂ :=
    Matrix.of fun x y => if x.2 = y.2 then Uα x.1 y.1 else 0
  have hUB_u1 : UBᴴ * UB = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UB, Matrix.of_apply, Matrix.one_apply]
    by_cases hbb : b = b'
    · subst hbb
      rw [Fintype.sum_prod_type]
      simp only [Prod.mk.injEq, and_true]
      have h1 : ∀ a'' : α, ∑ b'' : β,
          star (if b'' = b then Uα a'' a else 0) * (if b'' = b then Uα a'' a' else 0) =
          star (Uα a'' a) * Uα a'' a' := by
        intro a''; rw [Finset.sum_eq_single b]
        · rw [if_pos rfl, if_pos rfl]
        · intro b'' _ hb''; rw [if_neg hb'', star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ b) h
      refine Eq.trans (Finset.sum_congr rfl (f := fun a'' => ∑ b'' : β,
          star (if b'' = b then Uα a'' a else 0) * (if b'' = b then Uα a'' a' else 0))
          (g := fun a'' => star (Uα a'' a) * Uα a'' a') fun a'' _ => h1 a'') ?_
      have := congr_fun (congr_fun hαh.eigenvectorUnitary.2.1 a) a'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Uα] using this
    · simp only [Prod.mk.injEq, hbb, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨a'', b''⟩ _ => ?_
      by_cases h1 : b'' = b
      · subst h1; simp [hbb]
      · simp [h1]
  have hUB_u2 : UB * UBᴴ = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UB, Matrix.of_apply, Matrix.one_apply]
    by_cases hbb : b = b'
    · subst hbb
      rw [Fintype.sum_prod_type]
      simp only [Prod.mk.injEq, and_true]
      have h1 : ∀ a'' : α, ∑ b'' : β,
          (if b = b'' then Uα a a'' else 0) * star (if b = b'' then Uα a' a'' else 0) =
          Uα a a'' * star (Uα a' a'') := by
        intro a''; rw [Finset.sum_eq_single b]
        · rw [if_pos rfl, if_pos rfl]
        · intro b'' _ hb''; rw [if_neg (Ne.symm hb''), zero_mul]
        · intro h; exact absurd (Finset.mem_univ b) h
      have h_u2 : ∑ a'' : α, Uα a a'' * star (Uα a' a'') = if a = a' then 1 else 0 := by
        have := congr_fun (congr_fun hαh.eigenvectorUnitary.2.2 a) a'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Uα] using this
      rw [← h_u2]
      exact Finset.sum_congr rfl fun a'' _ => h1 a''
    · simp only [Prod.mk.injEq, hbb, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨a'', b''⟩ _ => ?_
      by_cases h1 : b = b''
      · subst h1; simp [Ne.symm hbb]
      · simp [h1]
  have hBspec : B = UB * diagonal (fun y : α × β => (bα y.1 : ℂ)) * UBᴴ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      UB, B, Matrix.of_apply]
    by_cases hbb : b = b'
    · subst hbb
      rw [Fintype.sum_prod_type]
      have h1 : ∀ r : α, ∑ s : β,
          (if b = s then Uα a r else 0) * (bα r : ℂ) * star (if b = s then Uα a' r else 0) =
          Uα a r * (bα r : ℂ) * star (Uα a' r) := by
        intro r; rw [Finset.sum_eq_single b]
        · rw [if_pos rfl, if_pos rfl]
        · intro s _ hs; rw [if_neg (Ne.symm hs), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hspec : Mα a a' = ∑ r : α, Uα a r * (bα r : ℂ) * star (Uα a' r) := by
        have h := congr_fun (congr_fun hαh.spectral_theorem a) a'
        simpa [Mα, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.conjTranspose_apply, Uα, bα] using h
      simp only [↓reduceIte, hspec]
      exact (Finset.sum_congr rfl fun r _ => h1 r).symm
    · simp only [hbb, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun ⟨r, s⟩ _ => ?_
      by_cases h1 : b = s
      · subst h1; simp [Ne.symm hbb]
      · simp [h1]
  have hBpd : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBh, fun {v} hv => ?_⟩
    have hw : UBᴴ.mulVec v ≠ 0 := by
      intro hz; apply hv
      calc v = (UB * UBᴴ).mulVec v := by rw [hUB_u2, Matrix.one_mulVec]
        _ = UB.mulVec (UBᴴ.mulVec v) := (Matrix.mulVec_mulVec v UB UBᴴ).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    rw [hBspec]
    have : star v ⬝ᵥ (UB * diagonal (fun y : α × β => (bα y.1 : ℂ)) * UBᴴ).mulVec v =
        ∑ y : α × β, (bα y.1 : ℂ) * (star (UBᴴ.mulVec v y) * UBᴴ.mulVec v y) := by
      have hdot : star v ⬝ᵥ (UB * (diagonal (fun y : α × β => (bα y.1 : ℂ)) * UBᴴ)).mulVec v =
          star (UBᴴ.mulVec v) ⬝ᵥ (diagonal (fun y : α × β => (bα y.1 : ℂ))).mulVec (UBᴴ.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1; ext l
        simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Matrix.mulVec, mul_comm]
      rw [Matrix.mul_assoc, hdot, dotProduct]
      refine Finset.sum_congr rfl fun y _ => by
        simp [Matrix.mulVec_diagonal]; ring
    rw [this]
    have hnn : ∀ y : α × β, 0 ≤ (bα y.1 : ℂ) * (star (UBᴴ.mulVec v y) * UBᴴ.mulVec v y) := by
      intro y
      have hns : star (UBᴴ.mulVec v y) * UBᴴ.mulVec v y = ((‖UBᴴ.mulVec v y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns]
      exact_mod_cast mul_nonneg (hpt.eigenvalues_pos y.1).le (sq_nonneg _)
    obtain ⟨y0, hy0⟩ : ∃ y0 : α × β, UBᴴ.mulVec v y0 ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    have hpos0 : 0 < (bα y0.1 : ℂ) * (star (UBᴴ.mulVec v y0) * UBᴴ.mulVec v y0) := by
      have hns : star (UBᴴ.mulVec v y0) * UBᴴ.mulVec v y0 = ((‖UBᴴ.mulVec v y0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns]
      have hlt : 0 < bα y0.1 * ‖UBᴴ.mulVec v y0‖ ^ 2 :=
        mul_pos (hpt.eigenvalues_pos y0.1) (sq_pos_of_pos (norm_pos_iff.mpr hy0))
      rw [show (bα y0.1 : ℂ) * ((‖UBᴴ.mulVec v y0‖ ^ 2 : ℝ) : ℂ) =
          ((bα y0.1 * ‖UBᴴ.mulVec v y0‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast hlt
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ y0))
  -- Compute relEnt M B via integral kernel (basis-independent!) using the explicit UB
  have hrel_explicit :
      relEnt M B =
        -vnEntropy M -
          ∑ r : α, ∑ s : β,
            ((∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s)).re) *
              Real.log (bα r) := by
    let UA : Matrix (α × β) (α × β) ℂ := hMh.eigenvectorUnitary
    let aM : α × β → ℝ := hMh.eigenvalues
    let W : Matrix (α × β) (α × β) ℂ := UAᴴ * UB
    have hUA_u1 : UAᴴ * UA = 1 := hMh.eigenvectorUnitary.2.1
    let g : ℝ → ℝ := fun t =>
      ∑ i : α × β, ∑ j : α × β,
        ‖W i j‖ ^ 2 * (aM i * (aM i - bα j.1) / ((aM i + t * bα j.1) * (1 + t)))
    have hker : ∀ t ∈ Set.Ioi (0 : ℝ), relEntKernel M B t = g t := by
      intro t ht
      let Xhat : Matrix (α × β) (α × β) ℂ := Matrix.of fun i j =>
        ((aM i / (aM i + t * bα j.1) : ℝ) : ℂ) * W i j
      let X : Matrix (α × β) (α × β) ℂ := UA * Xhat * UBᴴ
      have hMspec : M = UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ := by
        simpa [UA, aM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hMh.spectral_theorem
      have hlin : M * X + (t : ℂ) • (X * B) = M := by
        have h1 : M * X = UA * (diagonal (fun i => (aM i : ℂ)) * Xhat) * UBᴴ := by
          calc M * X = UA * diagonal (fun i => (aM i : ℂ)) * (UAᴴ * UA) * Xhat * UBᴴ := by
                rw [hMspec]; simp [X, Matrix.mul_assoc]
            _ = UA * (diagonal (fun i => (aM i : ℂ)) * Xhat) * UBᴴ := by
                rw [hUA_u1]; simp [Matrix.mul_assoc]
        have h2 : X * B = UA * (Xhat * diagonal (fun j => (bα j.1 : ℂ))) * UBᴴ := by
          calc X * B = UA * Xhat * (UBᴴ * UB) * diagonal (fun j => (bα j.1 : ℂ)) * UBᴴ := by
                rw [hBspec]; simp [X, Matrix.mul_assoc]
            _ = UA * (Xhat * diagonal (fun j => (bα j.1 : ℂ))) * UBᴴ := by
                rw [hUB_u1]; simp [Matrix.mul_assoc]
        have hmid : diagonal (fun i => (aM i : ℂ)) * Xhat +
            (t : ℂ) • (Xhat * diagonal (fun j => (bα j.1 : ℂ))) =
            diagonal (fun i => (aM i : ℂ)) * W := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.diagonal_mul, Matrix.mul_diagonal, Xhat, Matrix.of_apply]
          have ht0 : 0 < t := ht
          have hden : (aM i + t * bα j.1 : ℝ) ≠ 0 := by
            have := hM.eigenvalues_pos i; have := hpt.eigenvalues_pos j.1; positivity
          have hdC : ((aM i : ℂ) + (t : ℂ) * (bα j.1 : ℂ)) ≠ 0 := by exact_mod_cast hden
          push_cast; field_simp [hdC]
        calc M * X + (t : ℂ) • (X * B)
            = UA * (diagonal (fun i => (aM i : ℂ)) * Xhat +
                (t : ℂ) • (Xhat * diagonal (fun j => (bα j.1 : ℂ)))) * UBᴴ := by
              rw [h1, h2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
          _ = UA * (diagonal (fun i => (aM i : ℂ)) * W) * UBᴴ := by rw [hmid]
          _ = UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ * (UB * UBᴴ) := by
              simp [W, Matrix.mul_assoc]
          _ = M := by rw [hUB_u2, Matrix.mul_one, ← hMspec]
      rw [relEntKernel_eq hM hBpd ht hlin]
      have htr_MX : hsRe M X =
          ∑ i : α × β, ∑ j : α × β, ‖W i j‖ ^ 2 * (aM i ^ 2 / (aM i + t * bα j.1)) := by
        have hMspec : M = UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ := by
          simpa [UA, aM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hMh.spectral_theorem
        have hc : (Mᴴ * X).trace = ∑ i : α × β, ∑ j : α × β,
            ((‖W i j‖ ^ 2 * (aM i ^ 2 / (aM i + t * bα j.1)) : ℝ) : ℂ) := by
          rw [hMh.eq, hMspec]
          calc (UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ * (UA * Xhat * UBᴴ)).trace
              = (UA * (diagonal (fun i => (aM i : ℂ)) * (UAᴴ * UA) * Xhat) * UBᴴ).trace := by
                simp [Matrix.mul_assoc]
            _ = (Wᴴ * (diagonal (fun i => (aM i : ℂ)) * Xhat)).trace := by
                rw [hUA_u1, Matrix.mul_one, Matrix.trace_mul_cycle]
                simp [W, conjTranspose_mul, Matrix.mul_assoc]
            _ = ∑ i : α × β, ∑ j : α × β, star (W i j) * ((aM i : ℂ) * Xhat i j) := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ, ↓reduceIte]
                exact Finset.sum_comm
            _ = ∑ i : α × β, ∑ j : α × β,
                ((‖W i j‖ ^ 2 * (aM i ^ 2 / (aM i + t * bα j.1)) : ℝ) : ℂ) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                simp only [Xhat, Matrix.of_apply]
                have hconj : star (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                calc star (W i j) * ((aM i : ℂ) * (((aM i / (aM i + t * bα j.1) : ℝ) : ℂ) * W i j))
                    = (star (W i j) * W i j) * ((aM i : ℂ) * ((aM i / (aM i + t * bα j.1) : ℝ) : ℂ)) := by ring
                  _ = ((‖W i j‖ ^ 2 * (aM i ^ 2 / (aM i + t * bα j.1)) : ℝ) : ℂ) := by
                      rw [hconj]; push_cast; ring
        unfold hsRe; rw [hc]; simp only [Complex.re_sum, Complex.ofReal_re]
      have htr_M : (M.trace).re = ∑ i : α × β, ∑ j : α × β, ‖W i j‖ ^ 2 * aM i := by
        have hMspec : M = UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ := by
          simpa [UA, aM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hMh.spectral_theorem
        have htr1 : (M.trace).re = ∑ i : α × β, aM i := by
          rw [hMspec, Matrix.trace_mul_cycle, hUA_u1, Matrix.one_mul,
            Matrix.trace_diagonal]
          simp
        rw [htr1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        have hrow : ∑ j : α × β, ‖W i j‖ ^ 2 = 1 := by
          have hc : (∑ j : α × β, ((‖W i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
            have h1 : (W * Wᴴ) i i = 1 := by
              have : W * Wᴴ = 1 := by
                simp only [W, conjTranspose_mul, conjTranspose_conjTranspose]
                rw [Matrix.mul_assoc, ← Matrix.mul_assoc UB, hUB_u2, Matrix.one_mul,
                  hUA_u1]
              rw [this]; simp
            rw [← h1, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          exact_mod_cast hc
        rw [hrow, one_mul]
      rw [htr_MX, htr_M, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have ht0 : 0 < t := ht
      have hd : 0 < aM i + t * bα j.1 := by
        have := hM.eigenvalues_pos i; have := hpt.eigenvalues_pos j.1; positivity
      have ht1 : 0 < 1 + t := by linarith
      field_simp [ht0.ne', hd.ne', ht1.ne']
      ring
    rw [(relEnt_eq_integral_kernel hM hBpd).1, setIntegral_congr_fun measurableSet_Ioi hker]
    have hgi : ∫ t in Set.Ioi (0 : ℝ), g t =
        ∑ i : α × β, ∑ j : α × β, ‖W i j‖ ^ 2 * (aM i * (Real.log (aM i) - Real.log (bα j.1))) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul,
            scalar_rel_ent_integral (hM.eigenvalues_pos i) (hpt.eigenvalues_pos j.1)]
        · intro j _
          exact (scalar_rel_ent_integrable (hM.eigenvalues_pos i) (hpt.eigenvalues_pos j.1)).const_mul _
      · intro i _
        exact integrable_finsetSum _ fun j _ =>
          (scalar_rel_ent_integrable (hM.eigenvalues_pos i) (hpt.eigenvalues_pos j.1)).const_mul _
    rw [hgi]
    have hsplit : ∀ i j : α × β,
        ‖W i j‖ ^ 2 * (aM i * (Real.log (aM i) - Real.log (bα j.1))) =
          ‖W i j‖ ^ 2 * (aM i * Real.log (aM i)) - ‖W i j‖ ^ 2 * (aM i * Real.log (bα j.1)) :=
      fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hfirst : ∑ i : α × β, ∑ j : α × β, ‖W i j‖ ^ 2 * (aM i * Real.log (aM i)) =
        -vnEntropy M := by
      unfold vnEntropy; simp only [hMh, ↓reduceDIte]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      have hrow : ∑ j : α × β, ‖W i j‖ ^ 2 = 1 := by
        have hc : (∑ j : α × β, ((‖W i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
          have h1 : (W * Wᴴ) i i = 1 := by
            have : W * Wᴴ = 1 := by
              simp only [W, conjTranspose_mul, conjTranspose_conjTranspose]
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc UB, hUB_u2, Matrix.one_mul,
                hUA_u1]
            rw [this]; simp
          rw [← h1, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        exact_mod_cast hc
      rw [hrow, one_mul]; simp [Real.negMulLog, aM]
    have hsecond : ∑ i : α × β, ∑ j : α × β, ‖W i j‖ ^ 2 * (aM i * Real.log (bα j.1)) =
        ∑ r : α, ∑ s : β,
          ((∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s)).re) *
            Real.log (bα r) := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp only
      have hpull : ∀ x : α × β, ‖W x (r, s)‖ ^ 2 * (aM x * Real.log (bα r)) =
          (‖W x (r, s)‖ ^ 2 * aM x) * Real.log (bα r) := fun _ => by ring
      simp_rw [hpull]
      rw [← Finset.sum_mul]
      congr 1
      have hMspec : M = UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ := by
        simpa [UA, aM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hMh.spectral_theorem
      have hc : (∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s)) =
          ∑ i : α × β, ((‖W i (r, s)‖ ^ 2 * aM i : ℝ) : ℂ) := by
        have hLHS : (∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s)) =
            (UBᴴ * M * UB) (r, s) (r, s) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hLHS, hMspec]
        have hmid : UBᴴ * (UA * diagonal (fun i => (aM i : ℂ)) * UAᴴ) * UB =
            Wᴴ * diagonal (fun i => (aM i : ℂ)) * W := by
          simp [W, conjTranspose_mul, Matrix.mul_assoc]
        rw [hmid]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconj : star (W i (r, s)) * W i (r, s) = ((‖W i (r, s)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc star (W i (r, s)) * (aM i : ℂ) * W i (r, s)
            = (star (W i (r, s)) * W i (r, s)) * (aM i : ℂ) := by ring
          _ = ((‖W i (r, s)‖ ^ 2 * aM i : ℝ) : ℂ) := by rw [hconj]; push_cast; ring
      rw [hc]; simp only [Complex.re_sum, Complex.ofReal_re]
    rw [hfirst, hsecond]
  rw [hrel_explicit]
  have hsum_rs : ∀ r : α,
      ∑ s : β, (∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s)).re =
        bα r := by
    intro r
    have hc : ∑ s : β, ∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s) =
        (bα r : ℂ) := by
      have hsimp : ∀ s : β,
          ∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s) =
            ∑ a : α, ∑ a' : α, star (Uα a r) * M (a, s) (a', s) * Uα a' r := by
        intro s
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single s]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single s]
          · simp [UB]
          · intro s' _ hs'; simp [UB, hs']
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro s' _ hs'
          exact Finset.sum_eq_zero fun x' _ => by simp [UB, hs']
        · intro h; exact absurd (Finset.mem_univ s) h
      simp_rw [hsimp]
      rw [Finset.sum_comm]
      have hswap : ∑ a : α, ∑ s : β, ∑ a' : α, star (Uα a r) * M (a, s) (a', s) * Uα a' r =
          (Uαᴴ * Mα * Uα) r r := by
        have hRHS : (Uαᴴ * Mα * Uα) r r =
            ∑ a' : α, ∑ a : α, ∑ s : β, star (Uα a r) * M (a, s) (a', s) * Uα a' r := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Mα, Matrix.of_apply,
            Finset.mul_sum, Finset.sum_mul]
        rw [hRHS]
        calc ∑ a : α, ∑ s : β, ∑ a' : α, star (Uα a r) * M (a, s) (a', s) * Uα a' r
            = ∑ a : α, ∑ a' : α, ∑ s : β, star (Uα a r) * M (a, s) (a', s) * Uα a' r :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a' : α, ∑ a : α, ∑ s : β, star (Uα a r) * M (a, s) (a', s) * Uα a' r :=
              Finset.sum_comm
      rw [hswap]
      have hUα_u1 : Uαᴴ * Uα = 1 := hαh.eigenvectorUnitary.2.1
      have hMα_spec : Mα = Uα * diagonal (fun i => (bα i : ℂ)) * Uαᴴ := by
        simpa [Uα, bα, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hαh.spectral_theorem
      have hdiag : Uαᴴ * Mα * Uα = diagonal (fun i => (bα i : ℂ)) := by
        rw [hMα_spec]
        calc Uαᴴ * ((Uα * diagonal (fun i => (bα i : ℂ))) * Uαᴴ) * Uα
            = (Uαᴴ * Uα) * diagonal (fun i => (bα i : ℂ)) * (Uαᴴ * Uα) := by
                simp only [Matrix.mul_assoc]
          _ = diagonal (fun i => (bα i : ℂ)) := by
                rw [hUα_u1, Matrix.one_mul, Matrix.mul_one]
      rw [hdiag]; simp
    have hre := congrArg Complex.re hc
    simpa using hre
  have hterm_eq :
      ∑ r : α, ∑ s : β,
        ((∑ x : α × β, ∑ x' : α × β, star (UB x (r, s)) * M x x' * UB x' (r, s)).re) *
          Real.log (bα r) = -vnEntropy Mα := by
    rw [show vnEntropy Mα = ∑ r : α, Real.negMulLog (bα r) by unfold vnEntropy; rw [dif_pos hαh]]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, hsum_rs r]
    simp [Real.negMulLog, bα]
  rw [hterm_eq]; ring

private lemma vnEntropy_scale_id {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (hm : 0 < m) (M : Matrix α α ℂ) (hM : M.PosDef) (htr : M.trace = 1) :
    let K : Matrix (Fin m × α) (Fin m × α) ℂ :=
      Matrix.of fun x y => if x.1 = y.1 then ((m : ℂ)⁻¹) * M x.2 y.2 else 0
    vnEntropy K = vnEntropy M + Real.log (m : ℝ) := by
  intro K
  have hMh := hM.isHermitian
  have hKh : K.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, a'⟩
    simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have := congr_fun (congr_fun hMh.eq a) a'
      simp only [Matrix.conjTranspose_apply] at this
      simp [this]
    · simp [hij, Ne.symm hij]
  let U : Matrix α α ℂ := hMh.eigenvectorUnitary
  let lam : α → ℝ := hMh.eigenvalues
  let UK : Matrix (Fin m × α) (Fin m × α) ℂ :=
    Matrix.of fun x y => if x.1 = y.1 then U x.2 y.2 else 0
  have hUK_u1 : UKᴴ * UK = 1 := by
    ext ⟨i, a⟩ ⟨j, a'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UK, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U] using
          congr_fun (congr_fun hMh.eigenvectorUnitary.2.1 a) a'
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [Prod.mk.injEq, hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨k, _⟩ _ => ?_
      by_cases hk : k = i
      · subst hk; simp [hij]
      · simp [hk]
  have hKspec : K = UK * diagonal (fun y : Fin m × α => ((lam y.2 / (m : ℝ) : ℝ) : ℂ)) * UKᴴ := by
    ext ⟨i, a⟩ ⟨j, a'⟩
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      UK, K, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hspec := congr_fun (congr_fun hMh.spectral_theorem a) a'
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Matrix.mul_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Matrix.conjTranspose_apply] at hspec
        rw [hspec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun ⟨k, _⟩ _ => ?_
      by_cases hk : i = k
      · subst hk; simp [Ne.symm hij]
      · simp [hk]
  have hpoly : K.charpoly = ∏ y : Fin m × α, (Polynomial.X - Polynomial.C ((lam y.2 / (m : ℝ) : ℝ) : ℂ)) := by
    have hsim : UKᴴ * K * UK = diagonal (fun y : Fin m × α => ((lam y.2 / (m : ℝ) : ℝ) : ℂ)) := by
      rw [hKspec]
      let Dk := diagonal (fun y : Fin m × α => ((lam y.2 / (m : ℝ) : ℝ) : ℂ))
      change UKᴴ * (UK * Dk * UKᴴ) * UK = Dk
      calc UKᴴ * (UK * Dk * UKᴴ) * UK
          = (UKᴴ * UK) * Dk * (UKᴴ * UK) := by simp [Matrix.mul_assoc]
        _ = Dk := by rw [hUK_u1, Matrix.one_mul, Matrix.mul_one]
    have hU2 : UK * UKᴴ = 1 := mul_eq_one_comm.mp hUK_u1
    have hcp : (UKᴴ * K * UK).charpoly = K.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [← hcp, hsim, Matrix.charpoly_diagonal]
  have hsort : Multiset.map hKh.eigenvalues Finset.univ.val =
      Multiset.map (fun y : Fin m × α => lam y.2 / (m : ℝ)) Finset.univ.val := by
    have h1 := hKh.charpoly_eq
    rw [hpoly] at h1
    have hroots := congrArg Polynomial.roots h1
    have hr : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (f : γ → ℝ),
        (∏ i : γ, (Polynomial.X - Polynomial.C (f i : ℂ))).roots =
          Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
      intro γ _ _ f
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    have hroots' : Multiset.map (fun i => (hKh.eigenvalues i : ℂ)) Finset.univ.val =
        Multiset.map (fun y : Fin m × α => ((lam y.2 / (m : ℝ) : ℝ) : ℂ)) Finset.univ.val :=
      (hr hKh.eigenvalues).symm.trans (hroots.symm.trans (hr (fun y : Fin m × α => lam y.2 / (m : ℝ))))
    have hmap := congrArg (Multiset.map Complex.re) hroots'
    simpa [Multiset.map_map, Function.comp_def] using hmap
  have hsum_lam : ∑ a : α, lam a = 1 := by
    have hspec : M = U * diagonal (fun a => (lam a : ℂ)) * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hMh.spectral_theorem
    have := congrArg Complex.re htr
    have hU_u1 : Uᴴ * U = 1 := hMh.eigenvectorUnitary.2.1
    rw [hspec, Matrix.trace_mul_cycle, hU_u1, Matrix.one_mul,
      Matrix.trace_diagonal] at this
    simpa using this
  unfold vnEntropy
  simp only [hKh, hMh, ↓reduceDIte]
  have heq := congrArg (fun ms => (ms.map Real.negMulLog).sum) hsort
  simp only [Multiset.map_map, Function.comp_def] at heq
  have heq' : ∑ i : Fin m × α, Real.negMulLog (hKh.eigenvalues i) =
      ∑ y : Fin m × α, Real.negMulLog (lam y.2 / (m : ℝ)) := heq
  rw [heq']
  change ∑ y : Fin m × α, Real.negMulLog (lam y.2 / (m : ℝ)) =
    ∑ a : α, Real.negMulLog (lam a) + Real.log (m : ℝ)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hterm : ∀ a : α, Real.negMulLog (lam a / (m : ℝ)) =
      (m : ℝ)⁻¹ * (Real.negMulLog (lam a) + lam a * Real.log (m : ℝ)) := by
    intro a
    unfold Real.negMulLog
    rw [Real.log_div (hM.eigenvalues_pos a).ne' hmR.ne']
    field_simp [hmR.ne']; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hmR.ne', one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    hsum_lam, one_mul]

private lemma ssa_posDef {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]
    (M : Matrix (α × (β × γ)) (α × (β × γ)) ℂ)
    (hM : M.PosDef) (htr : M.trace = 1) :
    let m : ℕ := Fintype.card α
    let Mβγ : Matrix (β × γ) (β × γ) ℂ :=
      Matrix.of fun y y' => ∑ a : α, M (a, y) (a, y')
    let Mαγ : Matrix (α × γ) (α × γ) ℂ :=
      Matrix.of fun z z' => ∑ b : β, M (z.1, (b, z.2)) (z'.1, (b, z'.2))
    let Mγ : Matrix γ γ ℂ :=
      Matrix.of fun c c' => ∑ a : α, ∑ b : β, M (a, (b, c)) (a, (b, c'))
    vnEntropy M + vnEntropy Mγ ≤ vnEntropy Mαγ + vnEntropy Mβγ := by
  intro m Mβγ Mαγ Mγ
  have hm : 0 < m := Fintype.card_pos
  let e : α ≃ Fin m := Fintype.equivFin α
  -- Reindex α to Fin m and swap (β, γ) to (γ, β) so Mαγ is the first marginal
  let eFull : α × (β × γ) ≃ Fin m × (γ × β) :=
    (Equiv.prodCongr e (Equiv.prodComm β γ))
  let M' : Matrix (Fin m × (γ × β)) (Fin m × (γ × β)) ℂ := Matrix.reindex eFull eFull M
  let eαγ : α × γ ≃ Fin m × γ := Equiv.prodCongr e (Equiv.refl γ)
  let Mαγ' : Matrix (Fin m × γ) (Fin m × γ) ℂ := Matrix.reindex eαγ eαγ Mαγ
  let B' : Matrix (Fin m × (γ × β)) (Fin m × (γ × β)) ℂ :=
    Matrix.of fun x y => if x.2.2 = y.2.2 then Mαγ' (x.1, x.2.1) (y.1, y.2.1) else 0
  -- Twirl family on Fin m
  let U : Fin m × Fin m → Matrix (Fin m × (γ × β)) (Fin m × (γ × β)) ℂ := fun pq =>
    Matrix.of fun x y => if x.2 = y.2 then weylShift hm pq.1 pq.2 x.1 y.1 else 0
  have hU_unit : ∀ pq : Fin m × Fin m, (U pq)ᴴ * U pq = 1 ∧ U pq * (U pq)ᴴ = 1 := by
    intro pq
    obtain ⟨h1, h2⟩ := weylShift_unitary hm pq.1 pq.2
    constructor <;> ext ⟨i, u⟩ ⟨j, v⟩
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv
        rw [Fintype.sum_prod_type]
        dsimp only
        have : ∀ k : Fin m, ∑ w : γ × β,
            star (if w = u then weylShift hm pq.1 pq.2 k i else 0) *
            (if w = u then weylShift hm pq.1 pq.2 k j else 0) =
            star (weylShift hm pq.1 pq.2 k i) * weylShift hm pq.1 pq.2 k j := by
          intro k; rw [Finset.sum_eq_single u]
          · rw [if_pos rfl, if_pos rfl]
          · intro w _ hw; rw [if_neg hw, star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [Finset.sum_congr rfl fun k _ => this k]
        have := congr_fun (congr_fun h1 i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · simp only [Prod.mk.injEq, huv, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨k, w⟩ _ => ?_
        dsimp only
        by_cases hwu : w = u
        · rw [hwu, if_pos rfl, if_neg huv, mul_zero]
        · rw [if_neg hwu, star_zero, zero_mul]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv
        rw [Fintype.sum_prod_type]
        dsimp only
        have : ∀ k : Fin m, ∑ w : γ × β,
            (if u = w then weylShift hm pq.1 pq.2 i k else 0) *
            star (if u = w then weylShift hm pq.1 pq.2 j k else 0) =
            weylShift hm pq.1 pq.2 i k * star (weylShift hm pq.1 pq.2 j k) := by
          intro k; rw [Finset.sum_eq_single u]
          · rw [if_pos rfl, if_pos rfl]
          · intro w _ hw; rw [if_neg (Ne.symm hw), zero_mul]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [Finset.sum_congr rfl fun k _ => this k]
        have := congr_fun (congr_fun h2 i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · simp only [Prod.mk.injEq, huv, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨k, w⟩ _ => ?_
        dsimp only
        by_cases hwu : u = w
        · rw [hwu, if_pos rfl, if_neg (Ne.symm (hwu ▸ huv)), star_zero, mul_zero]
        · rw [if_neg hwu, zero_mul]
  -- PosDef of M', Mαγ', Mβγ, Mγ, B', and their twirls
  have hpd_sub : ∀ {δ₁ δ₂ : Type} [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
      [Nonempty δ₁] (K : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ), K.PosDef →
      (Matrix.of fun y y' : δ₂ => ∑ x : δ₁, K (x, y) (x, y')).PosDef := by
    intro δ₁ δ₂ _ _ _ _ _ K hK
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {v} hv => ?_⟩
    · ext y y'
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun x _ => congr_fun (congr_fun hK.isHermitian.eq (x, y)) (x, y')
    · obtain ⟨x0⟩ := ‹Nonempty δ₁›
      have hterm : ∀ x : δ₁, 0 ≤ star (fun y => v y) ⬝ᵥ
          (Matrix.of fun y y' : δ₂ => K (x, y) (x, y')).mulVec v := by
        intro x
        let w : δ₁ × δ₂ → ℂ := fun p => if p.1 = x then v p.2 else 0
        have heq : star v ⬝ᵥ (Matrix.of fun y y' : δ₂ => K (x, y) (x, y')).mulVec v =
            star w ⬝ᵥ K.mulVec w := by
          have hw_eq : ∀ y : δ₂, w (x, y) = v y := fun y => if_pos rfl
          have hw_ne : ∀ (x' : δ₁) (y : δ₂), x' ≠ x → w (x', y) = 0 := fun x' y h => if_neg h
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun i _ => ?_
            change star (v i) * _ = star (w (x, i)) * _
            rw [hw_eq i]; congr 1
            rw [Finset.sum_eq_single x]
            · refine Finset.sum_congr rfl fun j _ => by rw [hw_eq j]
            · intro x' _ hx'; refine Finset.sum_eq_zero fun j _ => by rw [hw_ne x' j hx', mul_zero]
            · intro h; exact absurd (Finset.mem_univ x) h
          · intro x' _ hx'; refine Finset.sum_eq_zero fun i _ => by
              change star (w (x', i)) * _ = 0
              rw [hw_ne x' i hx', star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ x) h
        rw [heq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK.posSemidef).2 w
      have hpos0 : 0 < star v ⬝ᵥ (Matrix.of fun y y' : δ₂ => K (x0, y) (x0, y')).mulVec v := by
        let w : δ₁ × δ₂ → ℂ := fun p => if p.1 = x0 then v p.2 else 0
        have hw : w ≠ 0 := by
          intro hz; apply hv; ext y
          have := congr_fun hz (x0, y); simpa [w] using this
        have heq : star v ⬝ᵥ (Matrix.of fun y y' : δ₂ => K (x0, y) (x0, y')).mulVec v =
            star w ⬝ᵥ K.mulVec w := by
          have hw_eq : ∀ y : δ₂, w (x0, y) = v y := fun y => if_pos rfl
          have hw_ne : ∀ (x' : δ₁) (y : δ₂), x' ≠ x0 → w (x', y) = 0 := fun x' y h => if_neg h
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x0]
          · refine Finset.sum_congr rfl fun i _ => ?_
            change star (v i) * _ = star (w (x0, i)) * _
            rw [hw_eq i]; congr 1
            rw [Finset.sum_eq_single x0]
            · refine Finset.sum_congr rfl fun j _ => by rw [hw_eq j]
            · intro x' _ hx'; refine Finset.sum_eq_zero fun j _ => by rw [hw_ne x' j hx', mul_zero]
            · intro h; exact absurd (Finset.mem_univ x0) h
          · intro x' _ hx'; refine Finset.sum_eq_zero fun i _ => by
              change star (w (x', i)) * _ = 0
              rw [hw_ne x' i hx', star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ x0) h
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hw
      have hsum : star v ⬝ᵥ (Matrix.of fun y y' : δ₂ => ∑ x : δ₁, K (x, y) (x, y')).mulVec v =
          ∑ x : δ₁, star v ⬝ᵥ (Matrix.of fun y y' : δ₂ => K (x, y) (x, y')).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        calc ∑ y, ∑ y', ∑ x, star (v y) * (K (x, y) (x, y') * v y')
            = ∑ y, ∑ x, ∑ y', star (v y) * (K (x, y) (x, y') * v y') :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x, ∑ y, ∑ y', star (v y) * (K (x, y) (x, y') * v y') := Finset.sum_comm
      rw [hsum]
      exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun x _ => hterm x) (Finset.mem_univ x0))
  have hM'_pd : M'.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {v} hv => ?_⟩
    · ext x y
      simp only [Matrix.conjTranspose_apply, M', Matrix.reindex_apply, Matrix.submatrix_apply]
      exact congr_fun (congr_fun hM.isHermitian.eq (eFull.symm x)) (eFull.symm y)
    · have hw : (v ∘ eFull) ≠ 0 := by
        intro hz; apply hv; ext x
        have := congr_fun hz (eFull.symm x); simpa using this
      have heq : star v ⬝ᵥ M'.mulVec v = star (v ∘ eFull) ⬝ᵥ M.mulVec (v ∘ eFull) := by
        simp only [dotProduct, Matrix.mulVec, M', Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply]
        exact (eFull.sum_comp (fun x => star (v x) * ∑ y, M (eFull.symm x) (eFull.symm y) * v y)).symm.trans <|
          Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply]
            congr 1
            exact (eFull.sum_comp (fun y => M x (eFull.symm y) * v y)).symm.trans <|
              Finset.sum_congr rfl fun y _ => by simp
      rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hw
  have hMβγ_pd : Mβγ.PosDef := hpd_sub M hM
  have hMαγ_pd : Mαγ.PosDef := by
    let eSwap : α × (β × γ) ≃ β × (α × γ) :=
      { toFun := fun ⟨a, b, c⟩ => (b, (a, c))
        invFun := fun ⟨b, a, c⟩ => (a, (b, c))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hpd' : (Matrix.reindex eSwap eSwap M).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {v} hv => ?_⟩
      · ext x y
        exact congr_fun (congr_fun hM.isHermitian.eq (eSwap.symm x)) (eSwap.symm y)
      · have hw : (v ∘ eSwap) ≠ 0 := by
          intro hz; apply hv; ext x; simpa using congr_fun hz (eSwap.symm x)
        have heq : star v ⬝ᵥ (Matrix.reindex eSwap eSwap M).mulVec v =
            star (v ∘ eSwap) ⬝ᵥ M.mulVec (v ∘ eSwap) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact (eSwap.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply]; congr 1
            exact (eSwap.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hw
    exact hpd_sub (Matrix.reindex eSwap eSwap M) hpd'
  have hMαγ'_pd : Mαγ'.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {v} hv => ?_⟩
    · ext x y; exact congr_fun (congr_fun hMαγ_pd.isHermitian.eq (eαγ.symm x)) (eαγ.symm y)
    · have hw : (v ∘ eαγ) ≠ 0 := by
        intro hz; apply hv; ext x; simpa using congr_fun hz (eαγ.symm x)
      have heq : star v ⬝ᵥ Mαγ'.mulVec v = star (v ∘ eαγ) ⬝ᵥ Mαγ.mulVec (v ∘ eαγ) := by
        simp only [dotProduct, Matrix.mulVec, Mαγ', Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply]
        exact (eαγ.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
          simp only [Equiv.symm_apply_apply]; congr 1
          exact (eαγ.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
      rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hMαγ_pd).2 hw
  have hMγ_pd : Mγ.PosDef := by
    have : Mγ = Matrix.of fun c c' : γ => ∑ b : β, Mβγ (b, c) (b, c') := by
      ext c c'; simp only [Mγ, Mβγ, Matrix.of_apply]; exact Finset.sum_comm
    rw [this]; exact hpd_sub Mβγ hMβγ_pd
  have hB'_pd : B'.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {v} hv => ?_⟩
    · ext ⟨i, c, b⟩ ⟨j, c', b'⟩
      simp only [Matrix.conjTranspose_apply, B', Matrix.of_apply]
      by_cases hbb : b = b'
      · subst hbb; simpa using congr_fun (congr_fun hMαγ'_pd.isHermitian.eq (i, c)) (j, c')
      · simp [hbb, Ne.symm hbb]
    · obtain ⟨b0, hne⟩ : ∃ b0 : β, (fun ic : Fin m × γ => v (ic.1, (ic.2, b0))) ≠ 0 := by
        by_contra h; push_neg at h; apply hv; ext ⟨i, c, b⟩
        exact congr_fun (h b) (i, c)
      have hsum : star v ⬝ᵥ B'.mulVec v =
          ∑ b : β, star (fun ic : Fin m × γ => v (ic.1, (ic.2, b))) ⬝ᵥ
            Mαγ'.mulVec (fun ic : Fin m × γ => v (ic.1, (ic.2, b))) := by
        simp only [dotProduct, Matrix.mulVec, B', Matrix.of_apply, Fintype.sum_prod_type]
        calc ∑ i, ∑ c, ∑ b, star (v (i, (c, b))) *
              ∑ j, ∑ c', ∑ b', (if b = b' then Mαγ' (i, c) (j, c') else 0) * v (j, (c', b'))
            = ∑ i, ∑ c, ∑ b, star (v (i, (c, b))) *
              ∑ j, ∑ c', Mαγ' (i, c) (j, c') * v (j, (c', b)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun b _ => ?_
              congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c' _ => ?_
              rw [Finset.sum_eq_single b]
              · rw [if_pos rfl]
              · intro b' _ hb'; rw [if_neg (Ne.symm hb'), zero_mul]
              · intro h; exact absurd (Finset.mem_univ b) h
          _ = ∑ b, ∑ i, ∑ c, star (v (i, (c, b))) *
              ∑ j, ∑ c', Mαγ' (i, c) (j, c') * v (j, (c', b)) := by
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
      rw [hsum]
      let f : β → ℂ := fun b => star (fun ic : Fin m × γ => v (ic.1, (ic.2, b))) ⬝ᵥ Mαγ'.mulVec (fun ic : Fin m × γ => v (ic.1, (ic.2, b)))
      exact lt_of_lt_of_le ((Matrix.posDef_iff_dotProduct_mulVec.mp hMαγ'_pd).2 hne)
        (Finset.single_le_sum (f := f) (fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMαγ'_pd.posSemidef).2 _) (Finset.mem_univ b0))
  -- Identify twirls of M' and B'
  let Mtwirl : Matrix (Fin m × (γ × β)) (Fin m × (γ × β)) ℂ :=
    (((m * m : ℕ) : ℝ)⁻¹ : ℂ) • ∑ pq : Fin m × Fin m, U pq * M' * (U pq)ᴴ
  let Btwirl : Matrix (Fin m × (γ × β)) (Fin m × (γ × β)) ℂ :=
    (((m * m : ℕ) : ℝ)⁻¹ : ℂ) • ∑ pq : Fin m × Fin m, U pq * B' * (U pq)ᴴ
  have hMt_eq : Mtwirl = Matrix.of fun x y =>
      if x.1 = y.1 then ((m : ℂ)⁻¹) * (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ) x.2 y.2 else 0 := by
    have h := weyl_twirl_prod hm M'
    rw [show Mtwirl = (((m * m : ℕ) : ℝ)⁻¹ : ℂ) • ∑ pq : Fin m × Fin m, U pq * M' * (U pq)ᴴ from rfl, h]
    ext ⟨i, c, b⟩ ⟨j, c', b'⟩
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, M', eFull, Equiv.prodCongr_symm, Mβγ]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; congr 1
      exact e.symm.sum_comp (fun a => M (a, (b, c)) (a, (b', c')))
    · simp [hij]
  have hBt_eq : Btwirl = Matrix.of fun x y =>
      if x.1 = y.1 then ((m : ℂ)⁻¹) * (if x.2.2 = y.2.2 then Mγ x.2.1 y.2.1 else 0) else 0 := by
    have h := weyl_twirl_prod hm B'
    rw [show Btwirl = (((m * m : ℕ) : ℝ)⁻¹ : ℂ) • ∑ pq : Fin m × Fin m, U pq * B' * (U pq)ᴴ from rfl, h]
    ext ⟨i, c, b⟩ ⟨j, c', b'⟩
    simp only [Matrix.of_apply, B', Mαγ', eαγ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.refl_symm, Mαγ, Mγ]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; congr 1
      by_cases hbb : b = b'
      · subst hbb; simp only [↓reduceIte]
        exact e.symm.sum_comp (fun a => ∑ b0 : β, M (a, (b0, c)) (a, (b0, c')))
      · simp [hbb]
    · simp [hij]
  have hMt_pd : Mtwirl.PosDef := by
    rw [hMt_eq]
    have hMβγ'_pd : (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {v} hv => ?_⟩
      · ext x y; exact congr_fun (congr_fun hMβγ_pd.isHermitian.eq x.swap) y.swap
      · have hw : (v ∘ Equiv.prodComm β γ) ≠ 0 := by
          intro hz; apply hv; ext x; simpa using congr_fun hz x.swap
        have heq : star v ⬝ᵥ (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).mulVec v =
            star (v ∘ Equiv.prodComm β γ) ⬝ᵥ Mβγ.mulVec (v ∘ Equiv.prodComm β γ) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact ((Equiv.prodComm β γ).sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply, Equiv.prodComm_apply]; congr 1
            exact ((Equiv.prodComm β γ).sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_swap]
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hMβγ_pd).2 hw
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {v} hv => ?_⟩
    · ext ⟨i, u⟩ ⟨j, v'⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast]; congr 1; exact congr_fun (congr_fun hMβγ'_pd.isHermitian.eq u) v'
      · simp [hij, Ne.symm hij]
    · obtain ⟨i0, hne⟩ : ∃ i0 : Fin m, (fun u => v (i0, u)) ≠ 0 := by
        by_contra h; push_neg at h; apply hv; ext ⟨i, u⟩; exact congr_fun (h i) u
      have hsum : star v ⬝ᵥ (Matrix.of fun x y : Fin m × (γ × β) =>
            if x.1 = y.1 then ((m : ℂ)⁻¹) * (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ) x.2 y.2 else 0).mulVec v =
          ((m : ℂ)⁻¹) * ∑ i : Fin m, star (fun u => v (i, u)) ⬝ᵥ
            (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).mulVec (fun u => v (i, u)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [if_pos rfl, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by
            simp only [Pi.star_apply]; ring
        · intro j _ hji; refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => by rw [if_neg (Ne.symm hji), zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hpos : 0 < ∑ i : Fin m, star (fun u => v (i, u)) ⬝ᵥ
          (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).mulVec (fun u => v (i, u)) :=
        lt_of_lt_of_le ((Matrix.posDef_iff_dotProduct_mulVec.mp hMβγ'_pd).2 hne)
          (Finset.single_le_sum (f := fun i => star (fun u => v (i, u)) ⬝ᵥ (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).mulVec (fun u => v (i, u))) (fun i _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMβγ'_pd.posSemidef).2 _) (Finset.mem_univ i0))
      have hmpos : (0 : ℂ) < ((m : ℂ)⁻¹) := by
        have hR : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
        have hC : (0 : ℂ) < (((m : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hR
        simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hC
      exact mul_pos hmpos hpos
  have hBt_pd : Btwirl.PosDef := by
    rw [hBt_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun {v} hv => ?_⟩
    · ext ⟨i, c, b⟩ ⟨j, c', b'⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hbb : b = b'
        · subst hbb; rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast]; congr 1; exact congr_fun (congr_fun hMγ_pd.isHermitian.eq c) c'
        · simp [hbb, Ne.symm hbb]
      · simp [hij, Ne.symm hij]
    · obtain ⟨⟨i0, b0⟩, hne⟩ : ∃ ib : Fin m × β, (fun c => v (ib.1, (c, ib.2))) ≠ 0 := by
        by_contra h; push_neg at h; apply hv; ext ⟨i, c, b⟩; exact congr_fun (h (i, b)) c
      have hsum : star v ⬝ᵥ (Matrix.of fun x y : Fin m × (γ × β) =>
            if x.1 = y.1 then ((m : ℂ)⁻¹) * (if x.2.2 = y.2.2 then Mγ x.2.1 y.2.1 else 0) else 0).mulVec v =
          ((m : ℂ)⁻¹) * ∑ i : Fin m, ∑ b : β,
            star (fun c => v (i, (c, b))) ⬝ᵥ Mγ.mulVec (fun c => v (i, (c, b))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.sum_eq_single c]
          · rw [if_pos rfl]; simp only [Pi.star_apply]; ring
          · intro c'' _ hc''; rw [if_neg (Ne.symm hc''), mul_zero, zero_mul, mul_zero]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hpos : 0 < ∑ i : Fin m, ∑ b : β,
          star (fun c => v (i, (c, b))) ⬝ᵥ Mγ.mulVec (fun c => v (i, (c, b))) :=
        lt_of_lt_of_le ((Matrix.posDef_iff_dotProduct_mulVec.mp hMγ_pd).2 hne)
          (le_trans
            (Finset.single_le_sum (f := fun b => star (fun c : γ => v (i0, (c, b))) ⬝ᵥ Mγ.mulVec (fun c : γ => v (i0, (c, b)))) (fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMγ_pd.posSemidef).2 _) (Finset.mem_univ b0))
            (Finset.single_le_sum (f := fun i => ∑ b : β, star (fun c : γ => v (i, (c, b))) ⬝ᵥ Mγ.mulVec (fun c : γ => v (i, (c, b)))) (fun i _ => Finset.sum_nonneg fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMγ_pd.posSemidef).2 _)
              (Finset.mem_univ i0)))
      have hmpos : (0 : ℂ) < ((m : ℂ)⁻¹) := by
        have hR : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
        have hC : (0 : ℂ) < (((m : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hR
        simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hC
      exact mul_pos hmpos hpos
  -- Main inequality: relEnt Mtwirl Btwirl ≤ relEnt M' B'
  have hineq := relEnt_avg_le
    (fun pq : Fin m × Fin m => U pq * M' * (U pq)ᴴ)
    (fun pq : Fin m × Fin m => U pq * B' * (U pq)ᴴ)
    (fun pq => posDef_conj_unitary hM'_pd (hU_unit pq).2)
    (fun pq => posDef_conj_unitary hB'_pd (hU_unit pq).2)
    (by have h := hMt_pd; dsimp only [Mtwirl] at h; simpa [Fintype.card_prod, Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast, _root_.mul_inv_rev] using h)
    (by have h := hBt_pd; dsimp only [Btwirl] at h; simpa [Fintype.card_prod, Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast, _root_.mul_inv_rev] using h)
  have hrhs_eq :
      ((Fintype.card (Fin m × Fin m) : ℝ)⁻¹) *
        ∑ pq : Fin m × Fin m, relEnt (U pq * M' * (U pq)ᴴ) (U pq * B' * (U pq)ᴴ) =
      relEnt M' B' := by
    have hc : ∀ pq : Fin m × Fin m,
        relEnt (U pq * M' * (U pq)ᴴ) (U pq * B' * (U pq)ᴴ) = relEnt M' B' :=
      fun pq => relEnt_conj_unitary hM'_pd hB'_pd (hU_unit pq).1 (hU_unit pq).2
    simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (Fin m × Fin m) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := Fin m × Fin m)).ne'
    field_simp [hpos]
  dsimp only at hineq
  rw [show (((Fintype.card (Fin m × Fin m) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ pq : Fin m × Fin m, U pq * M' * (U pq)ᴴ = Mtwirl by
        simp [Mtwirl, Fintype.card_prod, Fintype.card_fin],
      show (((Fintype.card (Fin m × Fin m) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ pq : Fin m × Fin m, U pq * B' * (U pq)ᴴ = Btwirl by
        simp [Btwirl, Fintype.card_prod, Fintype.card_fin],
      hrhs_eq] at hineq
  have hre_mul : ∀ {p q : Type} [Fintype p] [Fintype q] (ep : p ≃ q) (P Q : Matrix p p ℂ),
      Matrix.reindex ep ep (P * Q) = Matrix.reindex ep ep P * Matrix.reindex ep ep Q := fun ep P Q => by
    ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (ep.symm.sum_comp _).symm
  have hre_add : ∀ {p q : Type} (ep : p ≃ q) (P Q : Matrix p p ℂ),
      Matrix.reindex ep ep (P + Q) = Matrix.reindex ep ep P + Matrix.reindex ep ep Q := fun _ _ _ => rfl
  have hre_smul : ∀ {p q : Type} (ep : p ≃ q) (c : ℂ) (P : Matrix p p ℂ),
      Matrix.reindex ep ep (c • P) = c • Matrix.reindex ep ep P := fun _ _ _ => rfl
  -- Evaluate RHS via relEnt_partialTrace_tensor_one
  let eAssoc : Fin m × (γ × β) ≃ (Fin m × γ) × β := (Equiv.prodAssoc _ _ _).symm
  have hRHS : relEnt M' B' = -vnEntropy M + vnEntropy Mαγ := by
    let M'' := Matrix.reindex eAssoc eAssoc M'
    have hM''_pd : M''.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {v} hv => ?_⟩
      · ext x y; exact congr_fun (congr_fun hM'_pd.isHermitian.eq (eAssoc.symm x)) (eAssoc.symm y)
      · have hw : (v ∘ eAssoc) ≠ 0 := by
          intro hz; apply hv; ext x; simpa using congr_fun hz (eAssoc.symm x)
        have heq : star v ⬝ᵥ M''.mulVec v = star (v ∘ eAssoc) ⬝ᵥ M'.mulVec (v ∘ eAssoc) := by
          simp only [dotProduct, Matrix.mulVec, M'', Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact (eAssoc.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply]; congr 1
            exact (eAssoc.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM'_pd).2 hw
    have hpt_eq : (Matrix.of fun z z' : Fin m × γ => ∑ b : β, M'' (z, b) (z', b)) = Mαγ' := by
      ext ⟨i, c⟩ ⟨j, c'⟩
      simp [M'', M', Mαγ', Mαγ, eAssoc, eFull, eαγ]
    have hpt_pd : (Matrix.of fun z z' : Fin m × γ => ∑ b : β, M'' (z, b) (z', b)).PosDef := by
      rw [hpt_eq]; exact hMαγ'_pd
    have hrel := relEnt_partialTrace_tensor_one M'' hM''_pd hpt_pd
    have hB''_eq : (Matrix.of fun x y : (Fin m × γ) × β =>
        if x.2 = y.2 then (Matrix.of fun z z' : Fin m × γ => ∑ b : β, M'' (z, b) (z', b)) x.1 y.1 else 0) =
        Matrix.reindex eAssoc eAssoc B' := by
      ext ⟨⟨i, c⟩, b⟩ ⟨⟨j, c'⟩, b'⟩
      rw [hpt_eq]; simp [B', eAssoc]
    have hB''_pd : (Matrix.reindex eAssoc eAssoc B').PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {v} hv => ?_⟩
      · ext x y; exact congr_fun (congr_fun hB'_pd.isHermitian.eq (eAssoc.symm x)) (eAssoc.symm y)
      · have hw : (v ∘ eAssoc) ≠ 0 := by intro hz; apply hv; ext x; simpa using congr_fun hz (eAssoc.symm x)
        have heq : star v ⬝ᵥ (Matrix.reindex eAssoc eAssoc B').mulVec v =
            star (v ∘ eAssoc) ⬝ᵥ B'.mulVec (v ∘ eAssoc) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact (eAssoc.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply]; congr 1
            exact (eAssoc.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hB'_pd).2 hw
    have hreidx_rel : relEnt M'' (Matrix.reindex eAssoc eAssoc B') = relEnt M' B' := by
      rw [(relEnt_eq_integral_kernel hM''_pd hB''_pd).1,
          (relEnt_eq_integral_kernel hM'_pd hB'_pd).1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      obtain ⟨X, hX, _⟩ := quad_form_identity hM'_pd hB'_pd ht
      have hX' : M'' * Matrix.reindex eAssoc eAssoc X +
          (t : ℂ) • (Matrix.reindex eAssoc eAssoc X * Matrix.reindex eAssoc eAssoc B') = M'' := by
        dsimp only [M'']
        rw [← hre_mul eAssoc, ← hre_mul eAssoc, ← hre_smul eAssoc, ← hre_add eAssoc, hX]
      rw [relEntKernel_eq hM''_pd hB''_pd ht hX', relEntKernel_eq hM'_pd hB'_pd ht hX]
      have hs1 : hsRe M'' (Matrix.reindex eAssoc eAssoc X) = hsRe M' X := by
        unfold hsRe
        have hc : M''ᴴ = Matrix.reindex eAssoc eAssoc M'ᴴ := by
          ext x y; simp [M'']
        rw [hc, ← hre_mul eAssoc]
        congr 1; simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact eAssoc.symm.sum_comp (fun x => (M'ᴴ * X) x x)
      have hs2 : M''.trace = M'.trace := by
        simp only [M'', Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact eAssoc.symm.sum_comp (fun x => M' x x)
      rw [hs1, hs2]
    dsimp only at hrel
    rw [hB''_eq, hpt_eq, hreidx_rel, vnEntropy_reindex eAssoc M', vnEntropy_reindex eFull M,
      vnEntropy_reindex eαγ Mαγ] at hrel
    exact hrel
  -- Evaluate LHS via relEnt_partialTrace_tensor_one + vnEntropy_scale_id
  have hLHS : relEnt Mtwirl Btwirl = -vnEntropy Mβγ + vnEntropy Mγ := by
    let eL : Fin m × (γ × β) ≃ (Fin m × γ) × β := (Equiv.prodAssoc _ _ _).symm
    let Mt'' := Matrix.reindex eL eL Mtwirl
    have hMt''_pd : Mt''.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {v} hv => ?_⟩
      · ext x y; exact congr_fun (congr_fun hMt_pd.isHermitian.eq (eL.symm x)) (eL.symm y)
      · have hw : (v ∘ eL) ≠ 0 := by intro hz; apply hv; ext x; simpa using congr_fun hz (eL.symm x)
        have heq : star v ⬝ᵥ Mt''.mulVec v = star (v ∘ eL) ⬝ᵥ Mtwirl.mulVec (v ∘ eL) := by
          simp only [dotProduct, Matrix.mulVec, Mt'', Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact (eL.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply]; congr 1
            exact (eL.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hMt_pd).2 hw
    let Kγ : Matrix (Fin m × γ) (Fin m × γ) ℂ :=
      Matrix.of fun x y => if x.1 = y.1 then ((m : ℂ)⁻¹) * Mγ x.2 y.2 else 0
    have hptL : (Matrix.of fun z z' : Fin m × γ => ∑ b : β, Mt'' (z, b) (z', b)) = Kγ := by
      ext ⟨i, c⟩ ⟨j, c'⟩
      simp only [Matrix.of_apply, Mt'', Matrix.reindex_apply, Matrix.submatrix_apply, eL,
        hMt_eq, Kγ, Mβγ, Mγ]
      by_cases hij : i = j
      · subst hij
        simp only [Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodComm_symm,
          Equiv.prodComm_apply, ↓reduceIte, ← Finset.mul_sum]
        congr 1; exact Finset.sum_comm
      · simp [hij]
    have hKγ_pd : Kγ.PosDef := by
      let eS : (Fin m × γ) × β ≃ β × (Fin m × γ) := Equiv.prodComm _ _
      let Ms := Matrix.reindex eS eS Mt''
      have hMs_pd : Ms.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun {v} hv => ?_⟩
        · ext x y; exact congr_fun (congr_fun hMt''_pd.isHermitian.eq (eS.symm x)) (eS.symm y)
        · have hw : (v ∘ eS) ≠ 0 := by intro hz; apply hv; ext x; simpa using congr_fun hz (eS.symm x)
          have heq : star v ⬝ᵥ Ms.mulVec v = star (v ∘ eS) ⬝ᵥ Mt''.mulVec (v ∘ eS) := by
            simp only [dotProduct, Matrix.mulVec, Ms, Matrix.reindex_apply, Matrix.submatrix_apply,
              Function.comp_apply]
            exact (eS.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
              simp only [Equiv.symm_apply_apply]; congr 1
              exact (eS.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
          rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hMt''_pd).2 hw
      rw [← hptL]
      exact hpd_sub Ms hMs_pd
    have hBt''_eq : (Matrix.of fun x y : (Fin m × γ) × β =>
        if x.2 = y.2 then (Matrix.of fun z z' : Fin m × γ => ∑ b : β, Mt'' (z, b) (z', b)) x.1 y.1 else 0) =
        Matrix.reindex eL eL Btwirl := by
      ext ⟨⟨i, c⟩, b⟩ ⟨⟨j, c'⟩, b'⟩
      rw [hptL]; simp only [Matrix.of_apply, Kγ, Matrix.reindex_apply, Matrix.submatrix_apply,
        eL, hBt_eq]
      by_cases hij : i = j <;> by_cases hbb : b = b' <;> simp [hij, hbb]
    have hrelL := relEnt_partialTrace_tensor_one Mt'' hMt''_pd (by rw [hptL]; exact hKγ_pd)
    have hBt''_pd : (Matrix.reindex eL eL Btwirl).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {v} hv => ?_⟩
      · ext x y; exact congr_fun (congr_fun hBt_pd.isHermitian.eq (eL.symm x)) (eL.symm y)
      · have hw : (v ∘ eL) ≠ 0 := by intro hz; apply hv; ext x; simpa using congr_fun hz (eL.symm x)
        have heq : star v ⬝ᵥ (Matrix.reindex eL eL Btwirl).mulVec v =
            star (v ∘ eL) ⬝ᵥ Btwirl.mulVec (v ∘ eL) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact (eL.sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
            simp only [Equiv.symm_apply_apply]; congr 1
            exact (eL.sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
        rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hBt_pd).2 hw
    have hreidxL : relEnt Mt'' (Matrix.reindex eL eL Btwirl) = relEnt Mtwirl Btwirl := by
      rw [(relEnt_eq_integral_kernel hMt''_pd hBt''_pd).1,
          (relEnt_eq_integral_kernel hMt_pd hBt_pd).1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      obtain ⟨X, hX, _⟩ := quad_form_identity hMt_pd hBt_pd ht
      have hX' : Mt'' * Matrix.reindex eL eL X +
          (t : ℂ) • (Matrix.reindex eL eL X * Matrix.reindex eL eL Btwirl) = Mt'' := by
        dsimp only [Mt'']
        rw [← hre_mul eL, ← hre_mul eL, ← hre_smul eL, ← hre_add eL, hX]
      rw [relEntKernel_eq hMt''_pd hBt''_pd ht hX', relEntKernel_eq hMt_pd hBt_pd ht hX]
      have hs1 : hsRe Mt'' (Matrix.reindex eL eL X) = hsRe Mtwirl X := by
        unfold hsRe
        have hc : Mt''ᴴ = Matrix.reindex eL eL Mtwirlᴴ := by ext x y; simp [Mt'']
        rw [hc, ← hre_mul eL]
        congr 1; simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact eL.symm.sum_comp (fun x => (Mtwirlᴴ * X) x x)
      have hs2 : Mt''.trace = Mtwirl.trace := by
        simp only [Mt'', Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact eL.symm.sum_comp (fun x => Mtwirl x x)
      rw [hs1, hs2]
    have htr_Mβγ : Mβγ.trace = 1 := by
      rw [← htr]; simp only [Mβγ, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
      calc ∑ x, ∑ y, ∑ a, M (a, x, y) (a, x, y)
          = ∑ x, ∑ a, ∑ y, M (a, x, y) (a, x, y) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ x, ∑ y, M (a, x, y) (a, x, y) := Finset.sum_comm
    have htr_Mγ : Mγ.trace = 1 := by
      rw [← htr]; simp only [Mγ, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
      calc ∑ c, ∑ a, ∑ b, M (a, b, c) (a, b, c)
          = ∑ a, ∑ c, ∑ b, M (a, b, c) (a, b, c) := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, M (a, b, c) (a, b, c) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr_Mβγ' : (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).trace = 1 := by
      rw [← htr_Mβγ]; simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (Equiv.prodComm β γ).symm.sum_comp (fun x => Mβγ x x)
    have hS_Mt : vnEntropy Mtwirl = vnEntropy Mβγ + Real.log (m : ℝ) := by
      rw [hMt_eq, vnEntropy_scale_id hm _ (by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun {v} hv => ?_⟩
        · ext x y; exact congr_fun (congr_fun hMβγ_pd.isHermitian.eq x.swap) y.swap
        · have hw : (v ∘ Equiv.prodComm β γ) ≠ 0 := by intro hz; apply hv; ext x; simpa using congr_fun hz x.swap
          have heq : star v ⬝ᵥ (Matrix.reindex (Equiv.prodComm β γ) (Equiv.prodComm β γ) Mβγ).mulVec v =
              star (v ∘ Equiv.prodComm β γ) ⬝ᵥ Mβγ.mulVec (v ∘ Equiv.prodComm β γ) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
              Function.comp_apply]
            exact ((Equiv.prodComm β γ).sum_comp _).symm.trans <| Finset.sum_congr rfl fun x _ => by
              simp only [Equiv.symm_apply_apply]; congr 1
              exact ((Equiv.prodComm β γ).sum_comp _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
          rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hMβγ_pd).2 hw) htr_Mβγ',
        vnEntropy_reindex (Equiv.prodComm β γ) Mβγ]
    have hS_Kγ : vnEntropy Kγ = vnEntropy Mγ + Real.log (m : ℝ) :=
      vnEntropy_scale_id hm Mγ hMγ_pd htr_Mγ
    dsimp only at hrelL
    rw [hBt''_eq, hptL, hreidxL, vnEntropy_reindex eL Mtwirl, hS_Mt, hS_Kγ] at hrelL
    linarith
  rw [hLHS, hRHS] at hineq
  linarith

/-! ## Section 5: Perturbation to general positive semidefinite matrices and SSA on `Idx d` -/

private lemma vnEntropy_perturb_tendsto {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ =>
        let ε : ℝ := (n + 2 : ℝ)⁻¹
        vnEntropy (((1 - ε : ℝ) : ℂ) • M + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)))
      Filter.atTop (nhds (vnEntropy M)) := by
  have hMh := hM.isHermitian
  have hval : ∀ n : ℕ,
      let ε : ℝ := (n + 2 : ℝ)⁻¹
      vnEntropy (((1 - ε : ℝ) : ℂ) • M + ((ε * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
        ∑ i : ι, Real.negMulLog ((1 - ε) * hMh.eigenvalues i + ε * c) := by
    intro n ε
    let Mε : Matrix ι ι ℂ := ((1 - ε : ℝ) : ℂ) • M + ((ε * c : ℝ) : ℂ) • 1
    have hMεh : Mε.IsHermitian := by
      simp [Mε, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hMh.eq]
    let U : Matrix ι ι ℂ := hMh.eigenvectorUnitary
    have hspec : M = U * diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hMh.spectral_theorem
    have hU1 : Uᴴ * U = 1 := hMh.eigenvectorUnitary.2.1
    have hU2 : U * Uᴴ = 1 := hMh.eigenvectorUnitary.2.2
    have hsim : Uᴴ * Mε * U =
        diagonal (fun i => (((1 - ε) * hMh.eigenvalues i + ε * c : ℝ) : ℂ)) := by
      dsimp only [Mε]
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU1]
      have h1 : Uᴴ * M * U = diagonal (fun i => (hMh.eigenvalues i : ℂ)) := by
        calc Uᴴ * M * U
            = Uᴴ * (U * diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ) * U :=
              congrArg (fun X => Uᴴ * X * U) hspec
          _ = (Uᴴ * U) * diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * U) :=
              by simp [Matrix.mul_assoc]
          _ = diagonal (fun i => (hMh.eigenvalues i : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hcp : Mε.charpoly =
        ∏ i : ι, (Polynomial.X - Polynomial.C (((1 - ε) * hMh.eigenvalues i + ε * c : ℝ) : ℂ)) := by
      have hcp_eq : (Uᴴ * Mε * U).charpoly = Mε.charpoly := by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
      rw [← hcp_eq, hsim, Matrix.charpoly_diagonal]
    have hsort : Multiset.map hMεh.eigenvalues Finset.univ.val =
        Multiset.map (fun i : ι => (1 - ε) * hMh.eigenvalues i + ε * c) Finset.univ.val := by
      have h1 := hMεh.charpoly_eq
      rw [hcp] at h1
      have hroots := congrArg Polynomial.roots h1
      have hr : ∀ f : ι → ℝ,
          (∏ i : ι, (Polynomial.X - Polynomial.C (f i : ℂ))).roots =
            Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
        intro f
        rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
        simp [Polynomial.roots_X_sub_C]
      have hroots' : Multiset.map (fun i : ι => (hMεh.eigenvalues i : ℂ)) Finset.univ.val =
          Multiset.map (fun i : ι => (((1 - ε) * hMh.eigenvalues i + ε * c : ℝ) : ℂ)) Finset.univ.val :=
        (hr hMεh.eigenvalues).symm.trans (hroots.symm.trans (hr (fun i : ι => (1 - ε) * hMh.eigenvalues i + ε * c)))
      have hmap := congrArg (Multiset.map Complex.re) hroots'
      simpa [Multiset.map_map, Function.comp_def] using hmap
    dsimp only [vnEntropy]; rw [dif_pos hMεh]
    have hsum := congrArg (fun ms => (ms.map Real.negMulLog).sum) hsort
    simp only [Multiset.map_map, Function.comp_def] at hsum
    exact hsum
  simp_rw [hval]
  unfold vnEntropy; simp only [hMh, ↓reduceDIte]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hε0 : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have harg : Filter.Tendsto
      (fun n : ℕ => (1 - (n + 2 : ℝ)⁻¹) * hMh.eigenvalues i + (n + 2 : ℝ)⁻¹ * c)
      Filter.atTop (nhds (hMh.eigenvalues i)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ)).sub hε0).mul (tendsto_const_nhds (x := hMh.eigenvalues i))).add (hε0.mul (tendsto_const_nhds (x := c)))
    simpa using this
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp harg

private lemma marginal_posSemidef {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef) :
    (marginal X ρ).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, marginal, star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : ((∀ k : X, j k = y k) ∧ (∀ k : X, i k = x k) ∧ (∀ k, k ∉ X → j k = i k)) ↔
        ((∀ k : X, i k = x k) ∧ (∀ k : X, j k = y k) ∧ (∀ k, k ∉ X → i k = j k)) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun k hk => (h3 k hk).symm⟩,
       fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun k hk => (h3 k hk).symm⟩⟩
    have hρij : star (ρ j i) = ρ i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ.isHermitian.eq i) j
    rw [if_congr hiff rfl rfl]
    split_ifs
    · exact hρij
    · exact star_zero ℂ
  · let e : Idx d ≃ SubIdx d X × SubIdx d (Xᶜ) :=
      { toFun := fun i => (fun k => i k.1, fun k => i k.1)
        invFun := fun p k => if hk : k ∈ X then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
        left_inv := fun i => by ext k; by_cases hk : k ∈ X <;> simp [hk]
        right_inv := fun ⟨x, y⟩ => by
          apply Prod.ext <;> ext ⟨k, hk⟩
          · simp [hk]
          · simp [Finset.mem_compl.mp hk] }
    have hsum : star v ⬝ᵥ (marginal X ρ).mulVec v =
        ∑ z : SubIdx d (Xᶜ),
          star (fun i : Idx d => if (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) = z then v (fun k : X => i k.1) else 0) ⬝ᵥ
          ρ.mulVec (fun i : Idx d => if (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) = z then v (fun k : X => i k.1) else 0) := by
      simp only [dotProduct, Matrix.mulVec, marginal, Finset.mul_sum, Finset.sum_mul]
      calc ∑ x : SubIdx d X, ∑ y : SubIdx d X, ∑ i : Idx d, ∑ j : Idx d,
            star (v x) * ((if (∀ k : X, i k = x k) ∧ (∀ k : X, j k = y k) ∧ (∀ k, k ∉ X → i k = j k)
              then ρ i j else 0) * v y)
          = ∑ i : Idx d, ∑ j : Idx d,
              if (∀ k, k ∉ X → i k = j k) then star (v (fun k : X => i k.1)) * (ρ i j * v (fun k : X => j k.1)) else 0 := by
            calc ∑ x : SubIdx d X, ∑ y : SubIdx d X, ∑ i : Idx d, ∑ j : Idx d,
                    star (v x) * ((if (∀ k : X, i k = x k) ∧ (∀ k : X, j k = y k) ∧ (∀ k, k ∉ X → i k = j k) then ρ i j else 0) * v y)
                = ∑ x, ∑ i, ∑ y, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ i, ∑ x, ∑ y, ∑ j, _ := Finset.sum_comm
              _ = ∑ i, ∑ x, ∑ j, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ x, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single (fun k : X => i k.1)]
            · rw [Finset.sum_eq_single (fun k : X => j k.1)]
              · by_cases hoff : ∀ k, k ∉ X → i k = j k
                · rw [if_pos ⟨fun _ => rfl, fun _ => rfl, fun k hk => hoff k hk⟩, if_pos hoff]
                · rw [if_neg (fun h => hoff h.2.2), if_neg hoff, zero_mul, mul_zero]
              · intro y _ hy
                have hny : ¬ (∀ k : X, j k = y k) := fun h => hy (funext fun k => (h k).symm)
                rw [if_neg (fun h => hny h.2.1), zero_mul, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x _ hx
              refine Finset.sum_eq_zero fun y _ => ?_
              have hnx : ¬ (∀ k : X, i k = x k) := fun h => hx (funext fun k => (h k).symm)
              rw [if_neg (fun h => hnx h.1), zero_mul, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ z : SubIdx d (Xᶜ), ∑ i : Idx d, ∑ j : Idx d,
              star (if (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) = z then v (fun k : X => i k.1) else 0) *
                (ρ i j * (if (fun k : (Xᶜ : Finset (Fin 4)) => j k.1) = z then v (fun k : X => j k.1) else 0)) := by
            calc ∑ i : Idx d, ∑ j : Idx d, (if ∀ k, k ∉ X → i k = j k then star (v (fun k : X => i k.1)) * (ρ i j * v (fun k : X => j k.1)) else 0)
                = ∑ i : Idx d, ∑ j : Idx d, ∑ z : SubIdx d (Xᶜ), star (if (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) = z then v (fun k : X => i k.1) else 0) * (ρ i j * (if (fun k : (Xᶜ : Finset (Fin 4)) => j k.1) = z then v (fun k : X => j k.1) else 0)) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  symm; rw [Finset.sum_eq_single (fun k : (Xᶜ : Finset (Fin 4)) => i k.1)]
                  · by_cases hoff : ∀ k, k ∉ X → i k = j k
                    · have heq : (fun k : (Xᶜ : Finset (Fin 4)) => j k.1) = (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) :=
                        funext fun k => (hoff k.1 (Finset.mem_compl.mp k.2)).symm
                      rw [if_pos hoff, if_pos heq, if_pos rfl]
                    · have hne : (fun k : (Xᶜ : Finset (Fin 4)) => j k.1) ≠ (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) := by
                        intro heq; apply hoff; intro k hk
                        exact (congr_fun heq ⟨k, Finset.mem_compl.mpr hk⟩).symm
                      rw [if_neg hoff, if_neg hne, mul_zero, mul_zero]
                  · intro z _ hz; simp [Ne.symm hz]
                  · intro h; exact absurd (Finset.mem_univ _) h
              _ = ∑ i : Idx d, ∑ z : SubIdx d (Xᶜ), ∑ j : Idx d, star (if (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) = z then v (fun k : X => i k.1) else 0) * (ρ i j * (if (fun k : (Xᶜ : Finset (Fin 4)) => j k.1) = z then v (fun k : X => j k.1) else 0)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ z : SubIdx d (Xᶜ), ∑ i : Idx d, ∑ j : Idx d, star (if (fun k : (Xᶜ : Finset (Fin 4)) => i k.1) = z then v (fun k : X => i k.1) else 0) * (ρ i j * (if (fun k : (Xᶜ : Finset (Fin 4)) => j k.1) = z then v (fun k : X => j k.1) else 0)) :=
                  Finset.sum_comm

    rw [hsum]
    exact Finset.sum_nonneg fun z _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 _

private lemma ssa_fin4 {d : Fin 4 → ℕ} (hd : ∀ k, 0 < d k)
    (ρ : Matrix (Idx d) (Idx d) ℂ) (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1)
    (X Y Z : Finset (Fin 4)) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    S ρ (X ∪ Y ∪ Z) + S ρ Z ≤ S ρ (X ∪ Z) + S ρ (Y ∪ Z) := by
  classical
  have hne_idx : Nonempty (Idx d) := ⟨fun k => ⟨0, hd k⟩⟩
  let D : ℕ := Fintype.card (Idx d)
  have hD_pos : 0 < D := Fintype.card_pos
  have hmarg_pert : ∀ (W : Finset (Fin 4)) (ε : ℝ),
      marginal W (((1 - ε : ℝ) : ℂ) • ρ + ((ε / (D : ℝ) : ℝ) : ℂ) • 1) =
        ((1 - ε : ℝ) : ℂ) • marginal W ρ +
          ((ε / (Fintype.card (SubIdx d W) : ℝ) : ℝ) : ℂ) • 1 := by
    intro W ε
    ext x y
    simp only [marginal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hsplit : ∀ i j : Idx d,
        (if (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ (∀ k, k ∉ W → i k = j k)
          then ((1 - ε : ℝ) : ℂ) * ρ i j + ((ε / (D : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0) else 0) =
        ((1 - ε : ℝ) : ℂ) * (if (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ (∀ k, k ∉ W → i k = j k)
          then ρ i j else 0) +
        ((ε / (D : ℝ) : ℝ) : ℂ) * (if (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ i = j then 1 else 0) := by
      intro i j
      by_cases h1 : (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k)
      · by_cases hij : i = j
        · subst hij
          rw [if_pos (⟨h1.1, h1.2, fun _ _ => rfl⟩ : (∀ k : W, i k = x k) ∧ (∀ k : W, i k = y k) ∧ ∀ k ∉ W, i k = i k), if_pos (⟨h1.1, h1.2, fun _ _ => rfl⟩ : (∀ k : W, i k = x k) ∧ (∀ k : W, i k = y k) ∧ ∀ k ∉ W, i k = i k), if_pos (rfl : i = i), if_pos (⟨h1.1, h1.2, rfl⟩ : (∀ k : W, i k = x k) ∧ (∀ k : W, i k = y k) ∧ i = i), mul_one]
        · by_cases hoff : ∀ k, k ∉ W → i k = j k
          · rw [if_pos (⟨h1.1, h1.2, hoff⟩ : (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ ∀ k ∉ W, i k = j k), if_pos (⟨h1.1, h1.2, hoff⟩ : (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ ∀ k ∉ W, i k = j k), if_neg hij, if_neg (fun h => hij h.2.2), mul_zero, add_zero]
          · rw [if_neg (fun h => hoff h.2.2), if_neg (fun h => hoff h.2.2), if_neg (fun h => hij h.2.2), mul_zero, mul_zero, add_zero]
      · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), mul_zero, mul_zero, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, mul_one]
      have hcnt : ∑ i : Idx d, ∑ j : Idx d,
          (if (∀ k : W, i k = x k) ∧ (∀ k : W, j k = x k) ∧ i = j then (1 : ℂ) else 0) =
          (Fintype.card (SubIdx d (Wᶜ)) : ℂ) := by
        have hdiag : ∀ i : Idx d,
            ∑ j : Idx d, (if (∀ k : W, i k = x k) ∧ (∀ k : W, j k = x k) ∧ i = j then (1 : ℂ) else 0) =
            if (∀ k : W, i k = x k) then 1 else 0 := by
          intro i; rw [Finset.sum_eq_single i]
          · by_cases hi : ∀ k : W, i k = x k
            · rw [if_pos ⟨hi, hi, rfl⟩, if_pos hi]
            · rw [if_neg (fun h => hi h.1), if_neg hi]
          · intro j _ hj; rw [if_neg (fun h => hj h.2.2.symm)]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [hdiag]
        have hcard : (Finset.univ.filter fun i : Idx d => ∀ k : W, i k = x k).card =
            Fintype.card (SubIdx d (Wᶜ)) := by
          rw [← Fintype.card_coe]
          refine (Fintype.card_of_bijective
            (f := fun y : SubIdx d (Wᶜ) =>
              (⟨fun k => if hk : k ∈ W then x ⟨k, hk⟩ else y ⟨k, Finset.mem_compl.mpr hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => by simp [k.2]⟩⟩ :
                {i : Idx d // i ∈ Finset.univ.filter fun i : Idx d => ∀ k : W, i k = x k}))
            ⟨?_, ?_⟩).symm
          · intro y1 y2 h; funext ⟨k, hk⟩
            have := congr_fun (congrArg Subtype.val h) k
            simpa [Finset.mem_compl.mp hk] using this
          · intro ⟨i, hi⟩
            refine ⟨fun k => i k.1, ?_⟩
            apply Subtype.ext; ext k
            by_cases hk : k ∈ W
            · simp [hk, (Finset.mem_filter.mp hi).2 ⟨k, hk⟩]
            · simp [hk]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      rw [hcnt]
      have hD_eq : D = Fintype.card (SubIdx d W) * Fintype.card (SubIdx d (Wᶜ)) := by
        let eW : Idx d ≃ SubIdx d W × SubIdx d (Wᶜ) :=
          { toFun := fun i => (fun k => i k.1, fun k => i k.1)
            invFun := fun p k => if hk : k ∈ W then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
            left_inv := fun i => by ext k; by_cases hk : k ∈ W <;> simp [hk]
            right_inv := fun ⟨x', y'⟩ => by
              apply Prod.ext <;> ext ⟨k, hk⟩
              · simp [hk]
              · simp [Finset.mem_compl.mp hk] }
        rw [show D = Fintype.card (Idx d) from rfl, Fintype.card_congr eW, Fintype.card_prod]
      have hWc : (Fintype.card (SubIdx d (Wᶜ)) : ℂ) ≠ 0 := by
        have : Nonempty (SubIdx d (Wᶜ)) := ⟨fun k => ⟨0, hd k.1⟩⟩
        exact_mod_cast (Fintype.card_pos (α := SubIdx d (Wᶜ))).ne'
      have hWp : (Fintype.card (SubIdx d W) : ℂ) ≠ 0 := by
        have : Nonempty (SubIdx d W) := ⟨fun k => ⟨0, hd k.1⟩⟩
        exact_mod_cast (Fintype.card_pos (α := SubIdx d W)).ne'
      rw [hD_eq]; push_cast; field_simp [hWc, hWp]
    · simp only [hxy, ↓reduceIte, mul_zero]
      have : ∑ i : Idx d, ∑ j : Idx d,
          (if (∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ i = j then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          have hne : ¬ ((∀ k : W, i k = x k) ∧ (∀ k : W, i k = y k)) := by
            rintro ⟨hx, hy⟩; apply hxy; ext k; rw [← hx k, hy k]
          rw [if_neg (fun h => hne ⟨h.1, h.2.1⟩)]
        · simp [hij]
      rw [this, mul_zero]
  have hstep : ∀ n : ℕ,
      let ε : ℝ := (n + 2 : ℝ)⁻¹
      let ρε : Matrix (Idx d) (Idx d) ℂ := ((1 - ε : ℝ) : ℂ) • ρ + ((ε / (D : ℝ) : ℝ) : ℂ) • 1
      S ρε (X ∪ Y ∪ Z) + S ρε Z ≤ S ρε (X ∪ Z) + S ρε (Y ∪ Z) := by
    intro n ε ρε
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_lt : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hρε_pd : ρε.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by simp [ρε, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hpsd.isHermitian.eq],
        fun {v} hv => ?_⟩
      have h1 : 0 ≤ ((1 - ε : ℝ) : ℂ) * (star v ⬝ᵥ ρ.mulVec v) := by
        exact mul_nonneg (by exact_mod_cast (show 0 ≤ 1 - ε by linarith)) ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v)
      have h2 : 0 < ((ε / (D : ℝ) : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
        have hvv : 0 < ∑ i : Idx d, ‖v i‖ ^ 2 := by
          obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi0))
            (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i0))
        have hdot : star v ⬝ᵥ v = ((∑ i : Idx d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [dotProduct]; push_cast
          refine Finset.sum_congr rfl fun i _ => by
            simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [hdot]
        exact_mod_cast mul_pos (div_pos hε_pos (by exact_mod_cast hD_pos)) hvv
      simp only [ρε, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos h1 h2
    have hρε_tr : ρε.trace = 1 := by
      simp only [ρε, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr, Matrix.trace_one]
      have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      rw [show Fintype.card (Idx d) = D from rfl]; push_cast; field_simp [hD_ne]; ring
    have hneX : Nonempty (SubIdx d X) := ⟨fun k => ⟨0, hd k.1⟩⟩
    have hneY : Nonempty (SubIdx d Y) := ⟨fun k => ⟨0, hd k.1⟩⟩
    have hneZ : Nonempty (SubIdx d Z) := ⟨fun k => ⟨0, hd k.1⟩⟩
    let eXYZ : SubIdx d (X ∪ Y ∪ Z) ≃ SubIdx d X × (SubIdx d Y × SubIdx d Z) :=
      { toFun := fun f =>
          (fun k => f ⟨k.1, by simp [k.2]⟩,
           (fun k => f ⟨k.1, by simp [k.2]⟩, fun k => f ⟨k.1, by simp [k.2]⟩))
        invFun := fun ⟨fx, fy, fz⟩ k =>
          if hx : k.1 ∈ X then fx ⟨k.1, hx⟩
          else if hy : k.1 ∈ Y then fy ⟨k.1, hy⟩
          else fz ⟨k.1, by
            have := k.2; simp only [Finset.mem_union] at this; tauto⟩
        left_inv := fun f => by
          ext ⟨k, hk⟩; by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y <;> simp [hx, hy]
        right_inv := fun ⟨fx, fy, fz⟩ => by
          refine Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk])
            (Prod.ext (funext fun ⟨k, hk⟩ => by
              simp [Finset.disjoint_right.mp hXY hk, hk])
              (funext fun ⟨k, hk⟩ => by
                simp [Finset.disjoint_right.mp hXZ hk, Finset.disjoint_right.mp hYZ hk])) }
    let eXZ : SubIdx d (X ∪ Z) ≃ SubIdx d X × SubIdx d Z :=
      { toFun := fun f => (fun k => f ⟨k.1, by simp [k.2]⟩, fun k => f ⟨k.1, by simp [k.2]⟩)
        invFun := fun ⟨fx, fz⟩ k => if hx : k.1 ∈ X then fx ⟨k.1, hx⟩ else fz ⟨k.1, by
          have := k.2; simp only [Finset.mem_union] at this; tauto⟩
        left_inv := fun f => by ext ⟨k, hk⟩; by_cases hx : k ∈ X <;> simp [hx]
        right_inv := fun ⟨fx, fz⟩ => by
          refine Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk])
            (funext fun ⟨k, hk⟩ => by simp [Finset.disjoint_right.mp hXZ hk]) }
    let eYZ : SubIdx d (Y ∪ Z) ≃ SubIdx d Y × SubIdx d Z :=
      { toFun := fun f => (fun k => f ⟨k.1, by simp [k.2]⟩, fun k => f ⟨k.1, by simp [k.2]⟩)
        invFun := fun ⟨fy, fz⟩ k => if hy : k.1 ∈ Y then fy ⟨k.1, hy⟩ else fz ⟨k.1, by
          have := k.2; simp only [Finset.mem_union] at this; tauto⟩
        left_inv := fun f => by ext ⟨k, hk⟩; by_cases hy : k ∈ Y <;> simp [hy]
        right_inv := fun ⟨fy, fz⟩ => by
          refine Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk])
            (funext fun ⟨k, hk⟩ => by simp [Finset.disjoint_right.mp hYZ hk]) }
    let M : Matrix (SubIdx d X × (SubIdx d Y × SubIdx d Z))
        (SubIdx d X × (SubIdx d Y × SubIdx d Z)) ℂ :=
      Matrix.reindex eXYZ eXYZ (marginal (X ∪ Y ∪ Z) ρε)
    have hM_pd : M.PosDef := by
      have hm_pd : (marginal (X ∪ Y ∪ Z) ρε).PosDef := by
        rw [hmarg_pert (X ∪ Y ∪ Z) ε, Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
          (marginal_posSemidef (X ∪ Y ∪ Z) hpsd).isHermitian.eq], fun {v} hv => ?_⟩
        have h1 : 0 ≤ ((1 - ε : ℝ) : ℂ) * (star v ⬝ᵥ (marginal (X ∪ Y ∪ Z) ρ).mulVec v) :=
          mul_nonneg (by exact_mod_cast (show 0 ≤ 1 - ε by linarith))
            ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (marginal_posSemidef (X ∪ Y ∪ Z) hpsd)).2 v)
        have hvv : 0 < ∑ i, ‖v i‖ ^ 2 := by
          obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi0))
            (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i0))
        have hdot : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [dotProduct]; push_cast
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have hcard_pos : (0 : ℝ) < (Fintype.card (SubIdx d (X ∪ Y ∪ Z)) : ℝ) := by
          have : Nonempty (SubIdx d (X ∪ Y ∪ Z)) := ⟨fun k => ⟨0, hd k.1⟩⟩
          exact_mod_cast Fintype.card_pos
        have h2 : 0 < ((ε / (Fintype.card (SubIdx d (X ∪ Y ∪ Z)) : ℝ) : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
          rw [hdot]; exact_mod_cast mul_pos (div_pos hε_pos hcard_pos) hvv
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos h1 h2
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext x y; exact congr_fun (congr_fun hm_pd.isHermitian.eq (eXYZ.symm x)) (eXYZ.symm y),
        fun {v} hv => ?_⟩
      have hw : (v ∘ eXYZ) ≠ 0 := by intro hz; apply hv; ext x; simpa using congr_fun hz (eXYZ.symm x)
      have heq : star v ⬝ᵥ M.mulVec v = star (v ∘ eXYZ) ⬝ᵥ (marginal (X ∪ Y ∪ Z) ρε).mulVec (v ∘ eXYZ) := by
        simp only [dotProduct, Matrix.mulVec, M, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply]
        exact (Equiv.sum_comp eXYZ _).symm.trans <| Finset.sum_congr rfl fun x _ => by
          simp only [Equiv.symm_apply_apply]; congr 1
          exact (Equiv.sum_comp eXYZ _).symm.trans <| Finset.sum_congr rfl fun y _ => by simp
      rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hm_pd).2 hw
    have hM_tr : M.trace = 1 := by
      have hm_tr : (marginal (X ∪ Y ∪ Z) ρε).trace = ρε.trace := by
        simp only [marginal, Matrix.trace, Matrix.diag]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (fun k : (X ∪ Y ∪ Z : Finset (Fin 4)) => i k.1)]
        · rw [Finset.sum_eq_single i]
          · rw [if_pos ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩]
          · intro j _ hj; rw [if_neg (fun h => hj (funext fun k => by
              by_cases hk : k ∈ X ∪ Y ∪ Z
              · exact (h.2.1 ⟨k, hk⟩).trans (h.1 ⟨k, hk⟩).symm
              · exact (h.2.2 k hk).symm))]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro x _ hx
          refine Finset.sum_eq_zero fun j _ => ?_
          have : ¬ (∀ k : (X ∪ Y ∪ Z : Finset (Fin 4)), i k = x k) := fun h => hx (funext fun k => (h k).symm)
          rw [if_neg (fun h => this h.1)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hρε_tr, ← hm_tr]; simp only [M, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eXYZ.symm (fun f => marginal (X ∪ Y ∪ Z) ρε f f)
    have hssa := ssa_posDef M hM_pd hM_tr
    have hpt_pair : ∀ (U V : Finset (Fin 4)) (hUV : Disjoint U V),
        ∀ (x y : SubIdx d V),
          (∑ u : SubIdx d U, marginal (U ∪ V) ρε
            (fun k => if hk : k.1 ∈ U then u ⟨k.1, hk⟩ else x ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩)
            (fun k => if hk : k.1 ∈ U then u ⟨k.1, hk⟩ else y ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩)) =
          marginal V ρε x y := by
      intro U V hUV x y
      simp only [marginal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have memV : ∀ (k : (U ∪ V : Finset (Fin 4))), k.1 ∉ U → k.1 ∈ V :=
        fun k hk => (Finset.mem_union.mp k.2).resolve_left hk
      by_cases hcond : (∀ k : V, i k = x k) ∧ (∀ k : V, j k = y k) ∧ (∀ k, k ∉ V → i k = j k)
      · rw [if_pos hcond]
        rw [Finset.sum_eq_single (fun k : U => i k.1)]
        · have hc : (∀ k : (U ∪ V : Finset (Fin 4)), i k = (if hk : k.1 ∈ U then i k.1 else x ⟨k.1, memV k hk⟩)) ∧
              (∀ k : (U ∪ V : Finset (Fin 4)), j k = (if hk : k.1 ∈ U then i k.1 else y ⟨k.1, memV k hk⟩)) ∧
              (∀ k, k ∉ U ∪ V → i k = j k) := by
            refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_, fun k hk => hcond.2.2 k (fun hV => hk (Finset.mem_union_right U hV))⟩
            · by_cases hU : k ∈ U
              · rw [dif_pos hU]
              · rw [dif_neg hU]; exact hcond.1 ⟨k, (Finset.mem_union.mp hk).resolve_left hU⟩
            · by_cases hU : k ∈ U
              · rw [dif_pos hU]; exact (hcond.2.2 k (Finset.disjoint_left.mp hUV hU)).symm
              · rw [dif_neg hU]; exact hcond.2.1 ⟨k, (Finset.mem_union.mp hk).resolve_left hU⟩
          rw [if_pos hc]
        · intro u _ hu
          have hne : ¬ (∀ k : (U ∪ V : Finset (Fin 4)), i k = if hk : k.1 ∈ U then u ⟨k.1, hk⟩ else x ⟨k.1, memV k hk⟩) := by
            intro h; apply hu; funext ⟨k, hk⟩
            have hk' := h ⟨k, Finset.mem_union_left V hk⟩
            rw [dif_pos hk] at hk'; exact hk'.symm
          rw [if_neg (fun h => hne h.1)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hne : ¬ ((∀ k : (U ∪ V : Finset (Fin 4)), i k = if hk : k.1 ∈ U then u ⟨k.1, hk⟩ else x ⟨k.1, memV k hk⟩) ∧
            (∀ k : (U ∪ V : Finset (Fin 4)), j k = if hk : k.1 ∈ U then u ⟨k.1, hk⟩ else y ⟨k.1, memV k hk⟩) ∧
            (∀ k, k ∉ U ∪ V → i k = j k)) := by
          rintro ⟨hi, hj, hoff⟩; apply hcond
          refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_, fun k hk => ?_⟩
          · have h1 := hi ⟨k, Finset.mem_union_right U hk⟩; rw [dif_neg (Finset.disjoint_right.mp hUV hk)] at h1; exact h1
          · have h1 := hj ⟨k, Finset.mem_union_right U hk⟩; rw [dif_neg (Finset.disjoint_right.mp hUV hk)] at h1; exact h1
          · by_cases hU : k ∈ U
            · have h1 := hi ⟨k, Finset.mem_union_left V hU⟩; have h2 := hj ⟨k, Finset.mem_union_left V hU⟩
              rw [dif_pos hU] at h1 h2; rw [h1, h2]
            · exact hoff k (by simp [hU, hk])
        rw [if_neg hne]
    have hmarg_cast : ∀ (W₁ W₂ : Finset (Fin 4)) (hW : W₁ = W₂)
        (f₁ g₁ : SubIdx d W₁) (f₂ g₂ : SubIdx d W₂),
        (∀ (k : Fin 4) (h1 : k ∈ W₁) (h2 : k ∈ W₂), f₁ ⟨k, h1⟩ = f₂ ⟨k, h2⟩) →
        (∀ (k : Fin 4) (h1 : k ∈ W₁) (h2 : k ∈ W₂), g₁ ⟨k, h1⟩ = g₂ ⟨k, h2⟩) →
        marginal W₁ ρε f₁ g₁ = marginal W₂ ρε f₂ g₂ := by
      intro W₁ W₂ hW f₁ g₁ f₂ g₂ hf hg
      subst hW
      have hf' : f₁ = f₂ := funext fun ⟨k, hk⟩ => hf k hk hk
      have hg' : g₁ = g₂ := funext fun ⟨k, hk⟩ => hg k hk hk
      rw [hf', hg']
    have hMβγ_eq : (Matrix.of fun y y' => ∑ a : SubIdx d X, M (a, y) (a, y')) =
        Matrix.reindex eYZ eYZ (marginal (Y ∪ Z) ρε) := by
      ext ⟨fy, fz⟩ ⟨fy', fz'⟩
      simp only [Matrix.of_apply, M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← hpt_pair X (Y ∪ Z) (Finset.disjoint_union_right.mpr ⟨hXY, hXZ⟩)
        (eYZ.symm (fy, fz)) (eYZ.symm (fy', fz'))]
      refine Finset.sum_congr rfl fun a _ => hmarg_cast (X ∪ Y ∪ Z) (X ∪ (Y ∪ Z)) (Finset.union_assoc X Y Z) _ _ _ _ ?_ ?_
      · intro k h1 h2; by_cases hx : k ∈ X
        · simp [eXYZ, hx]
        · by_cases hy : k ∈ Y <;> simp [eXYZ, eYZ, hx, hy]
      · intro k h1 h2; by_cases hx : k ∈ X
        · simp [eXYZ, hx]
        · by_cases hy : k ∈ Y <;> simp [eXYZ, eYZ, hx, hy]
    have hMαγ_eq : (Matrix.of fun z z' => ∑ b : SubIdx d Y, M (z.1, (b, z.2)) (z'.1, (b, z'.2))) =
        Matrix.reindex eXZ eXZ (marginal (X ∪ Z) ρε) := by
      ext ⟨fx, fz⟩ ⟨fx', fz'⟩
      simp only [Matrix.of_apply, M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← hpt_pair Y (X ∪ Z) (Finset.disjoint_union_right.mpr ⟨hXY.symm, hYZ⟩)
        (eXZ.symm (fx, fz)) (eXZ.symm (fx', fz'))]
      refine Finset.sum_congr rfl fun b _ => hmarg_cast (X ∪ Y ∪ Z) (Y ∪ (X ∪ Z)) (by ext k; simp; tauto) _ _ _ _ ?_ ?_
      · intro k h1 h2; by_cases hx : k ∈ X
        · have hy : k ∉ Y := Finset.disjoint_left.mp hXY hx; simp [eXYZ, eXZ, hx, hy]
        · by_cases hy : k ∈ Y <;> simp [eXYZ, eXZ, hx, hy]
      · intro k h1 h2; by_cases hx : k ∈ X
        · have hy : k ∉ Y := Finset.disjoint_left.mp hXY hx; simp [eXYZ, eXZ, hx, hy]
        · by_cases hy : k ∈ Y <;> simp [eXYZ, eXZ, hx, hy]
    have hMγ_eq : (Matrix.of fun c c' => ∑ a : SubIdx d X, ∑ b : SubIdx d Y, M (a, (b, c)) (a, (b, c'))) =
        marginal Z ρε := by
      ext fz fz'
      have h1 : ∀ a : SubIdx d X, ∑ b : SubIdx d Y, M (a, (b, fz)) (a, (b, fz')) =
          (Matrix.reindex eXZ eXZ (marginal (X ∪ Z) ρε)) (a, fz) (a, fz') := fun a => by
        rw [← hMαγ_eq]; rfl
      dsimp only [Matrix.of_apply]
      rw [Finset.sum_congr rfl fun a _ => h1 a]
      exact hpt_pair X Z hXZ fz fz'
    dsimp only at hssa
    rw [hMβγ_eq, hMαγ_eq, hMγ_eq] at hssa
    change vnEntropy (Matrix.reindex eXYZ eXYZ (marginal (X ∪ Y ∪ Z) ρε)) + vnEntropy (marginal Z ρε) ≤
      vnEntropy (Matrix.reindex eXZ eXZ (marginal (X ∪ Z) ρε)) +
      vnEntropy (Matrix.reindex eYZ eYZ (marginal (Y ∪ Z) ρε)) at hssa
    rw [vnEntropy_reindex eXYZ, vnEntropy_reindex eXZ, vnEntropy_reindex eYZ] at hssa
    exact hssa
  have htend : ∀ W : Finset (Fin 4),
      Filter.Tendsto
        (fun n : ℕ => S (((1 - (n + 2 : ℝ)⁻¹ : ℝ) : ℂ) • ρ + (((n + 2 : ℝ)⁻¹ / (D : ℝ) : ℝ) : ℂ) • 1) W)
        Filter.atTop (nhds (S ρ W)) := by
    intro W
    have hcard_pos : (0 : ℝ) < (Fintype.card (SubIdx d W) : ℝ) := by
      have : Nonempty (SubIdx d W) := ⟨fun k => ⟨0, hd k.1⟩⟩
      exact_mod_cast Fintype.card_pos
    have h := vnEntropy_perturb_tendsto (marginal W ρ) (marginal_posSemidef W hpsd)
      ((Fintype.card (SubIdx d W) : ℝ)⁻¹) (inv_pos.mpr hcard_pos)
    refine h.congr fun n => ?_
    unfold S; rw [hmarg_pert W ((n + 2 : ℝ)⁻¹)]; ring_nf
  exact le_of_tendsto_of_tendsto ((htend (X ∪ Y ∪ Z)).add (htend Z))
    ((htend (X ∪ Z)).add (htend (Y ∪ Z))) (Filter.Eventually.of_forall hstep)

/-! ## Section 6: Degenerate entropy identity and main theorem -/

private lemma S_empty {d : Fin 4 → ℕ} (hd : ∀ k, 0 < d k)
    (ρ : Matrix (Idx d) (Idx d) ℂ) (htr : ρ.trace = 1) :
    S ρ ∅ = 0 := by
  have h1 : marginal ∅ ρ = (1 : Matrix (SubIdx d ∅) (SubIdx d ∅) ℂ) := by
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp only [marginal, Finset.notMem_empty, not_false_eq_true, implies_true,
      true_and, IsEmpty.forall_iff, Matrix.one_apply, ↓reduceIte]
    rw [← htr, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (funext fun k => (h k trivial).symm))]
    · intro h; exact absurd (Finset.mem_univ i) h
  unfold S; rw [h1]
  have hH : (1 : Matrix (SubIdx d ∅) (SubIdx d ∅) ℂ).IsHermitian := Matrix.isHermitian_one
  unfold vnEntropy; simp only [hH, ↓reduceDIte]
  have hcard : Fintype.card (SubIdx d ∅) = 1 := Fintype.card_unique
  have hlam : ∀ i : SubIdx d ∅, hH.eigenvalues i = 1 := fun i => by
    have h := hH.eigenvalues_eq i
    have : (1 : Matrix (SubIdx d ∅) (SubIdx d ∅) ℂ).mulVec (hH.eigenvectorBasis i) =
        hH.eigenvectorBasis i := Matrix.one_mulVec _
    have hnorm : star (hH.eigenvectorBasis i) ⬝ᵥ hH.eigenvectorBasis i = 1 := by
      have hi := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
      simpa [dotProduct, mul_comm] using hi
    have hre : hH.eigenvalues i = (1 : ℂ).re := by
      rw [h, this, hnorm]; rfl
    simpa using hre
  simp [hlam, Real.negMulLog]

private lemma S_union_trivial {d : Fin 4 → ℕ} {k0 : Fin 4} (hk0 : d k0 = 1)
    (ρ : Matrix (Idx d) (Idx d) ℂ) (W : Finset (Fin 4)) :
    S ρ (W ∪ {k0}) = S ρ W := by
  classical
  have hsub : ∀ i j : Idx d, i k0 = j k0 := fun i j => by
    apply Fin.ext; have := (i k0).isLt; have := (j k0).isLt; omega
  let e : SubIdx d (W ∪ {k0} : Finset (Fin 4)) ≃ SubIdx d W :=
    { toFun := fun f k => f ⟨k.1, Finset.mem_union_left _ k.2⟩
      invFun := fun f k =>
        if hk : k.1 ∈ W then f ⟨k.1, hk⟩
        else ⟨0, by
          have : k.1 = k0 := by
            have := k.2; simp only [Finset.mem_union, Finset.mem_singleton] at this; tauto
          rw [this, hk0]; omega⟩
      left_inv := fun f => by
        ext ⟨k, hk⟩
        by_cases hW : k ∈ W
        · simp [hW]
        · have hk_eq : k = k0 := (Finset.mem_union.mp hk).elim (fun h => absurd h hW) Finset.mem_singleton.mp
          simp only [hW, ↓reduceDIte]
          have hlt : (f ⟨k, hk⟩).val < d k := (f ⟨k, hk⟩).isLt
          have hdk : d k = 1 := hk_eq ▸ hk0
          omega
      right_inv := fun f => by ext ⟨k, hk⟩; simp [hk] }
  have hre : Matrix.reindex e e (marginal (W ∪ {k0}) ρ) = marginal W ρ := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, marginal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff :
        ((∀ k : (W ∪ {k0} : Finset (Fin 4)), i k = e.symm x k) ∧ (∀ k : (W ∪ {k0} : Finset (Fin 4)), j k = e.symm y k) ∧
          (∀ k, k ∉ W ∪ {k0} → i k = j k)) ↔
        ((∀ k : W, i k = x k) ∧ (∀ k : W, j k = y k) ∧ (∀ k, k ∉ W → i k = j k)) := by
      constructor
      · rintro ⟨hi, hj, hoff⟩
        refine ⟨fun ⟨k, hk⟩ => by have := hi ⟨k, by simp [hk]⟩; simpa [e, hk] using this,
          fun ⟨k, hk⟩ => by have := hj ⟨k, by simp [hk]⟩; simpa [e, hk] using this,
          fun k hk => ?_⟩
        by_cases hkk : k = k0
        · subst hkk; exact hsub i j
        · exact hoff k (by simp [hk, hkk])
      · rintro ⟨hi, hj, hoff⟩
        refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_, fun k hk => hoff k (by simp at hk; tauto)⟩
        · by_cases hW : k ∈ W
          · simpa [e, hW] using hi ⟨k, hW⟩
          · have hke : k = k0 := (Finset.mem_union.mp hk).elim (fun h => absurd h hW) Finset.mem_singleton.mp
            apply Fin.ext
            simp only [e, Equiv.coe_fn_symm_mk, hW, ↓reduceDIte]
            have h1 : (i k).val < d k := (i k).isLt
            have hdk : d k = 1 := hke ▸ hk0
            omega
        · by_cases hW : k ∈ W
          · simpa [e, hW] using hj ⟨k, hW⟩
          · have hke : k = k0 := (Finset.mem_union.mp hk).elim (fun h => absurd h hW) Finset.mem_singleton.mp
            apply Fin.ext
            simp only [e, Equiv.coe_fn_symm_mk, hW, ↓reduceDIte]
            have h1 : (j k).val < d k := (j k).isLt
            have hdk : d k = 1 := hke ▸ hk0
            omega
    rw [if_congr hiff rfl rfl]
  unfold S
  rw [← hre, vnEntropy_reindex e]

theorem main : OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1.H1 := by
  intro d hd ⟨k, hk⟩ ρ hpsd htr
  have hcmi_nn : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      0 ≤ condMutualInfo ρ {a} {b} {c} := by
    intro a b c hab hac hbc
    unfold condMutualInfo
    have h := ssa_fin4 hd ρ hpsd htr {a} {b} {c}
      (Finset.disjoint_singleton.mpr hab)
      (Finset.disjoint_singleton.mpr hac)
      (Finset.disjoint_singleton.mpr hbc)
    linarith
  have hmi_nn : ∀ a b : Fin 4, a ≠ b → 0 ≤ mutualInfo ρ {a} {b} := by
    intro a b hab
    unfold mutualInfo
    have h := ssa_fin4 hd ρ hpsd htr {a} {b} ∅
      (Finset.disjoint_singleton.mpr hab)
      (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _)
    rw [S_empty hd ρ htr, Finset.union_empty, Finset.union_empty, Finset.union_empty] at h
    linarith
  have hmi_set_nn : ∀ (a : Fin 4) (V : Finset (Fin 4)), a ∉ V →
      0 ≤ mutualInfo ρ {a} V := by
    intro a V ha
    unfold mutualInfo
    have h := ssa_fin4 hd ρ hpsd htr {a} V ∅
      (Finset.disjoint_singleton_left.mpr ha)
      (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _)
    rw [S_empty hd ρ htr, Finset.union_empty, Finset.union_empty, Finset.union_empty] at h
    linarith
  have htriv : ∀ W : Finset (Fin 4), S ρ (insert k W) = S ρ W := fun W => by
    have : insert k W = W ∪ {k} := by ext x; simp
    rw [this]; exact S_union_trivial hk ρ W
  fin_cases k
  · -- k = 0 (A trivial)
    change ∀ W : Finset (Fin 4), S ρ (insert 0 W) = S ρ W at htriv
    have hA : S ρ {0} = 0 := by simpa [S_empty hd ρ htr] using htriv ∅
    have hAB : mutualInfo ρ {0} {1} = 0 := by
      unfold mutualInfo
      rw [hA, show ({0} ∪ {1} : Finset (Fin 4)) = insert 0 {1} by decide, htriv]; ring
    have hACD : mutualInfo ρ {0} {2, 3} = 0 := by
      unfold mutualInfo
      rw [hA, show ({0} ∪ {2, 3} : Finset (Fin 4)) = insert 0 {2, 3} by decide, htriv]; ring
    have hCDA : condMutualInfo ρ {2} {3} {0} = mutualInfo ρ {2} {3} := by
      unfold condMutualInfo mutualInfo
      rw [hA, show ({2} ∪ {0} : Finset (Fin 4)) = insert 0 {2} by decide,
          show ({3} ∪ {0} : Finset (Fin 4)) = insert 0 {3} by decide,
          show ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 0 ({2} ∪ {3}) by decide,
          htriv, htriv, htriv]; ring
    have h1 := hmi_nn 2 3 (by decide)
    have h2 := hcmi_nn 2 3 1 (by decide) (by decide) (by decide)
    rw [hAB, hACD, hCDA]; linarith
  · -- k = 1 (B trivial): RHS - LHS = 2 I(C:D|A) + I(A:D|C) + I(A:C|D) ≥ 0
    change ∀ W : Finset (Fin 4), S ρ (insert 1 W) = S ρ W at htriv
    have hB : S ρ {1} = 0 := by simpa [S_empty hd ρ htr] using htriv ∅
    have hAB : mutualInfo ρ {0} {1} = 0 := by
      unfold mutualInfo
      rw [hB, show ({0} ∪ {1} : Finset (Fin 4)) = insert 1 {0} by decide, htriv]; ring
    have hCDB : condMutualInfo ρ {2} {3} {1} = mutualInfo ρ {2} {3} := by
      unfold condMutualInfo mutualInfo
      rw [hB, show ({2} ∪ {1} : Finset (Fin 4)) = insert 1 {2} by decide,
          show ({3} ∪ {1} : Finset (Fin 4)) = insert 1 {3} by decide,
          show ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 1 ({2} ∪ {3}) by decide,
          htriv, htriv, htriv]; ring
    have h1 := hcmi_nn 2 3 0 (by decide) (by decide) (by decide)
    have h2 := hcmi_nn 0 3 2 (by decide) (by decide) (by decide)
    have h3 := hcmi_nn 0 2 3 (by decide) (by decide) (by decide)
    rw [hAB, hCDB]
    unfold mutualInfo condMutualInfo at h1 h2 h3 ⊢
    rw [show ({0} ∪ {2, 3} : Finset (Fin 4)) = {0, 2, 3} by decide,
        show ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} by decide,
        show ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} by decide,
        show ({3} ∪ {0} : Finset (Fin 4)) = {0, 3} by decide]
    rw [show ({2, 3} ∪ {0} : Finset (Fin 4)) = {0, 2, 3} by decide]
    rw [show ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} by decide,
        show ({3} ∪ {0} : Finset (Fin 4)) = {0, 3} by decide,
        show ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = {0, 2, 3} by decide] at h1
    rw [show ({0} ∪ {2} : Finset (Fin 4)) = {0, 2} by decide,
        show ({3} ∪ {2} : Finset (Fin 4)) = {2, 3} by decide,
        show ({0} ∪ {3} ∪ {2} : Finset (Fin 4)) = {0, 2, 3} by decide] at h2
    rw [show ({0} ∪ {3} : Finset (Fin 4)) = {0, 3} by decide,
        show ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} by decide,
        show ({0} ∪ {2} ∪ {3} : Finset (Fin 4)) = {0, 2, 3} by decide] at h3
    linarith
  · -- k = 2 (C trivial)
    change ∀ W : Finset (Fin 4), S ρ (insert 2 W) = S ρ W at htriv
    have hC : S ρ {2} = 0 := by simpa [S_empty hd ρ htr] using htriv ∅
    have hCD : mutualInfo ρ {2} {3} = 0 := by
      unfold mutualInfo
      rw [hC, show ({2} ∪ {3} : Finset (Fin 4)) = insert 2 {3} by decide, htriv]; ring
    have hCDA : condMutualInfo ρ {2} {3} {0} = 0 := by
      unfold condMutualInfo
      rw [show ({2} ∪ {0} : Finset (Fin 4)) = insert 2 {0} by decide,
          show ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 2 ({3} ∪ {0}) by decide,
          htriv, htriv]; ring
    have hCDB : condMutualInfo ρ {2} {3} {1} = 0 := by
      unfold condMutualInfo
      rw [show ({2} ∪ {1} : Finset (Fin 4)) = insert 2 {1} by decide,
          show ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 2 ({3} ∪ {1}) by decide,
          htriv, htriv]; ring
    have h1 := hmi_nn 0 1 (by decide)
    have h2 := hmi_set_nn 0 {2, 3} (by decide)
    rw [hCD, hCDA, hCDB]; linarith
  · -- k = 3 (D trivial)
    change ∀ W : Finset (Fin 4), S ρ (insert 3 W) = S ρ W at htriv
    have hD : S ρ {3} = 0 := by simpa [S_empty hd ρ htr] using htriv ∅
    have hCD : mutualInfo ρ {2} {3} = 0 := by
      unfold mutualInfo
      rw [hD, show ({2} ∪ {3} : Finset (Fin 4)) = insert 3 {2} by decide, htriv]; ring
    have hCDA : condMutualInfo ρ {2} {3} {0} = 0 := by
      unfold condMutualInfo
      rw [show ({3} ∪ {0} : Finset (Fin 4)) = insert 3 {0} by decide,
          show ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = insert 3 ({2} ∪ {0}) by decide,
          htriv, htriv]; ring
    have hCDB : condMutualInfo ρ {2} {3} {1} = 0 := by
      unfold condMutualInfo
      rw [show ({3} ∪ {1} : Finset (Fin 4)) = insert 3 {1} by decide,
          show ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = insert 3 ({2} ∪ {1}) by decide,
          htriv, htriv]; ring
    have h1 := hmi_nn 0 1 (by decide)
    have h2 := hmi_set_nn 0 {2, 3} (by decide)
    rw [hCD, hCDA, hCDB]; linarith

end OMA.P_quantum_zhang_yeung_inequality_von_neumann_entropy_R1_H1

theorem OMA.solution : OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1.H1 :=
  OMA.P_quantum_zhang_yeung_inequality_von_neumann_entropy_R1_H1.main
