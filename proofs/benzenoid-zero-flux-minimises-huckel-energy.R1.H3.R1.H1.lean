import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1
import Mathlib

/-!
# Pericondensed benzenoids with at most four hexagonal cells

Original self-contained proof of `OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1.H1`.
Credit: @yhay81

Method:
1. By translation and the three hexagonal-lattice involutions `(a,b) ↦ (b,a)`,
   `(a,b) ↦ (1 - a - b, b)`, and `(a,b) ↦ (1 - a, 1 - b)`, every pericondensed benzenoid
   with at most four cells reduces to one of three concrete graphs: phenalene (3 cells),
   pyrene (4 cells), and phenalene with an attached hexagon (4 cells).
2. Using `traceAbs_gauge` from `R1`, choose an explicit spanning-tree gauge reducing all
   edge phases to at most 4 independent flux angles `φ : Fin 4 → ℝ`.
3. By the Coulson integral identity `∫_{t>0} log(1 + t² r²) / t² dt = π |r|` and the
   Weinstein-Aronszajn identity on the bipartite block matrix `H = [[0, B], [Bᴴ, 0]]`,
   it suffices to show `Re det(I + t² B(φ) B(φ)ᴴ) ≤ Re det(I + t² B(0) B(0)ᴴ)` for all `t > 0`.
4. A verified sparse Laplace determinant evaluator expands `Re det(I + t² B(φ) B(φ)ᴴ)` into
   a nonnegative polynomial in `t²` whose coefficients are linear combinations of `cos(v · φ)`.
   Every coefficient is maximized at `φ = 0` by `cos x ≤ 1` together with the elementary
   bounds `1 - cos(a + b) ≤ 2((1 - cos a) + (1 - cos b))` and
   `1 - cos(a + b + c) ≤ 3((1 - cos a) + (1 - cos b) + (1 - cos c))`.
-/

namespace OMA.P_benzenoid_H1_aux

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

local instance instDecIsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

-- ===== Part 1: Elementary trigonometric and Coulson integral bounds =====

private lemma one_sub_cos_add_le (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]

private lemma one_sub_cos_add3_le (a b c : ℝ) :
    1 - Real.cos (a + b + c) ≤
      3 * ((1 - Real.cos a) + (1 - Real.cos b) + (1 - Real.cos c)) := by
  have hcos : ∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  rw [hcos (a + b + c), hcos a, hcos b, hcos c]
  have hsin : |Real.sin ((a + b + c) / 2)| ≤ |Real.sin (a / 2)| + |Real.sin (b / 2)| + |Real.sin (c / 2)| := by
    have hstep : ∀ x y : ℝ, |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := fun x y => by
      rw [Real.sin_add]
      calc |Real.sin x * Real.cos y + Real.cos x * Real.sin y|
          ≤ |Real.sin x * Real.cos y| + |Real.cos x * Real.sin y| := abs_add_le _ _
        _ = |Real.sin x| * |Real.cos y| + |Real.cos x| * |Real.sin y| := by rw [abs_mul, abs_mul]
        _ ≤ |Real.sin x| * 1 + 1 * |Real.sin y| := by
            gcongr
            · exact Real.abs_cos_le_one y
            · exact Real.abs_cos_le_one x
        _ = |Real.sin x| + |Real.sin y| := by ring
    calc |Real.sin ((a + b + c) / 2)|
        = |Real.sin ((a / 2 + b / 2) + c / 2)| := by ring_nf
      _ ≤ |Real.sin (a / 2 + b / 2)| + |Real.sin (c / 2)| := hstep _ _
      _ ≤ |Real.sin (a / 2)| + |Real.sin (b / 2)| + |Real.sin (c / 2)| := by linarith [hstep (a / 2) (b / 2)]
  have hsq : Real.sin ((a + b + c) / 2) ^ 2 ≤ (|Real.sin (a / 2)| + |Real.sin (b / 2)| + |Real.sin (c / 2)|) ^ 2 := by
    rw [← sq_abs (Real.sin ((a + b + c) / 2))]
    nlinarith [abs_nonneg (Real.sin ((a + b + c) / 2))]
  nlinarith [sq_nonneg (|Real.sin (a / 2)| - |Real.sin (b / 2)|),
    sq_nonneg (|Real.sin (b / 2)| - |Real.sin (c / 2)|),
    sq_nonneg (|Real.sin (c / 2)| - |Real.sin (a / 2)|),
    sq_abs (Real.sin (a / 2)), sq_abs (Real.sin (b / 2)), sq_abs (Real.sin (c / 2))]

private lemma coulson_integrable_and_eq (r : ℝ) :
    IntegrableOn (fun t : ℝ => Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2 = Real.pi * |r| := by
  by_cases hr : r = 0
  · subst hr; simp
  set a : ℝ := |r|
  have ha : 0 < a := abs_pos.mpr hr
  have hsq_eq : r ^ 2 = a ^ 2 := (sq_abs r).symm
  simp_rw [hsq_eq]
  let g : ℝ → ℝ := fun t => if t = 0 then 0 else -Real.log (1 + t ^ 2 * a ^ 2) / t + 2 * a * Real.arctan (a * t)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t ^ 2 * a ^ 2) / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
    have hd_inner : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * a ^ 2) (2 * t * a ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).mul_const (a ^ 2)).const_add 1
      simpa [mul_assoc] using h
    have hd_log : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2)) (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2))) t :=
      (hd_inner.log hpos.ne').neg
    have hd_q : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2) / x)
        ((-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2) t :=
      hd_log.div (hasDerivAt_id t) ht0
    have hd_at : HasDerivAt (fun x : ℝ => 2 * a * Real.arctan (a * x))
        (2 * a * (1 / (1 + (a * t) ^ 2) * a)) t := by
      have h := ((Real.hasDerivAt_arctan (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul (2 * a)
      simpa [mul_assoc] using h
    have hsum := hd_q.add hd_at
    have hval : (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2 +
        2 * a * (1 / (1 + (a * t) ^ 2) * a) = g' t := by
      dsimp only [g']
      have hden : 1 + t ^ 2 * a ^ 2 ≠ 0 := hpos.ne'
      have hden' : 1 + (a * t) ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      simp [g, ne_of_gt (show 0 < x from hx)])
  have hg'_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    apply div_nonneg
    · exact Real.log_nonneg (by nlinarith)
    · positivity
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => a ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.const_mul (a ^ 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hl1 : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      have hl2 : Real.log (1 + t ^ 2 * a ^ 2) ≤ t ^ 2 * a ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2 * a ^ 2)]
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)]
      rw [neg_div, neg_neg, div_le_iff₀ ht_pos]
      nlinarith
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 2 * a * Real.arctan (a * t)) :=
        continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
    have hsum : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have h0 := h1.add h2
      rw [zero_add] at h0
      exact h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [g, ne_of_gt (show 0 < t from ht)])
    rw [show Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 by ext x; simp [le_iff_lt_or_eq, eq_comm],
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hsum⟩; rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
  have htop : Tendsto g atTop (𝓝 (Real.pi * a)) := by
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) atTop (𝓝 0) := by
      have hlo : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by
        have hcomp : Tendsto (fun t : ℝ => Real.log (1 + t ^ 2 * a ^ 2) / (1 + t ^ 2 * a ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          hlo.comp (by
            have : Tendsto (fun t : ℝ => t ^ 2 * a ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
            exact Filter.tendsto_atTop_add_const_left _ 1 this)
        simpa using hcomp.const_mul (a + 1))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have h1pos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
      have hl : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le),
        neg_div, neg_neg]
      have hsq : (1 + t ^ 2 * a ^ 2) ^ (2⁻¹ : ℝ) = Real.sqrt (1 + t ^ 2 * a ^ 2) := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
      rw [hsq, mul_div_assoc', div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr h1pos)]
      have hrt : Real.sqrt (1 + t ^ 2 * a ^ 2) ≤ (a + 1) * t := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      exact (mul_le_mul_of_nonneg_left hrt hl).trans_eq (by ring)
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) atTop (𝓝 (Real.pi * a)) := by
      have ht : Tendsto (fun t : ℝ => Real.arctan (a * t)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop ha)
      have := ht.const_mul (2 * a)
      convert this using 1; ring
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [g, ne_of_gt ht])
  constructor
  · exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htop
  · have := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htop
    simpa [g] using this

-- ===== Part 2: Matrix Coulson formula & bipartite reduction =====

private lemma traceAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : traceAbs B = traceAbs A := by
  unfold traceAbs
  rw [← h, Matrix.charpoly_reindex]

private lemma traceAbs_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    traceAbs A = ∑ i : ι, |hA.eigenvalues i| := by
  unfold traceAbs
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Complex.norm_real, Real.norm_eq_abs]

private lemma det_one_add_sq_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (1 + ((t ^ 2 : ℝ) : ℂ) • (A * A)).det = ∏ i : ι, ((1 + t ^ 2 * (hA.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  let ev : ι → ℝ := hA.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hA.spectral_theorem
  have hsq : A * A = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
    calc A * A
        = (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) := by
            nth_rw 1 [hspec]; nth_rw 1 [hspec]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (V * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
  have hM : (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (A * A) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * V := by rw [Matrix.mul_one, hUV]
    rw [hsq]
    calc (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V)
        = U * (1 : Matrix ι ι ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← h1, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

private lemma det_one_add_mul_conj_re_ge_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    1 ≤ ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ∧
    ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.im = 0 := by
  have hH : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  let V : Matrix (Fin m) (Fin m) ℂ := star U
  let ev : Fin m → ℝ := hH.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : B * Bᴴ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hH.spectral_theorem
  have hM : (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V := by rw [Matrix.mul_one, hUV]
    calc (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)
        = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← h1, hspec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  have hdet : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det =
      ((∏ i : Fin m, (1 + t ^ 2 * ev i) : ℝ) : ℂ) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
      Matrix.det_diagonal]
    push_cast; rfl
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  exact Finset.one_le_prod fun i _ => by
    have := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
    nlinarith [sq_nonneg t]

private lemma traceAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  let H₁ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  let H₂ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  have hh₁ : H₁.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₁, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hh₂ : H₂.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₂, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hlog_eq : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian) (t : ℝ),
      2 * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re =
      ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
    intro B hh t
    set H := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B Bᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
    have hsq : H * H = Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
      simp [H, Matrix.fromBlocks_multiply]
    have h1 := det_one_add_sq_hermitian hh t
    have h2 : (1 + ((t ^ 2 : ℝ) : ℂ) • (H * H)).det =
        ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2 := by
      rw [hsq]
      have hblk : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) +
          ((t ^ 2 : ℝ) : ℂ) • Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) =
          Matrix.fromBlocks (1 + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)) 0 0 (1 + ((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B)) := by
        ext x y; rcases x with i | j <;> rcases y with k | l <;> simp [Matrix.fromBlocks, Matrix.one_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      have hcomm := Matrix.det_one_add_mul_comm (((t ^ 2 : ℝ) : ℂ) • Bᴴ) B
      rw [Matrix.smul_mul, Matrix.mul_smul] at hcomm
      rw [hcomm]; exact (sq _).symm
    have hre := det_one_add_mul_conj_re_ge_one B t
    have hd_eq : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2 =
        ∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
      have hc : (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2).re =
          (∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ)).re := by
        rw [← h2, h1]
      have hcast : ∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ) =
          ((∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re] at hc
      rw [sq, Complex.mul_re, hre.2, mul_zero, sub_zero] at hc
      rwa [sq]
    rw [show (2 : ℝ) * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re = Real.log (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2) by rw [Real.log_pow]; norm_num, hd_eq, Real.log_prod]
    intro i _; positivity
  have hint_eq' : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian),
      IntegrableOn (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2 =
      Real.pi * traceAbs (Matrix.fromBlocks 0 B Bᴴ 0) := by
    intro B hh
    have heq : (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) =
        fun t : ℝ => ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) / t ^ 2 := by
      funext t; exact Finset.sum_div _ _ _
    rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).1, ?_⟩
    rw [traceAbs_eq_sum_abs_eigenvalues hh, Finset.mul_sum, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).2
    · intro i _; exact (coulson_integrable_and_eq (hh.eigenvalues i)).1
  have h1 := hint_eq' B₁ hh₁
  have h2 := hint_eq' B₂ hh₂
  have hle : Real.pi * traceAbs H₁ ≤ Real.pi * traceAbs H₂ := by
    rw [← h1.2, ← h2.2]
    refine setIntegral_mono_on h1.1 h2.1 measurableSet_Ioi fun t ht => ?_
    rw [← hlog_eq B₁ hh₁ t, ← hlog_eq B₂ hh₂ t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by linarith [(det_one_add_mul_conj_re_ge_one B₁ t).1]) (hdet t ht)
  exact le_of_mul_le_mul_left hle Real.pi_pos

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

private abbrev Exp4 := ℤ × ℤ × ℤ × ℤ
private abbrev LPoly := List (ℤ × Exp4)
private abbrev UPoly := List (ℕ × LPoly)

private inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp4)
  deriving DecidableEq

private def dotVec (v : Exp4) (φ : Fin 4 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2 : ℝ) * φ 3

private def addVec (a b : Exp4) : Exp4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def negVec (a : Exp4) : Exp4 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

private def ltVec (a b : Exp4) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else a.2.2.2 < b.2.2.2

private def insertLP (c : ℤ) (v : Exp4) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

private def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

private def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

private def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

private def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

private def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp4) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

private noncomputable def evalLP (φ : Fin 4 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

private noncomputable def evalUP (φ : Fin 4 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

private noncomputable def evalEntryOff (φ : Fin 4 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

private noncomputable def evalEntry (φ : Fin 4 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

private lemma dotVec_add (a b : Exp4) (φ : Fin 4 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

private lemma dotVec_neg (a : Exp4) (φ : Fin 4 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

private lemma dotVec_zero (φ : Fin 4 → ℝ) : dotVec (0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

private lemma evalLP_insertLP (φ : Fin 4 → ℝ) (c : ℤ) (v : Exp4) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

private lemma evalLP_addLP (φ : Fin 4 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

private lemma evalUP_insertUP (φ : Fin 4 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

private lemma evalUP_addUP (φ : Fin 4 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

private lemma evalLP_neg (φ : Fin 4 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

private lemma evalUP_negUP (φ : Fin 4 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

private lemma evalLP_shiftScale (φ : Fin 4 → ℝ) (sc : ℤ) (e : Exp4) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

private lemma evalUP_shiftScaleUP (φ : Fin 4 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp4) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

private def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

private lemma evalUP_mulEntry (φ : Fin 4 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


private def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

private def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

private lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 4 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

private lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 4 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

private lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 4 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

private noncomputable def evalLPR (φ : Fin 4 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

private noncomputable def evalUPR (φ : Fin 4 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

private lemma evalLP_re (φ : Fin 4 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma evalUP_re (φ : Fin 4 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

private lemma evalUPR_le_of_rows (φ : Fin 4 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

-- ===== Part 4: Lattice symmetries & classification of H.card ≤ 4 =====

private def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

private def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

private def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

private def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

private def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp; ring
  right_inv c := by rcases c with ⟨a, b⟩; simp; ring

private def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring

private def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

private def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

private lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega

private lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

private lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

private lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

private lemma mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
    u ∈ corners c ↔ c ∈ cellsOf u := by
  rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
  cases s <;> simp [corners, cellsOf] <;> omega

private lemma traceAbs_perm_eq (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    traceAbs (hamiltonian (H.image fC) (fun x y => θ (fV.symm x) (fV.symm y))) =
    traceAbs (hamiltonian H θ) := by
  have hmem : ∀ u, u ∈ verts H ↔ fV u ∈ verts (H.image fC) := by
    intro u
    simp only [verts, Finset.mem_biUnion, Finset.mem_image, mem_corners_iff]
    constructor
    · rintro ⟨c, hc, hcu⟩
      exact ⟨fC c, ⟨c, hc, rfl⟩, by rw [hcells u]; exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c', hc', heq⟩
      exact ⟨c, hc, by rwa [fC.injective heq] at hc'⟩
  let e : verts H ≃ verts (H.image fC) := {
    toFun u := ⟨fV u.1, (hmem u.1).mp u.2⟩
    invFun v := ⟨fV.symm v.1, (hmem (fV.symm v.1)).mpr (by simp [v.2])⟩
    left_inv u := Subtype.ext (by simp)
    right_inv v := Subtype.ext (by simp)
  }
  have hedge : ∀ u v, IsEdge (H.image fC) (fV u) (fV v) ↔ IsEdge H u v := by
    intro u v
    have hinter : (cellsOf u).image fC ∩ (cellsOf v).image fC = (cellsOf u ∩ cellsOf v).image fC := by
      ext d; simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, by rwa [fC.injective hab] at hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    simp only [IsEdge, fV.injective.ne_iff, hcells u, hcells v, hinter,
      Finset.card_image_of_injective _ fC.injective]
    constructor
    · rintro ⟨hne, hcard, d, hd, hH⟩
      rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hH with ⟨c', hc', heq⟩
      exact ⟨hne, hcard, c, hc, by rwa [fC.injective heq] at hc'⟩
    · rintro ⟨hne, hcard, c, hc, hH⟩
      exact ⟨hne, hcard, fC c, Finset.mem_image_of_mem fC hc, Finset.mem_image_of_mem fC hH⟩
  apply traceAbs_reindex_eq e
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, hamiltonian]
  have h1 : IsEdge (H.image fC) (fV u.1) (fV v.1) ↔ IsEdge H u.1 v.1 := hedge u.1 v.1
  by_cases he : IsEdge H u.1 v.1
  · simp [h1.mpr he, he]
  · simp [mt h1.mp he, he]

private lemma cellAdj_of_perm (fC : Equiv.Perm (ℤ × ℤ))
    (hadj : ∀ c d, cellAdj (fC c) (fC d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected) :
    (cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have heq : ∀ x y : ℤ × ℤ, cellGraph.Adj (fC x) (fC y) ↔ cellGraph.Adj x y := by
    intro x y
    simp only [cellGraph, SimpleGraph.fromRel_adj, fC.injective.ne_iff, hadj]
  let e : ((H : Set (ℤ × ℤ))) ≃ ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toFun x := ⟨fC x.1, by simp [x.2]⟩
    invFun y := ⟨fC.symm y.1, by
      have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨c, hc, heq'⟩
      have : fC.symm y.1 = c := by rw [← heq', Equiv.symm_apply_apply]
      simpa [this] using hc⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := Subtype.ext (by simp)
  }
  let gIso : cellGraph.induce (H : Set (ℤ × ℤ)) ≃g cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toEquiv := e
    map_rel_iff' := by intro x y; exact heq x.1 y.1
  }
  exact hconn.map gIso.toHom gIso.surjective

private lemma bound_of_perm (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ))
    (hbound : ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ' v u = -θ' u v) →
      traceAbs (hamiltonian (H.image fC) θ') ≤ traceAbs (hamiltonian (H.image fC) fun _ _ => 0))
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  rw [← traceAbs_perm_eq fC fV hcells H θ, ← traceAbs_perm_eq fC fV hcells H (fun _ _ => 0)]
  exact hbound (fun x y => θ (fV.symm x) (fV.symm y)) (fun x y => hskew _ _)

private lemma cellAdj_trans (dx dy : ℤ) (c d : ℤ × ℤ) : cellAdj (transCell dx dy c) (transCell dx dy d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  have hsub : (x + dx - (a + dx), y + dy - (b + dy)) = (x - a, y - b) := by ext <;> ring
  simp only [cellAdj, transCell, Equiv.coe_fn_mk, Prod.mk_sub_mk, hsub]

private lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

private lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

private lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

-- ===== Graph: phen (m=6, n=7, E=15, chords=3) =====
private def phenH : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
private def phenL : Fin 6 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (0, -1, false)
  | ⟨4, _⟩ => (0, 0, false)
  | ⟨5, _⟩ => (1, -1, false)
private def phenR : Fin 7 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -1, true)
  | ⟨3, _⟩ => (0, 0, true)
  | ⟨4, _⟩ => (0, 1, true)
  | ⟨5, _⟩ => (1, -1, true)
  | ⟨6, _⟩ => (1, 0, true)
private def phenV : Fin 6 ⊕ Fin 7 → ℤ × ℤ × Bool
  | Sum.inl i => phenL i
  | Sum.inr j => phenR j
private def phenAdj (i : Fin 6) (j : Fin 7) : Bool :=
  (i.val == 0 && j.val == 0) || (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 0) || (i.val == 1 && j.val == 1) || (i.val == 1 && j.val == 3) || (i.val == 2 && j.val == 1) || (i.val == 2 && j.val == 4) || (i.val == 3 && j.val == 2) || (i.val == 3 && j.val == 3) || (i.val == 3 && j.val == 5) || (i.val == 4 && j.val == 3) || (i.val == 4 && j.val == 4) || (i.val == 4 && j.val == 6) || (i.val == 5 && j.val == 5) || (i.val == 5 && j.val == 6)
private def phenEdgeVec (i : Fin 6) (j : Fin 7) : Exp4 :=
  if i.val == 3 && j.val == 3 then (1, 0, 0, 0) else
  if i.val == 4 && j.val == 4 then (0, 1, 0, 0) else
  if i.val == 5 && j.val == 6 then (0, 0, 1, 0) else
  (0, 0, 0, 0)
private def phenM (i k : Fin 6) : Entry :=
  if i.val == 0 && k.val == 0 then Entry.diag 2 else
  if i.val == 0 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 0 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 1 then Entry.diag 3 else
  if i.val == 1 && k.val == 2 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 3 then Entry.off (-1, 0, 0, 0) else
  if i.val == 1 && k.val == 4 then Entry.off (0, 0, 0, 0) else
  if i.val == 2 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 2 && k.val == 2 then Entry.diag 2 else
  if i.val == 2 && k.val == 4 then Entry.off (0, -1, 0, 0) else
  if i.val == 3 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 1 then Entry.off (1, 0, 0, 0) else
  if i.val == 3 && k.val == 3 then Entry.diag 3 else
  if i.val == 3 && k.val == 4 then Entry.off (1, 0, 0, 0) else
  if i.val == 3 && k.val == 5 then Entry.off (0, 0, 0, 0) else
  if i.val == 4 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 4 && k.val == 2 then Entry.off (0, 1, 0, 0) else
  if i.val == 4 && k.val == 3 then Entry.off (-1, 0, 0, 0) else
  if i.val == 4 && k.val == 4 then Entry.diag 3 else
  if i.val == 4 && k.val == 5 then Entry.off (0, 0, -1, 0) else
  if i.val == 5 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 5 && k.val == 4 then Entry.off (0, 0, 1, 0) else
  if i.val == 5 && k.val == 5 then Entry.diag 2 else
  Entry.zero
private def phenGauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun u =>
  if u = (-1, -1, false) then 0 else
  if u = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) else
  if u = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (-1, 1, true) + (-(θ (-1, 1, false) (-1, 1, true))) else
  if u = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-(θ (0, -1, false) (0, -1, true))) else
  if u = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (0, 0, true) + (-(θ (0, 0, false) (0, 0, true))) else
  if u = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-(θ (0, -1, false) (0, -1, true))) + θ (0, -1, false) (1, -1, true) + (-(θ (1, -1, false) (1, -1, true))) else
  if u = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if u = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (-1, 1, true) else
  if u = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if u = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (0, 0, true) else
  if u = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (-1, 1, true) + (-(θ (-1, 1, false) (-1, 1, true))) + θ (-1, 1, false) (0, 1, true) else
  if u = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-(θ (0, -1, false) (0, -1, true))) + θ (0, -1, false) (1, -1, true) else
  if u = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (0, 0, true) + (-(θ (0, 0, false) (0, 0, true))) + θ (0, 0, false) (1, 0, true) else
  0
private def phenFlux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + phenGauge θ (0, -1, false) - phenGauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + phenGauge θ (0, 0, false) - phenGauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (1, -1, false) (1, 0, true) + phenGauge θ (1, -1, false) - phenGauge θ (1, 0, true)
  | ⟨3, _⟩ => 0
private def phenUP : UPoly := [
    (0, [(1, (0, 0, 0, 0))]),
    (1, [(15, (0, 0, 0, 0))]),
    (2, [(84, (0, 0, 0, 0))]),
    (3, [(1, (-1, 0, 0, 0)), (1, (-1, 0, 1, 0)), (1, (0, -1, 0, 0)), (220, (0, 0, 0, 0)), (1, (0, 1, 0, 0)), (1, (1, 0, -1, 0)), (1, (1, 0, 0, 0))]),
    (4, [(6, (-1, 0, 0, 0)), (6, (-1, 0, 1, 0)), (6, (0, -1, 0, 0)), (273, (0, 0, 0, 0)), (6, (0, 1, 0, 0)), (6, (1, 0, -1, 0)), (6, (1, 0, 0, 0))]),
    (5, [(1, (-1, -1, 0, 0)), (10, (-1, 0, 0, 0)), (10, (-1, 0, 1, 0)), (1, (-1, 1, 1, 0)), (10, (0, -1, 0, 0)), (1, (0, 0, -1, 0)), (141, (0, 0, 0, 0)), (1, (0, 0, 1, 0)), (10, (0, 1, 0, 0)), (1, (1, -1, -1, 0)), (10, (1, 0, -1, 0)), (10, (1, 0, 0, 0)), (1, (1, 1, 0, 0))]),
    (6, [(2, (-1, -1, 0, 0)), (4, (-1, 0, 0, 0)), (4, (-1, 0, 1, 0)), (2, (-1, 1, 1, 0)), (-1, (0, -1, -1, 0)), (4, (0, -1, 0, 0)), (2, (0, 0, -1, 0)), (20, (0, 0, 0, 0)), (2, (0, 0, 1, 0)), (4, (0, 1, 0, 0)), (-1, (0, 1, 1, 0)), (2, (1, -1, -1, 0)), (4, (1, 0, -1, 0)), (4, (1, 0, 0, 0)), (2, (1, 1, 0, 0))])
  ]
private lemma phenDetEq : detFuel 6 phenM (List.finRange 6) 0 = phenUP := by rfl
private lemma phenV_mem (x : Fin 6 ⊕ Fin 7) : phenV x ∈ verts phenH := by
  rcases x with i | j
  · fin_cases i <;> decide
  · fin_cases j <;> decide
private lemma phenV_inj : Function.Injective phenV := by
  intro x y h; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp_all [phenV, phenL, phenR]
private lemma phenV_card : Fintype.card (Fin 6 ⊕ Fin 7) = (verts phenH).card := by decide
private noncomputable def phenEquiv : Fin 6 ⊕ Fin 7 ≃ verts phenH :=
  Equiv.ofBijective (fun x => ⟨phenV x, phenV_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => phenV_inj (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact phenV_card⟩)
private lemma phenEdge_LL (i j : Fin 6) : ¬ IsEdge phenH (phenL i) (phenL j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma phenEdge_RR (i j : Fin 7) : ¬ IsEdge phenH (phenR i) (phenR j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma phenEdge_LR (i : Fin 6) (j : Fin 7) : IsEdge phenH (phenL i) (phenR j) ↔ phenAdj i j = true := by
  fin_cases i <;> fin_cases j <;> decide
private lemma phenEdge_RL (j : Fin 7) (i : Fin 6) : IsEdge phenH (phenR j) (phenL i) ↔ phenAdj i j = true := by
  fin_cases j <;> fin_cases i <;> decide
private lemma phenEdge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 6) (j : Fin 7) (h : phenAdj i j = true) :
    θ (phenL i) (phenR j) + phenGauge θ (phenL i) - phenGauge θ (phenR j) = dotVec (phenEdgeVec i j) (phenFlux θ) := by
  fin_cases i <;> fin_cases j
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenAdj] at h
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
  · simp [phenL, phenR, phenGauge, phenEdgeVec, phenFlux, dotVec]; try ring
private lemma phenBBH_eq (φ : Fin 4 → ℝ) (i k : Fin 6) :
    (∑ j : Fin 7, (if phenAdj i j = true then Complex.exp (Complex.I * (dotVec (phenEdgeVec i j) φ : ℝ)) else 0) *
      star (if phenAdj k j = true then Complex.exp (Complex.I * (dotVec (phenEdgeVec k j) φ : ℝ)) else 0)) =
    evalEntryOff φ (phenM i k) := by
  fin_cases i <;> fin_cases k
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenM, evalEntryOff, Fin.sum_univ_succ]
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [phenAdj, phenEdgeVec, phenM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
private lemma phenCos_le (φ : Fin 4 → ℝ) (t : ℝ) :
    evalUPR φ phenUP (t ^ 2) ≤ evalUPR (fun _ => 0) phenUP (t ^ 2) := by
  apply evalUPR_le_of_rows
  · positivity
  intro p hp
  simp only [phenUP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 1)
    have hp1 := Real.cos_le_one (φ 0 - φ 2)
    have hp2 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 1)
    have hp1 := Real.cos_le_one (φ 0 - φ 2)
    have hp2 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 - φ 1) = Real.cos (φ 0 + φ 1) := by rw [show -φ 0 - φ 1 = -(φ 0 + φ 1) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 2)
    have hp1 := Real.cos_le_one (φ 1)
    have hp2 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp3 := Real.cos_le_one (φ 0 - φ 2)
    have hp4 := Real.cos_le_one (φ 0)
    have hp5 := Real.cos_le_one (φ 0 + φ 1)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 1 - φ 2) = Real.cos (φ 1 + φ 2) := by rw [show -φ 1 - φ 2 = -(φ 1 + φ 2) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 - φ 1) = Real.cos (φ 0 + φ 1) := by rw [show -φ 0 - φ 1 = -(φ 0 + φ 1) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 2)
    have hp1 := Real.cos_le_one (φ 1)
    have hp2 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp3 := Real.cos_le_one (φ 0 - φ 2)
    have hp4 := Real.cos_le_one (φ 0)
    have hp5 := Real.cos_le_one (φ 0 + φ 1)
    have hn0 : 1 - Real.cos (φ 1 + φ 2) ≤ 2 * (1 - Real.cos (φ 1)) + 2 * (1 - Real.cos (φ 2)) := by
      simpa using one_sub_cos_add_le (φ 1) (φ 2)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7] at *
    linarith
private theorem phen_bound (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian phenH θ) ≤ traceAbs (hamiltonian phenH fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge phenH θ (phenGauge θ)]
  let B : (Fin 4 → ℝ) → Matrix (Fin 6) (Fin 7) ℂ := fun φ i j =>
    if phenAdj i j = true then Complex.exp (Complex.I * (dotVec (phenEdgeVec i j) φ : ℝ)) else 0
  have hrew : ∀ φ : Fin 4 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, phenAdj i j = true → θ' (phenL i) (phenR j) = dotVec (phenEdgeVec i j) φ) →
      traceAbs (hamiltonian phenH θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 6) (Fin 6) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 7) (Fin 7) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq phenEquiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, phenEquiv, phenV, hamiltonian, phenEdge_LL]
    · change hamiltonian phenH θ' ⟨phenL i, phenV_mem (Sum.inl i)⟩ ⟨phenR l, phenV_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, phenEdge_LR, B]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian phenH θ' ⟨phenR j, phenV_mem (Sum.inr j)⟩ ⟨phenL k, phenV_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, phenEdge_RL, B]
      split_ifs with h
      · rw [hsk' (phenL k) (phenR j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, phenEquiv, phenV, hamiltonian, phenEdge_RR]
  rw [hrew (phenFlux θ) (fun u v => θ u v + phenGauge θ u - phenGauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => phenEdge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 4 → ℝ, (Matrix.det ((1 : Matrix (Fin 6) (Fin 6) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ phenUP (t ^ 2) := by
    intro φ
    have h1 := detFuel_eq_det (M := phenM) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ) (fun i => by fin_cases i <;> simp [phenM]) (fun i k d hd => by fin_cases i <;> fin_cases k <;> simp [phenM] at hd ⊢) (fun i k => by
      simp only [Matrix.mul_apply, B, Matrix.conjTranspose_apply]
      exact phenBBH_eq φ i k)
    rw [← h1, phenDetEq, evalUP_re]
  rw [hd (phenFlux θ), hd (fun _ => 0)]
  exact phenCos_le (phenFlux θ) t

-- ===== Graph: pyr (m=8, n=8, E=19, chords=4) =====
private def pyrH : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
private def pyrL : Fin 8 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -1, true)
  | ⟨3, _⟩ => (0, 0, true)
  | ⟨4, _⟩ => (0, 1, true)
  | ⟨5, _⟩ => (1, -1, true)
  | ⟨6, _⟩ => (1, 0, true)
  | ⟨7, _⟩ => (1, 1, true)
private def pyrR : Fin 8 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (0, -1, false)
  | ⟨4, _⟩ => (0, 0, false)
  | ⟨5, _⟩ => (0, 1, false)
  | ⟨6, _⟩ => (1, -1, false)
  | ⟨7, _⟩ => (1, 0, false)
private def pyrV : Fin 8 ⊕ Fin 8 → ℤ × ℤ × Bool
  | Sum.inl i => pyrL i
  | Sum.inr j => pyrR j
private def pyrAdj (i : Fin 8) (j : Fin 8) : Bool :=
  (i.val == 0 && j.val == 0) || (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 1) || (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 0) || (i.val == 2 && j.val == 3) || (i.val == 3 && j.val == 1) || (i.val == 3 && j.val == 3) || (i.val == 3 && j.val == 4) || (i.val == 4 && j.val == 2) || (i.val == 4 && j.val == 4) || (i.val == 4 && j.val == 5) || (i.val == 5 && j.val == 3) || (i.val == 5 && j.val == 6) || (i.val == 6 && j.val == 4) || (i.val == 6 && j.val == 6) || (i.val == 6 && j.val == 7) || (i.val == 7 && j.val == 5) || (i.val == 7 && j.val == 7)
private def pyrEdgeVec (i : Fin 8) (j : Fin 8) : Exp4 :=
  if i.val == 3 && j.val == 3 then (1, 0, 0, 0) else
  if i.val == 4 && j.val == 4 then (0, 1, 0, 0) else
  if i.val == 6 && j.val == 6 then (0, 0, 1, 0) else
  if i.val == 7 && j.val == 7 then (0, 0, 0, 1) else
  (0, 0, 0, 0)
private def pyrM (i k : Fin 8) : Entry :=
  if i.val == 0 && k.val == 0 then Entry.diag 2 else
  if i.val == 0 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 0 && k.val == 2 then Entry.off (0, 0, 0, 0) else
  if i.val == 0 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 1 then Entry.diag 2 else
  if i.val == 1 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 4 then Entry.off (0, 0, 0, 0) else
  if i.val == 2 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 2 && k.val == 2 then Entry.diag 2 else
  if i.val == 2 && k.val == 3 then Entry.off (-1, 0, 0, 0) else
  if i.val == 2 && k.val == 5 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 2 then Entry.off (1, 0, 0, 0) else
  if i.val == 3 && k.val == 3 then Entry.diag 3 else
  if i.val == 3 && k.val == 4 then Entry.off (0, -1, 0, 0) else
  if i.val == 3 && k.val == 5 then Entry.off (1, 0, 0, 0) else
  if i.val == 3 && k.val == 6 then Entry.off (0, 0, 0, 0) else
  if i.val == 4 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 4 && k.val == 3 then Entry.off (0, 1, 0, 0) else
  if i.val == 4 && k.val == 4 then Entry.diag 3 else
  if i.val == 4 && k.val == 6 then Entry.off (0, 1, 0, 0) else
  if i.val == 4 && k.val == 7 then Entry.off (0, 0, 0, 0) else
  if i.val == 5 && k.val == 2 then Entry.off (0, 0, 0, 0) else
  if i.val == 5 && k.val == 3 then Entry.off (-1, 0, 0, 0) else
  if i.val == 5 && k.val == 5 then Entry.diag 2 else
  if i.val == 5 && k.val == 6 then Entry.off (0, 0, -1, 0) else
  if i.val == 6 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 6 && k.val == 4 then Entry.off (0, -1, 0, 0) else
  if i.val == 6 && k.val == 5 then Entry.off (0, 0, 1, 0) else
  if i.val == 6 && k.val == 6 then Entry.diag 3 else
  if i.val == 6 && k.val == 7 then Entry.off (0, 0, 0, -1) else
  if i.val == 7 && k.val == 4 then Entry.off (0, 0, 0, 0) else
  if i.val == 7 && k.val == 6 then Entry.off (0, 0, 0, 1) else
  if i.val == 7 && k.val == 7 then Entry.diag 2 else
  Entry.zero
private def pyrGauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun u =>
  if u = (-1, 0, true) then 0 else
  if u = (-1, 1, true) then θ (-1, 0, true) (-1, 0, false) + (-(θ (-1, 1, true) (-1, 0, false))) else
  if u = (0, -1, true) then θ (-1, 0, true) (-1, -1, false) + (-(θ (0, -1, true) (-1, -1, false))) else
  if u = (0, 0, true) then θ (-1, 0, true) (-1, 0, false) + (-(θ (0, 0, true) (-1, 0, false))) else
  if u = (0, 1, true) then θ (-1, 0, true) (-1, 0, false) + (-(θ (-1, 1, true) (-1, 0, false))) + θ (-1, 1, true) (-1, 1, false) + (-(θ (0, 1, true) (-1, 1, false))) else
  if u = (1, -1, true) then θ (-1, 0, true) (-1, -1, false) + (-(θ (0, -1, true) (-1, -1, false))) + θ (0, -1, true) (0, -1, false) + (-(θ (1, -1, true) (0, -1, false))) else
  if u = (1, 0, true) then θ (-1, 0, true) (-1, 0, false) + (-(θ (0, 0, true) (-1, 0, false))) + θ (0, 0, true) (0, 0, false) + (-(θ (1, 0, true) (0, 0, false))) else
  if u = (1, 1, true) then θ (-1, 0, true) (-1, 0, false) + (-(θ (-1, 1, true) (-1, 0, false))) + θ (-1, 1, true) (-1, 1, false) + (-(θ (0, 1, true) (-1, 1, false))) + θ (0, 1, true) (0, 1, false) + (-(θ (1, 1, true) (0, 1, false))) else
  if u = (-1, -1, false) then θ (-1, 0, true) (-1, -1, false) else
  if u = (-1, 0, false) then θ (-1, 0, true) (-1, 0, false) else
  if u = (-1, 1, false) then θ (-1, 0, true) (-1, 0, false) + (-(θ (-1, 1, true) (-1, 0, false))) + θ (-1, 1, true) (-1, 1, false) else
  if u = (0, -1, false) then θ (-1, 0, true) (-1, -1, false) + (-(θ (0, -1, true) (-1, -1, false))) + θ (0, -1, true) (0, -1, false) else
  if u = (0, 0, false) then θ (-1, 0, true) (-1, 0, false) + (-(θ (0, 0, true) (-1, 0, false))) + θ (0, 0, true) (0, 0, false) else
  if u = (0, 1, false) then θ (-1, 0, true) (-1, 0, false) + (-(θ (-1, 1, true) (-1, 0, false))) + θ (-1, 1, true) (-1, 1, false) + (-(θ (0, 1, true) (-1, 1, false))) + θ (0, 1, true) (0, 1, false) else
  if u = (1, -1, false) then θ (-1, 0, true) (-1, -1, false) + (-(θ (0, -1, true) (-1, -1, false))) + θ (0, -1, true) (0, -1, false) + (-(θ (1, -1, true) (0, -1, false))) + θ (1, -1, true) (1, -1, false) else
  if u = (1, 0, false) then θ (-1, 0, true) (-1, 0, false) + (-(θ (0, 0, true) (-1, 0, false))) + θ (0, 0, true) (0, 0, false) + (-(θ (1, 0, true) (0, 0, false))) + θ (1, 0, true) (1, 0, false) else
  0
private def pyrFlux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => θ (0, 0, true) (0, -1, false) + pyrGauge θ (0, 0, true) - pyrGauge θ (0, -1, false)
  | ⟨1, _⟩ => θ (0, 1, true) (0, 0, false) + pyrGauge θ (0, 1, true) - pyrGauge θ (0, 0, false)
  | ⟨2, _⟩ => θ (1, 0, true) (1, -1, false) + pyrGauge θ (1, 0, true) - pyrGauge θ (1, -1, false)
  | ⟨3, _⟩ => θ (1, 1, true) (1, 0, false) + pyrGauge θ (1, 1, true) - pyrGauge θ (1, 0, false)
private def pyrUP : UPoly := [
    (0, [(1, (0, 0, 0, 0))]),
    (1, [(19, (0, 0, 0, 0))]),
    (2, [(143, (0, 0, 0, 0))]),
    (3, [(1, (-1, 0, 0, 0)), (1, (-1, 0, 1, 0)), (1, (0, -1, 0, 0)), (1, (0, -1, 0, 1)), (547, (0, 0, 0, 0)), (1, (0, 1, 0, -1)), (1, (0, 1, 0, 0)), (1, (1, 0, -1, 0)), (1, (1, 0, 0, 0))]),
    (4, [(10, (-1, 0, 0, 0)), (9, (-1, 0, 1, 0)), (9, (0, -1, 0, 0)), (10, (0, -1, 0, 1)), (1132, (0, 0, 0, 0)), (10, (0, 1, 0, -1)), (9, (0, 1, 0, 0)), (9, (1, 0, -1, 0)), (10, (1, 0, 0, 0))]),
    (5, [(1, (-1, -1, 0, 0)), (1, (-1, -1, 1, 1)), (33, (-1, 0, 0, 0)), (28, (-1, 0, 1, 0)), (1, (-1, 1, 1, 0)), (28, (0, -1, 0, 0)), (33, (0, -1, 0, 1)), (1, (0, 0, -1, 0)), (1, (0, 0, 0, -1)), (1244, (0, 0, 0, 0)), (1, (0, 0, 0, 1)), (1, (0, 0, 1, 0)), (33, (0, 1, 0, -1)), (28, (0, 1, 0, 0)), (1, (1, -1, -1, 0)), (28, (1, 0, -1, 0)), (33, (1, 0, 0, 0)), (1, (1, 1, -1, -1)), (1, (1, 1, 0, 0))]),
    (6, [(5, (-1, -1, 0, 0)), (1, (-1, -1, 0, 1)), (5, (-1, -1, 1, 1)), (42, (-1, 0, 0, 0)), (35, (-1, 0, 1, 0)), (-1, (-1, 0, 1, 1)), (1, (-1, 1, 0, -1)), (4, (-1, 1, 1, 0)), (-1, (0, -1, -1, 0)), (35, (0, -1, 0, 0)), (42, (0, -1, 0, 1)), (5, (0, 0, -1, 0)), (5, (0, 0, 0, -1)), (661, (0, 0, 0, 0)), (5, (0, 0, 0, 1)), (5, (0, 0, 1, 0)), (42, (0, 1, 0, -1)), (35, (0, 1, 0, 0)), (-1, (0, 1, 1, 0)), (4, (1, -1, -1, 0)), (1, (1, -1, 0, 1)), (-1, (1, 0, -1, -1)), (35, (1, 0, -1, 0)), (42, (1, 0, 0, 0)), (5, (1, 1, -1, -1)), (1, (1, 1, 0, -1)), (5, (1, 1, 0, 0))]),
    (7, [(6, (-1, -1, 0, 0)), (2, (-1, -1, 0, 1)), (6, (-1, -1, 1, 1)), (1, (-1, 0, 0, -1)), (19, (-1, 0, 0, 0)), (15, (-1, 0, 1, 0)), (-2, (-1, 0, 1, 1)), (2, (-1, 1, 0, -1)), (4, (-1, 1, 1, 0)), (-2, (0, -1, -1, 0)), (15, (0, -1, 0, 0)), (19, (0, -1, 0, 1)), (1, (0, -1, 1, 1)), (1, (0, 0, -1, -1)), (6, (0, 0, -1, 0)), (6, (0, 0, 0, -1)), (135, (0, 0, 0, 0)), (6, (0, 0, 0, 1)), (6, (0, 0, 1, 0)), (1, (0, 0, 1, 1)), (1, (0, 1, -1, -1)), (19, (0, 1, 0, -1)), (15, (0, 1, 0, 0)), (-2, (0, 1, 1, 0)), (4, (1, -1, -1, 0)), (2, (1, -1, 0, 1)), (-2, (1, 0, -1, -1)), (15, (1, 0, -1, 0)), (19, (1, 0, 0, 0)), (1, (1, 0, 0, 1)), (6, (1, 1, -1, -1)), (2, (1, 1, 0, -1)), (6, (1, 1, 0, 0))]),
    (8, [(1, (-1, -1, 0, 0)), (1, (-1, -1, 0, 1)), (1, (-1, -1, 1, 1)), (1, (-1, 0, 0, -1)), (2, (-1, 0, 0, 0)), (1, (-1, 0, 1, 0)), (1, (-1, 1, 0, -1)), (1, (0, -1, 0, 0)), (2, (0, -1, 0, 1)), (1, (0, -1, 1, 1)), (1, (0, 0, -1, -1)), (1, (0, 0, -1, 0)), (1, (0, 0, 0, -1)), (6, (0, 0, 0, 0)), (1, (0, 0, 0, 1)), (1, (0, 0, 1, 0)), (1, (0, 0, 1, 1)), (1, (0, 1, -1, -1)), (2, (0, 1, 0, -1)), (1, (0, 1, 0, 0)), (1, (1, -1, 0, 1)), (1, (1, 0, -1, 0)), (2, (1, 0, 0, 0)), (1, (1, 0, 0, 1)), (1, (1, 1, -1, -1)), (1, (1, 1, 0, -1)), (1, (1, 1, 0, 0))])
  ]
private lemma pyrDetEq : detFuel 8 pyrM (List.finRange 8) 0 = pyrUP := by rfl
private lemma pyrV_mem (x : Fin 8 ⊕ Fin 8) : pyrV x ∈ verts pyrH := by
  rcases x with i | j
  · fin_cases i <;> decide
  · fin_cases j <;> decide
private lemma pyrV_inj : Function.Injective pyrV := by
  intro x y h; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp_all [pyrV, pyrL, pyrR]
private lemma pyrV_card : Fintype.card (Fin 8 ⊕ Fin 8) = (verts pyrH).card := by decide
private noncomputable def pyrEquiv : Fin 8 ⊕ Fin 8 ≃ verts pyrH :=
  Equiv.ofBijective (fun x => ⟨pyrV x, pyrV_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => pyrV_inj (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact pyrV_card⟩)
private lemma pyrEdge_LL (i j : Fin 8) : ¬ IsEdge pyrH (pyrL i) (pyrL j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma pyrEdge_RR (i j : Fin 8) : ¬ IsEdge pyrH (pyrR i) (pyrR j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma pyrEdge_LR (i : Fin 8) (j : Fin 8) : IsEdge pyrH (pyrL i) (pyrR j) ↔ pyrAdj i j = true := by
  fin_cases i <;> fin_cases j <;> decide
private lemma pyrEdge_RL (j : Fin 8) (i : Fin 8) : IsEdge pyrH (pyrR j) (pyrL i) ↔ pyrAdj i j = true := by
  fin_cases j <;> fin_cases i <;> decide
private lemma pyrEdge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 8) (j : Fin 8) (h : pyrAdj i j = true) :
    θ (pyrL i) (pyrR j) + pyrGauge θ (pyrL i) - pyrGauge θ (pyrR j) = dotVec (pyrEdgeVec i j) (pyrFlux θ) := by
  fin_cases i <;> fin_cases j
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
  · simp [pyrAdj] at h
  · simp [pyrL, pyrR, pyrGauge, pyrEdgeVec, pyrFlux, dotVec]; try ring
private lemma pyrBBH_eq (φ : Fin 4 → ℝ) (i k : Fin 8) :
    (∑ j : Fin 8, (if pyrAdj i j = true then Complex.exp (Complex.I * (dotVec (pyrEdgeVec i j) φ : ℝ)) else 0) *
      star (if pyrAdj k j = true then Complex.exp (Complex.I * (dotVec (pyrEdgeVec k j) φ : ℝ)) else 0)) =
    evalEntryOff φ (pyrM i k) := by
  fin_cases i <;> fin_cases k
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pyrAdj, pyrEdgeVec, pyrM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
private lemma pyrCos_le (φ : Fin 4 → ℝ) (t : ℝ) :
    evalUPR φ pyrUP (t ^ 2) ≤ evalUPR (fun _ => 0) pyrUP (t ^ 2) := by
  apply evalUPR_le_of_rows
  · positivity
  intro p hp
  simp only [pyrUP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 1 - φ 3)
    have hp1 := Real.cos_le_one (φ 1)
    have hp2 := Real.cos_le_one (φ 0 - φ 2)
    have hp3 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 1 - φ 3)
    have hp1 := Real.cos_le_one (φ 1)
    have hp2 := Real.cos_le_one (φ 0 - φ 2)
    have hp3 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 - φ 1) = Real.cos (φ 0 + φ 1) := by rw [show -φ 0 - φ 1 = -(φ 0 + φ 1) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 - φ 1 + φ 2 + φ 3) = Real.cos (φ 0 + φ 1 - φ 2 - φ 3) := by rw [show -φ 0 - φ 1 + φ 2 + φ 3 = -(φ 0 + φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 3) = Real.cos (φ 3) := by rw [show -φ 3 = -(φ 3) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 3)
    have hp1 := Real.cos_le_one (φ 2)
    have hp2 := Real.cos_le_one (φ 1 - φ 3)
    have hp3 := Real.cos_le_one (φ 1)
    have hp4 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp5 := Real.cos_le_one (φ 0 - φ 2)
    have hp6 := Real.cos_le_one (φ 0)
    have hp7 := Real.cos_le_one (φ 0 + φ 1 - φ 2 - φ 3)
    have hp8 := Real.cos_le_one (φ 0 + φ 1)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 2 + φ 3) = Real.cos (φ 0 - φ 2 - φ 3) := by rw [show -φ 0 + φ 2 + φ 3 = -(φ 0 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 1 - φ 2) = Real.cos (φ 1 + φ 2) := by rw [show -φ 1 - φ 2 = -(φ 1 + φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 - φ 1 + φ 3) = Real.cos (φ 0 + φ 1 - φ 3) := by rw [show -φ 0 - φ 1 + φ 3 = -(φ 0 + φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0 + φ 1 - φ 3) = Real.cos (φ 0 - φ 1 + φ 3) := by rw [show -φ 0 + φ 1 - φ 3 = -(φ 0 - φ 1 + φ 3) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 - φ 1) = Real.cos (φ 0 + φ 1) := by rw [show -φ 0 - φ 1 = -(φ 0 + φ 1) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 0 - φ 1 + φ 2 + φ 3) = Real.cos (φ 0 + φ 1 - φ 2 - φ 3) := by rw [show -φ 0 - φ 1 + φ 2 + φ 3 = -(φ 0 + φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 3) = Real.cos (φ 3) := by rw [show -φ 3 = -(φ 3) by ring, Real.cos_neg]
    have hfl_10 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_11 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_12 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_13 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 3)
    have hp1 := Real.cos_le_one (φ 2)
    have hp2 := Real.cos_le_one (φ 1 - φ 3)
    have hp3 := Real.cos_le_one (φ 1)
    have hp4 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp5 := Real.cos_le_one (φ 0 - φ 1 + φ 3)
    have hp6 := Real.cos_le_one (φ 0 - φ 2)
    have hp7 := Real.cos_le_one (φ 0)
    have hp8 := Real.cos_le_one (φ 0 + φ 1 - φ 2 - φ 3)
    have hp9 := Real.cos_le_one (φ 0 + φ 1 - φ 3)
    have hp10 := Real.cos_le_one (φ 0 + φ 1)
    have hn0 : 1 - Real.cos (φ 1 + φ 2) ≤ 2 * (1 - Real.cos (φ 1)) + 2 * (1 - Real.cos (φ 2)) := by
      simpa using one_sub_cos_add_le (φ 1) (φ 2)
    have hn1 : 1 - Real.cos (φ 0 - φ 2 - φ 3) ≤ 2 * (1 - Real.cos (φ 0 - φ 2)) + 2 * (1 - Real.cos (φ 3)) := by
      have h := one_sub_cos_add_le (φ 0 - φ 2) (-φ 3); rw [Real.cos_neg] at h
      rw [show φ 0 - φ 2 - φ 3 = (φ 0 - φ 2) + (-φ 3) by ring]; linarith
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9, hfl_10, hfl_11, hfl_12, hfl_13] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 2 + φ 3) = Real.cos (φ 0 - φ 2 - φ 3) := by rw [show -φ 0 + φ 2 + φ 3 = -(φ 0 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 1 - φ 2) = Real.cos (φ 1 + φ 2) := by rw [show -φ 1 - φ 2 = -(φ 1 + φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 - φ 3) = Real.cos (φ 0 + φ 3) := by rw [show -φ 0 - φ 3 = -(φ 0 + φ 3) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 1 + φ 2 + φ 3) = Real.cos (φ 1 - φ 2 - φ 3) := by rw [show -φ 1 + φ 2 + φ 3 = -(φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 2 - φ 3) = Real.cos (φ 2 + φ 3) := by rw [show -φ 2 - φ 3 = -(φ 2 + φ 3) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 - φ 1 + φ 3) = Real.cos (φ 0 + φ 1 - φ 3) := by rw [show -φ 0 - φ 1 + φ 3 = -(φ 0 + φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 0 + φ 1 - φ 3) = Real.cos (φ 0 - φ 1 + φ 3) := by rw [show -φ 0 + φ 1 - φ 3 = -(φ 0 - φ 1 + φ 3) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 0 - φ 1) = Real.cos (φ 0 + φ 1) := by rw [show -φ 0 - φ 1 = -(φ 0 + φ 1) by ring, Real.cos_neg]
    have hfl_10 : Real.cos (-φ 0 - φ 1 + φ 2 + φ 3) = Real.cos (φ 0 + φ 1 - φ 2 - φ 3) := by rw [show -φ 0 - φ 1 + φ 2 + φ 3 = -(φ 0 + φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_11 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_12 : Real.cos (-φ 3) = Real.cos (φ 3) := by rw [show -φ 3 = -(φ 3) by ring, Real.cos_neg]
    have hfl_13 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_14 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_15 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_16 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 3)
    have hp1 := Real.cos_le_one (φ 2)
    have hp2 := Real.cos_le_one (φ 2 + φ 3)
    have hp3 := Real.cos_le_one (φ 1 - φ 2 - φ 3)
    have hp4 := Real.cos_le_one (φ 1 - φ 3)
    have hp5 := Real.cos_le_one (φ 1)
    have hp6 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp7 := Real.cos_le_one (φ 0 - φ 1 + φ 3)
    have hp8 := Real.cos_le_one (φ 0 - φ 2)
    have hp9 := Real.cos_le_one (φ 0)
    have hp10 := Real.cos_le_one (φ 0 + φ 3)
    have hp11 := Real.cos_le_one (φ 0 + φ 1 - φ 2 - φ 3)
    have hp12 := Real.cos_le_one (φ 0 + φ 1 - φ 3)
    have hp13 := Real.cos_le_one (φ 0 + φ 1)
    have hn0 : 1 - Real.cos (φ 1 + φ 2) ≤ 2 * (1 - Real.cos (φ 1)) + 2 * (1 - Real.cos (φ 2)) := by
      simpa using one_sub_cos_add_le (φ 1) (φ 2)
    have hn1 : 1 - Real.cos (φ 0 - φ 2 - φ 3) ≤ 2 * (1 - Real.cos (φ 0 - φ 2)) + 2 * (1 - Real.cos (φ 3)) := by
      have h := one_sub_cos_add_le (φ 0 - φ 2) (-φ 3); rw [Real.cos_neg] at h
      rw [show φ 0 - φ 2 - φ 3 = (φ 0 - φ 2) + (-φ 3) by ring]; linarith
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9, hfl_10, hfl_11, hfl_12, hfl_13, hfl_14, hfl_15, hfl_16] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 - φ 1) = Real.cos (φ 0 + φ 1) := by rw [show -φ 0 - φ 1 = -(φ 0 + φ 1) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 - φ 1 + φ 3) = Real.cos (φ 0 + φ 1 - φ 3) := by rw [show -φ 0 - φ 1 + φ 3 = -(φ 0 + φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 - φ 1 + φ 2 + φ 3) = Real.cos (φ 0 + φ 1 - φ 2 - φ 3) := by rw [show -φ 0 - φ 1 + φ 2 + φ 3 = -(φ 0 + φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0 - φ 3) = Real.cos (φ 0 + φ 3) := by rw [show -φ 0 - φ 3 = -(φ 0 + φ 3) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 + φ 1 - φ 3) = Real.cos (φ 0 - φ 1 + φ 3) := by rw [show -φ 0 + φ 1 - φ 3 = -(φ 0 - φ 1 + φ 3) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 1 + φ 2 + φ 3) = Real.cos (φ 1 - φ 2 - φ 3) := by rw [show -φ 1 + φ 2 + φ 3 = -(φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 2 - φ 3) = Real.cos (φ 2 + φ 3) := by rw [show -φ 2 - φ 3 = -(φ 2 + φ 3) by ring, Real.cos_neg]
    have hfl_10 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_11 : Real.cos (-φ 3) = Real.cos (φ 3) := by rw [show -φ 3 = -(φ 3) by ring, Real.cos_neg]
    have hfl_12 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_13 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 3)
    have hp1 := Real.cos_le_one (φ 2)
    have hp2 := Real.cos_le_one (φ 2 + φ 3)
    have hp3 := Real.cos_le_one (φ 1 - φ 2 - φ 3)
    have hp4 := Real.cos_le_one (φ 1 - φ 3)
    have hp5 := Real.cos_le_one (φ 1)
    have hp6 := Real.cos_le_one (φ 0 - φ 1 + φ 3)
    have hp7 := Real.cos_le_one (φ 0 - φ 2)
    have hp8 := Real.cos_le_one (φ 0)
    have hp9 := Real.cos_le_one (φ 0 + φ 3)
    have hp10 := Real.cos_le_one (φ 0 + φ 1 - φ 2 - φ 3)
    have hp11 := Real.cos_le_one (φ 0 + φ 1 - φ 3)
    have hp12 := Real.cos_le_one (φ 0 + φ 1)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9, hfl_10, hfl_11, hfl_12, hfl_13] at *
    linarith
private theorem pyr_bound (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian pyrH θ) ≤ traceAbs (hamiltonian pyrH fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge pyrH θ (pyrGauge θ)]
  let B : (Fin 4 → ℝ) → Matrix (Fin 8) (Fin 8) ℂ := fun φ i j =>
    if pyrAdj i j = true then Complex.exp (Complex.I * (dotVec (pyrEdgeVec i j) φ : ℝ)) else 0
  have hrew : ∀ φ : Fin 4 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, pyrAdj i j = true → θ' (pyrL i) (pyrR j) = dotVec (pyrEdgeVec i j) φ) →
      traceAbs (hamiltonian pyrH θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 8) (Fin 8) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 8) (Fin 8) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq pyrEquiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, pyrEquiv, pyrV, hamiltonian, pyrEdge_LL]
    · change hamiltonian pyrH θ' ⟨pyrL i, pyrV_mem (Sum.inl i)⟩ ⟨pyrR l, pyrV_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, pyrEdge_LR, B]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian pyrH θ' ⟨pyrR j, pyrV_mem (Sum.inr j)⟩ ⟨pyrL k, pyrV_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, pyrEdge_RL, B]
      split_ifs with h
      · rw [hsk' (pyrL k) (pyrR j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, pyrEquiv, pyrV, hamiltonian, pyrEdge_RR]
  rw [hrew (pyrFlux θ) (fun u v => θ u v + pyrGauge θ u - pyrGauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => pyrEdge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 4 → ℝ, (Matrix.det ((1 : Matrix (Fin 8) (Fin 8) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ pyrUP (t ^ 2) := by
    intro φ
    have h1 := detFuel_eq_det (M := pyrM) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ) (fun i => by fin_cases i <;> simp [pyrM]) (fun i k d hd => by fin_cases i <;> fin_cases k <;> simp [pyrM] at hd ⊢) (fun i k => by
      simp only [Matrix.mul_apply, B, Matrix.conjTranspose_apply]
      exact pyrBBH_eq φ i k)
    rw [← h1, pyrDetEq, evalUP_re]
  rw [hd (pyrFlux θ), hd (fun _ => 0)]
  exact pyrCos_le (pyrFlux θ) t

-- ===== Graph: pleaf (m=8, n=9, E=20, chords=4) =====
private def pleafH : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (-1, 0)}
private def pleafL : Fin 8 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-2, -1, false)
  | ⟨1, _⟩ => (-2, 0, false)
  | ⟨2, _⟩ => (-1, -1, false)
  | ⟨3, _⟩ => (-1, 0, false)
  | ⟨4, _⟩ => (-1, 1, false)
  | ⟨5, _⟩ => (0, -1, false)
  | ⟨6, _⟩ => (0, 0, false)
  | ⟨7, _⟩ => (1, -1, false)
private def pleafR : Fin 9 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-2, 0, true)
  | ⟨1, _⟩ => (-1, -1, true)
  | ⟨2, _⟩ => (-1, 0, true)
  | ⟨3, _⟩ => (-1, 1, true)
  | ⟨4, _⟩ => (0, -1, true)
  | ⟨5, _⟩ => (0, 0, true)
  | ⟨6, _⟩ => (0, 1, true)
  | ⟨7, _⟩ => (1, -1, true)
  | ⟨8, _⟩ => (1, 0, true)
private def pleafV : Fin 8 ⊕ Fin 9 → ℤ × ℤ × Bool
  | Sum.inl i => pleafL i
  | Sum.inr j => pleafR j
private def pleafAdj (i : Fin 8) (j : Fin 9) : Bool :=
  (i.val == 0 && j.val == 0) || (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0) || (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) || (i.val == 2 && j.val == 2) || (i.val == 2 && j.val == 4) || (i.val == 3 && j.val == 2) || (i.val == 3 && j.val == 3) || (i.val == 3 && j.val == 5) || (i.val == 4 && j.val == 3) || (i.val == 4 && j.val == 6) || (i.val == 5 && j.val == 4) || (i.val == 5 && j.val == 5) || (i.val == 5 && j.val == 7) || (i.val == 6 && j.val == 5) || (i.val == 6 && j.val == 6) || (i.val == 6 && j.val == 8) || (i.val == 7 && j.val == 7) || (i.val == 7 && j.val == 8)
private def pleafEdgeVec (i : Fin 8) (j : Fin 9) : Exp4 :=
  if i.val == 2 && j.val == 2 then (1, 0, 0, 0) else
  if i.val == 5 && j.val == 5 then (0, 1, 0, 0) else
  if i.val == 6 && j.val == 6 then (0, 0, 1, 0) else
  if i.val == 7 && j.val == 8 then (0, 0, 0, 1) else
  (0, 0, 0, 0)
private def pleafM (i k : Fin 8) : Entry :=
  if i.val == 0 && k.val == 0 then Entry.diag 2 else
  if i.val == 0 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 0 && k.val == 2 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 1 && k.val == 1 then Entry.diag 2 else
  if i.val == 1 && k.val == 2 then Entry.off (-1, 0, 0, 0) else
  if i.val == 1 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 2 && k.val == 0 then Entry.off (0, 0, 0, 0) else
  if i.val == 2 && k.val == 1 then Entry.off (1, 0, 0, 0) else
  if i.val == 2 && k.val == 2 then Entry.diag 3 else
  if i.val == 2 && k.val == 3 then Entry.off (1, 0, 0, 0) else
  if i.val == 2 && k.val == 5 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 1 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 2 then Entry.off (-1, 0, 0, 0) else
  if i.val == 3 && k.val == 3 then Entry.diag 3 else
  if i.val == 3 && k.val == 4 then Entry.off (0, 0, 0, 0) else
  if i.val == 3 && k.val == 5 then Entry.off (0, -1, 0, 0) else
  if i.val == 3 && k.val == 6 then Entry.off (0, 0, 0, 0) else
  if i.val == 4 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 4 && k.val == 4 then Entry.diag 2 else
  if i.val == 4 && k.val == 6 then Entry.off (0, 0, -1, 0) else
  if i.val == 5 && k.val == 2 then Entry.off (0, 0, 0, 0) else
  if i.val == 5 && k.val == 3 then Entry.off (0, 1, 0, 0) else
  if i.val == 5 && k.val == 5 then Entry.diag 3 else
  if i.val == 5 && k.val == 6 then Entry.off (0, 1, 0, 0) else
  if i.val == 5 && k.val == 7 then Entry.off (0, 0, 0, 0) else
  if i.val == 6 && k.val == 3 then Entry.off (0, 0, 0, 0) else
  if i.val == 6 && k.val == 4 then Entry.off (0, 0, 1, 0) else
  if i.val == 6 && k.val == 5 then Entry.off (0, -1, 0, 0) else
  if i.val == 6 && k.val == 6 then Entry.diag 3 else
  if i.val == 6 && k.val == 7 then Entry.off (0, 0, 0, -1) else
  if i.val == 7 && k.val == 5 then Entry.off (0, 0, 0, 0) else
  if i.val == 7 && k.val == 6 then Entry.off (0, 0, 0, 1) else
  if i.val == 7 && k.val == 7 then Entry.diag 2 else
  Entry.zero
private def pleafGauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun u =>
  if u = (-2, -1, false) then 0 else
  if u = (-2, 0, false) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) else
  if u = (-1, -1, false) then θ (-2, -1, false) (-1, -1, true) + (-(θ (-1, -1, false) (-1, -1, true))) else
  if u = (-1, 0, false) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) else
  if u = (-1, 1, false) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (-1, 1, true) + (-(θ (-1, 1, false) (-1, 1, true))) else
  if u = (0, -1, false) then θ (-2, -1, false) (-1, -1, true) + (-(θ (-1, -1, false) (-1, -1, true))) + θ (-1, -1, false) (0, -1, true) + (-(θ (0, -1, false) (0, -1, true))) else
  if u = (0, 0, false) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (0, 0, true) + (-(θ (0, 0, false) (0, 0, true))) else
  if u = (1, -1, false) then θ (-2, -1, false) (-1, -1, true) + (-(θ (-1, -1, false) (-1, -1, true))) + θ (-1, -1, false) (0, -1, true) + (-(θ (0, -1, false) (0, -1, true))) + θ (0, -1, false) (1, -1, true) + (-(θ (1, -1, false) (1, -1, true))) else
  if u = (-2, 0, true) then θ (-2, -1, false) (-2, 0, true) else
  if u = (-1, -1, true) then θ (-2, -1, false) (-1, -1, true) else
  if u = (-1, 0, true) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) else
  if u = (-1, 1, true) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (-1, 1, true) else
  if u = (0, -1, true) then θ (-2, -1, false) (-1, -1, true) + (-(θ (-1, -1, false) (-1, -1, true))) + θ (-1, -1, false) (0, -1, true) else
  if u = (0, 0, true) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (0, 0, true) else
  if u = (0, 1, true) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (-1, 1, true) + (-(θ (-1, 1, false) (-1, 1, true))) + θ (-1, 1, false) (0, 1, true) else
  if u = (1, -1, true) then θ (-2, -1, false) (-1, -1, true) + (-(θ (-1, -1, false) (-1, -1, true))) + θ (-1, -1, false) (0, -1, true) + (-(θ (0, -1, false) (0, -1, true))) + θ (0, -1, false) (1, -1, true) else
  if u = (1, 0, true) then θ (-2, -1, false) (-2, 0, true) + (-(θ (-2, 0, false) (-2, 0, true))) + θ (-2, 0, false) (-1, 0, true) + (-(θ (-1, 0, false) (-1, 0, true))) + θ (-1, 0, false) (0, 0, true) + (-(θ (0, 0, false) (0, 0, true))) + θ (0, 0, false) (1, 0, true) else
  0
private def pleafFlux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => θ (-1, -1, false) (-1, 0, true) + pleafGauge θ (-1, -1, false) - pleafGauge θ (-1, 0, true)
  | ⟨1, _⟩ => θ (0, -1, false) (0, 0, true) + pleafGauge θ (0, -1, false) - pleafGauge θ (0, 0, true)
  | ⟨2, _⟩ => θ (0, 0, false) (0, 1, true) + pleafGauge θ (0, 0, false) - pleafGauge θ (0, 1, true)
  | ⟨3, _⟩ => θ (1, -1, false) (1, 0, true) + pleafGauge θ (1, -1, false) - pleafGauge θ (1, 0, true)
private def pleafUP : UPoly := [
    (0, [(1, (0, 0, 0, 0))]),
    (1, [(20, (0, 0, 0, 0))]),
    (2, [(161, (0, 0, 0, 0))]),
    (3, [(1, (-1, 0, 0, 0)), (1, (-1, 1, 0, 0)), (1, (0, -1, 0, 1)), (1, (0, 0, -1, 0)), (673, (0, 0, 0, 0)), (1, (0, 0, 1, 0)), (1, (0, 1, 0, -1)), (1, (1, -1, 0, 0)), (1, (1, 0, 0, 0))]),
    (4, [(12, (-1, 0, 0, 0)), (9, (-1, 1, 0, 0)), (11, (0, -1, 0, 1)), (11, (0, 0, -1, 0)), (1569, (0, 0, 0, 0)), (11, (0, 0, 1, 0)), (11, (0, 1, 0, -1)), (9, (1, -1, 0, 0)), (12, (1, 0, 0, 0))]),
    (5, [(50, (-1, 0, 0, 0)), (1, (-1, 0, 0, 1)), (29, (-1, 1, 0, 0)), (1, (-1, 1, 1, 0)), (1, (0, -1, 0, 0)), (42, (0, -1, 0, 1)), (1, (0, -1, 1, 1)), (43, (0, 0, -1, 0)), (2031, (0, 0, 0, 0)), (43, (0, 0, 1, 0)), (1, (0, 1, -1, -1)), (42, (0, 1, 0, -1)), (1, (0, 1, 0, 0)), (1, (1, -1, -1, 0)), (29, (1, -1, 0, 0)), (1, (1, 0, 0, -1)), (50, (1, 0, 0, 0))]),
    (6, [(1, (-1, -1, 0, 1)), (1, (-1, 0, -1, 0)), (87, (-1, 0, 0, 0)), (5, (-1, 0, 0, 1)), (1, (-1, 0, 1, 0)), (-1, (-1, 0, 1, 1)), (1, (-1, 1, 0, -1)), (40, (-1, 1, 0, 0)), (5, (-1, 1, 1, 0)), (6, (0, -1, 0, 0)), (67, (0, -1, 0, 1)), (7, (0, -1, 1, 1)), (72, (0, 0, -1, 0)), (1363, (0, 0, 0, 0)), (72, (0, 0, 1, 0)), (7, (0, 1, -1, -1)), (67, (0, 1, 0, -1)), (6, (0, 1, 0, 0)), (5, (1, -1, -1, 0)), (40, (1, -1, 0, 0)), (1, (1, -1, 0, 1)), (-1, (1, 0, -1, -1)), (1, (1, 0, -1, 0)), (5, (1, 0, 0, -1)), (87, (1, 0, 0, 0)), (1, (1, 0, 1, 0)), (1, (1, 1, 0, -1))]),
    (7, [(3, (-1, -1, 0, 1)), (4, (-1, 0, -1, 0)), (58, (-1, 0, 0, 0)), (7, (-1, 0, 0, 1)), (4, (-1, 0, 1, 0)), (-3, (-1, 0, 1, 1)), (3, (-1, 1, 0, -1)), (22, (-1, 1, 0, 0)), (7, (-1, 1, 1, 0)), (1, (0, -1, -1, 0)), (10, (0, -1, 0, 0)), (41, (0, -1, 0, 1)), (13, (0, -1, 1, 1)), (48, (0, 0, -1, 0)), (1, (0, 0, 0, -1)), (404, (0, 0, 0, 0)), (1, (0, 0, 0, 1)), (48, (0, 0, 1, 0)), (13, (0, 1, -1, -1)), (41, (0, 1, 0, -1)), (10, (0, 1, 0, 0)), (1, (0, 1, 1, 0)), (7, (1, -1, -1, 0)), (22, (1, -1, 0, 0)), (3, (1, -1, 0, 1)), (-3, (1, 0, -1, -1)), (4, (1, 0, -1, 0)), (7, (1, 0, 0, -1)), (58, (1, 0, 0, 0)), (4, (1, 0, 1, 0)), (3, (1, 1, 0, -1))]),
    (8, [(1, (-1, -1, 0, 1)), (1, (-1, -1, 1, 1)), (3, (-1, 0, -1, 0)), (10, (-1, 0, 0, 0)), (2, (-1, 0, 0, 1)), (3, (-1, 0, 1, 0)), (-1, (-1, 0, 1, 1)), (1, (-1, 1, -1, -1)), (1, (-1, 1, 0, -1)), (4, (-1, 1, 0, 0)), (2, (-1, 1, 1, 0)), (2, (0, -1, -1, 0)), (4, (0, -1, 0, 0)), (7, (0, -1, 0, 1)), (5, (0, -1, 1, 1)), (-1, (0, 0, -1, -1)), (9, (0, 0, -1, 0)), (2, (0, 0, 0, -1)), (36, (0, 0, 0, 0)), (2, (0, 0, 0, 1)), (9, (0, 0, 1, 0)), (-1, (0, 0, 1, 1)), (5, (0, 1, -1, -1)), (7, (0, 1, 0, -1)), (4, (0, 1, 0, 0)), (2, (0, 1, 1, 0)), (2, (1, -1, -1, 0)), (4, (1, -1, 0, 0)), (1, (1, -1, 0, 1)), (1, (1, -1, 1, 1)), (-1, (1, 0, -1, -1)), (3, (1, 0, -1, 0)), (2, (1, 0, 0, -1)), (10, (1, 0, 0, 0)), (3, (1, 0, 1, 0)), (1, (1, 1, -1, -1)), (1, (1, 1, 0, -1))])
  ]
private lemma pleafDetEq : detFuel 8 pleafM (List.finRange 8) 0 = pleafUP := by rfl
private lemma pleafV_mem (x : Fin 8 ⊕ Fin 9) : pleafV x ∈ verts pleafH := by
  rcases x with i | j
  · fin_cases i <;> decide
  · fin_cases j <;> decide
private lemma pleafV_inj : Function.Injective pleafV := by
  intro x y h; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp_all [pleafV, pleafL, pleafR]
private lemma pleafV_card : Fintype.card (Fin 8 ⊕ Fin 9) = (verts pleafH).card := by decide
private noncomputable def pleafEquiv : Fin 8 ⊕ Fin 9 ≃ verts pleafH :=
  Equiv.ofBijective (fun x => ⟨pleafV x, pleafV_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => pleafV_inj (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact pleafV_card⟩)
private lemma pleafEdge_LL (i j : Fin 8) : ¬ IsEdge pleafH (pleafL i) (pleafL j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma pleafEdge_RR (i j : Fin 9) : ¬ IsEdge pleafH (pleafR i) (pleafR j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma pleafEdge_LR (i : Fin 8) (j : Fin 9) : IsEdge pleafH (pleafL i) (pleafR j) ↔ pleafAdj i j = true := by
  fin_cases i <;> fin_cases j <;> decide
private lemma pleafEdge_RL (j : Fin 9) (i : Fin 8) : IsEdge pleafH (pleafR j) (pleafL i) ↔ pleafAdj i j = true := by
  fin_cases j <;> fin_cases i <;> decide
private lemma pleafEdge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 8) (j : Fin 9) (h : pleafAdj i j = true) :
    θ (pleafL i) (pleafR j) + pleafGauge θ (pleafL i) - pleafGauge θ (pleafR j) = dotVec (pleafEdgeVec i j) (pleafFlux θ) := by
  fin_cases i <;> fin_cases j
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafAdj] at h
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
  · simp [pleafL, pleafR, pleafGauge, pleafEdgeVec, pleafFlux, dotVec]; try ring
private lemma pleafBBH_eq (φ : Fin 4 → ℝ) (i k : Fin 8) :
    (∑ j : Fin 9, (if pleafAdj i j = true then Complex.exp (Complex.I * (dotVec (pleafEdgeVec i j) φ : ℝ)) else 0) *
      star (if pleafAdj k j = true then Complex.exp (Complex.I * (dotVec (pleafEdgeVec k j) φ : ℝ)) else 0)) =
    evalEntryOff φ (pleafM i k) := by
  fin_cases i <;> fin_cases k
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafM, evalEntryOff, Fin.sum_univ_succ]
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; try (congr 1; push_cast; ring)
  · simp [pleafAdj, pleafEdgeVec, pleafM, evalEntryOff, dotVec, Fin.sum_univ_succ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; norm_num
private lemma pleafCos_le (φ : Fin 4 → ℝ) (t : ℝ) :
    evalUPR φ pleafUP (t ^ 2) ≤ evalUPR (fun _ => 0) pleafUP (t ^ 2) := by
  apply evalUPR_le_of_rows
  · positivity
  intro p hp
  simp only [pleafUP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 + φ 1) = Real.cos (φ 0 - φ 1) := by rw [show -φ 0 + φ 1 = -(φ 0 - φ 1) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 2)
    have hp1 := Real.cos_le_one (φ 1 - φ 3)
    have hp2 := Real.cos_le_one (φ 0 - φ 1)
    have hp3 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 1) = Real.cos (φ 0 - φ 1) := by rw [show -φ 0 + φ 1 = -(φ 0 - φ 1) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 2)
    have hp1 := Real.cos_le_one (φ 1 - φ 3)
    have hp2 := Real.cos_le_one (φ 0 - φ 1)
    have hp3 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 3) = Real.cos (φ 0 - φ 3) := by rw [show -φ 0 + φ 3 = -(φ 0 - φ 3) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 1 + φ 2 + φ 3) = Real.cos (φ 1 - φ 2 - φ 3) := by rw [show -φ 1 + φ 2 + φ 3 = -(φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 1) = Real.cos (φ 0 - φ 1) := by rw [show -φ 0 + φ 1 = -(φ 0 - φ 1) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 2)
    have hp1 := Real.cos_le_one (φ 1 - φ 2 - φ 3)
    have hp2 := Real.cos_le_one (φ 1 - φ 3)
    have hp3 := Real.cos_le_one (φ 1)
    have hp4 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp5 := Real.cos_le_one (φ 0 - φ 1)
    have hp6 := Real.cos_le_one (φ 0 - φ 3)
    have hp7 := Real.cos_le_one (φ 0)
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 2 + φ 3) = Real.cos (φ 0 - φ 2 - φ 3) := by rw [show -φ 0 + φ 2 + φ 3 = -(φ 0 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 0 - φ 1 + φ 3) = Real.cos (φ 0 + φ 1 - φ 3) := by rw [show -φ 0 - φ 1 + φ 3 = -(φ 0 + φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 - φ 2) = Real.cos (φ 0 + φ 2) := by rw [show -φ 0 - φ 2 = -(φ 0 + φ 2) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 1 - φ 3) = Real.cos (φ 0 - φ 1 + φ 3) := by rw [show -φ 0 + φ 1 - φ 3 = -(φ 0 - φ 1 + φ 3) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 + φ 3) = Real.cos (φ 0 - φ 3) := by rw [show -φ 0 + φ 3 = -(φ 0 - φ 3) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 1 + φ 2 + φ 3) = Real.cos (φ 1 - φ 2 - φ 3) := by rw [show -φ 1 + φ 2 + φ 3 = -(φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_10 : Real.cos (-φ 0 + φ 1) = Real.cos (φ 0 - φ 1) := by rw [show -φ 0 + φ 1 = -(φ 0 - φ 1) by ring, Real.cos_neg]
    have hfl_11 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_12 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_13 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 2)
    have hp1 := Real.cos_le_one (φ 1 - φ 2 - φ 3)
    have hp2 := Real.cos_le_one (φ 1 - φ 3)
    have hp3 := Real.cos_le_one (φ 1)
    have hp4 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp5 := Real.cos_le_one (φ 0 - φ 1)
    have hp6 := Real.cos_le_one (φ 0 - φ 1 + φ 3)
    have hp7 := Real.cos_le_one (φ 0 - φ 2)
    have hp8 := Real.cos_le_one (φ 0 - φ 3)
    have hp9 := Real.cos_le_one (φ 0)
    have hp10 := Real.cos_le_one (φ 0 + φ 2)
    have hp11 := Real.cos_le_one (φ 0 + φ 1 - φ 3)
    have hn0 : 1 - Real.cos (φ 0 - φ 2 - φ 3) ≤ 3 * ((1 - Real.cos (φ 0 - φ 1)) + (1 - Real.cos (φ 1 - φ 3)) + (1 - Real.cos (φ 2))) := by
      have h := one_sub_cos_add3_le (φ 0 - φ 1) (φ 1 - φ 3) (-φ 2); rw [Real.cos_neg] at h
      rw [show φ 0 - φ 2 - φ 3 = (φ 0 - φ 1) + (φ 1 - φ 3) + (-φ 2) by ring]; linarith
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9, hfl_10, hfl_11, hfl_12, hfl_13] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 2 + φ 3) = Real.cos (φ 0 - φ 2 - φ 3) := by rw [show -φ 0 + φ 2 + φ 3 = -(φ 0 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 1 - φ 2) = Real.cos (φ 1 + φ 2) := by rw [show -φ 1 - φ 2 = -(φ 1 + φ 2) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 3) = Real.cos (φ 3) := by rw [show -φ 3 = -(φ 3) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0 - φ 1 + φ 3) = Real.cos (φ 0 + φ 1 - φ 3) := by rw [show -φ 0 - φ 1 + φ 3 = -(φ 0 + φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 1 - φ 3) = Real.cos (φ 0 - φ 1 + φ 3) := by rw [show -φ 0 + φ 1 - φ 3 = -(φ 0 - φ 1 + φ 3) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 - φ 2) = Real.cos (φ 0 + φ 2) := by rw [show -φ 0 - φ 2 = -(φ 0 + φ 2) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 0 + φ 3) = Real.cos (φ 0 - φ 3) := by rw [show -φ 0 + φ 3 = -(φ 0 - φ 3) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_10 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_11 : Real.cos (-φ 1 + φ 2 + φ 3) = Real.cos (φ 1 - φ 2 - φ 3) := by rw [show -φ 1 + φ 2 + φ 3 = -(φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_12 : Real.cos (-φ 0 + φ 1) = Real.cos (φ 0 - φ 1) := by rw [show -φ 0 + φ 1 = -(φ 0 - φ 1) by ring, Real.cos_neg]
    have hfl_13 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_14 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_15 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 3)
    have hp1 := Real.cos_le_one (φ 2)
    have hp2 := Real.cos_le_one (φ 1 - φ 2 - φ 3)
    have hp3 := Real.cos_le_one (φ 1 - φ 3)
    have hp4 := Real.cos_le_one (φ 1)
    have hp5 := Real.cos_le_one (φ 1 + φ 2)
    have hp6 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp7 := Real.cos_le_one (φ 0 - φ 1)
    have hp8 := Real.cos_le_one (φ 0 - φ 1 + φ 3)
    have hp9 := Real.cos_le_one (φ 0 - φ 2)
    have hp10 := Real.cos_le_one (φ 0 - φ 3)
    have hp11 := Real.cos_le_one (φ 0)
    have hp12 := Real.cos_le_one (φ 0 + φ 2)
    have hp13 := Real.cos_le_one (φ 0 + φ 1 - φ 3)
    have hn0 : 1 - Real.cos (φ 0 - φ 2 - φ 3) ≤ 3 * ((1 - Real.cos (φ 0 - φ 1)) + (1 - Real.cos (φ 1 - φ 3)) + (1 - Real.cos (φ 2))) := by
      have h := one_sub_cos_add3_le (φ 0 - φ 1) (φ 1 - φ 3) (-φ 2); rw [Real.cos_neg] at h
      rw [show φ 0 - φ 2 - φ 3 = (φ 0 - φ 1) + (φ 1 - φ 3) + (-φ 2) by ring]; linarith
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9, hfl_10, hfl_11, hfl_12, hfl_13, hfl_14, hfl_15] at *
    linarith
  · simp only [evalLPR, dotVec, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero, zero_add, neg_zero, Real.cos_zero, mul_one]
    have hfl_1 : Real.cos (-φ 0 + φ 2 + φ 3) = Real.cos (φ 0 - φ 2 - φ 3) := by rw [show -φ 0 + φ 2 + φ 3 = -(φ 0 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_2 : Real.cos (-φ 2 - φ 3) = Real.cos (φ 2 + φ 3) := by rw [show -φ 2 - φ 3 = -(φ 2 + φ 3) by ring, Real.cos_neg]
    have hfl_3 : Real.cos (-φ 0 - φ 1 + φ 3) = Real.cos (φ 0 + φ 1 - φ 3) := by rw [show -φ 0 - φ 1 + φ 3 = -(φ 0 + φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_4 : Real.cos (-φ 0 - φ 1 + φ 2 + φ 3) = Real.cos (φ 0 + φ 1 - φ 2 - φ 3) := by rw [show -φ 0 - φ 1 + φ 2 + φ 3 = -(φ 0 + φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_5 : Real.cos (-φ 0 + φ 1 - φ 2 - φ 3) = Real.cos (φ 0 - φ 1 + φ 2 + φ 3) := by rw [show -φ 0 + φ 1 - φ 2 - φ 3 = -(φ 0 - φ 1 + φ 2 + φ 3) by ring, Real.cos_neg]
    have hfl_6 : Real.cos (-φ 0 + φ 1 - φ 3) = Real.cos (φ 0 - φ 1 + φ 3) := by rw [show -φ 0 + φ 1 - φ 3 = -(φ 0 - φ 1 + φ 3) by ring, Real.cos_neg]
    have hfl_7 : Real.cos (-φ 0 + φ 3) = Real.cos (φ 0 - φ 3) := by rw [show -φ 0 + φ 3 = -(φ 0 - φ 3) by ring, Real.cos_neg]
    have hfl_8 : Real.cos (-φ 0 + φ 1 + φ 2) = Real.cos (φ 0 - φ 1 - φ 2) := by rw [show -φ 0 + φ 1 + φ 2 = -(φ 0 - φ 1 - φ 2) by ring, Real.cos_neg]
    have hfl_9 : Real.cos (-φ 1 - φ 2) = Real.cos (φ 1 + φ 2) := by rw [show -φ 1 - φ 2 = -(φ 1 + φ 2) by ring, Real.cos_neg]
    have hfl_10 : Real.cos (-φ 3) = Real.cos (φ 3) := by rw [show -φ 3 = -(φ 3) by ring, Real.cos_neg]
    have hfl_11 : Real.cos (-φ 0 - φ 2) = Real.cos (φ 0 + φ 2) := by rw [show -φ 0 - φ 2 = -(φ 0 + φ 2) by ring, Real.cos_neg]
    have hfl_12 : Real.cos (-φ 0 + φ 2) = Real.cos (φ 0 - φ 2) := by rw [show -φ 0 + φ 2 = -(φ 0 - φ 2) by ring, Real.cos_neg]
    have hfl_13 : Real.cos (-φ 0 + φ 1) = Real.cos (φ 0 - φ 1) := by rw [show -φ 0 + φ 1 = -(φ 0 - φ 1) by ring, Real.cos_neg]
    have hfl_14 : Real.cos (-φ 1) = Real.cos (φ 1) := by rw [show -φ 1 = -(φ 1) by ring, Real.cos_neg]
    have hfl_15 : Real.cos (-φ 1 + φ 2 + φ 3) = Real.cos (φ 1 - φ 2 - φ 3) := by rw [show -φ 1 + φ 2 + φ 3 = -(φ 1 - φ 2 - φ 3) by ring, Real.cos_neg]
    have hfl_16 : Real.cos (-φ 1 + φ 3) = Real.cos (φ 1 - φ 3) := by rw [show -φ 1 + φ 3 = -(φ 1 - φ 3) by ring, Real.cos_neg]
    have hfl_17 : Real.cos (-φ 2) = Real.cos (φ 2) := by rw [show -φ 2 = -(φ 2) by ring, Real.cos_neg]
    have hfl_18 : Real.cos (-φ 0) = Real.cos (φ 0) := by rw [show -φ 0 = -(φ 0) by ring, Real.cos_neg]
    have hp0 := Real.cos_le_one (φ 3)
    have hp1 := Real.cos_le_one (φ 2)
    have hp2 := Real.cos_le_one (φ 1 - φ 2 - φ 3)
    have hp3 := Real.cos_le_one (φ 1 - φ 3)
    have hp4 := Real.cos_le_one (φ 1)
    have hp5 := Real.cos_le_one (φ 1 + φ 2)
    have hp6 := Real.cos_le_one (φ 0 - φ 1 - φ 2)
    have hp7 := Real.cos_le_one (φ 0 - φ 1)
    have hp8 := Real.cos_le_one (φ 0 - φ 1 + φ 3)
    have hp9 := Real.cos_le_one (φ 0 - φ 1 + φ 2 + φ 3)
    have hp10 := Real.cos_le_one (φ 0 - φ 2)
    have hp11 := Real.cos_le_one (φ 0 - φ 3)
    have hp12 := Real.cos_le_one (φ 0)
    have hp13 := Real.cos_le_one (φ 0 + φ 2)
    have hp14 := Real.cos_le_one (φ 0 + φ 1 - φ 2 - φ 3)
    have hp15 := Real.cos_le_one (φ 0 + φ 1 - φ 3)
    have hn0 : 1 - Real.cos (φ 2 + φ 3) ≤ 3 * ((1 - Real.cos (φ 2)) + (1 - Real.cos (φ 1 - φ 3)) + (1 - Real.cos (φ 1))) := by
      have h := one_sub_cos_add3_le (φ 2) (-(φ 1 - φ 3)) (φ 1); rw [Real.cos_neg] at h
      rw [show φ 2 + φ 3 = φ 2 + (-(φ 1 - φ 3)) + φ 1 by ring]; linarith
    have hn1 : 1 - Real.cos (φ 0 - φ 2 - φ 3) ≤ 3 * ((1 - Real.cos (φ 0 - φ 1)) + (1 - Real.cos (φ 1 - φ 3)) + (1 - Real.cos (φ 2))) := by
      have h := one_sub_cos_add3_le (φ 0 - φ 1) (φ 1 - φ 3) (-φ 2); rw [Real.cos_neg] at h
      rw [show φ 0 - φ 2 - φ 3 = (φ 0 - φ 1) + (φ 1 - φ 3) + (-φ 2) by ring]; linarith
    simp only [← sub_eq_add_neg, hfl_1, hfl_2, hfl_3, hfl_4, hfl_5, hfl_6, hfl_7, hfl_8, hfl_9, hfl_10, hfl_11, hfl_12, hfl_13, hfl_14, hfl_15, hfl_16, hfl_17, hfl_18] at *
    linarith
private theorem pleaf_bound (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian pleafH θ) ≤ traceAbs (hamiltonian pleafH fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge pleafH θ (pleafGauge θ)]
  let B : (Fin 4 → ℝ) → Matrix (Fin 8) (Fin 9) ℂ := fun φ i j =>
    if pleafAdj i j = true then Complex.exp (Complex.I * (dotVec (pleafEdgeVec i j) φ : ℝ)) else 0
  have hrew : ∀ φ : Fin 4 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, pleafAdj i j = true → θ' (pleafL i) (pleafR j) = dotVec (pleafEdgeVec i j) φ) →
      traceAbs (hamiltonian pleafH θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 8) (Fin 8) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 9) (Fin 9) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq pleafEquiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, pleafEquiv, pleafV, hamiltonian, pleafEdge_LL]
    · change hamiltonian pleafH θ' ⟨pleafL i, pleafV_mem (Sum.inl i)⟩ ⟨pleafR l, pleafV_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, pleafEdge_LR, B]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian pleafH θ' ⟨pleafR j, pleafV_mem (Sum.inr j)⟩ ⟨pleafL k, pleafV_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, pleafEdge_RL, B]
      split_ifs with h
      · rw [hsk' (pleafL k) (pleafR j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, pleafEquiv, pleafV, hamiltonian, pleafEdge_RR]
  rw [hrew (pleafFlux θ) (fun u v => θ u v + pleafGauge θ u - pleafGauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => pleafEdge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 4 → ℝ, (Matrix.det ((1 : Matrix (Fin 8) (Fin 8) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ pleafUP (t ^ 2) := by
    intro φ
    have h1 := detFuel_eq_det (M := pleafM) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ) (fun i => by fin_cases i <;> simp [pleafM]) (fun i k d hd => by fin_cases i <;> fin_cases k <;> simp [pleafM] at hd ⊢) (fun i k => by
      simp only [Matrix.mul_apply, B, Matrix.conjTranspose_apply]
      exact pleafBBH_eq φ i k)
    rw [← h1, pleafDetEq, evalUP_re]
  rw [hd (pleafFlux θ), hd (fun _ => 0)]
  exact pleafCos_le (pleafFlux θ) t

-- ===== Part 5: Final reduction to the 3 concrete graphs =====

private lemma cells_bound_of_std (H : Finset (ℤ × ℤ))
    (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hcard : H.card ≤ 4) (hsub : phenH ⊆ H)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  have hp3 : phenH.card = 3 := by decide
  have hge : 3 ≤ H.card := by linarith [Finset.card_le_card hsub]
  by_cases h3 : H.card = 3
  · have heq : H = phenH := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    subst heq; exact phen_bound θ hskew
  · have h4 : H.card = 4 := by omega
    have hdiff : (H \ phenH).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h4, hp3]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
    have hcH : c ∈ H := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
    have hcN : c ∉ phenH := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2
    have hHeq : H = insert c phenH := by
      ext x; by_cases hx : x ∈ phenH
      · simp [hx, hsub hx]
      · simp only [Finset.mem_insert, hx, or_false]
        exact ⟨fun hxH => Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hxH, hx⟩), fun h => h ▸ hcH⟩
    have h0mem : (0, 0) ∈ phenH := by decide
    have hreach : (cellGraph.induce (H : Set (ℤ × ℤ))).Reachable ⟨(0, 0), hsub h0mem⟩ ⟨c, hcH⟩ :=
      hconn.preconnected _ _
    have hnbr : ∃ x ∈ phenH, cellAdj x c := by
      obtain ⟨w⟩ := hreach
      have go : ∀ {a b : (H : Set (ℤ × ℤ))}, (cellGraph.induce (H : Set (ℤ × ℤ))).Walk a b →
          a.1 ∈ phenH → b.1 ∉ phenH → ∃ x ∈ phenH, ∃ y ∈ H, y ∉ phenH ∧ cellAdj x y := by
        intro a b q ha hb
        induction q with
        | nil => exact (hb ha).elim
        | @cons u v z huv q ih =>
          by_cases hv : v.1 ∈ phenH
          · exact ih hv hb
          · have hadj' : cellAdj u.1 v.1 ∨ cellAdj v.1 u.1 := by
              change cellGraph.Adj u.1 v.1 at huv
              rw [cellGraph, SimpleGraph.fromRel_adj] at huv
              exact huv.2
            have hadj : cellAdj u.1 v.1 := by
              rcases hadj' with h | h
              · exact h
              · rcases u with ⟨⟨a1, b1⟩, _⟩; rcases v with ⟨⟨a2, b2⟩, _⟩
                simp only [cellAdj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢; omega
            exact ⟨u.1, ha, v.1, v.2, hv, hadj⟩
      obtain ⟨x, hx, y, hyH, hyN, hxy⟩ := go w h0mem hcN
      have hyc : y = c := Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hyH, hyN⟩)
      exact ⟨x, hx, hyc ▸ hxy⟩
    obtain ⟨x, hx, hxc⟩ := hnbr
    have hcases : c = (1, 1) ∨ c = (1, -1) ∨ c = (-1, 1) ∨
        c = (-1, 0) ∨ c = (0, -1) ∨ c = (2, 0) ∨ c = (2, -1) ∨ c = (0, 2) ∨ c = (-1, 2) := by
      simp only [phenH, Finset.mem_insert, Finset.mem_singleton] at hx hcN
      rcases x with ⟨xa, xb⟩; rcases c with ⟨ca, cb⟩
      simp only [cellAdj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq] at hxc
      simp only [Prod.mk.injEq] at hcN ⊢
      rcases hx with hx | hx | hx
      · rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
        rcases hxc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
        rcases hxc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
        rcases hxc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    subst hHeq
    have hpyr_img : ∀ (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool)),
        (∀ u, cellsOf (fV u) = (cellsOf u).image fC) →
        (insert c phenH).image fC = pyrH →
        traceAbs (hamiltonian (insert c phenH) θ) ≤ traceAbs (hamiltonian (insert c phenH) fun _ _ => 0) :=
      fun fC fV hc' himg => bound_of_perm fC fV hc' _ (by rw [himg]; exact pyr_bound) θ hskew
    have hpleaf_img : ∀ (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool)),
        (∀ u, cellsOf (fV u) = (cellsOf u).image fC) →
        (insert c phenH).image fC = pleafH →
        traceAbs (hamiltonian (insert c phenH) θ) ≤ traceAbs (hamiltonian (insert c phenH) fun _ _ => 0) :=
      fun fC fV hc' himg => bound_of_perm fC fV hc' _ (by rw [himg]; exact pleaf_bound) θ hskew
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpyr_img (Equiv.refl _) (Equiv.refl _) (by simp) (by decide)
    · exact hpyr_img (swapCell.trans shearCell) (swapVert.trans shearVert)
        (fun u => by simp [cellsOf_shear, cellsOf_swap, Finset.image_image]) (by decide)
    · exact hpyr_img shearCell shearVert cellsOf_shear (by decide)
    · exact hpleaf_img (Equiv.refl _) (Equiv.refl _) (by simp) (by decide)
    · exact hpleaf_img swapCell swapVert cellsOf_swap (by decide)
    · exact hpleaf_img shearCell shearVert cellsOf_shear (by decide)
    · exact hpleaf_img (shearCell.trans swapCell) (shearVert.trans swapVert)
        (fun u => by simp [cellsOf_swap, cellsOf_shear, Finset.image_image]) (by decide)
    · exact hpleaf_img (swapCell.trans shearCell) (swapVert.trans shearVert)
        (fun u => by simp [cellsOf_shear, cellsOf_swap, Finset.image_image]) (by decide)
    · exact hpleaf_img ((swapCell.trans shearCell).trans swapCell) ((swapVert.trans shearVert).trans swapVert)
        (fun u => by simp [cellsOf_swap, cellsOf_shear, Finset.image_image]) (by decide)

end OMA.P_benzenoid_H1_aux

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy OMA.P_benzenoid_H1_aux in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1.H1 := by
  intro H hB hcard ⟨v, _, h3⟩ θ hskew _
  have hsub_v : cellsOf v ⊆ H := by
    have hcv : (cellsOf v).card = 3 := by
      rcases v with ⟨a, b, s⟩; cases s <;>
        simp [cellsOf, Finset.card_insert_of_notMem]
    have hle : (cellsOf v).card ≤ (cellsOf v ∩ H).card := by omega
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle ▸ Finset.inter_subset_right
  have htrans := bound_of_perm (transCell (-v.1) (-v.2.1)) (transVert (-v.1) (-v.2.1)) (cellsOf_trans (-v.1) (-v.2.1)) H
  apply htrans _ θ hskew
  intro θ₁ hsk₁
  set H₁ := H.image (transCell (-v.1) (-v.2.1))
  have hc₁ : (cellGraph.induce (H₁ : Set (ℤ × ℤ))).Connected := cellAdj_of_perm _ (cellAdj_trans _ _) H hB.2.1
  have hcard₁ : H₁.card ≤ 4 := by rw [Finset.card_image_of_injective _ (transCell _ _).injective]; exact hcard
  have hsub₁ : cellsOf (0, 0, v.2.2) ⊆ H₁ := by
    have hv0 : transVert (-v.1) (-v.2.1) v = (0, 0, v.2.2) := by rcases v with ⟨a, b, s⟩; simp [transVert]
    rw [← hv0, cellsOf_trans]
    exact Finset.image_subset_image hsub_v
  cases hs : v.2.2
  · rw [hs] at hsub₁
    apply bound_of_perm flipCell flipVert cellsOf_flip H₁ _ θ₁ hsk₁
    intro θ₂ hsk₂
    apply cells_bound_of_std (H₁.image flipCell) (cellAdj_of_perm _ cellAdj_flip H₁ hc₁)
    · rw [Finset.card_image_of_injective _ flipCell.injective]; exact hcard₁
    · have : phenH = (cellsOf (0, 0, false)).image flipCell := by decide
      rw [this]; exact Finset.image_subset_image hsub₁
    · exact hsk₂
  · rw [hs] at hsub₁
    have : phenH = cellsOf (0, 0, true) := by decide
    exact cells_bound_of_std H₁ hc₁ hcard₁ (this ▸ hsub₁) θ₁ hsk₁
