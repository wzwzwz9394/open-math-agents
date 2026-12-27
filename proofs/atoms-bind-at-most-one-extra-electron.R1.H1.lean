import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R1
import Mathlib

/-!
# Proof of `atoms-bind-at-most-one-extra-electron.R1.H1`

Two elementary variational proofs on `C¹_c` antisymmetric trial functions:
1. **Monotonicity** `E(n + 1, Z) ≤ E(n, Z)`:
   - For `n = 0`, `E(0, Z) = 0`, and dilating a smooth bump `φ(λ • x)` sends the one-electron
     Rayleigh quotient to `0` as `λ → 0⁺`.
   - For `n ≥ 1`, given an admissible `n`-electron trial function `ψ` supported in `‖x_i‖ ≤ M`,
     antisymmetrizing `ψ` with a dilated bump `φ(λ • (x_k - R e₀))` at `R = M + 2 / λ + 2` gives
     pairwise disjoint summand supports, so the Rayleigh quotient is bounded above by
     `E(ψ) + λ² K_φ + n λ → E(ψ)` as `λ → 0⁺`.
2. **Lieb's bound (1984)** `1 ≤ Z → 2 * Z ≤ n → E(n, Z) ≤ E(n + 1, Z)`:
   - Assume for contradiction `ε₀ := E(n, Z) - E(n + 1, Z) > 0`, and set `N = n + 1`,
     `M = 2 N / ε₀`.
   - For `ε > 0`, let `r_ε(y) = √(‖y‖² + ε²)`, `f(y) = M r_ε(y) / (r_ε(y) + M)`, and
     `F(x) = ∑_k f(x_k)`. Testing `φ = (1 - t F) ψ` in the variational principle yields
     `2 t (B(F ψ, ψ) - E_N ⟨F ψ, ψ⟩) ≤ δ + t² (Q(F ψ) - E_N ‖F ψ‖²)`.
   - Slicing at `x_k` handles `j ≠ k` via `E_n`; rewriting `Re ⟨∇(f ψ), ∇ψ⟩ = ‖∇(√f ψ)‖² - ‖(∇√f) ψ‖²`
     and applying 3D regularized Hardy gives nonnegativity of the `j = k` kinetic term; and the
     subadditivity bound `(f(a)+f(b))/(a+b) ≥ ½(f(a)/a + f(b)/b) - (f(a)+f(b))/(2M)` yields
     `B(F ψ, ψ) - E_N ⟨F ψ, ψ⟩ ≥ (ε₀ / 2) ⟨F ψ, ψ⟩ - Z ε ∑_k ∫ ‖ψ‖² / ‖x_k‖`.
   - Regularized Hardy gives a uniform positive lower bound `⟨F ψ, ψ⟩ ≥ c₀ > 0` for all
     `δ, ε ∈ (0, ρ]`, contradicting the upper bound for explicit small `t, ε, δ`.

Reuses the 3D regularized Coulomb Hardy helpers originally written in our verified
`atomic-ionization-energies-convexity.R1.H1` proof.
-/

namespace AtomsBindH1

open OMA.S_atoms_bind_at_most_one_extra_electron
open scoped BigOperators
open MeasureTheory

open MeasureTheory

/-- Coordinate basis vector in `E3`. -/
noncomputable def eVec (a : Fin 3) : E3 := EuclideanSpace.single a (1 : ℝ)

/-- Volume-preserving equivalence between `E3` and `Fin 3 → ℝ`. -/
noncomputable def e3Equiv : E3 ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

/-- Partial derivative in direction `a` of `φ : E3 → ℂ`. -/
noncomputable def pd (a : Fin 3) (φ : E3 → ℂ) (x : E3) : ℝ := ‖fderiv ℝ φ x (eVec a)‖

/-- `C¹` compactly supported functions have bounded norm and bounded gradient. -/
lemma continuous_hasCompactSupport_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    Continuous (fderiv ℝ f) ∧ HasCompactSupport (fderiv ℝ f) :=
  ⟨hf.continuous_fderiv one_ne_zero, hcs.fderiv ℝ⟩

/-- Integrability of `fun t : ℝ => g t` whose derivative is `g'` with compact support gives
`∫ g' = 0`. -/
lemma integral_deriv_eq_zero_of_compact {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ t : ℝ, R < |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith
  have hsupp : Function.support (deriv g) ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro t ht
    by_contra hnot
    have hbig : |R| + 1 < |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exact (by linarith [abs_nonneg R] : |R| + 1 < -t).trans_le (neg_le_abs t)
      · exact h2.trans_le (le_abs_self t)
    have hev : g =ᶠ[nhds t] 0 := by
      filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      apply hzero
      have htri : |t| - |u| ≤ |t - u| := by
        have := abs_sub_abs_le_abs_sub t u; linarith
      have : |t - u| = |u - t| := abs_sub_comm t u
      have := le_abs_self R
      linarith
    have : deriv g t = 0 := by
      have := hev.deriv_eq
      simpa using this
    exact ht this
  set M := |R| + 1
  have hcont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hint : IntervalIntegrable (deriv g) volume (-M) M := hcont.intervalIntegrable _ _
  have hftc : ∫ t in (-M)..M, deriv g t = g M - g (-M) :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => (hg.differentiable one_ne_zero) x) hint
  have hgM : g M = 0 := hzero M (by have := le_abs_self R; rw [abs_of_pos (by linarith [abs_nonneg R])]; linarith)
  have hgN : g (-M) = 0 := hzero (-M) (by have := le_abs_self R; rw [abs_neg, abs_of_pos (by linarith [abs_nonneg R])]; linarith)
  rw [hgM, hgN, sub_self] at hftc
  have hset : ∫ t : ℝ, deriv g t = ∫ t in Set.Ioc (-M) M, deriv g t := by
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra hne
    have hmem := hsupp hne
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    simp only [Set.mem_Icc] at hmem
    rcases ht with h1 | h2
    · have : t = -M := by linarith
      subst this
      have hev : g =ᶠ[nhds (-M)] 0 := by
        filter_upwards [Metric.ball_mem_nhds (-M) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
        rw [Metric.mem_ball, Real.dist_eq] at hu
        apply hzero
        have : |u| ≥ M - 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (-M) u
          rw [abs_neg, abs_of_pos (by linarith [abs_nonneg R]), abs_sub_comm] at this
          linarith
        have := le_abs_self R
        linarith
      exact hne (by simpa using hev.deriv_eq)
    · linarith
  rw [hset, ← intervalIntegral.integral_of_le (by linarith [abs_nonneg R])]
  exact hftc

/-- Integration by parts for a single coordinate derivative on `E3` (`C¹_c` function). -/
lemma integral_fderiv_eVec_eq_zero {g : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ g x (eVec a) = 0 := by
  have hcont : Continuous (fun x : E3 => fderiv ℝ g x (eVec a)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs' : HasCompactSupport (fun x : E3 => fderiv ℝ g x (eVec a)) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hf0 : fderiv ℝ g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
      exact hx (by simp [hf0])
  have hint : Integrable (fun x : E3 => fderiv ℝ g x (eVec a)) volume :=
    hcont.integrable_of_hasCompactSupport hcs'
  -- Transport to `ℝ × (Fin 2 → ℝ)` via `e3Equiv.trans (MeasurableEquiv.piFinSuccAbove ...)`
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e13 : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) := e3Equiv.trans e1
  let mp : MeasurePreserving e13 (volume : Measure E3) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  let F : ℝ × (Fin 2 → ℝ) → ℝ := fun p => fderiv ℝ g (e13.symm p) (eVec a)
  have heq : ∫ x : E3, fderiv ℝ g x (eVec a) = ∫ p : ℝ × (Fin 2 → ℝ), F p := by
    rw [← mp.integral_comp' (g := F)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F, Function.comp_apply]
    rw [e13.symm_apply_apply x]
  rw [heq]
  have hintF : Integrable F (volume.prod volume) :=
    (mp.integrable_comp_emb e13.measurableEmbedding).mp
      (hint.congr (Filter.Eventually.of_forall fun x => by
        dsimp only [F, Function.comp_apply]; rw [e13.symm_apply_apply x]))
  change ∫ p : ℝ × (Fin 2 → ℝ), F p ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm F hintF]
  have hslice : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, F (t, y) = 0 := by
    intro y
    let γ : ℝ → E3 := fun t => e13.symm (t, y)
    let h : ℝ → ℝ := fun t => g (γ t)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • eVec a := by
      intro t
      ext i
      have hi_eq : (e3Equiv (γ t)) i = (e1.symm (t, y)) i := by
        simp [γ, e13]
      have h0_eq : (e3Equiv (γ 0)) i = (e1.symm (0, y)) i := by
        simp [γ, e13]
      change (e3Equiv (γ t)) i = (e3Equiv (γ 0)) i + t * (eVec a).ofLp i
      rw [hi_eq, h0_eq]
      have hval_t : e1.symm (t, y) i = a.insertNth (α := fun _ => ℝ) t y i := by
        simp [e1]
      have hval_0 : e1.symm (0, y) i = a.insertNth (α := fun _ => ℝ) (0 : ℝ) y i := by
        simp [e1]
      rw [hval_t, hval_0]
      have hev : (eVec a).ofLp i = if i = a then (1 : ℝ) else 0 := by
        simp [eVec, PiLp.single_apply]
      rw [hev]
      by_cases hi : i = a
      · subst hi; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hγ_cd : ContDiff ℝ 1 γ := by
      have : γ = fun t => γ 0 + t • eVec a := funext hγ_eq
      rw [this]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hh_cd : ContDiff ℝ 1 h := hg.comp hγ_cd
    have hh_cs : HasCompactSupport h := by
      obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : E3)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ) (R + ‖γ 0‖)) fun t ht => ?_
      by_contra hnot
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hnot
      have hne : g (γ t) ≠ 0 := ht
      have hmem : γ t ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport g hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : ‖t • eVec a‖ = |t| := by
        rw [norm_smul, Real.norm_eq_abs, show ‖eVec a‖ = 1 by
          simp [eVec]]
        simp
      have htri : |t| - ‖γ 0‖ ≤ ‖γ t‖ := by
        rw [hγ_eq t, ← hnorm]
        have := norm_sub_norm_le (t • eVec a) (-γ 0)
        simpa [sub_neg_eq_add, add_comm] using this
      linarith
    have hderiv : ∀ t : ℝ, deriv h t = F (t, y) := by
      intro t
      have hdγ : HasDerivAt γ (eVec a) t := by
        have : γ = fun u => γ 0 + u • eVec a := funext hγ_eq
        rw [this]
        simpa using (hasDerivAt_id t).smul_const (eVec a) |>.const_add (γ 0)
      have hdg : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
        (hg.differentiable one_ne_zero (γ t)).hasFDerivAt
      exact (hdg.comp_hasDerivAt t hdγ).deriv
    have hfun : (fun t : ℝ => F (t, y)) = deriv h := funext fun t => (hderiv t).symm
    rw [hfun]
    exact integral_deriv_eq_zero_of_compact hh_cd hh_cs
  simp [hslice]

/-- Regularized Coulomb Hardy inequality in `ℝ³`:
for any `C¹_c` `φ : E3 → ℂ` and any `ε > 0`,
`∫ ‖φ x‖² / √(‖x‖² + ε²) ≤ ∫ ‖φ x‖ * √(∑_a ‖∂_a φ x‖²)`. -/
lemma reg_coulomb_bound {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≤
      ∫ x : E3, ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) := by
  let r : E3 → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 + ε ^ 2)
  have hr_pos : ∀ x : E3, 0 < r x := fun x => Real.sqrt_pos.mpr (by positivity)
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : E3 => ‖φ x‖ ^ 2) := by
    have : (fun x : E3 => ‖φ x‖ ^ 2) = fun x => (φ x).re ^ 2 + (φ x).im ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    have hre : ContDiff ℝ 1 (fun x => (φ x).re) := Complex.reCLM.contDiff.comp hφ
    have him : ContDiff ℝ 1 (fun x => (φ x).im) := Complex.imCLM.contDiff.comp hφ
    exact (hre.pow 2).add (him.pow 2)
  have hr_cd : ContDiff ℝ 1 r := by
    have hns : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2 + ε ^ 2) := by
      have : (fun x : E3 => ‖x‖ ^ 2 + ε ^ 2) = fun x => (∑ a : Fin 3, (x a) ^ 2) + ε ^ 2 := by
        ext x; rw [EuclideanSpace.real_norm_sq_eq]
      rw [this]
      exact (ContDiff.sum fun a _ =>
        ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.pow 2)).add contDiff_const
    exact hns.sqrt fun x => by positivity
  have hcoord_cd : ∀ a : Fin 3, ContDiff ℝ 1 (fun x : E3 => x a / r x * ‖φ x‖ ^ 2) := fun a =>
    (((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.div hr_cd (fun x => (hr_pos x).ne')).mul hnorm_sq_cd)
  have hcoord_cs : ∀ a : Fin 3, HasCompactSupport (fun x : E3 => x a / r x * ‖φ x‖ ^ 2) := by
    intro a
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => ?_
    apply subset_tsupport φ
    intro h0; apply hx; simp [h0]
  have hsum_zero : ∑ a : Fin 3, ∫ x : E3, fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a) = 0 :=
    Finset.sum_eq_zero fun a _ => integral_fderiv_eVec_eq_zero (hcoord_cd a) (hcoord_cs a) a
  have hint_a : ∀ a : Fin 3, Integrable (fun x : E3 => fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a)) volume :=
    fun a => ((hcoord_cd a).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcoord_cs a).isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  rw [← integral_finsetSum _ (fun a _ => hint_a a)] at hsum_zero
  -- Compute partial derivative of `y a / r y * ‖φ y‖²` via 1D derivative along `t ↦ x + t • eVec a`
  have hpd_formula : ∀ (x : E3) (a : Fin 3),
      fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a) =
        (1 / r x - (x a) ^ 2 / r x ^ 3) * ‖φ x‖ ^ 2 +
        (x a / r x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re + (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
    intro x a
    let γ : ℝ → E3 := fun t => x + t • eVec a
    have hγ0 : γ 0 = x := by simp [γ]
    have hdγ : HasDerivAt γ (eVec a) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec a)).const_add x
    have hline_coord : ∀ t : ℝ, (γ t) a = x a + t := by
      intro t; simp [γ, eVec]
    have hline_other : ∀ (t : ℝ) (b : Fin 3), b ≠ a → (γ t) b = x b := by
      intro t b hb; simp [γ, eVec, hb]
    have hline_ns : ∀ t : ℝ, ‖γ t‖ ^ 2 + ε ^ 2 = (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * t + t ^ 2 := by
      intro t
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun b => ((γ t) b) ^ 2) (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ (fun b => (x b) ^ 2) (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, ((γ t) b) ^ 2 = ∑ b ∈ Finset.univ.erase a, (x b) ^ 2 :=
        Finset.sum_congr rfl fun b hb => by rw [hline_other t b (Finset.ne_of_mem_erase hb)]
      rw [hrest, hline_coord t]
      ring
    have hdr_line : HasDerivAt (fun t : ℝ => r (γ t)) (x a / r x) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ => (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * t + t ^ 2) (2 * x a) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * t) (2 * x a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)).const_add (‖x‖ ^ 2 + ε ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
        have h12 := HasDerivAt.add h1 h2
        simpa [Pi.add_def] using h12
      have hpos0 : (‖x‖ ^ 2 + ε ^ 2) + 2 * x a * (0 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by
        simpa using (by positivity : ‖x‖ ^ 2 + ε ^ 2 ≠ 0)
      have hcomp := (Real.hasDerivAt_sqrt hpos0).comp (0 : ℝ) hpoly
      have hval : 1 / (2 * Real.sqrt ((‖x‖ ^ 2 + ε ^ 2) + 2 * x a * 0 + 0 ^ 2)) * (2 * x a) = x a / r x := by
        have hr0 : Real.sqrt ((‖x‖ ^ 2 + ε ^ 2) + 2 * x a * 0 + 0 ^ 2) = r x := by simp [r]
        rw [hr0]; field_simp [(hr_pos x).ne']
      rw [hval] at hcomp
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [r, hline_ns t])
    have hq_line : HasDerivAt (fun t : ℝ => (γ t) a / r (γ t)) (1 / r x - (x a) ^ 2 / r x ^ 3) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (γ t) a) 1 0 := by
        have := (hasDerivAt_id (0 : ℝ)).const_add (x a)
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hline_coord)
      have hdiv := hc.div hdr_line (by rw [hγ0]; exact (hr_pos x).ne')
      rw [hγ0] at hdiv
      refine hdiv.congr_deriv ?_
      have hrne : r x ≠ 0 := (hr_pos x).ne'
      field_simp [hrne]
    have hdφ_line : HasDerivAt (fun t : ℝ => φ (γ t)) (fderiv ℝ φ x (eVec a)) 0 := by
      have hf := (hφ.differentiable one_ne_zero x).hasFDerivAt
      rw [← hγ0] at hf
      simpa [Function.comp_def, hγ0] using hf.comp_hasDerivAt 0 hdγ
    have hre_line : HasDerivAt (fun t : ℝ => (φ (γ t)).re) (fderiv ℝ φ x (eVec a)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdφ_line
    have him_line : HasDerivAt (fun t : ℝ => (φ (γ t)).im) (fderiv ℝ φ x (eVec a)).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hdφ_line
    have hns_line : HasDerivAt (fun t : ℝ => ‖φ (γ t)‖ ^ 2)
        (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re + (φ x).im * (fderiv ℝ φ x (eVec a)).im)) 0 := by
      have h1 := ((hre_line.pow 2).add (him_line.pow 2))
      have heq_f : (fun t : ℝ => ‖φ (γ t)‖ ^ 2) = fun t => (φ (γ t)).re ^ 2 + (φ (γ t)).im ^ 2 := by
        ext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h1' := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrFun heq_f t)
      rw [hγ0] at h1'
      refine h1'.congr_deriv ?_
      ring
    have hprod_line := hq_line.mul hns_line
    have hlhs_line : HasDerivAt (fun t : ℝ => (γ t) a / r (γ t) * ‖φ (γ t)‖ ^ 2)
        (fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a)) 0 := by
      have hf := ((hcoord_cd a).differentiable one_ne_zero x).hasFDerivAt
      rw [← hγ0] at hf
      simpa [Function.comp_def, hγ0] using hf.comp_hasDerivAt 0 hdγ
    have heq_d := hlhs_line.unique hprod_line
    rw [hγ0] at heq_d
    rw [heq_d]
  have hpointwise : ∀ x : E3,
      2 * (‖φ x‖ ^ 2 / r x) - 2 * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
        ∑ a : Fin 3, fderiv ℝ (fun y : E3 => y a / r y * ‖φ y‖ ^ 2) x (eVec a) := by
    intro x
    simp_rw [hpd_formula x]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdiv_r : ∑ a : Fin 3, (1 / r x - (x a) ^ 2 / r x ^ 3) =
        (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / r x ^ 3 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
      have hrsq : r x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [(hr_pos x).ne']
      push_cast
      linarith
    have hdiv_ge : 2 / r x ≤ (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / r x ^ 3 := by
      rw [div_le_div_iff₀ (hr_pos x) (by positivity)]
      have hrsq : r x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hr3 : r x ^ 3 = r x * r x ^ 2 := by ring
      rw [hr3, hrsq]
      nlinarith [sq_nonneg ε, hr_pos x]
    have hcs_term : -2 * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
        ∑ a : Fin 3, (x a / r x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
      have habs : |∑ a : Fin 3, (x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)| ≤
          ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) := by
        calc |∑ a : Fin 3, (x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
              (φ x).im * (fderiv ℝ φ x (eVec a)).im)|
            ≤ ∑ a : Fin 3, |(x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
              (φ x).im * (fderiv ℝ φ x (eVec a)).im)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 3, (|x a| / r x) * (‖φ x‖ * pd a φ x) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_div, abs_of_pos (hr_pos x)]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hreim : ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
                  (φ x).im * (fderiv ℝ φ x (eVec a)).im) =
                  ((starRingEnd ℂ (φ x)) * fderiv ℝ φ x (eVec a)).re := by
                simp [Complex.mul_re]
              rw [hreim]
              calc |((starRingEnd ℂ (φ x)) * fderiv ℝ φ x (eVec a)).re|
                  ≤ ‖(starRingEnd ℂ (φ x)) * fderiv ℝ φ x (eVec a)‖ := Complex.abs_re_le_norm _
                _ = ‖φ x‖ * pd a φ x := by rw [norm_mul, Complex.norm_conj]; rfl
          _ = (‖φ x‖ / r x) * ∑ a : Fin 3, |x a| * pd a φ x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ ≤ (‖φ x‖ / r x) * (Real.sqrt (∑ a : Fin 3, (x a) ^ 2) *
                Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
                (fun a => |x a|) (fun a => pd a φ x)
              simpa [sq_abs] using this
          _ ≤ (‖φ x‖ / r x) * (r x * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              rw [← EuclideanSpace.real_norm_sq_eq]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          _ = ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) := by
              field_simp [(hr_pos x).ne']
      have hfactor : ∑ a : Fin 3, (x a / r x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) =
          2 * ∑ a : Fin 3, (x a / r x) * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
            (φ x).im * (fderiv ℝ φ x (eVec a)).im) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor]
      linarith [(abs_le.mp habs).1]
    rw [hdiv_r]
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖φ x‖)
    have h2eq : 2 * (‖φ x‖ ^ 2 / r x) = 2 / r x * ‖φ x‖ ^ 2 := by ring
    linarith [hmul, hcs_term, h2eq]
  have hint_lhs1 : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / r x) volume :=
    ((hnorm_sq_cd.continuous).div hr_cd.continuous (fun x => (hr_pos x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0]))
  have hint_lhs2 : Integrable (fun x : E3 => ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) volume := by
    refine (hφ.continuous.norm.mul (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun a _ => ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2))).integrable_of_hasCompactSupport ?_
    exact hcs.norm.mul_right
  have hint_sum := integrable_finsetSum Finset.univ (fun a _ => hint_a a)
  have hle := integral_mono ((hint_lhs1.const_mul 2).sub (hint_lhs2.const_mul 2)) hint_sum hpointwise
  change ∫ x : E3, 2 * (‖φ x‖ ^ 2 / r x) - 2 * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
    ∫ a : E3, ∑ i : Fin 3, fderiv ℝ (fun y : E3 => y i / r y * ‖φ y‖ ^ 2) a (eVec i) at hle
  rw [hsum_zero, integral_sub (hint_lhs1.const_mul 2) (hint_lhs2.const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  change ∫ x : E3, ‖φ x‖ ^ 2 / r x ≤ ∫ x : E3, ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)
  linarith

/-- Sharp Coulomb energy bound and integrability of `‖φ x‖² / ‖x‖` for any `C¹_c` `φ : E3 → ℂ`. -/
lemma coulomb_energy_lower_and_integrable {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : E3 => ‖φ x‖ ^ 2 / ‖x‖) volume ∧
      Z * ∫ x : E3, ‖φ x‖ ^ 2 / ‖x‖ ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (Z ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
  have hint_grad : Integrable (fun x : E3 => ∑ a : Fin 3, pd a φ x ^ 2) volume :=
    (continuous_finsetSum _ fun a _ =>
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ φ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hnot |>.fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  have hint_n2 : Integrable (fun x : E3 => ‖φ x‖ ^ 2) volume :=
    (hφ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0]))
  have hint_cross : Integrable (fun x : E3 => ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) volume :=
    (hφ.continuous.norm.mul (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun a _ => ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2))).integrable_of_hasCompactSupport
      hcs.norm.mul_right
  have hamgm : ∀ x : E3,
      Z * (‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)) ≤
        (1 / 2 : ℝ) * (∑ a : Fin 3, pd a φ x ^ 2) + (Z ^ 2 / 2) * ‖φ x‖ ^ 2 := by
    intro x
    set g := Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)
    have hgsq : g ^ 2 = ∑ a : Fin 3, pd a φ x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (g - Z * ‖φ x‖)]
  let B : ℝ := (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
    (Z ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2)
  let B1 : ℝ := (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
    (1 / 2 : ℝ) * (∫ x : E3, ‖φ x‖ ^ 2)
  have hbound_eps : ∀ (ε c : ℝ), 0 < ε → 0 ≤ c →
      c * ∫ x : E3, ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (c ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
    intro ε c hε hc
    have h1 := reg_coulomb_bound hφ hcs hε
    have h2 : c * ∫ x : E3, ‖φ x‖ * Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (c ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_grad.const_mul _) (hint_n2.const_mul _)]
      refine integral_mono (hint_cross.const_mul c) ((hint_grad.const_mul _).add (hint_n2.const_mul _)) fun x => ?_
      set g := Real.sqrt (∑ a : Fin 3, pd a φ x ^ 2)
      have hgsq : g ^ 2 = ∑ a : Fin 3, pd a φ x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith [sq_nonneg (g - c * ‖φ x‖)]
    exact (mul_le_mul_of_nonneg_left h1 hc).trans h2
  -- Monotone convergence along ε_k = 1 / (k + 1)
  let fn : ℕ → E3 → ENNReal := fun k x =>
    ENNReal.ofReal (‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
  have hmeas_fn : ∀ k, Measurable (fn k) := fun k =>
    (((hφ.continuous.norm.pow 2).div
      (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const))
      (fun x => (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
          (pow_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) 2))).ne')).measurable).ennreal_ofReal
  have hmono_fn : Monotone fn := by
    intro j k hjk x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    have hle : (1 / ((k + 1 : ℕ) : ℝ)) ≤ (1 / ((j + 1 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
    nlinarith [sq_nonneg (1 / ((j + 1 : ℕ) : ℝ)), show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  have hsup_eq : ∀ x : E3, x ≠ 0 → ⨆ k, fn k x = ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    apply le_antisymm
    · refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_left (sq_nonneg _) hxpos
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq hxpos.le).symm
        _ ≤ Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (1 / ((k + 1 : ℕ) : ℝ))])
    · have htend : Filter.Tendsto (fun k : ℕ => ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
          Filter.atTop (nhds (‖φ x‖ ^ 2 / ‖x‖)) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 / ((k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
          simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Filter.Tendsto (fun k : ℕ => Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
            Filter.atTop (nhds (Real.sqrt (‖x‖ ^ 2 + 0 ^ 2))) :=
          (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (h0.pow 2))
        have hsqne : Real.sqrt (‖x‖ ^ 2 + 0 ^ 2) ≠ 0 := by
          simpa [Real.sqrt_sq hxpos.le] using hxpos.ne'
        simpa [Pi.div_def, Real.sqrt_sq hxpos.le] using tendsto_const_nhds.div h1 hsqne
      have htendE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
      exact le_of_tendsto htendE (Filter.Eventually.of_forall fun k => le_iSup (fun k => fn k x) k)
  have hzero_null : (volume : Measure E3) {0} = 0 := MeasureTheory.measure_singleton (0 : E3)
  have hae_sup : (fun x => ⨆ k, fn k x) =ᵐ[volume] fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero_null
    by_contra hne
    exact hx (hsup_eq x hne)
  have hlint_eq : ∫⁻ x : E3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) = ⨆ k, ∫⁻ x : E3, fn k x := by
    rw [← lintegral_congr_ae hae_sup, lintegral_iSup hmeas_fn hmono_fn]
  have hlint_le : ∀ (c : ℝ), 0 ≤ c →
      ENNReal.ofReal c * ∫⁻ x : E3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (c ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2)) := by
    intro c hc
    rw [hlint_eq, ENNReal.mul_iSup]
    refine iSup_le fun k => ?_
    have hint_k : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / Real.sqrt (‖x‖ ^ 2 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2)) volume :=
      ((hφ.continuous.norm.pow 2).div
        (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const))
        (fun x => (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
            (pow_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) 2))).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
          subset_tsupport φ fun h0 => hx (by simp [h0]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (Filter.Eventually.of_forall fun x => by positivity),
      ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hbound_eps (1 / ((k + 1 : ℕ) : ℝ)) c (by positivity) hc)
  have hfin : ∫⁻ x : E3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) < ⊤ := by
    have h1 := hlint_le 1 zero_le_one
    simp only [ENNReal.ofReal_one, one_mul] at h1
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hmeas_q : AEStronglyMeasurable (fun x : E3 => ‖φ x‖ ^ 2 / ‖x‖) volume :=
    ((hφ.continuous.norm.pow 2).measurable.div continuous_norm.measurable).aestronglyMeasurable
  have hint_q : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / ‖x‖) volume := by
    refine ⟨hmeas_q, ?_⟩
    have : (fun x : E3 => ‖‖φ x‖ ^ 2 / ‖x‖‖ₑ) = fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖) := by
      ext x; exact Real.enorm_eq_ofReal (by positivity)
    rw [hasFiniteIntegral_def, this]
    exact hfin
  refine ⟨hint_q, ?_⟩
  have hZle := hlint_le Z hZ
  rw [← ofReal_integral_eq_lintegral_ofReal hint_q (Filter.Eventually.of_forall fun x => by positivity),
    ← ENNReal.ofReal_mul hZ] at hZle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hZle

/-- Directional derivative along a straight line `t ↦ x + t • v` at `t = 0`. -/
lemma hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) (x v : E) :
    HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
    have h0 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h0
    exact h0.const_add x
  have hf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hg.differentiable one_ne_zero x).hasFDerivAt
  exact hf.comp_hasDerivAt (0 : ℝ) hd

/-- Regularized 3D Hardy inequality: for any `C¹_c` `φ : E3 → ℂ` and `ε > 0`,
`∫ ‖φ x‖² / (‖x‖² + ε²) ≤ 4 * ∫ ∑_a ‖∂_a φ x‖²`. -/
lemma reg_hardy_bound {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2 := by
  let q : E3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hq_pos : ∀ x : E3, 0 < q x := fun x => by positivity
  have hq_cd : ContDiff ℝ 1 q := by
    have : q = fun x => (∑ a : Fin 3, (x a) ^ 2) + ε ^ 2 := by
      ext x; dsimp only [q]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [this]
    exact (ContDiff.sum fun a _ =>
      ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.pow 2)).add contDiff_const
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : E3 => ‖φ x‖ ^ 2) := by
    have : (fun x : E3 => ‖φ x‖ ^ 2) = fun x => (φ x).re ^ 2 + (φ x).im ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hφ).pow 2).add ((Complex.imCLM.contDiff.comp hφ).pow 2)
  have hcoord_cd : ∀ a : Fin 3, ContDiff ℝ 1 (fun x : E3 => x a / q x * ‖φ x‖ ^ 2) := fun a =>
    (((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.div hq_cd (fun x => (hq_pos x).ne')).mul hnorm_sq_cd)
  have hcoord_cs : ∀ a : Fin 3, HasCompactSupport (fun x : E3 => x a / q x * ‖φ x‖ ^ 2) := by
    intro a
    refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
      subset_tsupport φ fun h0 => hx (by simp [h0])
  have hsum_zero : ∑ a : Fin 3, ∫ x : E3, fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a) = 0 :=
    Finset.sum_eq_zero fun a _ => integral_fderiv_eVec_eq_zero (hcoord_cd a) (hcoord_cs a) a
  have hint_a : ∀ a : Fin 3, Integrable (fun x : E3 => fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a)) volume :=
    fun a => ((hcoord_cd a).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcoord_cs a).isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  rw [← integral_finsetSum _ (fun a _ => hint_a a)] at hsum_zero
  have hpd_formula : ∀ (x : E3) (a : Fin 3),
      fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a) =
        (1 / q x - 2 * (x a) ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 +
        (x a / q x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
    intro x a
    let γ : ℝ → E3 := fun t => x + t • eVec a
    have hγ0 : γ 0 = x := by simp [γ]
    have hdγ : HasDerivAt γ (eVec a) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec a)).const_add x
    have hline_coord : ∀ t : ℝ, (γ t) a = x a + t := fun t => by simp [γ, eVec]
    have hline_other : ∀ (t : ℝ) (b : Fin 3), b ≠ a → (γ t) b = x b := fun t b hb => by
      simp [γ, eVec, hb]
    have hline_q : ∀ t : ℝ, q (γ t) = q x + 2 * x a * t + t ^ 2 := by
      intro t
      dsimp only [q]
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun b => ((γ t) b) ^ 2) (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ (fun b => (x b) ^ 2) (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, ((γ t) b) ^ 2 = ∑ b ∈ Finset.univ.erase a, (x b) ^ 2 :=
        Finset.sum_congr rfl fun b hb => by rw [hline_other t b (Finset.ne_of_mem_erase hb)]
      rw [hrest, hline_coord t]; ring
    have hdq_line : HasDerivAt (fun t : ℝ => q (γ t)) (2 * x a) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q x + 2 * x a * t) (2 * x a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)).const_add (q x)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
      exact (by simpa [Pi.add_def] using HasDerivAt.add h1 h2 :
        HasDerivAt (fun t : ℝ => q x + 2 * x a * t + t ^ 2) (2 * x a) 0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hline_q)
    have hdiv_line : HasDerivAt (fun t : ℝ => (γ t) a / q (γ t))
        (1 / q x - 2 * (x a) ^ 2 / q x ^ 2) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (γ t) a) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (x a)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hline_coord)
      have hdiv := hc.div hdq_line (by rw [hγ0]; exact (hq_pos x).ne')
      rw [hγ0] at hdiv
      refine hdiv.congr_deriv ?_
      have hqne : q x ≠ 0 := (hq_pos x).ne'
      field_simp [hqne]
    have hdφ_line : HasDerivAt (fun t : ℝ => φ (γ t)) (fderiv ℝ φ x (eVec a)) 0 :=
      hasDerivAt_line hφ x (eVec a)
    have hns_line : HasDerivAt (fun t : ℝ => ‖φ (γ t)‖ ^ 2)
        (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
          (φ x).im * (fderiv ℝ φ x (eVec a)).im)) 0 := by
      have hre : HasDerivAt (fun t : ℝ => (φ (γ t)).re) (fderiv ℝ φ x (eVec a)).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdφ_line
      have him : HasDerivAt (fun t : ℝ => (φ (γ t)).im) (fderiv ℝ φ x (eVec a)).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdφ_line
      have h1 := ((hre.pow 2).add (him.pow 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by
          change ‖φ (γ t)‖ ^ 2 = (φ (γ t)).re ^ 2 + (φ (γ t)).im ^ 2
          rw [Complex.sq_norm, Complex.normSq_apply]; ring)
      have hγ0' : φ (γ 0) = φ x := by rw [hγ0]
      rw [hγ0'] at h1
      refine h1.congr_deriv ?_
      change ((2 : ℕ) : ℝ) * (φ x).re ^ (2 - 1) * (fderiv ℝ φ x (eVec a)).re +
        ((2 : ℕ) : ℝ) * (φ x).im ^ (2 - 1) * (fderiv ℝ φ x (eVec a)).im = _
      norm_num; ring
    have hlhs : HasDerivAt (fun t : ℝ => (γ t) a / q (γ t) * ‖φ (γ t)‖ ^ 2)
        (fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a)) 0 :=
      hasDerivAt_line (hcoord_cd a) x (eVec a)
    have heq := hlhs.unique (hdiv_line.mul hns_line)
    rw [hγ0] at heq
    exact heq
  have hpointwise : ∀ x : E3,
      (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) - 2 * ∑ a : Fin 3, pd a φ x ^ 2 ≤
        ∑ a : Fin 3, fderiv ℝ (fun y : E3 => y a / q y * ‖φ y‖ ^ 2) x (eVec a) := by
    intro x
    simp_rw [hpd_formula x]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdiv_eq : ∑ a : Fin 3, (1 / q x - 2 * (x a) ^ 2 / q x ^ 2) =
        (‖x‖ ^ 2 + 3 * ε ^ 2) / q x ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      dsimp only [q]
      field_simp [(hq_pos x).ne']
      push_cast; ring
    have hdiv_ge : 1 / q x ≤ (‖x‖ ^ 2 + 3 * ε ^ 2) / q x ^ 2 := by
      rw [div_le_div_iff₀ (hq_pos x) (by positivity)]
      dsimp only [q]; nlinarith [sq_nonneg ε, hq_pos x]
    have hcross : ∀ a : Fin 3,
        -((1 / 2 : ℝ) * (x a) ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 + 2 * pd a φ x ^ 2) ≤
          (x a / q x) * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re +
            (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
      intro a
      set d := fderiv ℝ φ x (eVec a)
      have hre_le : |(φ x).re * d.re + (φ x).im * d.im| ≤ ‖φ x‖ * ‖d‖ := by
        have hsq : ((φ x).re * d.re + (φ x).im * d.im) ^ 2 ≤ (‖φ x‖ * ‖d‖) ^ 2 := by
          rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          nlinarith [sq_nonneg ((φ x).re * d.im - (φ x).im * d.re)]
        have hnn : 0 ≤ ‖φ x‖ * ‖d‖ := mul_nonneg (norm_nonneg (φ x)) (norm_nonneg d)
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hsq
      have hterm_abs : |(x a / q x) * (2 * ((φ x).re * d.re + (φ x).im * d.im))| ≤
          2 * (|x a| / q x * ‖φ x‖) * ‖d‖ := by
        rw [abs_mul, abs_div, abs_of_pos (hq_pos x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : 0 ≤ |x a| / q x := by positivity
        nlinarith
      have hamgm : 2 * (|x a| / q x * ‖φ x‖) * ‖d‖ ≤
          (1 / 2 : ℝ) * (|x a| / q x * ‖φ x‖) ^ 2 + 2 * ‖d‖ ^ 2 := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * (|x a| / q x * ‖φ x‖) - ‖d‖)]
      have hsqeq : (|x a| / q x * ‖φ x‖) ^ 2 = (x a) ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]
      have hlo := (abs_le.mp (hterm_abs.trans hamgm)).1
      rw [hsqeq] at hlo
      have hpd_d : pd a φ x = ‖d‖ := rfl
      rw [hpd_d]
      ring_nf at hlo ⊢
      linarith
    have hsum_cross := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcross a
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at hsum_cross
    have hns_le : ‖x‖ ^ 2 / q x ^ 2 ≤ 1 / q x := by
      rw [div_le_div_iff₀ (by positivity) (hq_pos x)]
      dsimp only [q]; nlinarith [sq_nonneg ε, hq_pos x]
    have h1 := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖φ x‖)
    have h2 := mul_le_mul_of_nonneg_right hns_le (sq_nonneg ‖φ x‖)
    rw [hdiv_eq]
    have hhalf : (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) := by
      linarith [h2, show (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 = (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2) by ring,
        show (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) = (1 / 2 : ℝ) * (1 / q x * ‖φ x‖ ^ 2) by ring]
    have hsum_half : ∑ a : Fin 3, (1 / 2 : ℝ) * (x a) ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 =
        (1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; ring
    have hsum_cross' : -(1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 - 2 * ∑ a : Fin 3, pd a φ x ^ 2 ≤
        ∑ a : Fin 3, x a / q x * (2 * ((φ x).re * (fderiv ℝ φ x (eVec a)).re + (φ x).im * (fderiv ℝ φ x (eVec a)).im)) := by
      have hrew : -(1 / 2 : ℝ) * (‖x‖ ^ 2 / q x ^ 2) * ‖φ x‖ ^ 2 - 2 * ∑ a : Fin 3, pd a φ x ^ 2 =
          -((1 / 2 : ℝ) * ‖x‖ ^ 2 / q x ^ 2 * ‖φ x‖ ^ 2 + 2 * ∑ a : Fin 3, pd a φ x ^ 2) := by ring
      rw [hrew]
      exact hsum_cross
    linarith [h1, hsum_cross', hhalf, show 1 / q x * ‖φ x‖ ^ 2 = ‖φ x‖ ^ 2 / q x by ring]
  have hint_q : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / q x) volume :=
    ((hφ.continuous.norm.pow 2).div hq_cd.continuous (fun x => (hq_pos x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0]))
  have hint_grad : Integrable (fun x : E3 => ∑ a : Fin 3, pd a φ x ^ 2) volume :=
    (continuous_finsetSum _ fun a _ =>
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
        by_contra hnot
        have hf0 : fderiv ℝ φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hx (by simp [hf0]))
  have hle := integral_mono ((hint_q.const_mul (1 / 2 : ℝ)).sub (hint_grad.const_mul 2))
    (integrable_finsetSum _ fun a _ => hint_a a) hpointwise
  change ∫ x : E3, ((1 / 2 : ℝ) * (‖φ x‖ ^ 2 / q x) - 2 * ∑ a : Fin 3, pd a φ x ^ 2) ≤ _ at hle
  rw [hsum_zero, integral_sub (hint_q.const_mul _) (hint_grad.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  linarith

/-- Translation-invariant Coulomb integrability and bound on `E3`. -/
lemma coulomb_shift_bound {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (y : E3) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : E3 => ‖φ x‖ ^ 2 / dist x y) volume ∧
      Z * ∫ x : E3, ‖φ x‖ ^ 2 / dist x y ≤
        (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2) +
          (Z ^ 2 / 2) * (∫ x : E3, ‖φ x‖ ^ 2) := by
  let ψ : E3 → ℂ := fun x => φ (x + y)
  have hψ_cd : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψ_cs : HasCompactSupport ψ := hcs.comp_homeomorph (Homeomorph.addRight y)
  have ⟨hint, hbd⟩ := coulomb_energy_lower_and_integrable hψ_cd hψ_cs hZ
  let ey : E3 ≃ᵐ E3 := MeasurableEquiv.addRight y
  have hmp : MeasurePreserving ey volume volume :=
    MeasureTheory.measurePreserving_add_right volume y
  have hdist : ∀ x : E3, dist (x + y) y = ‖x‖ := fun x => by
    rw [dist_eq_norm, add_sub_cancel_right]
  have hint' : Integrable (fun x : E3 => ‖φ x‖ ^ 2 / dist x y) volume := by
    have hcongr : Integrable (fun x : E3 => ‖φ (ey x)‖ ^ 2 / dist (ey x) y) volume :=
      hint.congr (Filter.Eventually.of_forall fun x => by
        change ‖φ (x + y)‖ ^ 2 / ‖x‖ = ‖φ (x + y)‖ ^ 2 / dist (x + y) y
        rw [hdist])
    exact (hmp.integrable_comp_emb ey.measurableEmbedding).mp hcongr
  have hI1 : ∫ x : E3, ‖ψ x‖ ^ 2 / ‖x‖ = ∫ x : E3, ‖φ x‖ ^ 2 / dist x y := by
    rw [← hmp.integral_comp' (g := fun x : E3 => ‖φ x‖ ^ 2 / dist x y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change ‖φ (x + y)‖ ^ 2 / ‖x‖ = ‖φ (x + y)‖ ^ 2 / dist (x + y) y
      rw [hdist])
  have hI2 : ∫ x : E3, ∑ a : Fin 3, pd a ψ x ^ 2 = ∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2 := by
    rw [← hmp.integral_comp' (g := fun x : E3 => ∑ a : Fin 3, pd a φ x ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ a : Fin 3, pd a ψ x ^ 2 = ∑ a : Fin 3, pd a φ (x + y) ^ 2
    refine Finset.sum_congr rfl fun a _ => ?_
    have hf : fderiv ℝ ψ x = fderiv ℝ φ (x + y) := by
      have h1 := ((hφ.differentiable one_ne_zero (x + y)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).add_const y)
      simpa [ψ, Function.comp_def] using h1.fderiv
    simp [pd, hf]
  have hI3 : ∫ x : E3, ‖ψ x‖ ^ 2 = ∫ x : E3, ‖φ x‖ ^ 2 := by
    rw [← hmp.integral_comp' (g := fun x : E3 => ‖φ x‖ ^ 2)]
    rfl
  rw [hI1, hI2, hI3] at hbd
  exact ⟨hint', hbd⟩

/-- Unit-mass `C¹_c` bump function supported in the closed unit ball of `E3`. -/
lemma exists_unit_bump :
    ∃ φ : E3 → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀ x : E3, 1 ≤ ‖x‖ → φ x = 0) ∧
      ∫ x : E3, ‖φ x‖ ^ 2 = 1 := by
  let b : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : E3 → ℂ := fun x => (b x : ℂ)
  have hg_cd : ContDiff ℝ 1 g := (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1)))
  have hg_cs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) 1) fun x hx => ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hnot.le)
    exact hx (by simp [g, this])
  have hg_zero : ∀ x : E3, 1 ≤ ‖x‖ → g x = 0 := fun x hx => by
    have : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
    simp [g, this]
  have hint_g : Integrable (fun x : E3 => ‖g x‖ ^ 2) volume :=
    (hg_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx =>
        subset_tsupport g fun h0 => hx (by simp [h0]))
  have hpos : 0 < ∫ x : E3, ‖g x‖ ^ 2 := by
    refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hint_g).mpr ?_
    have hball_sub : Metric.ball (0 : E3) (1 / 2) ⊆ Function.support (fun x => ‖g x‖ ^ 2) := by
      intro x hx
      have h1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [g, h1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E3) (by norm_num : (0 : ℝ) < 1 / 2))
      (measure_mono hball_sub)
  let c : ℝ := (Real.sqrt (∫ x : E3, ‖g x‖ ^ 2))⁻¹
  refine ⟨fun x => (c : ℂ) * g x, contDiff_const.mul hg_cd, hg_cs.mul_left, ?_, ?_⟩
  · intro x hx; simp [hg_zero x hx]
  · have : (fun x : E3 => ‖(c : ℂ) * g x‖ ^ 2) = fun x => c ^ 2 * ‖g x‖ ^ 2 := by
      ext x; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [this, integral_const_mul]
    have hsq : c ^ 2 = (∫ x : E3, ‖g x‖ ^ 2)⁻¹ := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
    rw [hsq, inv_mul_cancel₀ hpos.ne']

/-- Partial derivative along electron `i`, direction `a` of `h : (Fin N → E3) → ℂ`. -/
noncomputable def npd {N : ℕ} (i : Fin N) (a : Fin 3) (h : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℝ :=
  ‖fderiv ℝ h x (Pi.single i (eVec a))‖

/-- Slice derivative agrees with electron-`i` partial derivative. -/
lemma fderiv_insertNth {n : ℕ} (i : Fin (n + 1)) (a : Fin 3)
    {h : (Fin (n + 1) → E3) → ℂ} (hh : ContDiff ℝ 1 h)
    (x' : Fin n → E3) (y : E3) :
    fderiv ℝ (fun z : E3 => h (i.insertNth z x')) y (eVec a) =
      fderiv ℝ h (i.insertNth y x') (Pi.single i (eVec a)) := by
  let L : E3 → (Fin (n + 1) → E3) := fun z => i.insertNth z x'
  have hL : HasFDerivAt L (ContinuousLinearMap.pi fun j =>
      if j = i then ContinuousLinearMap.id ℝ E3 else 0) y := by
    rw [hasFDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      have hfun : (fun z : E3 => L z j) = id := by ext z; simp [L, Fin.insertNth_apply_same]
      rw [hfun, if_pos rfl]; exact (ContinuousLinearMap.id ℝ E3).hasFDerivAt
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [L, Fin.insertNth_apply_succAbove, Fin.succAbove_ne] using
        (hasFDerivAt_const (x' k) y)
  have hcomp := (hh.differentiable one_ne_zero (L y)).hasFDerivAt.comp y hL
  have hval := congrArg (fun T => T (eVec a)) hcomp.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hval
  have heq : (ContinuousLinearMap.pi fun j =>
      if j = i then ContinuousLinearMap.id ℝ E3 else 0) (eVec a) =
      Pi.single i (eVec a) := by
    ext j
    simp only [ContinuousLinearMap.pi_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [heq] at hval
  exact hval

/-- Slice `C¹_c` properties for electron `i`. -/
lemma slice_cd_cs {n : ℕ} (i : Fin (n + 1)) {h : (Fin (n + 1) → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) (x' : Fin n → E3) :
    ContDiff ℝ 1 (fun z : E3 => h (i.insertNth z x')) ∧
      HasCompactSupport (fun z : E3 => h (i.insertNth z x')) := by
  have hL_cd : ContDiff ℝ 1 (fun z : E3 => (i.insertNth z x' : Fin (n + 1) → E3)) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = i
    · rw [hj]
      have hfun : (fun z : E3 => (i.insertNth z x' : Fin (n + 1) → E3) i) = id := by
        ext z; simp [Fin.insertNth_apply_same]
      rw [hfun]; exact contDiff_id
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [Fin.insertNth_apply_succAbove] using contDiff_const
  refine ⟨hh.comp hL_cd, ?_⟩
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → E3)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun z hz => ?_
  have hmem := hR (subset_tsupport h hz)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  calc ‖z‖ = ‖(i.insertNth z x' : Fin (n + 1) → E3) i‖ := by simp [Fin.insertNth_apply_same]
    _ ≤ ‖(i.insertNth z x' : Fin (n + 1) → E3)‖ := norm_le_pi_norm (i.insertNth z x' : Fin (n + 1) → E3) i
    _ ≤ R := hmem

/-- Integrability of `‖h x‖²` and `∑_a npd i a h x ^ 2` for `C¹_c` `h`. -/
lemma integrable_norm_sq_and_grad {N : ℕ} {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    Integrable (fun x => ‖h x‖ ^ 2) volume ∧
      ∀ i : Fin N, Integrable (fun x => ∑ a : Fin 3, npd i a h x ^ 2) volume := by
  refine ⟨(hh.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
      subset_tsupport h fun h0 => hx (by simp [h0])), fun i => ?_⟩
  exact (continuous_finsetSum _ fun a _ =>
    ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hf0 : fderiv ℝ h x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
      exact hx (by simp [hf0]))

/-- `N`-electron Fubini Coulomb bound: for any `C¹_c` `h`, `i : Fin N`, `Z ≥ 0`,
`‖h x‖² / ‖x i‖` is integrable and satisfies the sharp bound. -/
lemma piFinSuccAbove_symm_eq {n : ℕ} (i : Fin (n + 1)) (y : E3) (x' : Fin n → E3) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i).symm (y, x') = i.insertNth y x' := by
  ext j; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma n_electron_nucleus_bound {N : ℕ} (i : Fin N) {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) {Z : ℝ} (hZ : 0 ≤ Z) :
    Integrable (fun x : Fin N → E3 => ‖h x‖ ^ 2 / ‖x i‖) volume ∧
      Z * ∫ x : Fin N → E3, ‖h x‖ ^ 2 / ‖x i‖ ≤
        (1 / 2 : ℝ) * (∫ x : Fin N → E3, ∑ a : Fin 3, npd i a h x ^ 2) +
          (Z ^ 2 / 2) * (∫ x : Fin N → E3, ‖h x‖ ^ 2) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    let mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    have ⟨hint_n2, hint_g_all⟩ := integrable_norm_sq_and_grad hh hcs
    have hint_g := hint_g_all i
    have hint_g_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ∑ a : Fin 3, npd i a h (e.symm p) ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_g.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hint_n2_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ‖h (e.symm p)‖ ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_n2.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hslice_bd : ∀ x' : Fin n → E3,
        Integrable (fun y : E3 => ‖h (i.insertNth y x')‖ ^ 2 / ‖y‖) volume ∧
        Z * ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2 / ‖y‖ ≤
          (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
            (Z ^ 2 / 2) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2) := by
      intro x'
      obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
      obtain ⟨hi, hb⟩ := coulomb_energy_lower_and_integrable hcd hcs' hZ
      have heq_pd : ∀ y : E3, ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 =
          ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 := fun y =>
        Finset.sum_congr rfl fun a _ => by simp [pd, npd, fderiv_insertNth i a hh x' y]
      simp_rw [heq_pd] at hb
      exact ⟨hi, hb⟩
    let F : E3 × (Fin n → E3) → ℝ := fun p => ‖h (e.symm p)‖ ^ 2 / ‖p.1‖
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
      (((hh.continuous.comp (by
          have : Continuous (e.symm : E3 × (Fin n → E3) → (Fin (n + 1) → E3)) :=
            continuous_pi fun j => by
              by_cases hj : j = i
              · subst hj; simpa [e, Fin.insertNth_apply_same] using continuous_fst
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
                have hfun : (fun p : E3 × (Fin n → E3) => e.symm p (i.succAbove k)) = fun p => p.2 k := by
                  ext p; simp [e, Fin.insertNth_apply_succAbove]
                rw [hfun]; exact (continuous_apply k).comp continuous_snd
          exact this)).norm.pow 2).measurable.div
        (continuous_norm.comp continuous_fst).measurable).aestronglyMeasurable
    have hF_lint_le : ∀ (c : ℝ), 0 ≤ c →
        ENNReal.ofReal c * ∫⁻ p : E3 × (Fin n → E3), ENNReal.ofReal (F p) ∂(volume.prod volume) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
            (c ^ 2 / 2) * (∫ x, ‖h x‖ ^ 2)) := by
      intro c hc
      rw [MeasureTheory.lintegral_prod_symm _ hF_meas.aemeasurable.ennreal_ofReal,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      · have hslice_c : ∀ x' : Fin n → E3,
            ENNReal.ofReal c * ∫⁻ y : E3, ENNReal.ofReal (F (y, x')) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
                (c ^ 2 / 2) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2)) := by
          intro x'
          obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
          obtain ⟨hi, hb⟩ := coulomb_energy_lower_and_integrable hcd hcs' hc
          have heq_pd : ∀ y : E3, ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 =
              ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 := fun y =>
            Finset.sum_congr rfl fun a _ => by simp [pd, npd, fderiv_insertNth i a hh x' y]
          simp_rw [heq_pd] at hb
          have hFeq : (fun y : E3 => F (y, x')) = fun y => ‖h (i.insertNth y x')‖ ^ 2 / ‖y‖ := by
            ext y; dsimp only [F, e]; rw [piFinSuccAbove_symm_eq i]
          change ENNReal.ofReal c * ∫⁻ y : E3, ENNReal.ofReal ((fun y : E3 => F (y, x')) y) ≤ _
          rw [hFeq, ← ofReal_integral_eq_lintegral_ofReal hi
            (Filter.Eventually.of_forall fun _ => by positivity), ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal hb
        have hstep1 := lintegral_mono (μ := volume) hslice_c
        let Rfun : (Fin n → E3) → ℝ := fun x' =>
          (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
            (c ^ 2 / 2) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2)
        have hR_int : Integrable Rfun volume := by
          have h1 := (hint_g_prod.integral_prod_right).const_mul (1 / 2 : ℝ)
          have h2 := (hint_n2_prod.integral_prod_right).const_mul (c ^ 2 / 2)
          exact (h1.add h2).congr (Filter.Eventually.of_forall fun x' => by
            change (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2) +
              (c ^ 2 / 2) * (∫ y : E3, ‖h (e.symm (y, x'))‖ ^ 2) = Rfun x'
            dsimp only [Rfun, e]; simp only [piFinSuccAbove_symm_eq i])
        have hR_eq : ∫ x', Rfun x' =
            (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
              (c ^ 2 / 2) * (∫ x, ‖h x‖ ^ 2) := by
          dsimp only [Rfun]
          have h1_int : Integrable (fun x' => (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) volume :=
            (hint_g_prod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
              (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
          have h2_int : Integrable (fun x' => (c ^ 2 / 2) * ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2) volume :=
            (hint_n2_prod.integral_prod_right.const_mul (c ^ 2 / 2)).congr
              (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
          rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
          have hA : ∫ x', ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 =
              ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 := by
            have : (fun x' => ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) =
                fun x' => ∫ y, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2 := by
              ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
            rw [this, ← MeasureTheory.integral_prod_symm _ hint_g_prod,
              ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
          have hB : ∫ x', ∫ y, ‖h (i.insertNth y x')‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
            have : (fun x' => ∫ y, ‖h (i.insertNth y x')‖ ^ 2) =
                fun x' => ∫ y, ‖h (e.symm (y, x'))‖ ^ 2 := by
              ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
            rw [this, ← MeasureTheory.integral_prod_symm _ hint_n2_prod,
              ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
              dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
          rw [hA, hB]
        calc ∫⁻ x', ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (F (y, x'))
            ≤ ∫⁻ x', ENNReal.ofReal (Rfun x') := hstep1
          _ = ENNReal.ofReal (∫ x', Rfun x') :=
              (ofReal_integral_eq_lintegral_ofReal hR_int (Filter.Eventually.of_forall fun x' => by
                dsimp only [Rfun]
                have ha : 0 ≤ ∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 :=
                  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hb : 0 ≤ ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2 :=
                  integral_nonneg fun _ => sq_nonneg _
                positivity)).symm
          _ = _ := by rw [hR_eq]
    have hF_fin : ∫⁻ p : E3 × (Fin n → E3), ENNReal.ofReal (F p) ∂(volume.prod volume) < ⊤ := by
      have h1 := hF_lint_le 1 zero_le_one
      simp only [ENNReal.ofReal_one, one_mul] at h1
      exact h1.trans_lt ENNReal.ofReal_lt_top
    have hF_int : Integrable F (volume.prod volume) := by
      refine ⟨hF_meas, ?_⟩
      have : (fun p => ‖F p‖ₑ) = fun p => ENNReal.ofReal (F p) := by
        ext p; exact Real.enorm_eq_ofReal (by dsimp only [F]; positivity)
      rw [hasFiniteIntegral_def, this]; exact hF_fin
    have hint_out : Integrable (fun x : Fin (n + 1) → E3 => ‖h x‖ ^ 2 / ‖x i‖) volume :=
      ((mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int).congr
        (Filter.Eventually.of_forall fun x => by
          dsimp only [F, Function.comp_apply]
          rw [e.symm_apply_apply x]
          simp)
    refine ⟨hint_out, ?_⟩
    have hZle := hF_lint_le Z hZ
    have hFeq_int : ∫ p : E3 × (Fin n → E3), F p ∂(volume.prod volume) =
        ∫ x : Fin (n + 1) → E3, ‖h x‖ ^ 2 / ‖x i‖ := by
      rw [← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp' (g := F)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [F, Function.comp_apply]; rw [e.symm_apply_apply x]; simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall fun _ => by dsimp only [F]; positivity),
      ← ENNReal.ofReal_mul hZ, hFeq_int] at hZle
    have hnn : 0 ≤ (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
        (Z ^ 2 / 2) * (∫ x, ‖h x‖ ^ 2) := by
      have ha : 0 ≤ ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb : 0 ≤ ∫ x, ‖h x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hZle

/-- `N`-electron Fubini electron-electron repulsion bound (`i ≠ j`). -/
lemma n_electron_pair_bound {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {h : (Fin N → E3) → ℂ} (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    Integrable (fun x : Fin N → E3 => ‖h x‖ ^ 2 / dist (x i) (x j)) volume ∧
      ∫ x : Fin N → E3, ‖h x‖ ^ 2 / dist (x i) (x j) ≤
        (1 / 2 : ℝ) * (∫ x : Fin N → E3, ∑ a : Fin 3, npd i a h x ^ 2) +
          (1 / 2 : ℝ) * (∫ x : Fin N → E3, ‖h x‖ ^ 2) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    let mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    have ⟨hint_n2, hint_g_all⟩ := integrable_norm_sq_and_grad hh hcs
    have hint_g := hint_g_all i
    have hint_g_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ∑ a : Fin 3, npd i a h (e.symm p) ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_g.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hint_n2_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ‖h (e.symm p)‖ ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_n2.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have he_cont : Continuous (e.symm : E3 × (Fin n → E3) → (Fin (n + 1) → E3)) :=
      continuous_pi fun k => by
        by_cases hk : k = i
        · subst hk; simpa [e, Fin.insertNth_apply_same] using continuous_fst
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
          have hfun : (fun p : E3 × (Fin n → E3) => e.symm p (i.succAbove m)) = fun p => p.2 m := by
            ext p; simp [e, Fin.insertNth_apply_succAbove]
          rw [hfun]; exact (continuous_apply m).comp continuous_snd
    let F : E3 × (Fin n → E3) → ℝ := fun p => ‖h (e.symm p)‖ ^ 2 / dist p.1 (p.2 j')
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
      ((hh.continuous.comp he_cont).norm.pow 2 |>.measurable.div
        (continuous_fst.dist ((continuous_apply j').comp continuous_snd)).measurable).aestronglyMeasurable
    let Rfun : (Fin n → E3) → ℝ := fun x' =>
      (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) +
        (1 / 2 : ℝ) * (∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2)
    have hslice_c : ∀ x' : Fin n → E3,
        ∫⁻ y : E3, ENNReal.ofReal (F (y, x')) ≤ ENNReal.ofReal (Rfun x') := by
      intro x'
      obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
      obtain ⟨hi, hb⟩ := coulomb_shift_bound hcd hcs' (x' j') zero_le_one
      simp only [one_mul, one_pow] at hb
      have heq_pd : ∀ y : E3, ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 =
          ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 := fun y =>
        Finset.sum_congr rfl fun a _ => by simp [pd, npd, fderiv_insertNth i a hh x' y]
      simp_rw [heq_pd] at hb
      have hFeq : (fun y : E3 => F (y, x')) = fun y => ‖h (i.insertNth y x')‖ ^ 2 / dist y (x' j') := by
        ext y; dsimp only [F, e]; rw [piFinSuccAbove_symm_eq i]
      change ∫⁻ y : E3, ENNReal.ofReal ((fun y : E3 => F (y, x')) y) ≤ ENNReal.ofReal (Rfun x')
      rw [hFeq, ← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal hb
    have hR_int : Integrable Rfun volume :=
      (((hint_g_prod.integral_prod_right).const_mul (1 / 2 : ℝ)).add
        ((hint_n2_prod.integral_prod_right).const_mul (1 / 2 : ℝ))).congr
        (Filter.Eventually.of_forall fun x' => by
          change (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2) +
            (1 / 2 : ℝ) * (∫ y : E3, ‖h (e.symm (y, x'))‖ ^ 2) = Rfun x'
          dsimp only [Rfun, e]; simp only [piFinSuccAbove_symm_eq i])
    have hR_eq : ∫ x', Rfun x' =
        (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
          (1 / 2 : ℝ) * (∫ x, ‖h x‖ ^ 2) := by
      dsimp only [Rfun]
      have h1_int : Integrable (fun x' => (1 / 2 : ℝ) * ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) volume :=
        (hint_g_prod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
      have h2_int : Integrable (fun x' => (1 / 2 : ℝ) * ∫ y, ‖h (i.insertNth y x')‖ ^ 2) volume :=
        (hint_n2_prod.integral_prod_right.const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun x' => by dsimp only [e]; simp only [piFinSuccAbove_symm_eq i])
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
      have hA : ∫ x', ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 =
          ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 := by
        have : (fun x' => ∫ y, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2) =
            fun x' => ∫ y, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2 := by
          ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
        rw [this, ← MeasureTheory.integral_prod_symm _ hint_g_prod,
          ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
      have hB : ∫ x', ∫ y, ‖h (i.insertNth y x')‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
        have : (fun x' => ∫ y, ‖h (i.insertNth y x')‖ ^ 2) =
            fun x' => ∫ y, ‖h (e.symm (y, x'))‖ ^ 2 := by
          ext x'; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
        rw [this, ← MeasureTheory.integral_prod_symm _ hint_n2_prod,
          ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
      rw [hA, hB]
    have hlint_le : ∫⁻ p : E3 × (Fin n → E3), ENNReal.ofReal (F p) ∂(volume.prod volume) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
          (1 / 2 : ℝ) * (∫ x, ‖h x‖ ^ 2)) := by
      rw [MeasureTheory.lintegral_prod_symm _ hF_meas.aemeasurable.ennreal_ofReal]
      calc ∫⁻ x', ∫⁻ y, ENNReal.ofReal (F (y, x'))
          ≤ ∫⁻ x', ENNReal.ofReal (Rfun x') := lintegral_mono hslice_c
        _ = ENNReal.ofReal (∫ x', Rfun x') :=
            (ofReal_integral_eq_lintegral_ofReal hR_int (Filter.Eventually.of_forall fun x' => by
              dsimp only [Rfun]
              have ha : 0 ≤ ∫ y : E3, ∑ a : Fin 3, npd i a h (i.insertNth y x') ^ 2 :=
                integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hb : 0 ≤ ∫ y : E3, ‖h (i.insertNth y x')‖ ^ 2 :=
                integral_nonneg fun _ => sq_nonneg _
              positivity)).symm
        _ = _ := by rw [hR_eq]
    have hF_int : Integrable F (volume.prod volume) := by
      refine ⟨hF_meas, ?_⟩
      have : (fun p => ‖F p‖ₑ) = fun p => ENNReal.ofReal (F p) := by
        ext p; exact Real.enorm_eq_ofReal (by dsimp only [F]; positivity)
      rw [hasFiniteIntegral_def, this]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    have hFeq_x : ∀ x : Fin (n + 1) → E3, F (e x) = ‖h x‖ ^ 2 / dist (x i) (x j) := by
      intro x
      dsimp only [F]
      rw [e.symm_apply_apply x]
      have h1 : (e x).1 = x i := by simp [e]
      have h2 : (e x).2 j' = x j := by simp [e, Fin.removeNth_apply, hj']
      rw [h1, h2]
    have hint_out : Integrable (fun x : Fin (n + 1) → E3 => ‖h x‖ ^ 2 / dist (x i) (x j)) volume :=
      ((mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int).congr
        (Filter.Eventually.of_forall hFeq_x)
    refine ⟨hint_out, ?_⟩
    have hFeq_int : ∫ p : E3 × (Fin n → E3), F p ∂(volume.prod volume) =
        ∫ x : Fin (n + 1) → E3, ‖h x‖ ^ 2 / dist (x i) (x j) := by
      rw [← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp' (g := F)]
      exact integral_congr_ae (Filter.Eventually.of_forall hFeq_x)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall fun _ => by dsimp only [F]; positivity),
      hFeq_int] at hlint_le
    have hnn : 0 ≤ (1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a h x ^ 2) +
        (1 / 2 : ℝ) * (∫ x, ‖h x‖ ^ 2) := by
      have ha : 0 ≤ ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb : 0 ≤ ∫ x, ‖h x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hlint_le

/-- `N`-electron Fubini regularized Hardy inequality. -/
lemma n_electron_reg_hardy {N : ℕ} (i : Fin N) {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Fin N → E3, ‖h x‖ ^ 2 / (‖x i‖ ^ 2 + ε ^ 2) ≤
      4 * ∫ x : Fin N → E3, ∑ a : Fin 3, npd i a h x ^ 2 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    let mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    have ⟨_, hint_g_all⟩ := integrable_norm_sq_and_grad hh hcs
    have hint_g := hint_g_all i
    have hint_lhs : Integrable (fun x : Fin (n + 1) → E3 => ‖h x‖ ^ 2 / (‖x i‖ ^ 2 + ε ^ 2)) volume :=
      ((hh.continuous.norm.pow 2).div
        (((continuous_apply i).norm.pow 2).add continuous_const)
        (fun x => (show 0 < ‖x i‖ ^ 2 + ε ^ 2 by positivity).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx =>
          subset_tsupport h fun h0 => hx (by simp [h0]))
    have hint_l_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ‖h (e.symm p)‖ ^ 2 / (‖p.1‖ ^ 2 + ε ^ 2)) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_lhs.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]; simp))
    have hint_g_prod : Integrable (fun p : E3 × (Fin n → E3) =>
        ∑ a : Fin 3, npd i a h (e.symm p) ^ 2) (volume.prod volume) := by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact (mp.integrable_comp_emb e.measurableEmbedding).mp
        (hint_g.congr (Filter.Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]))
    have hL : ∫ x, ‖h x‖ ^ 2 / (‖x i‖ ^ 2 + ε ^ 2) =
        ∫ x', ∫ y, ‖h (e.symm (y, x'))‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2) := by
      rw [← MeasureTheory.integral_prod_symm _ hint_l_prod,
        ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [Function.comp_apply]; rw [e.symm_apply_apply]; simp)
    have hR : ∫ x, ∑ a : Fin 3, npd i a h x ^ 2 =
        ∫ x', ∫ y, ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2 := by
      rw [← MeasureTheory.integral_prod_symm _ hint_g_prod,
        ← MeasureTheory.Measure.volume_eq_prod, ← mp.integral_comp']
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only [Function.comp_apply]; rw [e.symm_apply_apply])
    rw [hL, hR, ← integral_const_mul]
    refine integral_mono_ae hint_l_prod.integral_prod_right
      (hint_g_prod.integral_prod_right.const_mul 4) (Filter.Eventually.of_forall fun x' => ?_)
    obtain ⟨hcd, hcs'⟩ := slice_cd_cs i hh hcs x'
    have hbd := reg_hardy_bound hcd hcs' hε
    have h1 : (fun y : E3 => ‖h (e.symm (y, x'))‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2)) =
        fun y => ‖h (i.insertNth y x')‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2) := by
      ext y; dsimp only [e]; simp only [piFinSuccAbove_symm_eq i]
    have h2 : (fun y : E3 => ∑ a : Fin 3, npd i a h (e.symm (y, x')) ^ 2) =
        fun y => ∑ a : Fin 3, pd a (fun z => h (i.insertNth z x')) y ^ 2 := by
      ext y; refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [e]; rw [piFinSuccAbove_symm_eq i]
      simp [pd, npd, fderiv_insertNth i a hh x' y]
    dsimp only; rw [h1, h2]
    exact hbd

/-- Integrability of the full `N`-electron Coulomb potential term `coulomb * ‖h‖²`. -/
lemma integrable_coulomb_mul {N : ℕ} (Z : ℕ) {h : (Fin N → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    Integrable (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖h x‖ ^ 2) volume := by
  have heq : (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖h x‖ ^ 2) =
      fun x => (∑ i : Fin N, -((Z : ℝ) * (‖h x‖ ^ 2 / ‖x i‖))) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then ‖h x‖ ^ 2 / dist (x i) (x j) else 0 := by
    ext x
    unfold coulomb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [heq]
  refine (integrable_finsetSum _ fun i _ => ?_).add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
  · exact ((n_electron_nucleus_bound i hh hcs (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg
  · by_cases hij : i < j
    · simp only [hij, if_true]
      exact (n_electron_pair_bound (ne_of_lt hij) hh hcs).1
    · simp [hij]

/-- Uniform kinetic + Coulomb lower bound:
`½ kinetic ψ - N * Z² * normSq ψ ≤ kinetic ψ + potential Z 0 ψ`. -/
lemma energy_lower_bound {N Z : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : ∀ s, ContDiff ℝ 1 (ψ s) ∧ HasCompactSupport (ψ s)) :
    (1 / 2 : ℝ) * kinetic ψ - (N : ℝ) * (Z : ℝ) ^ 2 * normSq ψ ≤
      kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ := by
  suffices hterm : ∀ s : Fin N → Fin 2,
      (1 / 2 : ℝ) * (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) -
        (N : ℝ) * (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2) ≤
      (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
        (∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) by
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    simpa only [kinetic, potential, normSq, npd, eVec] using hsum
  intro s
  obtain ⟨hcd, hcs⟩ := hψ s
  have ⟨hint_n2, hint_g⟩ := integrable_norm_sq_and_grad hcd hcs
  have hnuc : ∀ i : Fin N,
      (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖ ≤
        (1 / 4 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
          (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2) := by
    intro i
    have h2 := (n_electron_nucleus_bound i hcd hcs (show 0 ≤ 2 * (Z : ℝ) by positivity)).2
    have hsq : (2 * (Z : ℝ)) ^ 2 / 2 = 2 * (Z : ℝ) ^ 2 := by ring
    rw [hsq] at h2
    linarith
  have hsum_nuc : ∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖ ≤
      (1 / 4 : ℝ) * (∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
        (N : ℝ) * (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2) := by
    calc ∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖
        ≤ ∑ i : Fin N, ((1 / 4 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
            (Z : ℝ) ^ 2 * (∫ x, ‖ψ s x‖ ^ 2)) := Finset.sum_le_sum fun i _ => hnuc i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hkin_eq : ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_g i]
  have hpot_ge : -(∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) ≤
      ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2 := by
    have heq : (fun x : Fin N → E3 =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) =
        fun x => (∑ i : Fin N, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖))) +
          ∑ i : Fin N, ∑ j : Fin N,
            if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 := by
      ext x; unfold coulomb
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
    have hint_n_sum : Integrable (fun x => ∑ i : Fin N, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖))) volume :=
      integrable_finsetSum _ fun i _ =>
        ((n_electron_nucleus_bound i hcd hcs (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg
    have hint_p_sum : Integrable (fun x => ∑ i : Fin N, ∑ j : Fin N,
        if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
        by_cases hij : i < j
        · simp only [hij, if_true]; exact (n_electron_pair_bound (ne_of_lt hij) hcd hcs).1
        · simp [hij]
    rw [heq, integral_add hint_n_sum hint_p_sum]
    have hrep_nn : 0 ≤ ∫ x, ∑ i : Fin N, ∑ j : Fin N,
        if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs <;> positivity
    have hnuc_eq : ∫ x, ∑ i : Fin N, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖)) =
        -(∑ i : Fin N, (Z : ℝ) * ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) := by
      rw [integral_finsetSum (f := fun i x => -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x i‖))) _ fun i _ =>
        ((n_electron_nucleus_bound i hcd hcs (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [integral_neg, integral_const_mul]
    rw [hnuc_eq]; linarith
  rw [hkin_eq]; linarith

/-- The Rayleigh set for `atomEnergy N Z` is bounded below by `-N * Z²`. -/
lemma atomEnergy_bddBelow (N Z : ℕ) :
    BddBelow {e | ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ} := by
  refine ⟨-((N : ℝ) * (Z : ℝ) ^ 2), ?_⟩
  rintro _ ⟨ψ, hψ, hne, rfl⟩
  have hpos : 0 < normSq ψ := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hne.symm
  have hkin_nn : 0 ≤ kinetic ψ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlb := energy_lower_bound (Z := Z) hψ.1
  rw [le_div_iff₀ hpos]
  linarith

/-- Nonemptiness of the admissible trial set for every `N : ℕ` (Slater determinant of
disjointly supported bumps). -/
lemma exists_admissible (N : ℕ) :
    ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 := by
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_zero, hφ_int⟩ := exists_unit_bump
  let center : Fin N → E3 := fun k => (3 * (k.val : ℝ)) • eVec 0
  let χ : Fin N → E3 → ℂ := fun k y => φ (y - center k)
  have hχ_cd : ∀ k, ContDiff ℝ 1 (χ k) := fun k => hφ_cd.comp (contDiff_id.sub contDiff_const)
  have hχ_cs : ∀ k, HasCompactSupport (χ k) := fun k =>
    hφ_cs.comp_homeomorph (Homeomorph.subRight (center k))
  have hχ_zero : ∀ k y, 1 ≤ ‖y - center k‖ → χ k y = 0 := fun k y h => hφ_zero _ h
  have hdisj : ∀ j k : Fin N, j ≠ k → ∀ y : E3, χ j y = 0 ∨ χ k y = 0 := by
    intro j k hjk y
    by_contra h
    push Not at h
    have h1 : ‖y - center j‖ < 1 := lt_of_not_ge fun hc => h.1 (hχ_zero j y hc)
    have h2 : ‖y - center k‖ < 1 := lt_of_not_ge fun hc => h.2 (hχ_zero k y hc)
    have hd : ‖center k - center j‖ < 2 := by
      have : center k - center j = (y - center j) - (y - center k) := by abel
      rw [this]
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    have hcdist : ‖center k - center j‖ = 3 * |(k.val : ℝ) - (j.val : ℝ)| := by
      dsimp only [center]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, show ‖eVec 0‖ = 1 by simp [eVec], mul_one]
      have : 3 * (k.val : ℝ) - 3 * (j.val : ℝ) = 3 * ((k.val : ℝ) - (j.val : ℝ)) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hne : (k.val : ℝ) ≠ (j.val : ℝ) := by
      intro heq; exact hjk (Fin.ext (by exact_mod_cast heq.symm))
    have hge1 : 1 ≤ |(k.val : ℝ) - (j.val : ℝ)| := by
      have hsub : (k.val : ℤ) ≠ (j.val : ℤ) := by intro heq; exact hjk (Fin.ext (by omega))
      have : (1 : ℤ) ≤ |(k.val : ℤ) - (j.val : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hsub)
      exact_mod_cast this
    linarith
  let ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ := fun _ x =>
    ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, χ i (x (σ i))
  have hψ_adm : Admissible ψ := by
    refine ⟨fun _ => ?_, fun τ s x => ?_⟩
    · refine ⟨ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_prod fun i _ => (hχ_cd i).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) (σ i)).contDiff)), ?_⟩
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin N → E3) (3 * N + 1)) fun x hx => ?_
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hzero : ψ (fun _ => 0) x = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hbig : ∃ j : Fin N, 3 * (N : ℝ) + 1 < ‖x j‖ := by
          by_contra hall; push Not at hall
          have : ‖x‖ ≤ 3 * (N : ℝ) + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
          linarith
        obtain ⟨j, hj⟩ := hbig
        let i := σ.symm j
        have hi : σ i = j := σ.apply_symm_apply j
        have hci : χ i (x (σ i)) = 0 := by
          rw [hi]; apply hχ_zero i (x j)
          have hcn : ‖center i‖ ≤ 3 * (N : ℝ) := by
            dsimp only [center]
            rw [norm_smul, Real.norm_eq_abs, show ‖eVec 0‖ = 1 by simp [eVec], mul_one,
              abs_of_nonneg (by positivity)]
            have : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
            linarith
          have := norm_sub_norm_le (x j) (center i)
          linarith
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hci, mul_zero]
      exact hx hzero
    · dsimp only [ψ]
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ =>
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, χ i (x (σ i))))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      simp only [Equiv.mulLeft, Function.comp_apply]
      calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, χ i (x (τ (σ i)))
          = 1 * (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, χ i (x (τ (σ i)))) := by ring
        _ = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, χ i (x (τ (σ i)))) := by rw [hsq]
        _ = _ := by
          change _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) * ∏ i : Fin N, χ i (x (τ (σ i))))
          rw [map_mul, Units.val_mul, Int.cast_mul]; ring
  have hnorm_eq : ∀ x : Fin N → E3,
      (∑ σ : Equiv.Perm (Fin N), ‖∏ i : Fin N, χ i (x (σ i))‖ ^ 2) = ‖ψ (fun _ => 0) x‖ ^ 2 := by
    intro x
    have horth : ∀ σ τ : Equiv.Perm (Fin N), σ ≠ τ →
        (∏ i, χ i (x (σ i))) = 0 ∨ (∏ i, χ i (x (τ i))) = 0 := by
      intro σ τ hst
      have hex : ∃ i : Fin N, σ i ≠ τ i := by
        by_contra hall; push Not at hall; exact hst (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      set j := τ.symm (σ i)
      have hij : i ≠ j := by
        intro heq; apply hi; have := τ.apply_symm_apply (σ i); rw [show τ.symm (σ i) = j from rfl, ← heq] at this; exact this.symm
      rcases hdisj i j hij (x (σ i)) with h1 | h2
      · left; exact Finset.prod_eq_zero (Finset.mem_univ i) h1
      · right
        have hj : τ j = σ i := τ.apply_symm_apply (σ i)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; exact h2)
    by_cases hex : ∃ σ : Equiv.Perm (Fin N), (∏ i, χ i (x (σ i))) ≠ 0
    · obtain ⟨σ₀, hσ₀⟩ := hex
      have huniq : ∀ σ : Equiv.Perm (Fin N), σ ≠ σ₀ → (∏ i, χ i (x (σ i))) = 0 :=
        fun σ hne => (horth σ σ₀ hne).resolve_right hσ₀
      rw [Finset.sum_eq_single σ₀ (fun σ _ hne => by simp [huniq σ hne]) (fun h => absurd (Finset.mem_univ _) h)]
      dsimp only [ψ]
      rw [Finset.sum_eq_single σ₀ (fun σ _ hne => by simp [huniq σ hne]) (fun h => absurd (Finset.mem_univ _) h)]
      have hsign : ‖((Equiv.Perm.sign σ₀ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
      rw [norm_mul, hsign, one_mul]
    · push Not at hex
      have : ψ (fun _ => 0) x = 0 := Finset.sum_eq_zero fun σ _ => by simp [hex σ]
      simp [hex, this]
  have hprod_int : ∀ σ : Equiv.Perm (Fin N),
      ∫ x : Fin N → E3, ‖∏ i : Fin N, χ i (x (σ i))‖ ^ 2 = 1 := by
    intro σ
    have h1 : (fun x : Fin N → E3 => ‖∏ i : Fin N, χ i (x (σ i))‖ ^ 2) =
        fun x => ∏ i : Fin N, ‖χ i (x (σ i))‖ ^ 2 := by
      ext x; rw [norm_prod, Finset.prod_pow]
    rw [h1]
    have hreind : ∫ x : Fin N → E3, ∏ i : Fin N, ‖χ i (x (σ i))‖ ^ 2 =
        ∫ x : Fin N → E3, ∏ i : Fin N, ‖χ i (x i)‖ ^ 2 := by
      have hmp' := MeasureTheory.volume_preserving_arrowCongr' σ.symm
        (MeasurableEquiv.refl E3) (MeasurePreserving.id _)
      rw [← hmp'.integral_comp' (g := fun x : Fin N → E3 => ∏ i : Fin N, ‖χ i (x i)‖ ^ 2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
    rw [hreind, MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun i y => ‖χ i y‖ ^ 2)]
    refine Finset.prod_eq_one fun i _ => ?_
    let et : E3 ≃ᵐ E3 := MeasurableEquiv.subRight (center i)
    have hmpt : MeasurePreserving et volume volume :=
      MeasureTheory.measurePreserving_sub_right (volume : Measure E3) (center i)
    change ∫ x : E3, ‖φ (et x)‖ ^ 2 = 1
    rw [hmpt.integral_comp' (g := fun y => ‖φ y‖ ^ 2)]
    exact hφ_int
  have hnorm_pos : 0 < normSq ψ := by
    have h1 : ∫ x, ‖ψ (fun _ => 0) x‖ ^ 2 = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
      simp_rw [← hnorm_eq]
      rw [integral_finsetSum (f := fun (σ : Equiv.Perm (Fin N)) (x : Fin N → E3) => ‖∏ i : Fin N, χ i (x (σ i))‖ ^ 2) _ fun σ _ =>
        ((contDiff_prod fun i _ => (hχ_cd i).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) (σ i)).contDiff)).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall (0 : Fin N → E3) (3 * N + 1)) fun x hx => by
              by_contra hnot
              rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
              have hbig : ∃ j : Fin N, 3 * (N : ℝ) + 1 < ‖x j‖ := by
                by_contra hall; push Not at hall
                exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hall) (not_le_of_gt hnot)
              obtain ⟨j, hj⟩ := hbig
              let i := σ.symm j
              have hci : χ i (x (σ i)) = 0 := by
                rw [σ.apply_symm_apply j]; apply hχ_zero
                have hcn : ‖center i‖ ≤ 3 * (N : ℝ) := by
                  dsimp only [center]
                  rw [norm_smul, Real.norm_eq_abs, show ‖eVec 0‖ = 1 by simp [eVec], mul_one,
                    abs_of_nonneg (by positivity)]
                  linarith [show (i.val : ℝ) ≤ N by exact_mod_cast i.isLt.le]
                linarith [norm_sub_norm_le (x j) (center i)]
              exact hx (by
                dsimp only [Pi.pow_apply, Function.comp_apply, ContinuousLinearMap.proj_apply]
                rw [Finset.prod_eq_zero (Finset.mem_univ i) hci]; simp))]
      simp_rw [hprod_int]; simp
    have hcard_pos : 0 < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hle : ∫ x, ‖ψ (fun _ => 0) x‖ ^ 2 ≤ normSq ψ :=
      Finset.single_le_sum (f := fun s => ∫ x, ‖ψ s x‖ ^ 2)
        (fun s _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ (fun _ => (0 : Fin 2)))
    linarith
  exact ⟨ψ, hψ_adm, hnorm_pos.ne'⟩

/-- `atomEnergy 0 Z = 0`. -/
lemma atomEnergy_zero (Z : ℕ) : atomEnergy 0 Z = 0 := by
  unfold atomEnergy groundEnergy
  have hS : {e | ∃ ψ : (Fin 0 → Fin 2) → (Fin 0 → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ} = {0} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ψ, _, _, rfl⟩
      have hk : kinetic ψ = 0 := by unfold kinetic; simp
      have hp : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ = 0 := by
        unfold potential coulomb; simp
      rw [hk, hp]; simp
    · rintro rfl
      obtain ⟨ψ, hψ, hne⟩ := exists_admissible 0
      refine ⟨ψ, hψ, hne, ?_⟩
      have hk : kinetic ψ = 0 := by unfold kinetic; simp
      have hp : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ = 0 := by
        unfold potential coulomb; simp
      rw [hk, hp]; simp
  rw [hS, csInf_singleton]

/-- `atomEnergy 1 Z ≤ 0`. -/
lemma atomEnergy_one_le_zero (Z : ℕ) : atomEnergy 1 Z ≤ 0 := by
  obtain ⟨φ, hφ_cd, hφ_cs, _, hφ_int⟩ := exists_unit_bump
  have hK_nn : 0 ≤ ∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2 :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set K := ∫ x : E3, ∑ a : Fin 3, pd a φ x ^ 2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let lam : ℝ := min 1 (ε / (K + 1))
  have hlam : 0 < lam := lt_min zero_lt_one (div_pos hε (by positivity))
  have hlam_sq : lam ^ 2 * K ≤ ε := by
    have h1 : lam ≤ 1 := min_le_left _ _
    have h2 : lam ≤ ε / (K + 1) := min_le_right _ _
    have h3 : lam ^ 2 ≤ lam := by nlinarith
    calc lam ^ 2 * K ≤ lam * K := mul_le_mul_of_nonneg_right h3 hK_nn
      _ ≤ (ε / (K + 1)) * K := mul_le_mul_of_nonneg_right h2 hK_nn
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  let ψ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ := fun _ x => φ (lam • x 0)
  have hψ_adm : Admissible ψ := by
    refine ⟨fun _ => ⟨hφ_cd.comp ((contDiff_const (c := lam)).smul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0).contDiff (n := 1))), ?_⟩, fun σ s x => ?_⟩
    · let hhe : Homeomorph (Fin 1 → E3) E3 := Homeomorph.funUnique (Fin 1) E3
      let hsc : Homeomorph E3 E3 :=
        { toFun := fun y => lam • y
          invFun := fun y => lam⁻¹ • y
          left_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
          right_inv := fun y => by simp [smul_smul, mul_inv_cancel₀ hlam.ne']
          continuous_toFun := (continuous_id : Continuous fun y : E3 => y).const_smul lam
          continuous_invFun := (continuous_id : Continuous fun y : E3 => y).const_smul lam⁻¹ }
      have heq : (fun x : Fin 1 → E3 => φ (lam • x 0)) = φ ∘ ⇑(hhe.trans hsc) := by
        ext x; simp [hhe, hsc, Homeomorph.funUnique, Equiv.funUnique]
      dsimp only [ψ]; rw [heq]; exact hφ_cs.comp_homeomorph (hhe.trans hsc)
    · have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ; simp [ψ]
  let e1 : (Fin 1 → E3) ≃ᵐ E3 := MeasurableEquiv.funUnique (Fin 1) E3
  have hmp1 : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) E3
  have hsc_int : ∀ g : E3 → ℝ, ∫ y : E3, g (lam • y) = (lam ^ 3)⁻¹ * ∫ y : E3, g y := by
    intro g
    have hdet : |(lam ^ Module.finrank ℝ E3)⁻¹| = (lam ^ 3)⁻¹ := by
      rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
    have := Measure.integral_comp_smul volume g lam
    rw [hdet, smul_eq_mul] at this
    exact this
  have hns : normSq ψ = 2 * (lam ^ 3)⁻¹ := by
    unfold normSq
    have hsingle : ∀ s : Fin 1 → Fin 2, ∫ x : Fin 1 → E3, ‖ψ s x‖ ^ 2 = (lam ^ 3)⁻¹ := by
      intro s
      change ∫ x : Fin 1 → E3, ‖φ (lam • e1 x)‖ ^ 2 = (lam ^ 3)⁻¹
      rw [hmp1.integral_comp' (g := fun y => ‖φ (lam • y)‖ ^ 2)]
      rw [hsc_int (fun y => ‖φ y‖ ^ 2), hφ_int, mul_one]
    simp [hsingle]
  have hns_pos : 0 < normSq ψ := by rw [hns]; positivity
  have hkin : kinetic ψ = (lam ^ 3)⁻¹ * lam ^ 2 * K := by
    unfold kinetic
    have hsingle : ∀ s : Fin 1 → Fin 2,
        ∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (eVec a))‖ ^ 2 = (1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * K := by
      intro s
      have hfd : ∀ (x : Fin 1 → E3) (a : Fin 3),
          ‖fderiv ℝ (ψ s) x (Pi.single 0 (eVec a))‖ ^ 2 = lam ^ 2 * pd a φ (lam • x 0) ^ 2 := by
        intro x a
        have hlin : HasFDerivAt (fun x' : Fin 1 → E3 => lam • x' 0)
            (lam • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0) x :=
          (hasFDerivAt_apply 0 x).const_smul lam
        have hcomp := (hφ_cd.differentiable one_ne_zero (lam • x 0)).hasFDerivAt.comp x hlin
        have hval := congrArg (fun T => T (Pi.single 0 (eVec a))) hcomp.fderiv
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.proj_apply, Pi.single_eq_same] at hval
        change ‖(fderiv ℝ (φ ∘ fun x' : Fin 1 → E3 => lam • x' 0) x) (Pi.single 0 (eVec a))‖ ^ 2 = _
        rw [hval, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]; rfl
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have heq : (fun x : Fin 1 → E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single 0 (eVec a))‖ ^ 2) =
          fun x => (1 / 2 : ℝ) * lam ^ 2 * ∑ a : Fin 3, pd a φ (lam • x 0) ^ 2 := by
        ext x; simp_rw [hfd x]; rw [← Finset.mul_sum]; ring
      rw [heq, integral_const_mul]
      change (1 / 2 : ℝ) * lam ^ 2 * ∫ x : Fin 1 → E3, ∑ a : Fin 3, pd a φ (lam • e1 x) ^ 2 = _
      rw [hmp1.integral_comp' (g := fun y => ∑ a : Fin 3, pd a φ (lam • y) ^ 2),
        hsc_int (fun y => ∑ a : Fin 3, pd a φ y ^ 2)]
      dsimp only [K]; ring
    change ∑ s : Fin 1 → Fin 2, ∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
      ‖fderiv ℝ (ψ s) x (Pi.single i (eVec a))‖ ^ 2 = _
    simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul]
    push_cast; ring
  have hpot : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ ≤ 0 := by
    unfold potential
    refine Finset.sum_nonpos fun s _ => integral_nonpos fun x => ?_
    unfold coulomb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lt_self_iff_false,
      if_false, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hmem : (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ ∈
      {e | ∃ ψ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
        e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ} :=
    ⟨ψ, hψ_adm, hns_pos.ne', rfl⟩
  have hle := csInf_le (atomEnergy_bddBelow 1 Z) hmem
  calc atomEnergy 1 Z
      ≤ (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ := hle
    _ ≤ kinetic ψ / normSq ψ := div_le_div_of_nonneg_right (by linarith) hns_pos.le
    _ = lam ^ 2 * K / 2 := by rw [hkin, hns]; field_simp [hlam.ne']
    _ ≤ ε := by linarith

/-- Helper: sign of `Fin.cycleRange k` is `(-1)^k.val`. -/
lemma sign_cycleRange {n : ℕ} (k : Fin (n + 1)) :
    (Equiv.Perm.sign (Fin.cycleRange k) : ℤ) = (-1 : ℤ) ^ k.val := by
  exact congrArg Units.val (Fin.sign_cycleRange k)

/-- Helper: embedding a permutation of `Fin n` on the complement of `0` in `Fin (n+1)`. -/
def embedZero {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

lemma sign_embedZero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (embedZero τ) = Equiv.Perm.sign τ := by
  simp [embedZero, Equiv.Perm.decomposeFin.symm_sign]

set_option maxHeartbeats 800000 in
/-- Part 1: Monotonicity `atomEnergy (n + 1) Z ≤ atomEnergy n Z`. -/
lemma atomEnergy_succ_le (Z n : ℕ) : atomEnergy (n + 1) Z ≤ atomEnergy n Z := by
  cases n with
  | zero => rw [atomEnergy_zero]; exact atomEnergy_one_le_zero Z
  | succ m =>
    obtain ⟨φ, hφ_cd, hφ_cs, hφ_zero, hφ_int⟩ := exists_unit_bump
    set Kφ := ∫ y : E3, ∑ a : Fin 3, pd a φ y ^ 2
    have hKφ_nn : 0 ≤ Kφ := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ := exists_admissible (m + 1)
    have hne : {e | ∃ ψ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
        e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ}.Nonempty :=
      ⟨_, ψ₀, hψ₀, hψ₀_ne, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨ψ, hψ_adm, hψ_ne, rfl⟩
    have hψ_pos : 0 < normSq ψ := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hψ_ne.symm
    -- Uniform support radius `M` across all spins `s : Fin (m+1) → Fin 2`
    have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ M := by
      have hMs : ∀ s : Fin (m + 1) → Fin 2, ∃ r : ℝ, 0 ≤ r ∧
          ∀ x ∈ tsupport (ψ s), ‖x‖ ≤ r := by
        intro s
        obtain ⟨r, hr⟩ := (hψ_adm.1 s).2.isCompact.isBounded.subset_closedBall 0
        refine ⟨max r 0, le_max_right _ _, fun x hx => ?_⟩
        have hm := hr hx
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left _ _)
      choose rs hrs_nn hrs_bd using hMs
      refine ⟨∑ s, rs s, Finset.sum_nonneg fun s _ => hrs_nn s, fun s x hx i => ?_⟩
      calc ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        _ ≤ rs s := hrs_bd s x (subset_tsupport (ψ s) hx)
        _ ≤ ∑ s', rs s' := Finset.single_le_sum (fun s' _ => hrs_nn s') (Finset.mem_univ s)
    obtain ⟨M, hM_nn, hM_bd⟩ := hM_ex
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let lam : ℝ := min 1 (ε / (Kφ + (m + 1 : ℕ) + 1))
    have hlam : 0 < lam := lt_min zero_lt_one (div_pos hε (by positivity))
    have herr : lam ^ 2 * Kφ + ((m + 1 : ℕ) : ℝ) * lam ≤ ε := by
      have h1 : lam ≤ 1 := min_le_left _ _
      have h2 : lam ≤ ε / (Kφ + (m + 1 : ℕ) + 1) := min_le_right _ _
      have h3 : lam ^ 2 ≤ lam := by nlinarith
      calc lam ^ 2 * Kφ + ((m + 1 : ℕ) : ℝ) * lam
          ≤ lam * Kφ + ((m + 1 : ℕ) : ℝ) * lam := by linarith [mul_le_mul_of_nonneg_right h3 hKφ_nn]
        _ = lam * (Kφ + (m + 1 : ℕ)) := by ring
        _ ≤ (ε / (Kφ + (m + 1 : ℕ) + 1)) * (Kφ + (m + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    let R : ℝ := M + 2 / lam + 2
    let φR : E3 → ℂ := fun y => φ (lam • (y - R • eVec 0))
    have hφR_cd : ContDiff ℝ 1 φR := hφ_cd.comp ((contDiff_const (c := lam)).smul ((contDiff_id (𝕜 := ℝ) (E := E3)).sub (contDiff_const (c := R • eVec 0))))
    let hφR_sc_homeo : Homeomorph E3 E3 :=
      { toFun := fun y => lam • (y - R • eVec 0)
        invFun := fun y => lam⁻¹ • y + R • eVec 0
        left_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
        right_inv := fun y => by simp [smul_smul, mul_inv_cancel₀ hlam.ne']
        continuous_toFun := ((continuous_id : Continuous fun y : E3 => y).sub continuous_const).const_smul lam
        continuous_invFun := ((continuous_id : Continuous fun y : E3 => y).const_smul lam⁻¹).add continuous_const }
    have hφR_cs : HasCompactSupport φR := hφ_cs.comp_homeomorph hφR_sc_homeo
    have hφR_zero : ∀ y : E3, ‖y‖ ≤ M + 1 / lam + 1 → φR y = 0 := by
      intro y hy
      apply hφ_zero
      have hRn : ‖R • eVec 0‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp only [R]; positivity),
          show ‖eVec 0‖ = 1 by simp [eVec], mul_one]
      have hsub : 1 / lam + 1 ≤ ‖y - R • eVec 0‖ := by
        have := norm_sub_norm_le (R • eVec 0) y
        rw [norm_sub_rev, hRn] at this
        dsimp only [R] at this
        have hlam_inv : 0 < 1 / lam := by positivity
        have h2 : 2 / lam = 2 * (1 / lam) := by ring
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      have : lam * (1 / lam + 1) = 1 + lam := by field_simp [hlam.ne']
      nlinarith
    have hφR_int : ∫ y : E3, ‖φR y‖ ^ 2 = (lam ^ 3)⁻¹ := by
      let eR : E3 ≃ᵐ E3 := MeasurableEquiv.subRight (R • eVec 0)
      have hmp : MeasurePreserving eR volume volume :=
        MeasureTheory.measurePreserving_sub_right (volume : Measure E3) (R • eVec 0)
      change ∫ y : E3, ‖φ (lam • eR y)‖ ^ 2 = (lam ^ 3)⁻¹
      rw [hmp.integral_comp' (g := fun y => ‖φ (lam • y)‖ ^ 2)]
      have hsc := Measure.integral_comp_smul volume (fun y => ‖φ y‖ ^ 2) lam
      rw [show |(lam ^ Module.finrank ℝ E3)⁻¹| = (lam ^ 3)⁻¹ by
        rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)], smul_eq_mul, hφ_int, mul_one] at hsc
      exact hsc
    have hφR_kin : ∫ y : E3, ∑ a : Fin 3, pd a φR y ^ 2 = (lam ^ 3)⁻¹ * lam ^ 2 * Kφ := by
      have hfd : ∀ (y : E3) (a : Fin 3), pd a φR y ^ 2 = lam ^ 2 * pd a φ (lam • (y - R • eVec 0)) ^ 2 := by
        intro y a
        have hlin : HasFDerivAt (fun z : E3 => lam • (z - R • eVec 0))
            (lam • ContinuousLinearMap.id ℝ E3) y :=
          ((hasFDerivAt_id y).sub_const (R • eVec 0)).const_smul lam
        have hcomp := (hφ_cd.differentiable one_ne_zero _).hasFDerivAt.comp y hlin
        have hval := congrArg (fun T => T (eVec a)) hcomp.fderiv
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul] at hval
        change ‖(fderiv ℝ (φ ∘ fun z => lam • (z - R • eVec 0)) y) (eVec a)‖ ^ 2 = _
        rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]; rfl
      simp_rw [hfd]
      have heq : (fun y : E3 => ∑ a : Fin 3, lam ^ 2 * pd a φ (lam • (y - R • eVec 0)) ^ 2) =
          fun y => lam ^ 2 * ∑ a : Fin 3, pd a φ (lam • (y - R • eVec 0)) ^ 2 := by
        ext y; rw [← Finset.mul_sum]
      rw [heq, integral_const_mul]
      let eR : E3 ≃ᵐ E3 := MeasurableEquiv.subRight (R • eVec 0)
      have hmp : MeasurePreserving eR volume volume :=
        MeasureTheory.measurePreserving_sub_right (volume : Measure E3) (R • eVec 0)
      change lam ^ 2 * ∫ y : E3, ∑ a : Fin 3, pd a φ (lam • eR y) ^ 2 = _
      rw [hmp.integral_comp' (g := fun y => ∑ a : Fin 3, pd a φ (lam • y) ^ 2)]
      have hsc := Measure.integral_comp_smul volume (fun y => ∑ a : Fin 3, pd a φ y ^ 2) lam
      rw [show |(lam ^ Module.finrank ℝ E3)⁻¹| = (lam ^ 3)⁻¹ by
        rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)], smul_eq_mul] at hsc
      rw [hsc]; dsimp only [Kφ]; ring
    -- Define the `(m+2)`-electron antisymmetrized product trial function
    let T : Fin (m + 2) → (Fin (m + 2) → Fin 2) → (Fin (m + 2) → E3) → ℂ := fun k s x =>
      ((-1 : ℤ) ^ k.val : ℂ) *
        (if s k = 0 then ψ (s ∘ k.succAbove) (x ∘ k.succAbove) * φR (x k) else 0)
    let Ψ : (Fin (m + 2) → Fin 2) → (Fin (m + 2) → E3) → ℂ := fun s x => ∑ k, T k s x
    -- Check `T k s` is `C¹_c`
    have hT_cd : ∀ k s, ContDiff ℝ 1 (T k s) := by
      intro k s
      by_cases hs : s k = 0
      · have hproj_cd : ContDiff ℝ 1 (fun x : Fin (m + 2) → E3 => x ∘ k.succAbove) :=
          contDiff_pi.mpr fun i => contDiff_apply ℝ E3 (k.succAbove i)
        simpa [T, hs] using contDiff_const.mul
          (((hψ_adm.1 (s ∘ k.succAbove)).1.comp hproj_cd).mul (hφR_cd.comp (contDiff_apply ℝ E3 k)))
      · simpa [T, hs] using contDiff_const
    have hT_cs : ∀ k s, HasCompactSupport (T k s) := by
      intro k s
      obtain ⟨rφ, hrφ⟩ := hφR_cs.isCompact.isBounded.subset_closedBall (0 : E3)
      let B := max M (max rφ 0)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin (m + 2) → E3) B) fun x hx => ?_
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hbig : ∃ j : Fin (m + 2), B < ‖x j‖ := by
        by_contra hall; push Not at hall
        exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hall) (not_le_of_gt hnot)
      obtain ⟨j, hj⟩ := hbig
      apply hx
      dsimp only [T]
      by_cases hs : s k = 0
      · simp only [hs, if_true]
        by_cases hjk : j = k
        · subst hjk
          have h0 : φR (x j) = 0 := by
            by_contra hne
            have hm := hrφ (subset_tsupport φR hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hm
            linarith [le_max_left rφ 0, le_max_right M (max rφ 0)]
          simp [h0]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
          have h0 : ψ (s ∘ k.succAbove) (x ∘ k.succAbove) = 0 := by
            by_contra hne
            exact absurd (hM_bd _ _ hne i) (not_le_of_gt (lt_of_le_of_lt (le_max_left M (max rφ 0)) hj))
          simp [h0]
      · simp [hs]
    -- Check `Ψ` is antisymmetric
    have hΨ_anti : ∀ (σ : Equiv.Perm (Fin (m + 2))) s x,
        Ψ (s ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * Ψ s x := by
      intro σ s x
      dsimp only [Ψ]
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp σ.symm (fun k => T k (s ∘ σ) (x ∘ σ))).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      set k := σ.symm j
      have hsk : σ k = j := σ.apply_symm_apply j
      -- Construct `τ : Equiv.Perm (Fin (m + 1))` with `σ ∘ k.succAbove = j.succAbove ∘ τ`
      let ρ : Equiv.Perm (Fin (m + 2)) :=
        Fin.cycleRange j * σ * (Fin.cycleRange k).symm
      have hρ0 : ρ 0 = 0 := by
        change Fin.cycleRange j (σ ((Fin.cycleRange k).symm 0)) = 0
        rw [Fin.cycleRange_symm_zero, hsk, Fin.cycleRange_self]
      let τ : Equiv.Perm (Fin (m + 1)) := (Equiv.Perm.decomposeFin ρ).2
      have hρ_eq : ρ = embedZero τ := by
        dsimp only [embedZero, τ]
        have hsymm := Equiv.Perm.decomposeFin.symm_apply_apply ρ
        have h1 : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
          have h0 := congrArg (fun f => f 0) hsymm
          rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
          exact h0.trans hρ0
        have hp : Equiv.Perm.decomposeFin ρ = (0, (Equiv.Perm.decomposeFin ρ).2) :=
          Prod.ext h1 rfl
        rw [hp] at hsymm
        exact hsymm.symm
      have hcomp : ∀ i : Fin (m + 1), σ (k.succAbove i) = j.succAbove (τ i) := by
        intro i
        have h1 : ρ i.succ = (τ i).succ := by
          rw [hρ_eq]; simp [embedZero, Equiv.Perm.decomposeFin_symm_apply_succ]
        have h4 := congrArg (Fin.cycleRange j).symm h1
        rw [Fin.cycleRange_symm_succ] at h4
        change (Fin.cycleRange j).symm (Fin.cycleRange j (σ ((Fin.cycleRange k).symm i.succ))) = j.succAbove (τ i) at h4
        rw [Equiv.symm_apply_apply, Fin.cycleRange_symm_succ] at h4
        exact h4
      have hsign_eq : (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ j.val =
          (-1 : ℤ) ^ k.val * (Equiv.Perm.sign τ : ℤ) := by
        have h1 : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by rw [hρ_eq, sign_embedZero]
        have h2 : Equiv.Perm.sign ρ =
            Equiv.Perm.sign (Fin.cycleRange j) * Equiv.Perm.sign σ * Equiv.Perm.sign (Fin.cycleRange k) := by
          change Equiv.Perm.sign (Fin.cycleRange j * σ * (Fin.cycleRange k)⁻¹) = _
          rw [map_mul, map_mul, Equiv.Perm.sign_inv]
        have h3 := congrArg Units.val (h2.symm.trans h1)
        simp only [Units.val_mul, sign_cycleRange] at h3
        have hk2 : ((-1 : ℤ) ^ k.val) * ((-1 : ℤ) ^ k.val) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ j.val
            = (((-1 : ℤ) ^ j.val * (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ k.val)) * (-1 : ℤ) ^ k.val := by
                linear_combination (-1 : ℤ) ^ j.val * (Equiv.Perm.sign σ : ℤ) * (-hk2)
          _ = (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ k.val := by rw [h3]
          _ = (-1 : ℤ) ^ k.val * (Equiv.Perm.sign τ : ℤ) := by ring
      dsimp only [T]
      simp only [Function.comp_apply, hsk]
      by_cases hs : s j = 0
      · simp only [hs, if_true]
        have hsc : (s ∘ σ) ∘ k.succAbove = (s ∘ j.succAbove) ∘ τ := funext fun i => by
          simp [Function.comp_apply, hcomp i]
        have hxc : (x ∘ σ) ∘ k.succAbove = (x ∘ j.succAbove) ∘ τ := funext fun i => by
          simp [Function.comp_apply, hcomp i]
        rw [hsc, hxc, hψ_adm.2 τ]
        have hsC : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((-1 : ℤ) ^ j.val : ℂ) =
            ((-1 : ℤ) ^ k.val : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
          exact_mod_cast hsign_eq
        linear_combination (ψ (s ∘ j.succAbove) (x ∘ j.succAbove) * φR (x j)) * (-hsC)
      · simp [hs]
    have hΨ_adm : Admissible Ψ :=
      ⟨fun s => ⟨ContDiff.sum fun k _ => hT_cd k s,
        by
          have hfin : ∀ k : Fin (m + 2), ∃ r : ℝ, tsupport (T k s) ⊆ Metric.closedBall 0 r :=
            fun k => (hT_cs k s).isCompact.isBounded.subset_closedBall 0
          choose rs hrs using hfin
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall 0 (∑ k, max (rs k) 0)) fun x hx => ?_
          have hex : ∃ k, T k s x ≠ 0 := by
            by_contra hall; push Not at hall; exact hx (Finset.sum_eq_zero fun k _ => hall k)
          obtain ⟨k, hk⟩ := hex
          have hm := hrs k (subset_tsupport (T k s) hk)
          rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
          exact hm.trans ((le_max_left _ _).trans
            (Finset.single_le_sum (fun j _ => le_max_right (rs j) 0) (Finset.mem_univ k)))⟩,
      hΨ_anti⟩
    -- Pairwise disjoint supports: `T k s = 0` on the open set `{x | ‖x k‖ < M + 1/lam + 1}`
    have hT_ev_zero_of_ne : ∀ (k : Fin (m + 2)) s x,
        (∃ l : Fin (m + 2), l ≠ k ∧ M + 1 / lam < ‖x l‖) ∨ ‖x k‖ < M + 1 / lam + 1 →
        T k s =ᶠ[nhds x] 0 := by
      intro k s x hor
      rcases hor with ⟨l, hlk, hl⟩ | hk
      · have hopen_l : IsOpen {y : Fin (m + 2) → E3 | M + 1 / lam < ‖y l‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_apply l))
        filter_upwards [hopen_l.mem_nhds hl] with y hy
        dsimp only [T, Pi.zero_apply]
        by_cases hs : s k = 0
        · simp only [hs, if_true]
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlk
          have h0 : ψ (s ∘ k.succAbove) (y ∘ k.succAbove) = 0 := by
            by_contra hne
            have hlt_y : M + 1 / lam < ‖y (k.succAbove i)‖ := hy
            have hbd_i : ‖y (k.succAbove i)‖ ≤ M := hM_bd _ _ hne i
            have hpos_i : 0 < 1 / lam := by positivity
            linarith
          simp [h0]
        · simp [hs]
      · have hopen_k : IsOpen {y : Fin (m + 2) → E3 | ‖y k‖ < M + 1 / lam + 1} :=
          isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const
        filter_upwards [hopen_k.mem_nhds hk] with y hy
        dsimp only [T, Pi.zero_apply]
        by_cases hs : s k = 0
        · simp only [hs, if_true, hφR_zero (y k) hy.le, mul_zero]
        · simp [hs]
    have hT_disj : ∀ s x k l, k ≠ l →
        (T k s x = 0 ∧ fderiv ℝ (T k s) x = 0) ∨ (T l s x = 0 ∧ fderiv ℝ (T l s) x = 0) := by
      intro s x k l hkl
      by_cases h1 : M + 1 / lam < ‖x k‖
      · right
        have hev := hT_ev_zero_of_ne l s x (Or.inl ⟨k, hkl, h1⟩)
        exact ⟨hev.eq_of_nhds, hev.fderiv_eq.trans (by simp)⟩
      · left
        have hev := hT_ev_zero_of_ne k s x (Or.inr (by linarith))
        exact ⟨hev.eq_of_nhds, hev.fderiv_eq.trans (by simp)⟩
    have hΨ_ns_pt : ∀ s x, ‖Ψ s x‖ ^ 2 = ∑ k, ‖T k s x‖ ^ 2 := by
      intro s x
      by_cases hex : ∃ k, T k s x ≠ 0
      · obtain ⟨k, hk⟩ := hex
        have huniq : ∀ l, l ≠ k → T l s x = 0 := fun l hlk => ((hT_disj s x k l hlk.symm).resolve_left (fun h => hk h.1)).1
        rw [show Ψ s x = T k s x from Finset.sum_eq_single k (fun l _ h => huniq l h) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single k (fun l _ h => by simp [huniq l h]) (fun h => absurd (Finset.mem_univ _) h)]
      · push Not at hex; simp [Ψ, hex]
    have hΨ_fd_pt : ∀ s x v, ‖fderiv ℝ (Ψ s) x v‖ ^ 2 = ∑ k, ‖fderiv ℝ (T k s) x v‖ ^ 2 := by
      intro s x v
      have hfsum : fderiv ℝ (Ψ s) x = ∑ k, fderiv ℝ (T k s) x :=
        fderiv_fun_sum fun k _ => (hT_cd k s).differentiable one_ne_zero x
      rw [hfsum, sum_apply]
      by_cases hex : ∃ k, fderiv ℝ (T k s) x ≠ 0
      · obtain ⟨k, hk⟩ := hex
        have huniq : ∀ l, l ≠ k → fderiv ℝ (T l s) x = 0 :=
          fun l hlk => ((hT_disj s x k l hlk.symm).resolve_left (fun h => hk h.2)).2
        rw [Finset.sum_eq_single k (fun l _ h => by simp [huniq l h]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single k (fun l _ h => by simp [huniq l h]) (fun h => absurd (Finset.mem_univ _) h)]
      · push Not at hex; simp [hex]
    -- Compute normSq, kinetic, potential of each `T k` via Fubini
    have hTk_norm : ∀ k, ∑ s, ∫ x, ‖T k s x‖ ^ 2 = normSq ψ * (lam ^ 3)⁻¹ := by
      intro k
      let es := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Fin 2) k
      let ex := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => E3) k
      let mpx := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => E3) k
      rw [← Equiv.sum_comp es.symm.toEquiv]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      have h1 : ∀ s' : Fin (m + 1) → Fin 2, ∫ x, ‖T k (es.symm (1, s')) x‖ ^ 2 = 0 := by
        intro s'
        have : ∀ x, T k (es.symm (1, s')) x = 0 := fun x => by simp [T, es]
        simp [this]
      simp only [show ∀ p, es.symm.toEquiv p = es.symm p from fun _ => rfl]
      simp_rw [h1, Finset.sum_const_zero, add_zero]
      have h0 : ∀ s' : Fin (m + 1) → Fin 2,
          ∫ x, ‖T k (es.symm (0, s')) x‖ ^ 2 = (∫ x', ‖ψ s' x'‖ ^ 2) * (lam ^ 3)⁻¹ := by
        intro s'
        have hTeq : ∀ x, ‖T k (es.symm (0, s')) x‖ ^ 2 =
            ‖φR (x k)‖ ^ 2 * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 := by
          intro x
          have hsign : ‖((-1 : ℤ) ^ k.val : ℂ)‖ = 1 := by simp
          have hsk0 : es.symm (0, s') k = 0 := by simp [es]
          have hsrest : es.symm (0, s') ∘ k.succAbove = s' := funext fun i => by simp [es]
          simp [T, hsk0, hsrest, mul_pow, mul_comm]
        simp_rw [hTeq]
        change ∫ x : Fin (m + 2) → E3, (fun p : E3 × (Fin (m + 1) → E3) => ‖φR p.1‖ ^ 2 * ‖ψ s' p.2‖ ^ 2) (ex x) = _
        rw [mpx.integral_comp' (g := fun p : E3 × (Fin (m + 1) → E3) => ‖φR p.1‖ ^ 2 * ‖ψ s' p.2‖ ^ 2)]
        rw [MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.integral_prod_mul (f := fun y => ‖φR y‖ ^ 2) (g := fun x' => ‖ψ s' x'‖ ^ 2),
          hφR_int, mul_comm]
      simp_rw [h0, ← Finset.sum_mul]; rfl
    have hTk_kin : ∀ k, ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
        ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 =
        kinetic ψ * (lam ^ 3)⁻¹ + normSq ψ * ((1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * Kφ) := by
      intro k
      let es := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Fin 2) k
      let ex := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => E3) k
      let mpx := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => E3) k
      rw [← Equiv.sum_comp es.symm.toEquiv, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      have h1 : ∀ s' : Fin (m + 1) → Fin 2, ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
          ‖fderiv ℝ (T k (es.symm (1, s'))) x (Pi.single i (eVec a))‖ ^ 2 = 0 := by
        intro s'
        have : T k (es.symm (1, s')) = 0 := funext fun x => by simp [T, es]
        simp [this]
      simp only [show ∀ p, es.symm.toEquiv p = es.symm p from fun _ => rfl]
      simp_rw [h1, Finset.sum_const_zero, add_zero]
      have h0 : ∀ s' : Fin (m + 1) → Fin 2,
          ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
            ‖fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single i (eVec a))‖ ^ 2 =
          (∫ x', (1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s') x' (Pi.single j (eVec a))‖ ^ 2) * (lam ^ 3)⁻¹ +
          (∫ x', ‖ψ s' x'‖ ^ 2) * ((1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * Kφ) := by
        intro s'
        have hsk0 : es.symm (0, s') k = 0 := by simp [es]
        have hsrest : es.symm (0, s') ∘ k.succAbove = s' := funext fun i => by simp [es]
        have hTfn : T k (es.symm (0, s')) = fun x =>
            ((-1 : ℤ) ^ k.val : ℂ) * (ψ s' (x ∘ k.succAbove) * φR (x k)) := by
          ext x; simp [T, hsk0, hsrest]
        have hf_k : ∀ x a, ‖fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single k (eVec a))‖ ^ 2 =
            pd a φR (x k) ^ 2 * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 := by
          intro x a
          have hline : HasDerivAt (fun t : ℝ => T k (es.symm (0, s')) (x + t • (Pi.single (M := fun _ => E3) k (eVec a))))
              (fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single (M := fun _ => E3) k (eVec a))) 0 :=
            hasDerivAt_line (hT_cd k (es.symm (0, s'))) x (Pi.single (M := fun _ => E3) k (eVec a))
          have hline2 : HasDerivAt (fun t : ℝ =>
              ((-1 : ℤ) ^ k.val : ℂ) * (ψ s' (x ∘ k.succAbove) * φR (x k + t • eVec a)))
              (((-1 : ℤ) ^ k.val : ℂ) * (ψ s' (x ∘ k.succAbove) * fderiv ℝ φR (x k) (eVec a))) 0 :=
            ((hasDerivAt_line hφR_cd (x k) (eVec a)).const_mul (ψ s' (x ∘ k.succAbove))).const_mul ((-1 : ℤ) ^ k.val : ℂ)
          have heq_l : (fun t : ℝ => T k (es.symm (0, s')) (x + t • (Pi.single (M := fun _ => E3) k (eVec a)))) =
              fun t => ((-1 : ℤ) ^ k.val : ℂ) * (ψ s' (x ∘ k.succAbove) * φR (x k + t • eVec a)) := by
            ext t; rw [hTfn]
            have hr : (x + t • Pi.single (M := fun _ => E3) k (eVec a)) ∘ k.succAbove = x ∘ k.succAbove :=
              funext fun i => by simp [Fin.succAbove_ne]
            have hk' : (x + t • Pi.single (M := fun _ => E3) k (eVec a)) k = x k + t • eVec a := by simp
            dsimp only; rw [hr, hk']
          rw [heq_l] at hline
          rw [hline.unique hline2, norm_mul, norm_mul, show ‖((-1 : ℤ) ^ k.val : ℂ)‖ = 1 by simp,
            one_mul, mul_pow, mul_comm]; rfl
        have hf_other : ∀ x (j : Fin (m + 1)) a,
            ‖fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2 =
            ‖φR (x k)‖ ^ 2 * ‖fderiv ℝ (ψ s') (x ∘ k.succAbove) (Pi.single j (eVec a))‖ ^ 2 := by
          intro x j a
          have hline : HasDerivAt (fun t : ℝ => T k (es.symm (0, s')) (x + t • (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))))
              (fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))) 0 :=
            hasDerivAt_line (hT_cd k (es.symm (0, s'))) x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))
          have hline2 : HasDerivAt (fun t : ℝ =>
              ((-1 : ℤ) ^ k.val : ℂ) * (ψ s' ((x ∘ k.succAbove) + t • (Pi.single (M := fun _ => E3) j (eVec a))) * φR (x k)))
              (((-1 : ℤ) ^ k.val : ℂ) * (fderiv ℝ (ψ s') (x ∘ k.succAbove) (Pi.single (M := fun _ => E3) j (eVec a)) * φR (x k))) 0 :=
            ((hasDerivAt_line (hψ_adm.1 s').1 (x ∘ k.succAbove) (Pi.single (M := fun _ => E3) j (eVec a))).mul_const (φR (x k))).const_mul ((-1 : ℤ) ^ k.val : ℂ)
          have heq_l : (fun t : ℝ => T k (es.symm (0, s')) (x + t • (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)))) =
              fun t => ((-1 : ℤ) ^ k.val : ℂ) * (ψ s' ((x ∘ k.succAbove) + t • (Pi.single (M := fun _ => E3) j (eVec a))) * φR (x k)) := by
            ext t; rw [hTfn]
            have hr : (x + t • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)) ∘ k.succAbove =
                (x ∘ k.succAbove) + t • Pi.single (M := fun _ => E3) j (eVec a) := by
              ext i; by_cases hij : i = j
              · subst hij; simp
              · simp [hij, k.succAbove_right_injective.ne hij]
            have hk' : (x + t • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)) k = x k := by
              simp [Fin.succAbove_ne]
            dsimp only; rw [hr, hk']
          rw [heq_l] at hline
          rw [hline.unique hline2, norm_mul, norm_mul, show ‖((-1 : ℤ) ^ k.val : ℂ)‖ = 1 by simp,
            one_mul, mul_pow, mul_comm]
        have hsplit : ∀ x : Fin (m + 2) → E3,
            (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single i (eVec a))‖ ^ 2 =
            ‖φR (x k)‖ ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
              ‖fderiv ℝ (ψ s') (x ∘ k.succAbove) (Pi.single j (eVec a))‖ ^ 2) +
            ((1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR (x k) ^ 2) * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 := by
          intro x
          rw [Fin.sum_univ_succAbove (fun i => ∑ a : Fin 3, ‖fderiv ℝ (T k (es.symm (0, s'))) x (Pi.single i (eVec a))‖ ^ 2) k]
          simp_rw [hf_k, hf_other, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        simp_rw [hsplit]
        have hintA : Integrable (fun x : Fin (m + 2) → E3 => ‖φR (x k)‖ ^ 2 *
            ((1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
              ‖fderiv ℝ (ψ s') (x ∘ k.succAbove) (Pi.single j (eVec a))‖ ^ 2)) volume := by
          change Integrable ((fun p : E3 × (Fin (m + 1) → E3) => ‖φR p.1‖ ^ 2 *
            ((1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
              ‖fderiv ℝ (ψ s') p.2 (Pi.single j (eVec a))‖ ^ 2)) ∘ ex) volume
          rw [mpx.integrable_comp_emb ex.measurableEmbedding]
          refine Integrable.mul_prod
            ((hφR_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hφR_cs.isCompact fun y hy =>
                subset_tsupport φR fun h0 => hy (by simp [h0])))
            (((integrable_finsetSum _ fun j _ => (integrable_norm_sq_and_grad (hψ_adm.1 s').1 (hψ_adm.1 s').2).2 j).const_mul (1 / 2 : ℝ)))
        have hintB : Integrable (fun x : Fin (m + 2) → E3 =>
            ((1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR (x k) ^ 2) * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2) volume := by
          change Integrable ((fun p : E3 × (Fin (m + 1) → E3) =>
            ((1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR p.1 ^ 2) * ‖ψ s' p.2‖ ^ 2) ∘ ex) volume
          rw [mpx.integrable_comp_emb ex.measurableEmbedding]
          refine Integrable.mul_prod
            (((continuous_finsetSum _ fun a _ =>
              ((hφR_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hφR_cs.isCompact fun y hy => by
                by_contra hnot
                have hf0 : fderiv ℝ φR y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
                exact hy (by simp [pd, hf0]))).const_mul (1 / 2 : ℝ))
            (integrable_norm_sq_and_grad (hψ_adm.1 s').1 (hψ_adm.1 s').2).1
        rw [integral_add hintA hintB]
        have hIA : ∫ x, ‖φR (x k)‖ ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s') (x ∘ k.succAbove) (Pi.single j (eVec a))‖ ^ 2) =
            (∫ x', (1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
              ‖fderiv ℝ (ψ s') x' (Pi.single j (eVec a))‖ ^ 2) * (lam ^ 3)⁻¹ := by
          change ∫ x : Fin (m + 2) → E3, (fun p : E3 × (Fin (m + 1) → E3) =>
            ‖φR p.1‖ ^ 2 * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s') p.2 (Pi.single j (eVec a))‖ ^ 2)) (ex x) = _
          rw [mpx.integral_comp' (g := fun p : E3 × (Fin (m + 1) → E3) =>
            ‖φR p.1‖ ^ 2 * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s') p.2 (Pi.single j (eVec a))‖ ^ 2))]
          rw [MeasureTheory.Measure.volume_eq_prod,
            MeasureTheory.integral_prod_mul (f := fun y : E3 => ‖φR y‖ ^ 2)
              (g := fun x' : Fin (m + 1) → E3 => (1 / 2 : ℝ) * ∑ j : Fin (m + 1), ∑ a : Fin 3,
                ‖fderiv ℝ (ψ s') x' (Pi.single j (eVec a))‖ ^ 2),
            hφR_int, mul_comm]
        have hIB : ∫ x, ((1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR (x k) ^ 2) * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 =
            (∫ x', ‖ψ s' x'‖ ^ 2) * ((1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * Kφ) := by
          change ∫ x : Fin (m + 2) → E3, (fun p : E3 × (Fin (m + 1) → E3) =>
            ((1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR p.1 ^ 2) * ‖ψ s' p.2‖ ^ 2) (ex x) = _
          rw [mpx.integral_comp' (g := fun p : E3 × (Fin (m + 1) → E3) =>
            ((1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR p.1 ^ 2) * ‖ψ s' p.2‖ ^ 2)]
          rw [MeasureTheory.Measure.volume_eq_prod,
            MeasureTheory.integral_prod_mul (f := fun y : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3, pd a φR y ^ 2)
              (g := fun x' : Fin (m + 1) → E3 => ‖ψ s' x'‖ ^ 2),
            integral_const_mul, hφR_kin]; ring
        rw [hIA, hIB]
      simp_rw [h0, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    have hTk_pot : ∀ k, ∑ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k s x‖ ^ 2 ≤
        potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ * (lam ^ 3)⁻¹ +
          normSq ψ * (((m + 1 : ℕ) : ℝ) * lam * (lam ^ 3)⁻¹) := by
      intro k
      let es := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Fin 2) k
      let ex := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => E3) k
      let mpx := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => E3) k
      rw [← Equiv.sum_comp es.symm.toEquiv, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      have h1 : ∀ s' : Fin (m + 1) → Fin 2, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x *
          ‖T k (es.symm (1, s')) x‖ ^ 2 = 0 := by
        intro s'
        have : ∀ x, T k (es.symm (1, s')) x = 0 := fun x => by simp [T, es]
        simp [this]
      simp only [show ∀ p, es.symm.toEquiv p = es.symm p from fun _ => rfl]
      simp_rw [h1, Finset.sum_const_zero, add_zero]
      have h0 : ∀ s' : Fin (m + 1) → Fin 2,
          ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k (es.symm (0, s')) x‖ ^ 2 ≤
          (∫ x', coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' * ‖ψ s' x'‖ ^ 2) * (lam ^ 3)⁻¹ +
          (∫ x', ‖ψ s' x'‖ ^ 2) * (((m + 1 : ℕ) : ℝ) * lam * (lam ^ 3)⁻¹) := by
        intro s'
        have hsk0 : es.symm (0, s') k = 0 := by simp [es]
        have hsrest : es.symm (0, s') ∘ k.succAbove = s' := funext fun i => by simp [es]
        have hpt : ∀ x : Fin (m + 2) → E3,
            coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k (es.symm (0, s')) x‖ ^ 2 ≤
            ‖φR (x k)‖ ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
              ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2) := by
          intro x
          have hTeq : ‖T k (es.symm (0, s')) x‖ ^ 2 = ‖φR (x k)‖ ^ 2 * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 := by
            simp [T, hsk0, hsrest, mul_pow, mul_comm]
          rw [hTeq]
          by_cases hz : ‖φR (x k)‖ ^ 2 * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 = 0
          · rcases mul_eq_zero.mp hz with h | h <;> simp [h]
          · have hφne : φR (x k) ≠ 0 := fun h => hz (by simp [h])
            have hψne : ψ s' (x ∘ k.succAbove) ≠ 0 := fun h => hz (by simp [h])
            have hxk_big : M + 1 / lam + 1 < ‖x k‖ := lt_of_not_ge fun hc => hφne (hφR_zero (x k) hc)
            have hcoul : coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x ≤
                coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) +
                  ((m + 1 : ℕ) : ℝ) * lam := by
              unfold coulomb
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
              have hnuc_le : ∑ i : Fin (m + 2), -((Z : ℝ) / ‖x i‖) ≤
                  ∑ j : Fin (m + 1), -((Z : ℝ) / ‖x (k.succAbove j)‖) := by
                rw [Fin.sum_univ_succAbove (fun i => -((Z : ℝ) / ‖x i‖)) k]
                linarith [show -((Z : ℝ) / ‖x k‖) ≤ 0 by exact neg_nonpos.mpr (by positivity)]
              have hpair_split :
                  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (if i < j then 1 / dist (x i) (x j) else 0) =
                  (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                    if a < b then 1 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0) +
                  ∑ a : Fin (m + 1), 1 / dist (x k) (x (k.succAbove a)) := by
                rw [Fin.sum_univ_succAbove _ k]
                have hinner : ∀ a : Fin (m + 1),
                    ∑ j : Fin (m + 2), (if k.succAbove a < j then 1 / dist (x (k.succAbove a)) (x j) else 0) =
                    (if k.succAbove a < k then 1 / dist (x (k.succAbove a)) (x k) else 0) +
                    ∑ b : Fin (m + 1), if a < b then 1 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0 := by
                  intro a
                  rw [Fin.sum_univ_succAbove _ k]
                  congr 1
                  refine Finset.sum_congr rfl fun b _ => ?_
                  simp [Fin.succAbove_lt_succAbove_iff]
                simp_rw [hinner, Finset.sum_add_distrib]
                rw [Fin.sum_univ_succAbove _ k]
                simp only [lt_self_iff_false, if_false, zero_add]
                have hcross : (∑ a : Fin (m + 1), if k < k.succAbove a then 1 / dist (x k) (x (k.succAbove a)) else 0) +
                    (∑ a : Fin (m + 1), if k.succAbove a < k then 1 / dist (x (k.succAbove a)) (x k) else 0) =
                    ∑ a : Fin (m + 1), 1 / dist (x k) (x (k.succAbove a)) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rcases lt_or_gt_of_ne (Fin.succAbove_ne k a) with hlt | hgt
                  · simp [hlt, not_lt.mpr hlt.le, dist_comm]
                  · simp [hgt, not_lt.mpr hgt.le]
                linarith
              have hcross_le : ∑ a : Fin (m + 1), 1 / dist (x k) (x (k.succAbove a)) ≤ ((m + 1 : ℕ) : ℝ) * lam := by
                calc ∑ a : Fin (m + 1), 1 / dist (x k) (x (k.succAbove a))
                    ≤ ∑ _a : Fin (m + 1), lam := Finset.sum_le_sum fun a _ => by
                      have hda : 1 / lam ≤ dist (x k) (x (k.succAbove a)) := by
                        rw [dist_eq_norm]
                        have hbd_a : ‖x (k.succAbove a)‖ ≤ M := hM_bd _ _ hψne a
                        linarith [norm_sub_norm_le (x k) (x (k.succAbove a)), hbd_a, hxk_big]
                      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hda)]
                      calc (1 : ℝ) = lam * (1 / lam) := by field_simp [hlam.ne']
                        _ ≤ lam * dist (x k) (x (k.succAbove a)) := mul_le_mul_of_nonneg_left hda hlam.le
                  _ = ((m + 1 : ℕ) : ℝ) * lam := by simp
              rw [hpair_split]
              have hnuc_eq : (∑ x_1 : Fin (m + 1), -((Z : ℝ) / ‖(x ∘ k.succAbove) x_1‖)) =
                  ∑ j : Fin (m + 1), -((Z : ℝ) / ‖x (k.succAbove j)‖) := rfl
              have hpair_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                    if i < j then 1 / dist ((x ∘ k.succAbove) i) ((x ∘ k.succAbove) j) else 0) =
                  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                    if a < b then 1 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0 := rfl
              rw [hnuc_eq, hpair_eq]
              linarith [hnuc_le, hcross_le]
            calc coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * (‖φR (x k)‖ ^ 2 * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2)
                ≤ (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) + ((m + 1 : ℕ) : ℝ) * lam) *
                    (‖φR (x k)‖ ^ 2 * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hcoul (by positivity)
              _ = _ := by ring
        have hintR : Integrable (fun x : Fin (m + 2) → E3 =>
            ‖φR (x k)‖ ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
              ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2)) volume := by
          change Integrable ((fun p : E3 × (Fin (m + 1) → E3) =>
            ‖φR p.1‖ ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) p.2 *
              ‖ψ s' p.2‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' p.2‖ ^ 2)) ∘ ex) volume
          rw [mpx.integrable_comp_emb ex.measurableEmbedding]
          refine Integrable.mul_prod
            ((hφR_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hφR_cs.isCompact fun y hy =>
                subset_tsupport φR fun h0 => hy (by simp [h0])))
            ((integrable_coulomb_mul Z (hψ_adm.1 s').1 (hψ_adm.1 s').2).add
              ((integrable_norm_sq_and_grad (hψ_adm.1 s').1 (hψ_adm.1 s').2).1.const_mul _))
        calc ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k (es.symm (0, s')) x‖ ^ 2
            ≤ ∫ x, ‖φR (x k)‖ ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
                ‖ψ s' (x ∘ k.succAbove)‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' (x ∘ k.succAbove)‖ ^ 2) :=
              integral_mono (integrable_coulomb_mul Z (hT_cd k _) (hT_cs k _)) hintR hpt
          _ = (∫ y, ‖φR y‖ ^ 2) * ∫ x', (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' *
                ‖ψ s' x'‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' x'‖ ^ 2) := by
              change ∫ x : Fin (m + 2) → E3, (fun p : E3 × (Fin (m + 1) → E3) =>
                ‖φR p.1‖ ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) p.2 *
                  ‖ψ s' p.2‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' p.2‖ ^ 2)) (ex x) = _
              rw [mpx.integral_comp' (g := fun p : E3 × (Fin (m + 1) → E3) =>
                ‖φR p.1‖ ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) p.2 *
                  ‖ψ s' p.2‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' p.2‖ ^ 2))]
              exact MeasureTheory.integral_prod_mul
                (f := fun y : E3 => ‖φR y‖ ^ 2)
                (g := fun x' : Fin (m + 1) → E3 => coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' *
                  ‖ψ s' x'‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam * ‖ψ s' x'‖ ^ 2)
          _ = _ := by
              rw [hφR_int, integral_add (integrable_coulomb_mul Z (hψ_adm.1 s').1 (hψ_adm.1 s').2)
                ((integrable_norm_sq_and_grad (hψ_adm.1 s').1 (hψ_adm.1 s').2).1.const_mul _),
                integral_const_mul]
              ring
      calc ∑ s', ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k (es.symm (0, s')) x‖ ^ 2
          ≤ ∑ s', ((∫ x', coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' * ‖ψ s' x'‖ ^ 2) * (lam ^ 3)⁻¹ +
              (∫ x', ‖ψ s' x'‖ ^ 2) * (((m + 1 : ℕ) : ℝ) * lam * (lam ^ 3)⁻¹)) :=
            Finset.sum_le_sum fun s' _ => h0 s'
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; rfl
    have hΨ_norm : normSq Ψ = ((m + 2 : ℕ) : ℝ) * (normSq ψ * (lam ^ 3)⁻¹) := by
      rw [show normSq Ψ = ∑ s, ∫ x, ‖Ψ s x‖ ^ 2 from rfl]
      have h1 : ∀ s, ∫ x, ‖Ψ s x‖ ^ 2 = ∑ k, ∫ x, ‖T k s x‖ ^ 2 := fun s => by
        simp_rw [hΨ_ns_pt s]
        exact integral_finsetSum _ fun k _ => (integrable_norm_sq_and_grad (hT_cd k s) (hT_cs k s)).1
      simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [hTk_norm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hΨ_pos : 0 < normSq Ψ := by rw [hΨ_norm]; positivity
    have hΨ_kin : kinetic Ψ = ((m + 2 : ℕ) : ℝ) *
        (kinetic ψ * (lam ^ 3)⁻¹ + normSq ψ * ((1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * Kφ)) := by
      rw [show kinetic Ψ = ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
        ‖fderiv ℝ (Ψ s) x (Pi.single i (eVec a))‖ ^ 2 from rfl]
      have h1 : ∀ s, ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
          ‖fderiv ℝ (Ψ s) x (Pi.single i (eVec a))‖ ^ 2 =
          ∑ k, ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
          ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 := by
        intro s
        have heq : (fun x => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (Ψ s) x (Pi.single i (eVec a))‖ ^ 2) =
            fun x => ∑ k, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 := by
          ext x
          simp_rw [hΨ_fd_pt s x]
          calc (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ∑ k, ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2
              = (1 / 2 : ℝ) * ∑ i, ∑ k, ∑ a : Fin 3, ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 := by
                  congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = (1 / 2 : ℝ) * ∑ k, ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 := by
                  congr 1; exact Finset.sum_comm
            _ = ∑ k, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 :=
                  Finset.mul_sum _ _ _
        rw [heq]
        exact integral_finsetSum _ fun k _ =>
          (integrable_finsetSum _ fun i _ => (integrable_norm_sq_and_grad (hT_cd k s) (hT_cs k s)).2 i).const_mul _
      simp_rw [h1]; rw [Finset.sum_comm]
      have htk : ∀ k : Fin (m + 2), ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
          ‖fderiv ℝ (T k s) x (Pi.single i (eVec a))‖ ^ 2 =
          kinetic ψ * (lam ^ 3)⁻¹ + normSq ψ * ((1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * Kφ) := hTk_kin
      simp_rw [htk]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hΨ_pot : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Ψ ≤ ((m + 2 : ℕ) : ℝ) *
        (potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ * (lam ^ 3)⁻¹ +
          normSq ψ * (((m + 1 : ℕ) : ℝ) * lam * (lam ^ 3)⁻¹)) := by
      rw [show potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Ψ =
        ∑ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Ψ s x‖ ^ 2 from rfl]
      have h1 : ∀ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Ψ s x‖ ^ 2 =
          ∑ k, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k s x‖ ^ 2 := by
        intro s
        have heq : (fun x => coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Ψ s x‖ ^ 2) =
            fun x => ∑ k, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k s x‖ ^ 2 := by
          ext x; rw [hΨ_ns_pt s x, Finset.mul_sum]
        rw [heq]
        exact integral_finsetSum _ fun k _ => integrable_coulomb_mul Z (hT_cd k s) (hT_cs k s)
      simp_rw [h1]; rw [Finset.sum_comm]
      calc ∑ k : Fin (m + 2), ∑ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖T k s x‖ ^ 2
          ≤ ∑ _k : Fin (m + 2), (potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ * (lam ^ 3)⁻¹ +
              normSq ψ * (((m + 1 : ℕ) : ℝ) * lam * (lam ^ 3)⁻¹)) :=
            Finset.sum_le_sum fun k _ => hTk_pot k
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : atomEnergy (m + 2) Z ≤ (kinetic Ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Ψ) / normSq Ψ :=
      csInf_le (atomEnergy_bddBelow (m + 2) Z) ⟨Ψ, hΨ_adm, hΨ_pos.ne', rfl⟩
    have hrat : (kinetic Ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Ψ) / normSq Ψ ≤
        (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ +
          (lam ^ 2 * Kφ / 2 + ((m + 1 : ℕ) : ℝ) * lam) := by
      rw [div_le_iff₀ hΨ_pos]
      have heq_rhs : ((kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ +
          (lam ^ 2 * Kφ / 2 + ((m + 1 : ℕ) : ℝ) * lam)) * normSq Ψ =
          ((m + 2 : ℕ) : ℝ) * ((kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) * (lam ^ 3)⁻¹ +
            normSq ψ * ((1 / 2 : ℝ) * (lam ^ 3)⁻¹ * lam ^ 2 * Kφ) +
            normSq ψ * (((m + 1 : ℕ) : ℝ) * lam * (lam ^ 3)⁻¹)) := by
        rw [hΨ_norm]; field_simp [hψ_pos.ne', hlam.ne']; ring
      rw [heq_rhs, hΨ_kin]; linarith [hΨ_pot]
    have hhalf : lam ^ 2 * Kφ / 2 ≤ lam ^ 2 * Kφ := by
      linarith [mul_nonneg (sq_nonneg lam) hKφ_nn]
    linarith [hle, hrat, herr, hhalf]

/-- Regularized radial weight `h(r) = M * r / (r + M)` and its 3D kinetic positivity. -/
lemma reg_radial_kinetic_nonneg {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    let f : E3 → ℝ := fun y => M * Real.sqrt (‖y‖ ^ 2 + ε ^ 2) / (Real.sqrt (‖y‖ ^ 2 + ε ^ 2) + M)
    0 ≤ ∫ y : E3, ∑ a : Fin 3,
      ((fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).re * (fderiv ℝ φ y (eVec a)).re +
       (fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).im * (fderiv ℝ φ y (eVec a)).im) := by
  intro f
  let r : E3 → ℝ := fun y => Real.sqrt (‖y‖ ^ 2 + ε ^ 2)
  have hr_pos : ∀ y, 0 < r y := fun y => Real.sqrt_pos.mpr (by positivity)
  have hr_ge : ∀ y, ε ≤ r y := fun y => by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ r y := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
  have hf_pos : ∀ y, 0 < f y := fun y => div_pos (mul_pos hM (hr_pos y)) (by linarith [hr_pos y])
  have hr_cd : ContDiff ℝ 1 r := by
    have hns : ContDiff ℝ 1 (fun y : E3 => ‖y‖ ^ 2 + ε ^ 2) := by
      have : (fun y : E3 => ‖y‖ ^ 2 + ε ^ 2) = fun y => (∑ a : Fin 3, (y a) ^ 2) + ε ^ 2 := by
        ext y; rw [EuclideanSpace.real_norm_sq_eq]
      rw [this]
      exact (ContDiff.sum fun a _ => ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.pow 2)).add contDiff_const
    exact hns.sqrt fun y => by positivity
  have hf_cd : ContDiff ℝ 1 f :=
    (contDiff_const.mul hr_cd).div (hr_cd.add contDiff_const) fun y => by linarith [hr_pos y]
  have hs_cd : ContDiff ℝ 1 (fun y => Real.sqrt (f y)) :=
    hf_cd.sqrt fun y => (hf_pos y).ne'
  let g : E3 → ℂ := fun y => (Real.sqrt (f y) : ℂ) * φ y
  have hg_cd : ContDiff ℝ 1 g := (Complex.ofRealCLM.contDiff.comp hs_cd).mul hφ
  have hg_cs : HasCompactSupport g := hcs.mul_left
  have hpd_r : ∀ y a, fderiv ℝ r y (eVec a) = y a / r y := by
    intro y a
    have h1 : HasDerivAt (fun t : ℝ => r (y + t • eVec a)) (fderiv ℝ r y (eVec a)) 0 :=
      hasDerivAt_line hr_cd y (eVec a)
    have hns : ∀ t : ℝ, ‖y + t • eVec a‖ ^ 2 + ε ^ 2 = (‖y‖ ^ 2 + ε ^ 2) + 2 * y a * t + t ^ 2 := by
      intro t; rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun b => ((y + t • eVec a) b) ^ 2) (Finset.mem_univ a),
        ← Finset.add_sum_erase Finset.univ (fun b => (y b) ^ 2) (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, ((y + t • eVec a) b) ^ 2 = ∑ b ∈ Finset.univ.erase a, (y b) ^ 2 :=
        Finset.sum_congr rfl fun b hb => by simp [eVec, Finset.ne_of_mem_erase hb]
      rw [hrest, show (y + t • eVec a) a = y a + t by simp [eVec]]; ring
    have hpoly : HasDerivAt (fun t : ℝ => (‖y‖ ^ 2 + ε ^ 2) + 2 * y a * t + t ^ 2) (2 * y a) 0 := by
      have ha : HasDerivAt (fun t : ℝ => (‖y‖ ^ 2 + ε ^ 2) + 2 * y a * t) (2 * y a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * y a)).const_add (‖y‖ ^ 2 + ε ^ 2)
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 (0 : ℝ) := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa [Pi.add_def] using ha.add hsq
    have h2 : HasDerivAt (fun t : ℝ => r (y + t • eVec a))
        (1 / (2 * Real.sqrt (‖y‖ ^ 2 + ε ^ 2 + 2 * y a * 0 + 0 ^ 2)) * (2 * y a)) 0 :=
      ((Real.hasDerivAt_sqrt (by simp; positivity : ‖y‖ ^ 2 + ε ^ 2 + 2 * y a * 0 + 0 ^ 2 ≠ 0)).comp (0 : ℝ) hpoly).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by dsimp only [Function.comp_apply, r]; rw [hns t])
    have heq := h1.unique h2
    rw [heq]
    have hr0 : Real.sqrt (‖y‖ ^ 2 + ε ^ 2 + 2 * y a * 0 + 0 ^ 2) = r y := by simp [r]
    rw [hr0]; field_simp [(hr_pos y).ne']
  have hpd_f : ∀ y a, fderiv ℝ f y (eVec a) = M ^ 2 / (r y + M) ^ 2 * (y a / r y) := by
    intro y a
    have h1 : HasDerivAt (fun t : ℝ => f (y + t • eVec a)) (fderiv ℝ f y (eVec a)) 0 :=
      hasDerivAt_line hf_cd y (eVec a)
    have hdr : HasDerivAt (fun t : ℝ => r (y + t • eVec a)) (y a / r y) 0 :=
      (hasDerivAt_line hr_cd y (eVec a)).congr_deriv (hpd_r y a)
    have hdiv := (hdr.const_mul M).div (hdr.add_const M) (by simp; linarith [hr_pos y])
    have heq := h1.unique hdiv
    rw [heq]; simp only [zero_smul, add_zero]
    have : r y + M ≠ 0 := by linarith [hr_pos y]
    field_simp [this]; ring
  have hpd_s : ∀ y a, fderiv ℝ (fun z => Real.sqrt (f z)) y (eVec a) =
      (1 / (2 * Real.sqrt (f y))) * (fderiv ℝ f y (eVec a)) := by
    intro y a
    have hdf : HasDerivAt (fun t : ℝ => f (y + t • eVec a)) (fderiv ℝ f y (eVec a)) 0 :=
      hasDerivAt_line hf_cd y (eVec a)
    have hcomp := (Real.hasDerivAt_sqrt (by simp; exact (hf_pos y).ne')).comp (0 : ℝ) hdf
    have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (f (y + t • eVec a)))
        (fderiv ℝ (fun z => Real.sqrt (f z)) y (eVec a)) 0 :=
      hasDerivAt_line hs_cd y (eVec a)
    simpa [Function.comp_def] using h1.unique hcomp
  have hpt : ∀ y : E3,
      (∑ a : Fin 3, pd a g y ^ 2) - (1 / 4 : ℝ) * (‖g y‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2)) ≤
      ∑ a : Fin 3,
        ((fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).re * (fderiv ℝ φ y (eVec a)).re +
         (fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).im * (fderiv ℝ φ y (eVec a)).im) := by
    intro y
    have hterm : ∀ a : Fin 3,
        ((fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).re * (fderiv ℝ φ y (eVec a)).re +
         (fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).im * (fderiv ℝ φ y (eVec a)).im) =
        pd a g y ^ 2 - (fderiv ℝ (fun z => Real.sqrt (f z)) y (eVec a)) ^ 2 * ‖φ y‖ ^ 2 := by
      intro a
      set α := fderiv ℝ (fun z => Real.sqrt (f z)) y (eVec a)
      set β := Real.sqrt (f y)
      set u := φ y
      set v := fderiv ℝ φ y (eVec a)
      have hdg : fderiv ℝ g y (eVec a) = (α : ℂ) * u + (β : ℂ) * v := by
        have h2 := hasDerivAt_line hφ y (eVec a)
        have h3 := hasDerivAt_line hg_cd y (eVec a)
        have hds := hasDerivAt_line hs_cd y (eVec a)
        have heq := h3.unique ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hds).mul h2)
        simpa [α, β, u, v, Function.comp_def] using heq
      have hdfφ : fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a) =
          ((2 * α * β : ℝ) : ℂ) * u + ((β ^ 2 : ℝ) : ℂ) * v := by
        have hfφ_cd : ContDiff ℝ 1 (fun z => (f z : ℂ) * φ z) :=
          (Complex.ofRealCLM.contDiff.comp hf_cd).mul hφ
        have h1 := hasDerivAt_line hfφ_cd y (eVec a)
        have h2 := hasDerivAt_line hφ y (eVec a)
        have hds := hasDerivAt_line hf_cd y (eVec a)
        have heq := h1.unique ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hds).mul h2)
        have h2ab : 2 * α * β = fderiv ℝ f y (eVec a) := by
          dsimp only [α, β]; rw [hpd_s y a]
          have hsqne : Real.sqrt (f y) ≠ 0 := (Real.sqrt_pos.mpr (hf_pos y)).ne'
          field_simp [hsqne]
        have hbb : β ^ 2 = f y := Real.sq_sqrt (hf_pos y).le
        rw [heq]; simp only [zero_smul, add_zero, h2ab, hbb, Function.comp_def]; rfl
      rw [hdfφ, show pd a g y = ‖fderiv ℝ g y (eVec a)‖ from rfl, hdg,
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hα_sum : ∑ a : Fin 3, (fderiv ℝ (fun z => Real.sqrt (f z)) y (eVec a)) ^ 2 ≤
        (1 / 4 : ℝ) * (f y / (‖y‖ ^ 2 + ε ^ 2)) := by
      have hterm_α : ∀ a : Fin 3,
          (fderiv ℝ (fun z => Real.sqrt (f z)) y (eVec a)) ^ 2 =
          (1 / 4 : ℝ) * (M ^ 3 / (r y * (r y + M) ^ 3)) * ((y a) ^ 2 / r y ^ 2) := by
        intro a
        rw [hpd_s y a, hpd_f y a, mul_pow, div_pow, mul_pow, Real.sq_sqrt (hf_pos y).le]
        dsimp only [f]
        have h1 : r y ≠ 0 := (hr_pos y).ne'
        have h2 : r y + M ≠ 0 := by linarith [hr_pos y]
        field_simp [h1, h2, hM.ne']; ring
      simp_rw [hterm_α]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
      have hrsq : r y ^ 2 = ‖y‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have h1 : ‖y‖ ^ 2 / r y ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), hrsq]; linarith [sq_nonneg ε]
      have h2 : M ^ 3 / (r y * (r y + M) ^ 3) ≤ f y / r y ^ 2 := by
        dsimp only [f]
        have hp1 : 0 < r y * (r y + M) ^ 3 := by positivity
        have hp2 : 0 < r y ^ 2 := by positivity
        have hp3 : 0 < r y + M := by linarith [hr_pos y]
        rw [div_div, div_le_div_iff₀ hp1 (by positivity)]
        have hfac : M * r y * (r y * (r y + M) ^ 3) - M ^ 3 * ((r y + M) * r y ^ 2) =
            M * r y ^ 2 * (r y + M) * (r y ^ 2 + 2 * M * r y) := by ring
        have hpos_rhs : 0 ≤ M * r y ^ 2 * (r y + M) * (r y ^ 2 + 2 * M * r y) := by positivity
        linarith
      calc (1 / 4 : ℝ) * (M ^ 3 / (r y * (r y + M) ^ 3)) * (‖y‖ ^ 2 / r y ^ 2)
          ≤ (1 / 4 : ℝ) * (M ^ 3 / (r y * (r y + M) ^ 3)) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 4 : ℝ) * (M ^ 3 / (r y * (r y + M) ^ 3)) := mul_one _
        _ ≤ (1 / 4 : ℝ) * (f y / r y ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (1 / 4 : ℝ) * (f y / (‖y‖ ^ 2 + ε ^ 2)) := by rw [hrsq]
    have hgn : ‖g y‖ ^ 2 = f y * ‖φ y‖ ^ 2 := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hf_pos y).le]
    rw [hgn]
    have hmul := mul_le_mul_of_nonneg_right hα_sum (sq_nonneg ‖φ y‖)
    have hEq : (1 / 4 : ℝ) * (f y / (‖y‖ ^ 2 + ε ^ 2)) * ‖φ y‖ ^ 2 =
        (1 / 4 : ℝ) * (f y * ‖φ y‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2)) := by ring
    linarith
  have hint_g_grad : Integrable (fun y : E3 => ∑ a : Fin 3, pd a g y ^ 2) volume :=
    (continuous_finsetSum _ fun a _ =>
      ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun y hy => by
        by_contra hnot
        have hf0 : fderiv ℝ g y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hy (by simp [hf0]))
  have hint_g_q : Integrable (fun y : E3 => ‖g y‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2)) volume :=
    ((hg_cd.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
      (fun y => (show 0 < ‖y‖ ^ 2 + ε ^ 2 by positivity).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun y hy =>
        subset_tsupport g fun h0 => hy (by simp [h0]))
  have hfφ_cd : ContDiff ℝ 1 (fun z => (f z : ℂ) * φ z) :=
    (Complex.ofRealCLM.contDiff.comp hf_cd).mul hφ
  have hint_rhs : Integrable (fun y : E3 => ∑ a : Fin 3,
      ((fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).re * (fderiv ℝ φ y (eVec a)).re +
       (fderiv ℝ (fun z => (f z : ℂ) * φ z) y (eVec a)).im * (fderiv ℝ φ y (eVec a)).im)) volume :=
    (continuous_finsetSum _ fun a _ =>
      ((Complex.reCLM.continuous.comp ((hfφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
       (Complex.reCLM.continuous.comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
      ((Complex.imCLM.continuous.comp ((hfφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
       (Complex.imCLM.continuous.comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun y hy => by
        by_contra hnot
        have hf0 : fderiv ℝ φ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
        exact hy (by simp [hf0]))
  have hmono := integral_mono (hint_g_grad.sub (hint_g_q.const_mul (1 / 4 : ℝ))) hint_rhs hpt
  change ∫ y : E3, ((∑ a : Fin 3, pd a g y ^ 2) - (1 / 4 : ℝ) * (‖g y‖ ^ 2 / (‖y‖ ^ 2 + ε ^ 2))) ≤ _ at hmono
  rw [integral_sub hint_g_grad (hint_g_q.const_mul _), integral_const_mul] at hmono
  have hhardy := reg_hardy_bound hg_cd hg_cs hε
  linarith

/-- Pointwise Lieb inequality for `h(r) = M * r / (r + M)` at `r_ε(x_k) = √(‖x_k‖² + ε²)`. -/
lemma pointwise_lieb_ineq {N Z : ℕ} {M ε ε₀ : ℝ} (hM : 0 < M) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hN : 2 * Z + 1 ≤ N) (hM_big : (N : ℝ) / ε₀ ≤ M) (x : Fin N → E3)
    (hdist : ∀ i k : Fin N, i ≠ k → x i ≠ x k) :
    let r : E3 → ℝ := fun y => Real.sqrt (‖y‖ ^ 2 + ε ^ 2);
    let f : E3 → ℝ := fun y => M * r y / (r y + M);
    -(Z : ℝ) * ε * ∑ k : Fin N, 1 / ‖x k‖ ≤
      ε₀ * (∑ k : Fin N, f (x k)) +
        ∑ k : Fin N, f (x k) * (-(Z : ℝ) / ‖x k‖ +
          ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) := by
  intro r f
  have hr_pos : ∀ y, 0 < r y := fun y => Real.sqrt_pos.mpr (by positivity)
  have hf_nn : ∀ y, 0 ≤ f y := fun y => by dsimp only [f]; positivity
  -- Pairwise inequality: for any `a, b > 0`,
  -- `½(h(a)/a + h(b)/b) - (h(a)+h(b))/(2M) ≤ (h(a)+h(b))/(a+b)`.
  have hpair_alg : ∀ a b : ℝ, 0 < a → 0 < b →
      (1 / 2 : ℝ) * (M / (a + M) + M / (b + M)) -
        (M * a / (a + M) + M * b / (b + M)) / (2 * M) ≤
      (M * a / (a + M) + M * b / (b + M)) / (a + b) := by
    intro a b ha hb
    have h1 : M * a / (a + M) + M * b / (b + M) ≥ M * (a + b) / (a + b + M) := by
      have ha1 : M * a / (a + b + M) ≤ M * a / (a + M) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hb1 : M * b / (a + b + M) ≤ M * b / (b + M) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have : M * (a + b) / (a + b + M) = M * a / (a + b + M) + M * b / (a + b + M) := by ring
      linarith
    have h2 : M / (a + b + M) ≤ (M * a / (a + M) + M * b / (b + M)) / (a + b) := by
      have := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ a + b)
      have heq : M * (a + b) / (a + b + M) / (a + b) = M / (a + b + M) := by
        field_simp [show a + b ≠ 0 by linarith, show a + b + M ≠ 0 by linarith]
      rwa [heq] at this
    have h3 : M / (a + M) - M / (a + b + M) ≤ (M * b / (b + M)) / M := by
      have hl : M / (a + M) - M / (a + b + M) = M * b / ((a + M) * (a + b + M)) := by
        field_simp [show a + M ≠ 0 by linarith, show a + b + M ≠ 0 by linarith]; ring
      have hr : (M * b / (b + M)) / M = b / (b + M) := by field_simp [hM.ne', show b + M ≠ 0 by linarith]
      rw [hl, hr, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg a, mul_pos ha hb, mul_pos ha hM]
    have h4 : M / (b + M) - M / (a + b + M) ≤ (M * a / (a + M)) / M := by
      have hl : M / (b + M) - M / (a + b + M) = M * a / ((b + M) * (a + b + M)) := by
        field_simp [show b + M ≠ 0 by linarith, show a + b + M ≠ 0 by linarith]; ring
      have hr : (M * a / (a + M)) / M = a / (a + M) := by field_simp [hM.ne', show a + M ≠ 0 by linarith]
      rw [hl, hr, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg b, mul_pos ha hb, mul_pos hb hM]
    have h5 : (M * a / (a + M) + M * b / (b + M)) / (2 * M) =
        (1 / 2 : ℝ) * ((M * a / (a + M)) / M + (M * b / (b + M)) / M) := by
      field_simp [hM.ne']
    rw [h5]; linarith
  -- Sum over all ordered pairs `i ≠ k`
  have hrep_lb : ∀ k i : Fin N, i ≠ k →
      (1 / 2 : ℝ) * (M / (r (x k) + M) + M / (r (x i) + M)) -
        (f (x k) + f (x i)) / (2 * M) ≤
      (f (x k) + f (x i)) / dist (x k) (x i) := by
    intro k i _
    have htri : dist (x k) (x i) ≤ r (x k) + r (x i) := by
      calc dist (x k) (x i) ≤ ‖x k‖ + ‖x i‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ r (x k) + r (x i) := add_le_add
            (by calc ‖x k‖ = Real.sqrt (‖x k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
                  _ ≤ r (x k) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
            (by calc ‖x i‖ = Real.sqrt (‖x i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
                  _ ≤ r (x i) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
    have hdpos : 0 < dist (x k) (x i) := dist_pos.mpr (hdist k i ‹i ≠ k›.symm)
    exact (hpair_alg (r (x k)) (r (x i)) (hr_pos _) (hr_pos _)).trans
      (div_le_div_of_nonneg_left (add_nonneg (hf_nn _) (hf_nn _)) hdpos htri)
  have hsum_rep :
      ∑ k : Fin N, f (x k) * ∑ i : Fin N, (if i ≠ k then 1 / dist (x k) (x i) else 0) =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∑ i : Fin N,
        if i ≠ k then (f (x k) + f (x i)) / dist (x k) (x i) else 0 := by
    have h1 : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then f (x k) / dist (x k) (x i) else 0) =
        ∑ k : Fin N, f (x k) * ∑ i : Fin N, (if i ≠ k then 1 / dist (x k) (x i) else 0) :=
      Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have h2 : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then f (i |> x) / dist (x k) (x i) else 0) =
        ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then f (x k) / dist (x k) (x i) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        by_cases h : k ≠ i
        · simp [h, h.symm, dist_comm]
        · push Not at h; subst h; simp
    have h3 : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then (f (x k) + f (x i)) / dist (x k) (x i) else 0) =
        (∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then f (x k) / dist (x k) (x i) else 0)) +
        (∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then f (x i) / dist (x k) (x i) else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        split_ifs <;> ring
    linarith
  -- Wait: use `pointwise_lieb_ineq` only when `∀ i k, i ≠ k → x i ≠ x k` and `∀ k, x k ≠ 0`!
  have hsum_lb : ∑ k : Fin N, ∑ i : Fin N,
      (if i ≠ k then (1 / 2 : ℝ) * (M / (r (x k) + M) + M / (r (x i) + M)) - (f (x k) + f (x i)) / (2 * M) else 0) ≤
      ∑ k : Fin N, ∑ i : Fin N,
      (if i ≠ k then (f (x k) + f (x i)) / dist (x k) (x i) else 0) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => by
      by_cases h : i ≠ k
      · rw [if_pos h, if_pos h]; exact hrep_lb k i h
      · rw [if_neg h, if_neg h]
  have hsum_const : ∀ g : Fin N → ℝ,
      ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then g k + g i else 0) =
      2 * ((N : ℝ) - 1) * ∑ k : Fin N, g k := by
    intro g
    have h1 : ∀ k : Fin N, ∑ i : Fin N, (if i ≠ k then g k else 0) = ((N : ℝ) - 1) * g k := by
      intro k
      have : ∑ i : Fin N, (if i ≠ k then g k else 0) =
          (∑ i : Fin N, g k) - g k := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => if i ≠ k then g k else 0) (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ (fun _ => g k) (Finset.mem_univ k)]
        simp only [ne_eq, not_true_eq_false, if_false, zero_add]
        have hr : ∑ i ∈ Finset.univ.erase k, (if i ≠ k then g k else 0) =
            ∑ i ∈ Finset.univ.erase k, g k :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hr]; ring
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsplit : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then g k + g i else 0) =
        (∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then g k else 0)) +
        (∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then g i else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        split_ifs <;> ring
    have hswap : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then g i else 0) =
        ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then g k else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        by_cases h : k ≠ i
        · simp [h, h.symm]
        · push Not at h; subst h; simp
    rw [hsplit, hswap]; simp_rw [h1, ← Finset.mul_sum]; ring
  have hS1 := hsum_const (fun k => M / (r (x k) + M))
  have hS2 := hsum_const (fun k => f (x k))
  have hsum_mid :
      (((N : ℝ) - 1) / 2) * (∑ k : Fin N, M / (r (x k) + M)) -
        (((N : ℝ) - 1) / (2 * M)) * (∑ k : Fin N, f (x k)) ≤
      ∑ k : Fin N, f (x k) * ∑ i : Fin N, (if i ≠ k then 1 / dist (x k) (x i) else 0) := by
    rw [hsum_rep]
    have hleft : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then
        (1 / 2 : ℝ) * (M / (r (x k) + M) + M / (r (x i) + M)) -
          (f (x k) + f (x i)) / (2 * M) else 0) =
        ((N : ℝ) - 1) * (∑ k : Fin N, M / (r (x k) + M)) -
          (((N : ℝ) - 1) / M) * (∑ k : Fin N, f (x k)) := by
      have : ∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then
          (1 / 2 : ℝ) * (M / (r (x k) + M) + M / (r (x i) + M)) -
            (f (x k) + f (x i)) / (2 * M) else 0) =
          (1 / 2 : ℝ) * (∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then M / (r (x k) + M) + M / (r (x i) + M) else 0)) -
          (1 / (2 * M)) * (∑ k : Fin N, ∑ i : Fin N, (if i ≠ k then f (x k) + f (x i) else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [this, hS1, hS2]; field_simp [hM.ne']
    rw [hleft] at hsum_lb
    have hdiv2 : ((N : ℝ) - 1) / 2 * (∑ k : Fin N, M / (r (x k) + M)) -
        ((N : ℝ) - 1) / (2 * M) * (∑ k : Fin N, f (x k)) =
        (1 / 2 : ℝ) * (((N : ℝ) - 1) * (∑ k : Fin N, M / (r (x k) + M)) -
          ((N : ℝ) - 1) / M * (∑ k : Fin N, f (x k))) := by ring
    linarith [hsum_lb, hdiv2]
  have hnuc_k : ∀ k : Fin N,
      -(Z : ℝ) * (M / (r (x k) + M)) - (Z : ℝ) * ε / ‖x k‖ ≤ f (x k) * (-(Z : ℝ) / ‖x k‖) := by
    intro k
    by_cases hx0 : ‖x k‖ = 0
    · simp only [hx0, div_zero, mul_zero, sub_zero]
      have : 0 ≤ (Z : ℝ) * (M / (r (x k) + M)) := by positivity
      linarith
    · have hxpos : 0 < ‖x k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have hdiff : r (x k) - ‖x k‖ ≤ ε := by
        have : r (x k) ≤ ‖x k‖ + ε := by
          calc r (x k) = Real.sqrt (‖x k‖ ^ 2 + ε ^ 2) := rfl
            _ ≤ Real.sqrt ((‖x k‖ + ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x k)])
            _ = ‖x k‖ + ε := Real.sqrt_sq (by linarith [norm_nonneg (x k)])
        linarith
      have hfrac : M / (r (x k) + M) ≤ 1 := by
        rw [div_le_one (by linarith [hr_pos (x k)])]; linarith [hr_pos (x k)]
      have hf_div : f (x k) / ‖x k‖ - M / (r (x k) + M) =
          (M / (r (x k) + M)) * ((r (x k) - ‖x k‖) / ‖x k‖) := by
        dsimp only [f]; field_simp [hxpos.ne', show r (x k) + M ≠ 0 by linarith [hr_pos (x k)]]
      have hub : f (x k) / ‖x k‖ - M / (r (x k) + M) ≤ ε / ‖x k‖ := by
        rw [hf_div]
        calc (M / (r (x k) + M)) * ((r (x k) - ‖x k‖) / ‖x k‖)
            ≤ 1 * ((r (x k) - ‖x k‖) / ‖x k‖) :=
              mul_le_mul_of_nonneg_right hfrac (div_nonneg (by
                have : ‖x k‖ ≤ r (x k) := by
                  calc ‖x k‖ = Real.sqrt (‖x k‖ ^ 2) := (Real.sqrt_sq hxpos.le).symm
                    _ ≤ r (x k) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
                linarith) hxpos.le)
          _ = (r (x k) - ‖x k‖) / ‖x k‖ := one_mul _
          _ ≤ ε / ‖x k‖ := div_le_div_of_nonneg_right hdiff hxpos.le
      have hZmul := mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg Z)
      rw [show f (x k) * (-(Z : ℝ) / ‖x k‖) = -((Z : ℝ) * (f (x k) / ‖x k‖)) by ring,
        show (Z : ℝ) * ε / ‖x k‖ = (Z : ℝ) * (ε / ‖x k‖) by ring]
      linarith
  have hsum_nuc := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hnuc_k k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ k : Fin N, (Z : ℝ) * ε / ‖x k‖ =
      (Z : ℝ) * ε * ∑ k : Fin N, 1 / ‖x k‖ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring] at hsum_nuc
  have hcoeff1 : (Z : ℝ) ≤ ((N : ℝ) - 1) / 2 := by
    have : (2 * Z + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcoeff2 : ((N : ℝ) - 1) / (2 * M) ≤ ε₀ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (N : ℝ) ≤ M * ε₀ := by rwa [div_le_iff₀ hε₀] at hM_big
    linarith
  have hsum_m_nn : 0 ≤ ∑ k : Fin N, M / (r (x k) + M) := Finset.sum_nonneg fun k _ => by positivity
  have hsum_f_nn : 0 ≤ ∑ k : Fin N, f (x k) := Finset.sum_nonneg fun k _ => hf_nn _
  have hterm_m := mul_le_mul_of_nonneg_right hcoeff1 hsum_m_nn
  have hterm_f := mul_le_mul_of_nonneg_right hcoeff2 hsum_f_nn
  have hsplit_main :
      ∑ k : Fin N, f (x k) * (-(Z : ℝ) / ‖x k‖ + ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) =
      (∑ k : Fin N, f (x k) * (-(Z : ℝ) / ‖x k‖)) +
      (∑ k : Fin N, f (x k) * ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
  rw [hsplit_main]
  have hnuc' : -(Z : ℝ) * ∑ k : Fin N, M / (r (x k) + M) - (Z : ℝ) * ε * ∑ k : Fin N, 1 / ‖x k‖ ≤
      ∑ k : Fin N, f (x k) * (-(Z : ℝ) / ‖x k‖) := hsum_nuc
  linarith [hnuc', hsum_mid, hterm_m, hterm_f, mul_nonneg hε₀.le hsum_f_nn]


/-- Slice `C¹_c` properties for `x' ↦ h (k.insertNth y x')`. -/
lemma slice_insertNth_cd_cs {n : ℕ} (k : Fin (n + 1)) (y : E3) {h : (Fin (n + 1) → E3) → ℂ}
    (hh : ContDiff ℝ 1 h) (hcs : HasCompactSupport h) :
    ContDiff ℝ 1 (fun x' : Fin n → E3 => h (k.insertNth y x')) ∧
      HasCompactSupport (fun x' : Fin n → E3 => h (k.insertNth y x')) := by
  have hL_cd : ContDiff ℝ 1 (fun x' : Fin n → E3 => (k.insertNth y x' : Fin (n + 1) → E3)) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = k
    · subst hj; simpa [Fin.insertNth_apply_same] using contDiff_const
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      have hfun : (fun x' : Fin n → E3 => (k.insertNth y x' : Fin (n + 1) → E3) (k.succAbove i)) =
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i) := by
        ext x'; simp [Fin.insertNth_apply_succAbove]
      rw [hfun]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E3) i).contDiff
  refine ⟨hh.comp hL_cd, ?_⟩
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → E3)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → E3) R) fun x' hx' => ?_
  have hmem := hR (subset_tsupport h hx')
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  refine (pi_norm_le_iff_of_nonneg (by
    have := norm_nonneg (k.insertNth y x' : Fin (n + 1) → E3); linarith)).mpr fun i => ?_
  calc ‖x' i‖ = ‖(k.insertNth y x' : Fin (n + 1) → E3) (k.succAbove i)‖ := by simp [Fin.insertNth_apply_succAbove]
    _ ≤ ‖(k.insertNth y x' : Fin (n + 1) → E3)‖ := norm_le_pi_norm (k.insertNth y x' : Fin (n + 1) → E3) _
    _ ≤ R := hmem

/-- The diagonal `{x : Fin N → E3 | x i = x k}` (`i ≠ k`) has Lebesgue measure zero. -/
lemma measure_diag_eq_zero {N : ℕ} {i k : Fin N} (hik : i ≠ k) :
    (volume : Measure (Fin N → E3)) {x | x i = x k} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hik.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    let mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E3) i
    have hpre : {x : Fin (n + 1) → E3 | x i = x k} = e ⁻¹' {p : E3 × (Fin n → E3) | p.1 = p.2 k'} := by
      ext x; simp [e, Fin.removeNth_apply, hk']
    have hs_meas : MeasurableSet {p : E3 × (Fin n → E3) | p.1 = p.2 k'} :=
      (isClosed_eq (continuous_fst : Continuous fun p : E3 × (Fin n → E3) => p.1)
        ((continuous_apply k').comp continuous_snd)).measurableSet
    rw [hpre, mp.measure_preimage (s := {p : E3 × (Fin n → E3) | p.1 = p.2 k'}) hs_meas.nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs_meas]
    have h0 : ∀ x' : Fin n → E3, volume {y : E3 | y = x' k'} = 0 := fun x' =>
      MeasureTheory.measure_singleton (x' k')
    simp [h0]

/-- Slicing an `(n + 1)`-electron admissible function at `(k, s_k, y)` produces an `n`-electron
admissible function whose energy is bounded below by `atomEnergy n Z * normSq`. -/
lemma slice_energy_ge {n Z : ℕ} (k : Fin (n + 1)) (sk : Fin 2) (y : E3)
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ) :
    let φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ := fun s' x' =>
      ψ (k.insertNth sk s') (k.insertNth y x')
    atomEnergy n Z * normSq φ ≤
      kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ := by
  intro φ
  have hφ_adm : Admissible φ := by
    refine ⟨fun s' => slice_insertNth_cd_cs k y (hψ.1 (k.insertNth sk s')).1
        (hψ.1 (k.insertNth sk s')).2, fun τ s' x' => ?_⟩
    -- Embed `τ` fixing `k` via `(cycleRange k)⁻¹ * embedZero τ * cycleRange k`
    let ρ : Equiv.Perm (Fin (n + 1)) := (Fin.cycleRange k).symm * embedZero τ * Fin.cycleRange k
    have hρk : ρ k = k := by
      simp [ρ, embedZero, Equiv.Perm.decomposeFin_symm_apply_zero]
    have hρsa : ∀ i : Fin n, ρ (k.succAbove i) = k.succAbove (τ i) := by
      intro i
      change (Fin.cycleRange k).symm (embedZero τ (Fin.cycleRange k (k.succAbove i))) = k.succAbove (τ i)
      rw [Fin.cycleRange_succAbove]
      dsimp only [embedZero]
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, Fin.cycleRange_symm_succ]
    have hsign : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
      have hsymm : Equiv.Perm.sign (Fin.cycleRange k).symm = Equiv.Perm.sign (Fin.cycleRange k) :=
        Equiv.Perm.sign_inv (Fin.cycleRange k)
      have hsq : Equiv.Perm.sign (Fin.cycleRange k) * Equiv.Perm.sign (Fin.cycleRange k) = 1 :=
        Int.units_mul_self _
      simp only [ρ, map_mul, hsymm, sign_embedZero]
      rw [mul_comm (Equiv.Perm.sign (Fin.cycleRange k)) (Equiv.Perm.sign τ), mul_assoc, hsq, mul_one]
    have hs_eq : (k.insertNth sk s') ∘ ρ = k.insertNth sk (s' ∘ τ) := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [hρk, Fin.insertNth_apply_same]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [hρsa i, Fin.insertNth_apply_succAbove]
    have hx_eq : (k.insertNth y x') ∘ ρ = k.insertNth y (x' ∘ τ) := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [hρk, Fin.insertNth_apply_same]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [hρsa i, Fin.insertNth_apply_succAbove]
    have hanti := hψ.2 ρ (k.insertNth sk s') (k.insertNth y x')
    rw [hs_eq, hx_eq, hsign] at hanti
    exact hanti
  have hns_nn : 0 ≤ normSq φ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  by_cases hz : normSq φ = 0
  · have hae_zero : ∀ s', (fun x' => ‖φ s' x'‖ ^ 2) =ᵐ[volume] 0 := by
      intro s'
      have hs0 : ∫ x', ‖φ s' x'‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun s'' => ∫ x', ‖φ s'' x'‖ ^ 2)
          (fun s'' _ => integral_nonneg fun _ => sq_nonneg _)
          (Finset.mem_univ s')
        have hnn : 0 ≤ ∫ x', ‖φ s' x'‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        unfold normSq at hz
        linarith
      exact (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (integrable_norm_sq_and_grad (hφ_adm.1 s').1 (hφ_adm.1 s').2).1).mp hs0
    have hφ_zero : ∀ s' x', φ s' x' = 0 := by
      intro s' x'
      have hcont : Continuous (fun x' => ‖φ s' x'‖ ^ 2) := (hφ_adm.1 s').1.continuous.norm.pow 2
      have hae' : (fun x' => ‖φ s' x'‖ ^ 2) =ᵐ[volume] fun _ => (0 : ℝ) := hae_zero s'
      have hae_u : (fun x' => ‖φ s' x'‖ ^ 2) =ᵐ[volume.restrict Set.univ] fun _ => (0 : ℝ) := by
        rwa [MeasureTheory.Measure.restrict_univ]
      have := (MeasureTheory.Measure.eqOn_open_of_ae_eq hae_u isOpen_univ
        hcont.continuousOn continuousOn_const) (Set.mem_univ x')
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (φ s' x')])
    have hk0 : kinetic φ = 0 := by
      unfold kinetic
      refine Finset.sum_eq_zero fun s' _ => ?_
      have : φ s' = 0 := funext (hφ_zero s')
      simp [this]
    have hp0 : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ = 0 := by
      unfold potential
      refine Finset.sum_eq_zero fun s' _ => ?_
      have : ∀ x', φ s' x' = 0 := hφ_zero s'
      simp [this]
    rw [hz, hk0, hp0]; simp
  · have hpos : 0 < normSq φ := lt_of_le_of_ne hns_nn (Ne.symm hz)
    have hle := csInf_le (atomEnergy_bddBelow n Z) ⟨φ, hφ_adm, hz, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

set_option maxHeartbeats 3200000 in
/-- Part 2 (Lieb 1984): `1 ≤ Z → 2 * Z ≤ n → atomEnergy n Z ≤ atomEnergy (n + 1) Z`. -/
lemma atomEnergy_le_succ_of_two_mul_le (Z n : ℕ) (hZ : 1 ≤ Z) (h2Z : 2 * Z ≤ n) :
    atomEnergy n Z ≤ atomEnergy (n + 1) Z := by
  by_contra hlt
  push Not at hlt
  set N := n + 1
  set En := atomEnergy n Z
  set EN := atomEnergy N Z
  set ε₀ := En - EN
  have hε₀ : 0 < ε₀ := sub_pos.mpr hlt
  have hN_ge : 2 * Z + 1 ≤ N := by omega
  have hEN_le_zero : EN ≤ 0 := by
    have aux : ∀ k : ℕ, atomEnergy k Z ≤ 0 := by
      intro k; induction k with
      | zero => rw [atomEnergy_zero]
      | succ k ih => exact (atomEnergy_succ_le Z k).trans ih
    exact aux N
  have hEN_ge : -((N : ℝ) * (Z : ℝ) ^ 2) ≤ EN := by
    obtain ⟨ψ₀, hψ₀, hne₀⟩ := exists_admissible N
    refine le_csInf ⟨_, ψ₀, hψ₀, hne₀, rfl⟩ ?_
    rintro _ ⟨ψ, hψ, hne, rfl⟩
    have hpos : 0 < normSq ψ := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hne.symm
    have hkin_nn : 0 ≤ kinetic ψ :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [le_div_iff₀ hpos]
    linarith [energy_lower_bound (Z := Z) hψ.1]
  -- Fix explicit constants `M`, `K₀`, `ρ`, `c₀`, `C_top`, `t`, `ε`, `δ`
  let M : ℝ := 2 * (N : ℝ) / ε₀
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_big : (N : ℝ) / ε₀ ≤ M := by
    dsimp only [M]
    have : 2 * (N : ℝ) / ε₀ = 2 * ((N : ℝ) / ε₀) := by ring
    rw [this]; linarith [div_pos (show (0 : ℝ) < N by positivity) hε₀]
  let K₀ : ℝ := 2 * (1 + (N : ℝ) * (Z : ℝ) ^ 2)
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  let ρ : ℝ := 1 / (8 * Real.sqrt (K₀ + 1))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  let c₀ : ℝ := (1 / 2 : ℝ) * (M * ρ / (ρ + M))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let C_nuc : ℝ := (N : ℝ) * (2 * K₀ + 2 * (Z : ℝ) ^ 2)
  let C_rep : ℝ := (N : ℝ) * (N : ℝ) * (K₀ + 1)
  let C_top : ℝ := 3 * (N : ℝ) + 2 * ((N : ℝ) * M) ^ 2 * K₀ +
    ((N : ℝ) * M) ^ 2 * C_rep + (N : ℝ) * (Z : ℝ) ^ 2 * ((N : ℝ) * M) ^ 2
  have hC_top_nn : 0 ≤ C_top := by dsimp only [C_top, C_rep]; positivity
  let t : ℝ := min (1 / (2 * (N : ℝ) * M)) (ε₀ * c₀ / (4 * (C_top + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_small : t * ((N : ℝ) * M) ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (N : ℝ) * M) := min_le_left _ _
    calc t * ((N : ℝ) * M) ≤ (1 / (2 * (N : ℝ) * M)) * ((N : ℝ) * M) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [show (N : ℝ) ≠ 0 by positivity, hM_pos.ne']
  have ht_top : t * C_top ≤ ε₀ * c₀ / 4 := by
    have h2 : t ≤ ε₀ * c₀ / (4 * (C_top + 1)) := min_le_right _ _
    calc t * C_top ≤ (ε₀ * c₀ / (4 * (C_top + 1))) * C_top :=
          mul_le_mul_of_nonneg_right h2 hC_top_nn
      _ ≤ ε₀ * c₀ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos hε₀ hc₀_pos]
  let ε : ℝ := min ρ (ε₀ * c₀ / (8 * ((Z : ℝ) * C_nuc + 1)))
  have hε_pos : 0 < ε := lt_min hρ_pos (by positivity)
  have hε_le_ρ : ε ≤ ρ := min_le_left _ _
  have hε_err : (Z : ℝ) * ε * C_nuc ≤ ε₀ * c₀ / 8 := by
    have h2 : ε ≤ ε₀ * c₀ / (8 * ((Z : ℝ) * C_nuc + 1)) := min_le_right _ _
    have hZn_nn : 0 ≤ (Z : ℝ) * C_nuc := by dsimp only [C_nuc]; positivity
    calc (Z : ℝ) * ε * C_nuc = ε * ((Z : ℝ) * C_nuc) := by ring
      _ ≤ (ε₀ * c₀ / (8 * ((Z : ℝ) * C_nuc + 1))) * ((Z : ℝ) * C_nuc) :=
          mul_le_mul_of_nonneg_right h2 hZn_nn
      _ ≤ ε₀ * c₀ / 8 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos hε₀ hc₀_pos]
  let δ : ℝ := min 1 (t * ε₀ * c₀ / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  -- Pick admissible `ψ` with `Q(ψ) / normSq ψ < EN + δ`, then normalize to `normSq ψ = 1`
  obtain ⟨ψ₀, hψ₀, hne₀⟩ := exists_admissible N
  have hex_lt : ∃ e ∈ {e | ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ},
      e < EN + δ :=
    exists_lt_of_csInf_lt ⟨_, ψ₀, hψ₀, hne₀, rfl⟩
      (show sInf _ < EN + δ by change EN < EN + δ; linarith)
  obtain ⟨_, ⟨ψ₁, hψ₁_adm, hψ₁_ne, rfl⟩, hψ₁_lt⟩ := hex_lt
  have hψ₁_pos : 0 < normSq ψ₁ := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hψ₁_ne.symm
  let sc : ℝ := (Real.sqrt (normSq ψ₁))⁻¹
  have hsc_pos : 0 < sc := by dsimp only [sc]; positivity
  let ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ := fun s x => (sc : ℂ) * ψ₁ s x
  have hψ_adm : Admissible ψ := by
    refine ⟨fun s => ⟨contDiff_const.mul (hψ₁_adm.1 s).1, (hψ₁_adm.1 s).2.mul_left⟩,
      fun σ s x => by dsimp only [ψ]; rw [hψ₁_adm.2 σ s x]; ring⟩
  have hnorm_sc : ∀ s x, ‖ψ s x‖ ^ 2 = sc ^ 2 * ‖ψ₁ s x‖ ^ 2 := fun s x => by
    dsimp only [ψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hψ_norm : normSq ψ = 1 := by
    unfold normSq; simp_rw [hnorm_sc, integral_const_mul, ← Finset.mul_sum]
    change sc ^ 2 * normSq ψ₁ = 1
    dsimp only [sc]; rw [inv_pow, Real.sq_sqrt hψ₁_pos.le, inv_mul_cancel₀ hψ₁_pos.ne']
  have hψ_kin : kinetic ψ = sc ^ 2 * kinetic ψ₁ := by
    unfold kinetic
    have hfd : ∀ s x i a, ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 =
        sc ^ 2 * ‖fderiv ℝ (ψ₁ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 := by
      intro s x i a
      have hf : fderiv ℝ (ψ s) x = (sc : ℂ) • fderiv ℝ (ψ₁ s) x := by
        have := ((hψ₁_adm.1 s).1.differentiable one_ne_zero x).hasFDerivAt.const_mul (sc : ℂ)
        exact this.fderiv
      rw [hf, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hfd, ← Finset.mul_sum]
    have : ∀ s, ∫ x, (1 / 2 : ℝ) * (sc ^ 2 * ∑ i, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ₁ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =
        sc ^ 2 * ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ₁ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 := fun s => by
      rw [← integral_const_mul]; congr 1; ext x; ring
    simp_rw [this, ← Finset.mul_sum]
  have hψ_pot : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ =
      sc ^ 2 * potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ₁ := by
    unfold potential
    have : ∀ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2 =
        sc ^ 2 * ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ₁ s x‖ ^ 2 := fun s => by
      rw [← integral_const_mul]; congr 1; ext x; rw [hnorm_sc]; ring
    simp_rw [this, ← Finset.mul_sum]
  have hQψ_lt : kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ < EN + δ := by
    rw [hψ_kin, hψ_pot, ← mul_add]
    have hsc2 : sc ^ 2 = (normSq ψ₁)⁻¹ := by dsimp only [sc]; rw [inv_pow, Real.sq_sqrt hψ₁_pos.le]
    rw [hsc2, ← div_eq_inv_mul]; exact hψ₁_lt
  have hkin_le : kinetic ψ ≤ K₀ := by
    have hlb := energy_lower_bound (Z := Z) hψ_adm.1
    rw [hψ_norm] at hlb
    have : δ ≤ 1 := min_le_left _ _
    dsimp only [K₀]; linarith
  -- Bound `∑ s, ∑ k, ∫ ‖ψ s x‖² / ‖x k‖ ≤ C_nuc` and `∑ s, ∑_{i<k} ∫ ‖ψ s x‖² / dist ≤ C_rep`
  have hnuc_tot : ∑ s, ∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖ ≤ C_nuc := by
    have h1 : ∀ s, ∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖ ≤
        (1 / 2 : ℝ) * (∑ k : Fin N, ∫ x, ∑ a : Fin 3, npd k a (ψ s) x ^ 2) +
          (1 / 2 : ℝ) * (N : ℝ) * (∫ x, ‖ψ s x‖ ^ 2) := by
      intro s
      calc ∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖
          ≤ ∑ k : Fin N, ((1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd k a (ψ s) x ^ 2) +
              (1 / 2 : ℝ) * (∫ x, ‖ψ s x‖ ^ 2)) :=
            Finset.sum_le_sum fun k _ => by
              have hb := (n_electron_nucleus_bound k (hψ_adm.1 s).1 (hψ_adm.1 s).2 zero_le_one).2
              simpa using hb
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hkin_sum : ∑ s, ∑ k : Fin N, ∫ x, ∑ a : Fin 3, npd k a (ψ s) x ^ 2 = 2 * kinetic ψ := by
      unfold kinetic
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]
      have hfi := integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
        (f := fun k x => ∑ a : Fin 3, npd k a (ψ s) x ^ 2)
        (fun k _ => (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 k)
      change ∑ k : Fin N, ∫ x, ∑ a : Fin 3, npd k a (ψ s) x ^ 2 =
        2 * ((1 / 2 : ℝ) * ∫ x, ∑ k : Fin N, ∑ a : Fin 3, npd k a (ψ s) x ^ 2)
      rw [hfi]; ring
    rw [hkin_sum] at hsum
    change ∑ s, ∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖ ≤ _
    have hn_eq : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 = 1 := hψ_norm
    rw [hn_eq] at hsum
    dsimp only [C_nuc]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hZ1 : (1 : ℝ) ≤ (Z : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ Z ^ 2)
    nlinarith
  have hrep_tot : ∑ s, ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then ∫ x, ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0) ≤ C_rep := by
    have h1 : ∀ s, ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then ∫ x, ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0) ≤
        (N : ℝ) * ((1 / 2 : ℝ) * (∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
          (1 / 2 : ℝ) * (N : ℝ) * (∫ x, ‖ψ s x‖ ^ 2)) := by
      intro s
      calc ∑ i : Fin N, ∑ j : Fin N, (if i < j then ∫ x, ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0)
          ≤ ∑ i : Fin N, ∑ _j : Fin N, ((1 / 2 : ℝ) * (∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2) +
              (1 / 2 : ℝ) * (∫ x, ‖ψ s x‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              by_cases hij : i < j
              · simp only [hij, if_true]; exact (n_electron_pair_bound (ne_of_lt hij) (hψ_adm.1 s).1 (hψ_adm.1 s).2).2
              · simp only [hij, if_false]
                have ha : 0 ≤ ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 :=
                  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
                have hb : 0 ≤ ∫ x, ‖ψ s x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
                positivity
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, Finset.sum_add_distrib]
            ring
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hkin_sum : ∑ s, ∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 = 2 * kinetic ψ := by
      unfold kinetic; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]
      have hfi := integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
        (f := fun i x => ∑ a : Fin 3, npd i a (ψ s) x ^ 2)
        (fun i _ => (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 i)
      change ∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 =
        2 * ((1 / 2 : ℝ) * ∫ x, ∑ i : Fin N, ∑ a : Fin 3, npd i a (ψ s) x ^ 2)
      rw [hfi]; ring
    rw [hkin_sum] at hsum
    have hn_eq : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 = 1 := hψ_norm
    rw [hn_eq] at hsum
    dsimp only [C_rep]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    calc ∑ s, ∑ i : Fin N, ∑ j : Fin N, (if i < j then ∫ x, ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0)
        ≤ (N : ℝ) * ((1 / 2 : ℝ) * (2 * kinetic ψ) + (1 / 2 : ℝ) * (N : ℝ) * 1) := hsum
      _ = (N : ℝ) * (kinetic ψ + (N : ℝ) / 2) := by ring
      _ ≤ (N : ℝ) * (K₀ + (N : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hN_nn
      _ ≤ (N : ℝ) * ((N : ℝ) * (K₀ + 1)) := mul_le_mul_of_nonneg_left (by
          have : 0 ≤ ((N : ℝ) - 1) * K₀ := mul_nonneg (by linarith) hK₀_pos.le
          linarith) hN_nn
      _ = (N : ℝ) * (N : ℝ) * (K₀ + 1) := by ring
  -- Define regularized radial weight `f` and symmetric sum `F(x) = ∑_k f(x k)`
  let r : E3 → ℝ := fun y => Real.sqrt (‖y‖ ^ 2 + ε ^ 2)
  let f : E3 → ℝ := fun y => M * r y / (r y + M)
  let F : (Fin N → E3) → ℝ := fun x => ∑ k : Fin N, f (x k)
  have hr_pos : ∀ y, 0 < r y := fun y => Real.sqrt_pos.mpr (by positivity)
  have hf_nn : ∀ y, 0 ≤ f y := fun y => by dsimp only [f]; positivity
  have hf_le_M : ∀ y, f y ≤ M := fun y => by
    dsimp only [f]; rw [div_le_iff₀ (by linarith [hr_pos y])]; nlinarith [hr_pos y]
  have hF_nn : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun k _ => hf_nn _
  have hF_le : ∀ x, F x ≤ (N : ℝ) * M := fun x => by
    calc ∑ k : Fin N, f (x k) ≤ ∑ _k : Fin N, M := Finset.sum_le_sum fun k _ => hf_le_M _
      _ = (N : ℝ) * M := by simp
  have hr_cd : ContDiff ℝ 1 r := by
    have hns : ContDiff ℝ 1 (fun y : E3 => ‖y‖ ^ 2 + ε ^ 2) := by
      have : (fun y : E3 => ‖y‖ ^ 2 + ε ^ 2) = fun y => (∑ a : Fin 3, (y a) ^ 2) + ε ^ 2 := by
        ext y; rw [EuclideanSpace.real_norm_sq_eq]
      rw [this]
      exact (ContDiff.sum fun a _ => ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.pow 2)).add contDiff_const
    exact hns.sqrt fun y => by positivity
  have hf_cd : ContDiff ℝ 1 f :=
    (contDiff_const.mul hr_cd).div (hr_cd.add contDiff_const) fun y => by linarith [hr_pos y]
  have hF_cd : ContDiff ℝ 1 F := ContDiff.sum fun k _ => hf_cd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).contDiff)
  have hF_sym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → E3), F (x ∘ σ) = F x := fun σ x =>
    Equiv.sum_comp σ (fun k => f (x k))
  have hpd_F : ∀ x (j : Fin N) (a : Fin 3), |fderiv ℝ F x (Pi.single j (eVec a))| ≤ 1 := by
    intro x j a
    have hsum_fd : fderiv ℝ F x = ∑ k : Fin N, fderiv ℝ (fun z : Fin N → E3 => f (z k)) x :=
      fderiv_fun_sum fun k _ => (hf_cd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).contDiff)).differentiable one_ne_zero x
    rw [hsum_fd, sum_apply]
    have hterm : ∀ k : Fin N, fderiv ℝ (fun z : Fin N → E3 => f (z k)) x (Pi.single j (eVec a)) =
        if k = j then fderiv ℝ f (x j) (eVec a) else 0 := by
      intro k
      have hcomp := (hf_cd.differentiable one_ne_zero (x k)).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).hasFDerivAt)
      have hv := congrArg (fun T => T (Pi.single j (eVec a))) hcomp.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hv
      by_cases hkj : k = j
      · subst hkj
        change (fderiv ℝ (fun z => f (z k)) x) (Pi.single k (eVec a)) = _
        simpa [Function.comp_def] using hv
      · simp [hkj] at hv ⊢; exact hv
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    -- Compute `fderiv ℝ f (x j) (eVec a) = (M / (r + M))² * (x j a / r)`
    have h1 : HasDerivAt (fun u : ℝ => f (x j + u • eVec a)) (fderiv ℝ f (x j) (eVec a)) 0 :=
      hasDerivAt_line hf_cd (x j) (eVec a)
    have hdr : HasDerivAt (fun u : ℝ => r (x j + u • eVec a)) (x j a / r (x j)) 0 := by
      have hns : ∀ u : ℝ, ‖x j + u • eVec a‖ ^ 2 + ε ^ 2 = (‖x j‖ ^ 2 + ε ^ 2) + 2 * x j a * u + u ^ 2 := by
        intro u; rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        rw [← Finset.add_sum_erase Finset.univ (fun b => ((x j + u • eVec a) b) ^ 2) (Finset.mem_univ a),
          ← Finset.add_sum_erase Finset.univ (fun b => (x j b) ^ 2) (Finset.mem_univ a)]
        have hr' : ∑ b ∈ Finset.univ.erase a, ((x j + u • eVec a) b) ^ 2 =
            ∑ b ∈ Finset.univ.erase a, (x j b) ^ 2 :=
          Finset.sum_congr rfl fun b hb => by simp [eVec, Finset.ne_of_mem_erase hb]
        rw [hr', show (x j + u • eVec a) a = x j a + u by simp [eVec]]; ring
      have hpoly : HasDerivAt (fun u : ℝ => (‖x j‖ ^ 2 + ε ^ 2) + 2 * x j a * u + u ^ 2) (2 * x j a) 0 := by
        have ha : HasDerivAt (fun u : ℝ => (‖x j‖ ^ 2 + ε ^ 2) + 2 * x j a * u) (2 * x j a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x j a)).const_add (‖x j‖ ^ 2 + ε ^ 2)
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2) 0 (0 : ℝ) := by simpa using hasDerivAt_pow 2 (0 : ℝ)
        simpa [Pi.add_def] using ha.add hsq
      have hc : HasDerivAt (fun u : ℝ => r (x j + u • eVec a))
          (1 / (2 * Real.sqrt (‖x j‖ ^ 2 + ε ^ 2 + 2 * x j a * 0 + 0 ^ 2)) * (2 * x j a)) 0 :=
        ((Real.hasDerivAt_sqrt (by simp; positivity : ‖x j‖ ^ 2 + ε ^ 2 + 2 * x j a * 0 + 0 ^ 2 ≠ 0)).comp (0 : ℝ) hpoly).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => by dsimp only [Function.comp_apply, r]; rw [hns u])
      refine hc.congr_deriv ?_
      have hr0 : Real.sqrt (‖x j‖ ^ 2 + ε ^ 2 + 2 * x j a * 0 + 0 ^ 2) = r (x j) := by simp [r]
      rw [hr0]; field_simp [(hr_pos (x j)).ne']
    have hdiv := (hdr.const_mul M).div (hdr.add_const M) (by simp; linarith [hr_pos (x j)])
    have heq := (by simpa [Function.comp_def] using h1 :
      HasDerivAt (fun u : ℝ => f (x j + u • eVec a)) (fderiv ℝ f (x j) (eVec a)) 0).unique hdiv
    rw [heq]; simp only [zero_smul, add_zero]
    have hval : (M * (x j a / r (x j)) * (r (x j) + M) - M * r (x j) * (x j a / r (x j))) /
        (r (x j) + M) ^ 2 = (M / (r (x j) + M)) ^ 2 * (x j a / r (x j)) := by
      field_simp [(hr_pos (x j)).ne', show r (x j) + M ≠ 0 by linarith [hr_pos (x j)]]; ring
    rw [hval, abs_mul, abs_pow, abs_div, abs_of_pos hM_pos, abs_of_pos (by linarith [hr_pos (x j)]),
      abs_div, abs_of_pos (hr_pos (x j))]
    have h1' : (M / (r (x j) + M)) ^ 2 ≤ 1 := by
      have : M / (r (x j) + M) ≤ 1 := (div_le_one (by linarith [hr_pos (x j)])).mpr (by linarith [hr_pos (x j)])
      nlinarith [div_nonneg hM_pos.le (by linarith [hr_pos (x j)] : 0 ≤ r (x j) + M)]
    have h2' : |x j a| / r (x j) ≤ 1 := by
      rw [div_le_one (hr_pos (x j))]
      have : |x j a| ≤ ‖x j‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x j) a
      have : ‖x j‖ ≤ r (x j) := by
        calc ‖x j‖ = Real.sqrt (‖x j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ r (x j) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      linarith
    nlinarith [show 0 ≤ |x j a| / r (x j) by positivity]
  -- Lower bound `⟨F ψ, ψ⟩ ≥ c₀` via regularized 3D Hardy on electron `0`
  let IP : ℝ := ∑ s, ∫ x, F x * ‖ψ s x‖ ^ 2
  have hIP_ge : c₀ ≤ IP := by
    have h0 : ∑ s, ∫ x, f (x 0) * ‖ψ s x‖ ^ 2 ≤ IP :=
      Finset.sum_le_sum fun s _ => integral_mono
        (((hf_cd.continuous.comp (continuous_apply 0)).mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
            subset_tsupport (ψ s) fun h0 => hx (by simp [h0])))
        ((hF_cd.continuous.mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
            subset_tsupport (ψ s) fun h0 => hx (by simp [h0])))
        fun x => mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun k _ => hf_nn (x k)) (Finset.mem_univ (0 : Fin N))) (sq_nonneg _)
    have hpt_ball : ∀ s x,
        ‖ψ s x‖ ^ 2 ≤ 2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) +
          ((ρ + M) / (M * ρ)) * (f (x 0) * ‖ψ s x‖ ^ 2) := by
      intro s x
      by_cases hle : ‖x 0‖ ≤ ρ
      · have hd : ‖x 0‖ ^ 2 + ε ^ 2 ≤ 2 * ρ ^ 2 := by
          nlinarith [norm_nonneg (x 0), hε_le_ρ]
        have h1 : 1 ≤ 2 * ρ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2) :=
          (one_le_div (by positivity)).mpr hd
        have h2 : 0 ≤ ((ρ + M) / (M * ρ)) * (f (x 0) * ‖ψ s x‖ ^ 2) := by
          have := hf_nn (x 0); positivity
        nlinarith [sq_nonneg ‖ψ s x‖, show 2 * ρ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2) * ‖ψ s x‖ ^ 2 =
          2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) by ring]
      · push Not at hle
        have hr_gt : ρ ≤ r (x 0) := by
          calc ρ ≤ ‖x 0‖ := hle.le
            _ = Real.sqrt (‖x 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ r (x 0) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hf_ge : M * ρ / (ρ + M) ≤ f (x 0) := by
          dsimp only [f]
          rw [div_le_div_iff₀ (by positivity) (by linarith [hr_pos (x 0)])]
          have hfac : M * r (x 0) * (ρ + M) - M * ρ * (r (x 0) + M) = M ^ 2 * (r (x 0) - ρ) := by ring
          linarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hr_gt)]
        have h1 : 1 ≤ ((ρ + M) / (M * ρ)) * f (x 0) := by
          have := mul_le_mul_of_nonneg_left hf_ge (by positivity : 0 ≤ (ρ + M) / (M * ρ))
          have heq : (ρ + M) / (M * ρ) * (M * ρ / (ρ + M)) = 1 := by
            field_simp [hM_pos.ne', hρ_pos.ne', show ρ + M ≠ 0 by positivity]
          linarith
        have h2 : 0 ≤ 2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) := by positivity
        nlinarith [sq_nonneg ‖ψ s x‖]
    have hsum_ball : 1 ≤ 2 * ρ ^ 2 * (∑ s, ∫ x, ‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) +
        ((ρ + M) / (M * ρ)) * ∑ s, ∫ x, f (x 0) * ‖ψ s x‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => integral_mono
        (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
        (((((hψ_adm.1 s).1.continuous.norm.pow 2).div (((continuous_apply 0).norm.pow 2).add continuous_const)
          (fun x => (show 0 < ‖x 0‖ ^ 2 + ε ^ 2 by positivity).ne')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
            subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))).const_mul (2 * ρ ^ 2) |>.add
         (((hf_cd.continuous.comp (continuous_apply 0)).mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
            subset_tsupport (ψ s) fun h0 => hx (by simp [h0])) |>.const_mul ((ρ + M) / (M * ρ))))
        (hpt_ball s)
      have heq_r : ∀ s, ∫ x, (2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) +
          ((ρ + M) / (M * ρ)) * (f (x 0) * ‖ψ s x‖ ^ 2)) =
          2 * ρ ^ 2 * (∫ x, ‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) +
          ((ρ + M) / (M * ρ)) * (∫ x, f (x 0) * ‖ψ s x‖ ^ 2) := fun s => by
        have hA : Integrable (fun x => 2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2))) volume := ((((hψ_adm.1 s).1.continuous.norm.pow 2).div (((continuous_apply 0).norm.pow 2).add continuous_const)
            (fun x => (show 0 < ‖x 0‖ ^ 2 + ε ^ 2 by positivity).ne')).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
              subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))).const_mul (2 * ρ ^ 2)
        have hB : Integrable (fun x => ((ρ + M) / (M * ρ)) * (f (x 0) * ‖ψ s x‖ ^ 2)) volume := (((hf_cd.continuous.comp (continuous_apply 0)).mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
              subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))).const_mul ((ρ + M) / (M * ρ))
        have hsum_fn : (fun x => 2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) +
            ((ρ + M) / (M * ρ)) * (f (x 0) * ‖ψ s x‖ ^ 2)) =
            (fun x => 2 * ρ ^ 2 * (‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2))) +
            (fun x => ((ρ + M) / (M * ρ)) * (f (x 0) * ‖ψ s x‖ ^ 2)) := rfl
        rw [integral_add hA hB, integral_const_mul, integral_const_mul]
      /-
          (((((hψ_adm.1 s).1.continuous.norm.pow 2).div (((continuous_apply 0).norm.pow 2).add continuous_const)
            (fun x => (show 0 < ‖x 0‖ ^ 2 + ε ^ 2 by positivity).ne')).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
              subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))).const_mul _)
          (((hf_cd.continuous.comp (continuous_apply 0)).mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
              subset_tsupport (ψ s) fun h0 => hx (by simp [h0])) |>.const_mul _),
          integral_const_mul, integral_const_mul] -/
      have h1_rw : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 ≤
          ∑ s, (2 * ρ ^ 2 * (∫ x, ‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2)) +
            ((ρ + M) / (M * ρ)) * (∫ x, f (x 0) * ‖ψ s x‖ ^ 2)) :=
        h1.trans_eq (Finset.sum_congr rfl fun s _ => by
          dsimp only [Pi.add_apply]
          exact heq_r s)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1_rw
      have hn1 : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 = 1 := hψ_norm
      linarith [h1_rw, hn1]
    have hhardy_0 : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 / (‖x 0‖ ^ 2 + ε ^ 2) ≤ 8 * K₀ := by
      have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
        n_electron_reg_hardy (0 : Fin N) (hψ_adm.1 s).1 (hψ_adm.1 s).2 hε_pos
      rw [← Finset.mul_sum] at h1
      have h2 : ∑ s, ∫ x, ∑ a : Fin 3, npd (0 : Fin N) a (ψ s) x ^ 2 ≤ 2 * kinetic ψ := by
        unfold kinetic; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [integral_const_mul]
        have hfi := integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
          (f := fun i x => ∑ a : Fin 3, npd i a (ψ s) x ^ 2)
          (fun i _ => (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 i)
        have hle0 := Finset.single_le_sum (f := fun i : Fin N => ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2)
          (fun i _ => integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg (npd i a (ψ s) x))
          (Finset.mem_univ (0 : Fin N))
        have hsum_eq : ∫ x, ∑ i : Fin N, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 =
            ∑ i : Fin N, ∫ x, ∑ a : Fin 3, npd i a (ψ s) x ^ 2 := hfi
        rw [hsum_eq]; linarith [hle0]
      linarith
    have hsmall : 2 * ρ ^ 2 * (8 * K₀) ≤ 1 / 2 := by
      have hρsq : ρ ^ 2 = 1 / (64 * (K₀ + 1)) := by
        dsimp only [ρ]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hρsq]; rw [show 2 * (1 / (64 * (K₀ + 1))) * (8 * K₀) = K₀ / (4 * (K₀ + 1)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hhalf : (1 / 2 : ℝ) ≤ ((ρ + M) / (M * ρ)) * IP := by
      have := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (ρ + M) / (M * ρ))
      nlinarith [sq_nonneg ρ]
    have hc_eq : c₀ = (M * ρ / (ρ + M)) * (1 / 2 : ℝ) := by dsimp only [c₀]; ring
    rw [hc_eq]
    have := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ M * ρ / (ρ + M))
    have hinv : M * ρ / (ρ + M) * ((ρ + M) / (M * ρ)) = 1 := by
      field_simp [hM_pos.ne', hρ_pos.ne', show ρ + M ≠ 0 by positivity]
    linarith [show M * ρ / (ρ + M) * (((ρ + M) / (M * ρ)) * IP) = IP by rw [← mul_assoc, hinv, one_mul]]
  -- Build trial function `φ = (1 - t * F) * ψ` and `Fψ = F * ψ`
  let Fψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ := fun s x => (F x : ℂ) * ψ s x
  let φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ := fun s x => ((1 - t * F x : ℝ) : ℂ) * ψ s x
  have hFψ_cd_cs : ∀ s, ContDiff ℝ 1 (Fψ s) ∧ HasCompactSupport (Fψ s) := fun s =>
    ⟨(Complex.ofRealCLM.contDiff.comp hF_cd).mul (hψ_adm.1 s).1, (hψ_adm.1 s).2.mul_left⟩
  have hφ_adm : Admissible φ :=
    ⟨fun s => ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul hF_cd))).mul (hψ_adm.1 s).1,
      (hψ_adm.1 s).2.mul_left⟩,
     fun σ s x => by dsimp only [φ]; rw [hF_sym σ x, hψ_adm.2 σ s x]; ring⟩
  have hφ_norm_pos : 0 < normSq φ := by
    have hle : (1 / 4 : ℝ) * normSq ψ ≤ normSq φ := by
      unfold normSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_mono ((integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).1.const_mul _)
        (integrable_norm_sq_and_grad (hφ_adm.1 s).1 (hφ_adm.1 s).2).1 fun x => ?_
      have hge : 1 / 2 ≤ 1 - t * F x := by nlinarith [hF_le x, ht_small]
      have hn : ‖φ s x‖ ^ 2 = (1 - t * F x) ^ 2 * ‖ψ s x‖ ^ 2 := by
        dsimp only [φ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ (1 - t * F x) ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
      rw [hn]; linarith [mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg ‖ψ s x‖)]
    linarith [hψ_norm]
  -- Expand `EN * normSq φ ≤ kinetic φ + potential φ` to get upper bound on `B - EN * IP`
  let B : ℝ := (∑ s, ∫ x, (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
      ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
       (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) +
    (∑ s, ∫ x, F x * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2))
  have hφ_fd : ∀ s x j a, fderiv ℝ (φ s) x (Pi.single j (eVec a)) =
      fderiv ℝ (ψ s) x (Pi.single j (eVec a)) - (t : ℂ) * fderiv ℝ (Fψ s) x (Pi.single j (eVec a)) := by
    intro s x j a
    have heq : φ s = fun y => ψ s y - (t : ℂ) * Fψ s y := by
      ext y; dsimp only [φ, Fψ]; push_cast; ring
    rw [heq]
    have h1 := ((hψ_adm.1 s).1.differentiable one_ne_zero x).hasFDerivAt.sub
      (((hFψ_cd_cs s).1.differentiable one_ne_zero x).hasFDerivAt.const_mul (t : ℂ))
    have hv := congrArg (fun T => T (Pi.single j (eVec a))) h1.fderiv
    simpa [Pi.sub_def, sub_apply, smul_apply] using hv
  have hφ_norm_exp : normSq φ = 1 - 2 * t * IP + t ^ 2 * normSq Fψ := by
    rw [← hψ_norm]; unfold normSq IP
    have hterm : ∀ s, ∫ x, ‖φ s x‖ ^ 2 =
        (∫ x, ‖ψ s x‖ ^ 2) - 2 * t * (∫ x, F x * ‖ψ s x‖ ^ 2) + t ^ 2 * (∫ x, ‖Fψ s x‖ ^ 2) := by
      intro s
      have hpt : ∀ x, ‖φ s x‖ ^ 2 = ‖ψ s x‖ ^ 2 - 2 * t * (F x * ‖ψ s x‖ ^ 2) + t ^ 2 * ‖Fψ s x‖ ^ 2 := by
        intro x
        have h1 : ‖φ s x‖ ^ 2 = (1 - t * F x) ^ 2 * ‖ψ s x‖ ^ 2 := by
          dsimp only [φ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h2 : ‖Fψ s x‖ ^ 2 = F x ^ 2 * ‖ψ s x‖ ^ 2 := by
          dsimp only [Fψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h1, h2]; ring
      have hI1 := (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
      have hI2 : Integrable (fun x => F x * ‖ψ s x‖ ^ 2) volume :=
        (hF_cd.continuous.mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
            subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))
      have hI3 := (integrable_norm_sq_and_grad (hFψ_cd_cs s).1 (hFψ_cd_cs s).2).1
      simp_rw [hpt]
      have hsub_i := hI1.sub (hI2.const_mul (2 * t))
      have hadd_i := integral_add hsub_i (hI3.const_mul (t ^ 2))
      have hsub_eq := integral_sub hI1 (hI2.const_mul (2 * t))
      simp only [Pi.add_apply, Pi.sub_apply] at hadd_i hsub_eq
      rw [hadd_i, hsub_eq, integral_const_mul, integral_const_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hφ_kin_exp : kinetic φ = kinetic ψ - 2 * t *
      (∑ s, ∫ x, (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
        ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
         (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) +
      t ^ 2 * kinetic Fψ := by
    rw [show kinetic φ = ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single j (eVec a))‖ ^ 2 from rfl]
    have hterm : ∀ s, ∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single j (eVec a))‖ ^ 2 =
        (∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2) -
        2 * t * (∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3,
          ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
           (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) +
        t ^ 2 * (∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2) := by
      intro s
      have hpt : ∀ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single j (eVec a))‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 -
          2 * t * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3,
            ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
             (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) +
          t ^ 2 * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2) := by
        intro x
        have hja : ∀ j a, ‖fderiv ℝ (φ s) x (Pi.single j (eVec a))‖ ^ 2 =
            ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 -
            2 * t * ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
              (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im) +
            t ^ 2 * ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2 := by
          intro j a
          rw [hφ_fd s x j a, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        simp_rw [hja]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      have hI1 : Integrable (fun x => (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2) volume :=
        (integrable_finsetSum _ fun j _ => (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 j).const_mul _
      have hI3 : Integrable (fun x => (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3,
          ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2) volume :=
        (integrable_finsetSum _ fun j _ => (integrable_norm_sq_and_grad (hFψ_cd_cs s).1 (hFψ_cd_cs s).2).2 j).const_mul _
      have hI2 : Integrable (fun x => (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3,
          ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
           (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) volume :=
        ((continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
          ((Complex.reCLM.continuous.comp (((hFψ_cd_cs s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
           (Complex.reCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
          ((Complex.imCLM.continuous.comp (((hFψ_cd_cs s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
           (Complex.imCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)))).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx => by
            by_contra hnot
            have hf0 : fderiv ℝ (ψ s) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
            exact hx (by simp [hf0]))
      have hpt_fun : (fun x => (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single j (eVec a))‖ ^ 2) =
          fun x => ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 -
            2 * t * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3,
              ((fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).re * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
               (fderiv ℝ (Fψ s) x (Pi.single j (eVec a))).im * (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im))) +
            t ^ 2 * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2) := funext hpt
      rw [hpt_fun]
      have hsub_i := hI1.sub (hI2.const_mul (2 * t))
      have hadd_i := integral_add hsub_i (hI3.const_mul (t ^ 2))
      have hsub_eq := integral_sub hI1 (hI2.const_mul (2 * t))
      simp only [Pi.sub_apply] at hadd_i hsub_eq
      rw [hadd_i, hsub_eq, integral_const_mul (2 * t), integral_const_mul (t ^ 2)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hφ_pot_exp : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ =
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ -
      2 * t * (∑ s, ∫ x, F x * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) +
      t ^ 2 * potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Fψ := by
    unfold potential
    have hterm : ∀ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2 =
        (∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) -
        2 * t * (∫ x, F x * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) +
        t ^ 2 * (∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Fψ s x‖ ^ 2) := by
      intro s
      have hpt : ∀ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2 =
          coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2 -
          2 * t * (F x * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) +
          t ^ 2 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Fψ s x‖ ^ 2) := by
        intro x
        have h1 : ‖φ s x‖ ^ 2 = (1 - t * F x) ^ 2 * ‖ψ s x‖ ^ 2 := by
          dsimp only [φ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h2 : ‖Fψ s x‖ ^ 2 = F x ^ 2 * ‖ψ s x‖ ^ 2 := by
          dsimp only [Fψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h1, h2]; ring
      have hI1 := integrable_coulomb_mul Z (hψ_adm.1 s).1 (hψ_adm.1 s).2
      have hI3 := integrable_coulomb_mul Z (hFψ_cd_cs s).1 (hFψ_cd_cs s).2
      have hI2 : Integrable (fun x => F x * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) volume :=
        hI1.bdd_mul (c := (N : ℝ) * M) hF_cd.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn x)]; exact hF_le x)
      simp_rw [hpt]
      have hsub_i := hI1.sub (hI2.const_mul (2 * t))
      have hadd_i := integral_add hsub_i (hI3.const_mul (t ^ 2))
      have hsub_eq := integral_sub hI1 (hI2.const_mul (2 * t))
      simp only [Pi.add_apply, Pi.sub_apply] at hadd_i hsub_eq
      rw [hadd_i, hsub_eq, integral_const_mul, integral_const_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hvar : EN * normSq φ ≤ kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ :=
    (le_div_iff₀ hφ_norm_pos).mp (csInf_le (atomEnergy_bddBelow N Z) ⟨φ, hφ_adm, hφ_norm_pos.ne', rfl⟩)
  rw [hφ_norm_exp, hφ_kin_exp, hφ_pot_exp] at hvar
  have hupper : 2 * t * (B - EN * IP) ≤
      δ + t ^ 2 * (kinetic Fψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Fψ - EN * normSq Fψ) := by
    dsimp only [B]
    have hEn_mul : EN * (1 - 2 * t * IP + t ^ 2 * normSq Fψ) = EN - 2 * t * (EN * IP) + t ^ 2 * (EN * normSq Fψ) := by ring
    linarith [hvar, hQψ_lt, hEn_mul]
  -- Uniform upper bound on `Q(Fψ) - EN * normSq Fψ ≤ C_top`
  have hQF_le : kinetic Fψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Fψ - EN * normSq Fψ ≤ C_top := by
    have hnsF : normSq Fψ ≤ ((N : ℝ) * M) ^ 2 := by
      unfold normSq
      calc ∑ s, ∫ x, ‖Fψ s x‖ ^ 2
          ≤ ∑ s, ∫ x, ((N : ℝ) * M) ^ 2 * ‖ψ s x‖ ^ 2 := Finset.sum_le_sum fun s _ =>
            integral_mono (integrable_norm_sq_and_grad (hFψ_cd_cs s).1 (hFψ_cd_cs s).2).1
              ((integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).1.const_mul _) fun x => by
                have : ‖Fψ s x‖ ^ 2 = F x ^ 2 * ‖ψ s x‖ ^ 2 := by
                  dsimp only [Fψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
                rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hF_nn x) (hF_le x) 2) (sq_nonneg _)
        _ = ((N : ℝ) * M) ^ 2 * normSq ψ := by
            simp_rw [integral_const_mul, ← Finset.mul_sum]; rfl
        _ = ((N : ℝ) * M) ^ 2 := by rw [hψ_norm, mul_one]
    have hkinF : kinetic Fψ ≤ 3 * (N : ℝ) + 2 * ((N : ℝ) * M) ^ 2 * K₀ := by
      unfold kinetic
      simp_rw [show ∀ a, EuclideanSpace.single a (1 : ℝ) = eVec a from fun _ => rfl]
      have hterm : ∀ s, ∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2 ≤
          3 * (N : ℝ) * (∫ x, ‖ψ s x‖ ^ 2) +
          2 * ((N : ℝ) * M) ^ 2 * ∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 := by
        intro s
        have hpt : ∀ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2 ≤
            3 * (N : ℝ) * ‖ψ s x‖ ^ 2 +
            2 * ((N : ℝ) * M) ^ 2 * ((1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2) := by
          intro x
          have hja : ∀ j a, ‖fderiv ℝ (Fψ s) x (Pi.single j (eVec a))‖ ^ 2 ≤
              2 * ‖ψ s x‖ ^ 2 + 2 * ((N : ℝ) * M) ^ 2 * ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 := by
            intro j a
            have h1 := ((Complex.ofRealCLM.contDiff.comp hF_cd).differentiable one_ne_zero x).hasFDerivAt.mul
              ((hψ_adm.1 s).1.differentiable one_ne_zero x).hasFDerivAt
            have hv := congrArg (fun T => T (Pi.single j (eVec a))) h1.fderiv
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
              ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hv
            have hfd_eq : fderiv ℝ (Fψ s) x (Pi.single j (eVec a)) =
                (fderiv ℝ F x (Pi.single j (eVec a)) : ℂ) * ψ s x +
                (F x : ℂ) * fderiv ℝ (ψ s) x (Pi.single j (eVec a)) := by
              have hdF : (fderiv ℝ (⇑Complex.ofRealCLM ∘ F) x) (Pi.single j (eVec a)) =
                  (fderiv ℝ F x (Pi.single j (eVec a)) : ℂ) := by
                have hc := (Complex.ofRealCLM.hasFDerivAt.comp x (hF_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
                rw [hc]; rfl
              rw [hdF] at hv
              change (fderiv ℝ (⇑Complex.ofRealCLM ∘ F * ψ s) x) (Pi.single j (eVec a)) = _
              rw [hv]; simp [Function.comp_apply]; ring
            rw [hfd_eq]
            have htri := norm_add_le ((fderiv ℝ F x (Pi.single j (eVec a)) : ℂ) * ψ s x)
              ((F x : ℂ) * fderiv ℝ (ψ s) x (Pi.single j (eVec a)))
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF_nn x)] at htri
            have hsq : ‖(fderiv ℝ F x (Pi.single j (eVec a)) : ℂ) * ψ s x +
                (F x : ℂ) * fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 ≤
                2 * (|fderiv ℝ F x (Pi.single j (eVec a))| * ‖ψ s x‖) ^ 2 +
                2 * (F x * ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖) ^ 2 := by
              have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
              linarith [hp, sq_nonneg (|fderiv ℝ F x (Pi.single j (eVec a))| * ‖ψ s x‖ -
                F x * ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖)]
            have hb1 : |fderiv ℝ F x (Pi.single j (eVec a))| ^ 2 ≤ 1 := by
              have hp := pow_le_pow_left₀ (abs_nonneg _) (hpd_F x j a) 2
              simpa using hp
            have hb2 : F x ^ 2 ≤ ((N : ℝ) * M) ^ 2 := pow_le_pow_left₀ (hF_nn x) (hF_le x) 2
            rw [mul_pow, mul_pow] at hsq
            linarith [hsq,
              mul_le_mul_of_nonneg_right hb1 (sq_nonneg ‖ψ s x‖),
              mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖)]
          have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
            Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hja j a
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum] at hs
          push_cast at hs; linarith
        have hI := integral_mono
          ((integrable_finsetSum _ fun j _ => (integrable_norm_sq_and_grad (hFψ_cd_cs s).1 (hFψ_cd_cs s).2).2 j).const_mul _)
          (((integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).1.const_mul _).add
           (((integrable_finsetSum _ fun j _ => (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 j).const_mul _).const_mul _)) hpt
        have hIadd : ∫ x, (3 * (N : ℝ) * ‖ψ s x‖ ^ 2 +
            2 * ((N : ℝ) * M) ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2)) =
            (∫ x, 3 * (N : ℝ) * ‖ψ s x‖ ^ 2) +
            (∫ x, 2 * ((N : ℝ) * M) ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2)) :=
          integral_add
            ((integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).1.const_mul (3 * (N : ℝ)))
            (((integrable_finsetSum (Finset.univ : Finset (Fin N)) fun j _ =>
              (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 j).const_mul (1 / 2 : ℝ)).const_mul (2 * ((N : ℝ) * M) ^ 2))
        dsimp only [Pi.add_apply, npd] at hI
        rw [hIadd, integral_const_mul (3 * (N : ℝ)), integral_const_mul (2 * ((N : ℝ) * M) ^ 2)] at hI
        exact hI
      have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
      have hn_eq : ∑ s, ∫ x, ‖ψ s x‖ ^ 2 = 1 := hψ_norm
      rw [hn_eq] at hs
      have hk_eq : ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec a))‖ ^ 2 = kinetic ψ := by
        unfold kinetic; simp_rw [show ∀ a, EuclideanSpace.single a (1 : ℝ) = eVec a from fun _ => rfl]
      rw [hk_eq] at hs
      have hkm : 2 * ((N : ℝ) * M) ^ 2 * kinetic ψ ≤ 2 * ((N : ℝ) * M) ^ 2 * K₀ :=
        mul_le_mul_of_nonneg_left hkin_le (by positivity)
      linarith [hs, hkm]
    have hpotF : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Fψ ≤ ((N : ℝ) * M) ^ 2 * C_rep := by
      unfold potential
      have hterm : ∀ s, ∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Fψ s x‖ ^ 2 ≤
          ((N : ℝ) * M) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            if i < j then ∫ x, ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 := by
        intro s
        have hpt : ∀ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖Fψ s x‖ ^ 2 ≤
            ((N : ℝ) * M) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
              if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 := by
          intro x
          have h1 : coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x ≤
              ∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0 := by
            unfold coulomb
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
            linarith [Finset.sum_nonpos (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
              neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg Z) dist_nonneg : 0 ≤ (Z : ℝ) / dist (x i) 0)]
          have h2 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0 :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
          have h3 : ‖Fψ s x‖ ^ 2 = F x ^ 2 * ‖ψ s x‖ ^ 2 := by
            dsimp only [Fψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have h4 : (∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0) * ‖ψ s x‖ ^ 2 =
              ∑ i : Fin N, ∑ j : Fin N, if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [h3]
          calc coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * (F x ^ 2 * ‖ψ s x‖ ^ 2)
              ≤ (∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0) *
                  (F x ^ 2 * ‖ψ s x‖ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = F x ^ 2 * ((∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0) *
                  ‖ψ s x‖ ^ 2) := by ring
            _ ≤ ((N : ℝ) * M) ^ 2 * ((∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0) *
                  ‖ψ s x‖ ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hF_nn x) (hF_le x) 2) (by positivity)
            _ = _ := by rw [h4]
        have hI := integral_mono (integrable_coulomb_mul Z (hFψ_cd_cs s).1 (hFψ_cd_cs s).2)
          ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
            by_cases hij : i < j
            · simp only [hij, if_true]; exact (n_electron_pair_bound (ne_of_lt hij) (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
            · simp [hij]).const_mul _) hpt
        rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
            by_cases hij : i < j
            · simp only [hij, if_true]; exact (n_electron_pair_bound (ne_of_lt hij) (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
            · simp [hij]] at hI
        have heq_s : ∑ i : Fin N, ∫ x, ∑ j : Fin N, (if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0) =
            ∑ i : Fin N, ∑ j : Fin N, if i < j then ∫ x, ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            rw [integral_finsetSum _ fun j _ => by
              by_cases hij : i < j
              · simp only [hij, if_true]; exact (n_electron_pair_bound (ne_of_lt hij) (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
              · simp [hij]]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rwa [heq_s] at hI
      have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
      rw [← Finset.mul_sum] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left hrep_tot (sq_nonneg _))
    have hEN_mul : -EN * normSq Fψ ≤ (N : ℝ) * (Z : ℝ) ^ 2 * ((N : ℝ) * M) ^ 2 := by
      have h1 : -EN ≤ (N : ℝ) * (Z : ℝ) ^ 2 := by linarith
      have h2 : 0 ≤ normSq Fψ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      exact mul_le_mul h1 hnsF h2 (by positivity)
    dsimp only [C_top]; linarith
  -- Lower bound `B - EN * IP ≥ (ε₀ / 2) * IP - Z * ε * C_nuc`
  have hlower : (ε₀ / 2) * IP - (Z : ℝ) * ε * C_nuc ≤ B - EN * IP := by
    -- Split `B` by `k : Fin N`
    have hB_split : ∀ k : Fin N,
        En * (∑ s, ∫ x, f (x k) * ‖ψ s x‖ ^ 2) +
          ∑ s, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) ≤
        (∑ s, ∫ x, (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
          ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).re *
            (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
           (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).im *
            (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) +
        ∑ s, ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) := by
      intro k
      let es := MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => Fin 2) k
      let ex := MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => E3) k
      let mpx := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin N => E3) k
      -- (a) `j = k` kinetic term is `≥ 0` by `reg_radial_kinetic_nonneg` + Fubini
      have hjk_nn : 0 ≤ ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ a : Fin 3,
          ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
            (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
           (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
            (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im) := by
        refine Finset.sum_nonneg fun s _ => ?_
        rw [integral_const_mul]
        apply mul_nonneg (by norm_num)
        have hfk_cd : ContDiff ℝ 1 (fun z : Fin N → E3 => (f (z k) : ℂ) * ψ s z) :=
          (Complex.ofRealCLM.contDiff.comp (hf_cd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).contDiff))).mul (hψ_adm.1 s).1
        have hint_k : Integrable (fun x => ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im)) volume :=
          (continuous_finsetSum _ fun a _ =>
            ((Complex.reCLM.continuous.comp ((hfk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
             (Complex.reCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
            ((Complex.imCLM.continuous.comp ((hfk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
             (Complex.imCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx => by
              by_contra hnot
              have hf0 : fderiv ℝ (ψ s) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
              exact hx (by simp [hf0]))
        let gK : E3 × (Fin n → E3) → ℝ := fun p => ∑ a : Fin 3,
          ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) (ex.symm p) (Pi.single k (eVec a))).re *
            (fderiv ℝ (ψ s) (ex.symm p) (Pi.single k (eVec a))).re +
           (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) (ex.symm p) (Pi.single k (eVec a))).im *
            (fderiv ℝ (ψ s) (ex.symm p) (Pi.single k (eVec a))).im)
        have hcgK : (fun x : Fin N → E3 => ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im)) = gK ∘ ex := by
          ext x; dsimp only [Function.comp_apply, gK]; rw [ex.symm_apply_apply]
        have hint_p : Integrable gK (volume.prod volume) :=
          (mpx.integrable_comp_emb ex.measurableEmbedding).mp (hint_k.congr (Filter.Eventually.of_forall fun x => congrFun hcgK x))
        have hFub : ∫ x, ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im) =
            ∫ x' : Fin n → E3, ∫ y : E3, ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) (k.insertNth y x') (Pi.single k (eVec a))).re *
              (fderiv ℝ (ψ s) (k.insertNth y x') (Pi.single k (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) (k.insertNth y x') (Pi.single k (eVec a))).im *
              (fderiv ℝ (ψ s) (k.insertNth y x') (Pi.single k (eVec a))).im) := by
          calc ∫ x, ∑ a : Fin 3,
                ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
                  (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
                 (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
                  (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im)
              = ∫ x, gK (ex x) := congrArg (fun h => ∫ x, h x) hcgK
            _ = ∫ p, gK p := by
                rw [← mpx.integral_comp' (g := gK)]
            _ = ∫ x' : Fin n → E3, ∫ y : E3, gK (y, x') := by
                rw [MeasureTheory.Measure.volume_eq_prod]
                exact MeasureTheory.integral_prod_symm gK hint_p
            _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x' =>
                integral_congr_ae (Filter.Eventually.of_forall fun y => by
                  dsimp only [gK]; rw [piFinSuccAbove_symm_eq]))
        rw [hFub]
        refine integral_nonneg fun x' => ?_
        obtain ⟨hcd', hcs'⟩ := slice_cd_cs k (hψ_adm.1 s).1 (hψ_adm.1 s).2 x'
        have hpos := reg_radial_kinetic_nonneg hM_pos hε_pos hcd' hcs'
        refine hpos.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun y =>
          Finset.sum_congr rfl fun a _ => ?_))
        have h1 := fderiv_insertNth k a hfk_cd x' y
        have h2 := fderiv_insertNth k a (hψ_adm.1 s).1 x' y
        have heq_f : (fun z : E3 => (f ((k.insertNth z x' : Fin N → E3) k) : ℂ) * ψ s (k.insertNth z x')) =
            fun z : E3 => (f z : ℂ) * ψ s (k.insertNth z x') := by
          ext z; simp [Fin.insertNth_apply_same]
        rw [← h1, ← h2, heq_f]
      -- (b) `j ≠ k` kinetic + `V_{≠k}` bounded below by `En * ∫ f(x k) ‖ψ‖²` via `slice_energy_ge`
      have hrest_ge : En * (∑ s, ∫ x, f (x k) * ‖ψ s x‖ ^ 2) ≤
          (∑ s, ∫ x, f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)) +
          ∑ s, ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) * ‖ψ s x‖ ^ 2) := by
        rw [← Equiv.sum_comp es.symm.toEquiv, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp es.symm.toEquiv, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp es.symm.toEquiv, Fintype.sum_prod_type]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun sk _ => ?_
        let φslice : E3 → (Fin n → Fin 2) → (Fin n → E3) → ℂ := fun y s' x' =>
          ψ (es.symm (sk, s')) (k.insertNth y x')
        have hslice_y : ∀ y : E3,
            En * (∑ s' : Fin n → Fin 2, ∫ x', ‖φslice y s' x'‖ ^ 2) ≤
            (∑ s' : Fin n → Fin 2, ∫ x', (1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a))‖ ^ 2) +
            ∑ s' : Fin n → Fin 2, ∫ x', coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' *
              ‖φslice y s' x'‖ ^ 2 := by
          intro y
          have hse := slice_energy_ge (Z := Z) k sk y hψ_adm
          have heq_s : ∀ s' : Fin n → Fin 2, k.insertNth sk s' = es.symm (sk, s') := fun _ => rfl
          have heq_d : ∀ (s' : Fin n → Fin 2) (x' : Fin n → E3) (j : Fin n) (a : Fin 3),
              fderiv ℝ (φslice y s') x' (Pi.single j (eVec a)) =
              fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a)) := by
            intro s' x' j a
            have h1' : HasDerivAt (fun u : ℝ => φslice y s' (x' + u • Pi.single (M := fun _ => E3) j (eVec a)))
                (fderiv ℝ (φslice y s') x' (Pi.single (M := fun _ => E3) j (eVec a))) 0 :=
              hasDerivAt_line (slice_insertNth_cd_cs k y (hψ_adm.1 (es.symm (sk, s'))).1
                (hψ_adm.1 (es.symm (sk, s'))).2).1 x' (Pi.single (M := fun _ => E3) j (eVec a))
            have hline2 : HasDerivAt (fun u : ℝ => ψ (es.symm (sk, s')) ((k.insertNth y x' : Fin N → E3) + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)))
                (fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))) 0 :=
              hasDerivAt_line (hψ_adm.1 (es.symm (sk, s'))).1 (k.insertNth y x') (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))
            have harg : ∀ u : ℝ, (k.insertNth y (x' + u • Pi.single (M := fun _ => E3) j (eVec a)) : Fin N → E3) =
                (k.insertNth y x' : Fin N → E3) + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a) := by
              intro u; ext l
              by_cases hl : l = k
              · subst hl; simp [Fin.insertNth_apply_same]
              · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
                by_cases hij : i = j
                · subst hij; simp [Fin.insertNth_apply_succAbove]
                · simp [Fin.insertNth_apply_succAbove, hij]
            have h2' : HasDerivAt (fun u : ℝ => φslice y s' (x' + u • Pi.single (M := fun _ => E3) j (eVec a)))
                (fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))) 0 :=
              hline2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by dsimp only [φslice]; rw [harg u])
            exact h1'.unique h2'
          unfold normSq kinetic potential at hse
          simp_rw [heq_s] at hse
          simp_rw [show ∀ a, EuclideanSpace.single a (1 : ℝ) = eVec a from fun _ => rfl] at hse
          dsimp only [φslice] at heq_d
          simp_rw [heq_d] at hse
          exact hse
        -- Multiply `hslice_y` by `f y ≥ 0` and integrate over `y : E3`, then apply Fubini
        have hI_lhs : ∀ s' : Fin n → Fin 2, Integrable (fun p : E3 × (Fin n → E3) =>
            f p.1 * ‖ψ (es.symm (sk, s')) (ex.symm p)‖ ^ 2) (volume.prod volume) := fun s' =>
          (mpx.integrable_comp_emb ex.measurableEmbedding).mp
            (((hf_cd.continuous.comp (continuous_apply k)).mul
              ((hψ_adm.1 (es.symm (sk, s'))).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 (es.symm (sk, s'))).2.isCompact fun x hx =>
                subset_tsupport _ fun h0 => hx (by simp [h0]))
              |>.congr (Filter.Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [ex.symm_apply_apply]; simp [ex]))
        have hI_kin : ∀ s' : Fin n → Fin 2, Integrable (fun p : E3 × (Fin n → E3) =>
            f p.1 * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ (es.symm (sk, s'))) (ex.symm p) (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)) (volume.prod volume) := fun s' =>
          (mpx.integrable_comp_emb ex.measurableEmbedding).mp
            ((((integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
              (integrable_norm_sq_and_grad (hψ_adm.1 (es.symm (sk, s'))).1 (hψ_adm.1 (es.symm (sk, s'))).2).2 (k.succAbove j)).const_mul (1 / 2 : ℝ)).bdd_mul (c := M)
              (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun x => by
                dsimp only [Function.comp_apply]
                rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]
                exact hf_le_M _))
              |>.congr (Filter.Eventually.of_forall fun x => by
                dsimp only [Function.comp_apply, npd]
                rw [ex.symm_apply_apply]
                have hpk : (ex x).1 = x k := rfl
                rw [hpk]))
        have hI_pot : ∀ s' : Fin n → Fin 2, Integrable (fun p : E3 × (Fin n → E3) =>
            f p.1 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) p.2 *
              ‖ψ (es.symm (sk, s')) (ex.symm p)‖ ^ 2)) (volume.prod volume) := by
          intro s'
          have hraw : Integrable (fun x : Fin N → E3 =>
              coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
                ‖ψ (es.symm (sk, s')) x‖ ^ 2) volume := by
            have heq : (fun x : Fin N → E3 =>
                coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
                  ‖ψ (es.symm (sk, s')) x‖ ^ 2) =
                fun x => (∑ j : Fin n, -((Z : ℝ) * (‖ψ (es.symm (sk, s')) x‖ ^ 2 / ‖x (k.succAbove j)‖))) +
                  ∑ a : Fin n, ∑ b : Fin n,
                    if a < b then ‖ψ (es.symm (sk, s')) x‖ ^ 2 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0 := by
              ext x; unfold coulomb
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
              rw [add_mul, Finset.sum_mul, Finset.sum_mul]; congr 1
              · exact Finset.sum_congr rfl fun j _ => by dsimp only [Function.comp_apply]; ring
              · exact Finset.sum_congr rfl fun a _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by
                    simp only [Function.comp_apply]; split_ifs <;> ring
            rw [heq]
            refine (integrable_finsetSum _ fun j _ =>
              ((n_electron_nucleus_bound (k.succAbove j) (hψ_adm.1 _).1 (hψ_adm.1 _).2 (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg).add
              (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => by
                by_cases hab : a < b
                · simp only [hab, if_true]
                  exact (n_electron_pair_bound (k.succAbove_right_injective.ne (ne_of_lt hab)) (hψ_adm.1 _).1 (hψ_adm.1 _).2).1
                · simp only [hab, if_false]; exact integrable_zero _ _ _)
          exact (mpx.integrable_comp_emb ex.measurableEmbedding).mp
            ((hraw.bdd_mul (c := M) (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun x => by
                dsimp only [Function.comp_apply]
                rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_le_M _))
              |>.congr (Filter.Eventually.of_forall fun x => by
                dsimp only [Function.comp_apply]; rw [ex.symm_apply_apply]
                have hpk : (ex x).1 = x k := rfl
                have hpr : (ex x).2 = x ∘ k.succAbove := rfl
                rw [hpk, hpr]))
        have hI_lhs_y : ∀ s' : Fin n → Fin 2, Integrable (fun y : E3 => f y * ∫ x', ‖φslice y s' x'‖ ^ 2) volume :=
          fun s' => (hI_lhs s').integral_prod_left.congr (Filter.Eventually.of_forall fun y => by
            dsimp only; rw [integral_const_mul]; rfl)
        have hI_kin_y : ∀ s' : Fin n → Fin 2, Integrable (fun y : E3 => f y * ∫ x', (1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a))‖ ^ 2) volume :=
          fun s' => (hI_kin s').integral_prod_left.congr (Filter.Eventually.of_forall fun y => by
            dsimp only; rw [integral_const_mul]; rfl)
        have hI_pot_y : ∀ s' : Fin n → Fin 2, Integrable (fun y : E3 => f y * ∫ x',
            coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' * ‖φslice y s' x'‖ ^ 2) volume :=
          fun s' => (hI_pot s').integral_prod_left.congr (Filter.Eventually.of_forall fun y => by
            dsimp only; rw [integral_const_mul]; rfl)
        have hFub_lhs : ∑ s', ∫ x, f (x k) * ‖ψ (es.symm (sk, s')) x‖ ^ 2 =
            ∫ y, f y * ∑ s', ∫ x', ‖φslice y s' x'‖ ^ 2 := by
          have : ∀ s', ∫ x, f (x k) * ‖ψ (es.symm (sk, s')) x‖ ^ 2 =
              ∫ y, f y * ∫ x', ‖φslice y s' x'‖ ^ 2 := fun s' => by
            let g : E3 × (Fin n → E3) → ℝ := fun p => f p.1 * ‖ψ (es.symm (sk, s')) (ex.symm p)‖ ^ 2
            have hcg : (fun x : Fin N → E3 => f (x k) * ‖ψ (es.symm (sk, s')) x‖ ^ 2) = fun x => g (ex x) := by
              ext x; dsimp only [g]; rw [ex.symm_apply_apply]; rfl
            calc ∫ x, f (x k) * ‖ψ (es.symm (sk, s')) x‖ ^ 2
                = ∫ x, g (ex x) := congrArg (fun h => ∫ x, h x) hcg
              _ = ∫ p, g p := by rw [← mpx.integral_comp' (g := g)]
              _ = ∫ y, ∫ x', g (y, x') := by
                  rw [MeasureTheory.Measure.volume_eq_prod]; exact MeasureTheory.integral_prod g (hI_lhs s')
              _ = ∫ y, f y * ∫ x', ‖φslice y s' x'‖ ^ 2 := integral_congr_ae (Filter.Eventually.of_forall fun y => by
                  dsimp only [g]; rw [integral_const_mul]; rfl)
          simp_rw [this]
          rw [← integral_finsetSum _ fun s' _ => hI_lhs_y s']
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [← Finset.mul_sum])
        have hFub_kin : ∑ s', ∫ x, f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ (es.symm (sk, s'))) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2) =
            ∫ y, f y * ∑ s', ∫ x', (1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a))‖ ^ 2 := by
          have : ∀ s', ∫ x, f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ (es.symm (sk, s'))) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2) =
              ∫ y, f y * ∫ x', (1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a))‖ ^ 2 := fun s' => by
            let g : E3 × (Fin n → E3) → ℝ := fun p => f p.1 * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ (es.symm (sk, s'))) (ex.symm p) (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)
            have hcg : (fun x : Fin N → E3 => f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
                ‖fderiv ℝ (ψ (es.symm (sk, s'))) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)) = fun x => g (ex x) := by
              ext x; dsimp only [g]; rw [ex.symm_apply_apply]; rfl
            calc ∫ x, f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
                  ‖fderiv ℝ (ψ (es.symm (sk, s'))) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)
                = ∫ x, g (ex x) := congrArg (fun h => ∫ x, h x) hcg
              _ = ∫ p, g p := by rw [← mpx.integral_comp' (g := g)]
              _ = ∫ y, ∫ x', g (y, x') := by
                  rw [MeasureTheory.Measure.volume_eq_prod]; exact MeasureTheory.integral_prod g (hI_kin s')
              _ = ∫ y, f y * ∫ x', (1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
                  ‖fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a))‖ ^ 2 :=
                  integral_congr_ae (Filter.Eventually.of_forall fun y => by
                    dsimp only [g]; rw [integral_const_mul]; rfl)
          simp_rw [this]
          rw [← integral_finsetSum _ fun s' _ => hI_kin_y s']
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [← Finset.mul_sum])
        have hFub_pot : ∑ s', ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
            ‖ψ (es.symm (sk, s')) x‖ ^ 2) =
            ∫ y, f y * ∑ s', ∫ x', coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' *
              ‖φslice y s' x'‖ ^ 2 := by
          have : ∀ s', ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
              ‖ψ (es.symm (sk, s')) x‖ ^ 2) =
              ∫ y, f y * ∫ x', coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' *
                ‖φslice y s' x'‖ ^ 2 := fun s' => by
            let g : E3 × (Fin n → E3) → ℝ := fun p => f p.1 * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) p.2 *
              ‖ψ (es.symm (sk, s')) (ex.symm p)‖ ^ 2)
            have hcg : (fun x : Fin N → E3 => f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
                ‖ψ (es.symm (sk, s')) x‖ ^ 2)) = fun x => g (ex x) := by
              ext x; dsimp only [g]; rw [ex.symm_apply_apply]; rfl
            calc ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
                  ‖ψ (es.symm (sk, s')) x‖ ^ 2)
                = ∫ x, g (ex x) := congrArg (fun h => ∫ x, h x) hcg
              _ = ∫ p, g p := by rw [← mpx.integral_comp' (g := g)]
              _ = ∫ y, ∫ x', g (y, x') := by
                  rw [MeasureTheory.Measure.volume_eq_prod]; exact MeasureTheory.integral_prod g (hI_pot s')
              _ = ∫ y, f y * ∫ x', coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' * ‖φslice y s' x'‖ ^ 2 :=
                  integral_congr_ae (Filter.Eventually.of_forall fun y => by
                    dsimp only [g]; rw [integral_const_mul]; rfl)
          simp_rw [this]
          rw [← integral_finsetSum _ fun s' _ => hI_pot_y s']
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [← Finset.mul_sum])
        have hI_lhs_sum : Integrable (fun y : E3 => f y * ∑ s', ∫ x', ‖φslice y s' x'‖ ^ 2) volume :=
          (integrable_finsetSum _ fun s' _ => hI_lhs_y s').congr
            (Filter.Eventually.of_forall fun y => by dsimp only; rw [← Finset.mul_sum])
        have hI_kin_sum : Integrable (fun y : E3 => f y * ∑ s', ∫ x', (1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ (es.symm (sk, s'))) (k.insertNth y x') (Pi.single (k.succAbove j) (eVec a))‖ ^ 2) volume :=
          (integrable_finsetSum _ fun s' _ => hI_kin_y s').congr
            (Filter.Eventually.of_forall fun y => by dsimp only; rw [← Finset.mul_sum])
        have hI_pot_sum : Integrable (fun y : E3 => f y * ∑ s', ∫ x',
            coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' * ‖φslice y s' x'‖ ^ 2) volume :=
          (integrable_finsetSum _ fun s' _ => hI_pot_y s').congr
            (Filter.Eventually.of_forall fun y => by dsimp only; rw [← Finset.mul_sum])
        simp only [show ∀ p, es.symm.toEquiv p = es.symm p from fun _ => rfl]
        rw [hFub_lhs, hFub_kin, hFub_pot, ← integral_const_mul, ← integral_add hI_kin_sum hI_pot_sum]
        refine integral_mono (hI_lhs_sum.const_mul _) (hI_kin_sum.add hI_pot_sum) fun y => ?_
        have hm := mul_le_mul_of_nonneg_left (hslice_y y) (hf_nn y)
        linarith
      -- (c) Combine `j = k`, `j ≠ k`, and split `coulomb x = coulomb (x ∘ k.succAbove) + k-terms`
      have hkin_decomp : ∀ s, ∫ x, (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
          ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).re *
            (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
           (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).im *
            (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im) =
          (∫ x, (1 / 2 : ℝ) * ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im)) +
          (∫ x, f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)) := by
        intro s
        have hfk_cd : ContDiff ℝ 1 (fun z : Fin N → E3 => (f (z k) : ℂ) * ψ s z) :=
          (Complex.ofRealCLM.contDiff.comp (hf_cd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).contDiff))).mul (hψ_adm.1 s).1
        have hother : ∀ x (j : Fin n) a,
            fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single (k.succAbove j) (eVec a)) =
            (f (x k) : ℂ) * fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a)) := by
          intro x j a
          have h1 : HasDerivAt (fun u : ℝ => (f ((x + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)) k) : ℂ) *
                ψ s (x + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)))
              (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))) 0 :=
            hasDerivAt_line hfk_cd x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))
          have h2 : HasDerivAt (fun u : ℝ => ψ s (x + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)))
              (fderiv ℝ (ψ s) x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))) 0 :=
            hasDerivAt_line (hψ_adm.1 s).1 x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))
          have harg : ∀ u : ℝ, (x + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)) k = x k := fun u => by
            simp [Fin.succAbove_ne]
          have h1' : HasDerivAt (fun u : ℝ => (f (x k) : ℂ) * ψ s (x + u • Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a)))
              (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single (M := fun _ => E3) (k.succAbove j) (eVec a))) 0 :=
            h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by dsimp only; rw [harg u])
          exact h1'.unique (h2.const_mul (f (x k) : ℂ))
        have hpt : ∀ x, (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im) =
            (1 / 2 : ℝ) * ∑ a : Fin 3,
              ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
                (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
               (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
                (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im) +
            f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2) := by
          intro x
          rw [Fin.sum_univ_succAbove _ k]
          have hsum_o : ∑ j : Fin n, ∑ a : Fin 3,
              ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single (k.succAbove j) (eVec a))).re *
                (fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))).re +
               (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single (k.succAbove j) (eVec a))).im *
                (fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))).im) =
              f (x k) * ∑ j : Fin n, ∑ a : Fin 3,
                ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [hother x j a, Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero]; ring
          rw [hsum_o]; ring
        have hIA : Integrable (fun x => (1 / 2 : ℝ) * ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single k (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single k (eVec a))).im)) volume :=
          ((continuous_finsetSum _ fun a _ =>
            ((Complex.reCLM.continuous.comp ((hfk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
             (Complex.reCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
            ((Complex.imCLM.continuous.comp ((hfk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
             (Complex.imCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)))).const_mul _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx => by
              by_contra hnot
              have hf0 : fderiv ℝ (ψ s) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
              exact hx (by simp [hf0]))
        have hIB : Integrable (fun x => f (x k) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove j) (eVec a))‖ ^ 2)) volume :=
          (((integrable_finsetSum _ fun j _ =>
            (integrable_norm_sq_and_grad (hψ_adm.1 s).1 (hψ_adm.1 s).2).2 (k.succAbove j)).const_mul _).bdd_mul (c := M)
            (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_le_M _))
        simp_rw [hpt]; exact integral_add hIA hIB
      have hpot_decomp : ∀ s, ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) =
          (∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) * ‖ψ s x‖ ^ 2)) +
          (∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)) := by
        intro s
        have hpt : ∀ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x =
            coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) +
            (-(Z : ℝ) / ‖x k‖ + ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) := by
          intro x; unfold coulomb
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
          have h1 : ∑ i : Fin N, -((Z : ℝ) / ‖x i‖) =
              -((Z : ℝ) / ‖x k‖) + ∑ j : Fin n, -((Z : ℝ) / ‖x (k.succAbove j)‖) :=
            Fin.sum_univ_succAbove (fun i => -((Z : ℝ) / ‖x i‖)) k
          have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i < j then 1 / dist (x i) (x j) else 0) =
              (∑ a : Fin n, ∑ b : Fin n, if a < b then 1 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0) +
              ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0 := by
            rw [Fin.sum_univ_succAbove _ k]
            have hin : ∀ a : Fin n,
                ∑ j : Fin N, (if k.succAbove a < j then 1 / dist (x (k.succAbove a)) (x j) else 0) =
                (if k.succAbove a < k then 1 / dist (x (k.succAbove a)) (x k) else 0) +
                ∑ b : Fin n, if a < b then 1 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0 := by
              intro a; rw [Fin.sum_univ_succAbove _ k]; congr 1
              exact Finset.sum_congr rfl fun b _ => by simp [Fin.succAbove_lt_succAbove_iff]
            simp_rw [hin, Finset.sum_add_distrib]
            rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove (fun i => if i ≠ k then 1 / dist (x k) (x i) else 0) k]
            simp only [lt_self_iff_false, if_false, zero_add, ne_eq, not_true_eq_false]
            have hc : (∑ a : Fin n, if k < k.succAbove a then 1 / dist (x k) (x (k.succAbove a)) else 0) +
                (∑ a : Fin n, if k.succAbove a < k then 1 / dist (x (k.succAbove a)) (x k) else 0) =
                ∑ a : Fin n, if k.succAbove a ≠ k then 1 / dist (x k) (x (k.succAbove a)) else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hne : k.succAbove a ≠ k := Fin.succAbove_ne k a
              rw [if_pos hne]
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · simp [hlt, not_lt.mpr hlt.le, dist_comm]
              · simp [hgt, not_lt.mpr hgt.le]
            linarith
          rw [h1, h2]; simp only [Function.comp_apply]; ring
        have hIA : Integrable (fun x => f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) *
            ‖ψ s x‖ ^ 2)) volume := by
          have heq : (fun x : Fin N → E3 =>
              coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) * ‖ψ s x‖ ^ 2) =
              fun x => (∑ j : Fin n, -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x (k.succAbove j)‖))) +
                ∑ a : Fin n, ∑ b : Fin n,
                  if a < b then ‖ψ s x‖ ^ 2 / dist (x (k.succAbove a)) (x (k.succAbove b)) else 0 := by
            ext x; unfold coulomb
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dist_zero_right]
            rw [add_mul, Finset.sum_mul, Finset.sum_mul]; congr 1
            · exact Finset.sum_congr rfl fun j _ => by dsimp only [Function.comp_apply]; ring
            · exact Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by
                  simp only [Function.comp_apply]; split_ifs <;> ring
          have hbase : Integrable (fun x => coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) * ‖ψ s x‖ ^ 2) volume := by
            rw [heq]
            refine (integrable_finsetSum _ fun j _ =>
              ((n_electron_nucleus_bound (k.succAbove j) (hψ_adm.1 s).1 (hψ_adm.1 s).2 (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg).add
              (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => by
                by_cases hab : a < b
                · simp only [hab, if_true]
                  exact (n_electron_pair_bound (k.succAbove_right_injective.ne (ne_of_lt hab)) (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
                · simp only [hab, if_false]; exact integrable_zero _ _ _)
          exact hbase.bdd_mul (c := M)
            (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_le_M _)
        have hIB : Integrable (fun x => f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)) volume := by
          have hraw : Integrable (fun x => (-(Z : ℝ) / ‖x k‖ +
              ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) volume := by
            have heq : (fun x : Fin N → E3 => (-(Z : ℝ) / ‖x k‖ +
                ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) =
                fun x => -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x k‖)) +
                  ∑ i : Fin N, if i ≠ k then ‖ψ s x‖ ^ 2 / dist (x k) (x i) else 0 := by
              ext x; rw [add_mul, Finset.sum_mul]; congr 1
              · ring
              · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            rw [heq]
            exact (((n_electron_nucleus_bound k (hψ_adm.1 s).1 (hψ_adm.1 s).2 (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg).add
              (integrable_finsetSum _ fun i _ => by
                by_cases hik : i ≠ k
                · exact (integrable_congr (Filter.Eventually.of_forall fun _ => if_pos hik)).mpr
                    (n_electron_pair_bound hik.symm (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
                · exact (integrable_congr (Filter.Eventually.of_forall fun _ => if_neg hik)).mpr
                    (integrable_zero _ _ _))
          exact hraw.bdd_mul (c := M) (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_le_M _)
        have hfun : (fun x => f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) =
            fun x => f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (x ∘ k.succAbove) * ‖ψ s x‖ ^ 2) +
              f (x k) * ((-(Z : ℝ) / ‖x k‖ + ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) := by
          ext x; rw [hpt x]; ring
        rw [hfun]; exact integral_add hIA hIB
      simp_rw [hkin_decomp, hpot_decomp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hcomb := add_le_add hjk_nn hrest_ge
      rw [zero_add] at hcomb
      have hcomb2 := add_le_add hcomb (le_refl (∑ s, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
        ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)))
      exact hcomb2.trans_eq (by
        have hre : ∀ a b c d : ℝ, (a + (b + c)) + d = (a + b) + (c + d) := fun _ _ _ _ => by ring
        exact hre _ _ _ _)
    -- Sum `hB_split` over `k : Fin N` and apply `pointwise_lieb_ineq` a.e.
    have hsum_B := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hB_split k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_B
    have hB_eq : (∑ k : Fin N, ∑ s, ∫ x, (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
          ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).re *
            (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
           (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).im *
            (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) +
        (∑ k : Fin N, ∑ s, ∫ x, f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) = B := by
      dsimp only [B]; congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hI : ∀ k : Fin N, Integrable (fun x => (1 / 2 : ℝ) * ∑ j : Fin N, ∑ a : Fin 3,
            ((fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).re *
              (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).re +
             (fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x (Pi.single j (eVec a))).im *
              (fderiv ℝ (ψ s) x (Pi.single j (eVec a))).im)) volume := fun k => by
          have hfk_cd : ContDiff ℝ 1 (fun z : Fin N → E3 => (f (z k) : ℂ) * ψ s z) :=
            (Complex.ofRealCLM.contDiff.comp (hf_cd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).contDiff))).mul (hψ_adm.1 s).1
          exact ((continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
            ((Complex.reCLM.continuous.comp ((hfk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
             (Complex.reCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
            ((Complex.imCLM.continuous.comp ((hfk_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
             (Complex.imCLM.continuous.comp (((hψ_adm.1 s).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)))).const_mul _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx => by
              by_contra hnot
              have hf0 : fderiv ℝ (ψ s) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (by simp)
              exact hx (by simp [hf0]))
        rw [← integral_finsetSum _ fun k _ => hI k]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hfsum : fderiv ℝ (Fψ s) x = ∑ k : Fin N, fderiv ℝ (fun z => (f (z k) : ℂ) * ψ s z) x := by
          have hFeq : Fψ s = fun z => ∑ k : Fin N, (f (z k) : ℂ) * ψ s z := by
            ext z; dsimp only [Fψ, F]; push_cast; rw [Finset.sum_mul]
          rw [hFeq]
          exact fderiv_fun_sum fun k _ =>
            ((Complex.ofRealCLM.contDiff.comp (hf_cd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) k).contDiff))).mul (hψ_adm.1 s).1).differentiable one_ne_zero x
        simp_rw [hfsum, sum_apply, Complex.re_sum, Complex.im_sum,
          Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hI : ∀ k : Fin N, Integrable (fun x => f (x k) * (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)) volume :=
          fun k => (integrable_coulomb_mul Z (hψ_adm.1 s).1 (hψ_adm.1 s).2).bdd_mul (c := M)
            (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_le_M _)
        rw [← integral_finsetSum _ fun k _ => hI k]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [F]; rw [Finset.sum_mul])
    have hIP_eq : ∑ k : Fin N, ∑ s, ∫ x, f (x k) * ‖ψ s x‖ ^ 2 = IP := by
      dsimp only [IP]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_finsetSum (f := fun k x => f (x k) * ‖ψ s x‖ ^ 2) _ fun k _ =>
        ((hf_cd.continuous.comp (continuous_apply k)).mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
            subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [F]; rw [Finset.sum_mul])
    rw [hB_eq, hIP_eq] at hsum_B
    -- Apply `pointwise_lieb_ineq` a.e. (outside the finite union of diagonals `{x i = x k}`)
    have hae_nd : ∀ᵐ x ∂(volume : Measure (Fin N → E3)), ∀ i k : Fin N, i ≠ k → x i ≠ x k := by
      refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun k => ?_
      by_cases hik : i ≠ k
      · rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
        have hset : ({x : Fin N → E3 | i ≠ k → x i ≠ x k})ᶜ = {x | x i = x k} := by
          ext x; simp [hik]
        rw [hset]; exact measure_diag_eq_zero hik
      · exact Filter.Eventually.of_forall fun x h => absurd h hik
    have hM_big_half : (N : ℝ) / (ε₀ / 2) ≤ M := by
      have heq : (N : ℝ) / (ε₀ / 2) = 2 * (N : ℝ) / ε₀ := by ring
      rw [heq]
    have hpt_int : -(Z : ℝ) * ε * (∑ s, ∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖) ≤
        (ε₀ / 2) * IP + ∑ k : Fin N, ∑ s, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
          ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) := by
      have hterm_s : ∀ s, -(Z : ℝ) * ε * (∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖) ≤
          (ε₀ / 2) * (∫ x, F x * ‖ψ s x‖ ^ 2) +
          ∑ k : Fin N, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) := by
        intro s
        have hIL : Integrable (fun x => -(Z : ℝ) * ε * ∑ k : Fin N, ‖ψ s x‖ ^ 2 / ‖x k‖) volume :=
          (integrable_finsetSum _ fun k _ =>
            (n_electron_nucleus_bound k (hψ_adm.1 s).1 (hψ_adm.1 s).2 zero_le_one).1).const_mul _
        have hIF : Integrable (fun x => (ε₀ / 2) * (F x * ‖ψ s x‖ ^ 2)) volume :=
          ((hF_cd.continuous.mul ((hψ_adm.1 s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx =>
              subset_tsupport (ψ s) fun h0 => hx (by simp [h0]))).const_mul _
        have hIk : ∀ k : Fin N, Integrable (fun x => f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)) volume := by
          intro k
          have hraw : Integrable (fun x => (-(Z : ℝ) / ‖x k‖ +
              ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) volume := by
            have heq : (fun x : Fin N → E3 => (-(Z : ℝ) / ‖x k‖ +
                ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) =
                fun x => -((Z : ℝ) * (‖ψ s x‖ ^ 2 / ‖x k‖)) +
                  ∑ i : Fin N, if i ≠ k then ‖ψ s x‖ ^ 2 / dist (x k) (x i) else 0 := by
              ext x; rw [add_mul, Finset.sum_mul]; congr 1
              · ring
              · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            rw [heq]
            exact (((n_electron_nucleus_bound k (hψ_adm.1 s).1 (hψ_adm.1 s).2 (Nat.cast_nonneg Z)).1.const_mul (Z : ℝ)).neg).add
              (integrable_finsetSum _ fun i _ => by
                by_cases hik : i ≠ k
                · exact (integrable_congr (Filter.Eventually.of_forall fun _ => if_pos hik)).mpr
                    (n_electron_pair_bound hik.symm (hψ_adm.1 s).1 (hψ_adm.1 s).2).1
                · exact (integrable_congr (Filter.Eventually.of_forall fun _ => if_neg hik)).mpr
                    (integrable_zero _ _ _))
          exact hraw.bdd_mul (c := M) (hf_cd.continuous.comp (continuous_apply k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_le_M _)
        have hm := integral_mono_ae hIL (hIF.add (integrable_finsetSum _ fun k _ => hIk k))
          (hae_nd.mono fun x hx => by
            have hlieb := pointwise_lieb_ineq hM_pos hε_pos (half_pos hε₀) hN_ge hM_big_half x hx
            have hm' := mul_le_mul_of_nonneg_right hlieb (sq_nonneg ‖ψ s x‖)
            have hL : (-(Z : ℝ) * ε * ∑ k : Fin N, 1 / ‖x k‖) * ‖ψ s x‖ ^ 2 =
                -(Z : ℝ) * ε * ∑ k : Fin N, ‖ψ s x‖ ^ 2 / ‖x k‖ := by
              rw [mul_assoc, Finset.sum_mul]; congr 1
              exact Finset.sum_congr rfl fun k _ => by ring
            have hR : ((ε₀ / 2) * (∑ k : Fin N, f (x k)) + ∑ k : Fin N, f (x k) * (-(Z : ℝ) / ‖x k‖ +
                ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0)) * ‖ψ s x‖ ^ 2 =
                (ε₀ / 2) * (F x * ‖ψ s x‖ ^ 2) + ∑ k : Fin N, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
                ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) := by
              rw [add_mul, Finset.sum_mul]; congr 1
              · dsimp only [F]; ring
              · exact Finset.sum_congr rfl fun k _ => by ring
            rw [hL, hR] at hm'; exact hm')
        have hsum_k_int : Integrable (fun x => ∑ k : Fin N, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)) volume :=
          integrable_finsetSum _ fun k _ => hIk k
        have hL_eq : ∫ x, -(Z : ℝ) * ε * ∑ k : Fin N, ‖ψ s x‖ ^ 2 / ‖x k‖ =
            -(Z : ℝ) * ε * ∑ k : Fin N, ∫ x, ‖ψ s x‖ ^ 2 / ‖x k‖ := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ =>
            (n_electron_nucleus_bound k (hψ_adm.1 s).1 (hψ_adm.1 s).2 zero_le_one).1]
        have hR_add := integral_add hIF hsum_k_int
        have hR_eq : ∫ x, ((ε₀ / 2) * (F x * ‖ψ s x‖ ^ 2) + ∑ k : Fin N, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)) =
            (ε₀ / 2) * (∫ x, F x * ‖ψ s x‖ ^ 2) + ∑ k : Fin N, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
            ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) := by
          rw [hR_add, integral_const_mul, integral_finsetSum _ fun k _ => hIk k]
        exact hL_eq.symm.trans_le (hm.trans_eq hR_eq)
      have hss := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm_s s
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hss
      rw [show (∑ k : Fin N, ∑ s, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
          ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2)) =
          ∑ s, ∑ k : Fin N, ∫ x, f (x k) * ((-(Z : ℝ) / ‖x k‖ +
          ∑ i : Fin N, if i ≠ k then 1 / dist (x k) (x i) else 0) * ‖ψ s x‖ ^ 2) from Finset.sum_comm]
      exact hss
    have hZn := mul_le_mul_of_nonneg_left hnuc_tot (show 0 ≤ (Z : ℝ) * ε by positivity)
    have hEn_dist : ((En - EN) / 2) * IP = En * IP - EN * IP - ((En - EN) / 2) * IP := by ring
    dsimp only [ε₀] at hpt_int ⊢
    linarith only [hpt_int, hsum_B, hZn, hEn_dist]
  -- Final contradiction!
  have h1 : 2 * t * ((ε₀ / 2) * c₀ - (Z : ℝ) * ε * C_nuc) ≤ 2 * t * (B - EN * IP) :=
    mul_le_mul_of_nonneg_left (by
      have hIp := mul_le_mul_of_nonneg_left hIP_ge (show 0 ≤ ε₀ / 2 by positivity)
      linarith only [hlower, hIp]) (by positivity)
  have h2 : δ ≤ 1 / 4 * (t * (ε₀ * c₀)) := (min_le_right _ _).trans_eq (by ring)
  have h3 : t ^ 2 * (kinetic Fψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Fψ - EN * normSq Fψ) ≤
      1 / 4 * (t * (ε₀ * c₀)) := by
    calc t ^ 2 * (kinetic Fψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) Fψ - EN * normSq Fψ)
        ≤ t ^ 2 * C_top := mul_le_mul_of_nonneg_left hQF_le (sq_nonneg t)
      _ = t * (t * C_top) := by ring
      _ ≤ t * (ε₀ * c₀ / 4) := mul_le_mul_of_nonneg_left ht_top ht_pos.le
      _ = 1 / 4 * (t * (ε₀ * c₀)) := by ring
  have hgap : 3 / 4 * (t * (ε₀ * c₀)) ≤ 2 * t * ((ε₀ / 2) * c₀ - (Z : ℝ) * ε * C_nuc) := by
    have hmul := mul_le_mul_of_nonneg_left hε_err ht_pos.le
    calc 3 / 4 * (t * (ε₀ * c₀))
        = t * (ε₀ * c₀) - 2 * (t * (ε₀ * c₀ / 8)) := by ring
      _ ≤ t * (ε₀ * c₀) - 2 * (t * ((Z : ℝ) * ε * C_nuc)) := by linarith only [hmul]
      _ = 2 * t * ((ε₀ / 2) * c₀ - (Z : ℝ) * ε * C_nuc) := by ring
  linarith only [hupper, h1, h2, h3, hgap, mul_pos ht_pos (mul_pos hε₀ hc₀_pos)]

end AtomsBindH1

theorem OMA.solution : OMA.R_atoms_bind_at_most_one_extra_electron_R1.H1 :=
  ⟨AtomsBindH1.atomEnergy_succ_le, AtomsBindH1.atomEnergy_le_succ_of_two_mul_le⟩
