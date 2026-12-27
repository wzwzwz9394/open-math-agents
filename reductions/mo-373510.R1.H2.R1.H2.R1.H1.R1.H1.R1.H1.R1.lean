import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Kuranishi Local Torelli and Lefschetz (1,1) for K3 Surfaces
(mo-373510.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1)

This file reduces OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 to three modular theorems:

1. H1 (Kuranishi local Torelli, Kahler stability, and rank-1 isotropic period):
   Every compact hyperkahler surface X is real-smoothly diffeomorphic to a compact hyperkahler
   surface Y equipped with a polydisc cover e, a smooth S^1-cocycle u, and a compatible real
   connection 1-form alpha whose curvature 2-form Theta = d alpha is of type (1,1), non-exact,
   isotropic (d xi = Theta wedge Theta), and generates the de Rham Chern classes of all
   holomorphic line bundles on (Y, e) over Z.
2. H2 (Local d-bar Poincare lemma on a polydisc in C^2):
   On any open polydisc Metric.ball z0 r in C^2, every smooth real 1-form alpha whose exterior
   derivative d alpha is of type (1,1) admits a smooth complex function phi solving
   d(Re phi)(I v) + d(Im phi)(v) = alpha(v).
3. H3 (Injectivity of c_1 : Pic(Y) -> H^2_dR(Y, R) on compact hyperkahler surfaces):
   On a compact hyperkahler surface with a polydisc cover, any holomorphic line bundle admitting
   a smooth Hermitian metric with exact Chern curvature 2-form is holomorphically trivial.

Inside main and section Helpers, we prove in Lean without extra assumptions:
- Two-variable holomorphic analyticity: every complex-differentiable function on an open subset
  of C^2 is complex-analytic (via the iterated Cauchy integral formula and polydisc power series).
- Koszul-Malgrange integrability: from H2 and the S^1-connection (u, alpha), we construct
  the holomorphic cocycle g and smooth Hermitian metric h with exact curvature K(h) = Theta.
- Smooth Hermitian metric existence: using SmoothPartitionOfUnity on a finite subcover of Y,
  every holomorphic cocycle c on (Y, e) admits a smooth positive Hermitian metric h_c.
- Pluriharmonic vanishing and infinite order of g in Pic(Y): if g^k admits a nowhere-vanishing
  global holomorphic section, then k * Theta is exact, forcing k = 0; in particular g is nontrivial.
- Generation of Pic(Y) by g (via H3) and maximum modulus + identity theorem on compact connected
  complex surfaces implying effective indecomposability Ind g and Ind g^{-1}.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_373510 IsManifold Function Relation ContinuousAlternatingMap ContinuousLinearMap
open scoped ContDiff Manifold Topology Real NNReal ENNReal

/-- H1 (Kuranishi local Torelli, Kahler stability, and rank-1 isotropic period). -/
def H1 : Prop :=
 let C := ComplexCoordinates 2; let M := ClosedComplexManifold.{0} 2; let I := Complex.I
 let J := (I • ContinuousLinearMap.id ℂ C).restrictScalars ℝ; let o := ofSubsingleton ℝ C ℝ (0 : Fin 1)
 ∀ X : M, IsHyperkahler X → ∃ Y : M, let A := Y.carrier
 ∃ (e : A → OpenPartialHomeomorph A C) (u : A → A → C → ℂ) (α : A → C → C →L[ℝ] ℝ)
   (ξ : A → C → C [⋀^Fin 3]→L[ℝ] ℝ),
 let B a := (e a).target; let T a b w := e b ((e a).symm w); let O a b := B a ∩ (e a).symm ⁻¹' (e b).source
 let d {k} (η : A → C → C [⋀^Fin k]→L[ℝ] ℝ) a := extDerivWithin (η a) (B a)
 let F {k} (η : A → C → C [⋀^Fin k]→L[ℝ] ℝ) := (∀ a, ContDiffOn ℝ ∞ (η a) (B a)) ∧
   ∀ a b, ∀ z ∈ O a b, (η b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = η a z
 let G (q : A → A → C → ℂ) := (∀ a, ∀ z ∈ B a, q a a z = 1) ∧
   ∀ a b d, ∀ z ∈ O a b, (e a).symm z ∈ (e d).source → q b d (T a b z) * q a b z = q a d z
 let Θ a := d (fun a w => o (α a w)) a
 IsHyperkahler Y ∧ Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, C), 𝓘(ℝ, C)⟯ A) ∧
 (∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C) ω A ∧ x ∈ (e x).source ∧ ∃ z r, 0 < r ∧ B x = Metric.ball z r) ∧
 (∀ a b, ContDiffOn ℝ ∞ (u a b) (O a b) ∧ ∀ z ∈ O a b, ‖u a b z‖ = 1) ∧ G u ∧
 (∀ a, ContDiffOn ℝ ∞ (α a) (B a)) ∧ (∀ a b, ∀ z ∈ O a b, ∀ v, fderiv ℝ (u a b) z v =
   -(I / 2) * u a b z * ↑(α b (T a b z) (fderiv ℝ (T a b) z v) - α a z v)) ∧
 (∀ a, ∀ z ∈ B a, ∀ v w, Θ a z ![I • v, I • w] = Θ a z ![v, w]) ∧
 (¬ ∃ β, F β ∧ ∀ a, ∀ z ∈ B a, d β a z = Θ a z) ∧ F ξ ∧
 (∀ a, ∀ z ∈ B a, ∀ v, let t := Θ a z; d ξ a z v = t ![v 0, v 1] * t ![v 2, v 3] -
   t ![v 0, v 2] * t ![v 1, v 3] + t ![v 0, v 3] * t ![v 1, v 2]) ∧
 ∀ c (h : A → C → ℝ), (∀ a b, AnalyticOnNhd ℂ (c a b) (O a b) ∧ ∀ z ∈ O a b, c a b z ≠ 0) → G c →
   (∀ a, ContDiffOn ℝ ∞ (h a) (B a) ∧ ∀ z ∈ B a, 0 < h a z) →
   (∀ a b, ∀ z ∈ O a b, h b (T a b z) * ‖c a b z‖ ^ 2 = h a z) →
   ∃ (k : ℤ), ∃ β, F β ∧ ∀ a, ∀ z ∈ B a,
     d (fun a w => o (-((fderiv ℝ (Real.log ∘ h a) w).comp J))) a z = (k : ℝ) • Θ a z + d β a z

/-- H2 (Local d-bar Poincare lemma on a polydisc in C^2). -/
def H2 : Prop :=
  let C2 := ComplexCoordinates 2
  ∀ (z₀ : C2) (r : ℝ), 0 < r →
    ∀ (α : C2 → C2 →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ α (Metric.ball z₀ r) →
      (∀ z ∈ Metric.ball z₀ r, ∀ v w : C2,
        extDerivWithin (fun u => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α u)) (Metric.ball z₀ r) z
          ![Complex.I • v, Complex.I • w] =
        extDerivWithin (fun u => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α u)) (Metric.ball z₀ r) z
          ![v, w]) →
      ∃ φ : C2 → ℂ, ContDiffOn ℝ ∞ φ (Metric.ball z₀ r) ∧
        ∀ z ∈ Metric.ball z₀ r, ∀ v : C2,
          fderiv ℝ (fun u => (φ u).re) z (Complex.I • v) +
          fderiv ℝ (fun u => (φ u).im) z v = α z v

/-- H3 (Injectivity of c_1 : Pic(Y) -> H^2_dR(Y, R) on compact hyperkahler surfaces). -/
def H3 : Prop :=
  let C2 := ComplexCoordinates 2; let M2 := ClosedComplexManifold.{0} 2
  let J := (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ
  ∀ (Y : M2), let A := Y.carrier
  ∀ (e : A → OpenPartialHomeomorph A C2) (c : A → A → C2 → ℂ) (h : A → C2 → ℝ)
    (β : A → C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ),
  let B a := (e a).target; let T a b w := e b ((e a).symm w)
  let Ov a b := B a ∩ (e a).symm ⁻¹' (e b).source
  let Coc (q : A → A → C2 → ℂ) := (∀ a b, AnalyticOnNhd ℂ (q a b) (Ov a b)) ∧
    (∀ a b z, z ∈ Ov a b → q a b z ≠ 0) ∧ (∀ a z, z ∈ B a → q a a z = 1) ∧
    ∀ a b d z, z ∈ Ov a b → (e a).symm z ∈ (e d).source → q b d (T a b z) * q a b z = q a d z
  let Sec (q : A → A → C2 → ℂ) (s : A → C2 → ℂ) :=
    (∀ a, AnalyticOnNhd ℂ (s a) (B a)) ∧ ∀ a b z, z ∈ Ov a b → s b (T a b z) = q a b z * s a z
  let K a := extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
    (-((fderiv ℝ (Real.log ∘ h a) w).comp J))) (B a)
  IsHyperkahler Y →
  (∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω A ∧ x ∈ (e x).source ∧ ∃ z r, 0 < r ∧ B x = Metric.ball z r) →
  Coc c →
  (∀ a, ContDiffOn ℝ ∞ (h a) (B a)) → (∀ a z, z ∈ B a → 0 < h a z) →
  (∀ a b z, z ∈ Ov a b → h b (T a b z) * ‖c a b z‖ ^ 2 = h a z) →
  (∀ a, ContDiffOn ℝ ∞ (β a) (B a)) →
  (∀ a b z, z ∈ Ov a b → (β b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = β a z) →
  (∀ a z, z ∈ B a → extDerivWithin (β a) (B a) z = K a z) →
  ∃ v, Sec c v ∧ ∀ a z, z ∈ B a → v a z ≠ 0

section Helpers

private abbrev C2 := ComplexCoordinates 2
private abbrev M2 := ClosedComplexManifold.{0} 2
private noncomputable abbrev J2 : C2 →L[ℝ] C2 :=
  (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ

private lemma isOpen_ov {Y : M2} (e : Y.carrier → OpenPartialHomeomorph Y.carrier C2)
    (a b : Y.carrier) :
    IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
  (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source

private lemma transition_contDiffOn_C {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) (a b : Y.carrier) :
    ContDiffOn ℂ ω (fun w => e b ((e a).symm w))
      ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := by
  have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas (he a) (he b)).1
  have hcont : ContDiffOn ℂ ω ((e a).symm ≫ₕ (e b)) ((e a).symm ≫ₕ (e b)).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  exact hcont

private lemma transition_differentiableAt_C {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) {a b : Y.carrier} {z : C2}
    (hz : z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source) :
    DifferentiableAt ℂ (fun w => e b ((e a).symm w)) z :=
  ((transition_contDiffOn_C he a b).contDiffAt ((isOpen_ov e a b).mem_nhds hz)).differentiableAt
    (by simp)

private lemma transition_contDiffAt_R {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) {a b : Y.carrier} {z : C2}
    (hz : z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source) :
    ContDiffAt ℝ ∞ (fun w => e b ((e a).symm w)) z :=
  (((transition_contDiffOn_C he a b).contDiffAt ((isOpen_ov e a b).mem_nhds hz)).restrict_scalars ℝ).of_le le_top

private lemma transition_fderiv_I {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) {a b : Y.carrier} {z : C2}
    (hz : z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source) (v : C2) :
    fderiv ℝ (fun w => e b ((e a).symm w)) z (Complex.I • v) =
      Complex.I • fderiv ℝ (fun w => e b ((e a).symm w)) z v := by
  have hd := transition_differentiableAt_C he hz
  have hfr : HasFDerivAt (fun w => e b ((e a).symm w))
      ((fderiv ℂ (fun w => e b ((e a).symm w)) z).restrictScalars ℝ) z :=
    hd.hasFDerivAt.restrictScalars ℝ
  rw [hfr.fderiv]
  exact (fderiv ℂ (fun w => e b ((e a).symm w)) z).map_smul Complex.I v

private lemma closedComplexManifold_isManifoldReal (Y : M2) :
    IsManifold 𝓘(ℝ, C2) ∞ Y.carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, C2) ∞ Y.carrier fun e e' he he' => ?_
  have hcomp := (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C2)) he he').1
  have hcont : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  simpa using (hcont.restrict_scalars ℝ).of_le le_top

private lemma complexChart_mem_realMaximalAtlas {Y : M2}
    {e : OpenPartialHomeomorph Y.carrier C2}
    (he : e ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    let _ := closedComplexManifold_isManifoldReal Y
    e ∈ maximalAtlas 𝓘(ℝ, C2) ∞ Y.carrier := by
  let _ := closedComplexManifold_isManifoldReal Y
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  have he'_max : e' ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier := IsManifold.subset_maximalAtlas he'
  have h12 := StructureGroupoid.compatible_of_mem_maximalAtlas he he'_max
  have h21 := StructureGroupoid.compatible_of_mem_maximalAtlas he'_max he
  have toReal : ∀ {f : OpenPartialHomeomorph C2 C2},
      f ∈ contDiffGroupoid ω 𝓘(ℂ, C2) → f ∈ contDiffGroupoid ∞ 𝓘(ℝ, C2) := by
    intro f hf
    refine ⟨?_, ?_⟩
    · have hc : ContDiffOn ℂ ω f f.source := by simpa [contDiffGroupoid, contDiffPregroupoid] using hf.1
      have hr : ContDiffOn ℝ ∞ f f.source := (hc.restrict_scalars ℝ).of_le le_top
      simpa [contDiffGroupoid, contDiffPregroupoid] using hr
    · have hc : ContDiffOn ℂ ω f.symm f.target := by simpa [contDiffGroupoid, contDiffPregroupoid] using hf.2
      have hr : ContDiffOn ℝ ∞ f.symm f.target := (hc.restrict_scalars ℝ).of_le le_top
      simpa [contDiffGroupoid, contDiffPregroupoid] using hr
  exact ⟨toReal h12, toReal h21⟩

/-! Part 1: Upgrading R-differentiable functions satisfying Cauchy-Riemann to C-differentiable -/

private lemma differentiableAt_C_of_CR {f : C2 → ℂ} {z : C2}
    (hd : DifferentiableAt ℝ f z)
    (hcr : ∀ v : C2, fderiv ℝ f z (Complex.I • v) = Complex.I * fderiv ℝ f z v) :
    DifferentiableAt ℂ f z := by
  let L : C2 →L[ℝ] ℂ := fderiv ℝ f z
  let Lc : C2 →L[ℂ] ℂ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c v => by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        rw [hc, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, L.map_add,
          L.map_smul, L.map_smul, hcr v]
        simp only [Complex.real_smul, RingHom.id_apply]
        ring
      cont := L.continuous }
  have hhas : HasFDerivAt f Lc z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hR := hd.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hR
    simpa [Lc, L] using hR
  exact hhas.differentiableAt

/-! Part 2: Koszul-Malgrange integrability from H2 -/

private lemma dbar_CR_relation {φ : C2 → ℂ} {α : C2 → C2 →L[ℝ] ℝ} {U : Set C2}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpde : ∀ z ∈ U, ∀ v : C2,
      fderiv ℝ (fun u => (φ u).re) z (Complex.I • v) +
      fderiv ℝ (fun u => (φ u).im) z v = α z v)
    {z : C2} (hz : z ∈ U) (v : C2) :
    fderiv ℝ φ z (Complex.I • v) - Complex.I * fderiv ℝ φ z v =
      (α z v : ℂ) + Complex.I * (α z (Complex.I • v) : ℂ) := by
  have hd : DifferentiableAt ℝ φ z := (hφ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hre : ∀ w : C2, fderiv ℝ (fun u => (φ u).re) z w = (fderiv ℝ φ z w).re := by
    intro w
    have h1 := (Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    exact congr_arg (fun L : C2 →L[ℝ] ℝ => L w) h1
  have him : ∀ w : C2, fderiv ℝ (fun u => (φ u).im) z w = (fderiv ℝ φ z w).im := by
    intro w
    have h1 := (Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    exact congr_arg (fun L : C2 →L[ℝ] ℝ => L w) h1
  have h1 := hpde z hz v
  have h2 := hpde z hz (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h2
  rw [hre, him] at h1
  rw [hre, him] at h2
  apply Complex.ext
  · simp [Complex.sub_re, Complex.mul_re, Complex.add_re, h1]
  · simp [Complex.sub_im, Complex.mul_im, Complex.add_im]
    linarith

private lemma curv_eq_theta_of_dbar {U : Set C2} (hU : IsOpen U)
    {α : C2 → C2 →L[ℝ] ℝ} {φ : C2 → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hpde : ∀ z ∈ U, ∀ v : C2,
      fderiv ℝ (fun u => (φ u).re) z (Complex.I • v) +
      fderiv ℝ (fun u => (φ u).im) z v = α z v)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => Real.exp (-(φ u).re)) w).comp J2))) U z =
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α w)) U z := by
  have hlog : (Real.log ∘ fun u => Real.exp (-(φ u).re)) = fun u => -(φ u).re := by
    funext u; exact Real.log_exp _
  have h1 : Set.EqOn
      (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (-((fderiv ℝ (Real.log ∘ fun u => Real.exp (-(φ u).re)) w).comp J2)))
      (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α w) +
        ((-1 : ℝ) • fun u => extDerivWithin (fun q => constOfIsEmpty ℝ C2 (Fin 0) ((φ q).im)) U u) w) U := by
    intro w hw
    dsimp only
    rw [Pi.smul_apply, hlog, extDerivWithin_constOfIsEmpty _ (hU.uniqueDiffWithinAt hw),
      fderivWithin_of_isOpen hU hw]
    have hneg : fderiv ℝ (fun u => -(φ u).re) w = - fderiv ℝ (fun u => (φ u).re) w := fderiv_neg
    rw [hneg]
    ext v
    change -(-(fderiv ℝ (fun u => (φ u).re) w) (Complex.I • v 0)) =
      α w (v 0) + (-1 : ℝ) * (fderiv ℝ (fun u => (φ u).im) w (v 0))
    have hp := hpde w hw (v 0)
    linarith
  rw [extDerivWithin_congr' h1 hz]
  have hre_cd : ContDiffOn ℝ ∞ (fun w => (φ w).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hφ
  have him_cd : ContDiffOn ℝ ∞ (fun w => (φ w).im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn hφ
  have hre_fd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w => (φ w).re)) U := by
    have h' := hre_cd.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)
    exact h'.congr fun w hw => (fderivWithin_of_isOpen hU hw).symm
  have him_fd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w => (φ w).im)) U := by
    have h' := him_cd.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)
    exact h'.congr fun w hw => (fderivWithin_of_isOpen hU hw).symm
  have hα_cont : ContDiffOn ℝ ∞ (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α w)) U := by
    have hα_eq : Set.EqOn (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α w))
        (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) ((fderiv ℝ (fun u => (φ u).re) w).comp J2) +
          ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (fderiv ℝ (fun u => (φ u).im) w)) U := by
      intro w hw
      ext v
      change α w (v 0) =
        fderiv ℝ (fun u => (φ u).re) w (Complex.I • v 0) + fderiv ℝ (fun u => (φ u).im) w (v 0)
      exact (hpde w hw (v 0)).symm
    let hc1 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J2
    let hc2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    have hL1 : ContDiffOn ℝ ∞ (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        ((fderiv ℝ (fun u => (φ u).re) w).comp J2)) U :=
      ((hc2.comp hc1).contDiff.comp_contDiffOn hre_fd).congr fun _ _ => rfl
    have hL2 : ContDiffOn ℝ ∞ (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (fderiv ℝ (fun u => (φ u).im) w)) U :=
      (hc2.contDiff.comp_contDiffOn him_fd).congr fun _ _ => rfl
    exact (hL1.add hL2).congr hα_eq
  have him0_cd : ContDiffOn ℝ ∞ (fun u => constOfIsEmpty ℝ C2 (Fin 0) ((φ u).im)) U :=
    (constOfIsEmptyLIE ℝ C2 ℝ (Fin 0)).toContinuousLinearMap.contDiff.comp_contDiffOn him_cd
  have hdiff1 : DifferentiableWithinAt ℝ (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α w)) U z :=
    (hα_cont.contDiffWithinAt hz).differentiableWithinAt (by simp)
  have hdiff2 : DifferentiableWithinAt ℝ
      (fun w => extDerivWithin (fun u => constOfIsEmpty ℝ C2 (Fin 0) ((φ u).im)) U w) U z := by
    have h_eq : Set.EqOn (fun w => extDerivWithin (fun u => constOfIsEmpty ℝ C2 (Fin 0) ((φ u).im)) U w)
        (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (fderivWithin ℝ (fun u => (φ u).im) U w)) U :=
      fun w hw => extDerivWithin_constOfIsEmpty _ (hU.uniqueDiffWithinAt hw)
    let hc2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    have hcd : ContDiffOn ℝ ∞
        (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (fderivWithin ℝ (fun u => (φ u).im) U w)) U :=
      (hc2.contDiff.comp_contDiffOn (him_cd.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp))).congr
        fun _ _ => rfl
    exact ((hcd.congr h_eq).contDiffWithinAt hz).differentiableWithinAt (by simp)
  rw [extDerivWithin_fun_add (hU.uniqueDiffWithinAt hz) hdiff1 (hdiff2.const_smul (-1 : ℝ)),
    extDerivWithin_smul (-1 : ℝ) _ (hU.uniqueDiffWithinAt hz),
    extDerivWithin_extDerivWithin_apply (him0_cd.contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hU.uniqueDiffOn (by rw [hU.interior_eq]; exact subset_closure hz) hz]
  simp

private lemma koszul_malgrange_cocycle_differentiableAt {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    {u : Y.carrier → Y.carrier → C2 → ℂ}
    {α : Y.carrier → C2 → C2 →L[ℝ] ℝ}
    {φ : Y.carrier → C2 → ℂ}
    (hu_sm : ∀ a b, ContDiffOn ℝ ∞ (u a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hu_conn : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ∀ v : C2,
      fderiv ℝ (u a b) z v =
        (-(Complex.I / 2)) * u a b z *
          ((α b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - α a z v : ℝ) : ℂ))
    (hφ_sm : ∀ a, ContDiffOn ℝ ∞ (φ a) (e a).target)
    (hφ_pde : ∀ a z, z ∈ (e a).target → ∀ v : C2,
      fderiv ℝ (fun w => (φ a w).re) z (Complex.I • v) +
      fderiv ℝ (fun w => (φ a w).im) z v = α a z v)
    {a b : Y.carrier} {z : C2}
    (hz : z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source) :
    DifferentiableAt ℂ
      (fun w => Complex.exp (φ b (e b ((e a).symm w)) / 2) * u a b w * Complex.exp (-(φ a w) / 2)) z := by
  let T : C2 → C2 := fun w => e b ((e a).symm w)
  have hTz : T z ∈ (e b).target := (e b).map_source hz.2
  have hT_cd : ContDiffAt ℝ ∞ T z := transition_contDiffAt_R he hz
  have hT_diff : DifferentiableAt ℝ T z := hT_cd.differentiableAt (by simp)
  have hφa_diff : DifferentiableAt ℝ (φ a) z :=
    ((hφ_sm a).contDiffAt ((e a).open_target.mem_nhds hz.1)).differentiableAt (by simp)
  have hφb_diff : DifferentiableAt ℝ (φ b) (T z) :=
    ((hφ_sm b).contDiffAt ((e b).open_target.mem_nhds hTz)).differentiableAt (by simp)
  have hu_diff : DifferentiableAt ℝ (u a b) z :=
    ((hu_sm a b).contDiffAt ((isOpen_ov e a b).mem_nhds hz)).differentiableAt (by simp)
  let A : C2 → ℂ := fun w => Complex.exp (φ b (T w) / 2)
  let B : C2 → ℂ := fun w => u a b w
  let C : C2 → ℂ := fun w => Complex.exp (-(φ a w) / 2)
  have hcomp_b : HasFDerivAt (fun w => φ b (T w) / 2)
      (((1 / 2 : ℂ) • (fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z))) z := by
    have h1 : HasFDerivAt (fun w => φ b (T w)) ((fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z)) z :=
      hφb_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt
    have h2 : (fun w => φ b (T w) / 2) = fun w => (1 / 2 : ℂ) * φ b (T w) := by
      funext w; ring
    rw [h2]
    simpa [ContinuousLinearMap.smul_apply] using h1.const_mul (1 / 2 : ℂ)
  have hA : HasFDerivAt A
      (A z • ((1 / 2 : ℂ) • (fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z))) z := by
    have hexpR := ((Complex.hasDerivAt_exp (φ b (T z) / 2)).hasFDerivAt).restrictScalars ℝ
    have h1 := hexpR.comp z hcomp_b
    have hlin : (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (φ b (T z) / 2)))).comp
        ((1 / 2 : ℂ) • (fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z)) =
        A z • ((1 / 2 : ℂ) • (fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z)) := by
      ext v; simp [A, mul_comm]
    rwa [hlin] at h1
  have hcomp_a : HasFDerivAt (fun w => -(φ a w) / 2)
      ((-(1 / 2 : ℂ)) • fderiv ℝ (φ a) z) z := by
    have h2 : (fun w => -(φ a w) / 2) = fun w => (-(1 / 2 : ℂ)) * φ a w := by
      funext w; ring
    rw [h2]
    simpa [ContinuousLinearMap.smul_apply] using hφa_diff.hasFDerivAt.const_mul (-(1 / 2 : ℂ))
  have hC : HasFDerivAt C (C z • ((-(1 / 2 : ℂ)) • fderiv ℝ (φ a) z)) z := by
    have hexpR := ((Complex.hasDerivAt_exp (-(φ a z) / 2)).hasFDerivAt).restrictScalars ℝ
    have h1 := hexpR.comp z hcomp_a
    have hlin : (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-(φ a z) / 2)))).comp
        ((-(1 / 2 : ℂ)) • fderiv ℝ (φ a) z) =
        C z • ((-(1 / 2 : ℂ)) • fderiv ℝ (φ a) z) := by
      ext v; simp [C, mul_comm]
    rwa [hlin] at h1
  have hAB : HasFDerivAt (fun w => A w * B w)
      (A z • fderiv ℝ B z + B z • (A z • ((1 / 2 : ℂ) • (fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z)))) z :=
    hA.mul hu_diff.hasFDerivAt
  have hABC : HasFDerivAt (fun w => A w * B w * C w)
      ((A z * B z) • (C z • ((-(1 / 2 : ℂ)) • fderiv ℝ (φ a) z)) +
        C z • (A z • fderiv ℝ B z + B z • (A z • ((1 / 2 : ℂ) • (fderiv ℝ (φ b) (T z)).comp (fderiv ℝ T z))))) z :=
    hAB.mul hC
  refine differentiableAt_C_of_CR hABC.differentiableAt fun v => ?_
  rw [hABC.fderiv]
  have hTI : fderiv ℝ T z (Complex.I • v) = Complex.I • fderiv ℝ T z v :=
    transition_fderiv_I he hz v
  have hCRb := dbar_CR_relation (e b).open_target (hφ_sm b) (hφ_pde b) hTz (fderiv ℝ T z v)
  have hCRa := dbar_CR_relation (e a).open_target (hφ_sm a) (hφ_pde a) hz.1 v
  have huI := hu_conn a b z hz (Complex.I • v)
  have huv := hu_conn a b z hz v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, hTI]
  change (A z * B z) * (C z * (-(1 / 2) * fderiv ℝ (φ a) z (Complex.I • v))) +
      C z * (A z * fderiv ℝ (u a b) z (Complex.I • v) +
        B z * (A z * (1 / 2 * fderiv ℝ (φ b) (T z) (Complex.I • fderiv ℝ T z v)))) =
    Complex.I * ((A z * B z) * (C z * (-(1 / 2) * fderiv ℝ (φ a) z v)) +
      C z * (A z * fderiv ℝ (u a b) z v +
        B z * (A z * (1 / 2 * fderiv ℝ (φ b) (T z) (fderiv ℝ T z v)))))
  rw [huI, huv, hTI]
  have hfb : fderiv ℝ (φ b) (T z) (Complex.I • fderiv ℝ T z v) =
      Complex.I * fderiv ℝ (φ b) (T z) (fderiv ℝ T z v) +
        (α b (T z) (fderiv ℝ T z v) : ℂ) +
        Complex.I * (α b (T z) (Complex.I • fderiv ℝ T z v) : ℂ) := by
    linear_combination hCRb
  have hfa : fderiv ℝ (φ a) z (Complex.I • v) =
      Complex.I * fderiv ℝ (φ a) z v + (α a z v : ℂ) + Complex.I * (α a z (Complex.I • v) : ℂ) := by
    linear_combination hCRa
  rw [hfb, hfa]
  simp only [Complex.ofReal_sub, B]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! Part 3: Smooth Hermitian metric existence on any holomorphic cocycle -/

private lemma norm_sq_contDiffOn {U : Set C2} {f : C2 → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun z => ‖f z‖ ^ 2) U := by
  have heq : (fun z => ‖f z‖ ^ 2) = fun z => (f z).re ^ 2 + (f z).im ^ 2 := by
    funext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  have hre : ContDiffOn ℝ ∞ (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn hf
  have him : ContDiffOn ℝ ∞ (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn hf
  exact (hre.pow 2).add (him.pow 2)

private lemma exists_hermitian_metric {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source)
    {c : Y.carrier → Y.carrier → C2 → ℂ}
    (hc_an : ∀ a b, AnalyticOnNhd ℂ (c a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hc_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → c a b z ≠ 0)
    (hc_coc : ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (e a).symm z ∈ (e d).source → c b d (e b ((e a).symm z)) * c a b z = c a d z) :
    ∃ h : Y.carrier → C2 → ℝ,
      (∀ a, ContDiffOn ℝ ∞ (h a) (e a).target) ∧
      (∀ a z, z ∈ (e a).target → 0 < h a z) ∧
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        h b (e b ((e a).symm z)) * ‖c a b z‖ ^ 2 = h a z) := by
  letI : IsManifold 𝓘(ℝ, C2) ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
  have hcov : (Set.univ : Set Y.carrier) ⊆ ⋃ a : Y.carrier, (e a).source := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, (he x).2⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun a => (e a).source)
    (fun a => (e a).open_source) hcov
  have hcovS : (Set.univ : Set Y.carrier) ⊆ ⋃ i : S, (e i.1).source := by
    intro x hx
    have hx' := hS hx
    simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
    rcases hx' with ⟨a, haS, hxa⟩
    exact ⟨⟨a, haS⟩, hxa⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, C2))
    (M := Y.carrier) isClosed_univ (fun i : S => (e i.1).source)
    (fun i => (e i.1).open_source) hcovS
  classical
  let term (i : S) (a : Y.carrier) (z : C2) : ℝ :=
    if (e a).symm z ∈ (e i.1).source then ρ i ((e a).symm z) * ‖c a i.1 z‖ ^ 2 else 0
  let h : Y.carrier → C2 → ℝ := fun a z => ∑ i : S, term i a z
  have hsymm_cd : ∀ a z, z ∈ (e a).target →
      ContMDiffAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) ∞ (e a).symm z := by
    intro a z hz
    have hea : e a ∈ maximalAtlas 𝓘(ℝ, C2) ∞ Y.carrier := complexChart_mem_realMaximalAtlas (he a).1
    exact contMDiffAt_symm_of_mem_maximalAtlas hea hz
  refine ⟨h, ?_, ?_, ?_⟩
  · intro a z hz
    -- Show each summand is ContDiffAt at z
    have hterm_cd : ∀ i : S, ContDiffAt ℝ ∞ (term i a) z := by
      intro i
      by_cases hmem : (e a).symm z ∈ (e i.1).source
      · have hz_ov : z ∈ (e a).target ∩ (e a).symm ⁻¹' (e i.1).source := ⟨hz, hmem⟩
        have hov_open := isOpen_ov e a i.1
        have hev : term i a =ᶠ[𝓝 z] fun w => ρ i ((e a).symm w) * ‖c a i.1 w‖ ^ 2 := by
          filter_upwards [hov_open.mem_nhds hz_ov] with w hw
          have hw2 : (e a).symm w ∈ (e i.1).source := hw.2
          simp [term, hw2]
        have hρ_cd : ContDiffAt ℝ ∞ (fun w => ρ i ((e a).symm w)) z := by
          have h1 : ContMDiffAt 𝓘(ℝ, C2) 𝓘(ℝ) ∞ (fun w => ρ i ((e a).symm w)) z :=
            ((ρ i).contMDiff.contMDiffAt).comp z (hsymm_cd a z hz)
          exact h1.contDiffAt
        have hc_cd : ContDiffAt ℝ ∞ (fun w => ‖c a i.1 w‖ ^ 2) z := by
          have han : ContDiffOn ℝ ∞ (c a i.1) ((e a).target ∩ (e a).symm ⁻¹' (e i.1).source) :=
            ((hc_an a i.1).contDiffOn (n := ∞) hov_open.uniqueDiffOn).restrict_scalars ℝ
          exact (norm_sq_contDiffOn han).contDiffAt (hov_open.mem_nhds hz_ov)
        exact (hρ_cd.mul hc_cd).congr_of_eventuallyEq hev
      · have hnot_ts : (e a).symm z ∉ tsupport (ρ i) := fun hts => hmem (hρ_sub i hts)
        have hopen_compl : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (tsupport (ρ i))ᶜ) :=
          (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target isClosed_closure.isOpen_compl
        have hev : term i a =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_compl.mem_nhds ⟨hz, hnot_ts⟩] with w hw
          have hzero : ρ i ((e a).symm w) = 0 := image_eq_zero_of_notMem_tsupport hw.2
          simp [term, hzero]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    exact (ContDiffAt.sum fun i _ => hterm_cd i).contDiffWithinAt
  · intro a z hz
    have hsum1 : ∑ i : S, ρ i ((e a).symm z) = 1 := by
      have h1 := ρ.sum_eq_one (x := (e a).symm z) (Set.mem_univ _)
      rwa [finsum_eq_sum_of_fintype] at h1
    have hex_pos : ∃ i : S, 0 < ρ i ((e a).symm z) := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : S, ρ i ((e a).symm z) ≤ 0 :=
        Finset.sum_nonpos fun i _ => hall i
      linarith
    rcases hex_pos with ⟨i₀, hi₀⟩
    have hmem₀ : (e a).symm z ∈ (e i₀.1).source :=
      hρ_sub i₀ (subset_closure (Function.mem_support.mpr hi₀.ne'))
    have hterm_pos : 0 < term i₀ a z := by
      simp only [term, hmem₀, ↓reduceIte]
      exact mul_pos hi₀ (sq_pos_of_pos (norm_pos_iff.mpr (hc_ne a i₀.1 z ⟨hz, hmem₀⟩)))
    have hterm_nonneg : ∀ i : S, 0 ≤ term i a z := by
      intro i
      dsimp only [term]
      split_ifs
      · exact mul_nonneg (ρ.nonneg i _) (sq_nonneg _)
      · exact le_rfl
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ => hterm_nonneg i) (Finset.mem_univ i₀))
  · intro a b z hz
    dsimp only [h]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsymm_eq : (e b).symm (e b ((e a).symm z)) = (e a).symm z := (e b).left_inv hz.2
    dsimp only [term]
    rw [hsymm_eq]
    by_cases hmem : (e a).symm z ∈ (e i.1).source
    · simp only [hmem, ↓reduceIte]
      rw [mul_assoc, ← mul_pow, ← norm_mul, hc_coc a b i.1 z hz hmem]
    · simp [hmem]

/-! Part 4: Pluriharmonic vanishing and infinite order of g in Pic(Y) -/

private lemma coc_zpow {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {g : Y.carrier → Y.carrier → C2 → ℂ}
    (hg_an : ∀ a b, AnalyticOnNhd ℂ (g a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hg_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → g a b z ≠ 0)
    (hg_id : ∀ a z, z ∈ (e a).target → g a a z = 1)
    (hg_coc : ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (e a).symm z ∈ (e d).source → g b d (e b ((e a).symm z)) * g a b z = g a d z)
    (k : ℤ) :
    (∀ a b, AnalyticOnNhd ℂ (fun z => (g a b z) ^ k) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) ∧
    (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → (g a b z) ^ k ≠ 0) ∧
    (∀ a z, z ∈ (e a).target → (g a a z) ^ k = 1) ∧
    (∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (e a).symm z ∈ (e d).source → (g b d (e b ((e a).symm z))) ^ k * (g a b z) ^ k = (g a d z) ^ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b z hz
    cases k with
    | ofNat n => exact (hg_an a b z hz).pow n
    | negSucc n => exact ((hg_an a b z hz).pow (n + 1)).inv (pow_ne_zero _ (hg_ne a b z hz))
  · intro a b z hz
    exact zpow_ne_zero k (hg_ne a b z hz)
  · intro a z hz
    rw [hg_id a z hz, one_zpow]
  · intro a b d z hab hd
    rw [← mul_zpow, hg_coc a b d z hab hd]

private lemma herm_zpow {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {g : Y.carrier → Y.carrier → C2 → ℂ} {h : Y.carrier → C2 → ℝ}
    (hh_sm : ∀ a, ContDiffOn ℝ ∞ (h a) (e a).target)
    (hh_pos : ∀ a z, z ∈ (e a).target → 0 < h a z)
    (hh_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      h b (e b ((e a).symm z)) * ‖g a b z‖ ^ 2 = h a z)
    (k : ℤ) :
    (∀ a, ContDiffOn ℝ ∞ (fun z => (h a z) ^ k) (e a).target) ∧
    (∀ a z, z ∈ (e a).target → 0 < (h a z) ^ k) ∧
    (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (h b (e b ((e a).symm z))) ^ k * ‖(g a b z) ^ k‖ ^ 2 = (h a z) ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases k with
    | ofNat n => exact (hh_sm a).pow n
    | negSucc n => exact ((hh_sm a).pow (n + 1)).inv fun z hz => pow_ne_zero _ (hh_pos a z hz).ne'
  · intro a z hz
    exact zpow_pos (hh_pos a z hz) k
  · intro a b z hz
    rw [norm_zpow, ← zpow_natCast (‖g a b z‖ ^ k) 2, ← zpow_mul, mul_comm k ((2 : ℕ) : ℤ), zpow_mul,
      zpow_natCast, ← mul_zpow, hh_tr a b z hz]

private lemma curv_zpow {U : Set C2} (hU : IsOpen U) {h : C2 → ℝ}
    (hh_pos : ∀ z ∈ U, 0 < h z) (k : ℤ) {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => (h u) ^ k) w).comp J2))) U z =
    (k : ℝ) • extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h) w).comp J2))) U z := by
  have hev : (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => (h u) ^ k) w).comp J2))) =ᶠ[𝓝 z]
    fun w => (k : ℝ) • ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h) w).comp J2)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hlog_ev : (Real.log ∘ fun u => (h u) ^ k) =ᶠ[𝓝 w] ((k : ℝ) • (Real.log ∘ h)) := by
      filter_upwards [hU.mem_nhds hw] with u hu
      exact Real.log_zpow (h u) k
    have hfd : fderiv ℝ (Real.log ∘ fun u => (h u) ^ k) w =
        (k : ℝ) • fderiv ℝ (Real.log ∘ h) w := by
      rw [hlog_ev.fderiv_eq]
      exact congr_fun (fderiv_const_smul_field (k : ℝ)) w
    rw [hfd]
    ext v
    change -(↑k * (fderiv ℝ (Real.log ∘ h) w) (Complex.I • v 0)) =
      ↑k * -((fderiv ℝ (Real.log ∘ h) w) (Complex.I • v 0))
    ring
  rw [hev.extDerivWithin_eq_nhds, extDerivWithin_fun_smul (k : ℝ) _ (hU.uniqueDiffWithinAt hz)]

private lemma curv_mul {U : Set C2} (hU : IsOpen U) {h₁ h₂ : C2 → ℝ}
    (h1_sm : ContDiffOn ℝ ∞ h₁ U) (h1_pos : ∀ z ∈ U, 0 < h₁ z)
    (h2_sm : ContDiffOn ℝ ∞ h₂ U) (h2_pos : ∀ z ∈ U, 0 < h₂ z)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => h₁ u * h₂ u) w).comp J2))) U z =
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h₁) w).comp J2))) U z +
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h₂) w).comp J2))) U z := by
  have hev : (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => h₁ u * h₂ u) w).comp J2))) =ᶠ[𝓝 z]
    fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (-((fderiv ℝ (Real.log ∘ h₁) w).comp J2)) +
      ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (-((fderiv ℝ (Real.log ∘ h₂) w).comp J2)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hlog_ev : (Real.log ∘ fun u => h₁ u * h₂ u) =ᶠ[𝓝 w]
        fun u => Real.log (h₁ u) + Real.log (h₂ u) := by
      filter_upwards [hU.mem_nhds hw] with u hu
      exact Real.log_mul (h1_pos u hu).ne' (h2_pos u hu).ne'
    have hd1 : DifferentiableAt ℝ (Real.log ∘ h₁) w :=
      ((h1_sm.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).log (h1_pos w hw).ne'
    have hd2 : DifferentiableAt ℝ (Real.log ∘ h₂) w :=
      ((h2_sm.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).log (h2_pos w hw).ne'
    have hfd : fderiv ℝ (Real.log ∘ fun u => h₁ u * h₂ u) w =
        fderiv ℝ (Real.log ∘ h₁) w + fderiv ℝ (Real.log ∘ h₂) w := by
      rw [hlog_ev.fderiv_eq]
      exact fderiv_fun_add hd1 hd2
    rw [hfd]
    ext v
    change -((fderiv ℝ (Real.log ∘ h₁) w) (Complex.I • v 0) +
        (fderiv ℝ (Real.log ∘ h₂) w) (Complex.I • v 0)) =
      -((fderiv ℝ (Real.log ∘ h₁) w) (Complex.I • v 0)) +
        -((fderiv ℝ (Real.log ∘ h₂) w) (Complex.I • v 0))
    ring
  have hcd1 : ContDiffOn ℝ ∞ (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h₁) w).comp J2))) U := by
    have hlog1 : ContDiffOn ℝ ∞ (Real.log ∘ h₁) U :=
      h1_sm.log fun w hw => (h1_pos w hw).ne'
    have hfd1 : ContDiffOn ℝ ∞ (fderiv ℝ (Real.log ∘ h₁)) U :=
      (hlog1.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)).congr fun w hw =>
        (fderivWithin_of_isOpen hU hw).symm
    let L : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      -((ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J2))
    exact L.contDiff.comp_contDiffOn hfd1
  have hcd2 : ContDiffOn ℝ ∞ (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ h₂) w).comp J2))) U := by
    have hlog2 : ContDiffOn ℝ ∞ (Real.log ∘ h₂) U :=
      h2_sm.log fun w hw => (h2_pos w hw).ne'
    have hfd2 : ContDiffOn ℝ ∞ (fderiv ℝ (Real.log ∘ h₂)) U :=
      (hlog2.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)).congr fun w hw =>
        (fderivWithin_of_isOpen hU hw).symm
    let L : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      -((ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J2))
    exact L.contDiff.comp_contDiffOn hfd2
  rw [hev.extDerivWithin_eq_nhds,
    extDerivWithin_fun_add (hU.uniqueDiffWithinAt hz)
      ((hcd1.contDiffWithinAt hz).differentiableWithinAt (by simp))
      ((hcd2.contDiffWithinAt hz).differentiableWithinAt (by simp))]

private lemma pluriharmonic_curv_zero {U : Set C2} (hU : IsOpen U) {v : C2 → ℂ}
    (hv_an : AnalyticOnNhd ℂ v U) (hv_ne : ∀ w ∈ U, v w ≠ 0) {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => ‖v u‖ ^ 2) w).comp J2))) U z = 0 := by
  let q : C2 → ℂ := fun w => v w / v z
  have hqz : q z = 1 := div_self (hv_ne z hz)
  have hq_cont : ContinuousAt q z :=
    ((hv_an z hz).continuousAt).div_const (v z)
  have hq_slit : ∀ᶠ w in 𝓝 z, q w ∈ Complex.slitPlane ∧ w ∈ U := by
    have h1 : Complex.slitPlane ∈ 𝓝 (1 : ℂ) :=
      Complex.isOpen_slitPlane.mem_nhds (Or.inl one_pos)
    rw [← hqz] at h1
    exact Filter.Eventually.and (hq_cont.preimage_mem_nhds h1) (hU.mem_nhds hz)
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := eventually_nhds_iff.mp hq_slit
  let g : C2 → ℂ := fun w => Complex.log (q w)
  have hg_cd_C : ContDiffOn ℂ ∞ g V := by
    intro w hw
    have hq_cd : ContDiffAt ℂ ∞ q w :=
      ((hv_an w (hV_sub w hw).2).contDiffAt (n := ∞)).div_const (v z)
    have hlog_cd : ContDiffAt ℂ ∞ Complex.log (q w) := Complex.contDiffAt_log (hV_sub w hw).1
    exact (hlog_cd.comp w hq_cd).contDiffWithinAt
  have hg_cd_R : ContDiffOn ℝ ∞ g V := hg_cd_C.restrict_scalars ℝ
  have hev_form : (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
      (-((fderiv ℝ (Real.log ∘ fun u => ‖v u‖ ^ 2) w).comp J2))) =ᶠ[𝓝 z]
    fun w => extDerivWithin (fun u => constOfIsEmpty ℝ C2 (Fin 0) (2 * (g u).im)) V w := by
    filter_upwards [hV_open.mem_nhds hzV] with w hw
    rw [extDerivWithin_constOfIsEmpty _ (hV_open.uniqueDiffWithinAt hw),
      fderivWithin_of_isOpen hV_open hw]
    have hlog_ev : (Real.log ∘ fun u => ‖v u‖ ^ 2) =ᶠ[𝓝 w]
        fun u => ((2 : ℝ) • fun t => (g t).re) u + 2 * Real.log ‖v z‖ := by
      filter_upwards [hV_open.mem_nhds hw] with u hu
      have hre : (g u).re = Real.log ‖v u‖ - Real.log ‖v z‖ := by
        simp only [g, q, Complex.log_re, norm_div]
        exact Real.log_div (norm_ne_zero_iff.mpr (hv_ne u (hV_sub u hu).2))
          (norm_ne_zero_iff.mpr (hv_ne z hz))
      change Real.log (‖v u‖ ^ 2) = (2 : ℝ) * (g u).re + 2 * Real.log ‖v z‖
      rw [Real.log_pow, hre]
      ring
    have hgw_C : DifferentiableAt ℂ g w :=
      (hg_cd_C.contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by simp)
    have hfd_re : fderiv ℝ (Real.log ∘ fun u => ‖v u‖ ^ 2) w =
        (2 : ℝ) • fderiv ℝ (fun u => (g u).re) w := by
      rw [hlog_ev.fderiv_eq, fderiv_add_const]
      exact congr_fun (fderiv_const_smul_field (2 : ℝ)) w
    ext ξ
    rw [hfd_re]
    change -(2 * (fderiv ℝ (fun u => (g u).re) w) (Complex.I • ξ 0)) =
      (fderiv ℝ (fun u => 2 * (g u).im) w) (ξ 0)
    have hre_f : fderiv ℝ (fun u => (g u).re) w (Complex.I • ξ 0) =
        (fderiv ℂ g w (Complex.I • ξ 0)).re := by
      have h1 := (Complex.reCLM.hasFDerivAt.comp w (hgw_C.hasFDerivAt.restrictScalars ℝ)).fderiv
      exact congr_arg (fun L : C2 →L[ℝ] ℝ => L (Complex.I • ξ 0)) h1
    have him_f : fderiv ℝ (fun u => 2 * (g u).im) w (ξ 0) =
        2 * (fderiv ℂ g w (ξ 0)).im := by
      have h1 := (((2 : ℝ) • Complex.imCLM).hasFDerivAt.comp w
        (hgw_C.hasFDerivAt.restrictScalars ℝ)).fderiv
      have h2 : (fun u => 2 * (g u).im) = ((2 : ℝ) • Complex.imCLM) ∘ g := by
        funext u; simp [smul_eq_mul]
      rw [h2, h1]
      simp [smul_eq_mul]
    rw [hre_f, him_f, (fderiv ℂ g w).map_smul Complex.I (ξ 0)]
    simp [Complex.mul_re]
  rw [hev_form.extDerivWithin_eq_nhds]
  have hev_V : extDerivWithin (fun w => extDerivWithin (fun u =>
      constOfIsEmpty ℝ C2 (Fin 0) (2 * (g u).im)) V w) U z =
    extDerivWithin (fun w => extDerivWithin (fun u =>
      constOfIsEmpty ℝ C2 (Fin 0) (2 * (g u).im)) V w) V z := by
    rw [extDerivWithin, extDerivWithin, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hV_open hzV]
  rw [hev_V]
  have him_cd : ContDiffOn ℝ ∞ (fun u => constOfIsEmpty ℝ C2 (Fin 0) (2 * (g u).im)) V := by
    have h1 : ContDiffOn ℝ ∞ (fun u => 2 * (g u).im) V :=
      ((2 : ℝ) • Complex.imCLM).contDiff.comp_contDiffOn hg_cd_R
    exact (constOfIsEmptyLIE ℝ C2 ℝ (Fin 0)).toContinuousLinearMap.contDiff.comp_contDiffOn h1
  exact extDerivWithin_extDerivWithin_apply (him_cd.contDiffWithinAt hzV)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    hV_open.uniqueDiffOn (by rw [hV_open.interior_eq]; exact subset_closure hzV) hzV

private lemma trivial_zpow_implies_zero {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source)
    {g : Y.carrier → Y.carrier → C2 → ℂ} {h : Y.carrier → C2 → ℝ}
    (hh_sm : ∀ a, ContDiffOn ℝ ∞ (h a) (e a).target)
    (hh_pos : ∀ a z, z ∈ (e a).target → 0 < h a z)
    (hh_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      h b (e b ((e a).symm z)) * ‖g a b z‖ ^ 2 = h a z)
    (hnonex : ¬ ∃ β : Y.carrier → C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ a, ContDiffOn ℝ ∞ (β a) (e a).target) ∧
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        (β b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = β a z) ∧
      (∀ a z, z ∈ (e a).target → extDerivWithin (β a) (e a).target z =
        extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
          (-((fderiv ℝ (Real.log ∘ h a) w).comp J2))) (e a).target z))
    {k : ℤ} {v : Y.carrier → C2 → ℂ}
    (hv_an : ∀ a, AnalyticOnNhd ℂ (v a) (e a).target)
    (hv_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      v b (e b ((e a).symm z)) = (g a b z) ^ k * v a z)
    (hv_ne : ∀ a z, z ∈ (e a).target → v a z ≠ 0) :
    k = 0 := by
  by_contra hk0
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  -- F a z = (h a z)^k * ‖v a z‖^2 is a global positive smooth function on Y
  let F (a : Y.carrier) (z : C2) : ℝ := (h a z) ^ k * ‖v a z‖ ^ 2
  have hF_sm : ∀ a, ContDiffOn ℝ ∞ (F a) (e a).target := fun a =>
    ((herm_zpow hh_sm hh_pos hh_tr k).1 a).mul
      (norm_sq_contDiffOn (((hv_an a).contDiffOn (n := ∞) (e a).open_target.uniqueDiffOn).restrict_scalars ℝ))
  have hF_pos : ∀ a z, z ∈ (e a).target → 0 < F a z := fun a z hz =>
    mul_pos (zpow_pos (hh_pos a z hz) k) (sq_pos_of_pos (norm_pos_iff.mpr (hv_ne a z hz)))
  have hF_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      F b (e b ((e a).symm z)) = F a z := by
    intro a b z hz
    dsimp only [F]
    rw [hv_tr a b z hz, norm_mul, mul_pow, ← mul_assoc, (herm_zpow hh_sm hh_pos hh_tr k).2.2 a b z hz]
  let β (a : Y.carrier) (w : C2) : C2 [⋀^Fin 1]→L[ℝ] ℝ :=
    (k : ℝ)⁻¹ • ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (-((fderiv ℝ (Real.log ∘ F a) w).comp J2))
  apply hnonex
  refine ⟨β, ?_, ?_, ?_⟩
  · intro a
    have hlogF : ContDiffOn ℝ ∞ (Real.log ∘ F a) (e a).target :=
      (hF_sm a).log fun z hz => (hF_pos a z hz).ne'
    have hfdF : ContDiffOn ℝ ∞ (fderiv ℝ (Real.log ∘ F a)) (e a).target :=
      (hlogF.fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp)).congr fun z hz =>
        (fderivWithin_of_isOpen (e a).open_target hz).symm
    let L : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (k : ℝ)⁻¹ • (-((ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J2)))
    exact L.contDiff.comp_contDiffOn hfdF
  · intro a b z hz
    have hT_cd : ContDiffAt ℝ ∞ (fun w => e b ((e a).symm w)) z :=
      transition_contDiffAt_R (fun x => (he x).1) hz
    have hT_diff : DifferentiableAt ℝ (fun w => e b ((e a).symm w)) z :=
      hT_cd.differentiableAt (by simp)
    have hTz : e b ((e a).symm z) ∈ (e b).target := (e b).map_source hz.2
    have hFb_diff : DifferentiableAt ℝ (Real.log ∘ F b) (e b ((e a).symm z)) :=
      (((hF_sm b).contDiffAt ((e b).open_target.mem_nhds hTz)).differentiableAt (by simp)).log
        (hF_pos b _ hTz).ne'
    have hcomp_ev : (Real.log ∘ F a) =ᶠ[𝓝 z] (Real.log ∘ F b) ∘ (fun w => e b ((e a).symm w)) := by
      filter_upwards [(isOpen_ov e a b).mem_nhds hz] with w hw
      exact congr_arg Real.log (hF_tr a b w hw).symm
    have hfd_eq : fderiv ℝ (Real.log ∘ F a) z =
        (fderiv ℝ (Real.log ∘ F b) (e b ((e a).symm z))).comp
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) := by
      rw [hcomp_ev.fderiv_eq]
      exact (hFb_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt).fderiv
    ext ξ
    change (k : ℝ)⁻¹ * -((fderiv ℝ (Real.log ∘ F b) (e b ((e a).symm z)))
        (Complex.I • (fderiv ℝ (fun w => e b ((e a).symm w)) z) (ξ 0))) =
      (k : ℝ)⁻¹ * -((fderiv ℝ (Real.log ∘ F a) z) (Complex.I • ξ 0))
    rw [hfd_eq, ContinuousLinearMap.comp_apply, transition_fderiv_I (fun x => (he x).1) hz (ξ 0)]
  · intro a z hz
    have h1 := curv_mul (e a).open_target
      ((herm_zpow hh_sm hh_pos hh_tr k).1 a) (fun w hw => zpow_pos (hh_pos a w hw) k)
      (norm_sq_contDiffOn (((hv_an a).contDiffOn (n := ∞) (e a).open_target.uniqueDiffOn).restrict_scalars ℝ))
      (fun w hw => sq_pos_of_pos (norm_pos_iff.mpr (hv_ne a w hw))) hz
    have h2 := curv_zpow (e a).open_target (hh_pos a) k hz
    have h3 := pluriharmonic_curv_zero (e a).open_target (hv_an a) (hv_ne a) hz
    dsimp only [β]
    rw [extDerivWithin_fun_smul (k : ℝ)⁻¹ _ ((e a).open_target.uniqueDiffWithinAt hz)]
    change (k : ℝ)⁻¹ • extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (-((fderiv ℝ (Real.log ∘ fun u => (h a u) ^ k * ‖v a u‖ ^ 2) w).comp J2))) (e a).target z = _
    rw [h1, h2, h3, add_zero, smul_smul, inv_mul_cancel₀ hkR, one_smul]

/-! Part 5: Effective indecomposability from cyclic Pic(Y) via max modulus + identity theorem -/

private lemma global_holomorphic_const {Y : M2} [ConnectedSpace Y.carrier]
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source)
    {f : Y.carrier → C2 → ℂ}
    (hf_an : ∀ a, AnalyticOnNhd ℂ (f a) (e a).target)
    (hf_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      f b (e b ((e a).symm z)) = f a z) :
    ∃ C : ℂ, ∀ a z, z ∈ (e a).target → f a z = C := by
  let F : Y.carrier → ℂ := fun x => f x (e x x)
  have hF_eq : ∀ a x, x ∈ (e a).source → F x = f a (e a x) := by
    intro a x hx
    have hmem : e a x ∈ (e a).target ∩ (e a).symm ⁻¹' (e x).source :=
      ⟨(e a).map_source hx, by rw [Set.mem_preimage, (e a).left_inv hx]; exact (he x).2⟩
    have h1 := hf_tr a x (e a x) hmem
    rw [(e a).left_inv hx] at h1
    exact h1
  have hF_mdiff : MDifferentiable 𝓘(ℂ, C2) 𝓘(ℂ, ℂ) F := by
    intro x
    have hmemX : e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier := (he x).1
    rw [mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ, C2)) (I' := 𝓘(ℂ, ℂ))
      (mem_chart_source _ x) (mem_chart_source _ (F x))]
    -- Use chartAt x via transition to e x
    let ch := chartAt C2 x
    have hch_max : ch ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier := IsManifold.chart_mem_maximalAtlas x
    have htrans_cd : ContDiffOn ℂ ω (fun w => e x (ch.symm w))
        (ch.target ∩ ch.symm ⁻¹' (e x).source) := by
      have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas hch_max hmemX).1
      have hcont : ContDiffOn ℂ ω (ch.symm ≫ₕ e x) (ch.symm ≫ₕ e x).source := by
        simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
      exact hcont
    have hx_mem : ch x ∈ ch.target ∩ ch.symm ⁻¹' (e x).source :=
      ⟨ch.map_source (mem_chart_source _ x), by
        rw [Set.mem_preimage, ch.left_inv (mem_chart_source _ x)]; exact (he x).2⟩
    have hov_open : IsOpen (ch.target ∩ ch.symm ⁻¹' (e x).source) :=
      ch.continuousOn_symm.isOpen_inter_preimage ch.open_target (e x).open_source
    have hF_cont : ContinuousAt F x := by
      have hev : F =ᶠ[𝓝 x] fun y => f x (e x y) := by
        filter_upwards [(e x).open_source.mem_nhds (he x).2] with y hy
        exact hF_eq x y hy
      have hc : ContinuousAt (fun y => f x (e x y)) x :=
        ((hf_an x (e x x) ((e x).map_source (he x).2)).continuousAt).comp ((e x).continuousAt (he x).2)
      exact hc.congr hev.symm
    refine ⟨hF_cont, ?_⟩
    have hev_w : (fun w => F (ch.symm w)) =ᶠ[𝓝 (ch x)] fun w => f x (e x (ch.symm w)) := by
      filter_upwards [hov_open.mem_nhds hx_mem] with w hw
      exact hF_eq x (ch.symm w) hw.2
    have hd1 : DifferentiableAt ℂ (fun w => e x (ch.symm w)) (ch x) :=
      (htrans_cd.contDiffAt (hov_open.mem_nhds hx_mem)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℂ (f x) (e x (ch.symm (ch x))) := by
      rw [ch.left_inv (mem_chart_source _ x)]
      exact (hf_an x (e x x) ((e x).map_source (he x).2)).differentiableAt
    have hd_comp : DifferentiableAt ℂ (fun w => F (ch.symm w)) (ch x) :=
      (hd2.comp (ch x) hd1).congr_of_eventuallyEq hev_w
    change DifferentiableWithinAt ℂ (fun w => F (ch.symm w)) (Set.range id) (ch x)
    rw [Set.range_id]
    exact hd_comp.differentiableWithinAt
  obtain ⟨C, hFC⟩ := hF_mdiff.exists_eq_const_of_compactSpace
  refine ⟨C, fun a z hz => ?_⟩
  have h1 := hF_eq a ((e a).symm z) ((e a).map_target hz)
  rw [(e a).right_inv hz] at h1
  rw [← h1]
  exact congr_fun hFC ((e a).symm z)

private lemma section_not_identically_zero_on_any_chart {Y : M2} [ConnectedSpace Y.carrier]
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source ∧
      ∃ z r, 0 < r ∧ (e x).target = Metric.ball z r)
    {c : Y.carrier → Y.carrier → C2 → ℂ}
    (hc_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → c a b z ≠ 0)
    {s : Y.carrier → C2 → ℂ}
    (hs_an : ∀ a, AnalyticOnNhd ℂ (s a) (e a).target)
    (hs_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      s b (e b ((e a).symm z)) = c a b z * s a z)
    (hs_nz : ∃ a z, z ∈ (e a).target ∧ s a z ≠ 0) :
    ∀ a, ∃ z ∈ (e a).target, s a z ≠ 0 := by
  -- Define Z = {x : Y.carrier | ∀ᶠ w in 𝓝 (e x x), s x w = 0}
  let Z : Set Y.carrier := {x | ∀ᶠ w in 𝓝 (e x x), s x w = 0}
  have hchart_zero : ∀ a x, x ∈ (e a).source →
      (x ∈ Z ↔ ∀ w ∈ (e a).target, s a w = 0) := by
    intro a x hx
    obtain ⟨z₀, r, _, hball⟩ := (he a).2.2
    have hpreconn : IsPreconnected (e a).target := by
      rw [hball]; exact (convex_ball z₀ r).isPreconnected
    have htr_ev : (∀ᶠ w in 𝓝 (e x x), s x w = 0) ↔ ∀ᶠ w in 𝓝 (e a x), s a w = 0 := by
      constructor
      · intro h
        have hcont : ContinuousAt (fun w => e x ((e a).symm w)) (e a x) := by
          have h1 : ContinuousAt (e x) ((e a).symm (e a x)) := by
            rw [(e a).left_inv hx]; exact (e x).continuousAt (he x).2.1
          exact h1.comp ((e a).continuousOn_symm.continuousAt ((e a).open_target.mem_nhds ((e a).map_source hx)))
        have hmem : e a x ∈ (e a).target ∩ (e a).symm ⁻¹' (e x).source :=
          ⟨(e a).map_source hx, by rw [Set.mem_preimage, (e a).left_inv hx]; exact (he x).2.1⟩
        have hpre : ∀ᶠ w in 𝓝 (e a x), s x (e x ((e a).symm w)) = 0 := by
          have h' : Filter.Tendsto (fun w => e x ((e a).symm w)) (𝓝 (e a x)) (𝓝 (e x x)) := by
            simpa [(e a).left_inv hx] using hcont.tendsto
          exact h'.eventually h
        filter_upwards [(isOpen_ov e a x).mem_nhds hmem, hpre] with w hw hsw
        rw [hs_tr a x w hw] at hsw
        exact (mul_eq_zero.mp hsw).resolve_left (hc_ne a x w hw)
      · intro h
        have hcont : ContinuousAt (fun w => e a ((e x).symm w)) (e x x) := by
          have h1 : ContinuousAt (e a) ((e x).symm (e x x)) := by
            rw [(e x).left_inv (he x).2.1]; exact (e a).continuousAt hx
          exact h1.comp ((e x).continuousOn_symm.continuousAt ((e x).open_target.mem_nhds ((e x).map_source (he x).2.1)))
        have hmem : e x x ∈ (e x).target ∩ (e x).symm ⁻¹' (e a).source :=
          ⟨(e x).map_source (he x).2.1, by rw [Set.mem_preimage, (e x).left_inv (he x).2.1]; exact hx⟩
        have hpre : ∀ᶠ w in 𝓝 (e x x), s a (e a ((e x).symm w)) = 0 := by
          have h' : Filter.Tendsto (fun w => e a ((e x).symm w)) (𝓝 (e x x)) (𝓝 (e a x)) := by
            simpa [(e x).left_inv (he x).2.1] using hcont.tendsto
          exact h'.eventually h
        filter_upwards [(isOpen_ov e x a).mem_nhds hmem, hpre] with w hw hsw
        rw [hs_tr x a w hw] at hsw
        exact (mul_eq_zero.mp hsw).resolve_left (hc_ne x a w hw)
    rw [show (x ∈ Z) = (∀ᶠ w in 𝓝 (e x x), s x w = 0) from rfl, htr_ev]
    constructor
    · intro hev w hw
      exact (hs_an a).eqOn_zero_of_preconnected_of_eventuallyEq_zero hpreconn
        ((e a).map_source hx) hev hw
    · intro hall
      filter_upwards [(e a).open_target.mem_nhds ((e a).map_source hx)] with w hw
      exact hall w hw
  have hZ_clopen : IsClopen Z := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨(e x).source, fun y hy hyZ => hx ?_, (e x).open_source, (he x).2.1⟩
      exact (hchart_zero x x (he x).2.1).mpr ((hchart_zero x y hy).mp hyZ)
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨(e x).source, fun y hy => ?_, (e x).open_source, (he x).2.1⟩
      exact (hchart_zero x y hy).mpr ((hchart_zero x x (he x).2.1).mp hx)
  rcases isClopen_iff.mp hZ_clopen with hZ_empty | hZ_univ
  · intro a
    by_contra hall
    push Not at hall
    have haZ : a ∈ Z := (hchart_zero a a (he a).2.1).mpr hall
    rw [hZ_empty] at haZ
    exact haZ
  · rcases hs_nz with ⟨a₀, z₀, hz₀, hne⟩
    have ha₀Z : a₀ ∈ Z := by rw [hZ_univ]; trivial
    exact absurd ((hchart_zero a₀ a₀ (he a₀).2.1).mp ha₀Z z₀ hz₀) hne

private lemma ind_of_cyclic_pic {Y : M2} [ConnectedSpace Y.carrier]
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ x, e x ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ x ∈ (e x).source ∧
      ∃ z r, 0 < r ∧ (e x).target = Metric.ball z r)
    {g : Y.carrier → Y.carrier → C2 → ℂ}
    (hg_an : ∀ a b, AnalyticOnNhd ℂ (g a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hg_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → g a b z ≠ 0)
    (hg_id : ∀ a z, z ∈ (e a).target → g a a z = 1)
    (hg_coc : ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (e a).symm z ∈ (e d).source → g b d (e b ((e a).symm z)) * g a b z = g a d z)
    (hinf : ∀ (k : ℤ) (v : Y.carrier → C2 → ℂ),
      (∀ a, AnalyticOnNhd ℂ (v a) (e a).target) →
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        v b (e b ((e a).symm z)) = (g a b z) ^ k * v a z) →
      (∀ a z, z ∈ (e a).target → v a z ≠ 0) → k = 0)
    (hgen : ∀ (c : Y.carrier → Y.carrier → C2 → ℂ),
      (∀ a b, AnalyticOnNhd ℂ (c a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) →
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → c a b z ≠ 0) →
      (∀ a z, z ∈ (e a).target → c a a z = 1) →
      (∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        (e a).symm z ∈ (e d).source → c b d (e b ((e a).symm z)) * c a b z = c a d z) →
      ∃ (k : ℤ) (u : Y.carrier → C2 → ℂ),
        (∀ a, AnalyticOnNhd ℂ (u a) (e a).target) ∧
        (∀ a z, z ∈ (e a).target → u a z ≠ 0) ∧
        (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
          c a b z = (g a b z) ^ k * u b (e b ((e a).symm z)) * (u a z)⁻¹))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∀ (g₁ g₂ : Y.carrier → Y.carrier → C2 → ℂ),
      ((∀ a b, AnalyticOnNhd ℂ (g₁ a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) ∧
        (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → g₁ a b z ≠ 0) ∧
        (∀ a z, z ∈ (e a).target → g₁ a a z = 1) ∧
        ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
          (e a).symm z ∈ (e d).source → g₁ b d (e b ((e a).symm z)) * g₁ a b z = g₁ a d z) →
      ((∀ a b, AnalyticOnNhd ℂ (g₂ a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) ∧
        (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → g₂ a b z ≠ 0) ∧
        (∀ a z, z ∈ (e a).target → g₂ a a z = 1) ∧
        ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
          (e a).symm z ∈ (e d).source → g₂ b d (e b ((e a).symm z)) * g₂ a b z = g₂ a d z) →
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        (g a b z) ^ ε = g₁ a b z * g₂ a b z) →
      ∀ (t₁ t₂ : Y.carrier → C2 → ℂ),
        ((∀ a, AnalyticOnNhd ℂ (t₁ a) (e a).target) ∧
          ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
            t₁ b (e b ((e a).symm z)) = g₁ a b z * t₁ a z) →
        ((∀ a, AnalyticOnNhd ℂ (t₂ a) (e a).target) ∧
          ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
            t₂ b (e b ((e a).symm z)) = g₂ a b z * t₂ a z) →
        (∃ a z, z ∈ (e a).target ∧ t₁ a z ≠ 0) →
        (∃ a z, z ∈ (e a).target ∧ t₂ a z ≠ 0) →
        (∀ a z, z ∈ (e a).target → t₁ a z ≠ 0) ∨ ∀ a z, z ∈ (e a).target → t₂ a z ≠ 0 := by
  intro g₁ g₂ hg₁ hg₂ hmul t₁ t₂ ht₁ ht₂ ht1_nz ht2_nz
  obtain ⟨k₁, u₁, hu1_an, hu1_ne, hu1_eq⟩ := hgen g₁ hg₁.1 hg₁.2.1 hg₁.2.2.1 hg₁.2.2.2
  obtain ⟨k₂, u₂, hu2_an, hu2_ne, hu2_eq⟩ := hgen g₂ hg₂.1 hg₂.2.1 hg₂.2.2.1 hg₂.2.2.2
  -- Show k₁ + k₂ = ε via infinite order of g
  have hk_sum : k₁ + k₂ = ε := by
    let w : Y.carrier → C2 → ℂ := fun a z => (u₁ a z * u₂ a z)⁻¹
    have hw_an : ∀ a, AnalyticOnNhd ℂ (w a) (e a).target := fun a z hz =>
      ((hu1_an a z hz).mul (hu2_an a z hz)).inv (mul_ne_zero (hu1_ne a z hz) (hu2_ne a z hz))
    have hw_ne : ∀ a z, z ∈ (e a).target → w a z ≠ 0 := fun a z hz =>
      inv_ne_zero (mul_ne_zero (hu1_ne a z hz) (hu2_ne a z hz))
    have hw_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        w b (e b ((e a).symm z)) = (g a b z) ^ (k₁ + k₂ - ε) * w a z := by
      intro a b z hz
      have h1 := hmul a b z hz
      rw [hu1_eq a b z hz, hu2_eq a b z hz] at h1
      have hgb : g a b z ≠ 0 := hg_ne a b z hz
      have hzb : e b ((e a).symm z) ∈ (e b).target := (e b).map_source hz.2
      have hu1a := hu1_ne a z hz.1
      have hu2a := hu2_ne a z hz.1
      have hu1b := hu1_ne b _ hzb
      have hu2b := hu2_ne b _ hzb
      dsimp only [w]
      have hpow : (g a b z) ^ (k₁ + k₂ - ε) = (g a b z) ^ k₁ * (g a b z) ^ k₂ * ((g a b z) ^ ε)⁻¹ := by
        rw [zpow_sub₀ hgb, zpow_add₀ hgb, div_eq_mul_inv]
      rw [hpow, h1]
      field_simp [hu1a, hu2a, hu1b, hu2b, zpow_ne_zero _ hgb]
    have hzero := hinf (k₁ + k₂ - ε) w hw_an hw_tr hw_ne
    omega
  -- Pull t₁, t₂ back to sections s₁, s₂ of g^k₁, g^k₂
  let s₁ : Y.carrier → C2 → ℂ := fun a z => (u₁ a z)⁻¹ * t₁ a z
  let s₂ : Y.carrier → C2 → ℂ := fun a z => (u₂ a z)⁻¹ * t₂ a z
  have hs1_an : ∀ a, AnalyticOnNhd ℂ (s₁ a) (e a).target := fun a z hz =>
    ((hu1_an a z hz).inv (hu1_ne a z hz)).mul (ht₁.1 a z hz)
  have hs2_an : ∀ a, AnalyticOnNhd ℂ (s₂ a) (e a).target := fun a z hz =>
    ((hu2_an a z hz).inv (hu2_ne a z hz)).mul (ht₂.1 a z hz)
  have hs1_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      s₁ b (e b ((e a).symm z)) = (g a b z) ^ k₁ * s₁ a z := by
    intro a b z hz
    have hzb : e b ((e a).symm z) ∈ (e b).target := (e b).map_source hz.2
    dsimp only [s₁]
    rw [ht₁.2 a b z hz, hu1_eq a b z hz]
    field_simp [hu1_ne a z hz.1, hu1_ne b _ hzb]
  have hs2_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      s₂ b (e b ((e a).symm z)) = (g a b z) ^ k₂ * s₂ a z := by
    intro a b z hz
    have hzb : e b ((e a).symm z) ∈ (e b).target := (e b).map_source hz.2
    dsimp only [s₂]
    rw [ht₂.2 a b z hz, hu2_eq a b z hz]
    field_simp [hu2_ne a z hz.1, hu2_ne b _ hzb]
  have hs1_nz : ∃ a z, z ∈ (e a).target ∧ s₁ a z ≠ 0 := by
    rcases ht1_nz with ⟨a, z, hz, hne⟩
    exact ⟨a, z, hz, mul_ne_zero (inv_ne_zero (hu1_ne a z hz)) hne⟩
  have hs2_nz : ∃ a z, z ∈ (e a).target ∧ s₂ a z ≠ 0 := by
    rcases ht2_nz with ⟨a, z, hz, hne⟩
    exact ⟨a, z, hz, mul_ne_zero (inv_ne_zero (hu2_ne a z hz)) hne⟩
  -- Split on k₁ = 0, k₂ = 0, or opposite nonzero signs
  by_cases hk1 : k₁ = 0
  · left
    subst hk1
    have hs1_tr0 : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        s₁ b (e b ((e a).symm z)) = s₁ a z := by
      intro a b z hz; simpa using hs1_tr a b z hz
    obtain ⟨C, hC⟩ := global_holomorphic_const (fun x => ⟨(he x).1, (he x).2.1⟩) hs1_an hs1_tr0
    rcases hs1_nz with ⟨a₀, z₀, hz₀, hne₀⟩
    have hC_ne : C ≠ 0 := by rw [← hC a₀ z₀ hz₀]; exact hne₀
    intro a z hz
    have hsne : s₁ a z ≠ 0 := by rw [hC a z hz]; exact hC_ne
    intro ht0
    apply hsne
    simp [s₁, ht0]
  · by_cases hk2 : k₂ = 0
    · right
      subst hk2
      have hs2_tr0 : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
          s₂ b (e b ((e a).symm z)) = s₂ a z := by
        intro a b z hz; simpa using hs2_tr a b z hz
      obtain ⟨C, hC⟩ := global_holomorphic_const (fun x => ⟨(he x).1, (he x).2.1⟩) hs2_an hs2_tr0
      rcases hs2_nz with ⟨a₀, z₀, hz₀, hne₀⟩
      have hC_ne : C ≠ 0 := by rw [← hC a₀ z₀ hz₀]; exact hne₀
      intro a z hz
      have hsne : s₂ a z ≠ 0 := by rw [hC a z hz]; exact hC_ne
      intro ht0
      apply hsne
      simp [s₂, ht0]
    · -- Both k₁ and k₂ are nonzero with k₁ + k₂ = ε ∈ {1, -1}, so opposite signs!
      exfalso
      have hopp : (0 < k₁ ∧ k₂ < 0) ∨ (k₁ < 0 ∧ 0 < k₂) := by omega
      -- Helper to derive contradiction when a > 0, b < 0, sA section of g^a, sB section of g^b
      have hcontra : ∀ (a_exp b_exp : ℤ) (sA sB : Y.carrier → C2 → ℂ),
          0 < a_exp → b_exp < 0 →
          (∀ a, AnalyticOnNhd ℂ (sA a) (e a).target) →
          (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
            sA b (e b ((e a).symm z)) = (g a b z) ^ a_exp * sA a z) →
          (∃ a z, z ∈ (e a).target ∧ sA a z ≠ 0) →
          (∀ a, AnalyticOnNhd ℂ (sB a) (e a).target) →
          (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
            sB b (e b ((e a).symm z)) = (g a b z) ^ b_exp * sB a z) →
          (∃ a z, z ∈ (e a).target ∧ sB a z ≠ 0) → False := by
        intro a_exp b_exp sA sB ha_pos hb_neg hsA_an hsA_tr hsA_nz hsB_an hsB_tr hsB_nz
        let m : ℕ := (-b_exp).toNat
        let n : ℕ := a_exp.toNat
        have hm_eq : (m : ℤ) = -b_exp := Int.toNat_of_nonneg (by omega)
        have hn_eq : (n : ℤ) = a_exp := Int.toNat_of_nonneg (by omega)
        let f : Y.carrier → C2 → ℂ := fun a z => (sA a z) ^ m * (sB a z) ^ n
        have hf_an : ∀ a, AnalyticOnNhd ℂ (f a) (e a).target := fun a z hz =>
          ((hsA_an a z hz).pow m).mul ((hsB_an a z hz).pow n)
        have hf_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
            f b (e b ((e a).symm z)) = f a z := by
          intro a b z hz
          dsimp only [f]
          rw [hsA_tr a b z hz, hsB_tr a b z hz, mul_pow, mul_pow]
          have hgb := hg_ne a b z hz
          have hexp : ((g a b z) ^ a_exp) ^ m * ((g a b z) ^ b_exp) ^ n = 1 := by
            rw [← zpow_natCast ((g a b z) ^ a_exp) m, ← zpow_natCast ((g a b z) ^ b_exp) n,
              ← zpow_mul, ← zpow_mul, ← zpow_add₀ hgb, hm_eq, hn_eq]
            have h0 : a_exp * -b_exp + b_exp * a_exp = 0 := by ring
            rw [h0, zpow_zero]
          calc ((g a b z) ^ a_exp) ^ m * (sA a z) ^ m * (((g a b z) ^ b_exp) ^ n * (sB a z) ^ n)
              = (((g a b z) ^ a_exp) ^ m * ((g a b z) ^ b_exp) ^ n) * ((sA a z) ^ m * (sB a z) ^ n) := by ring
            _ = (sA a z) ^ m * (sB a z) ^ n := by rw [hexp, one_mul]
        obtain ⟨C, hC⟩ := global_holomorphic_const (fun x => ⟨(he x).1, (he x).2.1⟩) hf_an hf_tr
        -- Show C ≠ 0 using identity theorem on one chart
        obtain ⟨a₀⟩ := (inferInstance : Nonempty Y.carrier)
        obtain ⟨z₁, hz₁, hsA_z1⟩ :=
          section_not_identically_zero_on_any_chart he (fun a b z hz => zpow_ne_zero _ (hg_ne a b z hz))
            hsA_an hsA_tr hsA_nz a₀
        obtain ⟨z₂, hz₂, hsB_z2⟩ :=
          section_not_identically_zero_on_any_chart he (fun a b z hz => zpow_ne_zero _ (hg_ne a b z hz))
            hsB_an hsB_tr hsB_nz a₀
        have hC_ne : C ≠ 0 := by
          intro hC0
          have hev_A : ∀ᶠ w in 𝓝 z₁, w ∈ (e a₀).target ∧ sA a₀ w ≠ 0 :=
            Filter.Eventually.and ((e a₀).open_target.mem_nhds hz₁)
              ((hsA_an a₀ z₁ hz₁).continuousAt.eventually_ne hsA_z1)
          have hev_B0 : ∀ᶠ w in 𝓝 z₁, sB a₀ w = 0 := by
            filter_upwards [hev_A] with w ⟨hw, hwA⟩
            have hfw : (sA a₀ w) ^ m * (sB a₀ w) ^ n = 0 := by
              rw [← hC0]; exact hC a₀ w hw
            exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfw).resolve_left (pow_ne_zero m hwA))
          obtain ⟨zc, rc, _, hball⟩ := (he a₀).2.2
          have hpreconn : IsPreconnected (e a₀).target := by
            rw [hball]; exact (convex_ball zc rc).isPreconnected
          exact hsB_z2 ((hsB_an a₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero hpreconn hz₁ hev_B0 hz₂)
        -- Since C ≠ 0, sA is nowhere vanishing on every chart, contradicting hinf!
        have hsA_all_ne : ∀ a z, z ∈ (e a).target → sA a z ≠ 0 := by
          intro a z hz h0
          have hfw := hC a z hz
          dsimp only [f] at hfw
          have hm_pos : 0 < m := by omega
          rw [h0, zero_pow hm_pos.ne', zero_mul] at hfw
          exact hC_ne hfw.symm
        have ha0 := hinf a_exp sA hsA_an hsA_tr hsA_all_ne
        omega
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcontra k₁ k₂ s₁ s₂ h1 h2 hs1_an hs1_tr hs1_nz hs2_an hs2_tr hs2_nz
      · exact hcontra k₂ k₁ s₂ s₁ h2 h1 hs2_an hs2_tr hs2_nz hs1_an hs1_tr hs1_nz

section TwoVarAnalytic

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real NNReal ENNReal


private lemma mem_closedBall_pi_iff {z₀ w : C2} {R : ℝ} (hR : 0 ≤ R) :
    w ∈ closedBall z₀ R ↔ w 0 ∈ closedBall (z₀ 0) R ∧ w 1 ∈ closedBall (z₀ 1) R := by
  simp only [mem_closedBall, dist_pi_le_iff hR, Fin.forall_fin_two]

private lemma slice0_diff {U : Set C2} {f : C2 → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : C2} {R : ℝ} (hR : 0 ≤ R) (hsub : closedBall z₀ R ⊆ U)
    {w₁ : ℂ} (hw₁ : w₁ ∈ closedBall (z₀ 1) R) :
    DifferentiableOn ℂ (fun ζ₀ => f ![ζ₀, w₁]) (closedBall (z₀ 0) R) := by
  have hmap : Differentiable ℂ (fun ζ₀ : ℂ => (![ζ₀, w₁] : C2)) := by
    refine differentiable_pi.mpr fun i => ?_
    fin_cases i
    · exact differentiable_id
    · exact differentiable_const w₁
  refine (hf.mono hsub).comp hmap.differentiableOn fun ζ₀ hζ₀ => ?_
  rw [mem_closedBall_pi_iff hR]
  exact ⟨hζ₀, hw₁⟩

private lemma slice1_diff {U : Set C2} {f : C2 → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : C2} {R : ℝ} (hR : 0 ≤ R) (hsub : closedBall z₀ R ⊆ U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ closedBall (z₀ 0) R) :
    DifferentiableOn ℂ (fun ζ₁ => f ![w₀, ζ₁]) (closedBall (z₀ 1) R) := by
  have hmap : Differentiable ℂ (fun ζ₁ : ℂ => (![w₀, ζ₁] : C2)) := by
    refine differentiable_pi.mpr fun i => ?_
    fin_cases i
    · exact differentiable_const w₀
    · exact differentiable_id
  refine (hf.mono hsub).comp hmap.differentiableOn fun ζ₁ hζ₁ => ?_
  rw [mem_closedBall_pi_iff hR]
  exact ⟨hw₀, hζ₁⟩

private noncomputable def innerCoeff (f : C2 → ℂ) (z₀ : C2) (R : ℝ) (m : ℕ) (ζ₀ : ℂ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₁ in C(z₀ 1, R), (ζ₁ - z₀ 1)⁻¹ ^ m • (ζ₁ - z₀ 1)⁻¹ • f ![ζ₀, ζ₁]

private noncomputable def doubleCoeff (f : C2 → ℂ) (z₀ : C2) (R : ℝ) (n m : ℕ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
    (ζ₀ - z₀ 0)⁻¹ ^ n • (ζ₀ - z₀ 0)⁻¹ • innerCoeff f z₀ R m ζ₀

private lemma cauchyPowerSeries_apply_eq (g : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) (w : ℂ) :
    cauchyPowerSeries g c R n (fun _ => w) =
      ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z) * w ^ n := by
  simp [cauchyPowerSeries, mul_comm]

private lemma norm_cauchy_coeff_le {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) (hbound : ∀ z ∈ sphere c R, ‖g z‖ ≤ M) (n : ℕ) :
    ‖(2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z‖ ≤ M * R⁻¹ ^ n := by
  have h1 : ‖(2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z‖ ≤
      ‖cauchyPowerSeries g c R n‖ := by
    have heq : (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z =
        cauchyPowerSeries g c R n (fun _ => 1) := by
      simp [cauchyPowerSeries]
    rw [heq]
    have := (cauchyPowerSeries g c R n).le_opNorm (fun _ => (1 : ℂ))
    simp only [Finset.prod_const_one, mul_one, norm_one] at this
    exact this
  have h2 := norm_cauchyPowerSeries_le g c R n
  have hcont : Continuous (fun θ : ℝ => ‖g (circleMap c R θ)‖) :=
    (hg.comp_continuous (continuous_circleMap c R) fun θ =>
      circleMap_mem_sphere c hR.le θ).norm
  have h3 : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c R θ)‖) ≤ 2 * Real.pi * M := by
    calc ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c R θ)‖
        ≤ ∫ _θ : ℝ in (0 : ℝ)..2 * Real.pi, M := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ _ => ?_
          exact hbound _ (circleMap_mem_sphere c hR.le θ)
      _ = 2 * Real.pi * M := by simp [intervalIntegral.integral_const]
  calc ‖(2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c)⁻¹ ^ n • (z - c)⁻¹ • g z‖
      ≤ ‖cauchyPowerSeries g c R n‖ := h1
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c R θ)‖) * |R|⁻¹ ^ n := h2
    _ ≤ ((2 * Real.pi)⁻¹ * (2 * Real.pi * M)) * |R|⁻¹ ^ n := by gcongr
    _ = M * R⁻¹ ^ n := by
        rw [abs_of_pos hR, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

private lemma continuousOn_innerCoeff {f : C2 → ℂ} {z₀ : C2} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall z₀ R)) (m : ℕ) :
    ContinuousOn (innerCoeff f z₀ R m) (closedBall (z₀ 0) R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : closedBall (z₀ 0) R → ℝ → ℂ := fun ζ₀ θ =>
    deriv (circleMap (z₀ 1) R) θ •
      ((circleMap (z₀ 1) R θ - z₀ 1)⁻¹ ^ m • (circleMap (z₀ 1) R θ - z₀ 1)⁻¹ •
        f ![ζ₀.1, circleMap (z₀ 1) R θ])
  have hF_cont : Continuous (Function.uncurry F) := by
    have hcm : Continuous (fun p : closedBall (z₀ 0) R × ℝ => circleMap (z₀ 1) R p.2) :=
      (continuous_circleMap (z₀ 1) R).comp continuous_snd
    have hderiv : Continuous (fun p : closedBall (z₀ 0) R × ℝ => deriv (circleMap (z₀ 1) R) p.2) := by
      have : (fun p : closedBall (z₀ 0) R × ℝ => deriv (circleMap (z₀ 1) R) p.2) =
          fun p => circleMap 0 R p.2 * I := by
        funext p; exact deriv_circleMap (z₀ 1) R p.2
      rw [this]
      exact ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
    have hsub_ne : ∀ p : closedBall (z₀ 0) R × ℝ, circleMap (z₀ 1) R p.2 - z₀ 1 ≠ 0 := fun p =>
      sub_ne_zero.mpr (circleMap_ne_center hR.ne')
    have hinv : Continuous (fun p : closedBall (z₀ 0) R × ℝ => (circleMap (z₀ 1) R p.2 - z₀ 1)⁻¹) :=
      (hcm.sub continuous_const).inv₀ hsub_ne
    have hpair : Continuous (fun p : closedBall (z₀ 0) R × ℝ => (![p.1.1, circleMap (z₀ 1) R p.2] : C2)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_subtype_val.comp continuous_fst
      · exact hcm
    have hf_comp : Continuous (fun p : closedBall (z₀ 0) R × ℝ => f ![p.1.1, circleMap (z₀ 1) R p.2]) :=
      hf.comp_continuous hpair fun p => by
        rw [mem_closedBall_pi_iff hR.le]
        exact ⟨p.1.2, sphere_subset_closedBall (circleMap_mem_sphere (z₀ 1) hR.le p.2)⟩
    exact hderiv.smul ((hinv.pow m).smul (hinv.smul hf_comp))
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF_cont 0 (2 * Real.pi)
  have heq : (closedBall (z₀ 0) R).domRestrict (innerCoeff f z₀ R m) =
      fun ζ₀ => (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F ζ₀ θ := by
    funext ζ₀
    rfl
  rw [heq]
  exact hint.const_smul (2 * Real.pi * I : ℂ)⁻¹

private lemma norm_innerCoeff_le {f : C2 → ℂ} {z₀ : C2} {R M : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall z₀ R))
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ closedBall (z₀ 0) R) (m : ℕ) :
    ‖innerCoeff f z₀ R m ζ₀‖ ≤ M * R⁻¹ ^ m := by
  refine norm_cauchy_coeff_le hR ?_ ?_ m
  · have hmap : Continuous (fun ζ₁ : ℂ => (![ζ₀, ζ₁] : C2)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    exact hf.comp hmap.continuousOn fun ζ₁ hζ₁ => by
      rw [mem_closedBall_pi_iff hR.le]
      exact ⟨hζ₀, sphere_subset_closedBall hζ₁⟩
  · intro ζ₁ hζ₁
    apply hbound
    rw [mem_closedBall_pi_iff hR.le]
    exact ⟨hζ₀, sphere_subset_closedBall hζ₁⟩

private lemma norm_doubleCoeff_le {f : C2 → ℂ} {z₀ : C2} {R M : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall z₀ R))
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M) (n m : ℕ) :
    ‖doubleCoeff f z₀ R n m‖ ≤ M * R⁻¹ ^ (n + m) := by
  have h1 := norm_cauchy_coeff_le hR
    ((continuousOn_innerCoeff hR hf m).mono sphere_subset_closedBall)
    (fun ζ₀ hζ₀ => norm_innerCoeff_le hR hf hbound (sphere_subset_closedBall hζ₀) m) n
  have hpow : M * R⁻¹ ^ m * R⁻¹ ^ n = M * R⁻¹ ^ (n + m) := by
    rw [pow_add]; ring
  rwa [hpow] at h1

private noncomputable def monoML (k j : ℕ) : MultilinearMap ℂ (fun _ : Fin k => C2) ℂ where
  toFun v := ∏ i : Fin k, if i.1 < j then v i 0 else v i 1
  map_update_add' v i x y := by
    have hfin : ∀ (a : Fin k → C2), (∏ l : Fin k, if l.1 < j then a l 0 else a l 1) =
        (if i.1 < j then a i 0 else a i 1) *
          ∏ l ∈ Finset.univ.erase i, (if l.1 < j then a l 0 else a l 1) := fun a =>
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hfin, hfin, hfin]
    have herase : ∀ (z : C2),
        (∏ l ∈ Finset.univ.erase i,
          if l.1 < j then Function.update v i z l 0 else Function.update v i z l 1) =
        ∏ l ∈ Finset.univ.erase i, (if l.1 < j then v l 0 else v l 1) := fun z =>
      Finset.prod_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [herase, herase, herase, Function.update_self, Function.update_self, Function.update_self]
    split_ifs <;> simp [add_mul]
  map_update_smul' v i c x := by
    have hfin : ∀ (a : Fin k → C2), (∏ l : Fin k, if l.1 < j then a l 0 else a l 1) =
        (if i.1 < j then a i 0 else a i 1) *
          ∏ l ∈ Finset.univ.erase i, (if l.1 < j then a l 0 else a l 1) := fun a =>
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hfin, hfin]
    have herase : ∀ (z : C2),
        (∏ l ∈ Finset.univ.erase i,
          if l.1 < j then Function.update v i z l 0 else Function.update v i z l 1) =
        ∏ l ∈ Finset.univ.erase i, (if l.1 < j then v l 0 else v l 1) := fun z =>
      Finset.prod_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [herase, herase, Function.update_self, Function.update_self]
    split_ifs <;> simp [smul_eq_mul, mul_assoc]

private lemma monoML_norm_le (k j : ℕ) (v : Fin k → C2) :
    ‖monoML k j v‖ ≤ 1 * ∏ i : Fin k, ‖v i‖ := by
  change ‖∏ i : Fin k, if i.1 < j then v i 0 else v i 1‖ ≤ _
  rw [one_mul, norm_prod]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
  split_ifs
  · exact norm_le_pi_norm (v i) 0
  · exact norm_le_pi_norm (v i) 1

private noncomputable def monoCLM (k j : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k => C2) ℂ :=
  (monoML k j).mkContinuous 1 (monoML_norm_le k j)

private lemma norm_monoCLM_le (k j : ℕ) : ‖monoCLM k j‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le (monoML k j) zero_le_one (monoML_norm_le k j)

private lemma monoCLM_diag {k j : ℕ} (hj : j ≤ k) (y : C2) :
    monoCLM k j (fun _ => y) = (y 0) ^ j * (y 1) ^ (k - j) := by
  change (∏ i : Fin k, if i.1 < j then y 0 else y 1) = _
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun i : Fin k => i.1 < j)).card = j := by
    have hbij : Finset.univ.filter (fun i : Fin k => i.1 < j) =
        Finset.univ.map ⟨fun t : Fin j => ⟨t.1, lt_of_lt_of_le t.2 hj⟩,
          fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h; exact ⟨⟨i, h⟩, rfl⟩
      · rintro ⟨⟨t, ht⟩, h⟩; cases h; exact ht
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.filter (fun i : Fin k => ¬ i.1 < j)).card = k - j := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i : Fin k => i.1 < j)
    rw [h1, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [h1, h2]

private lemma nat_succ_le_two_mul_pow (k : ℕ) : (k + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

private lemma radius_le_of_doubleCoeff {f : C2 → ℂ} {z₀ : C2} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (closedBall z₀ R))
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M) :
    let p : FormalMultilinearSeries ℂ C2 ℂ := fun k =>
      ∑ j : Fin (k + 1), doubleCoeff f z₀ R j.1 (k - j.1) • monoCLM k j.1
    let r2 : ℝ≥0 := ⟨R / 2, by positivity⟩
    (r2 : ℝ≥0∞) ≤ p.radius := by
  intro p r2
  refine FormalMultilinearSeries.le_radius_of_bound p (2 * M) fun k => ?_
  have hp_norm : ‖p k‖ ≤ (k + 1 : ℝ) * M * R⁻¹ ^ k := by
    calc ‖p k‖
        ≤ ∑ j : Fin (k + 1), ‖doubleCoeff f z₀ R j.1 (k - j.1) • monoCLM k j.1‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (k + 1), M * R⁻¹ ^ k := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          have h1 := norm_doubleCoeff_le hR hf_cont hbound j.1 (k - j.1)
          have hadd : j.1 + (k - j.1) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ j.2)
          rw [hadd] at h1
          calc ‖doubleCoeff f z₀ R j.1 (k - j.1)‖ * ‖monoCLM k j.1‖
              ≤ (M * R⁻¹ ^ k) * 1 :=
                mul_le_mul h1 (norm_monoCLM_le k j.1) (norm_nonneg _) (by positivity)
            _ = M * R⁻¹ ^ k := mul_one _
      _ = (k + 1 : ℝ) * M * R⁻¹ ^ k := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have h2pow : (k + 1 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 2 := by
    have hk := nat_succ_le_two_mul_pow k
    calc (k + 1 : ℝ) * (2 : ℝ)⁻¹ ^ k
        ≤ (2 * (2 : ℝ) ^ k) * (2 : ℝ)⁻¹ ^ k := by gcongr
      _ = 2 * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = 2 := by norm_num
  have hmul : R⁻¹ * (R / 2) = (2 : ℝ)⁻¹ := by field_simp [hR.ne']
  have hr2_coe : (r2 : ℝ) = R / 2 := rfl
  rw [hr2_coe]
  calc ‖p k‖ * (R / 2) ^ k
      ≤ ((k + 1 : ℝ) * M * R⁻¹ ^ k) * (R / 2) ^ k := by gcongr
    _ = M * ((k + 1 : ℝ) * (R⁻¹ ^ k * (R / 2) ^ k)) := by ring
    _ = M * ((k + 1 : ℝ) * (R⁻¹ * (R / 2)) ^ k) := by rw [← mul_pow]
    _ = M * ((k + 1 : ℝ) * (2 : ℝ)⁻¹ ^ k) := by rw [hmul]
    _ ≤ M * 2 := by gcongr
    _ = 2 * M := by ring

private lemma hasSum_outer_circle {U : Set C2} {f : C2 → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : C2} {R M : ℝ} (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U)
    (hf_cont : ContinuousOn f (closedBall z₀ R))
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M)
    {y : C2} (hy0 : ‖y 0‖ < R) (hy1 : ‖y 1‖ < R) :
    HasSum (fun m =>
      ((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
        (ζ₀ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m ζ₀) * y 1 ^ m) (f (z₀ + y)) := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hr_pos : (0 : ℝ≥0) < r := hR
  have hw0_ball : z₀ 0 + y 0 ∈ ball (z₀ 0) R := by simpa [mem_ball, dist_eq_norm] using hy0
  have hw1_cl : z₀ 1 + y 1 ∈ closedBall (z₀ 1) R := by simpa [mem_closedBall, dist_eq_norm] using hy1.le
  have hstepA : f (z₀ + y) =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
        (ζ₀ - (z₀ 0 + y 0))⁻¹ • f ![ζ₀, z₀ 1 + y 1] := by
    have h1 := (slice0_diff hf hR.le hsub hw1_cl).circleIntegral_sub_inv_smul hw0_ball
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h3 := congr_arg (fun w : ℂ => (2 * Real.pi * I : ℂ)⁻¹ • w) h1
    rw [inv_smul_smul₀ h2] at h3
    have heq : ![z₀ 0 + y 0, z₀ 1 + y 1] = z₀ + y := by ext i; fin_cases i <;> rfl
    rw [heq] at h3
    exact h3.symm
  rw [hstepA]
  let F : ℕ → ℝ → ℂ := fun m θ =>
    deriv (circleMap (z₀ 0) R) θ •
      ((circleMap (z₀ 0) R θ - (z₀ 0 + y 0))⁻¹ •
        (innerCoeff f z₀ R m (circleMap (z₀ 0) R θ) * y 1 ^ m))
  let G : ℝ → ℂ := fun θ =>
    deriv (circleMap (z₀ 0) R) θ •
      ((circleMap (z₀ 0) R θ - (z₀ 0 + y 0))⁻¹ • f ![circleMap (z₀ 0) R θ, z₀ 1 + y 1])
  let C0 : ℝ := R * (R - ‖y 0‖)⁻¹ * M
  let bnd : ℕ → ℝ → ℝ := fun m _ => C0 * (‖y 1‖ / R) ^ m
  have hdist_ge : ∀ θ : ℝ, R - ‖y 0‖ ≤ ‖circleMap (z₀ 0) R θ - (z₀ 0 + y 0)‖ := by
    intro θ
    have h1 : circleMap (z₀ 0) R θ - (z₀ 0 + y 0) = (circleMap (z₀ 0) R θ - z₀ 0) - y 0 := by ring
    rw [h1]
    have h2 := norm_sub_norm_le (circleMap (z₀ 0) R θ - z₀ 0) (y 0)
    have h3 : ‖circleMap (z₀ 0) R θ - z₀ 0‖ = R := by simp [circleMap, abs_of_pos hR]
    linarith
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro m
    have hcont : Continuous (F m) := by
      have hderiv : Continuous (fun θ : ℝ => deriv (circleMap (z₀ 0) R) θ) := by
        have : (fun θ : ℝ => deriv (circleMap (z₀ 0) R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap (z₀ 0) R θ
        rw [this]; exact (continuous_circleMap 0 R).mul continuous_const
      have hinv : Continuous (fun θ : ℝ => (circleMap (z₀ 0) R θ - (z₀ 0 + y 0))⁻¹) :=
        ((continuous_circleMap (z₀ 0) R).sub continuous_const).inv₀ fun θ => by
          intro h0
          have hge := hdist_ge θ
          have h0' : circleMap (z₀ 0) R θ - (z₀ 0 + y 0) = 0 := h0
          rw [h0', norm_zero] at hge
          linarith
      have hin : Continuous (fun θ : ℝ => innerCoeff f z₀ R m (circleMap (z₀ 0) R θ)) :=
        (continuousOn_innerCoeff hR hf_cont m).comp_continuous (continuous_circleMap (z₀ 0) R)
          fun θ => sphere_subset_closedBall (circleMap_mem_sphere (z₀ 0) hR.le θ)
      exact hderiv.smul (hinv.smul (hin.mul continuous_const))
    exact hcont.aestronglyMeasurable
  have hbnd_sum_pt : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      Summable (fun m => bnd m θ) := by
    refine Filter.Eventually.of_forall fun _ _ => ?_
    have hgeom : Summable (fun m : ℕ => (‖y 1‖ / R) ^ m) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr hy1)
    exact hgeom.mul_left C0
  have hbnd_tsum_int : IntervalIntegrable (fun θ => ∑' m, bnd m θ) volume 0 (2 * Real.pi) := by
    change IntervalIntegrable (fun _ : ℝ => ∑' m : ℕ, C0 * (‖y 1‖ / R) ^ m) volume 0 (2 * Real.pi)
    exact intervalIntegrable_const
  have hF_le : ∀ m, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ‖F m θ‖ ≤ bnd m θ := by
    intro m
    refine Filter.Eventually.of_forall fun θ _ => ?_
    dsimp only [F, bnd, C0]
    rw [norm_smul, norm_smul, norm_mul, deriv_circleMap, norm_mul, norm_I, mul_one,
      circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_pow]
    have hinv_le : ‖circleMap (z₀ 0) R θ - (z₀ 0 + y 0)‖⁻¹ ≤ (R - ‖y 0‖)⁻¹ :=
      inv_anti₀ (by linarith) (hdist_ge θ)
    have hin_le := norm_innerCoeff_le hR hf_cont hbound
      (sphere_subset_closedBall (circleMap_mem_sphere (z₀ 0) hR.le θ)) m
    calc R * (‖circleMap (z₀ 0) R θ - (z₀ 0 + y 0)‖⁻¹ *
            (‖innerCoeff f z₀ R m (circleMap (z₀ 0) R θ)‖ * ‖y 1‖ ^ m))
        ≤ R * ((R - ‖y 0‖)⁻¹ * ((M * R⁻¹ ^ m) * ‖y 1‖ ^ m)) := by gcongr
      _ = R * (R - ‖y 0‖)⁻¹ * M * (‖y 1‖ / R) ^ m := by
          rw [div_eq_mul_inv, mul_pow]; ring
  have hF_sum : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      HasSum (fun m => F m θ) (G θ) := by
    refine Filter.Eventually.of_forall fun θ _ => ?_
    have hζ₀ : circleMap (z₀ 0) R θ ∈ closedBall (z₀ 0) R :=
      sphere_subset_closedBall (circleMap_mem_sphere (z₀ 0) hR.le θ)
    have hy1_eb : y 1 ∈ eball (0 : ℂ) r := by
      rw [mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
      exact_mod_cast hy1
    have h1 := ((slice1_diff hf hR.le hsub hζ₀).hasFPowerSeriesOnBall hr_pos).hasSum hy1_eb
    have h1_eq : (fun m => innerCoeff f z₀ R m (circleMap (z₀ 0) R θ) * y 1 ^ m) =
        fun m => cauchyPowerSeries (fun ζ₁ => f ![circleMap (z₀ 0) R θ, ζ₁]) (z₀ 1) r m (fun _ => y 1) := by
      funext m; exact (cauchyPowerSeries_apply_eq _ _ _ _ _).symm
    have h1' : HasSum (fun m => innerCoeff f z₀ R m (circleMap (z₀ 0) R θ) * y 1 ^ m)
        (f ![circleMap (z₀ 0) R θ, z₀ 1 + y 1]) := by
      rw [h1_eq]; exact h1
    exact (h1'.const_smul _).const_smul _
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bnd hF_meas
    hF_le hbnd_sum_pt hbnd_tsum_int hF_sum
  have hdom' := hdom.const_smul (2 * Real.pi * I : ℂ)⁻¹
  have hfun_eq : (fun m => ((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
        (ζ₀ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m ζ₀) * y 1 ^ m) =
      fun m => (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F m θ := by
    funext m
    change ((2 * Real.pi * I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap (z₀ 0) R) θ •
            ((circleMap (z₀ 0) R θ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m (circleMap (z₀ 0) R θ))) *
        y 1 ^ m =
      (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F m θ
    have hFeq : F m = fun θ =>
        (deriv (circleMap (z₀ 0) R) θ •
          ((circleMap (z₀ 0) R θ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m (circleMap (z₀ 0) R θ))) *
        y 1 ^ m := by
      funext θ; dsimp only [F]; simp [smul_eq_mul, mul_assoc]
    rw [hFeq, intervalIntegral.integral_mul_const]
    simp [smul_eq_mul, mul_assoc]
  rw [hfun_eq]
  exact hdom'

private def pairEquivSigma : ((k : ℕ) × Fin (k + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv := fun ⟨k, ⟨j, hj⟩⟩ =>
    Sigma.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ hj)) ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
  right_inv := fun ⟨n, m⟩ => by simp

private lemma hasSum_double_prod {U : Set C2} {f : C2 → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : C2} {R M : ℝ} (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U)
    (hf_cont : ContinuousOn f (closedBall z₀ R))
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M)
    {y : C2} (hy0 : ‖y 0‖ < R) (hy1 : ‖y 1‖ < R) :
    HasSum (fun q : ℕ × ℕ => doubleCoeff f z₀ R q.1 q.2 * y 0 ^ q.1 * y 1 ^ q.2) (f (z₀ + y)) := by
  have hstepB := hasSum_outer_circle hf hR hsub hf_cont hbound hy0 hy1
  have hstepC : ∀ m, HasSum (fun n => doubleCoeff f z₀ R n m * y 0 ^ n * y 1 ^ m)
      (((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
        (ζ₀ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m ζ₀) * y 1 ^ m) := by
    intro m
    have hint : CircleIntegrable (innerCoeff f z₀ R m) (z₀ 0) R :=
      ((continuousOn_innerCoeff hR hf_cont m).mono sphere_subset_closedBall).circleIntegrable hR.le
    have h1 := hasSum_cauchyPowerSeries_integral hint hy0
    have h1_eq : (fun n => doubleCoeff f z₀ R n m * y 0 ^ n) =
        fun n => cauchyPowerSeries (innerCoeff f z₀ R m) (z₀ 0) R n (fun _ => y 0) := by
      funext n; exact (cauchyPowerSeries_apply_eq _ _ _ _ _).symm
    have h1' : HasSum (fun n => doubleCoeff f z₀ R n m * y 0 ^ n)
        ((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
          (ζ₀ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m ζ₀) := by
      rw [h1_eq]; exact h1
    exact h1'.mul_right (y 1 ^ m)
  let term : ℕ × ℕ → ℂ := fun q => doubleCoeff f z₀ R q.1 q.2 * y 0 ^ q.1 * y 1 ^ q.2
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded (g := fun q : ℕ × ℕ => M * ((‖y 0‖ / R) ^ q.1 * (‖y 1‖ / R) ^ q.2)) ?_ ?_
    · have h0 : Summable (fun n : ℕ => (‖y 0‖ / R) ^ n) :=
        summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr hy0)
      have h1 : Summable (fun m : ℕ => (‖y 1‖ / R) ^ m) :=
        summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr hy1)
      exact (h0.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).mul_left M
    · rintro ⟨n, m⟩
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 := norm_doubleCoeff_le hR hf_cont hbound n m
      calc ‖doubleCoeff f z₀ R n m‖ * ‖y 0‖ ^ n * ‖y 1‖ ^ m
          ≤ (M * R⁻¹ ^ (n + m)) * ‖y 0‖ ^ n * ‖y 1‖ ^ m := by gcongr
        _ = M * ((‖y 0‖ / R) ^ n * (‖y 1‖ / R) ^ m) := by
            rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]; ring
  have hswap : Summable (fun q : ℕ × ℕ => term q.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hterm_summable
  have htsum : ∑' q : ℕ × ℕ, term q = f (z₀ + y) := by
    calc ∑' q : ℕ × ℕ, term q
        = ∑' q : ℕ × ℕ, term q.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq term).symm
      _ = ∑' m : ℕ, ∑' n : ℕ, term (n, m) :=
          hswap.tsum_prod' (fun m => (hstepC m).summable)
      _ = ∑' m : ℕ, ((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ₀ in C(z₀ 0, R),
            (ζ₀ - (z₀ 0 + y 0))⁻¹ • innerCoeff f z₀ R m ζ₀) * y 1 ^ m := by
          congr 1; funext m; exact (hstepC m).tsum_eq
      _ = f (z₀ + y) := hstepB.tsum_eq
  rw [← htsum]
  exact hterm_summable.hasSum

private lemma hasSum_doubleCoeff_series {U : Set C2} {f : C2 → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : C2} {R M : ℝ} (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U)
    (hf_cont : ContinuousOn f (closedBall z₀ R))
    (hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M)
    {y : C2} (hy0 : ‖y 0‖ < R) (hy1 : ‖y 1‖ < R) :
    HasSum (fun k : ℕ =>
      (∑ j : Fin (k + 1), doubleCoeff f z₀ R j.1 (k - j.1) • monoCLM k j.1) (fun _ => y))
      (f (z₀ + y)) := by
  let term : ℕ × ℕ → ℂ := fun q => doubleCoeff f z₀ R q.1 q.2 * y 0 ^ q.1 * y 1 ^ q.2
  have h2d : HasSum term (f (z₀ + y)) := hasSum_double_prod hf hR hsub hf_cont hbound hy0 hy1
  have hsig : HasSum (fun s : (k : ℕ) × Fin (k + 1) => term (pairEquivSigma s)) (f (z₀ + y)) :=
    (pairEquivSigma.hasSum_iff).mpr h2d
  have hfinal : HasSum (fun k : ℕ => ∑ j : Fin (k + 1), term (pairEquivSigma ⟨k, j⟩)) (f (z₀ + y)) :=
    hsig.sigma (fun k => hasSum_fintype _)
  have hp_eq : (fun k : ℕ =>
      (∑ j : Fin (k + 1), doubleCoeff f z₀ R j.1 (k - j.1) • monoCLM k j.1) (fun _ => y)) =
      fun k : ℕ => ∑ j : Fin (k + 1), term (pairEquivSigma ⟨k, j⟩) := by
    funext k
    simp only [_root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, term, pairEquivSigma, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [monoCLM_diag (Nat.le_of_lt_succ j.2) y]
    ring
  rw [hp_eq]
  exact hfinal

private theorem differentiableOn_analyticOnNhd (U : Set C2) (f : C2 → ℂ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro z₀ hz₀
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  have hf_cont : ContinuousOn f (closedBall z₀ R) := (hf.mono hsub).continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hf_cont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ w ∈ closedBall z₀ R, ‖f w‖ ≤ M := fun w hw => (hM₀ w hw).trans (le_max_left _ _)
  let p : FormalMultilinearSeries ℂ C2 ℂ := fun k =>
    ∑ j : Fin (k + 1), doubleCoeff f z₀ R j.1 (k - j.1) • monoCLM k j.1
  let r2 : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hr2_pos : (0 : ℝ≥0∞) < (r2 : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (show (0 : ℝ≥0) < r2 from half_pos hR)
  have hrad : (r2 : ℝ≥0∞) ≤ p.radius := radius_le_of_doubleCoeff hR hM hf_cont hbound
  have hpow_series : HasFPowerSeriesOnBall f p z₀ r2 :=
    { r_le := hrad
      r_pos := hr2_pos
      hasSum := fun {y} hy => by
        have hy_nn : ‖y‖₊ < r2 := by
          rw [mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at hy
          exact hy
        have hy_lt : ‖y‖ < R / 2 := hy_nn
        have hy0 : ‖y 0‖ < R := lt_of_le_of_lt (norm_le_pi_norm y 0) (by linarith)
        have hy1 : ‖y 1‖ < R := lt_of_le_of_lt (norm_le_pi_norm y 1) (by linarith)
        exact hasSum_doubleCoeff_series hf hR hsub hf_cont hbound hy0 hy1 }
  exact hpow_series.analyticAt


end TwoVarAnalytic

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 X hX
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3
  dsimp only at h1 h2 h3
  rcases h1 X hX with
    ⟨Y, e, u, α, ξ, hY, hdiffeo, he, hu_all, ⟨hu_id, hu_coc⟩, hα_sm, hu_conn,
      hΘ_11, hΘ_nonex, ⟨hξ_sm, hξ_tr⟩, hξ_ex, hpic_rank1⟩
  have hu_sm := fun a b => (hu_all a b).1
  have hu_norm := fun a b => (hu_all a b).2
  haveI : SimplyConnectedSpace Y.carrier := hY.1
  haveI : ConnectedSpace Y.carrier := inferInstance
  -- Step 1: Apply H2 on each polydisc B a = Metric.ball z r to get φ a
  have hφ_ex : ∀ a : Y.carrier, ∃ φ : C2 → ℂ, ContDiffOn ℝ ∞ φ (e a).target ∧
      ∀ z ∈ (e a).target, ∀ v : C2,
        fderiv ℝ (fun w => (φ w).re) z (Complex.I • v) +
        fderiv ℝ (fun w => (φ w).im) z v = α a z v := by
    intro a
    rcases (he a).2.2 with ⟨z₀, r, hr, hball⟩
    have hα' : ContDiffOn ℝ ∞ (α a) (Metric.ball z₀ r) := by rw [← hball]; exact hα_sm a
    have h11' : ∀ z ∈ Metric.ball z₀ r, ∀ v w : C2,
        extDerivWithin (fun q => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α a q)) (Metric.ball z₀ r) z
          ![Complex.I • v, Complex.I • w] =
        extDerivWithin (fun q => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α a q)) (Metric.ball z₀ r) z
          ![v, w] := by
      intro z hz v w
      rw [← hball] at hz ⊢
      exact hΘ_11 a z hz v w
    obtain ⟨φ, hφ_sm, hφ_pde⟩ := h2 z₀ r hr (α a) hα' h11'
    exact ⟨φ, by rwa [hball], fun z hz => hφ_pde z (by rwa [← hball])⟩
  choose φ hφ_sm hφ_pde using hφ_ex
  -- Step 2: Construct holomorphic cocycle g and Hermitian metric h
  let g : Y.carrier → Y.carrier → C2 → ℂ := fun a b z =>
    Complex.exp (φ b (e b ((e a).symm z)) / 2) * u a b z * Complex.exp (-(φ a z) / 2)
  let h : Y.carrier → C2 → ℝ := fun a z => Real.exp (-(φ a z).re)
  have hg_an : ∀ a b, AnalyticOnNhd ℂ (g a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := by
    intro a b
    refine differentiableOn_analyticOnNhd _ (g a b) (isOpen_ov e a b) fun z hz => ?_
    exact (koszul_malgrange_cocycle_differentiableAt (fun x => (he x).1) hu_sm hu_conn
      hφ_sm hφ_pde hz).differentiableWithinAt
  have hg_ne : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → g a b z ≠ 0 := by
    intro a b z hz
    have hu_ne : u a b z ≠ 0 := by
      intro h0
      have h1 := hu_norm a b z hz
      rw [h0, norm_zero] at h1
      norm_num at h1
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hu_ne) (Complex.exp_ne_zero _)
  have hg_id : ∀ a z, z ∈ (e a).target → g a a z = 1 := by
    intro a z hz
    dsimp only [g]
    rw [(e a).right_inv hz, hu_id a z hz, mul_one, ← Complex.exp_add]
    have h0 : φ a z / 2 + -(φ a z) / 2 = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hg_coc : ∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      (e a).symm z ∈ (e d).source → g b d (e b ((e a).symm z)) * g a b z = g a d z := by
    intro a b d z hab hd
    dsimp only [g]
    rw [(e b).left_inv hab.2]
    have hcancel : Complex.exp (-(φ b (e b ((e a).symm z))) / 2) *
        Complex.exp (φ b (e b ((e a).symm z)) / 2) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -(φ b (e b ((e a).symm z))) / 2 + φ b (e b ((e a).symm z)) / 2 = 0 := by ring
      rw [h0, Complex.exp_zero]
    calc Complex.exp (φ d (e d ((e a).symm z)) / 2) * u b d (e b ((e a).symm z)) *
            Complex.exp (-(φ b (e b ((e a).symm z))) / 2) *
          (Complex.exp (φ b (e b ((e a).symm z)) / 2) * u a b z * Complex.exp (-(φ a z) / 2))
        = Complex.exp (φ d (e d ((e a).symm z)) / 2) *
            (u b d (e b ((e a).symm z)) * u a b z) *
            (Complex.exp (-(φ b (e b ((e a).symm z))) / 2) *
              Complex.exp (φ b (e b ((e a).symm z)) / 2)) *
            Complex.exp (-(φ a z) / 2) := by ring
      _ = Complex.exp (φ d (e d ((e a).symm z)) / 2) * u a d z * Complex.exp (-(φ a z) / 2) := by
            rw [hu_coc a b d z hab hd, hcancel, mul_one]
  have hh_sm : ∀ a, ContDiffOn ℝ ∞ (h a) (e a).target := fun a =>
    Real.contDiff_exp.comp_contDiffOn (Complex.reCLM.contDiff.comp_contDiffOn (hφ_sm a)).neg
  have hh_pos : ∀ a z, z ∈ (e a).target → 0 < h a z := fun a z _ => Real.exp_pos _
  have hh_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
      h b (e b ((e a).symm z)) * ‖g a b z‖ ^ 2 = h a z := by
    intro a b z hz
    dsimp only [h, g]
    rw [norm_mul, norm_mul, hu_norm a b z hz, mul_one, Complex.norm_exp, Complex.norm_exp,
      mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h1 : (φ b (e b ((e a).symm z)) / 2).re = (φ b (e b ((e a).symm z))).re / 2 := by
      simp
    have h2 : (-(φ a z) / 2).re = -(φ a z).re / 2 := by
      simp
    rw [h1, h2]
    ring
  -- Step 3: Curvature K(h) equals Θ pointwise
  have hK_eq_Θ : ∀ a z, z ∈ (e a).target →
      extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
        (-((fderiv ℝ (Real.log ∘ h a) w).comp J2))) (e a).target z =
      extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (α a w)) (e a).target z :=
    fun a z hz => curv_eq_theta_of_dbar (e a).open_target (hφ_sm a) (hφ_pde a) hz
  -- Step 4: Infinite order of g in Pic(Y)
  have hK_nonex : ¬ ∃ β : Y.carrier → C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ a, ContDiffOn ℝ ∞ (β a) (e a).target) ∧
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        (β b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = β a z) ∧
      (∀ a z, z ∈ (e a).target → extDerivWithin (β a) (e a).target z =
        extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
          (-((fderiv ℝ (Real.log ∘ h a) w).comp J2))) (e a).target z) := by
    rintro ⟨β, hβ_sm, hβ_tr, hβ_eq⟩
    exact hΘ_nonex ⟨β, ⟨hβ_sm, hβ_tr⟩, fun a z hz => (hβ_eq a z hz).trans (hK_eq_Θ a z hz)⟩
  have hinf : ∀ (k : ℤ) (v : Y.carrier → C2 → ℂ),
      (∀ a, AnalyticOnNhd ℂ (v a) (e a).target) →
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        v b (e b ((e a).symm z)) = (g a b z) ^ k * v a z) →
      (∀ a z, z ∈ (e a).target → v a z ≠ 0) → k = 0 :=
    fun k v hv_an hv_tr hv_ne =>
      trivial_zpow_implies_zero (fun x => ⟨(he x).1, (he x).2.1⟩) hh_sm hh_pos hh_tr hK_nonex
        hv_an hv_tr hv_ne
  -- Step 5: Generation of Pic(Y) by g via Hermitian metric existence + H1 + H3
  have hgen : ∀ (c : Y.carrier → Y.carrier → C2 → ℂ),
      (∀ a b, AnalyticOnNhd ℂ (c a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) →
      (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → c a b z ≠ 0) →
      (∀ a z, z ∈ (e a).target → c a a z = 1) →
      (∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        (e a).symm z ∈ (e d).source → c b d (e b ((e a).symm z)) * c a b z = c a d z) →
      ∃ (k : ℤ) (w : Y.carrier → C2 → ℂ),
        (∀ a, AnalyticOnNhd ℂ (w a) (e a).target) ∧
        (∀ a z, z ∈ (e a).target → w a z ≠ 0) ∧
        (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
          c a b z = (g a b z) ^ k * w b (e b ((e a).symm z)) * (w a z)⁻¹) := by
    intro c hc_an hc_ne hc_id hc_coc
    obtain ⟨h_c, hhc_sm, hhc_pos, hhc_tr⟩ :=
      exists_hermitian_metric (fun x => ⟨(he x).1, (he x).2.1⟩) hc_an hc_ne hc_coc
    obtain ⟨k, β, ⟨hβ_sm, hβ_tr⟩, hβ_eq⟩ :=
      hpic_rank1 c h_c (fun a b => ⟨hc_an a b, hc_ne a b⟩) ⟨hc_id, hc_coc⟩
        (fun a => ⟨hhc_sm a, hhc_pos a⟩) hhc_tr
    -- Consider cocycle q = c * g^(-k) with Hermitian metric h_q = h_c * h^(-k)
    let q : Y.carrier → Y.carrier → C2 → ℂ := fun a b z => c a b z * (g a b z) ^ (-k)
    let h_q : Y.carrier → C2 → ℝ := fun a z => h_c a z * (h a z) ^ (-k)
    have hgk := coc_zpow hg_an hg_ne hg_id hg_coc (-k)
    have hhk := herm_zpow hh_sm hh_pos hh_tr (-k)
    have hq_coc :
        (∀ a b, AnalyticOnNhd ℂ (q a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source)) ∧
        (∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → q a b z ≠ 0) ∧
        (∀ a z, z ∈ (e a).target → q a a z = 1) ∧
        (∀ a b d z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
          (e a).symm z ∈ (e d).source → q b d (e b ((e a).symm z)) * q a b z = q a d z) := by
      refine ⟨fun a b z hz => (hc_an a b z hz).mul (hgk.1 a b z hz),
        fun a b z hz => mul_ne_zero (hc_ne a b z hz) (hgk.2.1 a b z hz),
        fun a z hz => by dsimp only [q]; rw [hc_id a z hz, hgk.2.2.1 a z hz, one_mul],
        fun a b d z hab hd => ?_⟩
      dsimp only [q]
      calc c b d (e b ((e a).symm z)) * (g b d (e b ((e a).symm z))) ^ (-k) *
            (c a b z * (g a b z) ^ (-k))
          = (c b d (e b ((e a).symm z)) * c a b z) *
            ((g b d (e b ((e a).symm z))) ^ (-k) * (g a b z) ^ (-k)) := by ring
        _ = c a d z * (g a d z) ^ (-k) := by rw [hc_coc a b d z hab hd, hgk.2.2.2 a b d z hab hd]
    have hhq_sm : ∀ a, ContDiffOn ℝ ∞ (h_q a) (e a).target := fun a =>
      (hhc_sm a).mul (hhk.1 a)
    have hhq_pos : ∀ a z, z ∈ (e a).target → 0 < h_q a z := fun a z hz =>
      mul_pos (hhc_pos a z hz) (hhk.2.1 a z hz)
    have hhq_tr : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        h_q b (e b ((e a).symm z)) * ‖q a b z‖ ^ 2 = h_q a z := by
      intro a b z hz
      dsimp only [h_q, q]
      rw [norm_mul, mul_pow]
      calc h_c b (e b ((e a).symm z)) * (h b (e b ((e a).symm z))) ^ (-k) *
            (‖c a b z‖ ^ 2 * ‖(g a b z) ^ (-k)‖ ^ 2)
          = (h_c b (e b ((e a).symm z)) * ‖c a b z‖ ^ 2) *
            ((h b (e b ((e a).symm z))) ^ (-k) * ‖(g a b z) ^ (-k)‖ ^ 2) := by ring
        _ = h_c a z * (h a z) ^ (-k) := by rw [hhc_tr a b z hz, hhk.2.2 a b z hz]
    have hq_curv : ∀ a z, z ∈ (e a).target →
        extDerivWithin (β a) (e a).target z =
        extDerivWithin (fun w => ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
          (-((fderiv ℝ (Real.log ∘ h_q a) w).comp J2))) (e a).target z := by
      intro a z hz
      have hmul_c := curv_mul (e a).open_target (hhc_sm a) (hhc_pos a) (hhk.1 a) (hhk.2.1 a) hz
      have hzpow_c := curv_zpow (e a).open_target (hh_pos a) (-k) hz
      have hβz := hβ_eq a z hz
      change extDerivWithin (β a) (e a).target z = _
      rw [hmul_c, hzpow_c, hK_eq_Θ a z hz, hβz]
      simp only [Int.cast_neg, neg_smul]
      abel
    obtain ⟨w, ⟨hw_an, hw_tr⟩, hw_ne⟩ :=
      h3 Y e q h_q β hY he hq_coc hhq_sm hhq_pos hhq_tr hβ_sm hβ_tr hq_curv
    refine ⟨k, w, hw_an, hw_ne, fun a b z hz => ?_⟩
    have htr := hw_tr a b z hz
    dsimp only [q] at htr
    have hgb := hg_ne a b z hz
    have hwa := hw_ne a z hz.1
    rw [htr]
    have hinv : (g a b z) ^ k * (g a b z) ^ (-k) = 1 := by
      rw [← zpow_add₀ hgb, add_neg_cancel, zpow_zero]
    calc c a b z
        = c a b z * ((g a b z) ^ k * (g a b z) ^ (-k)) * (w a z * (w a z)⁻¹) := by
            rw [hinv, mul_inv_cancel₀ hwa, mul_one, mul_one]
      _ = (g a b z) ^ k * (c a b z * (g a b z) ^ (-k) * w a z) * (w a z)⁻¹ := by ring
  -- Step 6: Assemble all conjuncts of target H1
  have hnt : ¬ ∃ w : Y.carrier → C2 → ℂ, ((∀ a, AnalyticOnNhd ℂ (w a) (e a).target) ∧
      ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source →
        w b (e b ((e a).symm z)) = g a b z * w a z) ∧
      ∀ a z, z ∈ (e a).target → w a z ≠ 0 := by
    rintro ⟨w, ⟨hw_an, hw_tr⟩, hw_ne⟩
    have h1 := hinf 1 w hw_an (fun a b z hz => by simpa using hw_tr a b z hz) hw_ne
    omega
  have hind_pos := ind_of_cyclic_pic he hg_an hg_ne hg_id hg_coc hinf hgen (Or.inl rfl)
  have hind_neg := ind_of_cyclic_pic he hg_an hg_ne hg_id hg_coc hinf hgen (Or.inr rfl)
  refine ⟨Y, e, g, h, ξ, hY, hdiffeo, he, ⟨hg_an, hg_ne, hg_id, hg_coc⟩, hnt, ?_, ?_,
    hh_sm, hh_pos, hh_tr, hξ_sm, hξ_tr, ?_⟩
  · intro g₁ g₂ hg₁ hg₂ hmul t₁ t₂ ht₁ ht₂ ht1_nz ht2_nz
    exact hind_pos g₁ g₂ hg₁ hg₂ (fun a b z hz => by simpa using hmul a b z hz)
      t₁ t₂ ht₁ ht₂ ht1_nz ht2_nz
  · intro g₁ g₂ hg₁ hg₂ hmul t₁ t₂ ht₁ ht₂ ht1_nz ht2_nz
    exact hind_neg g₁ g₂ hg₁ hg₂ (fun a b z hz => by simpa using hmul a b z hz)
      t₁ t₂ ht₁ ht₂ ht1_nz ht2_nz
  · intro a z hz v
    dsimp only
    rw [hξ_ex a z hz v, hK_eq_Θ a z hz]

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
