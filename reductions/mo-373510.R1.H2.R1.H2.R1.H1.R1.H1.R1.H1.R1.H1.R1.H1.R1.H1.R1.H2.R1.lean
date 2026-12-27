import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.S_mo_373510 IsManifold Function ContinuousAlternatingMap ContinuousLinearMap
open scoped Classical ContDiff Manifold Topology Real NNReal ENNReal

noncomputable section

private abbrev C := Fin 2 → ℂ
private abbrev Surface := ClosedComplexManifold.{0} 2
private abbrev RealAlt (k : ℕ) := C [⋀^Fin k]→L[ℝ] ℝ
private abbrev Charts (Y : Surface) := Y.carrier → OpenPartialHomeomorph Y.carrier C
private abbrev RealForm (Y : Surface) (k : ℕ) := Y.carrier → C → RealAlt k

private def frame : Fin 4 → C :=
  ![![1,0], Complex.I • ![1,0], ![0,1], Complex.I • ![0,1]]

private def transition {Y : Surface} (e : Charts Y) (a b : Y.carrier) (z : C) : C :=
  e b ((e a).symm z)

private def overlap {Y : Surface} (e : Charts Y) (a b : Y.carrier) : Set C :=
  (e a).target ∩ (e a).symm ⁻¹' (e b).source

private def ChartCover {Y : Surface} (e : Charts Y) : Prop :=
  ∀ a, e a ∈ maximalAtlas 𝓘(ℂ,C) ω Y.carrier ∧ a ∈ (e a).source ∧
    ∃ z r, 0 < r ∧ (e a).target = Metric.ball z r

private def GlobalForm {Y : Surface} (e : Charts Y) {k : ℕ} (f : RealForm Y k) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (e a).target) ∧
    ∀ a b, ∀ z ∈ overlap e a b,
      (f b (transition e a b z)).compContinuousLinearMap
        (fderiv ℝ (transition e a b) z) = f a z

private noncomputable def exterior {Y : Surface} (e : Charts Y) {k : ℕ}
    (f : RealForm Y k) : RealForm Y (k + 1) :=
  fun a => extDerivWithin (f a) (e a).target
private abbrev TopCoefficients {Y : Surface} (e : Charts Y) :=
  (a : Y.carrier) → (e a).target → ℝ

private def coefficients {Y : Surface} (e : Charts Y) (Ω : RealForm Y 4) : TopCoefficients e :=
  fun a z => Ω a z frame


private def Exact {Y : Surface} (e : Charts Y) (f : TopCoefficients e) : Prop :=
  ∃ ξ : RealForm Y 3, GlobalForm e ξ ∧ coefficients e (exterior e ξ) = f

private def Supported {Y : Surface} (e : Charts Y) (U : Set Y.carrier) (Ω : RealForm Y 4) : Prop :=
  ∃ K : Set Y.carrier, IsClosed K ∧ K ⊆ U ∧
    ∀ a z, z ∈ (e a).target → (e a).symm z ∉ K → Ω a z = 0

private lemma closedComplexManifold_isManifoldReal (Y : Surface) :
    IsManifold 𝓘(ℝ, C) ∞ Y.carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, C) ∞ Y.carrier fun e e' he he' => ?_
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C)) he he').1
  have hcont : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  simpa only [mfld_simps] using (hcont.restrict_scalars ℝ).of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)

private lemma complexChart_mem_realMaximalAtlas {Y : Surface}
    {c : OpenPartialHomeomorph Y.carrier C}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, C) ω Y.carrier) :
    letI : IsManifold 𝓘(ℝ, C) ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
    c ∈ maximalAtlas 𝓘(ℝ, C) ∞ Y.carrier := by
  letI : IsManifold 𝓘(ℝ, C) ∞ Y.carrier := closedComplexManifold_isManifoldReal Y
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff] at hc ⊢
  intro e' he'
  have restrict (f : OpenPartialHomeomorph C C)
      (hf : f ∈ contDiffGroupoid ω 𝓘(ℂ, C)) :
      f ∈ contDiffGroupoid ∞ 𝓘(ℝ, C) := by
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      mfld_simps] at hf ⊢
    exact ⟨(hf.1.restrict_scalars ℝ).of_le le_top, (hf.2.restrict_scalars ℝ).of_le le_top⟩
  exact ⟨restrict _ (hc e' he').1, restrict _ (hc e' he').2⟩

private theorem global_zero {Y : Surface} (e : Charts Y) (k : ℕ) :
    GlobalForm e (0 : RealForm Y k) := by
  refine ⟨fun a => contDiffOn_const, ?_⟩
  intro a b z hz
  ext v
  simp [Pi.zero_apply]

private theorem global_add {Y : Surface} {e : Charts Y} {k : ℕ}
    {f g : RealForm Y k} (hf : GlobalForm e f) (hg : GlobalForm e g) : GlobalForm e (f + g) := by
  refine ⟨fun a => (hf.1 a).add (hg.1 a), ?_⟩
  intro a b z hz
  ext v
  have hfv := congrArg (fun w : RealAlt k => w v) (hf.2 a b z hz)
  have hgv := congrArg (fun w : RealAlt k => w v) (hg.2 a b z hz)
  simpa only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] using congrArg₂ (· + ·) hfv hgv

private theorem global_smul {Y : Surface} {e : Charts Y} {k : ℕ}
    {f : RealForm Y k} (hf : GlobalForm e f) (r : ℝ) : GlobalForm e (r • f) := by
  refine ⟨fun a => (contDiffOn_const (c := r)).smul (hf.1 a), ?_⟩
  intro a b z hz
  ext v
  have hfv := congrArg (fun w : RealAlt k => w v) (hf.2 a b z hz)
  simpa only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul] using congrArg (r * ·) hfv

private noncomputable def exactSpace {Y : Surface} (e : Charts Y) :
    Submodule ℝ (TopCoefficients e) where
  carrier := {c | Exact e c}
  zero_mem' := by
    refine ⟨0, global_zero e 3, ?_⟩
    funext a z
    simp [coefficients, exterior, extDerivWithin, Pi.zero_apply, fderivWithin_const,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  add_mem' := by
    rintro c d ⟨η, hη, rfl⟩ ⟨ξ, hξ, rfl⟩
    refine ⟨η + ξ, global_add hη hξ, ?_⟩
    funext a z
    have hηd := ((hη.1 a).contDiffWithinAt z.2).differentiableWithinAt (by simp)
    have hξd := ((hξ.1 a).contDiffWithinAt z.2).differentiableWithinAt (by simp)
    simp only [coefficients, exterior, Pi.add_apply]
    rw [extDerivWithin_add ((e a).open_target.uniqueDiffWithinAt z.2) hηd hξd]
    rfl
  smul_mem' := by
    rintro r c ⟨ξ, hξ, rfl⟩
    refine ⟨r • ξ, global_smul hξ r, ?_⟩
    funext a z
    simp only [coefficients, exterior, Pi.smul_apply]
    rw [extDerivWithin_smul r (ξ a) ((e a).open_target.uniqueDiffWithinAt z.2)]
    rfl

private def cut {Y : Surface} (e : Charts Y) (ρ : Y.carrier → ℝ)
    (Ω : RealForm Y 4) : RealForm Y 4 :=
  fun a z => ρ ((e a).symm z) • Ω a z

private theorem cut_global {Y : Surface} (e : Charts Y) (he : ChartCover e)
    (ρ : Y.carrier → ℝ)
    (hρ : letI := closedComplexManifold_isManifoldReal Y
          ContMDiff 𝓘(ℝ, C) 𝓘(ℝ) ∞ ρ)
    (Ω : RealForm Y 4) (hΩ : GlobalForm e Ω) : GlobalForm e (cut e ρ Ω) := by
  letI := closedComplexManifold_isManifoldReal Y
  refine ⟨fun a z hz => ?_, ?_⟩
  · have hsymm := contMDiffAt_symm_of_mem_maximalAtlas
      (complexChart_mem_realMaximalAtlas (he a).1) hz
    exact ((hρ.contMDiffAt.comp z hsymm).contDiffAt.contDiffWithinAt).smul
      (hΩ.1 a z hz)
  · intro a b z hz
    ext v
    have h := congrArg (fun t : RealAlt 4 => t v) (hΩ.2 a b z hz)
    simp only [cut, transition, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, (e b).left_inv hz.2] at h ⊢
    rw [h]

private theorem cut_supported {Y : Surface} (e : Charts Y) (ρ : Y.carrier → ℝ)
    (Ω : RealForm Y 4) {U : Set Y.carrier} (hρ : tsupport ρ ⊆ U) :
    Supported e U (cut e ρ Ω) := by
  refine ⟨tsupport ρ, isClosed_closure, hρ, fun a z hz hn => ?_⟩
  simp [cut, image_eq_zero_of_notMem_tsupport hn]

/-- Compactly supported top forms on a coordinate ball have at most one class
modulo global exact forms. -/
def H1 : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∀ a (Ω Ψ : RealForm Y 4), GlobalForm e Ω → GlobalForm e Ψ →
      Supported e (e a).source Ω → Supported e (e a).source Ψ →
      ¬ Exact e (coefficients e Ψ) →
      ∃ r : ℝ, Exact e (coefficients e Ω - r • coefficients e Ψ)

/-- Stokes with a nonnegative top form that is positive at one point. -/
def H2 : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∀ Ω : RealForm Y 4, GlobalForm e Ω →
      (∀ a z, z ∈ (e a).target → 0 ≤ Ω a z frame) →
      (∃ x : Y.carrier, ∀ a, x ∈ (e a).source → 0 < Ω a (e a x) frame) →
      ¬ Exact e (coefficients e Ω)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hLocal hStokes Y hY e he μ Ω hμ hΩ hpos
  classical
  letI : SimplyConnectedSpace Y.carrier := hY.1
  letI := closedComplexManifold_isManifoldReal Y
  let E := exactSpace e
  let q : TopCoefficients e →ₗ[ℝ] _ := E.mkQ
  let L (a : Y.carrier) : Submodule ℝ (TopCoefficients e ⧸ E) :=
    Submodule.span ℝ {v | ∃ Ψ : RealForm Y 4, GlobalForm e Ψ ∧
      Supported e (e a).source Ψ ∧ v = q (coefficients e Ψ)}
  have hline (a : Y.carrier) (Ψ : RealForm Y 4) (hΨ : GlobalForm e Ψ)
      (hs : Supported e (e a).source Ψ) (hn : ¬ Exact e (coefficients e Ψ)) :
      L a = Submodule.span ℝ {q (coefficients e Ψ)} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨Φ, hΦ, hsΦ, rfl⟩
      obtain ⟨r, hr⟩ := hLocal Y e he a Φ Ψ hΦ hΨ hsΦ hs hn
      have hr' : q (coefficients e Φ - r • coefficients e Ψ) = 0 :=
        (Submodule.Quotient.mk_eq_zero E).mpr hr
      rw [map_sub, map_smul, sub_eq_zero] at hr'
      exact Submodule.mem_span_singleton.mpr ⟨r, hr'.symm⟩
    · apply Submodule.span_le.mpr
      intro v hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact Submodule.subset_span ⟨Ψ, hΨ, hs, rfl⟩
  have hbump (U : Set Y.carrier) (hU : IsOpen U) {x : Y.carrier} (hx : x ∈ U) :
      ∃ Ψ : RealForm Y 4, GlobalForm e Ψ ∧
        (∀ V, U ⊆ V → Supported e V Ψ) ∧ ¬ Exact e (coefficients e Ψ) := by
    obtain ⟨W, hW, hxW, hWU⟩ := normal_exists_closure_subset
      (isClosed_singleton (x := x)) hU (Set.singleton_subset_iff.mpr hx)
    obtain ⟨ρ, hρ, hρ01, hsρ, hρone⟩ := exists_contMDiff_support_eq_eq_one_iff
      (I := 𝓘(ℝ, C)) (n := (⊤ : ℕ∞)) hW (isClosed_singleton (x := x)) hxW
    have htρ : tsupport ρ ⊆ U := by
      change closure (Function.support ρ) ⊆ U
      rw [hsρ]
      exact hWU
    refine ⟨cut e ρ μ, cut_global e he ρ hρ μ hμ,
      fun V hUV => cut_supported e ρ μ (htρ.trans hUV), ?_⟩
    apply hStokes Y e he _ (cut_global e he ρ hρ μ hμ)
    · intro a z hz
      exact mul_nonneg (hρ01 ⟨_, rfl⟩).1 (hpos a z hz).le
    · refine ⟨x, fun a ha => ?_⟩
      change 0 < ρ ((e a).symm (e a x)) * μ a (e a x) frame
      rw [(e a).left_inv ha, (hρone x).mp (Set.mem_singleton x), one_mul]
      exact hpos a _ ((e a).map_source ha)
  have hconstant : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(e a).open_source.mem_nhds (he a).2.1] with b hba
    obtain ⟨Ψ, hΨ, hs, hn⟩ := hbump _ ((e a).open_source.inter (e b).open_source)
      ⟨hba, (he b).2.1⟩
    rw [hline a Ψ hΨ (hs _ Set.inter_subset_left) hn,
      hline b Ψ hΨ (hs _ Set.inter_subset_right) hn]
  let a₀ : Y.carrier := Classical.choice PathConnectedSpace.nonempty
  have hmem (Φ : RealForm Y 4) (hΦ : GlobalForm e Φ) : q (coefficients e Φ) ∈ L a₀ := by
    have hcov : (Set.univ : Set Y.carrier) ⊆ ⋃ a : Y.carrier, (e a).source := fun x _ =>
      Set.mem_iUnion.mpr ⟨x, (he x).2.1⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun a => (e a).source)
      (fun a => (e a).open_source) hcov
    have hcovS : (Set.univ : Set Y.carrier) ⊆ ⋃ i : S, (e i.1).source := by
      intro x hx
      have h := hS hx
      simp only [Set.mem_iUnion, exists_prop] at h ⊢
      rcases h with ⟨a, haS, hxa⟩
      exact ⟨⟨a, haS⟩, hxa⟩
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, C))
      (M := Y.carrier) isClosed_univ (fun i : S => (e i.1).source)
      (fun i => (e i.1).open_source) hcovS
    have hsumρ (x : Y.carrier) : ∑ i : S, ρ i x = 1 := by
      have h := ρ.sum_eq_one (x := x) (Set.mem_univ x)
      rwa [finsum_eq_sum_of_fintype] at h
    have hsum : ∑ i : S, coefficients e (cut e (ρ i) Φ) = coefficients e Φ := by
      funext a z
      simp only [Finset.sum_apply, coefficients, cut, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, ← Finset.sum_mul, hsumρ, one_mul]
    rw [← hsum, _root_.map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← hconstant.apply_eq_of_preconnectedSpace i.1 a₀]
    exact Submodule.subset_span ⟨cut e (ρ i) Φ, cut_global e he (ρ i) (ρ i).contMDiff Φ hΦ,
      cut_supported e (ρ i) Φ (hρ i), rfl⟩
  obtain ⟨Ψ, hΨ, hs, hn⟩ := hbump _ (e a₀).open_source (he a₀).2.1
  have hL := hline a₀ Ψ hΨ (hs _ (fun _ h => h)) hn
  have hqμ := hmem μ hμ
  have hqΩ := hmem Ω hΩ
  rw [hL, Submodule.mem_span_singleton] at hqμ hqΩ
  obtain ⟨s, hs⟩ := hqμ
  obtain ⟨t, ht⟩ := hqΩ
  have hμne : q (coefficients e μ) ≠ 0 := by
    intro hzero
    exact hStokes Y e he μ hμ (fun a z hz => (hpos a z hz).le)
      ⟨a₀, fun a ha => hpos a _ ((e a).map_source ha)⟩
      ((Submodule.Quotient.mk_eq_zero E).mp hzero)
  have hsn : s ≠ 0 := fun h => hμne (by simpa [h] using hs.symm)
  refine ⟨t / s, ?_⟩
  change Exact e (coefficients e Ω - (t / s) • coefficients e μ)
  apply (Submodule.Quotient.mk_eq_zero E).mp
  change q (coefficients e Ω - (t / s) • coefficients e μ) = 0
  rw [map_sub, map_smul, ← hs, ← ht, smul_smul, div_mul_cancel₀ _ hsn, sub_self]

end

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
