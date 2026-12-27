import OMAReductions.R_mo_424953_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Function Set Topology
open scoped Manifold ContDiff

namespace OMA.P_mo_424953_R1_H3_R1_H3_R1_H2_R1_H2

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def T (A : E 2 →L[ℝ] E 5) (p q : E 5) : Prop :=
  ∀ (u : E 2) (a b : ℝ), A u = a • p + b • q → u = 0 ∧ a = 0 ∧ b = 0

noncomputable def Lmap (A : E 2 →L[ℝ] E 5) (p q : E 5) : (E 2 × ℝ × ℝ) →L[ℝ] E 5 :=
  A.comp (ContinuousLinearMap.fst ℝ (E 2) (ℝ × ℝ)) -
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (E 2) (ℝ × ℝ))).smulRight p -
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (E 2) (ℝ × ℝ))).smulRight q

lemma Lmap_apply (A : E 2 →L[ℝ] E 5) (p q : E 5) (z : E 2 × ℝ × ℝ) :
    Lmap A p q z = A z.1 - z.2.1 • p - z.2.2 • q := rfl

lemma T_open {A : E 2 →L[ℝ] E 5} {p q : E 5} (h : T A p q) :
    ∃ ε > 0, ∀ (A' : E 2 →L[ℝ] E 5) (p' q' : E 5), ‖A' - A‖ < ε → ‖p' - p‖ < ε →
      ‖q' - q‖ < ε → T A' p' q' := by
  have hinj : Injective (Lmap A p q) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, a, b⟩ hz
    rw [Lmap_apply] at hz
    have h1 : A u = a • p + b • q := by
      have := sub_eq_zero.mp hz
      rw [sub_eq_iff_eq_add] at this
      rw [this]; abel
    obtain ⟨rfl, rfl, rfl⟩ := h u a b h1
    rfl
  obtain ⟨K, hK⟩ := (Lmap A p q).antilipschitz_of_injective_of_isClosed_range hinj
    (LinearMap.range (Lmap A p q).toLinearMap).closed_of_finiteDimensional
  refine ⟨1 / (3 * ((K : ℝ) + 1)), by positivity, ?_⟩
  intro A' p' q' hA hp hq u a b he
  set z : E 2 × ℝ × ℝ := (u, a, b)
  have hb := (Lmap A p q).bound_of_antilipschitz hK z
  have hLz : Lmap A p q z = (A - A') u - a • (p - p') - b • (q - q') := by
    rw [Lmap_apply]
    change A u - a • p - b • q = (A - A') u - a • (p - p') - b • (q - q')
    have hAA : (A - A') u = A u - A' u := rfl
    rw [hAA, he, smul_sub, smul_sub]
    abel
  have hu : ‖u‖ ≤ ‖z‖ := norm_fst_le z
  have ha : ‖a‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have hb' : ‖b‖ ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
  set ε := 1 / (3 * ((K : ℝ) + 1))
  have hn : ‖Lmap A p q z‖ ≤ 3 * ε * ‖z‖ := by
    rw [hLz]
    have e1 : ‖(A - A') u‖ ≤ ε * ‖z‖ := by
      calc ‖(A - A') u‖ ≤ ‖A - A'‖ * ‖u‖ := (A - A').le_opNorm u
        _ ≤ ε * ‖z‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul hA.le hu (norm_nonneg _) (by positivity)
    have e2 : ‖a • (p - p')‖ ≤ ε * ‖z‖ := by
      rw [norm_smul, norm_sub_rev, mul_comm]
      exact mul_le_mul hp.le ha (norm_nonneg _) (by positivity)
    have e3 : ‖b • (q - q')‖ ≤ ε * ‖z‖ := by
      rw [norm_smul, norm_sub_rev, mul_comm]
      exact mul_le_mul hq.le hb' (norm_nonneg _) (by positivity)
    calc ‖(A - A') u - a • (p - p') - b • (q - q')‖
        ≤ ‖(A - A') u - a • (p - p')‖ + ‖b • (q - q')‖ := norm_sub_le _ _
      _ ≤ ‖(A - A') u‖ + ‖a • (p - p')‖ + ‖b • (q - q')‖ := by
          linarith [norm_sub_le ((A - A') u) (a • (p - p'))]
      _ ≤ 3 * ε * ‖z‖ := by linarith
  have hz0 : ‖z‖ = 0 := by
    have hK1 : (K : ℝ) * (3 * ε) < 1 := by
      simp only [ε]
      have : (0 : ℝ) ≤ K := K.2
      field_simp
      linarith
    have hzn := norm_nonneg z
    have : ‖z‖ ≤ (K : ℝ) * (3 * ε) * ‖z‖ := by
      calc ‖z‖ ≤ K * ‖Lmap A p q z‖ := hb
        _ ≤ K * (3 * ε * ‖z‖) := mul_le_mul_of_nonneg_left hn K.2
        _ = _ := by ring
    nlinarith
  have hz : z = 0 := norm_eq_zero.mp hz0
  simp only [z, Prod.mk_eq_zero] at hz
  exact ⟨hz.1, hz.2.1, hz.2.2⟩


variable {M : Type} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]

def Tr (f : M → E 5) (y : M) (p q : E 5) : Prop :=
  ∀ (u : TangentSpace 𝓘(ℝ, E 2) y) (a b : ℝ),
    mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f y u = a • p + b • q → u = 0 ∧ a = 0 ∧ b = 0

noncomputable def C (f : M → E 5) (x₀ y : M) : E 2 →L[ℝ] E 5 :=
  fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E 2) x₀).symm) (extChartAt 𝓘(ℝ, E 2) x₀ y)

lemma C_eq {f : M → E 5} {x₀ y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E 2) x₀).source)
    (hf : MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f y) :
    C f x₀ y = (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f y).comp
      (mfderivWithin 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) (extChartAt 𝓘(ℝ, E 2) x₀).symm
        (range 𝓘(ℝ, E 2)) (extChartAt 𝓘(ℝ, E 2) x₀ y)) := by
  have hmem := (extChartAt 𝓘(ℝ, E 2) x₀).map_source hy
  have h := mfderiv_comp_mfderivWithin_of_eq hf
    (mdifferentiableWithinAt_extChartAt_symm hmem)
    (by simp only [modelWithCornersSelf_coe, range_id]; exact uniqueMDiffWithinAt_univ _)
    ((extChartAt 𝓘(ℝ, E 2) x₀).left_inv hy)
  rw [← h]
  simp only [C, modelWithCornersSelf_coe, range_id, mfderivWithin_univ, mfderiv_eq_fderiv]

lemma Tr_iff {f : M → E 5} {x₀ y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E 2) x₀).source)
    (hf : MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f y) (p q : E 5) :
    Tr f y p q ↔ T (C f x₀ y) p q := by
  rw [C_eq hy hf]
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E 2)) hy
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E 2))
    ((extChartAt 𝓘(ℝ, E 2) x₀).map_source hy)
  constructor
  · intro h u a b he
    obtain ⟨h1, h2, h3⟩ := h _ a b he
    refine ⟨?_, h2, h3⟩
    obtain ⟨L, hL⟩ := hinv
    exact (ContinuousLinearEquiv.map_eq_zero_iff L).mp ((congrArg (fun F => F u) hL).trans h1)
  · intro h u a b he
    have key : ∀ u : E 2, (mfderivWithin 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) (extChartAt 𝓘(ℝ, E 2) x₀).symm
        (range 𝓘(ℝ, E 2)) (extChartAt 𝓘(ℝ, E 2) x₀ y))
        (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) (extChartAt 𝓘(ℝ, E 2) x₀) y u) = u :=
      fun u => congrArg (fun F => F u) hid
    obtain ⟨h1, h2, h3⟩ := h (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) (extChartAt 𝓘(ℝ, E 2) x₀) y u) a b
      ((congrArg (fun z => mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f y z) (key u)).trans he)
    refine ⟨?_, h2, h3⟩
    exact (key u).symm.trans ((congrArg (fun z => (mfderivWithin 𝓘(ℝ, E 2) 𝓘(ℝ, E 2)
      (extChartAt 𝓘(ℝ, E 2) x₀).symm (range 𝓘(ℝ, E 2)) (extChartAt 𝓘(ℝ, E 2) x₀ y)) z) h1).trans
      (map_zero _))


lemma local_margin {f : M → E 5} (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ f)
    {v w : M → E 5} (hv : Continuous v) (hw : Continuous w)
    (ht : ∀ y, Tr f y (v y) (w y)) (x₀ : M) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 x₀, ∀ p q : E 5, ‖p - v y‖ < δ → ‖q - w y‖ < δ → Tr f y p q := by
  have hmd : ∀ y, MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f y :=
    fun y => (hf y).mdifferentiableAt (by simp)
  have hx₀ : x₀ ∈ (extChartAt 𝓘(ℝ, E 2) x₀).source := mem_extChartAt_source x₀
  obtain ⟨ε, hε, hT⟩ := T_open ((Tr_iff hx₀ (hmd x₀) _ _).mp (ht x₀))
  have hg : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E 2) x₀).symm)
      (extChartAt 𝓘(ℝ, E 2) x₀).target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hcont : ContinuousAt (C f x₀) x₀ := by
    have h1 := (hg.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target x₀)
      (by simp)).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    exact h1.comp (continuousAt_extChartAt x₀)
  refine ⟨ε / 2, by positivity, ?_⟩
  have hs : (extChartAt 𝓘(ℝ, E 2) x₀).source ∈ 𝓝 x₀ := extChartAt_source_mem_nhds x₀
  have hC : ∀ᶠ y in 𝓝 x₀, ‖C f x₀ y - C f x₀ x₀‖ < ε := by
    have := hcont.eventually (Metric.ball_mem_nhds (C f x₀ x₀) hε)
    filter_upwards [this] with y hy
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hV : ∀ᶠ y in 𝓝 x₀, ‖v y - v x₀‖ < ε / 2 := by
    have := (hv.continuousAt (x := x₀)).eventually (Metric.ball_mem_nhds (v x₀) (half_pos hε))
    filter_upwards [this] with y hy
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hW : ∀ᶠ y in 𝓝 x₀, ‖w y - w x₀‖ < ε / 2 := by
    have := (hw.continuousAt (x := x₀)).eventually (Metric.ball_mem_nhds (w x₀) (half_pos hε))
    filter_upwards [this] with y hy
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  filter_upwards [hs, hC, hV, hW] with y hys hyC hyV hyW
  intro p q hp hq
  rw [Tr_iff hys (hmd y)]
  refine hT _ _ _ hyC ?_ ?_
  · calc ‖p - v x₀‖ = ‖(p - v y) + (v y - v x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p - v y‖ + ‖v y - v x₀‖ := norm_add_le _ _
      _ < ε := by linarith
  · calc ‖q - w x₀‖ = ‖(q - w y) + (w y - w x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - w y‖ + ‖w y - w x₀‖ := norm_add_le _ _
      _ < ε := by linarith

theorem leaf (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]
    (f : M → E 5) (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ f)
    (v w : M → E 5) (hv : Continuous v) (hw : Continuous w)
    (ht : ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),
        mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v x + b • w x →
        u = 0 ∧ a = 0 ∧ b = 0) :
    ∃ v' w' : M → E 5, ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ v' ∧
      ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ w' ∧
      ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),
        mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v' x + b • w' x →
        u = 0 ∧ a = 0 ∧ b = 0 := by
  classical
  choose δ hδ hloc using local_margin hf hv hw ht
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover _ hloc
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hx : x ∈ ⋃ z ∈ s, {y | ∀ p q : E 5, ‖p - v y‖ < δ z → ‖q - w y‖ < δ z → Tr f y p q} := by
      rw [hs]; trivial
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.mp hx
    exact ⟨z, hz⟩
  obtain ⟨z₀, -, hz₀⟩ := s.exists_min_image δ hne
  have hglob : ∀ y p q, ‖p - v y‖ < δ z₀ → ‖q - w y‖ < δ z₀ → Tr f y p q := by
    intro y p q hp hq
    have hy : y ∈ ⋃ z ∈ s, {y | ∀ p q : E 5, ‖p - v y‖ < δ z → ‖q - w y‖ < δ z → Tr f y p q} := by
      rw [hs]; trivial
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
    exact hyz p q (lt_of_lt_of_le hp (hz₀ z hz)) (lt_of_lt_of_le hq (hz₀ z hz))
  let t : M → Set (E 5 × E 5) := fun y => Metric.ball (v y) (δ z₀) ×ˢ Metric.ball (w y) (δ z₀)
  have htc : ∀ y, Convex ℝ (t y) := fun y => (convex_ball _ _).prod (convex_ball _ _)
  have hlc : ∀ x : M, ∃ c : E 5 × E 5, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro x
    refine ⟨(v x, w x), ?_⟩
    have h1 := (hv.continuousAt (x := x)).eventually (Metric.ball_mem_nhds (v x) (hδ z₀))
    have h2 := (hw.continuousAt (x := x)).eventually (Metric.ball_mem_nhds (w x) (hδ z₀))
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨Metric.mem_ball_comm.mp hy1, Metric.mem_ball_comm.mp hy2⟩
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, E 2) (n := (⊤ : ℕ∞)) htc hlc
  refine ⟨fun y => (G y).1, fun y => (G y).2,
    (ContinuousLinearMap.fst ℝ (E 5) (E 5)).contDiff.contMDiff.comp G.contMDiff,
    (ContinuousLinearMap.snd ℝ (E 5) (E 5)).contDiff.contMDiff.comp G.contMDiff, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := hG x
  exact hglob x _ _ (by simpa only [Metric.mem_ball, dist_eq_norm] using h1)
    (by simpa only [Metric.mem_ball, dist_eq_norm] using h2)

end OMA.P_mo_424953_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro M _ _ _ _ _ _ _ f hf _ v w hv hw ht
  exact OMA.P_mo_424953_R1_H3_R1_H3_R1_H2_R1_H2.leaf M f hf v w hv hw ht
