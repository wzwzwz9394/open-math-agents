-- Credit: @longvvy
import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R2

open Filter Set Metric
open scoped Topology Classical

noncomputable section

namespace VitushkinKernels

variable {K : Set ℂ}

private def kernels (K : Set ℂ) : Set (↥(Kᶜ : Set ℂ) → ℂ) :=
  (fun (w : ℂ) (z : ↥(Kᶜ : Set ℂ)) => ((z : ℂ) - w)⁻¹) '' K

private def extendOff (K : Set ℂ) (g : ↥(Kᶜ : Set ℂ) → ℂ) (z : ℂ) : ℂ :=
  if hz : z ∈ Kᶜ then g ⟨z, hz⟩ else 0

private lemma extendOff_eq (g : ↥(Kᶜ : Set ℂ) → ℂ) {z : ℂ} (hz : z ∈ Kᶜ) :
    extendOff K g z = g ⟨z, hz⟩ := dif_pos hz

/-- A closed disk constraint on a continuous linear combination of coordinates
passes from the kernels to the whole closed convex hull. -/
private lemma disk_bound {g : ↥(Kᶜ : Set ℂ) → ℂ}
    (hg : g ∈ closure (convexHull ℝ (kernels K)))
    (L : (↥(Kᶜ : Set ℂ) → ℂ) →L[ℝ] ℂ) {c : ℂ} {r : ℝ}
    (h : ∀ w ∈ K, dist (L (fun z => ((z : ℂ) - w)⁻¹)) c ≤ r) :
    dist (L g) c ≤ r := by
  have sub : kernels K ⊆ L ⁻¹' closedBall c r := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_closedBall.mpr (h w hw)
  have cv : Convex ℝ (L ⁻¹' closedBall c r) :=
    (convex_closedBall c r).linear_preimage L.toLinearMap
  exact mem_closedBall.mp (closure_minimal (convexHull_min sub cv)
    (isClosed_closedBall.preimage L.continuous) hg)

/-- Joint continuity at each pole yields a single neighborhood valid for all poles. -/
private lemma uniform_near (hK : IsCompact K) (k : ℂ → ℂ → ℂ) (x : ℂ)
    (hc : ∀ w ∈ K, ContinuousAt (fun p : ℂ × ℂ => k p.1 p.2) (x, w))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ w ∈ K, dist (k y w) (k x w) ≤ ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro w hw
  have h₁ := (hc w hw).tendsto
  have h₂ : Tendsto (fun p : ℂ × ℂ => k x p.2) (𝓝 (x, w)) (𝓝 (k x w)) :=
    h₁.comp (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  exact (h₁.dist h₂).eventually_le_const (by simpa using hε)

private lemma hull_differentiable {g : ↥(Kᶜ : Set ℂ) → ℂ}
    (hg : g ∈ convexHull ℝ (kernels K)) : DifferentiableOn ℂ (extendOff K g) Kᶜ := by
  let D := {f : ↥(Kᶜ : Set ℂ) → ℂ | DifferentiableOn ℂ (extendOff K f) Kᶜ}
  have sub : kernels K ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) Kᶜ := by
      apply (differentiableOn_id.sub (differentiableOn_const w)).inv
      intro z hz he
      have heq : z = w := sub_eq_zero.mp he
      exact hz (heq.symm ▸ hw : z ∈ K)
    exact hd.congr fun _ hz => extendOff_eq _ hz
  have cv : Convex ℝ D := by
    intro f hf g hg a b _ _ _
    change DifferentiableOn ℂ (extendOff K f) Kᶜ at hf
    change DifferentiableOn ℂ (extendOff K g) Kᶜ at hg
    refine ((hf.const_smul a).add (hg.const_smul b)).congr ?_
    intro z hz
    simp only [extendOff_eq _ hz, Pi.add_apply, Pi.smul_apply]
  exact convexHull_min sub cv hg

private def evalAt (x : ℂ) (hx : x ∈ Kᶜ) : (↥(Kᶜ : Set ℂ) → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj ⟨x, hx⟩

private lemma equicontinuity (hK : IsCompact K) {x : ℂ} (hx : x ∈ Kᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ g ∈ closure (convexHull ℝ (kernels K)),
      dist (extendOff K g y) (extendOff K g x) ≤ ε := by
  have hc : ∀ w ∈ K, ContinuousAt (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹) (x, w) := by
    intro w hw
    have hne : x - w ≠ 0 := sub_ne_zero.mpr fun he => hx (he.symm ▸ hw : x ∈ K)
    exact (continuousAt_fst.sub continuousAt_snd).inv₀ hne
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx,
    uniform_near hK (fun y w => (y - w)⁻¹) x hc hε] with y hy hyw g hg
  rw [extendOff_eq _ hy, extendOff_eq _ hx, dist_eq_norm, ← dist_zero_right]
  refine disk_bound hg (evalAt y hy - evalAt x hx) ?_
  intro w hw
  change dist ((y - w)⁻¹ - (x - w)⁻¹) 0 ≤ ε
  rw [dist_zero_right, ← dist_eq_norm]
  exact hyw w hw

/-- Along the neighborhood filter of F within the convex hull, convergence at x
and the common oscillation estimate give uniform control near x. -/
private lemma locally_uniform (hK : IsCompact K) {F : ↥(Kᶜ : Set ℂ) → ℂ}
    (hF : F ∈ closure (convexHull ℝ (kernels K))) :
    TendstoLocallyUniformlyOn (extendOff K) (extendOff K F)
      (𝓝[convexHull ℝ (kernels K)] F) Kᶜ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hδ : 0 < ε / 3 := by positivity
  have ht := equicontinuity hK hx hδ
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
  have hev : Tendsto (evalAt x hx) (𝓝[convexHull ℝ (kernels K)] F)
      (𝓝 (evalAt x hx F)) :=
    ((evalAt x hx).continuous.tendsto F).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, Metric.tendsto_nhds.mp hev _ hδ]
    with g hg hclose y hy
  have hmid : dist (extendOff K F x) (extendOff K g x) < ε / 3 := by
    rw [dist_comm, extendOff_eq _ hx, extendOff_eq _ hx]
    exact hclose
  refine lt_of_le_of_lt (dist_triangle4 _ (extendOff K F x) (extendOff K g x) _) ?_
  rw [dist_comm (extendOff K g x) (extendOff K g y)]
  linarith only [hy F hF, hmid, hy g (subset_closure hg)]

private lemma inv_at_infty : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

private lemma away_zero : ∀ᶠ z in cocompact ℂ, z ≠ 0 :=
  (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact

/-- In the coordinate t = 1/z the normalized kernels are (1 - t w)⁻¹,
jointly continuous at (0, w) with value one. -/
private lemma coefficient (hK : IsCompact K) {F : ↥(Kᶜ : Set ℂ) → ℂ}
    (hF : F ∈ closure (convexHull ℝ (kernels K))) :
    Tendsto (fun z => z * extendOff K F z) (cocompact ℂ) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ∀ w ∈ K, ContinuousAt (fun p : ℂ × ℂ => (1 - p.1 * p.2)⁻¹) (0, w) := by
    intro w _
    exact (continuousAt_const.sub (continuousAt_fst.mul continuousAt_snd)).inv₀
      (by simp)
  have hu := uniform_near hK (fun t w => (1 - t * w)⁻¹) 0 hc (half_pos hε)
  filter_upwards [hK.compl_mem_cocompact, away_zero, inv_at_infty.eventually hu]
    with z hz hz0 hzw
  rw [extendOff_eq _ hz]
  refine lt_of_le_of_lt (disk_bound hF (z • evalAt z hz) (c := 1) ?_) (half_lt_self hε)
  intro w hw
  have he : 1 - z⁻¹ * w = (z - w) / z := by
    rw [sub_div, div_self hz0, div_eq_mul_inv, mul_comm w]
  have h := hzw w hw
  rw [he, inv_div, div_eq_mul_inv, zero_mul, sub_zero, inv_one] at h
  exact h

end VitushkinKernels

open VitushkinKernels

theorem OMA.solution :
    OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R2.H3 := by
  intro K hK F hF
  change F ∈ closure (convexHull ℝ (kernels K)) at hF
  have hlim := coefficient hK hF
  refine ⟨extendOff K F, fun z => extendOff_eq F z.property, ?_, ?_, hlim⟩
  · have := mem_closure_iff_nhdsWithin_neBot.mp hF
    have hopen := hK.isClosed.isOpen_compl
    have hd : ∀ᶠ g in 𝓝[convexHull ℝ (kernels K)] F, DifferentiableOn ℂ (extendOff K g) Kᶜ :=
      eventually_mem_nhdsWithin.mono fun _ hg => hull_differentiable hg
    exact ((locally_uniform hK hF).differentiableOn hd hopen).analyticOnNhd hopen
  · have hzero : Tendsto (fun z => z⁻¹ * (z * extendOff K F z)) (cocompact ℂ) (𝓝 0) := by
      simpa only [zero_mul] using inv_at_infty.mul hlim
    apply hzero.congr'
    filter_upwards [away_zero] with z hz using inv_mul_cancel_left₀ hz _
