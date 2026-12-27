import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `OMA.R_mo_496032_R1_H1_R1_H1_R1.H4`

Alexander dilation isotopy about `z`:
`D t y = if t = 0 then y else z + t⁻¹ • (e (z + t • (y - z)) - z)`.
Because `e =ᶠ[𝓝 z] id`, `D t y = y` on a neighborhood of `{0} × E3`, so `(t, y) ↦ D t y`
is continuous everywhere, `D t` is smooth and injective for every `t`, and by the chain rule
the scaling factors `t⁻¹` and `t` cancel to give `fderiv ℝ (D t) y = fderiv ℝ e (z + t • (y - z))`
for all `(t, y)`. Setting `G t x = D t (f x)` satisfies all requirements of `H4`.
-/

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1.H4 := by
  classical
  open OMA.S_mo_496032 Filter Topology Metric in
  open scoped Manifold ContDiff in
  intro S _ _ _ f hf hfinj e z he heinj heder hfixed
  let D : ℝ → E3 → E3 := fun t y =>
    if t = 0 then y else z + t⁻¹ • (e (z + t • (y - z)) - z)
  have hD0 : ∀ y, D 0 y = y := fun y => by simp [D]
  have hD1 : ∀ y, D 1 y = e y := fun y => by simp [D]
  have hfderiv_e_z : fderiv ℝ e z = ContinuousLinearMap.id ℝ E3 := by
    rw [Filter.EventuallyEq.fderiv_eq hfixed, fderiv_id]
  have hD_smooth : ∀ t : ℝ, ContDiff ℝ ∞ (D t) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      have : D 0 = id := funext hD0
      rw [this]
      exact contDiff_id
    · have hEq : D t = fun y => z + t⁻¹ • (e (z + t • (y - z)) - z) := by
        ext y; simp [D, ht]
      rw [hEq]
      have haff : ContDiff ℝ ∞ (fun y : E3 => z + t • (y - z)) := by fun_prop
      have hce : ContDiff ℝ ∞ (fun y : E3 => e (z + t • (y - z))) := he.comp haff
      fun_prop
  have hD_inj : ∀ t : ℝ, Function.Injective (D t) := by
    intro t y₁ y₂ h
    by_cases ht : t = 0
    · subst ht; simpa [D] using h
    · simp only [D, ht, ↓reduceIte] at h
      have h1 : t⁻¹ • (e (z + t • (y₁ - z)) - z) = t⁻¹ • (e (z + t • (y₂ - z)) - z) :=
        add_left_cancel h
      have h2 : e (z + t • (y₁ - z)) - z = e (z + t • (y₂ - z)) - z :=
        smul_right_injective E3 (inv_ne_zero ht) h1
      have h3 : z + t • (y₁ - z) = z + t • (y₂ - z) := heinj (sub_left_inj.mp h2)
      have h4 : y₁ - z = y₂ - z := smul_right_injective E3 ht (add_left_cancel h3)
      exact sub_left_inj.mp h4
  have hD_fderiv : ∀ (t : ℝ) (y : E3),
      fderiv ℝ (D t) y = fderiv ℝ e (z + t • (y - z)) := by
    intro t y
    by_cases ht : t = 0
    · subst ht
      have : D 0 = id := funext hD0
      rw [this, fderiv_id, zero_smul, add_zero, hfderiv_e_z]
    · have hEq : D t = fun w => z + t⁻¹ • (e (z + t • (w - z)) - z) := by
        ext w; simp [D, ht]
      rw [hEq]
      have haff : HasFDerivAt (fun w : E3 => z + t • (w - z))
          (t • ContinuousLinearMap.id ℝ E3) y := by
        have h1 : HasFDerivAt (fun w : E3 => w - z) (ContinuousLinearMap.id ℝ E3) y :=
          (hasFDerivAt_id y).sub_const z
        simpa using (h1.const_smul t).const_add z
      have he_at : HasFDerivAt e (fderiv ℝ e (z + t • (y - z))) (z + t • (y - z)) :=
        (he.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hcomp : HasFDerivAt (fun w : E3 => e (z + t • (w - z)) - z)
          ((fderiv ℝ e (z + t • (y - z))).comp (t • ContinuousLinearMap.id ℝ E3)) y :=
        (he_at.comp y haff).sub_const z
      have hfull : HasFDerivAt (fun w : E3 => z + t⁻¹ • (e (z + t • (w - z)) - z))
          (t⁻¹ • ((fderiv ℝ e (z + t • (y - z))).comp (t • ContinuousLinearMap.id ℝ E3))) y :=
        (hcomp.const_smul t⁻¹).const_add z
      rw [hfull.fderiv]
      ext v
      simp [smul_smul, inv_mul_cancel₀ ht]
  have hD_cont : Continuous (fun p : ℝ × E3 => D p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases ht : t = 0
    · subst ht
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hfixed
      have hopen : IsOpen {p : ℝ × E3 | ‖p.1 • (p.2 - z)‖ < δ} :=
        isOpen_lt ((continuous_fst.smul (continuous_snd.sub continuous_const)).norm) continuous_const
      have hmem : ((0 : ℝ), y) ∈ {p : ℝ × E3 | ‖p.1 • (p.2 - z)‖ < δ} := by
        simpa using hδ_pos
      have hev : (fun p : ℝ × E3 => D p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), y)] Prod.snd := by
        filter_upwards [hopen.mem_nhds hmem] with p hp
        by_cases hp0 : p.1 = 0
        · simp [D, hp0]
        · have hz_ball : z + p.1 • (p.2 - z) ∈ Metric.ball z δ := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact hp
          have he_id : e (z + p.1 • (p.2 - z)) = z + p.1 • (p.2 - z) := hδ_sub hz_ball
          simp [D, hp0, he_id, smul_smul, inv_mul_cancel₀ hp0]
      exact continuous_snd.continuousAt.congr hev.symm
    · have hopen : IsOpen {p : ℝ × E3 | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have hev : (fun p : ℝ × E3 => D p.1 p.2) =ᶠ[𝓝 (t, y)]
          (fun p : ℝ × E3 => z + p.1⁻¹ • (e (z + p.1 • (p.2 - z)) - z)) := by
        filter_upwards [hopen.mem_nhds ht] with p hp
        simp [D, hp]
      have hc : ContinuousAt (fun p : ℝ × E3 => z + p.1⁻¹ • (e (z + p.1 • (p.2 - z)) - z)) (t, y) := by
        refine continuousAt_const.add ?_
        refine (continuousAt_fst.inv₀ ht).smul ?_
        refine (he.continuous.continuousAt.comp ?_).sub continuousAt_const
        exact continuousAt_const.add (continuousAt_fst.smul (continuousAt_snd.sub continuousAt_const))
      exact hc.congr hev.symm
  let G : unitInterval → S → E3 := fun t x => D (t : ℝ) (f x)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; change D ((0 : unitInterval) : ℝ) (f x) = f x; simp [D]
  · funext x; change D ((1 : unitInterval) : ℝ) (f x) = e (f x); simp [D]
  · intro t
    exact (hD_smooth (t : ℝ)).contMDiff.comp hf.1
  · intro t x₁ x₂ h
    exact hfinj (hD_inj (t : ℝ) h)
  · exact hD_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hf.1.continuous.comp continuous_snd))
  · intro t x
    let c := chartAt E2 x
    let h := fun (u : unitInterval) (y : E2) => G u (c.symm y)
    have hf_chart : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := by
      have hmd := (contMDiffAt_iff.mp (hf.1.contMDiffAt (x := x))).2
      rw [modelWithCornersSelf_coe, Set.range_id] at hmd
      exact hmd.contDiffAt Filter.univ_mem
    have hD_diff_all : ∀ (u : unitInterval) (y : E2),
        DifferentiableAt ℝ (D (u : ℝ)) (f (c.symm y)) := fun u y =>
      ((hD_smooth (u : ℝ)).differentiable (by simp)).differentiableAt
    have hf_diff_near : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℝ (f ∘ c.symm) y := by
      have h1 : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ 1 (f ∘ c.symm) y :=
        (hf_chart.of_le (by simp)).eventually (by simp)
      filter_upwards [h1] with y hy
      exact hy.differentiableAt (by simp)
    have hfderiv_h_eq : ∀ᶠ p : unitInterval × E2 in 𝓝 (t, c x),
        fderiv ℝ (h p.1) p.2 =
          (fderiv ℝ e (z + (p.1 : ℝ) • (f (c.symm p.2) - z))).comp (fderiv ℝ (f ∘ c.symm) p.2) := by
      have hpre : ∀ᶠ p : unitInterval × E2 in 𝓝 (t, c x), DifferentiableAt ℝ (f ∘ c.symm) p.2 :=
        continuous_snd.continuousAt.eventually hf_diff_near
      filter_upwards [hpre] with p hp
      have hcomp : fderiv ℝ (fun y => D (p.1 : ℝ) ((f ∘ c.symm) y)) p.2 =
          (fderiv ℝ (D (p.1 : ℝ)) ((f ∘ c.symm) p.2)).comp (fderiv ℝ (f ∘ c.symm) p.2) :=
        fderiv_comp (g := D (p.1 : ℝ)) (f := f ∘ c.symm) p.2 (hD_diff_all p.1 p.2) hp
      change fderiv ℝ (fun y => D (p.1 : ℝ) ((f ∘ c.symm) y)) p.2 = _
      rw [hcomp, hD_fderiv]
      rfl
    constructor
    · have h0 := mem_of_mem_nhds hfderiv_h_eq
      rw [h0]
      have hfc_inj : Function.Injective (fderiv ℝ (f ∘ c.symm) (c x)) := by
        have hdiff_mf : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x :=
          hf.1.mdifferentiable (by simp) x
        have hmf : ∀ v : E2,
            mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v = fderiv ℝ (f ∘ c.symm) (c x) v := by
          intro v
          have h1 : mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v =
              fderivWithin ℝ (writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) x f)
                (Set.range (𝓘(ℝ, E2))) (c x) v := by
            simp only [mfderiv, hdiff_mf, ↓reduceIte]
            rfl
          have hwr : writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) x f = f ∘ c.symm := by ext y; rfl
          rw [h1, hwr, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
        intro v₁ v₂ hv
        apply hf.2 x
        change mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v₁ = mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v₂
        rw [hmf v₁, hmf v₂, hv]
      exact (heder _).comp hfc_inj
    · have hc_e : ContinuousAt (fun p : unitInterval × E2 =>
          fderiv ℝ e (z + (p.1 : ℝ) • (f (c.symm p.2) - z))) (t, c x) := by
        have hfe : Continuous (fderiv ℝ e) := he.continuous_fderiv (by simp)
        have hc_cs : ContinuousAt (f ∘ c.symm) (c x) := hf_chart.continuousAt
        have hc_cs2 : ContinuousAt (fun p : unitInterval × E2 => f (c.symm p.2)) (t, c x) :=
          ContinuousAt.comp (f := Prod.snd) (g := f ∘ c.symm) (x := (t, c x))
            hc_cs continuousAt_snd
        refine hfe.continuousAt.comp ?_
        refine continuousAt_const.add ?_
        exact (continuous_subtype_val.comp continuous_fst).continuousAt.smul
          (hc_cs2.sub continuousAt_const)
      have hc_fc : ContinuousAt (fun p : unitInterval × E2 =>
          fderiv ℝ (f ∘ c.symm) p.2) (t, c x) :=
        ContinuousAt.comp (f := Prod.snd) (g := fderiv ℝ (f ∘ c.symm)) (x := (t, c x))
          (hf_chart.continuousAt_fderiv (by simp)) continuousAt_snd
      have hc_comp : ContinuousAt (fun p : unitInterval × E2 =>
          (fderiv ℝ e (z + (p.1 : ℝ) • (f (c.symm p.2) - z))).comp
            (fderiv ℝ (f ∘ c.symm) p.2)) (t, c x) :=
        ((ContinuousLinearMap.compL ℝ E2 E3 E3).continuous₂.continuousAt.comp
          (hc_e.prodMk hc_fc))
      have hev_symm : (fun p : unitInterval × E2 =>
          (fderiv ℝ e (z + (p.1 : ℝ) • (f (c.symm p.2) - z))).comp (fderiv ℝ (f ∘ c.symm) p.2))
          =ᶠ[𝓝 (t, c x)] (fun p : unitInterval × E2 => fderiv ℝ (h p.1) p.2) := by
        filter_upwards [hfderiv_h_eq] with p hp
        exact hp.symm
      exact hc_comp.congr hev_symm
