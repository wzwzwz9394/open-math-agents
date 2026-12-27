import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3

open Function MeasureTheory

private lemma lp_norm_emb_coord {Q : Type} [Group Q] [DecidableEq Q]
    (p : Q →₀ ℝ) (s : Q) :
    ‖∑ x ∈ p.support, (p x) • (lp.single (E := fun _ : Q => ℝ) 1 (s * x) (1 : ℝ) -
        lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ))‖ =
      ∑ y ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * y) - p y| := by
  let U : Finset Q := p.support ∪ p.support.image (s * ·)
  have h1 :
      (∑ x ∈ p.support, (p x) • lp.single (E := fun _ : Q => ℝ) 1 (s * x) (1 : ℝ)) =
        ∑ y ∈ U, lp.single (E := fun _ : Q => ℝ) 1 y (p (s⁻¹ * y)) := by
    have hsmul :
        (∑ x ∈ p.support, (p x) • lp.single (E := fun _ : Q => ℝ) 1 (s * x) (1 : ℝ)) =
          ∑ x ∈ p.support, lp.single (E := fun _ : Q => ℝ) 1 (s * x) (p x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    have himg :
        (∑ y ∈ p.support.image (s * ·), lp.single (E := fun _ : Q => ℝ) 1 y (p (s⁻¹ * y))) =
          ∑ x ∈ p.support, lp.single (E := fun _ : Q => ℝ) 1 (s * x) (p x) := by
      rw [Finset.sum_image (fun a _ b _ h => mul_left_cancel h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [← himg]
    refine Finset.sum_subset Finset.subset_union_right fun y _ hy => ?_
    have hnot : s⁻¹ * y ∉ p.support := by
      intro hmem
      apply hy
      exact Finset.mem_image.mpr ⟨s⁻¹ * y, hmem, by simp⟩
    rw [Finsupp.notMem_support_iff.mp hnot]
    simp
  have h2 :
      (∑ x ∈ p.support, (p x) • lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) =
        ∑ y ∈ U, lp.single (E := fun _ : Q => ℝ) 1 y (p y) := by
    have hsmul :
        (∑ x ∈ p.support, (p x) • lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) =
          ∑ x ∈ p.support, lp.single (E := fun _ : Q => ℝ) 1 x (p x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Finset.sum_subset Finset.subset_union_left fun y _ hy => ?_
    rw [Finsupp.notMem_support_iff.mp hy]
    simp
  have hcomb :
      (∑ x ∈ p.support, (p x) • (lp.single (E := fun _ : Q => ℝ) 1 (s * x) (1 : ℝ) -
          lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ))) =
        ∑ y ∈ U, lp.single (E := fun _ : Q => ℝ) 1 y (p (s⁻¹ * y) - p y) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib, ← lp.single_sub]
  rw [hcomb]
  have hnorm := lp.norm_sum_single (E := fun _ : Q => ℝ) (p := 1)
    (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) (fun y => p (s⁻¹ * y) - p y) U
  rw [ENNReal.toReal_one, Real.rpow_one] at hnorm
  simpa only [Real.rpow_one, Real.norm_eq_abs] using hnorm

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3 Function MeasureTheory

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro Q hQ hCountQ hDecQ hFPP S ε hε
  by_cases hS : S.Nonempty
  · by_contra hno
    push Not at hno
    let E := (s : S) → lp (fun _ : Q => ℝ) 1
    let step : Q → E := fun x s =>
      lp.single (E := fun _ : Q => ℝ) 1 (s.1 * x) (1 : ℝ) -
        lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)
    let emb : (Q →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ step
    have hemb_apply : ∀ (p : Q →₀ ℝ) (s : S),
        emb p s = ∑ x ∈ p.support, (p x) • (lp.single (E := fun _ : Q => ℝ) 1 (s.1 * x) (1 : ℝ) -
          lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) := by
      intro p s
      simp only [emb, Finsupp.linearCombination_apply, Finsupp.sum, step]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => rfl
    let P : Set (Q →₀ ℝ) := {p | (∀ x, 0 ≤ p x) ∧ ∑ x ∈ p.support, p x = 1}
    have hP_conv : Convex ℝ P := by
      intro p1 hp1 p2 hp2 a b ha hb hab
      refine ⟨fun x => ?_, ?_⟩
      · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hp1.1 x)) (mul_nonneg hb (hp2.1 x))
      · let U := p1.support ∪ p2.support
        have hsub : (a • p1 + b • p2).support ⊆ U :=
          Finset.Subset.trans Finsupp.support_add
            (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
        calc
          (∑ x ∈ (a • p1 + b • p2).support, (a • p1 + b • p2) x)
              = ∑ x ∈ U, (a • p1 + b • p2) x :=
                Finset.sum_subset hsub fun x _ hx => Finsupp.notMem_support_iff.mp hx
          _ = a * (∑ x ∈ U, p1 x) + b * (∑ x ∈ U, p2 x) := by
                simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = a * (∑ x ∈ p1.support, p1 x) + b * (∑ x ∈ p2.support, p2 x) := by
                congr 2
                · exact (Finset.sum_subset Finset.subset_union_left fun x _ hx =>
                    Finsupp.notMem_support_iff.mp hx).symm
                · exact (Finset.sum_subset Finset.subset_union_right fun x _ hx =>
                    Finsupp.notMem_support_iff.mp hx).symm
          _ = 1 := by rw [hp1.2, hp2.2, mul_one, mul_one, hab]
    let C : Set E := closure (emb '' P)
    have hC_conv : Convex ℝ C := (hP_conv.linear_image emb).closure
    have hC_closed : IsClosed C := isClosed_closure
    have h0_not_mem : (0 : E) ∉ C := by
      have hsub : emb '' P ⊆ {u : E | ε ≤ ‖u‖} := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨s, hs, hge⟩ := hno p hp.1 hp.2
        have hcoord : ‖emb p ⟨s, hs⟩‖ =
            ∑ x ∈ p.support ∪ p.support.image (s * ·), |p (s⁻¹ * x) - p x| := by
          rw [hemb_apply p ⟨s, hs⟩]
          exact lp_norm_emb_coord p s
        exact le_trans hge (hcoord ▸ norm_le_pi_norm (emb p) ⟨s, hs⟩)
      have hcl : C ⊆ {u : E | ε ≤ ‖u‖} :=
        closure_minimal hsub (isClosed_le continuous_const continuous_norm)
      intro h0
      have hle : ε ≤ ‖(0 : E)‖ := hcl h0
      rw [norm_zero] at hle
      linarith
    obtain ⟨Λ, δ, hδ0, hδC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed h0_not_mem
    have hδ_pos : 0 < δ := by simpa using hδ0
    let f : S → Q → ℝ := fun s x => Λ (Pi.single s (lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)))
    let M : ℝ := ‖Λ‖ + 1
    have hM_bound : ∀ (s : S) (x : Q), |f s x| ≤ M := by
      intro s x
      have h1 : ‖Λ (Pi.single s (lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)))‖ ≤
          ‖Λ‖ * ‖(Pi.single s (lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) : E)‖ :=
        Λ.le_opNorm _
      have h2 : ‖(Pi.single s (lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) : E)‖ = 1 := by
        rw [Pi.norm_single, lp.norm_single (by norm_num : (0 : ENNReal) < 1), norm_one]
      rw [h2, mul_one, Real.norm_eq_abs] at h1
      dsimp [f, M]
      linarith
    have hdrift : ∀ x : Q, δ < ∑ s : S, (f s (s.1 * x) - f s x) := by
      intro x
      let p : Q →₀ ℝ := Finsupp.single x 1
      have hp : p ∈ P := by
        refine ⟨fun y => ?_, ?_⟩
        · simp [p, Finsupp.single_apply]
          split_ifs <;> norm_num
        · simp [p]
      have hmemC : emb p ∈ C := subset_closure ⟨p, hp, rfl⟩
      have hlt := hδC (emb p) hmemC
      have hemb_p : emb p = ∑ s : S, Pi.single s
          (lp.single (E := fun _ : Q => ℝ) 1 (s.1 * x) (1 : ℝ) -
            lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) := by
        ext s y
        simp only [emb, p, Finsupp.linearCombination_single, one_smul, step]
        rw [Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ ht
          have h0 : Pi.single (M := fun _ : S => lp (fun _ : Q => ℝ) 1) t
              (lp.single (E := fun _ : Q => ℝ) 1 (t.1 * x) (1 : ℝ) -
                lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)) s = 0 :=
            Pi.single_eq_of_ne (Ne.symm ht) _
          rw [h0]
          rfl
        · intro h
          exact False.elim (h (Finset.mem_univ s))
      rw [hemb_p, map_sum] at hlt
      have heq :
          (∑ s : S, Λ (Pi.single s
            (lp.single (E := fun _ : Q => ℝ) 1 (s.1 * x) (1 : ℝ) -
              lp.single (E := fun _ : Q => ℝ) 1 x (1 : ℝ)))) =
            ∑ s : S, (f s (s.1 * x) - f s x) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Pi.single_sub, map_sub]
      rwa [heq] at hlt
    let Ω := S → Q → Set.Icc (-M) M
    have hIcc_cm : TopologicalSpace.IsCompletelyMetrizableSpace (Set.Icc (-M) M) :=
      isClosed_Icc.isCompletelyMetrizableSpace
    have hQ_cm : TopologicalSpace.IsCompletelyMetrizableSpace (Q → Set.Icc (-M) M) :=
      TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
    have hΩ_cm : TopologicalSpace.IsCompletelyMetrizableSpace Ω :=
      TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
    have hΩ_met : TopologicalSpace.MetrizableSpace Ω := inferInstance
    let Kset : Set Ω :=
      {ω | ∀ y : Q, δ ≤ ∑ s : S, ((ω s (y * s.1⁻¹) : ℝ) - (ω s y : ℝ))}
    have hKset_closed : IsClosed Kset := by
      have heq : Kset = ⋂ y : Q, {ω : Ω | δ ≤ ∑ s : S, ((ω s (y * s.1⁻¹) : ℝ) - (ω s y : ℝ))} := by
        ext ω
        simp [Kset]
      rw [heq]
      refine isClosed_iInter fun y => isClosed_le continuous_const ?_
      refine continuous_finsetSum Finset.univ fun s _ => ?_
      have hc1 : Continuous (fun ω : Ω => (ω s (y * s.1⁻¹) : ℝ)) :=
        continuous_subtype_val.comp ((continuous_apply (y * s.1⁻¹)).comp (continuous_apply s))
      have hc2 : Continuous (fun ω : Ω => (ω s y : ℝ)) :=
        continuous_subtype_val.comp ((continuous_apply y).comp (continuous_apply s))
      exact hc1.sub hc2
    have hKset_ne : Kset.Nonempty := by
      let g : Ω := fun s y =>
        ⟨f s y⁻¹, ⟨by linarith [(abs_le.mp (hM_bound s y⁻¹)).1],
          by linarith [(abs_le.mp (hM_bound s y⁻¹)).2]⟩⟩
      refine ⟨g, fun y => ?_⟩
      have h := hdrift y⁻¹
      have heq : (∑ s : S, ((g s (y * s.1⁻¹) : ℝ) - (g s y : ℝ))) =
          ∑ s : S, (f s (s.1 * y⁻¹) - f s y⁻¹) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [g, mul_inv_rev]
      rw [heq]
      exact le_of_lt h
    let K : Type := Kset
    let _ : Nonempty K := hKset_ne.to_subtype
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKset_closed.isCompact
    let _ : TopologicalSpace.MetrizableSpace K := TopologicalSpace.MetrizableSpace.subtype Kset
    let _ : MeasurableSpace K := borel K
    let _ : BorelSpace K := ⟨rfl⟩
    let act : MulAction Q K :=
      { smul := fun q ω =>
          ⟨fun s y => ω.1 s (q⁻¹ * y), fun y => by
            have h := ω.2 (q⁻¹ * y)
            simpa [mul_assoc] using h⟩
        one_smul := fun ω => by
          apply Subtype.ext
          funext s y
          change ω.1 s (1⁻¹ * y) = ω.1 s y
          rw [inv_one, one_mul]
        mul_smul := fun q1 q2 ω => by
          apply Subtype.ext
          funext s y
          change ω.1 s ((q1 * q2)⁻¹ * y) = ω.1 s (q2⁻¹ * (q1⁻¹ * y))
          rw [mul_inv_rev, mul_assoc] }
    let _ : MulAction Q K := act
    have hcoord_cont : ∀ (s : S) (y : Q), Continuous (fun ω : K => ω.1 s y) := fun s y =>
      (continuous_apply y).comp ((continuous_apply s).comp (continuous_subtype_val (p := (· ∈ Kset))))
    have _ : ContinuousConstSMul Q K := by
      refine ⟨fun q => ?_⟩
      refine Continuous.subtype_mk ?_ _
      exact continuous_pi fun s => continuous_pi fun y => hcoord_cont s (q⁻¹ * y)
    obtain ⟨ν, hν_inv⟩ := hFPP K
    let μ : Measure K := (ν : Measure K)
    let F : S → K → ℝ := fun s ω => (ω.1 s 1 : ℝ)
    have hF_cont : ∀ s : S, Continuous (F s) := fun s =>
      continuous_subtype_val.comp (hcoord_cont s 1)
    have hF_int : ∀ s : S, Integrable (F s) μ := fun s =>
      (hF_cont s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_shift_cont : ∀ s : S, Continuous (fun ω : K => (ω.1 s s.1⁻¹ : ℝ)) := fun s =>
      continuous_subtype_val.comp (hcoord_cont s s.1⁻¹)
    have hF_shift_int : ∀ s : S, Integrable (fun ω : K => (ω.1 s s.1⁻¹ : ℝ)) μ := fun s =>
      (hF_shift_cont s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hterm_zero : ∀ s : S, (∫ ω : K, ((ω.1 s s.1⁻¹ : ℝ) - (ω.1 s 1 : ℝ)) ∂μ) = 0 := by
      intro s
      have hmap : (∫ ω : K, (ω.1 s s.1⁻¹ : ℝ) ∂μ) = ∫ ω : K, (ω.1 s 1 : ℝ) ∂μ := by
        have hcomp : (fun ω : K => (ω.1 s s.1⁻¹ : ℝ)) = fun ω : K => F s (s.1 • ω) := by
          ext ω
          change (ω.1 s s.1⁻¹ : ℝ) = (ω.1 s (s.1⁻¹ * 1) : ℝ)
          rw [mul_one]
        rw [hcomp]
        have hmeas_smul : AEMeasurable (fun ω : K => s.1 • ω) μ :=
          (continuous_const_smul s.1).measurable.aemeasurable
        have hmeas_F : AEStronglyMeasurable (F s) (μ.map (fun ω : K => s.1 • ω)) :=
          (hF_cont s).aestronglyMeasurable
        have him := MeasureTheory.integral_map hmeas_smul hmeas_F
        rw [hν_inv s.1] at him
        exact him.symm
      rw [MeasureTheory.integral_sub (hF_shift_int s) (hF_int s), hmap, sub_self]
    have hsub_int : ∀ s : S, Integrable (fun ω : K => (ω.1 s s.1⁻¹ : ℝ) - (ω.1 s 1 : ℝ)) μ :=
      fun s => (hF_shift_int s).sub (hF_int s)
    have hsum_zero : (∫ ω : K, (∑ s : S, ((ω.1 s s.1⁻¹ : ℝ) - (ω.1 s 1 : ℝ))) ∂μ) = 0 := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun s _ => hsub_int s)]
      simp [hterm_zero]
    have hsum_ge : (∫ _ω : K, δ ∂μ) ≤ ∫ ω : K, (∑ s : S, ((ω.1 s s.1⁻¹ : ℝ) - (ω.1 s 1 : ℝ))) ∂μ := by
      refine MeasureTheory.integral_mono (integrable_const δ)
        (integrable_finsetSum Finset.univ (fun s _ => hsub_int s)) fun ω => ?_
      simpa using ω.2 1
    have hconst : (∫ _ω : K, δ ∂μ) = δ := by
      rw [MeasureTheory.integral_const]
      simp [μ]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨Finsupp.single 1 1, fun x => ?_, ?_, fun s hs => False.elim (Finset.notMem_empty s hs)⟩
    · simp only [Finsupp.single_apply]
      split_ifs <;> norm_num
    · simp
