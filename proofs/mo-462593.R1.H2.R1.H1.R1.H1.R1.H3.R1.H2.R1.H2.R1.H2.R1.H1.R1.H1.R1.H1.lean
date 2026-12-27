import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private abbrev Walk (C : Type) := C × (ℕ → C)

private def translate {C : Type} [Mul C] (p : C) (w : Walk C) : Walk C :=
  (p * w.1, w.2)

private def advance {C : Type} [Mul C] (w : Walk C) : Walk C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private noncomputable def walkLaw {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Measure (Walk C) :=
  (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))

private instance {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    IsProbabilityMeasure (walkLaw μ) := by
  unfold walkLaw
  infer_instance

private def HaarPair {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) : Prop :=
  (μ : Measure C) ≪ m ∧ m ≪ (μ : Measure C)

private structure WalkLaws {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Prop where
  translateQMP : ∀ p : C, Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ)
  advanceQMP : Measure.QuasiMeasurePreserving advance (walkLaw μ) (walkLaw μ)
  advanceMap : (walkLaw μ).map advance =
    ((μ : Measure C).prod (walkLaw μ)).map (fun pw : C × Walk C => translate pw.1 pw.2)

private theorem splitIncrements {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    (Measure.infinitePi fun _ : ℕ => (μ : Measure C)).map
      (fun w : ℕ → C => (w 0, fun n => w (n + 1))) = walkLaw μ := by
  let P := Measure.infinitePi fun _ : ℕ => (μ : Measure C)
  let eval (n : ℕ) (w : ℕ → C) := w n
  let tail (w : ℕ → C) (n : ℕ) := w (n + 1)
  let M (n : ℕ) := MeasurableSpace.comap (eval n) (inferInstance : MeasurableSpace C)
  have hInd : iIndep M P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => (μ : Measure C))
      (X := fun _ x => x) (fun _ => measurable_id)).iIndep
  have hLe (n : ℕ) : M n ≤ (inferInstance : MeasurableSpace (ℕ → C)) :=
    (measurable_pi_apply n).comap_le
  have hDisjoint : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by simp
  have hind := indep_iSup_of_disjoint hLe hInd hDisjoint
  have htail : MeasurableSpace.comap tail inferInstance = ⨆ n ∈ Set.range Nat.succ, M n := by
    rw [MeasurableSpace.comap_process_pi]
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun i => iSup_le fun hi => ?_)
    · exact le_iSup_of_le (n + 1) (le_iSup_of_le ⟨n, rfl⟩ le_rfl)
    · obtain ⟨n, rfl⟩ := hi
      exact le_iSup (fun j => M (j + 1)) n
  have hIndFun : IndepFun (eval 0) tail P := by
    apply (IndepFun_iff_Indep _ _ _).mpr
    rw [htail]
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, M] using hind
  change P.map (fun w => (eval 0 w, tail w)) = walkLaw μ
  rw [hIndFun.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)).aemeasurable]
  have h0 : P.map (eval 0) = (μ : Measure C) := Measure.infinitePi_map_eval _ _
  have htailMap : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  rw [h0, htailMap]
  rfl

theorem path_laws {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [MeasurableSpace C] [BorelSpace C] [MeasurableMul₂ C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure] (hPair : HaarPair μ m) : WalkLaws μ := by
  let smulWalk (p : C × Walk C) := translate p.1 p.2
  have hSmulWalk : Measurable smulWalk :=
    (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hShift : Measurable (advance : Walk C → Walk C) :=
    (measurable_fst.mul ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (measurable_pi_lambda _ fun n => (measurable_pi_apply (n + 1)).comp measurable_snd)
  have hLeft (p : C) : Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ) := by
    have hp : Measurable (p * · : C → C) := measurable_const_mul p
    have hMap : ((μ : Measure C).map (p * ·)) ≪ (μ : Measure C) := by
      have h := hPair.1.map hp
      rw [map_mul_left_eq_self m p] at h
      exact h.trans hPair.2
    refine ⟨(hp.comp measurable_fst).prodMk measurable_snd, ?_⟩
    change ((μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))).map
      (Prod.map (p * ·) id) ≪ walkLaw μ
    rw [← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]
    exact hMap.prod (Measure.AbsolutelyContinuous.refl _)
  have hShiftMap : (walkLaw μ).map advance =
      ((μ : Measure C).prod (walkLaw μ)).map smulWalk := by
    let split (w : ℕ → C) : Walk C := (w 0, fun n => w (n + 1))
    have hSplit : Measurable split := (measurable_pi_apply 0).prodMk
      (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1))
    have hp : Measurable (Prod.map (id : C → C) split) := measurable_id.prodMap hSplit
    have hmapSplit : (walkLaw μ).map (Prod.map id split) =
        (μ : Measure C).prod (walkLaw μ) := by
      change ((μ : Measure C).prod
        (Measure.infinitePi fun _ : ℕ => (μ : Measure C))).map (Prod.map id split) =
        (μ : Measure C).prod (walkLaw μ)
      rw [← Measure.map_prod_map _ _ measurable_id hSplit, Measure.map_id]
      exact congrArg ((μ : Measure C).prod) (splitIncrements μ)
    rw [← hmapSplit, Measure.map_map hSmulWalk hp]
    rfl
  refine ⟨hLeft, ⟨hShift, ?_⟩, hShiftMap⟩
  rw [hShiftMap]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hSmulWalk hs, Measure.prod_apply (hSmulWalk hs)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro p
  change (walkLaw μ) (translate p ⁻¹' s) = 0
  rw [← Measure.map_apply (hLeft p).measurable hs]
  exact (hLeft p).absolutelyContinuous hz

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hPair
  obtain ⟨hLeft, hAdvance, hMap⟩ := path_laws μ m hPair
  constructor
  · exact hLeft
  · exact hAdvance
  · exact hMap
