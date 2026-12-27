import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped Function

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro d ρ hρ
  obtain ⟨t, htCover⟩ := (isCompact_closedBall (0 : Space d) (1 / 2)).elim_finite_subcover
    (fun x : Space d => ball x ρ) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hρ⟩)
  let c : Fin t.card → Space d := fun i => (t.equivFin.symm i).val
  let B : Set (Space d) := ball 0 (1 / 2)
  let S : Fin t.card → Set (Space d) := fun i => B ∩ ball (c i) ρ
  have hSm : ∀ i, MeasurableSet (S i) := fun _ =>
    isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
  refine ⟨t.card, disjointed S, ?_, disjoint_disjointed S, ?_, ?_⟩
  · intro i
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (hSm i).diff (Finset.measurableSet_biUnion _ fun j _ => hSm j)
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    have hc := htCover (ball_subset_closedBall hx)
    obtain ⟨y, hy⟩ := mem_iUnion.mp hc
    obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
    let j := t.equivFin ⟨y, hyt⟩
    refine mem_iUnion.mpr ⟨j, hx, ?_⟩
    simpa [c, j] using hxy
  · intro i
    exact ⟨c i, (disjointed_subset S i).trans inter_subset_right⟩
