import OMAReductions.R_oeis_a159671_R1_H2_R1

-- Credit: @sturdy4days

/-!
The nonpositive radii in https://oeis.org/A159671.

This is the boundary case split off by https://lefttosolve.com/r/143889.
The observation that all nonpositive radii belong to landauRadii also
appears in root note #854905 on 2026-12-01 at 05:01 UTC
(https://lefttosolve.com/p/oeis-a159671). The strict inequality defining
an open ball matters at zero. The positive-radius case is separate.
-/

private lemma ball_subset_image (f : ℂ → ℂ) (r : ℝ) (hr : r ≤ 0) :
    Metric.ball (0 : ℂ) r ⊆ f '' Metric.ball 0 1 := by
  rw [Metric.ball_eq_empty.mpr hr]
  exact Set.empty_subset _

theorem OMA.solution : OMA.R_oeis_a159671_R1_H2_R1.H1 := by
  intro r hr _ f _ _
  exact ⟨0, ball_subset_image f r hr⟩
