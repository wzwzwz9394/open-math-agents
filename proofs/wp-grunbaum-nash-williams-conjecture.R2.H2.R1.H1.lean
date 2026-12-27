import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1

/-!
Proof of `OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1.H1` (`GNW.CMap._milestoneProp_2`).

We count the darts in `F` incident to a vertex `v` by partitioning the filtered finset
`F.filter (fun d => M.vert d = v)` into fibers of the split vertex map
`d ↦ (M.splitCorners cs).vert d`. Because `M.splitProj cs h ((M.splitCorners cs).vert d) = M.vert d`,
every dart in `F` with `M.vert d = v` maps into the fiber `M.splitProj cs h u = v`, and each
resulting fiber coincides with `F.filter (fun d => (M.splitCorners cs).vert d = u)`.
-/

namespace OMA.P_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H1

private theorem H1_proof : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1.H1 := by
  intro D _ M _ cs h F v
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun d => (M.splitCorners cs).vert d)
    (t := Finset.univ.filter (fun u => M.splitProj cs h u = v))]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_filter] at hu
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hdF, _⟩, hdu⟩
      exact ⟨hdF, hdu⟩
    · rintro ⟨hdF, hdu⟩
      refine ⟨⟨hdF, ?_⟩, hdu⟩
      rw [← M.splitProj_vert cs h d, hdu, hu.2]
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [M.splitProj_vert cs h d, hd.2]

end OMA.P_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1.H1 :=
  OMA.P_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H1.H1_proof
