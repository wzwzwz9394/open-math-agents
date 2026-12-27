import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Remove one endpoint of every induced edge, leaving an independent set. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G U S p hDis hS hAlpha hOpt
  have member (e : Sym2 U) : ∃ x : U, x ∈ e := by
    induction e using Sym2.ind with
    | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  choose endpoint hEndpoint using member
  let F := (G.induce U).edgeSet
  let removed : Set V := (fun e => (endpoint e).val) '' F
  have hSub : removed ⊆ U := by
    rintro _ ⟨e, _, rfl⟩
    exact (endpoint e).property
  have hIndependent : G.IsIndepSet (U \ removed) := by
    intro x hx y hy _ hxy
    let x' : U := ⟨x, hx.1⟩
    let y' : U := ⟨y, hy.1⟩
    have he : s(x', y') ∈ F := ((G.induce U).mem_edgeSet).mpr hxy
    rcases Sym2.mem_iff.mp (hEndpoint s(x', y')) with heq | heq
    · exact hx.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
    · exact hy.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
  have hRemoved : removed.ncard ≤ F.ncard := Set.ncard_image_le
  have hAlphaI := hAlpha _ hIndependent
  have hOptI := hOpt _ S hIndependent hS (hDis.mono_left sdiff_subset)
  have hSplit := Set.ncard_sdiff_add_ncard_of_subset hSub
  dsimp only [F] at hRemoved
  constructor <;> omega
