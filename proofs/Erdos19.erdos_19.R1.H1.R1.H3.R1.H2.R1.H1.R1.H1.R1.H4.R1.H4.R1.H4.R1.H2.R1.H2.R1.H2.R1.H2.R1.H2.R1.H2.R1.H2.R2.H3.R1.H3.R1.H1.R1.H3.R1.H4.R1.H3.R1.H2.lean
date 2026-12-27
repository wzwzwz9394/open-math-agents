import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x536729140186879638a134348a9953a44a95762a896642120052130, (packedPaletteRows 6 0x1f4015804aa103ca01e440f208)) [(0x5217368208799687a491a32a54693645874a1554968643120052130, (packedPaletteRows 3 0x3c881e4115204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4368 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4368]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4368] treeFor4368 (by decide +kernel)

private def treeFor4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x839942830a27715465a963a891754168a5627476a45461230053210, (packedPaletteRows 5 0x118808c023ca0264113204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4384 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4384]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4384] treeFor4384 (by decide +kernel)

private def treeFor4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x306871465a7359a386a79442358918592478a524567a42110102630, (packedPaletteRows 0 0x0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4612 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4612]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4612] treeFor4612 (by decide +kernel)

private def treeFor4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x308159a36a4557a694178372341899738629455827a942110602530 (packedPaletteRows 3 0x56201f0215500)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4616 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4616]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4616] treeFor4616 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4162] [4368, 4384, 4612, 4616])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4368])).mp certifyMask4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4384])).mp certifyMask4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4612])).mp certifyMask4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4616])).mp certifyMask4616 ht
