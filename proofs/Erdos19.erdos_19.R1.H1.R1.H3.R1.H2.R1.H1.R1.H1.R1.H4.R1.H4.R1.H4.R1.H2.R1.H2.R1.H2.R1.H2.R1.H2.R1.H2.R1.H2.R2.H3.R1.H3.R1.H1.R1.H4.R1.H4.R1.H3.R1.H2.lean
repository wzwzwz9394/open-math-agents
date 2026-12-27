import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa5771592415368443628a603563a873984a742968a7861021072450, (packedPaletteRows 4 0x2c084e01168113202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4384 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4384]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4384] treeFor4384 (by decide +kernel)

private def treeFor4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x403a91285a6714575268a283749569a868954a43765891230703120 (packedPaletteRows 2 0xf800d804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4610 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4610]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4610] treeFor4610 (by decide +kernel)

private def treeFor4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x80731239a5718a6924a33598761a654364575a68274742410105230 (packedPaletteRows 1 0xd408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4612 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4612]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4612] treeFor4612 (by decide +kernel)

private def treeFor4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2038518a96771426739886457a154675a9644963582a41320205310 (packedPaletteRows 1 0x13402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4616 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4616]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4616] treeFor4616 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4288] [4384, 4610, 4612, 4616])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4384])).mp certifyMask4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4610])).mp certifyMask4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4612])).mp certifyMask4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4616])).mp certifyMask4616 ht
