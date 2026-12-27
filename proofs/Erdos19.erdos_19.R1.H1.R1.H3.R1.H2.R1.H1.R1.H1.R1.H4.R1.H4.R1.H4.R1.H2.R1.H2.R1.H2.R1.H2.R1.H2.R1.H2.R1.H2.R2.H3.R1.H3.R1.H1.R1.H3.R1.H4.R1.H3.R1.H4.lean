import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x580a6512762534978374a9073a54389a879342a1839941216601250 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6160 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 6160]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 6160] treeFor6160 (by decide +kernel)

private def treeFor6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6272 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 6272]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 6272] treeFor6272 (by decide +kernel)

private def treeFor6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6400 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 6400]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 6400] treeFor6400 (by decide +kernel)

private def treeFor6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5206a274869153a369416a4789243a9783947578135971220058160 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6656 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 6656]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 6656] treeFor6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4162] [6160, 6272, 6400, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 6160])).mp certifyMask6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 6272])).mp certifyMask6272 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 6400])).mp certifyMask6400 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 6656])).mp certifyMask6656 ht
