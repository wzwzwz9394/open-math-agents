import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x248501279a31359687183679a458a497597a8462478643120052130 (packedPaletteRows 2 0x2b1015408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4624 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4624]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4624] treeFor4624 (by decide +kernel)

private def treeFor4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x304681a3489571456892a93721657968625a47687a5751230203410 (packedPaletteRows 2 0x270213480)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4640 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4640]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4640] treeFor4640 (by decide +kernel)

private def treeFor4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x34610298815a93773649897563a527a49784155a742642160052130 (packedPaletteRows 2 0x2b0089410)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4736 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4736]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4736] treeFor4736 (by decide +kernel)

private def treeFor4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52821907319a78445a7673462a8965438a146978a95643120052130 (packedPaletteRows 1 0xb804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4864 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4864]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4864] treeFor4864 (by decide +kernel)

private def treeFor6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x577905823416398a59643a6a2349883a174567a1987421220071530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6148 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 6148]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 6148] treeFor6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4162] [4624, 4640, 4736, 4864, 6148])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4624])).mp certifyMask4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4640])).mp certifyMask4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4736])).mp certifyMask4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4864])).mp certifyMask4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 6148])).mp certifyMask6148 ht
