import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x70821a365491287965279a82127a966497538534697564310104320 (packedPaletteRows 1 0x15900)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4624 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4624]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4624] treeFor4624 (by decide +kernel)

private def treeFor4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x271a5728854489334636920a58469a4965a79a76354a51021012780 (packedPaletteRows 2 0xf020d404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4640 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4640]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4640] treeFor4640 (by decide +kernel)

private def treeFor4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x70321298a8a35869373496a51975866a48721576498564210104230 (packedPaletteRows 2 0x1f0215804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4864 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4864]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4864] treeFor4864 (by decide +kernel)

private def treeFor6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x47820924396513893a78a489351365a457646a15492581720012730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6148 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 6148]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 6148] treeFor6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4288] [4624, 4640, 4864, 6148])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4624])).mp certifyMask4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4640])).mp certifyMask4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4864])).mp certifyMask4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 6148])).mp certifyMask6148 ht
