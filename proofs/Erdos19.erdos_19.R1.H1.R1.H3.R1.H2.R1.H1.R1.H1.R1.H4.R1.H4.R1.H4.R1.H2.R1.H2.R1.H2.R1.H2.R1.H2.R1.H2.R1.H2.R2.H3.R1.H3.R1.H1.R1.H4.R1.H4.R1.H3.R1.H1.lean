import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x78169493258572a24a5996a1248527844a657334765a81310061320, (packedPaletteRows 4 0x7c0845011a440d208)) [(0x98a276538252184671a9719624854a9645698334675a41310075320, (packedPaletteRows 3 0x45020a4405208)), (0x49aa6389825217476259897124a254796538a443765511310068320, (packedPaletteRows 2 0x268095208))] [exclude, exclude, color 0x78469232715a98a176536084495a2685a79346755a21031043720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4354 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4354]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4354] treeFor4354 (by decide +kernel)

private def treeFor4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x172693a1432a84935a8987936a4a685364579174825452510071230 (packedPaletteRows 4 0x1c083d021a440d202)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4356 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4356]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4356] treeFor4356 (by decide +kernel)

private def treeFor4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x871962384519a4762397579a481456a36754482a9562a1320068310, (packedPaletteRows 4 0x5c0846011e8053204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4360 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4360]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4360] treeFor4360 (by decide +kernel)

private def treeFor4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x5813679850408349287a27363a526796a53346756710241415820,
    color 0x15276319638794394a2318458459a5a0748627596427016051230,
    color 0x67238a2496a8938176396a854563758492359a474510521012360,
    color 0x289a62950847683473a745a6375784056514a6929710321512830,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x28a39425a4a3185976345971478a96574816594a9713620012630,
    color 0x3234556878308a4724790551a29065283296a3587816471016340,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4368 : Classical.choose (branch_form_goal 1 3 [84, 140, 4288, 4368]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4288, 4368] treeFor4368 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4288] [4354, 4356, 4360, 4368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4354])).mp certifyMask4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4356])).mp certifyMask4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4360])).mp certifyMask4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4288, 4368])).mp certifyMask4368 ht
