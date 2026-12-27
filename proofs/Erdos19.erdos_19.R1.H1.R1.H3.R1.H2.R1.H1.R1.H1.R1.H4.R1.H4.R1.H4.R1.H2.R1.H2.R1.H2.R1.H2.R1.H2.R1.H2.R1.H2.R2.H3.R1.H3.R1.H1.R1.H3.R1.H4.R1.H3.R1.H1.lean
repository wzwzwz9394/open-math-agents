import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x52342071967196834743688a529986a78197455a897643120052130, (packedPaletteRows 3 0x5601124115108)) [(0x523490812a717569874a36285699a37481974568a47643120052130, (packedPaletteRows 2 0x2a8115220)), (0x523790a167848a379451366482997a84819547629a5643120052130, (packedPaletteRows 3 0x17002b2015208))] [share 0x4a103679291958375361a862548b7a658a9254676a23140402130 (packedPaletteRows 4 0xbd005d022e440f208), exclude, shareSome 0x5b80262341575146a6716a82a947873485b3ba874913220703510 (packedPaletteRows 3 0x4700268111204) [exclude, color 0x451530979a9b7a67686217386162a0896824a78210335352410, reject 1, exclude, exclude, exclude, exclude], exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4240 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4240] treeFor4240 (by decide +kernel)

private def treeFor4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa82590693578756246a461a28393145893417837a94482160013720, (packedPaletteRows 4 0xac022c8416408f104)) [(0x951a604378737651482982915a63a46873298a48a93651250023710, (packedPaletteRows 3 0x5680132009208)), (0x96483063487a75614927521983a3a1587a259887a96a51260023710, (packedPaletteRows 2 0x138009300))] [exclude, share 0x40953819a5676a5871a65a27b98747238462b3748123110402350 (packedPaletteRows 5 0x13c006c085e012a8217404), exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4256 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4256]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4256] treeFor4256 (by decide +kernel)

private def treeFor4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x35265a369154796849873786410249a18a5378498710273021560,
    color 0x9842a1707313948aa7638865245a9671589254674632140092130,
    color 0x3045938817a71465a265863127756a829758954aa614230203410,
    color 0x967410323587697a6958392541a598464a8254675802110172630,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x6457a3178a36789435476264084926a38921a8538510215021760,
    color 0x655824627931a437986731a50448317492aa47898a10258035210,
    color 0xa26840896975a16579a941235853816a692435768517240024710,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4356 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4356]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4356] treeFor4356 (by decide +kernel)

private def treeFor4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35908246763156374417a567049828a9847953a5893911221208560 (packedPaletteRows 4 0xac4056042b0081204)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4360 : Classical.choose (branch_form_goal 1 3 [84, 140, 4162, 4360]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 4162, 4360] treeFor4360 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 4162] [4240, 4256, 4356, 4360])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4240])).mp certifyMask4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4256])).mp certifyMask4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4356])).mp certifyMask4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 4162, 4360])).mp certifyMask4360 ht
