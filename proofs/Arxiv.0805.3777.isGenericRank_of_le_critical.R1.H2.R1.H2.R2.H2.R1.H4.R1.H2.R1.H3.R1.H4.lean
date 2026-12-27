import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

open private Good Mask sideMask bitMask bitFlag checkTile getCol
  from OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1

namespace OMA.HalfTangentWitness

open Certificate

private def fnode1 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x3040203010403, 0x1000101030000, 0x4000200010003, 0x1030103040003, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x3010300000000020301, 0x3000200000000010100,
  0x4010300000001010101, 0x400000004030400, 0x3030100000003000100, 0x3040000000003030400, 0x3000400000003040304,
  0x20000000003030301, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode1 : Array ℕ := Array.mk [
  584, 585, 586, 594, 595, 596, 604, 605, 606, 614, 615, 616,
  624, 625, 626, 634, 635, 636, 644, 645, 646, 654, 655, 656,
  257, 258, 259, 267, 268, 269, 277, 278, 279, 287, 288, 289
]

private def wnode1 : Array ℕ := Array.mk [
  0x10205904b90b88c9020486cb813,
  0x48400002880000a2000018200,
  0x91384c68c44b65205a7048518d0,
  0xe085b72169080b91885005b70c,
  0x1212882614227229186490cb21a,
  0x50870a2c26817080d190a71c299,
  0x7180a252289a8cc65a6d490809b,
  0x88a4cb86470c2602d02234a189b,
  0x2d880b4628888e061309090965b,
  0x88209285285a013252014881923,
  0x1207082618427228c26490cb21a,
  0x9040499100116922806d02506a4,
  0xcb4842a34534e070c61c8530d0,
  0xd889049a84c2dc6d929206100c,
  0x92189265229231a4042642c211b,
  0x960c6d82808889200582036d9,
  0x496e090c48b44b308524082813,
  0x9234890144506d470c52309310c,
  0x8e304022221a0e242391871325b,
  0x925186d34818915198db10c221,
  0x89a25b4cc6db8418cb90b608252,
  0x8db8d3410913210463099124882,
  0x1234c82618427228c26490dc41a,
  0x84141c1096229046e28510922dc,
  0x61a1094623218e365b91085491c,
  0x30289a0d03142130143016104e0,
  0x84341309884181a06084441c088,
  0x4a48c94484836022220590d02c4,
  0x8cb8d469391132366352232485a,
  0x2848532216112a17082c1848260,
  0x10a12280c32244025b6a20d4892,
  0xe28a320a3124e44148da25048c,
  0x8c88ca89301b6a37212923016e1,
  0x6cc1198d42e0052253062888723,
  0x2e172230984990884480a6d36d2,
  0x9186e350a4d00c96e30d1450294
]

private def testnode1 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x0 0x3fc00000000000000 0x1e000000 : Mask 90) fnode1 snode1) wnode1 s k

private instance (s k : ℕ) : Decidable (testnode1 s k) := by
  unfold testnode1
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode1_0 : testnode1 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode1_16 : testnode1 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode1_32 : testnode1 32 4 := by
  decide +kernel

private theorem node1 : Good 4 3 3 (bitMask 0x0 0x3fc00000000000000 0x1e000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode1 snode1 wnode1 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode1 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode1_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode1_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode1_32⟩

private def fnode2 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x4030303020000000000, 0x2040104010100000000, 0x1030403010000000000, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x3030203010102, 0x4020402020000, 0x4000002040103, 0x1000102000000, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x2010000000002000103, 0x20400000003040100, 0x4000000000000010002, 0x4030100000003030300,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode2 : Array ℕ := Array.mk [
  110, 111, 112, 113, 120, 121, 122, 123, 130, 131, 132, 133,
  664, 665, 666, 674, 675, 676, 684, 685, 686, 694, 695, 696,
  257, 258, 259, 267, 268, 269, 277, 278, 279, 287, 288, 289
]

private def wnode2 : Array ℕ := Array.mk [
  0x89c00b4027246500016104892d4,
  0x41381860150824809185012041a,
  0x86468c25c4016104820024e0891,
  0x4c305a05a05090c42049220380b,
  0x80a8c88046600117113086c9403,
  0xc40420048110819182c0218498,
  0x8c990a8e07004d40e24c164c002,
  0xc4808016e40406c41100896cb,
  0x48365b00085464a2e30e06db8d4,
  0x6090908028d02612c07006dc624,
  0x4a009b2e18e04486c22d901a420,
  0x320005c6098c101b8528cc29b,
  0x261324204102119124200884514,
  0xe14822034492c13004c82e20a1,
  0x71c2d140b2082216088188d3624,
  0x811031126146000990833090d8,
  0x12450125864b600208462089863,
  0x3039210884438d97144d492225a,
  0x51b4995106d36ca00c7038cc8cb,
  0x28282305a6cc21a45308281c4c9,
  0x25b6244006a20d2248482449111,
  0x8c990a8e0261254013899653682,
  0x68449308890c2646048dc31c8e3,
  0x922837105246804e48cb2e28c2,
  0x80a8c88046600117113086c9402,
  0x8c990a8034490924c14608e1884,
  0xc404208a0218c428b414483684,
  0x49a4db4e008980c70a6994838a1,
  0xc40420e14540034a09010e40d2,
  0x49a4db45a0506c92218c2203814,
  0x124501201043283888890640861,
  0x48921b80b52180b2d190822408a,
  0x81048872280c10868c51b6194c0,
  0x8dc6ca08b0614d00648d410449b,
  0x86204a2008528530918d8119921,
  0x2db85248a31311b0ca4a4892054
]

private def testnode2 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x3800 0x3c0000000000000000 0x1e000000 : Mask 90) fnode2 snode2) wnode2 s k

private instance (s k : ℕ) : Decidable (testnode2 s k) := by
  unfold testnode2
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode2_0 : testnode2 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode2_16 : testnode2 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode2_32 : testnode2 32 4 := by
  decide +kernel

private theorem node2 : Good 4 3 3 (bitMask 0x3800 0x3c0000000000000000 0x1e000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode2 snode2 wnode2 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode2 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode2_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode2_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode2_32⟩

private theorem node3 : Good 4 3 6 (bitMask 0x3800 0x3ffc00000000000000 0x1e000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 3) (d := 3) (bitMask 0x1e000000 0x3800 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3c0000000000003800) ?_ ?_
  · rw [show sideMask (bitMask 0x1e000000 0x3800 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3c0000000000003800) false = bitMask 0x1e000000 0x0 0x3fc00000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node1)
  · rw [show sideMask (bitMask 0x1e000000 0x3800 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3c0000000000003800) true = bitMask 0x1e000000 0x3800 0x3c0000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node2)

private def fnode4 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x40402010200000000,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x403040101000204,
  0x10401040102, 0x1020403040103, 0x40201030000, 0x2020003020101, 0x100010201010402,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x4010000000004000002, 0x4000000000004040402,
  0x2020000000002010102, 0x2010000000002010203, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode4 : Array ℕ := Array.mk [
  140, 141, 142, 143, 584, 585, 586, 587, 594, 595, 596, 597,
  604, 605, 606, 607, 614, 615, 616, 617, 298, 299, 308, 309,
  318, 319, 328, 329, 338, 339, 348, 349
]

private def wnode4 : Array ℕ := Array.mk [
  0x210618608820210618084041,
  0x2106186088204a4249608820,
  0x2e14e48e12100db6ca05c649,
  0x44a8dc2126d48526e22c3090,
  0x7196886832600c02d86630a4,
  0x6a00d282122420a6cc850509,
  0x6d304b5042cc6e369091c413,
  0x22426380405b61170291b48b,
  0x20864a492683104823861110,
  0xd290001961c043620100489,
  0x4d326364a05b66021b899242,
  0x52184b8612812c264c72080a,
  0x2c46c18d169220b40272190c,
  0x2d46428e46d120b89170a113,
  0x51125321a8e4121898814490,
  0x84341870b91a2940e3823681,
  0x642592e131904309c664251,
  0x64a8095010d28632a44430c9,
  0xc851a72222085224320b4cb,
  0x64341890b91a0940e3223681,
  0x21952260990a7184022c8804,
  0x92184b8612810c264c92080a,
  0x8600dc8618896d931971910c,
  0x2d92d46093024d341971a4c1,
  0x52350a910081043294718822,
  0x4418a16406c42cc65a61910a,
  0x6622d281b49992328369a4c0,
  0x30b6d830c80320b65c8e001c,
  0x5a65b70351a8a049030b224,
  0x85c7026e05220c260a28c881,
  0x7084912584e46484d43026e1,
  0x88a7126d269951249c4438a4
]

private def testnode4 (s k : ℕ) : Prop :=
  checkTile 5 8 32 (getCol (a := 4) (b := 4) (c := 2)
    (bitMask 0x4000 0x3c00000000000000 0x7e0000000 : Mask 90) fnode4 snode4) wnode4 s k

private instance (s k : ℕ) : Decidable (testnode4 s k) := by
  unfold testnode4
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode4_0 : testnode4 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode4_16 : testnode4 16 16 := by
  decide +kernel

private theorem node4 : Good 4 4 2 (bitMask 0x4000 0x3c00000000000000 0x7e0000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode4 snode4 wnode4 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 32 ∧ testnode4 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode4_0⟩
  exact ⟨16, 16, by omega, by omega, by decide, testnode4_16⟩

private def fnode5 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x2010104020102030000, 0x2000003010400030000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x40301040302,
  0x202000200, 0x3020200, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x3000202000000000303, 0x4020200000000000103, 0x30204000000000204,
  0x3000301000000000403, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode5 : Array ℕ := Array.mk [
  150, 151, 160, 161, 622, 623, 624, 625, 632, 633, 634, 635,
  642, 643, 644, 645, 652, 653, 654, 655, 296, 297, 298, 299,
  306, 307, 308, 309, 316, 317, 318, 319
]

private def wnode5 : Array ℕ := Array.mk [
  0x29152264b64b89c70b462462,
  0x90c6d349a49a8a471b452452,
  0x600980d00d02504a06c86c8,
  0x218408620620098108060060,
  0x9182188108108800980d0440,
  0x320848320320848320320848,
  0x6584407007002886c8810810,
  0x8802509189188e02c0880880,
  0x28021281b81b8930820c3910,
  0x85085331a31a86231368485a,
  0x49045c711711281061819819,
  0xc48902d82d851170c461461,
  0x89091325a25a70c6dc491088,
  0x3102ca8a38a368990985b264,
  0x61861141c41c5232e2482482,
  0x1922080880828271a453453,
  0x30846370a70a00c04c1210c0,
  0x80069a4d34d391168148b4c4,
  0x498801204204903722412412,
  0x4218c028028061a2da893893,
  0x8e110b0620624a22898e48e4,
  0x49491225b25b4648922db2db,
  0x24402200b00b2e401201b01b,
  0x88b61441941942305c111111,
  0x880700444444408810513513,
  0x600980c80c82504a004b04b,
  0x981080200204a09184c34c3,
  0x2885104584585108e0059059,
  0x30020010004d969484a,
  0x18010008000841304682,
  0xc00800400005096648d2,
  0x6004002000006e248b25c
]

private def testnode5 (s k : ℕ) : Prop :=
  checkTile 5 8 32 (getCol (a := 2) (b := 4) (c := 4)
    (bitMask 0x18000 0x3c000000000000000 0xe0000000 : Mask 90) fnode5 snode5) wnode5 s k

private instance (s k : ℕ) : Decidable (testnode5 s k) := by
  unfold testnode5
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode5_0 : testnode5 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode5_16 : testnode5 16 16 := by
  decide +kernel

private theorem node5 : Good 2 4 4 (bitMask 0x18000 0x3c000000000000000 0xe0000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode5 snode5 wnode5 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 32 ∧ testnode5 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode5_0⟩
  exact ⟨16, 16, by omega, by omega, by decide, testnode5_16⟩

private def fnode6 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x3030206040204050000, 0x3020606050002000000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x20604020200, 0x401020503, 0x20104040605,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x2030406000000000402, 0x6010405000000000105, 0x6040400000000000504, 0x2040005000000000505,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode6 : Array ℕ := Array.mk [
  150, 151, 160, 161, 662, 663, 664, 665, 672, 673, 674, 675,
  682, 683, 684, 685, 692, 693, 694, 695, 326, 327, 328, 329,
  336, 337, 338, 339, 346, 347, 348, 349
]

private def wnode6 : Array ℕ := Array.mk [
  0x4f635bb09ca4a4ad215b52de,
  0x3101c00e023aa1c5455e3ab,
  0x30b8a5cf475a485246b42d81,
  0x884442743b85652b099ad4f6,
  0x3708f1c886d4b75d6448a342,
  0xc986a224e923506216b6dc9d,
  0x3105600e104aa1c1a55e371,
  0x8ae401670ae5d9665e2dd81b,
  0x9a6883659c24335b56cca4a9,
  0x4f2af175dbaecccb1242b105,
  0xc961a3369d64821d6c61ece3,
  0x28a0c998db4eb54722763625,
  0x659ceb9a6d96cca06433519b,
  0xb03203305886b1a068da1c11,
  0x369d32c9680a61e169821cd0,
  0x61168e6687b2640085283686,
  0x1c9130234a2c54c213ab194,
  0x98070ad1e6abcc851d78cd2c,
  0x9a671d659455335380ccac40,
  0xd2c4689aa2ae0824d5412453,
  0x1500902a0348f5b1d70ad23,
  0x1c00202302dc547863ab98c,
  0x362851c9d72e280a5dd4038c,
  0x65912c9a6ad3cca2c43353a0,
  0x89162059381844c8724a378d,
  0x88e48d716b72c6b6142f582b,
  0xcc921d685c229746c5560902,
  0x470a2e2f141152892c45b6d3,
  0x12a4282a9dabb05ae6a12a69,
  0xa61d9940128988043565eae1,
  0x18d611aeb4a00ac4812b6ca2,
  0x8d20c8496caab1b4da03b2e
]

private def testnode6 (s k : ℕ) : Prop :=
  checkTile 7 8 32 (getCol (a := 2) (b := 4) (c := 4)
    (bitMask 0x18000 0x3c0000000000000000 0x700000000 : Mask 90) fnode6 snode6) wnode6 s k

private instance (s k : ℕ) : Decidable (testnode6 s k) := by
  unfold testnode6
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode6_0 : testnode6 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode6_16 : testnode6 16 16 := by
  decide +kernel

private theorem node6 : Good 2 4 4 (bitMask 0x18000 0x3c0000000000000000 0x700000000 : Mask 90) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine leaf _ fnode6 snode6 wnode6 7 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 32 ∧ testnode6 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode6_0⟩
  exact ⟨16, 16, by omega, by omega, by decide, testnode6_16⟩

private theorem node7 : Good 4 4 4 (bitMask 0x18000 0x3fc000000000000000 0x7e0000000 : Mask 90) := by
  refine split (a := 2) (d := 2) (bitMask 0x18000 0x3fc000000000000000 0x7e0000000 : Mask 90) (bitFlag 0x3c0000000700000000) ?_ ?_
  · rw [show sideMask (bitMask 0x18000 0x3fc000000000000000 0x7e0000000 : Mask 90) (bitFlag 0x3c0000000700000000) false = bitMask 0x18000 0x3c000000000000000 0xe0000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node5
  · rw [show sideMask (bitMask 0x18000 0x3fc000000000000000 0x7e0000000 : Mask 90) (bitFlag 0x3c0000000700000000) true = bitMask 0x18000 0x3c0000000000000000 0x700000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node6

private theorem node8 : Good 4 4 6 (bitMask 0x1c000 0x3ffc00000000000000 0x7e0000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 2) (d := 4) (bitMask 0x7e0000000 0x1c000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3fc000000000018000) ?_ ?_
  · rw [show sideMask (bitMask 0x7e0000000 0x1c000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3fc000000000018000) false = bitMask 0x7e0000000 0x4000 0x3c00000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node4)
  · rw [show sideMask (bitMask 0x7e0000000 0x1c000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3fc000000000018000) true = bitMask 0x7e0000000 0x18000 0x3fc000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node7)

private theorem node9 : Good 4 7 6 (bitMask 0x1f800 0x3ffc00000000000000 0x7fe000000 : Mask 90) := by
  apply unrotate
  refine split (a := 3) (d := 4) (bitMask 0x3ffc00000000000000 0x7fe000000 0x1f800 : Mask 90) (bitFlag 0x7e001c000) ?_ ?_
  · rw [show sideMask (bitMask 0x3ffc00000000000000 0x7fe000000 0x1f800 : Mask 90) (bitFlag 0x7e001c000) false = bitMask 0x3ffc00000000000000 0x1e000000 0x3800 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node3))
  · rw [show sideMask (bitMask 0x3ffc00000000000000 0x7fe000000 0x1f800 : Mask 90) (bitFlag 0x7e001c000) true = bitMask 0x3ffc00000000000000 0x7e0000000 0x1c000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node8))

private def fnode10 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x2020202000302, 0x4020203000002, 0x10404010402, 0x2030204000302, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x3040400000002030004, 0x3030400000000000304, 0x3000100000002030302, 0x3030000000003040301, 0x2000200000002040404,
  0x1040400000001010002, 0x3010200000003020103, 0x4040100000000040303, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode10 : Array ℕ := Array.mk [
  704, 705, 706, 714, 715, 716, 724, 725, 726, 734, 735, 736,
  744, 745, 746, 754, 755, 756, 764, 765, 766, 774, 775, 776,
  257, 258, 259, 267, 268, 269, 277, 278, 279, 287, 288, 289
]

private def wnode10 : Array ℕ := Array.mk [
  0x89c7192cb2e24146ca40491b710,
  0x8820440440c28842d030a810300,
  0x70c2210a470b85465a2d124c060,
  0x4141122a08c460828225c619104,
  0x65484a81010081c4202e080a818,
  0xc2e16d0301813260302713098,
  0x11161a01b2ca92485920204c520,
  0x8d34548838d24d071a101841259,
  0x8894600cc8894e06a30e1612519,
  0x2530d385164400490410c24a0cc,
  0x91b8e151c6524812db5099022da,
  0xe369b4014ca65471188a60b259,
  0x1236c96d40600d440c20808c6da,
  0x8c12e430a69a6e001c0a380009c,
  0x8639132e204124b08029b519921,
  0x11c0cc9012138dc64c011118612,
  0x8c98818d869061885a68a8e4863,
  0x8040531206482e40c9211300489,
  0x8442112e108b60b4840098224e4,
  0x61108b0c26da45490391365421b,
  0x51c4e269865b2c86a351a4a4924,
  0x44a0916906c16a250a2084da210,
  0x45c68380932285200a80350109c,
  0x8e264104840c0e351c4818db421,
  0x10950a8e010080945c2e1603018,
  0xd16cb658402012812092220100,
  0x80a21a6c945125928a720093842,
  0x4182dc51b7109236246c0042499,
  0x5208da4932cb6c4108409663260,
  0x80850b4c971a899298650094649,
  0x4806986482c3223494822411050,
  0x186c228c0197104530da109624,
  0x90084a89070081984a2e480b018,
  0x2004025a89c4c83048210a0703,
  0x136928e184829862384b061620,
  0x9092c00634a34116088db8cc293
]

private def testnode10 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x0 0x3fc00000000000000000 0x1e000000 : Mask 90) fnode10 snode10) wnode10 s k

private instance (s k : ℕ) : Decidable (testnode10 s k) := by
  unfold testnode10
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode10_0 : testnode10 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode10_16 : testnode10 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode10_32 : testnode10 32 4 := by
  decide +kernel

private theorem node10 : Good 4 3 3 (bitMask 0x0 0x3fc00000000000000000 0x1e000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode10 snode10 wnode10 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode10 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode10_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode10_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode10_32⟩

private def fnode11 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x40301010300000000, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x4020404020401, 0x2030203040101, 0x2000103030100, 0x1040101040304, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x10000000003030202, 0x20300000003000001,
  0x100000000010001, 0x30300000001010303, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode11 : Array ℕ := Array.mk [
  153, 154, 155, 156, 706, 707, 708, 715, 716, 717, 724, 725,
  726, 733, 734, 735, 232, 233, 241, 242, 250, 251, 259, 260
]

private def wnode11 : Array ℕ := Array.mk [
  0x6834592990a488c4cc,
  0x8a00dc1104446c1860,
  0x81061c0936024a14da,
  0x6d3809303061824842,
  0x64310a260518093710,
  0x21a81c8d330c319882,
  0x8428c089b2c26088e2,
  0x2246ca0004a0003018,
  0x64861c8812536016c4,
  0x9230e364060a302320,
  0x4d205a10a88988b254,
  0x82304b82208470264b,
  0x104902592c0209724,
  0x289093118701442248,
  0x89c90b2c18e110a0a4,
  0x10b29389368a7228c2,
  0x31a4c96d281061c88b,
  0x2dc4614da0c4044083,
  0x4899110490d4264924,
  0x5145228a24924a38e3,
  0x7222dc88b4088214da,
  0x8d46496d28d464c693,
  0x9106a02816cc4404cc,
  0x31b4500cc8ca020499
]

private def testnode11 (s k : ℕ) : Prop :=
  checkTile 5 8 24 (getCol (a := 4) (b := 3) (c := 2)
    (bitMask 0x20000 0x3c0000000000000000000 0x1e000000 : Mask 90) fnode11 snode11) wnode11 s k

private instance (s k : ℕ) : Decidable (testnode11 s k) := by
  unfold testnode11
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode11_0 : testnode11 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode11_16 : testnode11 16 8 := by
  decide +kernel

private theorem node11 : Good 4 3 2 (bitMask 0x20000 0x3c0000000000000000000 0x1e000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode11 snode11 wnode11 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 24 ∧ testnode11 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode11_0⟩
  exact ⟨16, 8, by omega, by omega, by decide, testnode11_16⟩

private def fnode12 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x2000100030402, 0x4020002020403, 0x3040402000403, 0x3000102040002, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x3010200000001020400, 0x2040300000000020002, 0x3000400000000010404,
  0x3020000000001020402, 0x40200000003040001, 0x200000003030303, 0x2010100000001000103, 0x4010400000001030204
]

private def snode12 : Array ℕ := Array.mk [
  824, 825, 826, 834, 835, 836, 844, 845, 846, 854, 855, 856,
  864, 865, 866, 874, 875, 876, 884, 885, 886, 894, 895, 896,
  257, 258, 259, 267, 268, 269, 277, 278, 279, 287, 288, 289
]

private def wnode12 : Array ℕ := Array.mk [
  0x8435108d040b5104190190c490c,
  0x51b01c0ca2989216d22884890e0,
  0x1220604cb4cc4ca89b902122118,
  0x2006d09117036230006d971249b,
  0x8c880b0545086da2cc510900058,
  0x6522ca24c49288084c051410280,
  0x60966086180230b84228430940a,
  0x8cc4cb0545086da31a51090a858,
  0x4002110c04582508608e4461488,
  0x44251c2096a232385264221a050,
  0x46000000000000a0000019000,
  0x2193001024080204590010e2800,
  0x198ca0898a44d3010708851709,
  0x2a44e2119660493894658262910,
  0x2c911021011a0d8821508601440,
  0x8a14d90400638606d411c8c385a,
  0x244000000000004b000024400,
  0x7196d366252168251264490a318,
  0x4892c964b6e002449125b7244dc,
  0x12c000000000004b00001b800,
  0x48b7000dc91001b84b002452200,
  0x64b9032d1294113489208059614,
  0x4892e444b48a46444b6e370964b,
  0x2916c141c52051831289a4ca241,
  0x85804c822923521313892711408,
  0x84991a49961428b70c44881b018,
  0x30340c8942532da90a91b2a3310,
  0x4c4d084240430160188950c261,
  0x60c88126148908b8dc05c309654,
  0x91141b89171489b8482592e0691,
  0x86421351071221808880305b703,
  0x8192036d329b05c4210e26a02ca,
  0xd89084c181a68382245b2a32d3,
  0x2590400c16882538da0e14a3260,
  0xa28136042e121a090613898280,
  0x64385a51a80429980244b913418
]

private def testnode12 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x0 0x3fc00000000000000000000 0x1e000000 : Mask 90) fnode12 snode12) wnode12 s k

private instance (s k : ℕ) : Decidable (testnode12 s k) := by
  unfold testnode12
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode12_0 : testnode12 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode12_16 : testnode12 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode12_32 : testnode12 32 4 := by
  decide +kernel

private theorem node12 : Good 4 3 3 (bitMask 0x0 0x3fc00000000000000000000 0x1e000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode12 snode12 wnode12 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode12 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode12_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode12_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode12_32⟩

private theorem node13 : Good 4 3 5 (bitMask 0x20000 0x3ffc0000000000000000000 0x1e000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 2) (d := 3) (bitMask 0x1e000000 0x20000 0x3ffc0000000000000000000 : Mask 90) (bitFlag 0x3fc00000000000000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x1e000000 0x20000 0x3ffc0000000000000000000 : Mask 90) (bitFlag 0x3fc00000000000000000000) false = bitMask 0x1e000000 0x20000 0x3c0000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node11)
  · rw [show sideMask (bitMask 0x1e000000 0x20000 0x3ffc0000000000000000000 : Mask 90) (bitFlag 0x3fc00000000000000000000) true = bitMask 0x1e000000 0x0 0x3fc00000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node12)

private theorem node14 : Good 4 3 8 (bitMask 0x20000 0x3ffffc00000000000000000 0x1e000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 3) (d := 5) (bitMask 0x1e000000 0x20000 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ffc0000000000000020000) ?_ ?_
  · rw [show sideMask (bitMask 0x1e000000 0x20000 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ffc0000000000000020000) false = bitMask 0x1e000000 0x0 0x3fc00000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node10)
  · rw [show sideMask (bitMask 0x1e000000 0x20000 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ffc0000000000000020000) true = bitMask 0x1e000000 0x20000 0x3ffc0000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node13)

private def fnode15 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x10000010000000002, 0x10000000000000001, 0x20201020000000001, 0x10200000000000002, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode15 : Array ℕ := Array.mk [
  631, 632, 633, 634, 640, 641, 642, 643, 649, 650, 651, 652,
  658, 659, 660, 661
]

private def wnode15 : Array ℕ := Array.mk [
  0xa,
  0xa00,
  0xa0000,
  0xa000000,
  0x56,
  0x5600,
  0x560000,
  0x56000000,
  0x4,
  0x400,
  0x40000,
  0x4000000,
  0x14,
  0x1400,
  0x140000,
  0x14000000
]

private def testnode15 (s k : ℕ) : Prop :=
  checkTile 3 4 16 (getCol (a := 1) (b := 4) (c := 4)
    (bitMask 0x0 0x3c00000000000000000 0x0 : Mask 90) fnode15 snode15) wnode15 s k

private instance (s k : ℕ) : Decidable (testnode15 s k) := by
  unfold testnode15
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode15_0 : testnode15 0 16 := by
  decide +kernel

private theorem node15 : Good 1 4 4 (bitMask 0x0 0x3c00000000000000000 0x0 : Mask 90) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine leaf _ fnode15 snode15 wnode15 3 4 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 16 ∧ testnode15 s k
  exact ⟨0, 16, by omega, by omega, by decide, testnode15_0⟩

private def fnode16 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x1030303020303,
  0x30002040200, 0x20403040302, 0x20303000404, 0x4000201000102, 0x3030003040301,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x304040400000000020001,
  0x204030400000000020202, 0x404010400000000040100, 0x404040300000000020304, 0x1040300000000020400, 0x304010200000000010401,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode16 : Array ℕ := Array.mk [
  817, 818, 819, 820, 828, 829, 830, 831, 839, 840, 841, 842,
  850, 851, 852, 853, 861, 862, 863, 864, 872, 873, 874, 875,
  326, 327, 328, 329, 337, 338, 339, 340, 348, 349, 350, 351,
  359, 360, 361, 362, 370, 371, 372, 373, 381, 382, 383, 384
]

private def wnode16 : Array ℕ := Array.mk [
  0x3128e480a48308330b4190604c36086c4803,
  0x1202d39028e246148148128b4c92d36a4511,
  0x5048992232d26c82db6144414e0824481601,
  0x49c04c00004c0516cc0006cc821112000112,
  0x2824045106d25044084d1114420311013293,
  0x4888b25c2a470c6d86d88d36a48904d8652,
  0x8c35126582444db69c69c0d040306101a0e4,
  0x49c25b00025b2047000007000db858000858,
  0x92461a2496010934834834880986482490e4,
  0x4116e42c06540c39104d08c830c6132c000b,
  0x6d170092471921a2d46c22ca08b3129248a3,
  0x192000002003020520000522c9881000881,
  0x8136e10d084c8cc48471a04b2c46d1620820,
  0x28291361910921161385c222724084281500,
  0x6d130c0980610d425c4536904e0693408404,
  0x28249c00049c50485b00085b813719000719,
  0x85b8c34c36020a249341c8d004b90c20a8d1,
  0x3128e400c0da3096dc24a2c30918c1893202,
  0xd828c68240865c24861180b8e3009823044,
  0x90b4e20004e26530c90000c9490241000241,
  0x4c92d32d328b0904814815116142d32d365c,
  0x49370889a12145828331b4a188329989a05b,
  0x50831889a2206927246c469480404189a6e0,
  0x42231900031981c108000108249713000713,
  0x8db09a00009a6ca661000661803849000849,
  0x50b0480000489008e20008e24094e00004e0,
  0x4d86c20006c28c9449000449918018000018,
  0x3184dc0004dc0c806400006404108c00008c,
  0x84860c4e27142195241114532e180c8a0094,
  0x84a91902410840480b3094207224438c390a,
  0x7020890032438d82d9108902099221400208,
  0x4531088cc48271866311c60c0528a1208719,
  0x6a160c6cc4a12c30c32a052485a4203086c4,
  0x4c38510db1249004415210084c331320c04c,
  0x61a42481b8a06a104a04c2880c0008519512,
  0x64c51b2c344350a00a8db052842418642020,
  0x3018609192e191960304984131301951a523,
  0x31150c64b4a469a2818532616a012181a519,
  0x6426641098c288984412449b4d3810451899,
  0x30a8216994982d42d480812140a00b2c8851,
  0x6d25020005022a2720000720254013000013,
  0x9132a40002a465b88b00088b6e301b00001b,
  0x4dc29200029288911a00011a24b6c00006c0,
  0x4628a10008a169c3100003109016db0006db,
  0x6d305100005125229800029868b71c00071c,
  0x6e12230002239008e20008e271c68b00068b,
  0x806100006101196e40006e446270b00070b,
  0xd12e30002e3249909000909011251000251
]

private def testnode16 (s k : ℕ) : Prop :=
  checkTile 5 8 48 (getCol (a := 3) (b := 4) (c := 4)
    (bitMask 0x0 0xfc000000000000000000 0x7e0000000 : Mask 90) fnode16 snode16) wnode16 s k

private instance (s k : ℕ) : Decidable (testnode16 s k) := by
  unfold testnode16
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode16_0 : testnode16 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode16_16 : testnode16 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode16_32 : testnode16 32 16 := by
  decide +kernel

private theorem node16 : Good 3 4 4 (bitMask 0x0 0xfc000000000000000000 0x7e0000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode16 snode16 wnode16 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 48 ∧ testnode16 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode16_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode16_16⟩
  exact ⟨32, 16, by omega, by omega, by decide, testnode16_32⟩

private theorem node17 : Good 4 4 4 (bitMask 0x0 0xffc00000000000000000 0x7e0000000 : Mask 90) := by
  refine split (a := 1) (d := 3) (bitMask 0x0 0xffc00000000000000000 0x7e0000000 : Mask 90) (bitFlag 0xfc0000000007e0000000) ?_ ?_
  · rw [show sideMask (bitMask 0x0 0xffc00000000000000000 0x7e0000000 : Mask 90) (bitFlag 0xfc0000000007e0000000) false = bitMask 0x0 0x3c00000000000000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node15
  · rw [show sideMask (bitMask 0x0 0xffc00000000000000000 0x7e0000000 : Mask 90) (bitFlag 0xfc0000000007e0000000) true = bitMask 0x0 0xfc000000000000000000 0x7e0000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node16

private def fnode18 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x20000000001, 0x20202020000000002, 0x20001010000000002, 0x1020000000001, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode18 : Array ℕ := Array.mk [
  721, 722, 723, 724, 730, 731, 732, 733, 739, 740, 741, 742,
  748, 749, 750, 751
]

private def wnode18 : Array ℕ := Array.mk [
  0x5a,
  0x5a00,
  0x5a0000,
  0x5a000000,
  0x10,
  0x1000,
  0x100000,
  0x10000000,
  0x60,
  0x6000,
  0x600000,
  0x60000000,
  0x54,
  0x5400,
  0x540000,
  0x54000000
]

private def testnode18 (s k : ℕ) : Prop :=
  checkTile 3 4 16 (getCol (a := 1) (b := 4) (c := 4)
    (bitMask 0x0 0xf00000000000000000000 0x0 : Mask 90) fnode18 snode18) wnode18 s k

private instance (s k : ℕ) : Decidable (testnode18 s k) := by
  unfold testnode18
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode18_0 : testnode18 0 16 := by
  decide +kernel

private theorem node18 : Good 1 4 4 (bitMask 0x0 0xf00000000000000000000 0x0 : Mask 90) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine leaf _ fnode18 snode18 wnode18 3 4 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 16 ∧ testnode18 s k
  exact ⟨0, 16, by omega, by omega, by decide, testnode18_0⟩

private def fnode19 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x2010002010001,
  0x20401010203, 0x1030404030401, 0x4000203000200, 0x1030304040404, 0x3020303010400,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x1020200000000040201,
  0x403040000000000030404, 0x401040400000000010402, 0x100000400000000010201, 0x104010400000000010301, 0x304030300000000030404
]

private def snode19 : Array ℕ := Array.mk [
  927, 928, 929, 930, 938, 939, 940, 941, 949, 950, 951, 952,
  960, 961, 962, 963, 971, 972, 973, 974, 982, 983, 984, 985,
  326, 327, 328, 329, 337, 338, 339, 340, 348, 349, 350, 351,
  359, 360, 361, 362, 370, 371, 372, 373, 381, 382, 383, 384
]

private def wnode19 : Array ℕ := Array.mk [
  0x9009006a0480220220898288898898900318,
  0x8988506a0460318240900288898898898240,
  0x2200900d88084804c87084c80d82d0808480,
  0x7089006a06a08088082888988986a0120900,
  0x4d02996a34944432226524d34da6618414d3,
  0x1b8048942c329a10191b2e24da6610c2252,
  0x4628d02cb11410280991a8997044024cc49c,
  0x44a4cc89b4104c98cb4a32c84046a3519913,
  0x428a242311822164389c28984289981b48a,
  0x69225250c8d411888c3012898c881352091c,
  0x30a45110b61350a1086834122a021a640259,
  0x5188998132494926db000924899842463924,
  0xd80902205109006584800004188080d8898,
  0x2882204c80480d88986a06c08e02d06a0808,
  0x8e04182881200900d88e08982888982d0418,
  0xd84602405100d80906106582406586c0460,
  0x51800992121a10384a6407012e225c320619,
  0x20c31a9216d44a04d08117012e225c014902,
  0x6126120e36402da80841986008c8c391b6cc,
  0x90b70869a71a02289970972008a30840a263,
  0x21891c4820c99220db24b92264b11c71c892,
  0x6d232120129a0cb2cc01206364b11c45301b,
  0x6c340024a8194c370c8836c46616930d9011,
  0x45324148232051401a8a261825928a11c01a,
  0x3017007220ca1242cc3112848612838e0700,
  0x24370184071b0404922c12016216404d9008,
  0x31a0545204520e07239148040648d040c020,
  0x4838013080a38480a22598c18c9300109440,
  0x41c25461325225169b08850208b0e225180b,
  0xa292282008808046221131108b0e24d96c3,
  0x1b2db2e00081086139148a40e208b694482,
  0x10a8926002c80c841a2c131108b0e2621463,
  0x41925161125450280c91c69b2222510e20e2,
  0x6986e02008480d304305208b29329302200b,
  0x2d820045866020224a8db2da60a60a90b262,
  0x6507008102c841350b6824a348b48b31285b,
  0x6d161b65c21341c41b0a08846890d3813842,
  0x45c204694319663211289502621640064482,
  0xe14116419044128649046230648d08816c3,
  0x2cc05450461100b4512414520a14d82c40da,
  0x2e18094c951c0da84406408305185a812720,
  0x4423017032c90a0904452402249251904010,
  0x4a30cc8128a4018319623603044694899018,
  0x68240108b65149090430a0c232110980c448,
  0x8112082c290a50a1082810102c46842888a1,
  0x21484931070b28971b60b11840c510443251,
  0xc10544884ca90440a51a0984d98e00d291c,
  0x88c4110d022331968b60b0d091c8e06cb621
]

private def testnode19 (s k : ℕ) : Prop :=
  checkTile 5 8 48 (getCol (a := 3) (b := 4) (c := 4)
    (bitMask 0x0 0x3f000000000000000000000 0x7e0000000 : Mask 90) fnode19 snode19) wnode19 s k

private instance (s k : ℕ) : Decidable (testnode19 s k) := by
  unfold testnode19
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode19_0 : testnode19 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode19_16 : testnode19 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode19_32 : testnode19 32 16 := by
  decide +kernel

private theorem node19 : Good 3 4 4 (bitMask 0x0 0x3f000000000000000000000 0x7e0000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode19 snode19 wnode19 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 48 ∧ testnode19 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode19_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode19_16⟩
  exact ⟨32, 16, by omega, by omega, by decide, testnode19_32⟩

private theorem node20 : Good 4 4 4 (bitMask 0x0 0x3ff00000000000000000000 0x7e0000000 : Mask 90) := by
  refine split (a := 1) (d := 3) (bitMask 0x0 0x3ff00000000000000000000 0x7e0000000 : Mask 90) (bitFlag 0x3f0000000000007e0000000) ?_ ?_
  · rw [show sideMask (bitMask 0x0 0x3ff00000000000000000000 0x7e0000000 : Mask 90) (bitFlag 0x3f0000000000007e0000000) false = bitMask 0x0 0xf00000000000000000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node18
  · rw [show sideMask (bitMask 0x0 0x3ff00000000000000000000 0x7e0000000 : Mask 90) (bitFlag 0x3f0000000000007e0000000) true = bitMask 0x0 0x3f000000000000000000000 0x7e0000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node19

private theorem node21 : Good 4 4 8 (bitMask 0x0 0x3ffffc00000000000000000 0x7e0000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 4) (d := 4) (bitMask 0x7e0000000 0x0 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ff00000000000000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x7e0000000 0x0 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ff00000000000000000000) false = bitMask 0x7e0000000 0x0 0xffc00000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node17)
  · rw [show sideMask (bitMask 0x7e0000000 0x0 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ff00000000000000000000) true = bitMask 0x7e0000000 0x0 0x3ff00000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node20)

private theorem node22 : Good 4 7 8 (bitMask 0x20000 0x3ffffc00000000000000000 0x7fe000000 : Mask 90) := by
  apply unrotate
  refine split (a := 3) (d := 4) (bitMask 0x3ffffc00000000000000000 0x7fe000000 0x20000 : Mask 90) (bitFlag 0x7e0000000) ?_ ?_
  · rw [show sideMask (bitMask 0x3ffffc00000000000000000 0x7fe000000 0x20000 : Mask 90) (bitFlag 0x7e0000000) false = bitMask 0x3ffffc00000000000000000 0x1e000000 0x20000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node14))
  · rw [show sideMask (bitMask 0x3ffffc00000000000000000 0x7fe000000 0x20000 : Mask 90) (bitFlag 0x7e0000000) true = bitMask 0x3ffffc00000000000000000 0x7e0000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node21))

private theorem node23 : Good 4 7 14 (bitMask 0x3f800 0x3fffffffc00000000000000 0x7fe000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 6) (d := 8) (bitMask 0x7fe000000 0x3f800 0x3fffffffc00000000000000 : Mask 90) (bitFlag 0x3ffffc00000000000020000) ?_ ?_
  · rw [show sideMask (bitMask 0x7fe000000 0x3f800 0x3fffffffc00000000000000 : Mask 90) (bitFlag 0x3ffffc00000000000020000) false = bitMask 0x7fe000000 0x1f800 0x3ffc00000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node9)
  · rw [show sideMask (bitMask 0x7fe000000 0x3f800 0x3fffffffc00000000000000 : Mask 90) (bitFlag 0x3ffffc00000000000020000) true = bitMask 0x7fe000000 0x20000 0x3ffffc00000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node22)

private def fnode24 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x4030002000203, 0x10103000104, 0x3010403030002, 0x10003000102, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x3040400000004010100, 0x20400000000030103,
  0x2000300000000020403, 0x30200000001030103, 0x3010400000001030004, 0x3000000000002030000, 0x1000200000000010004,
  0x1000300000001040203, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode24 : Array ℕ := Array.mk [
  584, 585, 586, 594, 595, 596, 604, 605, 606, 614, 615, 616,
  624, 625, 626, 634, 635, 636, 644, 645, 646, 654, 655, 656,
  357, 358, 359, 367, 368, 369, 377, 378, 379, 387, 388, 389
]

private def wnode24 : Array ℕ := Array.mk [
  0x2025224644a410c2d924971b31c,
  0x20a0830494d011a2524d26e4204,
  0x4048dc8a391b6d144a4528c94c3,
  0x4cc8d40a291a20b64a0198094e2,
  0x25b81c65c6c34ca652118883910,
  0x8512913112524a05237186e4682,
  0x25250a44a4a14246d96a48db2a2,
  0x6d49204e18845246cc709081409,
  0x7100134c900245b0006a1480108,
  0x7192a28c42546c23234086e46a4,
  0x224099252853121220898623448,
  0x420000093000012600004480000,
  0x6a129b0cb25342252311422468b,
  0x6e38a26e26541198c96004618da,
  0x6e25224d24a491b8d92c805b304,
  0x7192832c42546c23230d06e46c1,
  0x7216946cc00a2140cc8c4250104,
  0x4248c944991928924a919849523,
  0x91b6587236cb689494719292858,
  0xe10c320129880285b8e3899820,
  0x30001345100244c0006a2600108,
  0x85364351c6c80512948da6128ca,
  0x1212094042015236e182381444c,
  0x40a51409a4a24d20d965331b224,
  0x6592984e325361b7234032e471a,
  0x25c8dc85c91b6ca64a4508894c3,
  0x46365289b6ca5236946c81128d9,
  0x2a25086584a12940d951209b242,
  0x6a129b0cb25382252309422469b,
  0x2025028644a084c2d922171b253,
  0x6012a46d22548da7232538a464a,
  0x80364b7096c92618948a4452841,
  0x4a48d069491a41b24a603649453,
  0xc852400209442405a04a253264,
  0x40c46048090c8e151365b294503,
  0xa02a041c0248cc6d865c0a2503
]

private def testnode24 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x0 0x3fc00000000000000 0x7800000000 : Mask 90) fnode24 snode24) wnode24 s k

private instance (s k : ℕ) : Decidable (testnode24 s k) := by
  unfold testnode24
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode24_0 : testnode24 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode24_16 : testnode24 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode24_32 : testnode24 32 4 := by
  decide +kernel

private theorem node24 : Good 4 3 3 (bitMask 0x0 0x3fc00000000000000 0x7800000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode24 snode24 wnode24 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode24 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode24_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode24_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode24_32⟩

private def fnode25 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x4010400000400000000, 0x40100020200000000,
  0x40201000000000000, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x40301000303, 0x1010402010400, 0x2030202010104, 0x2010403020202, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x3000400000002020101, 0x1010100000003040400, 0x3030100000001000102, 0x40400000001010404,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode25 : Array ℕ := Array.mk [
  180, 181, 182, 183, 190, 191, 192, 193, 200, 201, 202, 203,
  664, 665, 666, 674, 675, 676, 684, 685, 686, 694, 695, 696,
  357, 358, 359, 367, 368, 369, 377, 378, 379, 387, 388, 389
]

private def wnode25 : Array ℕ := Array.mk [
  0x68c12024b6838616db04a4542d9,
  0x4016c12400000000e420401c809,
  0x65c09181c1180538e40042e0248,
  0x3140e049130169a24004c894713,
  0x8c70c71c08c71805970c0002cb,
  0x6e389970b8cb08380b8e32dc4cb,
  0x8e228c62269b08c5240927118e1,
  0x4e068c6dc2d48223132d48a18d4,
  0x4014cb5222832e38dc2d0804299,
  0x8e02d44d10d405342389b000490,
  0x8989c20330a8a39226c12e2651,
  0x50000249165112169065845a899,
  0x48a8985118098cb8db04c2d911c,
  0x4580da8516098c1652093463520,
  0x45c0da9114098d171209245b520,
  0x31089b09130169a2240dc88471c,
  0x2010000c0000000080002008000,
  0x3140da9114098c231209389b520,
  0x8e36a388b8cb0839091202c04a2,
  0x40932dc62428961b0da452648,
  0x91000000000001b8000012c0000,
  0x2009036222d4810003613884299,
  0x6e270a20021b52450b514893851,
  0x1106c251c6d86c38196c2703090,
  0x9119048e265a89160c6c3464701,
  0x1114c88809209239024642d911c,
  0x25b09331c82429385b0d82ca648,
  0x4010db10b6902580e38e32c0024,
  0x88b41a80024405a29b048014713,
  0x68c0da8914098cb9120912db520,
  0x4e370a21c60968008b4cc2d4044,
  0x3148984806d44c16a14c9702883,
  0x88a12150b21b52168904c464290,
  0x2022d20dc4830944c1244898024,
  0x165c2622247216d0709700263,
  0x4e304c72281264c4e41237098d8
]

private def testnode25 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x1c0000 0x3c0000000000000000 0x7800000000 : Mask 90) fnode25 snode25) wnode25 s k

private instance (s k : ℕ) : Decidable (testnode25 s k) := by
  unfold testnode25
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode25_0 : testnode25 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode25_16 : testnode25 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode25_32 : testnode25 32 4 := by
  decide +kernel

private theorem node25 : Good 4 3 3 (bitMask 0x1c0000 0x3c0000000000000000 0x7800000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode25 snode25 wnode25 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode25 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode25_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode25_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode25_32⟩

private theorem node26 : Good 4 3 6 (bitMask 0x1c0000 0x3ffc00000000000000 0x7800000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 3) (d := 3) (bitMask 0x7800000000 0x1c0000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3c00000000001c0000) ?_ ?_
  · rw [show sideMask (bitMask 0x7800000000 0x1c0000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3c00000000001c0000) false = bitMask 0x7800000000 0x0 0x3fc00000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node24)
  · rw [show sideMask (bitMask 0x7800000000 0x1c0000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3c00000000001c0000) true = bitMask 0x7800000000 0x1c0000 0x3c0000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node25)

private def fnode27 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x1000200010200000000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x402040101010003,
  0x304030201010203, 0x300040200010402, 0x400020302030300, 0x10201000301, 0x103020100030400,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x1030000000004000301, 0x1010000000003030202,
  0x30000000004040001, 0x20000000001040402, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode27 : Array ℕ := Array.mk [
  210, 211, 212, 213, 584, 585, 586, 587, 594, 595, 596, 597,
  604, 605, 606, 607, 614, 615, 616, 617, 398, 399, 408, 409,
  418, 419, 428, 429, 438, 439, 448, 449
]

private def wnode27 : Array ℕ := Array.mk [
  0xc21030d88d909121064268c,
  0x9c91b04a68c69c5230d1252,
  0x11c85a64170b0e34a4008608,
  0x68364a0800840e44201132d1,
  0x64b61868b05261244a6d9052,
  0x8d40080448d92014d970b8c1,
  0x20000400200818400608800,
  0x4321088b04a61244a2d1642,
  0x12485a2597032c349c420620,
  0x826c90e308450484a800218,
  0x10000800400608800220600,
  0x10c2526419032e3894420808,
  0x881862432220c121404304,
  0x72250c50880b8594400ca252,
  0x2d97002c27004a42406588c0,
  0x45849341245189a4802c20e4,
  0x6100d26c47184dc6e32c449a,
  0x5246e02da854014294689904,
  0x2c07008c250068c8400420c0,
  0x49b0d86622a33090630c0003,
  0x70888090348064b8c06d3900,
  0x8000410200820400620800,
  0x1100080440060a800220600,
  0x18000820400618800220600,
  0x12252003103014294008608,
  0x20420018818008608008608,
  0x10c10133130198d901c89c,
  0x18818010210020420008608,
  0x420c031368068c840210600,
  0x210600000000000000210600,
  0x2d17000c110008404085a4c0,
  0x420200818400608800
]

private def testnode27 (s k : ℕ) : Prop :=
  checkTile 5 8 32 (getCol (a := 4) (b := 4) (c := 2)
    (bitMask 0x200000 0x3c00000000000000 0x1f8000000000 : Mask 90) fnode27 snode27) wnode27 s k

private instance (s k : ℕ) : Decidable (testnode27 s k) := by
  unfold testnode27
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode27_0 : testnode27 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode27_16 : testnode27 16 16 := by
  decide +kernel

private theorem node27 : Good 4 4 2 (bitMask 0x200000 0x3c00000000000000 0x1f8000000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode27 snode27 wnode27 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 32 ∧ testnode27 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode27_0⟩
  exact ⟨16, 16, by omega, by omega, by decide, testnode27_16⟩

private def fnode28 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x3000104020004000000, 0x2040004030104020000, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x40204000201,
  0x40004030101, 0x40303020402, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x4000004000000000300, 0x1030200000000000204, 0x1040304000000000001,
  0x100000000000004, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode28 : Array ℕ := Array.mk [
  220, 221, 230, 231, 622, 623, 624, 625, 632, 633, 634, 635,
  642, 643, 644, 645, 652, 653, 654, 655, 396, 397, 398, 399,
  406, 407, 408, 409, 416, 417, 418, 419
]

private def wnode28 : Array ℕ := Array.mk [
  0x71a2cc8a18a11010c2083083,
  0x2c4443702702000000000000,
  0x4418822c32c3,
  0x69a30c861861000000000000,
  0x69a30c8612a22c3000882704,
  0x30c4d30db69a441704000704,
  0x8610db4d34d3704441882882,
  0x91486130c30c000441000882,
  0x80989191941b2848c1503000,
  0x8d12a400828c5030008c18c1,
  0x8610584d34d3704402882882,
  0x4536222cc909101843804083,
  0x2c4881443443000000000881,
  0x71a44b8a14631010c2904083,
  0x702000000000881000000,
  0x2e445b2d4453904101044044,
  0x81951b0d80d82c34417042a1,
  0x8e10e05136024028048e3201,
  0x8618c94d34d3704860882882,
  0x2e445b80128c4a26c0480480,
  0x443443881443704000704441,
  0x26470a8010982400c2302804,
  0x69202068a4cb900083843201,
  0x608998d16d2284101240843,
  0x8812c47022c40004418822c3,
  0x71a92110061a101480804302,
  0x71262264a0c80446c0201843,
  0x8a165a413493083681284804,
  0x2c48814432c42c3704000441,
  0x6080170a2044023020c2843,
  0x31c68a0204e3603843083302,
  0x9098d189929c4c4240101900
]

private def testnode28 (s k : ℕ) : Prop :=
  checkTile 5 8 32 (getCol (a := 2) (b := 4) (c := 4)
    (bitMask 0xc00000 0x3c000000000000000 0x38000000000 : Mask 90) fnode28 snode28) wnode28 s k

private instance (s k : ℕ) : Decidable (testnode28 s k) := by
  unfold testnode28
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode28_0 : testnode28 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode28_16 : testnode28 16 16 := by
  decide +kernel

private theorem node28 : Good 2 4 4 (bitMask 0xc00000 0x3c000000000000000 0x38000000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode28 snode28 wnode28 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 32 ∧ testnode28 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode28_0⟩
  exact ⟨16, 16, by omega, by omega, by decide, testnode28_16⟩

private def fnode29 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x3030302030004020000, 0x40104000204030000, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x1020102, 0x10002000003, 0x10304000403,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x303000000000100, 0x4000202000000000104, 0x2020002000000000101, 0x2000400000000000100,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode29 : Array ℕ := Array.mk [
  220, 221, 230, 231, 662, 663, 664, 665, 672, 673, 674, 675,
  682, 683, 684, 685, 692, 693, 694, 695, 426, 427, 428, 429,
  436, 437, 438, 439, 446, 447, 448, 449
]

private def wnode29 : Array ℕ := Array.mk [
  0x61222422441b,
  0x4e185a85a68c5138e18e165a,
  0x70b2d12d1462,
  0x21342142181a009012012024,
  0x81a60c60c0828937217218a0,
  0x42181a68960c01289302488a,
  0x21329042181a2da01244c893,
  0x89c00000000046200089c70b,
  0x89a70c70c5217102e02e08d1,
  0x8da89a4214e191390c6e1480,
  0x81a85a60c21389305a7212da,
  0x64c4e170c2d320131c402804,
  0x29352152191a01c00b00b091,
  0x42191a8da70c400840800640,
  0x42185a81a60c44c913893721,
  0x68c3132d34611080900d0060,
  0x91a6cc6cc20c4528a48a4688,
  0x2d346141a89a31349a4e1813,
  0x42191381a60c44c800893721,
  0x81368c68c313610244220418,
  0x81a60c60c81a412824824800,
  0x46189a89a2933094d24d2082,
  0x5218da8da6cc8c1642642204,
  0x2534a14a10803004c04c00a1,
  0x85a85a3134e17092d42d3461,
  0x10031364c29345b899891722,
  0x89a68c6cc253682244204403,
  0x81a00081a60c609612412824,
  0x21300042181a009224012024,
  0x4214e181a60c7185132c8450,
  0x81a68c60c2137022442c4443,
  0x60c4e12134217215132da44c
]

private def testnode29 (s k : ℕ) : Prop :=
  checkTile 5 8 32 (getCol (a := 2) (b := 4) (c := 4)
    (bitMask 0xc00000 0x3c0000000000000000 0x1c0000000000 : Mask 90) fnode29 snode29) wnode29 s k

private instance (s k : ℕ) : Decidable (testnode29 s k) := by
  unfold testnode29
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode29_0 : testnode29 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode29_16 : testnode29 16 16 := by
  decide +kernel

private theorem node29 : Good 2 4 4 (bitMask 0xc00000 0x3c0000000000000000 0x1c0000000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode29 snode29 wnode29 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 32 ∧ testnode29 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode29_0⟩
  exact ⟨16, 16, by omega, by omega, by decide, testnode29_16⟩

private theorem node30 : Good 4 4 4 (bitMask 0xc00000 0x3fc000000000000000 0x1f8000000000 : Mask 90) := by
  refine split (a := 2) (d := 2) (bitMask 0xc00000 0x3fc000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0x3c00001c0000000000) ?_ ?_
  · rw [show sideMask (bitMask 0xc00000 0x3fc000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0x3c00001c0000000000) false = bitMask 0xc00000 0x3c000000000000000 0x38000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node28
  · rw [show sideMask (bitMask 0xc00000 0x3fc000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0x3c00001c0000000000) true = bitMask 0xc00000 0x3c0000000000000000 0x1c0000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node29

private theorem node31 : Good 4 4 6 (bitMask 0xe00000 0x3ffc00000000000000 0x1f8000000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 2) (d := 4) (bitMask 0x1f8000000000 0xe00000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3fc000000000c00000) ?_ ?_
  · rw [show sideMask (bitMask 0x1f8000000000 0xe00000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3fc000000000c00000) false = bitMask 0x1f8000000000 0x200000 0x3c00000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node27)
  · rw [show sideMask (bitMask 0x1f8000000000 0xe00000 0x3ffc00000000000000 : Mask 90) (bitFlag 0x3fc000000000c00000) true = bitMask 0x1f8000000000 0xc00000 0x3fc000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node30)

private theorem node32 : Good 4 7 6 (bitMask 0xfc0000 0x3ffc00000000000000 0x1ff800000000 : Mask 90) := by
  apply unrotate
  refine split (a := 3) (d := 4) (bitMask 0x3ffc00000000000000 0x1ff800000000 0xfc0000 : Mask 90) (bitFlag 0x1f8000e00000) ?_ ?_
  · rw [show sideMask (bitMask 0x3ffc00000000000000 0x1ff800000000 0xfc0000 : Mask 90) (bitFlag 0x1f8000e00000) false = bitMask 0x3ffc00000000000000 0x7800000000 0x1c0000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node26))
  · rw [show sideMask (bitMask 0x3ffc00000000000000 0x1ff800000000 0xfc0000 : Mask 90) (bitFlag 0x1f8000e00000) true = bitMask 0x3ffc00000000000000 0x1f8000000000 0xe00000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node31))

private def fnode33 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x3000001010303, 0x3000302020004, 0x3010402020000, 0x3040300000101, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x4040100000001000000, 0x2020000000002010003, 0x1020300000001020403, 0x2000000000004030100, 0x20000000003040403,
  0x4030300000003000204, 0x3010400000003000403, 0x1000400000001020302, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode33 : Array ℕ := Array.mk [
  704, 705, 706, 714, 715, 716, 724, 725, 726, 734, 735, 736,
  744, 745, 746, 754, 755, 756, 764, 765, 766, 774, 775, 776,
  357, 358, 359, 367, 368, 369, 377, 378, 379, 387, 388, 389
]

private def wnode33 : Array ℕ := Array.mk [
  0x44520008d16c00838c001c041,
  0xdc48820989220129a04824b864,
  0x4c80104142180534905144e411b,
  0x17094002e10400c271801b111,
  0x42222007037000210d8010700,
  0x4a51310241441b4510dc09a454,
  0xd86e080968c48125145825824c,
  0x490504120d440245009048049b,
  0x4128482a245840b24828984031c,
  0x914c94242098048d82c891471a,
  0x4c1210126e32824ca0484a351b,
  0x7110400c36124d2899901061810,
  0x4836001206c0024120004812,
  0xd8902409000901209120244824,
  0x82286228c6dc6984d841868b2e0,
  0x941246248d444488c408913241,
  0x104b80042244001009001c240,
  0x933198596612d272000165490c,
  0x4a5222129127024096184834a4,
  0x936494240c26848cc0d8900449,
  0x6cc2130990c285090131b6a061c,
  0x12170b81b2e18036c26206db104,
  0x4c46101265328241804849191b,
  0x6c92800d06c2823283904480288,
  0x7106e22e240902030131c8122c8,
  0x1242234438d26506996c12c16e2,
  0x8d410a6020c00e411c24208a2c3,
  0x4c4634120c02c25139004930d2,
  0x14cc000018640048220018692,
  0x12389c41b0202036e17086dc108,
  0xd94d98096a10812900002516e4,
  0x4c6904124cc4024d809049c49b,
  0x445c4006e12c001b0480200c0,
  0x4c46101265328241b04849111b,
  0x180b800442440024090019440,
  0xdb4198092a10812120002592e4
]

private def testnode33 (s k : ℕ) : Prop :=
  checkTile 5 8 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x0 0x3fc00000000000000000 0x7800000000 : Mask 90) fnode33 snode33) wnode33 s k

private instance (s k : ℕ) : Decidable (testnode33 s k) := by
  unfold testnode33
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode33_0 : testnode33 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode33_16 : testnode33 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode33_32 : testnode33 32 4 := by
  decide +kernel

private theorem node33 : Good 4 3 3 (bitMask 0x0 0x3fc00000000000000000 0x7800000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode33 snode33 wnode33 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode33 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode33_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode33_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode33_32⟩

private def fnode34 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x404000400000000,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x1020304040200, 0x4020203020101, 0x2020302040402, 0x30101000202, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x30200000000020201, 0x20200000000040303,
  0x20000000000030402, 0x30100000004040402, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode34 : Array ℕ := Array.mk [
  216, 217, 218, 219, 706, 707, 708, 715, 716, 717, 724, 725,
  726, 733, 734, 735, 322, 323, 331, 332, 340, 341, 349, 350
]

private def wnode34 : Array ℕ := Array.mk [
  0x41082081861821a68c,
  0x51a0429234090494a4,
  0x60880a4dc2e36a3912,
  0x9a7188506cb49351a,
  0x118036626026246d9,
  0x41c62464971a459454,
  0x70125a8cb21400b0ca,
  0x72245125c303641214,
  0x8d42820c34096096a4,
  0x4896d029860b2098cc,
  0x4312249b69b8dc261,
  0x8912c9024458714719,
  0x8d42911042842e4119,
  0x6840e32ca05a1240c9,
  0x501246c9404604601,
  0x836d151c00a014119,
  0x2998c10046e14a24cb,
  0x85331331a248903802,
  0x50a6410c421881b912,
  0x81021c9114e36a02c8,
  0x6124084e041061361a,
  0x6d349a293620410718,
  0x2998c00406a24e150c,
  0x85331221b6e34896a4
]

private def testnode34 (s k : ℕ) : Prop :=
  checkTile 5 8 24 (getCol (a := 4) (b := 3) (c := 2)
    (bitMask 0x1000000 0x3c0000000000000000000 0x7800000000 : Mask 90) fnode34 snode34) wnode34 s k

private instance (s k : ℕ) : Decidable (testnode34 s k) := by
  unfold testnode34
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode34_0 : testnode34 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode34_16 : testnode34 16 8 := by
  decide +kernel

private theorem node34 : Good 4 3 2 (bitMask 0x1000000 0x3c0000000000000000000 0x7800000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode34 snode34 wnode34 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 24 ∧ testnode34 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode34_0⟩
  exact ⟨16, 8, by omega, by omega, by decide, testnode34_16⟩

private def fnode35 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x2010201010200, 0x2020100020102, 0x100020100, 0x20200000002, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x2020000000000000102, 0x1010200000001010102, 0x100000000010100,
  0x10000000002010201, 0x2000000000002020101, 0x2000000000001010002, 0x1010200000002020101, 0x1020000000000010001
]

private def snode35 : Array ℕ := Array.mk [
  824, 825, 826, 834, 835, 836, 844, 845, 846, 854, 855, 856,
  864, 865, 866, 874, 875, 876, 884, 885, 886, 894, 895, 896,
  357, 358, 359, 367, 368, 369, 377, 378, 379, 387, 388, 389
]

private def wnode35 : Array ℕ := Array.mk [
  0x58a2a04014a028528,
  0x56906654014a006081,
  0x998050a00000006081,
  0x6848566881452284a1,
  0x41040080001001081,
  0x2042000040001081,
  0x68485668a1452a84a1,
  0x41040040000001081,
  0x2041000000001081,
  0x999294a00000000000,
  0x661028500000000000,
  0x859014a00000000000,
  0x429aa1124280908999,
  0x4a2086500164010042,
  0x2240aa500a40028042,
  0x610641624280914999,
  0x5aa0a6000164004042,
  0x99a08aa00a40004042,
  0x605856688145229420,
  0x1080080001000042,
  0x80002000040002000,
  0x920982900140028666,
  0xa55059900280008081,
  0x665069500280008081,
  0x41080000000001042,
  0x625068500000002081,
  0x198060a00000026081,
  0x81080000000002042,
  0x182045000280008081,
  0x59a0a6a00140004042,
  0x6068166891452a9462,
  0x884564808000018918,
  0x455118220000024624,
  0x2080000000000082,
  0x14804528028500a181,
  0x92a069880285016481
]

private def testnode35 (s k : ℕ) : Prop :=
  checkTile 3 4 36 (getCol (a := 4) (b := 3) (c := 3)
    (bitMask 0x0 0x3fc00000000000000000000 0x7800000000 : Mask 90) fnode35 snode35) wnode35 s k

private instance (s k : ℕ) : Decidable (testnode35 s k) := by
  unfold testnode35
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode35_0 : testnode35 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode35_16 : testnode35 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode35_32 : testnode35 32 4 := by
  decide +kernel

private theorem node35 : Good 4 3 3 (bitMask 0x0 0x3fc00000000000000000000 0x7800000000 : Mask 90) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine leaf _ fnode35 snode35 wnode35 3 4 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 36 ∧ testnode35 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode35_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode35_16⟩
  exact ⟨32, 4, by omega, by omega, by decide, testnode35_32⟩

private theorem node36 : Good 4 3 5 (bitMask 0x1000000 0x3ffc0000000000000000000 0x7800000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 2) (d := 3) (bitMask 0x7800000000 0x1000000 0x3ffc0000000000000000000 : Mask 90) (bitFlag 0x3fc00000000000000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x7800000000 0x1000000 0x3ffc0000000000000000000 : Mask 90) (bitFlag 0x3fc00000000000000000000) false = bitMask 0x7800000000 0x1000000 0x3c0000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node34)
  · rw [show sideMask (bitMask 0x7800000000 0x1000000 0x3ffc0000000000000000000 : Mask 90) (bitFlag 0x3fc00000000000000000000) true = bitMask 0x7800000000 0x0 0x3fc00000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node35)

private theorem node37 : Good 4 3 8 (bitMask 0x1000000 0x3ffffc00000000000000000 0x7800000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 3) (d := 5) (bitMask 0x7800000000 0x1000000 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ffc0000000000001000000) ?_ ?_
  · rw [show sideMask (bitMask 0x7800000000 0x1000000 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ffc0000000000001000000) false = bitMask 0x7800000000 0x0 0x3fc00000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node33)
  · rw [show sideMask (bitMask 0x7800000000 0x1000000 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ffc0000000000001000000) true = bitMask 0x7800000000 0x1000000 0x3ffc0000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node36)

private def fnode38 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x10002000000000001, 0x20200000000000001, 0x1010000000001, 0x20001010000000002, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode38 : Array ℕ := Array.mk [
  631, 632, 633, 634, 640, 641, 642, 643, 649, 650, 651, 652,
  658, 659, 660, 661
]

private def wnode38 : Array ℕ := Array.mk [
  0x9,
  0x900,
  0x90000,
  0x9000000,
  0x20,
  0x2000,
  0x200000,
  0x20000000,
  0x64,
  0x6400,
  0x640000,
  0x64000000,
  0x66,
  0x6600,
  0x660000,
  0x66000000
]

private def testnode38 (s k : ℕ) : Prop :=
  checkTile 3 4 16 (getCol (a := 1) (b := 4) (c := 4)
    (bitMask 0x0 0x3c00000000000000000 0x0 : Mask 90) fnode38 snode38) wnode38 s k

private instance (s k : ℕ) : Decidable (testnode38 s k) := by
  unfold testnode38
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode38_0 : testnode38 0 16 := by
  decide +kernel

private theorem node38 : Good 1 4 4 (bitMask 0x0 0x3c00000000000000000 0x0 : Mask 90) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine leaf _ fnode38 snode38 wnode38 3 4 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 16 ∧ testnode38 s k
  exact ⟨0, 16, by omega, by omega, by decide, testnode38_0⟩

private def fnode39 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x20103040100,
  0x3020200020003, 0x4010304010204, 0x1020202020201, 0x3040304010202, 0x20301010103,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x301040300000000020400,
  0x1000000000000010304, 0x200000200000000010401, 0x403040400000000020200, 0x300010200000000030103, 0x303010000000000020103,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode39 : Array ℕ := Array.mk [
  817, 818, 819, 820, 828, 829, 830, 831, 839, 840, 841, 842,
  850, 851, 852, 853, 861, 862, 863, 864, 872, 873, 874, 875,
  436, 437, 438, 439, 447, 448, 449, 450, 458, 459, 460, 461,
  469, 470, 471, 472, 480, 481, 482, 483, 491, 492, 493, 494
]

private def wnode39 : Array ℕ := Array.mk [
  0x69b2d47204820db80a8da6496548d20db008,
  0x3096018518980494490222032a32d325928c,
  0x4d22a004b8c909281c48a70251948888260a,
  0x40961940960841282061841961360a62240b,
  0x4c88601002e3258499112920253492259909,
  0x85001a4420dc4884480e421b4a10e01086d2,
  0x6a00a42e224a91030b68060891a6c291124c,
  0x68341a6242048446642d02043014d1303010,
  0x30171b9202048444a31146c1683014841311,
  0x4c210821b0816830da9228c03014e0682864,
  0x8448dc6245003016642d00434c2853303693,
  0x4d988a0534d28a180c49071050b0928a0820,
  0x6922194c00434db8cc6122228493106c0443,
  0x3248e06898ca8492e06d226069269c240060,
  0x4db88385b6d06924192a45193246838a4622,
  0x6197210e14c801a2545122d900b6a3411899,
  0x2118db64864b0010806cc85a422312422314,
  0x4222d10442530024a04e264981c314423100,
  0x81c2c12588610040912c265260b91042030c,
  0x1b91a0d00e18002617082d02080890130a0,
  0x2118db6480498022842c9258820914223712,
  0x4222d14422536048a30e4649618513423100,
  0x81c6c42588612032906c065220871162430c,
  0x41991a0d00e100446030a2d000968b8140a0,
  0x8916100dc6432dc4e321b01065a9236d2253,
  0x71005c0c312344a01464889c2a006064a020,
  0x40a1216d04db4d068045a493501400240722,
  0x8916100dc6438d96e261981145b5208d1651,
  0x4db0594510006926c0452000324211902,
  0x3010ca2da0008449192e200068361048b,
  0x6887085200004e0100420000858460100,
  0x4db0594510006920c3651000324410504,
  0x8d168b6500d408a00b291312321281482800,
  0x8012c385044c6026836ca25841b91b812314,
  0x8182106080004607088980006c84a0250000,
  0x8d168b6500d428980c694312923684681800,
  0x46481a1018db70931060a0048dc4a39186cc,
  0x123120c42d40018489032cc01468361048b,
  0x2842c424404040b02001821c6824e344b662,
  0x8592930c98811094a08a05088ca2d212311a,
  0x6e24448640006984d2861000700421913,
  0xc425364b0006830c865b00050880a921,
  0x4c04486580008547126d80000598dc413,
  0x6e24448640004996d1264000103023112,
  0x7090610da11c46400a64488929105164a011,
  0x1b3090d12d400484a9042cc0196a162448b,
  0x8c16c08248d362230924c6a44c300c0da118,
  0x3142486c250906421a6604822a305284c60b
]

private def testnode39 (s k : ℕ) : Prop :=
  checkTile 5 8 48 (getCol (a := 3) (b := 4) (c := 4)
    (bitMask 0x0 0xfc000000000000000000 0x1f8000000000 : Mask 90) fnode39 snode39) wnode39 s k

private instance (s k : ℕ) : Decidable (testnode39 s k) := by
  unfold testnode39
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode39_0 : testnode39 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode39_16 : testnode39 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode39_32 : testnode39 32 16 := by
  decide +kernel

private theorem node39 : Good 3 4 4 (bitMask 0x0 0xfc000000000000000000 0x1f8000000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode39 snode39 wnode39 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 48 ∧ testnode39 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode39_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode39_16⟩
  exact ⟨32, 16, by omega, by omega, by decide, testnode39_32⟩

private theorem node40 : Good 4 4 4 (bitMask 0x0 0xffc00000000000000000 0x1f8000000000 : Mask 90) := by
  refine split (a := 1) (d := 3) (bitMask 0x0 0xffc00000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0xfc0000001f8000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x0 0xffc00000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0xfc0000001f8000000000) false = bitMask 0x0 0x3c00000000000000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node38
  · rw [show sideMask (bitMask 0x0 0xffc00000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0xfc0000001f8000000000) true = bitMask 0x0 0xfc000000000000000000 0x1f8000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node39

private def fnode41 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x20201020000000002, 0x20202000000000001, 0x10200010000000002, 0x100000000000001, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0
]

private def snode41 : Array ℕ := Array.mk [
  721, 722, 723, 724, 730, 731, 732, 733, 739, 740, 741, 742,
  748, 749, 750, 751
]

private def wnode41 : Array ℕ := Array.mk [
  0x4a,
  0x4a00,
  0x4a0000,
  0x4a000000,
  0x81,
  0x8100,
  0x810000,
  0x81000000,
  0x49,
  0x4900,
  0x490000,
  0x49000000,
  0x19,
  0x1900,
  0x190000,
  0x19000000
]

private def testnode41 (s k : ℕ) : Prop :=
  checkTile 3 4 16 (getCol (a := 1) (b := 4) (c := 4)
    (bitMask 0x0 0xf00000000000000000000 0x0 : Mask 90) fnode41 snode41) wnode41 s k

private instance (s k : ℕ) : Decidable (testnode41 s k) := by
  unfold testnode41
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode41_0 : testnode41 0 16 := by
  decide +kernel

private theorem node41 : Good 1 4 4 (bitMask 0x0 0xf00000000000000000000 0x0 : Mask 90) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine leaf _ fnode41 snode41 wnode41 3 4 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 16 ∧ testnode41 s k
  exact ⟨0, 16, by omega, by omega, by decide, testnode41_0⟩

private def fnode42 : Array ℕ := Array.mk [
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x2000102020204,
  0x1020201020201, 0x2000103040402, 0x4030100000302, 0x3030204010303, 0x2010200040200,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x402040400000000040103,
  0x3020300000000020003, 0x202020100000000040201, 0x201020400000000000001, 0x4000100000000000403, 0x203000100000000010403
]

private def snode42 : Array ℕ := Array.mk [
  927, 928, 929, 930, 938, 939, 940, 941, 949, 950, 951, 952,
  960, 961, 962, 963, 971, 972, 973, 974, 982, 983, 984, 985,
  436, 437, 438, 439, 447, 448, 449, 450, 458, 459, 460, 461,
  469, 470, 471, 472, 480, 481, 482, 483, 491, 492, 493, 494
]

private def wnode42 : Array ℕ := Array.mk [
  0x21b812490490490812301920409248113812,
  0x4096246832d42d424862446308c21b4904c2,
  0x89930108c8cb8441134096832d421b3016d8,
  0x4096516243012a230162451c00024849051c,
  0xdb04946100028a514514000610220418,
  0x924cb0db65928a00028a000418808610,
  0x5140000008e38e3514000000000000000,
  0x61090490470c31c4820db049418610610418,
  0x4096249204099204c2113301812844844248,
  0x81221b81246308c0e170a2488992d49200e1,
  0x70a11311365140970a6d808c81205a899624,
  0x4632a221b4c265162421b00051c0e192051c,
  0x48265970c0db2410492d30928088084180db,
  0x9042411244612208086c32416104182d3610,
  0x9040002d34188514610926106104cb808418,
  0x8e30db04909265951465928a8e3610220418,
  0x2a28cb4094904c29202d489949030108c8cb,
  0x6244096514c24c22d42488cb84408c2a28cb,
  0x51c65100051c4901132a2844683651651920,
  0x8cb2a205a84484411349065121b21b2d4651,
  0x610418124904049124514241610418808610,
  0x1240004188e38e3904610000808000418,
  0x80846141800048228a241000808610418000,
  0x6106598088080926a2851220610808808808,
  0x4507187182c82c86034c920191b601118202,
  0x2418518e36a26c38492106924188cb041651,
  0x71840c5038138a040a68c814252481014902,
  0x2418e389a6596c37048412c34182e3849459,
  0x1c10380a4e36e010884069930b719688880,
  0x28828949941009330206301252144a899858,
  0x6442636d24e324b20160c699899812454880,
  0x8982d26da6510dc0a00c8301109642289248,
  0x61042210b60b0494842240906107232d944a,
  0x2484a16a085b4098db2cc80246308269c091,
  0x70061411228a6d242344132451231080888a,
  0x4406504c968449b08a4c450965b08269c091,
  0x2d080b08b2086e284a90b0099024a42984e0,
  0x2418088516c330c8597046a20410828cb220,
  0x4807094897241106a10dc84820264c202298,
  0x490920db0006492928db0008496924db000,
  0x3108a16a002071b8216a32c812224391181c,
  0x1240db0490000080100200000821040c3,
  0x4406094636cb49b6ca6048c965b490490683,
  0x8082200928080db44101084980849a90c6d3,
  0x60848a51c91481a8544906a30508e468365b,
  0x4826a265931c2519249046db3248cb808651,
  0x2009248db6db6808a425b71b40991b0d26c9,
  0x89a22028a4188614596c388a7140c3610041
]

private def testnode42 (s k : ℕ) : Prop :=
  checkTile 5 8 48 (getCol (a := 3) (b := 4) (c := 4)
    (bitMask 0x0 0x3f000000000000000000000 0x1f8000000000 : Mask 90) fnode42 snode42) wnode42 s k

private instance (s k : ℕ) : Decidable (testnode42 s k) := by
  unfold testnode42
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode42_0 : testnode42 0 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode42_16 : testnode42 16 16 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem testnode42_32 : testnode42 32 16 := by
  decide +kernel

private theorem node42 : Good 3 4 4 (bitMask 0x0 0x3f000000000000000000000 0x1f8000000000 : Mask 90) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine leaf _ fnode42 snode42 wnode42 5 8 (by decide) (by decide) ?_
  intro i
  change ∃ s k, s ≤ i.val ∧ i.val < s+k ∧ s+k ≤ 48 ∧ testnode42 s k
  by_cases h0 : i.val < 16
  · exact ⟨0, 16, by omega, by omega, by decide, testnode42_0⟩
  by_cases h16 : i.val < 32
  · exact ⟨16, 16, by omega, by omega, by decide, testnode42_16⟩
  exact ⟨32, 16, by omega, by omega, by decide, testnode42_32⟩

private theorem node43 : Good 4 4 4 (bitMask 0x0 0x3ff00000000000000000000 0x1f8000000000 : Mask 90) := by
  refine split (a := 1) (d := 3) (bitMask 0x0 0x3ff00000000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0x3f0000000001f8000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x0 0x3ff00000000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0x3f0000000001f8000000000) false = bitMask 0x0 0xf00000000000000000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node41
  · rw [show sideMask (bitMask 0x0 0x3ff00000000000000000000 0x1f8000000000 : Mask 90) (bitFlag 0x3f0000000001f8000000000) true = bitMask 0x0 0x3f000000000000000000000 0x1f8000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact node42

private theorem node44 : Good 4 4 8 (bitMask 0x0 0x3ffffc00000000000000000 0x1f8000000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 4) (d := 4) (bitMask 0x1f8000000000 0x0 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ff00000000000000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x1f8000000000 0x0 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ff00000000000000000000) false = bitMask 0x1f8000000000 0x0 0xffc00000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node40)
  · rw [show sideMask (bitMask 0x1f8000000000 0x0 0x3ffffc00000000000000000 : Mask 90) (bitFlag 0x3ff00000000000000000000) true = bitMask 0x1f8000000000 0x0 0x3ff00000000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node43)

private theorem node45 : Good 4 7 8 (bitMask 0x1000000 0x3ffffc00000000000000000 0x1ff800000000 : Mask 90) := by
  apply unrotate
  refine split (a := 3) (d := 4) (bitMask 0x3ffffc00000000000000000 0x1ff800000000 0x1000000 : Mask 90) (bitFlag 0x1f8000000000) ?_ ?_
  · rw [show sideMask (bitMask 0x3ffffc00000000000000000 0x1ff800000000 0x1000000 : Mask 90) (bitFlag 0x1f8000000000) false = bitMask 0x3ffffc00000000000000000 0x7800000000 0x1000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node37))
  · rw [show sideMask (bitMask 0x3ffffc00000000000000000 0x1ff800000000 0x1000000 : Mask 90) (bitFlag 0x1f8000000000) true = bitMask 0x3ffffc00000000000000000 0x1f8000000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node44))

private theorem node46 : Good 4 7 14 (bitMask 0x1fc0000 0x3fffffffc00000000000000 0x1ff800000000 : Mask 90) := by
  apply unrotate
  apply unrotate
  refine split (a := 6) (d := 8) (bitMask 0x1ff800000000 0x1fc0000 0x3fffffffc00000000000000 : Mask 90) (bitFlag 0x3ffffc00000000001000000) ?_ ?_
  · rw [show sideMask (bitMask 0x1ff800000000 0x1fc0000 0x3fffffffc00000000000000 : Mask 90) (bitFlag 0x3ffffc00000000001000000) false = bitMask 0x1ff800000000 0xfc0000 0x3ffc00000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node32)
  · rw [show sideMask (bitMask 0x1ff800000000 0x1fc0000 0x3fffffffc00000000000000 : Mask 90) (bitFlag 0x3ffffc00000000001000000) true = bitMask 0x1ff800000000 0x1000000 0x3ffffc00000000000000000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (node45)

private theorem node47 : Good 4 14 14 (bitMask 0x1fff800 0x3fffffffc00000000000000 0x1ffffe000000 : Mask 90) := by
  apply unrotate
  refine split (a := 7) (d := 7) (bitMask 0x3fffffffc00000000000000 0x1ffffe000000 0x1fff800 : Mask 90) (bitFlag 0x1ff801fc0000) ?_ ?_
  · rw [show sideMask (bitMask 0x3fffffffc00000000000000 0x1ffffe000000 0x1fff800 : Mask 90) (bitFlag 0x1ff801fc0000) false = bitMask 0x3fffffffc00000000000000 0x7fe000000 0x3f800 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node23))
  · rw [show sideMask (bitMask 0x3fffffffc00000000000000 0x1ffffe000000 0x1fff800 : Mask 90) (bitFlag 0x1ff801fc0000) true = bitMask 0x3fffffffc00000000000000 0x1ff800000000 0x1fc0000 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (node46))

end OMA.HalfTangentWitness

open OMA.HalfTangentWitness in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1.H4 := node47
