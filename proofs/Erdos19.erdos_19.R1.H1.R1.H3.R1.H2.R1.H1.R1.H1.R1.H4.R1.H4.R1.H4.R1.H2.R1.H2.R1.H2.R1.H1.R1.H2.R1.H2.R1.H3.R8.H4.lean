import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8

/-! Split the checked low-mask prefixes into smaller ranges. -/

namespace E19InsideTwoLowSmallGroup0

private def keys1 : List (List Nat) := [[168,208]]
private def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 keys1
private def keys2 : List (List Nat) := [[168,336]]
private def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 keys2
private def keys3 : List (List Nat) := [[168,560]]
private def H3 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 keys3
private def keys4 : List (List Nat) := [[168,592]]
private def H4 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 keys4

section

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.H4 := by
  intro h1 h2 h3 h4
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.join (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.join (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.join (h1) h2) h3) h4

end

end E19InsideTwoLowSmallGroup0

namespace E19InsideTwoLowSmallGroup1

/- Verify each continuation of a fixed low-mask prefix. -/

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_208_304_584_1288

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 39]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 208, 304, 584, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 208, 304, 584, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_208_304_584_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_208_560_584_1288

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 17,
  .inl 17,
  .inl 17,
  .inl 17]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 208, 560, 584, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 208, 560, 584, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_208_560_584_1288
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_208_560_776_1096

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  (49135387452933, [(11,0x8148008050080032044004440005102020420880104410040888010120041482000510)]),
  (90975109712778, [(11,0x414800024a000211402004480009104000c21000304420040910010220804028200510)]),
  (98719862139149, [(11,0x548002050400052801004500041104100440804104420040520010120084028008520)]),
  (21007457061650, [(10,0x10052000034100105011001240080481020120200140920010120084028100520)]),
  (5645927533978, [(8,0x805010401240010448010108204040888010140084028004510)]),
  (48622460819871, [(9,0x8014200044901001202010444004110200242104010128001480020510)]),
  (15572010598946, [(8,0x404a00081240008444080110420042101010820104029000520)]),
  (83641703478706, [(3,0x111040804209000510)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 10,
  .inl 10,
  .inl 10,
  .inl 10,
  .inr [.inr (unpackActions [(20,0x2a01500a81800c0060030100102a401200300402a4006003001800c006003004)]), .inl 767, .inl 10, .inl 10, .inr (unpackActions [(16,0xc006003001800c006003010008024006009000800c006003000)]), .inl 767, .inl 10, .inl 10, .inr (unpackActions [(14,0x161800c0002c30000b0c0002e009004800002e009007)]), .inl 767, .inl 83, .inl 83, .inr (unpackActions [(13,0x1800c006003001800c04006008054800c0100a8054)]), .inl 10, .inl 83, .inl 83, .inr (unpackActions [(10,0xbe05f0c006000be18002a401600800b)]), .inl 83, .inl 10, .inl 10, .inl 10, .inl 10, .inl 383, .inl 10, .inl 383, .inl 10, .inl 383, .inl 83, .inl 83, .inl 10],
  .inr [.inr (unpackActions [(20,0xc006003001800c00600301002801400e005003801c00a00d002803400a007002)]), .inl 767, .inr (unpackActions [(17,0x1800c006003001800c00602001003801400e0010028014016005003)]), .inl 767, .inl 103, .inl 103, .inl 103, .inl 103, .inr (unpackActions [(14,0xd01800c001a00d01800c001a00d100680001a2001006)]), .inl 767, .inr (unpackActions [(13,0x680c006000d00680c00602001002034400a00b000)]), .inl 767, .inr (unpackActions [(13,0x1800c006003001800c040006010008034016001005)]), .inl 103, .inr (unpackActions [(10,0x3001800c006003001800c0400e007003)]), .inl 767, .inr (unpackActions [(10,0x3001800c00600300180801c00e006068)]), .inr (unpackActions [(9,0x1800c006003001800c040080d0068)]), .inl 103, .inl 103, .inl 103, .inl 103, .inl 383, .inl 383, .inl 103, .inl 103, .inl 383, .inl 383, .inl 383, .inl 103],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 208, 560, 776, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 208, 560, 776, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_208_560_776_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_208_560_776_1296

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 83,
  .inl 83,
  .inl 83,
  .inl 383,
  .inl 83]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 208, 560, 776, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 208, 560, 776, 1296] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_208_560_776_1296
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_208_560_776_1312

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 208, 560, 776, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 208, 560, 776, 1312] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_208_560_776_1312
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_208_560_776_1344

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 383]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 208, 560, 776, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 208, 560, 776, 1344] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_208_560_776_1344
end

private def splitPlan : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Plan := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x3003008008003060003000044044040040003003003000010010003003010010003003003000004004003003004004),(32,0x8008003008003008180180003060003180003060003180003180003008003008008008008008003003003008008008)]) [
  (304,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x8008008008008008008008008008008008008008063020020020020020000012012010010010010010010000003003),(16,0x8008008008008008020020063063180180063020180008)]) [
    (328,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x3008005020003060003180005005008008003003008008003003008008005005020020003003010010003003010010),(4,0x5008003008)]) []),
    (584,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(30,0x180180063063180180180180063180063180063000028028028028008008008008008008008008020020020020)]) [
      (1288,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal)])]),
  (560,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x18006306318018018006306300000004c04c04804800000b00b008008008008008008063000044044040040000003003),(9,0x180180063063180180180180063)]) [
    (584,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x18001100301100301118018000306000318000306000300004c04c011011003003008008003003008008044044040040)]) [
      (1288,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal)]),
    (776,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(28,0x18018018018018018018018018018018018000000000004c04c04804800000b00b008008008008008008)]) [
      (1096,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal),
      (1296,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal),
      (1312,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal),
      (1344,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal)]),
    (1096,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(18,0xb00b00b00b18018006318000b06300b18000b00b00b00b00b00b)]) []),
    (1288,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0x180180180180180180180180180180180180)]) []),
    (1296,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0x180180180180180180180180180180180180)]) [])]),
  (776,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x180180180180180180180180180180180180180180180000000000008008008008008008008008008008008008008008)]) [
    (1296,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0xb00b00b00b05418018005400b18000b180)]) []),
    (1312,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0x68068068068180180180180068180068180)]) []),
    (1344,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0x6b06b06b06b18018018018006b180180180)]) [])])]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem tails : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 1 [[168,208,304,584,1288],[168,208,560,584,1288],[168,208,560,776,1096],[168,208,560,776,1296],[168,208,560,776,1312],[168,208,560,776,1344]] := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_208_304_584_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_208_560_584_1288.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_208_560_776_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_208_560_776_1296.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_208_560_776_1312.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_208_560_776_1344.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_nil

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem checked : E19InsideTwoLowSmallGroup0.H1 := by
  change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 [[168, 208]]
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec]
  intro xs hx
  obtain rfl := List.mem_singleton.mp hx
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.finish 1 3 [168, 208] splitPlan (by decide +kernel)
  have hc := tails
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec] at hc
  have he : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.keys [168, 208] 3 splitPlan = [[168,208,304,584,1288],[168,208,560,584,1288],[168,208,560,776,1096],[168,208,560,776,1296],[168,208,560,776,1312],[168,208,560,776,1344]] := by decide +kernel
  rw [he]
  exact hc

end E19InsideTwoLowSmallGroup1

namespace E19InsideTwoLowSmallGroup2

/- Verify each continuation of a fixed low-mask prefix. -/

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_336_560_704_776

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  (100781462928770, [(12,0x1005040201404008481000520200444800811044804240005082000c0500030120804028040448)]),
  (50285899975562, [(6,0x10508000308420040900090120804028800448)]),
  (81783048877201, [(4,0x4054000210124004028004448)]),
  (38660217134232, [(4,0x8050800214020014240002448)]),
  (32300576586143, [(5,0x80150020050104010900804028040448)]),
  (91887252019489, [(7,0x95002005200011202004420a0010440404028002448)]),
  (102506445734434, [(3,0x34200104208004448)]),
  (65996621390643, [(3,0x20014800404048010448)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 7,
  .inl 14,
  .inl 14,
  .inr [.inr (unpackActions [(20,0xc006003001800c00600301002802c0060010048004002001000800c016003000)]), .inl 767, .inr (unpackActions [(17,0x1800c006003001800c00602005007800c00200100080040040cf001)]), .inl 767, .inl 102, .inl 102, .inl 102, .inl 102, .inr (unpackActions [(14,0x3001800c006003001800c0401600d0008004002001000)]), .inl 767, .inr (unpackActions [(15,0x6003001800c00600301004801c0020070008004002000067)]), .inl 102, .inl 102, .inl 102, .inr (unpackActions [(12,0xc0019c3000670338600301005802819e001000)]), .inl 767, .inr (unpackActions [(7,0x6000ce180033819c300180)]), .inl 767, .inr (unpackActions [(6,0x3001800c00600300180)]), .inl 102, .inr (unpackActions [(6,0x3001800c00600300180)]), .inl 102, .inl 383, .inl 383, .inl 102, .inl 102, .inl 383, .inl 102, .inl 383, .inl 383],
  .inl 38,
  .inl 38,
  .inl 38,
  .inl 38,
  .inl 38,
  .inl 102,
  .inl 383,
  .inl 38,
  .inl 102,
  .inl 383,
  .inl 38,
  .inl 102,
  .inl 102,
  .inl 38,
  .inl 38]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 336, 560, 704, 776] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 336, 560, 704, 776] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_336_560_704_776
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_336_560_704_1096

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  (13318175917443, [(9,0x414800204820081108001441080109008040880050140204028002520)]),
  (15603637331461, [(6,0x14c00801084000c1104010221004028010520)]),
  (58380115034898, [(3,0x50240084028100520)])]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 16,
  .inl 16,
  .inl 16,
  .inl 14,
  .inl 14,
  .inr [.inr (unpackActions [(18,0x3c01e0c0060003c1800c0400003c01e800807a001000800c006005000)]), .inl 767, .inl 14, .inl 14, .inr (unpackActions [(18,0x2201107403a03000110c04000022011800c0000230008004002003001)]), .inl 767, .inl 14, .inl 14, .inl 230, .inl 230, .inr (unpackActions [(15,0x6003000e7073860030001e00f039e000011008c00200000f)]), .inl 14, .inl 14, .inl 14, .inl 16, .inl 16, .inl 16, .inl 230, .inl 14, .inl 14, .inl 14, .inl 14, .inl 383, .inl 14, .inl 383, .inl 14, .inl 230, .inl 14, .inl 16, .inl 14],
  .inl 383,
  .inl 383,
  .inl 383,
  .inl 16,
  .inl 383,
  .inl 16,
  .inl 16,
  .inl 16,
  .inl 383]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 336, 560, 704, 1096] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 336, 560, 704, 1096] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_336_560_704_1096
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_336_560_704_1168

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 39,
  .inl 39,
  .inl 39,
  .inl 206,
  .inl 383,
  .inl 383,
  .inl 230,
  .inl 383,
  .inl 230,
  .inl 383,
  .inl 383,
  .inl 230,
  .inl 230]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 336, 560, 704, 1168] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 336, 560, 704, 1168] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_336_560_704_1168
end

section
/- Check one normalized low-mask-first terminal. -/

namespace E19InsideTwoLowPart_168_336_560_704_1288

private def words : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => data % (2^13) :: words n (data >>> 13)

private def unpackActions (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (n,data) => words n data

private def tables : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Palette := [
  ]
private def steps : List OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.StartStep := [
  .inl 383,
  .inl 383,
  .inl 230,
  .inl 383,
  .inl 230,
  .inl 383,
  .inl 383,
  .inl 230,
  .inl 230]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
theorem tail : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.mixed_path_spec 1 0 [168, 336, 560, 704, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.verified [168, 336, 560, 704, 1288] tables steps (by decide +kernel)

end E19InsideTwoLowPart_168_336_560_704_1288
end

private def splitPlan : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Plan := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x8008008008007007007008008008007007008008007007007007060020020020007007007000010010007007010010),(22,0x7008007008007008007020007060007180007007060020007180007007007007)]) [
  (560,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x18006706718018018006706702f02f00000002802800000f00f008008008008008008067027027000020020011007007),(9,0x67180067067180180067180067)]) [
    (704,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(31,0xe70e70e71801801800e71800e71801801800e700002f02f00002802800000f00f008008008008008008000027027)]) [
      (776,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal),
      (1096,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal),
      (1168,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal),
      (1288,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.terminal)]),
    (1096,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(18,0xf00f00f00f06718001101100f00f06818000f00f00f00f00f00f)]) []),
    (1168,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(16,0x28028028028180180180180028028180180028028028028)]) []),
    (1216,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(16,0xef0ef0ef0ef1801801801800ef18018018006702f02f02f)]) [])])]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem tails : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 1 [[168,336,560,704,776],[168,336,560,704,1096],[168,336,560,704,1168],[168,336,560,704,1288]] := by
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_336_560_704_776.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_336_560_704_1096.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_336_560_704_1168.tail ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_push E19InsideTwoLowPart_168_336_560_704_1288.tail ?_
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_nil

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem checked : E19InsideTwoLowSmallGroup0.H2 := by
  change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 [[168, 336]]
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec]
  intro xs hx
  obtain rfl := List.mem_singleton.mp hx
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.finish 1 3 [168, 336] splitPlan (by decide +kernel)
  have hc := tails
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec] at hc
  have he : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.keys [168, 336] 3 splitPlan = [[168,336,560,704,776],[168,336,560,704,1096],[168,336,560,704,1168],[168,336,560,704,1288]] := by decide +kernel
  rw [he]
  exact hc

end E19InsideTwoLowSmallGroup2

namespace E19InsideTwoLowSmallGroup3

/- Check that this low-mask prefix has no depth-five continuation. -/

private def splitPlan : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Plan := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x1118000000001108804c04c011011011011011011011011008008008008008008000080035035000020020011011011),(16,0x180011011011011011180180011011180180180180180180)]) [
  (704,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x1118001118018018018018001118012212201100004c04c011011011011011011011008008008008008008000035035),(5,0x180011011011011)]) [
    (776,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(30,0x800800c00c0180180080080080080180180080080035035035044011011011011011011008008008008008008)]) []),
    (1288,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0x180180180180180180180180180180180180)]) [])]),
  (832,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x1801801801801801801801801801801801801800d509500004c04c126011011011011011011011008008008008008008),(2,0x180180)]) [
    (1288,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(12,0xac0d50ac0ac0ac0ac1800ac1800ac180180)]) [])]),
  (1312,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(15,0x110110110110f514c0110110e81800e80e8180011180)]) []),
  (1344,OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(15,0x11011011011180180011011180180180180180011180)]) [])]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem checked : E19InsideTwoLowSmallGroup0.H3 := by
  change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 [[168, 560]]
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec]
  intro xs hx
  obtain rfl := List.mem_singleton.mp hx
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.finish 1 3 [168, 560] splitPlan (by decide +kernel)
  have he : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.keys [168, 560] 3 splitPlan = [] := by decide +kernel
  intro ys hy
  simp [he] at hy

end E19InsideTwoLowSmallGroup3

namespace E19InsideTwoLowSmallGroup4

/- Check that this low-mask prefix has no depth-five continuation. -/

private def splitPlan : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.Plan := OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.branch (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.unpack 12 [(32,0x180180060180013180013060013028028028013013013013008008008008008008008008008008060020020020020020),(12,0x180013013013013013180180013013060060)]) []

set_option maxRecDepth 28000 in
set_option maxHeartbeats 65000000 in
private theorem checked : E19InsideTwoLowSmallGroup0.H4 := by
  change Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec 4 [[168, 592]]
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.range_spec]
  intro xs hx
  obtain rfl := List.mem_singleton.mp hx
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.finish 1 3 [168, 592] splitPlan (by decide +kernel)
  have he : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.keys [168, 592] 3 splitPlan = [] := by decide +kernel
  intro ys hy
  simp [he] at hy

end E19InsideTwoLowSmallGroup4

private theorem E19InsideTwoLowSmallGroup0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.H4 := E19InsideTwoLowSmallGroup0.main E19InsideTwoLowSmallGroup1.checked E19InsideTwoLowSmallGroup2.checked E19InsideTwoLowSmallGroup3.checked E19InsideTwoLowSmallGroup4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R8.H4 := E19InsideTwoLowSmallGroup0.checked
