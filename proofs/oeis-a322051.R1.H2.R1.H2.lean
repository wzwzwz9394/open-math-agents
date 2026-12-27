import OMAReductions.R_oeis_a322051_R1_H2_R1

-- Credit: @thematthewdunlop-cpu

/-!
## Accessible boundary of the knight automaton

It suffices to work around the tip (2T,T) and then use symmetries.
Write u = 2T-x and v = T-y. The proposed set of accessible sites has
a narrow inward fringe. To check the condition next to this set, we
only need two strips from the old generation. For each time t we store
occupation along lines indexed by y, in the first 11 layers of 2t-x
and the first 5 layers of 3t-x-y. These strips evolve autonomously
because the two deficits cannot decrease along a knight path.

The tables below are finite certificates for the two strip evolutions.
They describe 16 by 16 blocks (time by y), each cell a bit vector.
We verify the initial row, closure of adjacent blocks under doubling,
and the update at every site of every allowed context, including across
block boundaries. Induction on time then identifies every bit with
membership in gen t. The last rows at dyadic times have only a few
possible phases. Evaluating the two strips in these phases checks the
same set of accessible sites at T and at 2T.
-/

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H2_R1

namespace KnightStrip

private abbrev Cell := ℤ × ℤ

private def moves : List Cell :=
  [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]

private def width (e : Bool) : ℕ := if e then 5 else 11

private def speed (e : Bool) : ℕ := if e then 3 else 2

private def extra (e : Bool) (y : ℤ) : ℤ := if e then y else 0

private def offset (e : Bool) (d : Cell) : ℕ := ((speed e : ℤ) + d.1 + extra e d.2).toNat

private def hits (e : Bool) (v : ℤ → ℕ) : List Cell → ℕ × ℕ
  | [] => (0,0)
  | d :: ds =>
    let c := v d.2 <<< offset e d
    let t := hits e v ds
    (c ||| t.1, (c &&& t.1) ||| t.2)

private def step (e : Bool) (v : ℤ → ℕ) : ℕ :=
  let z := hits e v moves
  ((v 0 <<< speed e) ||| (z.1 ^^^ z.2)) % 2^(width e)

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- A block contains 16 times and 16 lateral positions. At each site
we store the occupation bits across the width of the strip. -/
private def tile : Bool → List ℕ
  | false => [
    0x0,
    0x80000200000800002000008000020000080000200000201000800002010008000020100080000201000800008804022000088040220000880402200008804022000022090088400220900880002209008840022090088000088a4222100888a4222000888a4222100888a4022000,
    0x200200a01a02a03a0aa0ba0aa4ba000000000000000000040000040200040800a4220104000000000000000000000000080080400200a808804000000000000000000000000000000010080000200010000000000000000000000000000200200a01000800000000000000000000000000000000004000004020000000000000000000000000000000000000000080080400000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200200a01a02a03a0aa0ba0aa4ba000000000000000000040000040200040800a4220104000000000000000000000000080080400200a808804000000000000000000000000000000010080000200010000000000000000000000000000200200a010008000000000000000000000000000000000040000040200000000000000000000000000000000000000000800804000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000200000800002000008000020000080000200000201000800002010008000020100080000201000800008804022000088040220000880402200008804022000022090088400220900880002209008840022090088000088a4222100888a4222000888a4222100888a4022000,
    0x2229288a40a232908880022329288a40a22290088000008a4a2690a88ca620000880ca6a26902888a400000800a28289a42a2b2888400220b28a89a40a2a2a00000001a80084690a8ac222100888ac22a469821a8200000000aa20211a82aab288a40a23ab28a91aa09aa080000000000000448008a6a2690a88ca6200448804022000000000200200a01a2aa8ba4aa2b28884002209008800000080080680a80e82a82e9aa8ac222100888a4222000000a00201a02a0ba0aa4ba2aaab288a40a232908880000000000440000a4220104880aa4a2690a88ca6200000000000000000028088040a20aa8289a42a2b28884000000000000000000000010001a80084690a8ac2221000000000000000000000000000aa20211a82aab288a400000000000000000000000000000000448008a6a2690000000000000000000000000000200200a01a2aa8ba4000000000000000000000080080280680a80e82a82e9,
    0x2229288a40a232908880022329288a40a22290088000008a4a2690a88ca620000880ca6a26902888a400000800a28289a42a2b2888400220b28a89a40a2a2a00000001a80084690a8ac222100888ac22a469821a8200000000aa20211a82aab288a40a23ab28a91aa09aa080000000000000448008a6a2690a88ca6200448804022000000000200200a01a2aa8ba4aa2b28884002209008800000080080680a80e82a82e9aa8ac222100888a4222000000a00201a02a0ba0aa4ba2aaab288a40a232908880000000000440000a4220104880aa4a2690a88ca6200000000000000000028088040a20aa8289a42a2b28884008000020000080000200010801a82084698a8ac2221002010008000020100080000201aa28211aa2bab288a40880402200008804022000088040220044880ca6a2690220900884002209008800022090088400220b2aa8ba4088a4222100888a4222000888a4222100888ac2aa2e9,
    0x2229288a40a232908880022329288a40a22290088000008a4a2690a88ca620000880ca6a26902888a400000800a28289a42a2b2888400220b28a89a40a2a2a00000801a82084698a8ac222100888ac02a469021a8000000201aa28211aa2bab288a40a22ab20a91a808aa00000088040220044880ca6a2690a888a6000440000000000022090088400220b2aa8ba4aa3a2a8020080000000000888a4222100888ac2aa2e9aa0e82a06802008000000022329288a40a22ab0aacba2a8ba0a81a0080a0000000880ca6a2690288aa620104880a400044000000000000220b28a89a40a2aaa880402202800000000000000000888ac02a469021a80000100000000000000000000000a22ab20a91a808aa0000000000000000000000000000a888a600044000000000000000000000000000000000aa3a2a80200800000000000000000000000000000000aa0e82a0680a00802000000000000000000000000000,
    0x2229288a40a232908880022329288a40a22290088000008a4a2690a88ca620000880ca6a26902888a400000800a28289a42a2b2888400220b28a89a40a2a2a00000801a82084698a8ac222100888ac02a469021a8000000201aa28211aa2bab288a40a22ab20a91a808aa00000088040220044880ca6a2690a888a6000440000000000022090088400220b2aa8ba4aa3a2a8020080000000000888a4222100888ac2aa2e9aa0e82a06802008000000022329288a40a22ab0aacba2a8ba0a81a0080a0000000880ca6a2690288aa620104880a400044000000000000220b28a89a40a2aaa880402202800000000000000000888ac22a469821a82000108000020000080000200000a23ab28a91aa09aa0800002010008000020100080000a88ca620044880402200008804022000088040220000aa2b2888400220900880002209008840022090088000aa8ac222100888a4222000888a4222100888a4022000,
    0x2229288a40a232908880022329288a40a22ab0aacba0008a4a2690a88ca620000880ca6a2690288aa620104800a28289a42a2b2888400220b28a89a40a2aa888040801a82084698a8ac222100888ac02a469820a8200010201aa28211aa2bab288a40a22ab20ab1aa09aa08000088040220044880ca6a2690a888a6000440004020000022090088400220b2aa8ba4aa3a2a8020080080080400888a4222100888ac2aa2e9aa0e82a06802008000010022329288a40a22ab0aacba2a8ba0a81a0080a0000000880ca6a2690288aa620104880a400044000000000000220b28a89a40a2aaa880402202800000000000000000888ac02a469021a80000100000000000000000000000a22ab20a91a808aa0000000000000000000000000000a888a600044000000000000000000000000000000000aa3a2a80200800000000000000000000000000000000aa0e82a0680a00802000000000000000000000000000,
    0x2229288a40a232908880022329288a40a22ab0aacba0008a4a2690a88ca620000880ca6a2690288aa620104800a28289a42a2b2888400220b28a89a40a2aa888040801a82084698a8ac222100888ac02a469820a8200010201aa28211aa2bab288a40a22ab20ab1aa09aa08000088040220044880ca6a2690a888a6000440004020000022090088400220b2aa8ba4aa3a2a8020080080080400888a4222100888ac2aa2e9aa0e82a06802008000010022329288a40a22ab0aacba2a8ba0a81a0080a0000000880ca6a2690288aa620104880a400044000000000000220b28a89a40a2aa8880402202800000000000000000888ac22a469020a80000100000000000000000000000223ab28ab1a808aa00000000000000000000000000000884a4000440000000000000000000000000000000000220280000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2229288a40a232908880022329288a40a22ab0aacba0008a4a2690a88ca620000880ca6a2690288aa620104800a28289a42a2b2888400220b28a89a40a2aa888040801a82084698a8ac222100888ac02a469820a8200010201aa28211aa2bab288a40a22ab20ab1aa09aa08000088040220044880ca6a2690a888a6000440004020000022090088400220b2aa8ba4aa3a2a8020080080080400888a4222100888ac2aa2e9aa0e82a06802008000010022329288a40a22ab0aacba2a8ba0a81a0080a0000000880ca6a2690288aa620104880a400044000000000000220b28a89a40a2aaa880402202800000000000000000888ac22a469821a82000108000020000080000200000a23ab28a91aa09aa0800002010008000020100080000a88ca620044880402200008804022000088040220000aa2b2888400220900880002209008840022090088000aa8ac222100888a4222000888a4222100888a4022000,
    0x2a8ba2a83a0a81a02802008000000000000000000000880a4200040800400004000000000000000000000000220a808040020080000000000000000000000000000080000200100000000000000000000000000000000000201002802008000000000000000000000000000000008004000040000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2a8ba2a83a0a81a02802008000000000000000000000880a4200040800400004000000000000000000000000220a8080400200800000000000000000000000000000800002001000000000000000000000000000000000002010028020080000000000000000000000000000000080040000400000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000200000800002000008000020000080000200000201000800002010008000020100080000201000800008804022000088040220000880402200008804022000022090088400220900880002209008840022090088000088a4222100888a4222000888a4222100888a4022000,
    0x2aaab288a40a232908880022329288a40a2229008800880aa4a2690a88ca620000880ca6a26902888a400000220aa8289a42a2b2888400220b28a89a40a2a2a00000800a82084690a8ac222100888ac22a469821a8200000201aa28231a82aab288a40a23ab28a91aa09aa080000800400000448008a6a2690a88ca6200448804022000020080200200a01a2aa8ba4aa2b28884002209008800000080080680a80e82a82e9aa8ac222100888a4222000000a00201a02a0ba0aa4ba2aaab288a40a232908880000000000440000a4220104880aa4a2690a88ca6200000000000000000028088040220aa8289a42a2b28884000000000000000000000010000a80084698a8ac2221000000000000000000000000000aa20231aa2bab0888400000000000000000000000000000000440004a4220100000000000000000000000000000000000000280880400000000000000000000000000000000000000000001,
    0x2aaab288a40a232908880022329288a40a2229008800880aa4a2690a88ca620000880ca6a26902888a400000220aa8289a42a2b2888400220b28a89a40a2a2a00000800a82084690a8ac222100888ac22a469821a8200000201aa28231a82aab288a40a23ab28a91aa09aa080000800400000448008a6a2690a88ca6200448804022000020080200200a01a2aa8ba4aa2b28884002209008800000080080680a80e82a82e9aa8ac222100888a4222000000a00201a02a0ba0aa4ba2aaab288a40a232908880000000000440000a4220104880aa4a2690a88ca6200000000000000000028088040a20aa8289a42a2b28884000000000000000000000010001a80084690a8ac2221000000000000000000000000000aa20211a82aab288a400000000000000000000000000000000448008a6a2690000000000000000000000000000200200a01a2aa8ba4000000000000000000000080080280680a80e82a82e9,
    0x2aaab288a40a232908880022329288a40a2229008800880aa4a2690a88ca620000880ca6a26902888a400000220aa8289a42a2b2888400220b28a89a40a2a2a00000800a82084690a8ac222100888ac22a469821a8200000201aa28231a82aab288a40a23ab28a91aa09aa080000800400000448008a6a2690a88ca6200448804022000020080200200a01a2aa8ba4aa2b28884002209008800000080080680a80e82a82e9aa8ac222100888a4222000000a00201a02a0ba0aa4ba2aaab288a40a232908880000000000440000a4220104880aa4a2690a88ca6200000000000000000028088040a20aa8289a42a2b28884008000020000080000200010801a82084698a8ac2221002010008000020100080000201aa28211aa2bab288a40880402200008804022000088040220044880ca6a2690220900884002209008800022090088400220b2aa8ba4088a4222100888a4222000888a4222100888ac2aa2e9]
  | true => [
    0x0,
    0x42108421084210842108,
    0x80000000000000000000040000000000000000002400000000000000000000000000000000000000,
    0x80000000000000000000040000000000000000002400000000000000000002108421084210842108,
    0x80000000000000000000040000000000000000002400000000000000000040000000000000000000,
    0x542daf6bdaf6bdaf6bd00011025010250102501000000162825628256280000000001021094000100000000000542dae0800000000000000110250000000000000000001628000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x542daf6bdaf6bdaf6bd00011025010250102501000000162825628256280000000001021094000100000000000542dae0800000000000000110250000000000000000001628000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042108421084210842108,
    0x542daf6bdaf6bdaf6bd00011025010250102501000000162825628256280000000001021094000100000000000542dae0800000000000000110250000000000000000001628000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000040000000000000000002400000000000000000002108421084210842108,
    0x542daf6bdaf6bdaf6bd00011025010250102501000000162825628256280000000001021094000100000000000542dae0800000000000000110250000000000000000001628000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000040000000000000000002400000000000000000040000000000000000000,
    0xae0808000000000000000250004000000000000025628240000000000000021094000000000000008542dae08080000000000401102500040000000024000016282400000000021084210940000000000542daf6bdae0808000000011025010250004000000000162825628240000000000001021094000000000000000542dae080000000000000011025000000000000000000162800000000000000000001,
    0xae0808000000000000000250004000000000000025628240000000000000021094000000000000008542dae08080000000000401102500040000000024000016282400000000021084210940000000000542daf6bdae0808000000011025010250004000000000162825628240000000000001021094000000000000000542dae080000000000000011025000000000000000000162842108421084210842109,
    0xae0808000000000000000250004000000000000025628240000000000000021094000000000000008542dae08080000000000401102500040000000024000016282400000000021084210940000000000542daf6bdae0808000000011025010250004000000000162825628240000000000001021094000080000000000542dae080040000000000011025002400000000000000162802108421084210842109,
    0xaf6bdaf6bdaf6bdaf6bd0250102501025010250125628256282562825628021094000102109400018542dae0808542dae0800401102500040110250024000016282400001628021084210940000000010542daf6bdae0808000000011025010250004000000000162825628240000000000001021094000000000000000542dae080000000000000011025000000000000000000162800000000000000000001,
    0xaf6bdaf6bdaf6bdaf6bd0250102501025010250125628256282562825628021094000102109400018542dae0808542dae0800401102500040110250024000016282400001628021084210940000000010542daf6bdae0808000000011025010250004000000000162825628240000000000001021094000080000000000542dae080040000000000011025002400000000000000162802108421084210842109,
    0xaf6bdaf6bdaf6bdaf6bd0250102501025010250125628256282562825628021094000102109400018542dae0808542dae0800401102500040110250024000016282400001628021084210940000000010542daf6bdae0808000000011025010250004000000000162825628240000000000001021094000080000000000542dae080040000000000011025002400000000000000162840000000000000000001]

private def subTile : Bool → List Quad
  | false => [
    (0, 0, 0, 0),
    (1, 1, 0, 0),
    (0, 0, 2, 0),
    (1, 1, 2, 0),
    (14, 2, 7, 4),
    (15, 3, 7, 4),
    (11, 8, 6, 5),
    (12, 10, 6, 5),
    (11, 8, 8, 5),
    (11, 9, 8, 5),
    (12, 10, 8, 5),
    (0, 0, 0, 11),
    (1, 1, 0, 11),
    (13, 2, 7, 14),
    (14, 2, 7, 14),
    (15, 3, 7, 14)]
  | true => [
    (0, 0, 0, 0),
    (1, 1, 0, 0),
    (0, 2, 0, 0),
    (1, 3, 0, 0),
    (0, 4, 0, 0),
    (0, 0, 12, 5),
    (1, 1, 12, 5),
    (1, 3, 12, 5),
    (0, 4, 12, 5),
    (9, 5, 4, 11),
    (10, 6, 4, 11),
    (10, 7, 4, 11),
    (9, 5, 14, 13),
    (10, 7, 14, 13),
    (9, 8, 14, 13)]

private def config : Bool → List Quad
  | false => [
    (0, 0, 0, 0),
    (0, 0, 11, 11),
    (0, 11, 8, 8),
    (0, 11, 9, 8),
    (1, 1, 1, 0),
    (1, 1, 12, 11),
    (1, 12, 10, 8),
    (2, 0, 0, 2),
    (2, 11, 8, 6),
    (3, 1, 1, 2),
    (3, 12, 10, 6),
    (4, 6, 5, 1),
    (5, 7, 4, 1),
    (5, 7, 14, 12),
    (6, 5, 7, 1),
    (7, 4, 6, 1),
    (7, 14, 2, 10),
    (8, 5, 7, 3),
    (8, 15, 3, 7),
    (9, 13, 2, 7),
    (10, 14, 2, 7),
    (11, 8, 5, 15),
    (11, 8, 15, 5),
    (11, 9, 13, 5),
    (12, 10, 14, 5),
    (13, 2, 0, 14),
    (14, 2, 0, 14),
    (14, 2, 11, 4),
    (15, 3, 1, 14),
    (15, 3, 12, 4)]
  | true => [
    (0, 0, 0, 0),
    (0, 0, 0, 5),
    (0, 0, 2, 0),
    (0, 0, 4, 0),
    (0, 0, 4, 5),
    (0, 2, 9, 0),
    (0, 4, 10, 0),
    (0, 4, 10, 5),
    (0, 4, 11, 0),
    (1, 1, 1, 0),
    (1, 1, 1, 5),
    (1, 1, 3, 0),
    (1, 3, 9, 0),
    (1, 3, 9, 5),
    (2, 9, 5, 4),
    (3, 9, 5, 4),
    (4, 10, 6, 4),
    (4, 10, 7, 4),
    (4, 11, 12, 4),
    (4, 11, 12, 8),
    (4, 11, 14, 4),
    (5, 0, 0, 9),
    (5, 0, 0, 12),
    (5, 0, 4, 12),
    (5, 4, 11, 9),
    (6, 1, 1, 12),
    (6, 1, 3, 12),
    (7, 9, 5, 14),
    (7, 9, 8, 14),
    (8, 10, 7, 14),
    (9, 5, 0, 11),
    (9, 5, 0, 13),
    (9, 8, 10, 13),
    (10, 6, 1, 11),
    (10, 7, 9, 11),
    (10, 7, 9, 13),
    (11, 12, 5, 10),
    (11, 14, 13, 10),
    (12, 5, 0, 3),
    (12, 5, 0, 7),
    (12, 5, 4, 7),
    (13, 12, 5, 1),
    (13, 14, 13, 1),
    (14, 13, 12, 1),
    (14, 13, 12, 6),
    (14, 13, 14, 1),
    (14, 13, 14, 6)]

private def part (e : Bool) (k a b : ℕ) : ℕ :=
  let p := (subTile e)[k]?.getD (0,0,0,0)
  if a = 0 then (if b = 0 then p.1 else p.2.1)
  else if b = 0 then p.2.2.1 else p.2.2.2

private def seed (e : Bool) (j : ℤ) : ℕ :=
  if j = -2 then (if e then 0 else 11)
  else if j = -1 then (if e then 2 else 9)
  else if j = 0 then (if e then 9 else 13)
  else if j = 1 then (if e then 5 else 2)
  else 0

private def block (e : Bool) (t : ℕ) (j : ℤ) : ℕ :=
  if t = 0 then seed e j
  else part e (block e (t/2) (j/2)) (t%2) (j%2).toNat
termination_by t
decreasing_by omega

private lemma split_seed (e : Bool) (j : ℤ) (b : ℕ) (hb : b ≤ 1) :
    seed e (2*j+b) = part e (seed e j) 0 b := by
  have zero (i : ℤ) (hi : i < -2 ∨ 1 < i) : seed e i = 0 := by
    unfold seed
    split_ifs <;> omega
  by_cases hj : j < -2 ∨ 1 < j
  · rw [zero _ (by omega), zero j hj]
    interval_cases b <;> cases e <;> decide
  have hmin : -2 ≤ j := by omega
  have hmax : j ≤ 1 := by omega
  interval_cases j <;> interval_cases b <;> cases e <;> decide

private lemma subdivide (e : Bool) (t : ℕ) (j : ℤ) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    block e (2*t+a) (2*j+b) = part e (block e t j) a b := by
  rw [block]
  split
  · have ht : t = 0 := by omega
    have az : a = 0 := by omega
    subst t a
    rw [block, if_pos rfl]
    exact split_seed e j b hb
  · rw [show (2*t+a)/2=t by omega,show (2*j+b)/2=j by omega,
        show (2*t+a)%2=a by omega,show ((2*j+b)%2).toNat=b by omega]

private def context (e : Bool) (t : ℕ) (j : ℤ) : Quad :=
  (block e t (j-1),block e t j,block e t (j+1),block e (t+1) j)

private def refineQuad (e : Bool) (q : Quad) (a b : ℕ) : Quad :=
  let f := part e
  (if b = 0 then f q.1 a 1 else f q.2.1 a 0,
   f q.2.1 a b,
   if b = 0 then f q.2.1 a 1 else f q.2.2.1 a 0,
   if a = 0 then f q.2.1 1 b else f q.2.2.2 0 b)

private lemma refine_context (e : Bool) (t : ℕ) (j : ℤ) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    context e (2*t+a) (2*j+b) = refineQuad e (context e t j) a b := by
  have dec (u : ℕ) (v : ℤ) (k l : ℕ) (hk : k ≤ 1) (hl : l ≤ 1) (s : ℕ) (z : ℤ)
      (hs : s = 2*u+k) (hz : z = 2*v+l) :
      block e s z = part e (block e u v) k l := hs ▸ hz ▸ subdivide e u v k l hk hl
  unfold context refineQuad
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · split <;> apply dec <;> omega
  · exact subdivide e t j a b ha hb
  · split <;> apply dec <;> omega
  · dsimp only
    split <;> apply dec <;> omega

set_option maxRecDepth 4096 in
private theorem closed_rule : ∀ e : Bool, ∀ q ∈ config e, ∀ a ∈ List.range 2,
    ∀ b ∈ List.range 2, refineQuad e q a b ∈ config e := by
  decide +kernel

private lemma allowed (e : Bool) (t : ℕ) (j : ℤ) : context e t j ∈ config e := by
  induction t using Nat.strong_induction_on generalizing j with
  | h t ih =>
    by_cases ht : t = 0
    · subst t
      have eq (z : ℤ) : block e 0 z = seed e z := by rw [block,if_pos rfl]
      rw [context,eq,eq,eq,block,if_neg (by decide),show (0+1)/2 = (0:ℕ) by decide,eq]
      by_cases hj : j < -4 ∨ 3 < j
      · have zero (i : ℤ) (hi : i < -2 ∨ 1 < i) : seed e i = 0 := by
          unfold seed
          split_ifs <;> omega
        rw [zero (j-1) (by omega),zero j (by omega),zero (j+1) (by omega),zero (j/2) (by omega)]
        have h : (j%2).toNat ≤ 1 := by omega
        interval_cases (j%2).toNat <;> cases e <;> decide
      have hmin : -4 ≤ j := by omega
      have hmax : j ≤ 3 := by omega
      interval_cases j <;> cases e <;> decide
    have ha : t%2 ≤ 1 := by omega
    have hb : (j%2).toNat ≤ 1 := by omega
    have h := refine_context e (t/2) (j/2) (t%2) (j%2).toNat ha hb
    rw [show 2*(t/2)+t%2=t by omega,show 2*(j/2)+((j%2).toNat:ℤ)=j by omega] at h
    rw [h]
    exact closed_rule e _ (ih (t/2) (by omega) (j/2)) _ (List.mem_range.mpr (by omega)) _
      (List.mem_range.mpr (by omega))

private def readBlock (e : Bool) (k i j : ℕ) : ℕ :=
  (((tile e)[k]?.getD 0) >>> (width e * (16*i+j))) % 2^(width e)

private def getNbr (e : Bool) (q : Quad) (i j : ℕ) (dy : ℤ) : ℕ :=
  let a := (j : ℤ) + dy
  if a < 0 then readBlock e q.1 i (a+16).toNat
  else if a ≥ 16 then readBlock e q.2.2.1 i (a-16).toNat
  else readBlock e q.2.1 i a.toNat

private def nextRow (e : Bool) (q : Quad) (i j : ℕ) : ℕ :=
  if i < 15 then readBlock e q.2.1 (i+1) j else readBlock e q.2.2.2 0 j

private def checkStep (e : Bool) (q : Quad) : Bool :=
  (List.range 16).all fun i => (List.range 16).all fun j =>
    nextRow e q i j == step e (getNbr e q i j)


private lemma splitChecks (e : Bool) (qs : List Quad)
    (first : (qs.take 5).all (checkStep e) = true)
    (rest : (qs.drop 5).all (checkStep e) = true) :
    qs.all (checkStep e) = true := by
  have h := congrArg (List.all · (checkStep e)) (List.take_append_drop 5 qs)
  rw [← h, List.all_append,first,rest]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem verified_step : ∀ e : Bool, (config e).all (checkStep e) = true := by
  intro e
  cases e
  · apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    decide +kernel
  · apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    apply splitChecks
    · decide +kernel
    decide +kernel

private def value (e : Bool) (t : ℕ) (y : ℤ) : ℕ :=
  readBlock e (block e (t/16) (y/16)) (t%16) (y%16).toNat

private lemma value_zero (e : Bool) (y : ℤ) :
    value e 0 y = if y = 0 then 1 else 0 := by
  have h : ∀ b : Bool, ∀ k ∈ List.range 16, ∀ z ∈ ([-3,-2,-1,0,1,2] : List ℤ),
      readBlock b (seed b z) 0 k = if z = 0 ∧ k = 0 then 1 else 0 := by
    decide +kernel
  have heq : (y = 0) ↔ (y/16 = 0 ∧ (y%16).toNat = 0) := by omega
  unfold value
  rw [block,if_pos (by decide)]
  simp only [heq]
  by_cases hj : y/16 < -2 ∨ 1 < y/16
  · have hz : seed e (y/16) = 0 := by unfold seed; split_ifs <;> omega
    rw [hz,if_neg (by omega)]
    cases e <;> simp [readBlock,tile]
  exact h e _ (List.mem_range.mpr (by omega)) _ (by simp only [List.mem_cons,List.not_mem_nil]; omega)

private lemma value_nbr (e : Bool) (t : ℕ) (y dy : ℤ) (h : -2 ≤ dy ∧ dy ≤ 2) :
    value e t (y+dy) =
      getNbr e (context e (t/16) (y/16)) (t%16) (y%16).toNat dy := by
  simp only [value,getNbr,context]
  split_ifs
  · rw [show (y+dy)/16=y/16-1 by omega,
      show ((y+dy)%16).toNat = (((y%16).toNat : ℤ)+dy+16).toNat by omega]
  · rw [show (y+dy)/16=y/16+1 by omega,
      show ((y+dy)%16).toNat = (((y%16).toNat : ℤ)+dy-16).toNat by omega]
  · rw [show (y+dy)/16=y/16 by omega,
      show ((y+dy)%16).toNat = (((y%16).toNat : ℤ)+dy).toNat by omega]

private lemma value_next (e : Bool) (t : ℕ) (y : ℤ) :
    value e (t+1) y =
      nextRow e (context e (t/16) (y/16)) (t%16) (y%16).toNat := by
  simp only [value,nextRow,context]
  split
  · rw [show (t+1)/16=t/16 by omega,show (t+1)%16=t%16+1 by omega]
  · rw [show (t+1)/16=t/16+1 by omega,show (t+1)%16=0 by omega]

private lemma step_congr (e : Bool) (f g : ℤ → ℕ)
    (h : ∀ i, -2 ≤ i ∧ i ≤ 2 → f i = g i) : step e f = step e g := by
  have hh : ∀ l : List Cell, (∀ d ∈ l, -2 ≤ d.2 ∧ d.2 ≤ 2) → hits e f l = hits e g l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons a l ih =>
      intro hl
      rw [hits,hits,ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)),h _ (hl a (by simp))]
  unfold step
  rw [hh moves (by decide),h 0 (by decide)]

private lemma evolve (e : Bool) (t : ℕ) (y : ℤ) :
    value e (t+1) y = step e (fun dy => value e t (y+dy)) := by
  have h := List.all_eq_true.mp (verified_step e) _ (allowed e (t/16) (y/16))
  have h' := List.all_eq_true.mp h (t%16) (List.mem_range.mpr (by omega))
  have h'' := List.all_eq_true.mp h' (y%16).toNat (List.mem_range.mpr (by omega))
  rw [value_next,eq_of_beq h'']
  exact step_congr e _ _ (fun i hi => (value_nbr e t y i hi).symm)

private lemma scan (e : Bool) (v : ℤ → ℕ) (i : ℕ) (ds : List (ℤ × ℤ)) :
    let k := (ds.filter fun d => (v d.2 <<< offset e d).testBit i).length
    ((hits e v ds).1.testBit i = true ↔ 1 ≤ k) ∧ ((hits e v ds).2.testBit i = true ↔ 2 ≤ k) := by
  dsimp only
  induction ds with
  | nil => simp [hits]
  | cons d ds ih =>
    simp only [hits, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
      List.filter_cons, ih.1, ih.2]
    cases (v d.2 <<< offset e d).testBit i <;> simp
    omega

private lemma single (e : Bool) (v : ℤ → ℕ) (i : ℕ) :
    ((hits e v moves).1 ^^^ (hits e v moves).2).testBit i = true ↔
      ∃! d, d ∈ knight ∧ (v d.2 <<< offset e d).testBit i = true := by
  let F := fun d => (v d.2 <<< offset e d).testBit i
  have h : (moves.filter F).toFinset = knight.filter (fun d => F d = true) := by
    have hl : moves.toFinset = knight := by decide
    rw [← hl]
    ext d
    simp
  have hn : (moves.filter F).Nodup := (by decide : moves.Nodup).filter _
  have he : (moves.filter F).length = 1 ↔ ∃! d, d ∈ knight ∧ F d = true := by
    rw [← List.toFinset_card_of_nodup hn, h, card_eq_one_iff_existsUnique]
    simp only [mem_filter]
  rw [← he, Nat.testBit_xor]
  have logic (a c : Bool) (k : ℕ) (h : (a = true ↔ 1 ≤ k) ∧ (c = true ↔ 2 ≤ k)) :
      (a ^^ c) = true ↔ k = 1 := by
    cases a <;> cases c <;> simp at h ⊢ <;> omega
  exact logic _ _ _ (scan e v i moves)

private lemma move_iff (p : Cell) (P : Cell → Prop) :
    (∃! q, q ∈ nbrs p ∧ P q) ↔ (∃! d, d ∈ knight ∧ P (p+d)) := by
  constructor
  · rintro ⟨q, ⟨hq,hP⟩, hu⟩
    refine ⟨q-p, ⟨knight_diff.mp hq, by rwa [add_sub_cancel]⟩, ?_⟩
    rintro d ⟨hd,h⟩
    have he := hu (p+d) ⟨mem_image.mpr ⟨d,hd,rfl⟩,h⟩
    rw [← he, add_sub_cancel_left]
  · rintro ⟨d, ⟨hd,hP⟩, hu⟩
    refine ⟨p+d, ⟨mem_image.mpr ⟨d,hd,rfl⟩,hP⟩, ?_⟩
    rintro q ⟨hq,h⟩
    have he := hu (q-p) ⟨knight_diff.mp hq, by rwa [add_sub_cancel]⟩
    rw [← he, add_sub_cancel]


private lemma any_hit (e : Bool) (v : ℤ → ℕ) (i : ℕ) :
    (hits e v moves).1.testBit i = true ↔
      ∃ d ∈ knight, (v d.2 <<< offset e d).testBit i = true := by
  rw [(scan e v i moves).1]
  have hl : moves.toFinset = knight := by decide
  rw [← hl]
  change 0 < (_ : List Cell).length ↔ _
  simp only [List.mem_toFinset, List.length_pos_iff_exists_mem, List.mem_filter]

private def point (e : Bool) (t : ℕ) (y : ℤ) (i : ℕ) : Cell :=
  ((speed e : ℤ)*t - extra e y - i, y)

private lemma edgeBound (e : Bool) (t : ℕ) {p : Cell} (h : p ∈ gen t) :
    p.1 + extra e p.2 ≤ (speed e : ℤ)*t := by
  induction t generalizing p with
  | zero =>
    rw [gen,mem_singleton] at h
    subst p
    cases e <;> simp [extra]
  | succ t ih =>
    rw [gen,mem_union] at h
    rcases h with h|h
    · have := ih h
      cases e <;> norm_num [speed] at * <;> omega
    obtain ⟨q,hq,hm⟩ := mem_biUnion.mp (mem_filter.mp h).1
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    have he : d.1 + extra e d.2 ≤ (speed e : ℤ) := by
      have h' : ∀ b : Bool, ∀ z ∈ knight, z.1 + extra b z.2 ≤ (speed b : ℤ) := by decide
      exact h' e d hd
    have := ih hq
    cases e <;> norm_num [speed,extra] at * <;> omega

private def accurate (e : Bool) (t : ℕ) : Prop :=
  ∀ y i, i < width e → ((value e t y).testBit i = true ↔ point e t y i ∈ gen t)

private lemma shifted {e : Bool} {t : ℕ} (ih : accurate e t) (y : ℤ) {i : ℕ}
    (hi : i < width e) {d : Cell} (hd : d = 0 ∨ d ∈ knight) :
    (value e t (y+d.2) <<< offset e d).testBit i = true ↔
      point e (t+1) y i + d ∈ gen t := by
  have h0 : 0 ≤ (speed e : ℤ) + d.1 + extra e d.2 := by
    rcases hd with rfl|hd
    · cases e <;> decide
    have he : ∀ b : Bool, ∀ z ∈ knight, 0 ≤ (speed b : ℤ) + z.1 + extra b z.2 := by decide
    exact he _ _ hd
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,ih _ _ (by omega)]
  have he (h : offset e d ≤ i) :
      point e t (y+d.2) (i-offset e d) = point e (t+1) y i + d := by
    apply Prod.ext
    · cases e <;> norm_num [point,offset,extra,speed] at * <;> omega
    · rfl
  constructor
  · rintro ⟨h,h'⟩
    rwa [← he h]
  · intro h
    have hs : offset e d ≤ i := by
      have := edgeBound e t h
      cases e <;> norm_num [point,offset,extra,speed] at * <;> omega
    exact ⟨hs,by rwa [he hs]⟩

private def old (e : Bool) (t : ℕ) (y : ℤ) : ℕ :=
  (value e t y <<< speed e) ||| (hits e (fun z => value e t (y+z)) moves).1

private def mask (t : ℕ) (p : Cell) : Prop := p ∈ gen t ∨ ∃ q ∈ nbrs p, q ∈ gen t

private lemma same {e : Bool} {t : ℕ} (ih : accurate e t) (y : ℤ) {i : ℕ} (hi : i < width e) :
    (value e t y <<< speed e).testBit i = true ↔ point e (t+1) y i ∈ gen t := by
  have h : offset e 0 = speed e := by cases e <;> decide
  simpa only [Prod.snd_zero,add_zero,h] using shifted ih y hi (d := 0) (Or.inl rfl)

private theorem correct (e : Bool) (t : ℕ) : accurate e t := by
  induction t with
  | zero =>
    intro y i hi
    rw [value_zero, gen, mem_singleton]
    by_cases hy : y = 0
    · subst y
      by_cases hz : i = 0
      · subst i; cases e <;> decide
      have hf : Nat.testBit 1 i = false :=
        Bool.eq_false_iff.mpr (fun h => hz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
      cases e <;> simp [point,extra,hz,hf,Prod.ext_iff]
    · simp [hy,point,Prod.ext_iff]
  | succ t ih =>
    intro y i hi
    let p := point e (t+1) y i
    have h : p ∈ gen (t+1) ↔ p ∈ gen t ∨ ∃! d, d ∈ knight ∧ p+d ∈ gen t := by
      rw [← move_iff p (fun q => q ∈ gen t)]
      by_cases hp : p ∈ gen t
      · exact iff_of_true (gen_step t hp) (Or.inl hp)
      simpa only [mem_sdiff,hp,not_false_eq_true,true_and,and_true,false_or] using
        (birth_iff (p := p) (t := t))
    rw [evolve,step,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right hi,
      Nat.testBit_or,Bool.or_eq_true,add_zero,same ih y hi,single,h]
    apply or_congr_right
    have hfun : (fun d => d ∈ knight ∧
        (value e t (y+d.2) <<< offset e d).testBit i = true) =
        (fun d => d ∈ knight ∧ p+d ∈ gen t) := by
      funext d
      exact propext (and_congr_right (fun hd => shifted ih y hi (Or.inr hd)))
    exact iff_of_eq (congrArg ExistsUnique hfun)

private theorem old_iff (e : Bool) (t : ℕ) (y : ℤ) (i : ℕ) (hi : i < width e) :
    (old e t y).testBit i = true ↔ mask t (point e (t+1) y i) := by
  rw [old, Nat.testBit_or, Bool.or_eq_true, same (correct e t) y hi, any_hit, mask]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨d,hd,he⟩
    exact ⟨_,mem_image.mpr ⟨d,hd,rfl⟩,(shifted (correct e t) y hi (Or.inr hd)).mp he⟩
  · rintro ⟨q,hq,he⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    exact ⟨d,hd,(shifted (correct e t) y hi (Or.inr hd)).mpr he⟩

/-- At the last row of a block only its left and right neighbors matter for
the old mask. The fourth component of a context is immaterial. -/
private def line (q : Quad) : Quad := (q.1,q.2.1,q.2.2.1,0)

private def phases (e : Bool) (r : ℕ) : List Quad :=
  if e then
    if r = 0 then [(9,5,0,0),(11,12,5,0),(11,14,13,0)]
    else [(12,5,0,0),(13,12,5,0),(13,14,13,0),(14,13,12,0),(14,13,14,0)]
  else
    if r = 0 then [(13,2,0,0),(14,2,0,0)]
    else if r = 1 then [(7,14,2,0),(9,13,2,0)]
    else [(4,6,5,0),(5,7,4,0),(5,7,14,0),(6,5,7,0),(7,4,6,0)]

private def slot (e : Bool) (L : ℕ) (j : ℤ) : ℕ :=
  if e then min 1 (j-L).toNat else min 2 (L-j).toNat

private def sector (e : Bool) (L : ℕ) (j : ℤ) : Prop :=
  if e then (L : ℤ) ≤ j ∧ j < 2*(L:ℤ) else 0 ≤ j ∧ j ≤ L

private def nextSlot (e : Bool) (r b : ℕ) : ℕ :=
  if e then min 1 (2*r+b) else min 2 (2*r-b)

private lemma closed_line : ∀ e : Bool, ∀ r ∈ List.range 3, ∀ b ∈ List.range 2,
    ∀ q ∈ phases e r, (e = false → r = 0 → b = 0) →
      line (refineQuad e q 1 b) ∈ phases e (nextSlot e r b) := by
  decide +kernel

private lemma phase (e : Bool) (k : ℕ) (j : ℤ) (h : sector e (2^k) j) :
    line (context e (2^k-1) j) ∈ phases e (slot e (2^k) j) := by
  induction k generalizing j with
  | zero =>
    have h1 : 0 ≤ j := by cases e <;> norm_num [sector] at h <;> omega
    have h2 : j ≤ 1 := by cases e <;> norm_num [sector] at h <;> omega
    have heq (z : ℤ) : block e 0 z = seed e z := by rw [block,if_pos rfl]
    simp only [context,line,pow_zero,Nat.sub_self,heq]
    cases e
    · interval_cases j <;> decide
    · have hj : j = 1 := by norm_num [sector] at h; omega
      subst j
      decide
  | succ k ih =>
    let L : ℕ := 2^k
    have hp : 0 < L := by unfold L; positivity
    rw [pow_succ'] at h ⊢
    change sector e (2*L) j at h
    have h' : sector e L (j/2) := by
      cases e <;> simp only [sector, Bool.false_eq_true, if_false, if_true, Nat.cast_mul,
        Nat.cast_ofNat] at * <;> omega
    have hr : slot e L (j/2) ∈ List.range 3 := List.mem_range.mpr (by unfold slot; split <;> omega)
    have hb : (j%2).toNat ∈ List.range 2 := List.mem_range.mpr (by omega)
    have hz : e = false → slot e L (j/2) = 0 → (j%2).toNat = 0 := by
      rintro rfl
      simp [sector,slot] at h ⊢
      omega
    have hs : nextSlot e (slot e L (j/2)) (j%2).toNat = slot e (2*L) j := by
      cases e <;> simp [slot,sector,nextSlot] at h ⊢ <;> omega
    have he := refine_context e (L-1) (j/2) 1 (j%2).toNat le_rfl (by omega)
    rw [show 2*(L-1)+1=2*L-1 by omega,show 2*(j/2)+((j%2).toNat:ℤ)=j by omega] at he
    change line (context e (2*L-1) j) ∈ phases e (slot e (2*L) j)
    rw [he,← hs]
    exact closed_line e _ hr _ hb (line (context e (L-1) (j/2))) (ih _ h') hz

/-- Possible sites for propagation near the tip (2T,T), expressed in
inward coordinates u = 2T−x, v = T−y. Interior pockets cut off by the
old occupied cells and their neighbors are deliberately omitted. -/
private def gate (u v : ℤ) : Prop :=
  u < 0 ∨ u+v < 0 ∨ u+v = 1 ∨
  ((u = 0 ∨ u = 1) ∧ (u+v)%2 = 1) ∨
  (u = 2 ∧ 4 ≤ v ∧ v%2 = 0) ∨
  (u = 3 ∧ 2 ≤ v ∧ v%4 = 2) ∨
  (u = 4 ∧ 3 ≤ v ∧ v%2 = 1) ∨
  (u = 6 ∧ 6 ≤ v ∧ v%4 = 2) ∨
  (u = 7 ∧ 4 ≤ v ∧ v%4 = 0) ∨
  (u = 8 ∧ 5 ≤ v ∧ v%2 = 1)

private instance gateDec (u v : ℤ) : Decidable (gate u v) := by unfold gate; infer_instance

private def touch (u v : ℤ) : Prop :=
  ∃ d ∈ knight, (u = d.1 ∧ v = d.2) ∨ gate (u-d.1) (v-d.2)

private instance touchDec (u v : ℤ) : Decidable (touch u v) := by unfold touch; infer_instance

private def localMask (e : Bool) (q : Quad) (j : ℕ) : ℕ :=
  let f := getNbr e q 15 j
  (f 0 <<< speed e) ||| (hits e f moves).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem side_test : ∀ r ∈ List.range 3, ∀ q ∈ phases false r,
    ∀ j ∈ List.range 16, ∀ i ∈ List.range 11,
      let v := 16*(r : ℤ) - j
      touch i v → (gate i v ↔ ¬ (localMask false q j).testBit i = true) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem diag_test : ∀ r ∈ List.range 2, ∀ q ∈ phases true r,
    ∀ j ∈ List.range 16, (r = 0 → 7 ≤ j) → (q.2.1 = 5 → j ≤ 12) →
      ∀ i ∈ List.range 5, i = 1 ↔ ¬ (localMask true q j).testBit i = true := by
  decide +kernel

private lemma end_marker (k : ℕ) (j : ℤ) (h : sector true (2^k) j)
    (he : block true (2^k-1) j = 5) : j+1 = 2*(2^k : ℕ) := by
  have test : ∀ r ∈ List.range 2, ∀ q ∈ phases true r, ∀ b ∈ List.range 2,
      part true q.2.1 1 b = 5 → q.2.1 = 5 ∧ b = 1 := by decide +kernel
  induction k generalizing j with
  | zero => norm_num [sector] at h ⊢; omega
  | succ k ih =>
    let L : ℕ := 2^k
    have hp : 0 < L := by unfold L; positivity
    rw [pow_succ'] at h he ⊢
    have h' : sector true L (j/2) := by
      simp [sector] at h ⊢
      unfold L; push_cast; omega
    have hb : (j%2).toNat ∈ List.range 2 := List.mem_range.mpr (by omega)
    have ec := subdivide true (L-1) (j/2) 1 (j%2).toNat le_rfl (by omega)
    rw [show 2*(L-1)+1=2*L-1 by omega,show 2*(j/2)+((j%2).toNat:ℤ)=j by omega] at ec
    have hr : slot true L (j/2) ∈ List.range 2 := by simp [slot]
    obtain ⟨h₁,h₂⟩ := test _ hr _ (phase true k (j/2) h') _ hb (ec.symm.trans he)
    have eq := ih _ h' h₁
    push_cast at eq ⊢
    omega

private lemma old_local (e : Bool) (L : ℕ) (hL : 0 < L) (y : ℤ) :
    old e (16*L-1) y =
      localMask e (line (context e (L-1) (y/16))) (y%16).toNat := by
  let q := line (context e (L-1) (y/16))
  let f := getNbr e q 15 (y%16).toNat
  have h (dy : ℤ) (hy : -2 ≤ dy ∧ dy ≤ 2) : value e (16*L-1) (y+dy) = f dy := by
    rw [value_nbr e _ y dy hy,show (16*L-1)/16=L-1 by omega,show (16*L-1)%16=15 by omega]
    rfl
  have eq := h 0 (by decide)
  rw [add_zero] at eq
  have he : ∀ l : List Cell, (∀ d ∈ l, -2 ≤ d.2 ∧ d.2 ≤ 2) →
      hits e (fun z => value e (16*L-1) (y+z)) l = hits e f l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons d l ih =>
      intro hl
      rw [hits,hits,ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),h _ (hl d (by simp))]
  unfold old
  rw [he moves (by decide),eq]
  rfl

private lemma stable_gate (u v w : ℤ) (h : v = w ∨ (10 ≤ v ∧ 10 ≤ w ∧ v%4=w%4)) :
    gate u v ↔ gate u w := by
  rcases h with rfl|⟨hv,hw,he⟩
  · rfl
  by_cases hu : u < 0
  · simp [gate,hu]
  have hp : (u+v)%2=(u+w)%2 := by omega
  have hq : v%2=w%2 := by omega
  simp [gate,hu,hp,hq,he, show ¬ u+v<0 by omega,show ¬ u+w<0 by omega,
    show u+v≠1 by omega,show u+w≠1 by omega,show 2≤v by omega,show 2≤w by omega,
    show 3≤v by omega,show 3≤w by omega,show 4≤v by omega,show 4≤w by omega,
    show 5≤v by omega,show 5≤w by omega,show 6≤v by omega,show 6≤w by omega]

private lemma move_bounds : ∀ d ∈ knight, -2 ≤ d.1 ∧ d.1 ≤ 2 ∧
    -2 ≤ d.2 ∧ d.2 ≤ 2 ∧ -3 ≤ d.1+d.2 ∧ d.1+d.2 ≤ 3 := by decide

private lemma stable_touch (u v w : ℤ) (h : v = w ∨ (12 ≤ v ∧ 12 ≤ w ∧ v%4=w%4))
    (htu : touch u v) : touch u w := by
  obtain ⟨d,hd,hd'⟩ := htu
  have := move_bounds d hd
  refine ⟨d,hd,?_⟩
  rcases hd' with hd'|hd'
  · left; omega
  · right
    exact (stable_gate _ _ _ (by omega)).mp hd'

private lemma side (k : ℕ) (u v : ℤ)
    (hu : 0 ≤ u ∧ u ≤ 10) (hv : -10 ≤ v ∧ v ≤ 16*(2^k : ℕ)) (hc : touch u v) :
    let T := 16*2^k
    gate u v ↔ ¬ mask (T-1) (2*(T : ℤ)-u,(T : ℤ)-v) := by
  let L : ℕ := 2^k
  let T := 16*L
  let y := (T : ℤ)-v
  have hL : 0 < L := by unfold L; positivity
  have ht : (T:ℤ) = 16*(L:ℤ) := by unfold T; push_cast; rfl
  change -10 ≤ v ∧ v ≤ 16*(L:ℤ) at hv
  have hs : sector false L (y/16) := by simp [sector]; omega
  have hq := phase false k (y/16) hs
  let r := slot false L (y/16)
  let j := (y%16).toNat
  let w := 16*(r:ℤ)-j
  have hr : r ∈ List.range 3 := by simp [r,slot]
  have hj : j ∈ List.range 16 := List.mem_range.mpr (by unfold j; omega)
  have hrep : v = w ∨ (12 ≤ v ∧ 12 ≤ w ∧ v%4=w%4) := by
    simp only [w,r,j,slot,Bool.false_eq_true,if_false]
    omega
  have hw := side_test _ hr _ hq j hj u.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg hu.1] at hw
  have hb := hw (stable_touch u v w hrep hc)
  have hp := old_iff false (T-1) y u.toNat (by simp [width]; omega)
  have pt : point false (T-1+1) y u.toNat = (2*(T:ℤ)-u,y) := by
    simp [point,speed,extra,Int.toNat_of_nonneg hu.1,show T-1+1=T by omega]
  rw [pt,old_local false L hL] at hp
  exact (stable_gate u v w (by omega)).trans (hb.trans (not_congr hp))

private lemma far_gate (u v : ℤ) (hu : 10 < u) (h : 0 ≤ u+v) :
    gate u v ↔ (u+v).toNat = 1 := by
  simp [gate,show ¬u<0 by omega,show ¬u+v<0 by omega,show u≠0 by omega,
    show u≠1 by omega,show u≠2 by omega,show u≠3 by omega,show u≠4 by omega,
    show u≠6 by omega,show u≠7 by omega,show u≠8 by omega]
  omega

private lemma diagonal (k : ℕ) (u v : ℤ)
    (hu : 10 < u) (hv : 4 - 16*((2^k : ℕ) : ℤ) ≤ v)
    (hi : 0 ≤ u+v ∧ u+v ≤ 4) :
    let T : ℕ := 16*2^k
    gate u v ↔ ¬ mask (T-1) (2*(T : ℤ)-u,(T : ℤ)-v) := by
  let L : ℕ := 2^k
  let T := 16*L
  let y := (T : ℤ)-v
  have hL : 0 < L := by unfold L; positivity
  have ht : (T:ℤ) = 16*(L:ℤ) := by unfold T; push_cast; rfl
  change 4 - 16*(L:ℤ) ≤ v at hv
  have hs : sector true L (y/16) := by simp [sector]; omega
  have hq := phase true k (y/16) hs
  let r := slot true L (y/16)
  let j := (y%16).toNat
  have hr : r ∈ List.range 2 := by simp [r,slot]
  have hj : j ∈ List.range 16 := List.mem_range.mpr (by unfold j; omega)
  have hc : r = 0 → 7 ≤ j := by simp [r,slot,j]; omega
  have hb : (line (context true (L-1) (y/16))).2.1 = 5 → j ≤ 12 := by
    intro he
    have hx : y/16+1=2*(L : ℤ) := end_marker k _ hs he
    unfold j; omega
  have h := diag_test _ hr _ hq _ hj hc hb (u+v).toNat (List.mem_range.mpr (by omega))
  have hp := old_iff true (T-1) y (u+v).toNat (by simp [width]; omega)
  have pt : point true (T-1+1) y (u+v).toNat = (2*(T:ℤ)-u,y) := by
    rw [show T-1+1=T by omega]
    apply Prod.ext
    · simp only [point,speed,extra,if_true,Nat.cast_ofNat,Int.toNat_of_nonneg hi.1]
      omega
    · rfl
  rw [pt,old_local true L hL] at hp
  have h1 := far_gate u v hu hi.1
  exact h1.trans (h.trans (not_congr hp))

private lemma outer (T : ℕ) (hT : 0 < T) (u v : ℤ) (h : u < 0 ∨ u+v < 0) :
    ¬mask (T-1) (2*(T:ℤ)-u,(T:ℤ)-v) := by
  rintro (hp|⟨q,hq,hp⟩)
  · have hx := edgeBound false _ hp
    have hs := edgeBound true _ hp
    norm_num [speed,extra] at hx hs
    omega
  · have hx := edgeBound false _ hp
    have hs := edgeBound true _ hp
    have hd := move_bounds _ (knight_diff.mp hq)
    norm_num [speed,extra] at hx hs
    simp only [Prod.fst_sub, Prod.snd_sub] at hd
    omega

private lemma standard (n T : ℕ) (hn : 4 ≤ n) (ht : T = 2^n)
    (u v : ℤ) (hv : 4 - (T:ℤ) ≤ v ∧ v ≤ T) (hc : touch u v) :
    gate u v ↔ ¬mask (T-1) (2*(T:ℤ)-u,(T:ℤ)-v) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,show 2^4=(16:ℕ) by decide] at ht
  subst T
  by_cases he : u < 0 ∨ u+v < 0
  · exact iff_of_true (he.elim Or.inl (fun h => Or.inr (Or.inl h))) (outer _ (by positivity) _ _ he)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  by_cases hu : u ≤ 10
  · exact side k u v (by omega) (by omega) hc
  have hs : u+v ≤ 4 := by
    obtain ⟨d,hd,h⟩ := hc
    have := move_bounds d hd
    unfold gate at h
    omega
  exact diagonal k u v (by omega) hv.1 (by omega)

private def localLaw (T J : ℕ) (d : Cell) : Prop :=
  ∃ F : Cell → Prop, ∀ z : Cell, |z.1| ≤ 2*(J : ℤ) → |z.2| ≤ 2*(J : ℤ) →
    |z.1|+|z.2| ≤ 3*(J : ℤ) →
    (∃ a ∈ knight, z+a = 0 ∨ F (z+a)) →
    (F z ↔ ¬mask (T-1) (T • d + z)) ∧
    (F z ↔ ¬mask (2*T-1) ((2*T) • d + z))

private lemma fixed (n : ℕ) (hn : 4 ≤ n) :
    localLaw (2^n) ((2^n+2)/3) (2,1) := by
  let T : ℕ := 2^n
  have ht : 16 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  refine ⟨fun z => gate (-z.1) (-z.2),?_⟩
  intro z _ hy _ hc
  have hm : touch (-z.1) (-z.2) := by
    obtain ⟨a,ha,ha'⟩ := hc
    refine ⟨a,ha,?_⟩
    rcases ha' with h|h
    · left
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h
      omega
    · right
      simpa only [Prod.fst_add,Prod.snd_add,neg_add,sub_eq_add_neg] using h
  change |z.2| ≤ 2*(((T+2)/3:ℕ) : ℤ) at hy
  rw [abs_le] at hy
  have hx := standard n T hn rfl (-z.1) (-z.2) (by omega) hm
  have hu := standard (n+1) (2*T) (by omega) (pow_succ' 2 n).symm (-z.1) (-z.2) (by omega) hm
  change (gate (-z.1) (-z.2) ↔ ¬mask (T-1) (T • (2,1) + z)) ∧
    (gate (-z.1) (-z.2) ↔ ¬mask (2*T-1) ((2*T) • (2,1) + z))
  have id (m : ℕ) : m • ((2,1):Cell) + z = (2*(m : ℤ) - -z.1,(m:ℤ) - -z.2) := by
    apply Prod.ext <;> simp [mul_comm]
  rwa [id,id,and_iff_right hx]

private lemma reflect {T J : ℕ} {d : Cell} (σ : Cell → Cell)
    (hi : Function.Involutive σ) (h0 : σ 0 = 0) (ha : ∀ p q, σ (p+q) = σ p + σ q)
    (hm : ∀ a ∈ knight, σ a ∈ knight)
    (hn : ∀ z, (|(σ z).1| = |z.1| ∧ |(σ z).2| = |z.2|) ∨
                (|(σ z).1| = |z.2| ∧ |(σ z).2| = |z.1|))
    (hh : localLaw T J (σ d)) : localLaw T J d := by
  have hnbr (p q : Cell) (h : q ∈ nbrs p) : σ q ∈ nbrs (σ p) := by
    rw [nbrs,mem_image] at h ⊢
    obtain ⟨a,ka,rfl⟩ := h
    exact ⟨σ a,hm a ka,(ha p a).symm⟩
  have one (t : ℕ) (p : Cell) (h : mask t p) : mask t (σ p) := by
    rcases h with hp|⟨q,hq,he⟩
    · exact Or.inl (reflect_gen hi h0 hnbr t p hp)
    · exact Or.inr ⟨_,hnbr p q hq,reflect_gen hi h0 hnbr t q he⟩
  have trans (t : ℕ) (p : Cell) : mask t (σ p) ↔ mask t p :=
    ⟨fun h => hi p ▸ one _ _ h,one _ _⟩
  have sm (t : ℕ) : σ (t • d) = t • σ d := by
    induction t with
    | zero => simp [h0]
    | succ t ih => rw [succ_nsmul,ha,ih,succ_nsmul]
  obtain ⟨F,hF⟩ := hh
  refine ⟨fun z => F (σ z),?_⟩
  rintro z h1 h2 h3 ⟨a,ka,h⟩
  have := hn z
  have a' : (∃ a ∈ knight, σ z+a = 0 ∨ F (σ z+a)) := by
    refine ⟨_,hm _ ka,?_⟩
    rw [← ha]
    exact h.imp_left (fun e => by rw [e,h0])
  have hz := hF (σ z) (by omega) (by omega) (by omega) a'
  rwa [← sm,← sm,← ha,← ha,trans,trans] at hz

private lemma rotate {T J : ℕ} {d : Cell} (h : d ∈ knight)
    (h0 : localLaw T J (2,1)) : localLaw T J d := by
  have sw (a b : ℤ) (hx : localLaw T J (b,a)) : localLaw T J (a,b) := by
    exact reflect Prod.swap (fun _ => rfl) rfl (fun _ _ => rfl) (by decide)
      (fun _ => Or.inr ⟨rfl,rfl⟩) hx
  have neg (a b : ℤ) (hx : localLaw T J (a,b)) : localLaw T J (-a,b) := by
    apply reflect (fun p => (-p.1,p.2)) (by intro p; simp) (by simp)
      (by intros; simp [add_comm]) (by decide) (fun _ => Or.inl ⟨abs_neg _,rfl⟩)
    simpa using hx
  have h1 := neg _ _ h0
  have h2 := sw _ _ h0
  have h3 := sw _ _ h1
  have h4 := neg _ _ h2
  have h5 := neg _ _ h3
  have h6 := sw _ _ h4
  have h7 := sw _ _ h5
  simp only [knight,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact h0 | exact h1 | exact h2
    | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

private theorem boundary (n : ℕ) (hn : 4 ≤ n) (d : Cell) (hd : d ∈ knight) :
    localLaw (2^n) ((2^n+2)/3) d := rotate hd (fixed n hn)

end KnightStrip

theorem OMA.solution : OMA.R_oeis_a322051_R1_H2_R1.H2 := by
  intro n hn T J d hd
  exact KnightStrip.boundary n hn d hd
