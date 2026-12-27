import OMAReductions.R_oeis_a208494_R1_H2_R1

/-!
Proof of `OMA.R_oeis_a208494_R1_H2_R1.H1`.

We partition `13 ≤ n ≤ 300` into 21 contiguous blocks `(lo, hi, q)` such that for each block,
`q` is prime, `hi + 3 ≤ q`, and the factorials `1!, …, hi!` are pairwise distinct modulo `q`
(certified via a bitmask scan). Consequently, whenever `q < p * r`, the second disjunct holds
immediately with witness `q`.

In the complementary range `p * r ≤ q`, we have `13 ≤ p ≤ 3114`, `4 * p < n ^ 2`, and
`r ≤ min ((n - 1) / 2) (q / p)`. A compact sorted table of 447 rising-factorial collision
witnesses `(i, j)` across the 438 relevant primes certifies in `O(1)` per `(p, block)` that
every valid `(n, p, r)` admits `1 ≤ i < j ≤ n` with `r ≤ i` and
`(i + 1).ascFactorial (j - i) ≡ 1 [MOD p]`. Since `r ≤ i` gives `r ∣ i.factorial` and hence
`r / r.gcd i.factorial = 1`, this establishes the first disjunct.
-/

namespace OMA.P_oeis_a208494_R1_H2_R1_H1

open OMA.S_oeis_a208494

private def qBlocks : List (ℕ × ℕ × ℕ) :=
[
  (13, 15, 61),
  (16, 18, 83),
  (19, 23, 127),
  (24, 28, 179),
  (29, 36, 193),
  (37, 42, 277),
  (43, 47, 383),
  (48, 54, 479),
  (55, 63, 541),
  (64, 72, 641),
  (73, 99, 877),
  (100, 110, 1013),
  (111, 130, 1423),
  (131, 131, 2251),
  (132, 136, 2339),
  (137, 155, 2557),
  (156, 166, 2663),
  (167, 169, 3083),
  (170, 232, 3301),
  (233, 258, 5693),
  (259, 300, 6229)
]

private def witList : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (13, 7, [(4, 9)]), (17, 8, [(5, 11)]), (19, 8, [(3, 5), (13, 15)]), (23, 9, [(8, 11)]), (29, 10, [(4, 6), (22, 24)]),
  (31, 11, [(11, 13)]), (37, 12, [(11, 14)]), (41, 12, [(11, 15)]), (43, 13, [(8, 11)]), (47, 13, [(11, 15)]),
  (53, 14, [(11, 19)]), (59, 15, [(11, 14)]), (61, 15, [(16, 18)]), (67, 16, [(11, 23)]), (71, 16, [(9, 19)]),
  (73, 17, [(4, 8), (32, 37)]), (79, 17, [(18, 21)]), (83, 18, [(3, 19), (13, 36)]), (89, 18, [(15, 18)]), (97, 19, [(15, 19)]),
  (101, 20, [(21, 23)]), (103, 20, [(14, 18)]), (107, 20, [(32, 35)]), (109, 20, [(9, 11)]), (113, 21, [(31, 37)]),
  (127, 22, [(7, 24), (100, 109)]), (131, 22, [(20, 27)]), (137, 23, [(3, 12), (50, 57)]), (139, 23, [(29, 34)]), (149, 24, [(39, 41)]),
  (151, 24, [(26, 28)]), (157, 25, [(20, 43)]), (163, 25, [(11, 22), (101, 117)]), (167, 25, [(24, 39)]), (173, 26, [(10, 15), (117, 130)]),
  (179, 26, [(17, 29), (152, 163)]), (181, 26, [(28, 31)]), (191, 27, [(35, 38)]), (193, 27, [(27, 37)]), (197, 28, [(36, 46)]),
  (199, 28, [(27, 34)]), (211, 29, [(31, 33)]), (223, 29, [(31, 34)]), (227, 30, [(29, 44)]), (229, 30, [(41, 44)]),
  (233, 30, [(27, 47)]), (239, 30, [(30, 34)]), (241, 31, [(50, 52)]), (251, 31, [(40, 43)]), (257, 32, [(37, 55)]),
  (263, 32, [(40, 48)]), (269, 32, [(35, 47)]), (271, 32, [(44, 47)]), (277, 33, [(55, 63)]), (281, 33, [(36, 38)]),
  (283, 33, [(50, 55)]), (293, 34, [(37, 46)]), (307, 35, [(48, 51)]), (311, 35, [(57, 59)]), (313, 35, [(47, 56)]),
  (317, 35, [(37, 40)]), (331, 36, [(59, 70)]), (337, 36, [(34, 47)]), (347, 37, [(41, 44)]), (349, 37, [(41, 49)]),
  (353, 37, [(35, 41)]), (359, 37, [(44, 47)]), (367, 38, [(32, 35)]), (373, 38, [(38, 43)]), (379, 38, [(18, 20)]),
  (383, 39, [(44, 48)]), (389, 39, [(21, 37)]), (397, 39, [(36, 45)]), (401, 40, [(22, 32)]), (409, 40, [(56, 61)]),
  (419, 40, [(19, 21)]), (421, 41, [(59, 62)]), (431, 41, [(36, 40)]), (433, 41, [(68, 72)]), (439, 41, [(68, 70)]),
  (443, 42, [(29, 35)]), (449, 42, [(54, 57)]), (457, 42, [(69, 80)]), (461, 42, [(20, 22)]), (463, 43, [(63, 66)]),
  (467, 43, [(47, 57)]), (479, 43, [(58, 67)]), (487, 44, [(57, 63)]), (491, 44, [(72, 74)]), (499, 44, [(73, 88)]),
  (503, 44, [(51, 55)]), (509, 45, [(77, 83)]), (521, 45, [(98, 100)]), (523, 45, [(63, 72)]), (541, 46, [(85, 101)]),
  (547, 46, [(81, 92)]), (557, 47, [(47, 59)]), (563, 47, [(42, 56)]), (569, 47, [(65, 74)]), (571, 47, [(52, 58)]),
  (577, 48, [(91, 104)]), (587, 48, [(24, 29)]), (593, 48, [(45, 48)]), (599, 48, [(23, 25)]), (601, 49, [(17, 21)]),
  (607, 49, [(55, 58)]), (613, 49, [(30, 38)]), (617, 49, [(76, 79)]), (619, 49, [(13, 18)]), (631, 50, [(108, 110)]),
  (641, 50, [(86, 89)]), (643, 50, [(84, 91)]), (647, 50, [(64, 81)]), (653, 51, [(61, 71)]), (659, 51, [(76, 81)]),
  (661, 51, [(56, 58)]), (673, 51, [(16, 25)]), (677, 52, [(83, 86)]), (683, 52, [(93, 100)]), (691, 52, [(41, 52)]),
  (701, 52, [(25, 27)]), (709, 53, [(37, 54)]), (719, 53, [(107, 110)]), (727, 53, [(36, 40)]), (733, 54, [(92, 95)]),
  (739, 54, [(117, 119)]), (743, 54, [(124, 129)]), (751, 54, [(103, 114)]), (757, 55, [(53, 64)]), (761, 55, [(90, 92)]),
  (769, 55, [(76, 79)]), (773, 55, [(85, 94)]), (787, 56, [(51, 56)]), (797, 56, [(51, 63)]), (809, 56, [(88, 91)]),
  (811, 56, [(27, 29)]), (821, 57, [(23, 26)]), (823, 57, [(117, 125)]), (827, 57, [(70, 84)]), (829, 57, [(94, 96)]),
  (839, 57, [(95, 112)]), (853, 58, [(99, 104)]), (857, 58, [(97, 112)]), (859, 58, [(120, 128)]), (863, 58, [(85, 93)]),
  (877, 59, [(99, 110)]), (881, 59, [(18, 24)]), (883, 59, [(33, 48)]), (887, 59, [(62, 81)]), (907, 60, [(83, 86)]),
  (911, 60, [(66, 68)]), (919, 60, [(99, 102)]), (929, 60, [(29, 31)]), (937, 61, [(23, 40)]), (941, 61, [(64, 70)]),
  (947, 61, [(83, 91)]), (953, 61, [(19, 23)]), (967, 62, [(120, 128)]), (971, 62, [(51, 61)]), (977, 62, [(17, 20)]),
  (983, 62, [(83, 93)]), (991, 62, [(30, 32)]), (997, 63, [(87, 90)]), (1009, 63, [(93, 100)]), (1013, 63, [(116, 128)]),
  (1019, 63, [(81, 122)]), (1021, 63, [(125, 131)]), (1031, 64, [(105, 107)]), (1033, 64, [(96, 100)]), (1039, 64, [(8, 14)]),
  (1049, 64, [(29, 34)]), (1051, 64, [(71, 73)]), (1061, 65, [(67, 77)]), (1063, 65, [(86, 89)]), (1069, 65, [(9, 15)]),
  (1087, 65, [(121, 125)]), (1091, 66, [(13, 30)]), (1093, 66, [(80, 93)]), (1097, 66, [(114, 118)]), (1103, 66, [(70, 76)]),
  (1109, 66, [(53, 60)]), (1117, 66, [(57, 65)]), (1123, 67, [(38, 53)]), (1129, 67, [(43, 56)]), (1151, 67, [(87, 91)]),
  (1153, 67, [(111, 115)]), (1163, 68, [(105, 128)]), (1171, 68, [(112, 114)]), (1181, 68, [(108, 127)]), (1187, 68, [(17, 24)]),
  (1193, 69, [(48, 76)]), (1201, 69, [(76, 78)]), (1213, 69, [(61, 75)]), (1217, 69, [(58, 65)]), (1223, 69, [(52, 67)]),
  (1229, 70, [(6, 20)]), (1231, 70, [(120, 123)]), (1237, 70, [(80, 99)]), (1249, 70, [(72, 86)]), (1259, 70, [(34, 36)]),
  (1277, 71, [(52, 64)]), (1279, 71, [(13, 37)]), (1283, 71, [(128, 134)]), (1289, 71, [(100, 107)]), (1291, 71, [(102, 112)]),
  (1297, 72, [(81, 107)]), (1301, 72, [(139, 144)]), (1303, 72, [(21, 25)]), (1307, 72, [(71, 87)]), (1319, 72, [(9, 12)]),
  (1321, 72, [(118, 155)]), (1327, 72, [(94, 105)]), (1361, 73, [(81, 83)]), (1367, 73, [(49, 52)]), (1373, 74, [(10, 19)]),
  (1381, 74, [(143, 157)]), (1399, 74, [(35, 40)]), (1409, 75, [(123, 125)]), (1423, 75, [(109, 150)]), (1427, 75, [(31, 51)]),
  (1429, 75, [(88, 106)]), (1433, 75, [(11, 45)]), (1439, 75, [(46, 50)]), (1447, 76, [(32, 36)]), (1451, 76, [(130, 133)]),
  (1453, 76, [(146, 149)]), (1459, 76, [(165, 167)]), (1471, 76, [(97, 104)]), (1481, 76, [(37, 39)]), (1483, 77, [(13, 20)]),
  (1487, 77, [(5, 13)]), (1489, 77, [(138, 142)]), (1493, 77, [(148, 154)]), (1499, 77, [(11, 29)]), (1511, 77, [(45, 51)]),
  (1523, 78, [(123, 142)]), (1531, 78, [(86, 88)]), (1543, 78, [(23, 31)]), (1549, 78, [(36, 47)]), (1553, 78, [(80, 92)]),
  (1559, 78, [(38, 40)]), (1567, 79, [(151, 155)]), (1571, 79, [(86, 94)]), (1579, 79, [(86, 91)]), (1583, 79, [(123, 134)]),
  (1597, 79, [(37, 52)]), (1601, 80, [(64, 75)]), (1607, 80, [(143, 146)]), (1609, 80, [(76, 80)]), (1613, 80, [(110, 121)]),
  (1619, 80, [(39, 48)]), (1621, 80, [(130, 135)]), (1627, 80, [(67, 76)]), (1637, 80, [(61, 71)]), (1657, 81, [(81, 85)]),
  (1663, 81, [(64, 68)]), (1667, 81, [(223, 228)]), (1669, 81, [(134, 136)]), (1693, 82, [(27, 34)]), (1697, 82, [(163, 166)]),
  (1699, 82, [(228, 230)]), (1709, 82, [(5, 15)]), (1721, 82, [(40, 42)]), (1723, 83, [(53, 64)]), (1733, 83, [(145, 150)]),
  (1741, 83, [(98, 123)]), (1747, 83, [(39, 44)]), (1753, 83, [(61, 72)]), (1759, 83, [(137, 148)]), (1777, 84, [(82, 87)]),
  (1783, 84, [(222, 231)]), (1787, 84, [(94, 105)]), (1789, 84, [(103, 108)]), (1801, 84, [(107, 110)]), (1811, 85, [(184, 186)]),
  (1823, 85, [(115, 128)]), (1831, 85, [(215, 226)]), (1847, 85, [(182, 192)]), (1861, 86, [(194, 215)]), (1867, 86, [(88, 96)]),
  (1871, 86, [(154, 157)]), (1873, 86, [(192, 203)]), (1877, 86, [(118, 137)]), (1879, 86, [(89, 92)]), (1889, 86, [(78, 81)]),
  (1901, 87, [(96, 98)]), (1907, 87, [(181, 195)]), (1913, 87, [(137, 148)]), (1931, 87, [(28, 33)]), (1933, 87, [(170, 180)]),
  (1949, 88, [(199, 207)]), (1951, 88, [(145, 147)]), (1973, 88, [(40, 53)]), (1979, 88, [(43, 45)]), (1987, 89, [(60, 66)]),
  (1993, 89, [(26, 29)]), (1997, 89, [(170, 182)]), (1999, 89, [(170, 203)]), (2003, 89, [(191, 207)]), (2011, 89, [(194, 200)]),
  (2017, 89, [(113, 118)]), (2027, 90, [(76, 91)]), (2029, 90, [(154, 157)]), (2039, 90, [(24, 28)]), (2053, 90, [(168, 171)]),
  (2063, 90, [(193, 229)]), (2069, 90, [(44, 46)]), (2081, 91, [(8, 14)]), (2083, 91, [(10, 15)]), (2087, 91, [(62, 68)]),
  (2089, 91, [(135, 146)]), (2099, 91, [(24, 39)]), (2111, 91, [(104, 125)]), (2113, 91, [(6, 18)]), (2129, 92, [(216, 220)]),
  (2131, 92, [(186, 206)]), (2137, 92, [(113, 118)]), (2141, 92, [(93, 120)]), (2143, 92, [(84, 89)]), (2153, 92, [(117, 141)]),
  (2161, 92, [(45, 47)]), (2179, 93, [(32, 41)]), (2203, 93, [(111, 128)]), (2207, 93, [(24, 29)]), (2213, 94, [(221, 224)]),
  (2221, 94, [(175, 186)]), (2237, 94, [(204, 225)]), (2239, 94, [(197, 201)]), (2243, 94, [(159, 167)]), (2251, 94, [(206, 230)]),
  (2267, 95, [(123, 128)]), (2269, 95, [(173, 179)]), (2273, 95, [(42, 56)]), (2281, 95, [(182, 198)]), (2287, 95, [(134, 144)]),
  (2293, 95, [(100, 110)]), (2297, 95, [(83, 92)]), (2309, 96, [(164, 167)]), (2311, 96, [(106, 108)]), (2333, 96, [(176, 182)]),
  (2339, 96, [(164, 215)]), (2341, 96, [(72, 89)]), (2347, 96, [(150, 161)]), (2351, 96, [(47, 49)]), (2357, 97, [(64, 113)]),
  (2371, 97, [(160, 162)]), (2377, 97, [(32, 58)]), (2381, 97, [(20, 29)]), (2383, 97, [(219, 226)]), (2389, 97, [(59, 82)]),
  (2393, 97, [(168, 171)]), (2399, 97, [(212, 214)]), (2411, 98, [(171, 179)]), (2417, 98, [(13, 20)]), (2423, 98, [(87, 91)]),
  (2437, 98, [(177, 202)]), (2441, 98, [(193, 197)]), (2447, 98, [(43, 60)]), (2459, 99, [(82, 85)]), (2467, 99, [(75, 124)]),
  (2473, 99, [(18, 26)]), (2477, 99, [(21, 30)]), (2503, 100, [(48, 64)]), (2521, 100, [(155, 158)]), (2531, 100, [(111, 113)]),
  (2539, 100, [(167, 170)]), (2543, 100, [(137, 149)]), (2549, 100, [(49, 51)]), (2551, 101, [(211, 224)]), (2557, 101, [(139, 156)]),
  (2579, 101, [(207, 226)]), (2591, 101, [(113, 130)]), (2593, 101, [(64, 89)]), (2609, 102, [(35, 51)]), (2617, 102, [(113, 132)]),
  (2621, 102, [(151, 168)]), (2633, 102, [(52, 83)]), (2647, 102, [(163, 166)]), (2657, 103, [(21, 76)]), (2659, 103, [(73, 85)]),
  (2663, 103, [(72, 167)]), (2671, 103, [(10, 58)]), (2677, 103, [(111, 116)]), (2683, 103, [(66, 78)]), (2687, 103, [(88, 138)]),
  (2689, 103, [(163, 186)]), (2693, 103, [(162, 175)]), (2699, 103, [(180, 186)]), (2707, 104, [(155, 168)]), (2711, 104, [(122, 126)]),
  (2713, 104, [(122, 130)]), (2719, 104, [(62, 70)]), (2729, 104, [(12, 15)]), (2731, 104, [(49, 55)]), (2741, 104, [(206, 209)]),
  (2749, 104, [(5, 10)]), (2753, 104, [(123, 134)]), (2767, 105, [(58, 66)]), (2777, 105, [(112, 121)]), (2789, 105, [(80, 102)]),
  (2791, 105, [(49, 63)]), (2797, 105, [(99, 106)]), (2801, 105, [(196, 204)]), (2803, 105, [(164, 198)]), (2819, 106, [(64, 88)]),
  (2833, 106, [(168, 181)]), (2837, 106, [(156, 174)]), (2843, 106, [(122, 136)]), (2851, 106, [(19, 34)]), (2857, 106, [(89, 93)]),
  (2861, 106, [(52, 54)]), (2879, 107, [(191, 194)]), (2887, 107, [(30, 43)]), (2897, 107, [(222, 244)]), (2903, 107, [(242, 259)]),
  (2909, 107, [(17, 63)]), (2917, 108, [(19, 47)]), (2927, 108, [(114, 142)]), (2939, 108, [(94, 97)]), (2953, 108, [(102, 107)]),
  (2957, 108, [(199, 229)]), (2963, 108, [(130, 141)]), (2969, 108, [(53, 55)]), (2971, 109, [(101, 167)]), (2999, 109, [(25, 38)]),
  (3001, 109, [(121, 123)]), (3011, 109, [(11, 18)]), (3019, 109, [(244, 247)]), (3023, 109, [(5, 9)]), (3037, 110, [(91, 103)]),
  (3041, 110, [(9, 14)]), (3049, 110, [(144, 163)]), (3061, 110, [(182, 184)]), (3067, 110, [(57, 105)]), (3079, 110, [(54, 56)]),
  (3083, 111, [(238, 245)]), (3089, 111, [(132, 155)]), (3109, 111, [(79, 118)])
]

private def noDivUpTo (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else decide (n % d ≠ 0) && noDivUpTo n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivUpTo n 2 n

private def checkDistinctFacLoop (q k cur mask : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let nxt := (cur * k) % q
    (!mask.testBit nxt) && checkDistinctFacLoop q (k + 1) nxt (mask ||| (1 <<< nxt)) rem

private def checkDistinctFac (N q : ℕ) : Bool :=
  checkDistinctFacLoop q 1 1 0 N

private def checkQBlocks (cur : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (cur = 301)
  | (lo, hi, q) :: rest =>
    decide (lo = cur) && decide (lo ≤ hi) && decide (hi + 3 ≤ q) &&
    decide (q ≤ 6229) && isPrimeFast q && checkDistinctFac hi q &&
    checkQBlocks (hi + 1) rest

private def ascMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | d + 1, m => ((a + d) * ascMod a d m) % m

private def checkWitsForP (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (i, j) :: rest =>
    decide (1 ≤ i) && decide (i < j) && decide (ascMod (i + 1) (j - i) p = 1) &&
    checkWitsForP p rest

private def coversFrom (p hi' q cur : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (hi' < cur)
  | (i, j) :: rest =>
    if j ≤ cur then
      if q / p ≤ i ∨ (hi' - 1) / 2 ≤ i then true
      else coversFrom p hi' q (if cur < 2 * i + 2 then 2 * i + 2 else cur) rest
    else
      coversFrom p hi' q cur rest

private def checkPCoveredByBlocks (p s : ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (lo, hi, q) :: rest =>
    let hi' := if hi ≤ p then hi else p
    let ok :=
      if 2 * p ≤ q ∧ lo ≤ p ∧ 4 * p < hi' * hi' then
        let lo' := if lo ≤ s + 1 then s + 1 else lo
        if hi' < lo' then true else coversFrom p hi' q lo' ps
      else
        true
    ok && checkPCoveredByBlocks p s ps rest

private def checkAllPrimes : ℕ → ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, 0, _ => true
  | p, rem + 1, ws =>
    if !isPrimeFast p then
      checkAllPrimes (p + 1) rem ws
    else
      match ws with
      | [] => checkPCoveredByBlocks p 0 [] qBlocks && checkAllPrimes (p + 1) rem []
      | (p', s, ps) :: rest =>
        if p' == p then
          decide (s * s ≤ 4 * p) && checkWitsForP p ps &&
            checkPCoveredByBlocks p s ps qBlocks &&
            checkAllPrimes (p + 1) rem rest
        else
          checkPCoveredByBlocks p 0 [] qBlocks && checkAllPrimes (p + 1) rem ws

private theorem checkQBlocks_ok : checkQBlocks 13 qBlocks = true := by decide +kernel

private theorem checkAllPrimes_ok : checkAllPrimes 13 3102 witList = true := by decide +kernel

private theorem noDivUpTo_sound (n : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → n ≤ d + fuel → noDivUpTo n d fuel = true →
      ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)
  | 0, d, hd, hle, _, k, hk1, hk2 => by
    have : k * k ≥ 2 * k := Nat.mul_le_mul_right k (by omega)
    omega
  | fuel + 1, d, hd, hle, h, k, hk1, hk2 => by
    simp only [noDivUpTo] at h
    split_ifs at h with hlt
    · have hdk : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivUpTo_sound n fuel (d + 1) (by omega) (by omega) h.2 k
          (Nat.succ_le_of_lt hgt) hk2

private theorem isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : n.minFac * n.minFac ≤ n := by simpa [sq] using hsq
  have hge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact noDivUpTo_sound n n 2 (le_refl 2) (by omega) h.2 n.minFac hge2 hsq' (Nat.minFac_dvd n)

private theorem noDivUpTo_of_prime (p : ℕ) (hp : p.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → noDivUpTo p d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    simp only [noDivUpTo]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, noDivUpTo_of_prime p hp fuel (d + 1) (by omega)⟩
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · omega
      · subst hself
        have : d * d > d := by nlinarith
        omega

private theorem isPrimeFast_of_prime (p : ℕ) (hp : p.Prime) : isPrimeFast p = true := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivUpTo_of_prime p hp p 2 (le_refl 2)⟩

private theorem testBit_one_shl (x m : ℕ) :
    (1 <<< x).testBit m = decide (x = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem checkDistinctFacLoop_sound (q : ℕ) :
    ∀ (rem k cur mask : ℕ),
      1 ≤ k →
      cur % q = (k - 1).factorial % q →
      (∀ m, mask.testBit m = true ↔ ∃ t, 1 ≤ t ∧ t < k ∧ t.factorial % q = m) →
      (∀ i j, 1 ≤ i → i < j → j < k → i.factorial % q ≠ j.factorial % q) →
      checkDistinctFacLoop q k cur mask rem = true →
      ∀ i j, 1 ≤ i → i < j → j < k + rem → i.factorial % q ≠ j.factorial % q
  | 0, k, _, _, _, _, _, hdist, _ => by
    intro i j hi hij hj
    exact hdist i j hi hij (by omega)
  | rem + 1, k, cur, mask, hk, hcur, hmask, hdist, hchk => by
    simp only [checkDistinctFacLoop, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨hbit, hrest⟩ := hchk
    have hfac_eq : (cur * k) % q = k.factorial % q := by
      have hk_eq : k = (k - 1) + 1 := by omega
      calc
        (cur * k) % q = ((cur % q) * (k % q)) % q := by rw [Nat.mul_mod]
        _ = (((k - 1).factorial % q) * (k % q)) % q := by rw [hcur]
        _ = ((k - 1).factorial * k) % q := by rw [← Nat.mul_mod]
        _ = k.factorial % q := by
          conv_rhs => rw [hk_eq, Nat.factorial_succ, mul_comm]
          rw [← hk_eq]
    have hcur' : ((cur * k) % q) % q = ((k + 1) - 1).factorial % q := by
      rw [Nat.mod_mod, Nat.add_sub_cancel, hfac_eq]
    have hmask' : ∀ m, (mask ||| (1 <<< ((cur * k) % q))).testBit m = true ↔
        ∃ t, 1 ≤ t ∧ t < k + 1 ∧ t.factorial % q = m := by
      intro m
      rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq, hmask m]
      constructor
      · rintro (⟨t, ht1, ht2, htm⟩ | heq)
        · exact ⟨t, ht1, by omega, htm⟩
        · exact ⟨k, hk, by omega, by rw [← hfac_eq, heq]⟩
      · rintro ⟨t, ht1, ht2, htm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht2 with hlt | rfl
        · exact Or.inl ⟨t, ht1, hlt, htm⟩
        · exact Or.inr (by rw [hfac_eq, htm])
    have hdist' : ∀ i j, 1 ≤ i → i < j → j < k + 1 → i.factorial % q ≠ j.factorial % q := by
      intro i j hi hij hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hdist i j hi hij hlt
      · intro heq
        have hmem : mask.testBit ((cur * j) % q) = true :=
          (hmask ((cur * j) % q)).mpr ⟨i, hi, hij, by rw [heq, hfac_eq]⟩
        rw [hbit] at hmem
        cases hmem
    have ih := checkDistinctFacLoop_sound q rem (k + 1) ((cur * k) % q)
      (mask ||| (1 <<< ((cur * k) % q))) (by omega) hcur' hmask' hdist' hrest
    intro i j hi hij hj
    exact ih i j hi hij (by omega)

private theorem checkDistinctFac_sound (N q : ℕ) (h : checkDistinctFac N q = true) :
    ∀ i j, 1 ≤ i → i < j → j ≤ N → i.factorial % q ≠ j.factorial % q := by
  have hmask0 : ∀ m, (0 : ℕ).testBit m = true ↔ ∃ t, 1 ≤ t ∧ t < 1 ∧ t.factorial % q = m := by
    intro m
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t ht1 ht2
    omega
  have hdist0 : ∀ i j, 1 ≤ i → i < j → j < 1 → i.factorial % q ≠ j.factorial % q := by
    intro i j hi hij hj
    omega
  have := checkDistinctFacLoop_sound q N 1 1 0 (le_refl 1) rfl hmask0 hdist0 h
  intro i j hi hij hj
  exact this i j hi hij (by omega)

private theorem fac_mul_ascFactorial (i d : ℕ) :
    i.factorial * (i + 1).ascFactorial d = (i + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.ascFactorial_succ, show i + (d + 1) = (i + d) + 1 by omega, Nat.factorial_succ]
    calc
      i.factorial * ((i + 1 + d) * (i + 1).ascFactorial d)
          = (i + d + 1) * (i.factorial * (i + 1).ascFactorial d) := by ring
      _ = (i + d + 1) * (i + d).factorial := by rw [ih]

private theorem not_ascFactorial_modEq_of_distinct (q i j : ℕ) (hij : i < j)
    (hneq : i.factorial % q ≠ j.factorial % q) :
    ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD q]) := by
  intro hmod
  have hmul : i.factorial * (i + 1).ascFactorial (j - i) ≡ i.factorial * 1 [MOD q] :=
    Nat.ModEq.mul_left i.factorial hmod
  rw [fac_mul_ascFactorial, Nat.add_sub_cancel' (le_of_lt hij), mul_one] at hmul
  exact hneq hmul.symm

private theorem checkQBlocks_sound :
    ∀ (bs : List (ℕ × ℕ × ℕ)) (cur : ℕ), checkQBlocks cur bs = true →
      ∀ n, cur ≤ n → n ≤ 300 →
        ∃ lo hi q, (lo, hi, q) ∈ bs ∧ lo ≤ n ∧ n ≤ hi ∧
          q.Prime ∧ hi + 3 ≤ q ∧ q ≤ 6229 ∧
          ∀ i j, 1 ≤ i → i < j → j ≤ hi → i.factorial % q ≠ j.factorial % q
  | [], cur, h, n, h1, h2 => by
    simp only [checkQBlocks, decide_eq_true_eq] at h
    omega
  | (lo, hi, q) :: rest, cur, h, n, h1, h2 => by
    simp only [checkQBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hlo, hle⟩, hq3⟩, hqmax⟩, hqp⟩, hdist⟩, hrest⟩ := h
    by_cases hnhi : n ≤ hi
    · exact ⟨lo, hi, q, List.mem_cons_self .., by omega, hnhi,
        isPrimeFast_sound q hqp, hq3, hqmax, checkDistinctFac_sound hi q hdist⟩
    · obtain ⟨lo', hi', q', hmem, hlo', hhi', hqp', hq3', hqmax', hdist'⟩ :=
        checkQBlocks_sound rest (hi + 1) hrest n (by omega) h2
      exact ⟨lo', hi', q', List.mem_cons_of_mem _ hmem, hlo', hhi', hqp', hq3', hqmax', hdist'⟩

private theorem ascMod_eq (a d m : ℕ) :
    ascMod a d m = a.ascFactorial d % m := by
  induction d with
  | zero => simp [ascMod]
  | succ d ih =>
    simp only [ascMod, Nat.ascFactorial_succ, ih]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem checkWitsForP_sound (p : ℕ) :
    ∀ (ps : List (ℕ × ℕ)), checkWitsForP p ps = true →
      ∀ i j, (i, j) ∈ ps → 1 ≤ i ∧ i < j ∧ ascMod (i + 1) (j - i) p = 1
  | [], _, _, _, hmem => by cases hmem
  | (i0, j0) :: rest, h, i, j, hmem => by
    simp only [checkWitsForP, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hi hj
      subst hi; subst hj
      exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact checkWitsForP_sound p rest h.2 i j htail

private theorem coversFrom_sound (p hi' q : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (cur : ℕ), coversFrom p hi' q cur ps = true →
      ∀ n, cur ≤ n → n ≤ hi' →
        ∃ i j, (i, j) ∈ ps ∧ j ≤ n ∧ (q / p ≤ i ∨ (n - 1) / 2 ≤ i)
  | [], cur, h, n, h1, h2 => by
    simp only [coversFrom, decide_eq_true_eq] at h
    omega
  | (i0, j0) :: rest, cur, h, n, h1, h2 => by
    simp only [coversFrom] at h
    by_cases hj : j0 ≤ cur
    · rw [if_pos hj] at h
      by_cases hcov : q / p ≤ i0 ∨ (hi' - 1) / 2 ≤ i0
      · exact ⟨i0, j0, List.mem_cons_self .., by omega, hcov.imp id (fun hh => by omega)⟩
      · rw [if_neg hcov] at h
        by_cases hsmall : n < 2 * i0 + 2
        · exact ⟨i0, j0, List.mem_cons_self .., by omega, Or.inr (by omega)⟩
        · have hcur' : (if cur < 2 * i0 + 2 then 2 * i0 + 2 else cur) ≤ n := by
            split_ifs <;> omega
          obtain ⟨i, j, hmem, hjn, hri⟩ := coversFrom_sound p hi' q rest _ h n hcur' h2
          exact ⟨i, j, List.mem_cons_of_mem _ hmem, hjn, hri⟩
    · rw [if_neg hj] at h
      obtain ⟨i, j, hmem, hjn, hri⟩ := coversFrom_sound p hi' q rest cur h n h1 h2
      exact ⟨i, j, List.mem_cons_of_mem _ hmem, hjn, hri⟩

private theorem checkPCoveredByBlocks_sound (p s : ℕ) (ps : List (ℕ × ℕ))
    (hs : s * s ≤ 4 * p) :
    ∀ (bs : List (ℕ × ℕ × ℕ)), checkPCoveredByBlocks p s ps bs = true →
      ∀ lo hi q, (lo, hi, q) ∈ bs → ∀ n, lo ≤ n → n ≤ hi →
        n ≤ p → 4 * p < n * n → 2 * p ≤ q →
        ∃ i j, (i, j) ∈ ps ∧ j ≤ n ∧ (q / p ≤ i ∨ (n - 1) / 2 ≤ i)
  | [], _, _, _, _, hmem => by cases hmem
  | (lo0, hi0, q0) :: rest, h, lo, hi, q, hmem => by
    intro n hlo hhi hnp h4p h2p
    simp only [checkPCoveredByBlocks, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with h1 h23
      injection h23 with h2 h3
      subst h1; subst h2; subst h3
      let hi' := if hi ≤ p then hi else p
      have hn_le_hi' : n ≤ hi' := by
        dsimp only [hi']
        split_ifs <;> omega
      have hhi'_sq : n * n ≤ hi' * hi' := Nat.mul_le_mul hn_le_hi' hn_le_hi'
      have hcond : 2 * p ≤ q ∧ lo ≤ p ∧ 4 * p < hi' * hi' := ⟨h2p, by omega, by omega⟩
      have hblk := h.1
      change (if 2 * p ≤ q ∧ lo ≤ p ∧ 4 * p < hi' * hi' then
        let lo' := if lo ≤ s + 1 then s + 1 else lo
        if hi' < lo' then true else coversFrom p hi' q lo' ps else true) = true at hblk
      rw [if_pos hcond] at hblk
      have hsn : s < n := by
        by_contra hle
        have hns : n ≤ s := by omega
        have hsq : n * n ≤ s * s := Nat.mul_le_mul hns hns
        omega
      let lo' := if lo ≤ s + 1 then s + 1 else lo
      have hlo'_le : lo' ≤ n := by
        dsimp only [lo']
        split_ifs <;> omega
      have hnotlt : ¬ (hi' < lo') := by omega
      change (if hi' < lo' then true else coversFrom p hi' q lo' ps) = true at hblk
      rw [if_neg hnotlt] at hblk
      exact coversFrom_sound p hi' q ps lo' hblk n hlo'_le hn_le_hi'
    · exact checkPCoveredByBlocks_sound p s ps hs rest h.2 lo hi q htail n hlo hhi hnp h4p h2p

private theorem checkAllPrimes_sound :
    ∀ (rem start : ℕ) (ws : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkAllPrimes start rem ws = true →
      ∀ p, start ≤ p → p < start + rem → p.Prime →
        ∃ s : ℕ, ∃ ps : List (ℕ × ℕ), s * s ≤ 4 * p ∧
          checkWitsForP p ps = true ∧
          checkPCoveredByBlocks p s ps qBlocks = true
  | 0, start, _, _, p, h1, h2, _ => by omega
  | rem + 1, start, ws, h, p, h1, h2, hp => by
    simp only [checkAllPrimes] at h
    split_ifs at h with hnp
    · rcases eq_or_lt_of_le h1 with rfl | hgt
      · have hpf := isPrimeFast_of_prime start hp
        rw [hpf] at hnp
        cases hnp
      · exact checkAllPrimes_sound rem (start + 1) ws h p (by omega) (by omega) hp
    · cases ws with
      | nil =>
        simp only [Bool.and_eq_true] at h
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact ⟨0, [], by omega, rfl, h.1⟩
        · exact checkAllPrimes_sound rem (start + 1) [] h.2 p (by omega) (by omega) hp
      | cons hd rest =>
        rcases hd with ⟨p', s, ps⟩
        dsimp only at h
        split_ifs at h with heq
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rcases eq_or_lt_of_le h1 with rfl | hgt
          · exact ⟨s, ps, h.1.1.1, h.1.1.2, h.1.2⟩
          · exact checkAllPrimes_sound rem (start + 1) rest h.2 p (by omega) (by omega) hp
        · simp only [Bool.and_eq_true] at h
          rcases eq_or_lt_of_le h1 with rfl | hgt
          · exact ⟨0, [], by omega, rfl, h.1⟩
          · exact checkAllPrimes_sound rem (start + 1) ((p', s, ps) :: rest) h.2 p
              (by omega) (by omega) hp

private theorem H1_proof : OMA.R_oeis_a208494_R1_H2_R1.H1 := by
  intro n p r hn300 hn13 hp hnp hr2 h2rn h2pr
  obtain ⟨lo, hi, q, hmem, hlo, hhi, hqp, hq3, hqmax, hdist⟩ :=
    checkQBlocks_sound qBlocks 13 checkQBlocks_ok n hn13 hn300
  by_cases hqlt : q < p * r
  · right
    refine ⟨q, hqp, by omega, hqlt, ?_⟩
    intro i j hi1 hij hjn
    exact not_ascFactorial_modEq_of_distinct q i j hij (hdist i j hi1 hij (by omega))
  · left
    have hpr_le_q : p * r ≤ q := by omega
    have h2p_le_q : 2 * p ≤ q := by nlinarith
    have hp_lo : 13 ≤ p := by omega
    have hp_hi : p < 13 + 3102 := by omega
    have h4p : 4 * p < n * n := by nlinarith
    obtain ⟨s, ps, hs, hwits, hcov⟩ := checkAllPrimes_sound 3102 13 witList checkAllPrimes_ok
      p hp_lo hp_hi hp
    obtain ⟨i, j, hij_mem, hjn, hri_or⟩ :=
      checkPCoveredByBlocks_sound p s ps hs qBlocks hcov lo hi q hmem n hlo hhi hnp h4p h2p_le_q
    obtain ⟨hi1, hij, hasc1⟩ := checkWitsForP_sound p ps hwits i j hij_mem
    have hr_le_half : r ≤ (n - 1) / 2 := by omega
    have hr_le_div : r ≤ q / p := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
      linarith
    have hri : r ≤ i := by
      rcases hri_or with hqdiv | hhalf
      · exact le_trans hr_le_div hqdiv
      · exact le_trans hr_le_half hhalf
    have hr_dvd : r ∣ i.factorial := Nat.dvd_factorial (by omega) hri
    have hgcd_eq : r.gcd i.factorial = r := Nat.gcd_eq_left hr_dvd
    have hdiv_eq : r / r.gcd i.factorial = 1 := by
      rw [hgcd_eq]
      exact Nat.div_self (by omega)
    refine ⟨i, j, hi1, hij, hjn, ?_⟩
    rw [hdiv_eq, mul_one]
    change (i + 1).ascFactorial (j - i) % p = 1 % p
    rw [← ascMod_eq, hasc1, Nat.mod_eq_of_lt hp.one_lt]

end OMA.P_oeis_a208494_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a208494_R1_H2_R1.H1 :=
  OMA.P_oeis_a208494_R1_H2_R1_H1.H1_proof
