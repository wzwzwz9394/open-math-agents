import OMAReductions.R_oeis_a391120_R3_H1_R1

-- Step oeis-a391120.R3.H1.R1.H2: hypothesis H2 of reduction oeis-a391120.R3.H1.R1
-- Credit: @ebastos

namespace A391120H2

private structure Step where
  p1 : ℕ
  q1 : ℕ
  p2 : ℕ
  q2 : ℕ
  kind : ℕ
  k : ℕ
  shL : ℕ
  shR : ℕ
  Q : ℕ

private def stepCoeff (kind k : ℕ) : ℕ :=
  if kind == 1 then k * 2 ^ (k - 1)
  else if kind == 2 then k.choose 2 * 2 ^ (k - 2)
  else 1

private def stepDeg (kind k : ℕ) : ℕ :=
  if kind == 1 then 1 else if kind == 2 then 2 else k

private def checkStep (s : Step) : Bool :=
  let c := stepCoeff s.kind s.k
  let d := stepDeg s.kind s.k
  0 < s.q1 && 0 < s.q2 && s.Q % 10 == 9 && s.shL ≤ 7 &&
  ((s.kind == 1 && 1 ≤ s.k && s.k ≤ 11) ||
   (s.kind == 2 && 2 ≤ s.k && s.k ≤ 11) ||
   (s.kind == 3 && s.k == 3) ||
   (s.kind == 4 && 4 ≤ s.k && s.k ≤ 11)) &&
  s.Q * 10 ^ s.shR * s.q1 ^ d ≤ c * s.p1 ^ d * 10 ^ s.shL &&
  (if s.kind == 4 then
    (10 ^ 13 + 1) * s.p2 ^ d * 10 ^ s.shL < 10 ^ 13 * (s.Q + 1) * 10 ^ s.shR * s.q2 ^ d
   else
    c * s.p2 ^ d * 10 ^ s.shL < (s.Q + 1) * 10 ^ s.shR * s.q2 ^ d)

private def checkChain : ℕ → ℕ → ℕ → ℕ → List Step → Bool
  | pS, qS, pE, qE, [] => pS == pE && qS == qE
  | pS, qS, pE, qE, s :: rest =>
    s.p1 == pS && s.q1 == qS && checkStep s && checkChain s.p2 s.q2 pE qE rest

private def chain0 : List Step := [
  ⟨1, 1, 26, 25, 1, 6, 0, 1, 19⟩,
  ⟨26, 25, 132, 125, 2, 8, 0, 2, 19⟩,
  ⟨132, 125, 5303, 5000, 2, 5, 0, 0, 89⟩,
  ⟨5303, 5000, 213, 200, 1, 11, 0, 2, 119⟩,
  ⟨213, 200, 559, 500, 2, 5, 0, 1, 9⟩,
  ⟨559, 500, 11249, 10000, 1, 5, 0, 0, 89⟩,
  ⟨11249, 10000, 2821, 2500, 1, 9, 0, 1, 259⟩,
  ⟨2821, 2500, 31, 25, 1, 5, 0, 1, 9⟩,
  ⟨31, 25, 129, 100, 2, 3, 0, 0, 9⟩,
  ⟨129, 100, 1317, 1000, 2, 10, 0, 3, 19⟩,
  ⟨1317, 1000, 1339, 1000, 1, 7, 0, 1, 59⟩,
  ⟨1339, 1000, 1677, 1250, 2, 2, 2, 0, 179⟩,
  ⟨1677, 1250, 6727, 5000, 1, 9, 0, 1, 309⟩,
  ⟨6727, 5000, 1349, 1000, 4, 10, 0, 0, 19⟩,
  ⟨1349, 1000, 1367, 1000, 1, 10, 0, 2, 69⟩,
  ⟨1367, 1000, 13749, 10000, 1, 5, 0, 0, 109⟩,
  ⟨13749, 10000, 1389, 1000, 4, 7, 0, 0, 9⟩,
  ⟨1389, 1000, 707, 500, 2, 2, 1, 0, 19⟩,
  ⟨707, 500, 147, 100, 2, 9, 0, 3, 9⟩,
  ⟨147, 100, 1473, 1000, 2, 9, 0, 3, 9⟩,
  ⟨1473, 1000, 14757, 10000, 4, 5, 1, 0, 69⟩,
  ⟨14757, 10000, 1499, 1000, 1, 2, 1, 0, 59⟩,
  ⟨1499, 1000, 14999, 10000, 1, 1, 2, 0, 149⟩,
  ⟨14999, 10000, 15023, 10000, 2, 10, 0, 2, 259⟩,
  ⟨15023, 10000, 1509, 1000, 1, 11, 0, 2, 169⟩,
  ⟨1509, 1000, 1519, 1000, 4, 11, 0, 1, 9⟩,
  ⟨1519, 1000, 39, 25, 1, 6, 0, 1, 29⟩,
  ⟨39, 25, 198, 125, 4, 5, 0, 0, 9⟩,
  ⟨198, 125, 83, 50, 1, 3, 0, 0, 19⟩,
  ⟨83, 50, 167, 100, 2, 8, 0, 2, 49⟩,
  ⟨167, 100, 4177, 2500, 2, 4, 1, 0, 669⟩,
  ⟨4177, 2500, 16733, 10000, 2, 2, 2, 0, 279⟩,
  ⟨16733, 10000, 4199, 2500, 2, 9, 0, 2, 129⟩,
  ⟨4199, 2500, 16867, 10000, 1, 11, 0, 2, 189⟩,
  ⟨16867, 10000, 69, 40, 2, 7, 0, 2, 19⟩,
  ⟨69, 40, 71, 40, 1, 11, 0, 3, 19⟩,
  ⟨71, 40, 39, 20, 1, 10, 0, 3, 9⟩,
  ⟨39, 20, 51, 25, 2, 4, 0, 1, 9⟩,
  ⟨51, 25, 223, 100, 1, 7, 0, 2, 9⟩,
  ⟨223, 100, 2249, 1000, 1, 2, 1, 0, 89⟩,
  ⟨2249, 1000, 59, 25, 2, 8, 0, 3, 9⟩,
  ⟨59, 25, 249, 100, 1, 2, 0, 0, 9⟩,
  ⟨249, 100, 251, 100, 4, 5, 0, 1, 9⟩,
  ⟨251, 100, 51, 20, 2, 9, 0, 3, 29⟩,
  ⟨51, 20, 129, 50, 2, 3, 0, 0, 39⟩,
  ⟨129, 50, 133, 50, 1, 11, 0, 3, 29⟩,
  ⟨133, 50, 1341, 500, 4, 7, 0, 2, 9⟩,
  ⟨1341, 500, 1357, 500, 3, 3, 0, 0, 19⟩,
  ⟨1357, 500, 2727, 1000, 2, 7, 0, 2, 49⟩,
  ⟨2727, 1000, 2749, 1000, 1, 2, 1, 0, 109⟩,
  ⟨2749, 1000, 344, 125, 1, 11, 0, 2, 309⟩,
  ⟨344, 125, 139, 50, 4, 9, 0, 3, 9⟩,
  ⟨139, 50, 559, 200, 2, 10, 0, 3, 89⟩,
  ⟨559, 200, 703, 250, 1, 4, 0, 0, 89⟩,
  ⟨703, 250, 147, 50, 2, 10, 0, 4, 9⟩,
  ⟨147, 50, 78, 25, 1, 4, 0, 1, 9⟩,
  ⟨78, 25, 79, 25, 2, 2, 0, 0, 9⟩,
  ⟨79, 25, 1583, 500, 1, 3, 1, 0, 379⟩,
  ⟨1583, 500, 3169, 1000, 2, 8, 0, 2, 179⟩,
  ⟨3169, 1000, 31699, 10000, 1, 1, 3, 0, 3169⟩,
  ⟨31699, 10000, 63403, 20000, 4, 4, 1, 0, 1009⟩,
  ⟨63403, 20000, 99069, 31250, 2, 8, 0, 0, 18009⟩,
  ⟨99069, 31250, 792569, 250000, 1, 11, 0, 0, 35709⟩,
  ⟨792569, 250000, 317031, 100000, 1, 6, 2, 0, 60869⟩,
  ⟨317031, 100000, 3170319, 1000000, 4, 7, 1, 0, 32189⟩,
  ⟨3170319, 1000000, 317033, 100000, 2, 2, 4, 0, 100509⟩,
  ⟨317033, 100000, 63409, 20000, 4, 7, 0, 0, 3219⟩,
]

private def chain1 : List Step := [
  ⟨63409, 20000, 6341, 2000, 2, 10, 0, 1, 11579⟩,
  ⟨6341, 2000, 792627, 250000, 4, 11, 0, 1, 32539⟩,
  ⟨792627, 250000, 15852543, 5000000, 2, 4, 4, 0, 2412509⟩,
  ⟨15852543, 5000000, 317050907, 100000000, 4, 6, 3, 0, 1015719⟩,
  ⟨317050907, 100000000, 317050999, 100000000, 1, 1, 6, 0, 3170509⟩,
  ⟨317050999, 100000000, 1981569, 625000, 1, 6, 4, 0, 6087379⟩,
  ⟨1981569, 625000, 317051047, 100000000, 1, 11, 3, 0, 35712629⟩,
  ⟨317051047, 100000000, 15852553, 5000000, 2, 5, 4, 0, 8041709⟩,
  ⟨15852553, 5000000, 63410213, 20000000, 2, 11, 2, 0, 28306819⟩,
  ⟨63410213, 20000000, 158525537, 50000000, 1, 8, 4, 0, 32466029⟩,
  ⟨158525537, 50000000, 31705111, 10000000, 4, 8, 2, 0, 1021019⟩,
  ⟨31705111, 10000000, 79262779, 25000000, 1, 7, 4, 0, 14203889⟩,
  ⟨79262779, 25000000, 3170511249, 1000000000, 1, 5, 5, 0, 25364089⟩,
  ⟨3170511249, 1000000000, 31705133, 10000000, 1, 7, 3, 0, 1420389⟩,
  ⟨31705133, 10000000, 495393, 156250, 2, 3, 4, 0, 603129⟩,
  ⟨495393, 156250, 634107, 200000, 1, 7, 2, 0, 142039⟩,
  ⟨634107, 200000, 317057, 100000, 1, 9, 1, 0, 73049⟩,
  ⟨317057, 100000, 1585289, 500000, 4, 5, 2, 0, 32039⟩,
  ⟨1585289, 500000, 3170583, 1000000, 1, 3, 4, 0, 380469⟩,
  ⟨3170583, 1000000, 31705841, 10000000, 2, 10, 1, 0, 1158059⟩,
  ⟨31705841, 10000000, 31705859, 10000000, 1, 10, 2, 0, 1623339⟩,
  ⟨31705859, 10000000, 15852937, 5000000, 2, 5, 3, 0, 804209⟩,
  ⟨15852937, 5000000, 15853, 5000, 4, 7, 1, 0, 32209⟩,
  ⟨15853, 5000, 49541, 15625, 1, 4, 3, 0, 101459⟩,
  ⟨49541, 15625, 1585327, 500000, 4, 6, 1, 0, 10159⟩,
  ⟨1585327, 500000, 49542, 15625, 2, 11, 0, 1, 28309⟩,
  ⟨49542, 15625, 3170713, 1000000, 4, 10, 0, 1, 10269⟩,
  ⟨3170713, 1000000, 158541, 50000, 4, 9, 0, 1, 3239⟩,
  ⟨158541, 50000, 1585449, 500000, 1, 8, 1, 0, 32469⟩,
  ⟨1585449, 500000, 1585469, 500000, 4, 4, 2, 0, 10109⟩,
  ⟨1585469, 500000, 3170999, 1000000, 1, 1, 4, 0, 31709⟩,
  ⟨3170999, 1000000, 3171039, 1000000, 4, 11, 0, 2, 3259⟩,
  ⟨3171039, 1000000, 198193, 62500, 2, 8, 0, 0, 18019⟩,
  ⟨198193, 62500, 79279, 25000, 1, 11, 0, 0, 35719⟩,
  ⟨79279, 25000, 3171249, 1000000, 1, 5, 2, 0, 25369⟩,
  ⟨3171249, 1000000, 317149, 100000, 3, 3, 2, 0, 3189⟩,
  ⟨317149, 100000, 317187, 100000, 1, 6, 1, 0, 6089⟩,
  ⟨317187, 100000, 7937, 2500, 3, 3, 1, 0, 319⟩,
  ⟨7937, 2500, 3177, 1000, 1, 6, 0, 0, 609⟩,
  ⟨3177, 1000, 1589, 500, 2, 2, 2, 0, 1009⟩,
  ⟨1589, 500, 158913, 50000, 1, 11, 0, 1, 3579⟩,
  ⟨158913, 50000, 79459, 25000, 4, 9, 0, 1, 3309⟩,
  ⟨79459, 25000, 317857, 100000, 1, 7, 1, 0, 14239⟩,
  ⟨317857, 100000, 31787, 10000, 2, 7, 0, 0, 6789⟩,
  ⟨31787, 10000, 317883, 100000, 4, 7, 0, 0, 3279⟩,
  ⟨317883, 100000, 3181, 1000, 2, 7, 0, 1, 679⟩,
  ⟨3181, 1000, 31819, 10000, 2, 5, 0, 0, 809⟩,
  ⟨31819, 10000, 6367, 2000, 1, 10, 0, 1, 1629⟩,
  ⟨6367, 2000, 159187, 50000, 4, 10, 0, 2, 1069⟩,
  ⟨159187, 50000, 3183753, 1000000, 2, 10, 0, 0, 116769⟩,
  ⟨3183753, 1000000, 159197, 50000, 2, 5, 1, 0, 8109⟩,
  ⟨159197, 50000, 3183999, 1000000, 1, 1, 4, 0, 31839⟩,
  ⟨3183999, 1000000, 636807, 200000, 4, 6, 1, 0, 10419⟩,
  ⟨636807, 200000, 19901, 6250, 2, 10, 0, 1, 11679⟩,
  ⟨19901, 6250, 318437, 100000, 1, 4, 2, 0, 10189⟩,
  ⟨318437, 100000, 318469, 100000, 3, 3, 2, 0, 3229⟩,
  ⟨318469, 100000, 15937, 5000, 1, 4, 1, 0, 1019⟩,
  ⟨15937, 5000, 799, 250, 1, 11, 0, 2, 359⟩,
  ⟨799, 250, 31999, 10000, 1, 1, 2, 0, 319⟩,
  ⟨31999, 10000, 6403, 2000, 2, 5, 0, 0, 819⟩,
  ⟨6403, 2000, 3203, 1000, 1, 10, 0, 1, 1639⟩,
  ⟨3203, 1000, 32043, 10000, 2, 7, 0, 1, 689⟩,
  ⟨32043, 10000, 3209, 1000, 2, 11, 0, 3, 289⟩,
  ⟨3209, 1000, 3227, 1000, 2, 7, 0, 2, 69⟩,
  ⟨3227, 1000, 3263, 1000, 2, 11, 0, 4, 29⟩,
  ⟨3263, 1000, 167, 50, 2, 8, 0, 3, 19⟩,
  ⟨167, 50, 1677, 500, 2, 5, 0, 1, 89⟩,
]

private def chain2 : List Step := [
  ⟨1677, 500, 3359, 1000, 2, 10, 0, 3, 129⟩,
  ⟨3359, 1000, 353, 100, 2, 5, 0, 2, 9⟩,
  ⟨353, 100, 71, 20, 1, 11, 0, 3, 39⟩,
  ⟨71, 20, 357, 100, 1, 7, 0, 1, 159⟩,
  ⟨357, 100, 3593, 1000, 4, 9, 0, 4, 9⟩,
  ⟨3593, 1000, 451, 125, 2, 9, 0, 3, 59⟩,
  ⟨451, 125, 729, 200, 1, 6, 0, 1, 69⟩,
  ⟨729, 200, 187, 50, 1, 5, 0, 1, 29⟩,
  ⟨187, 50, 39, 10, 1, 10, 0, 3, 19⟩,
  ⟨39, 10, 102, 25, 2, 3, 0, 1, 9⟩,
  ⟨102, 25, 217, 50, 1, 9, 0, 3, 9⟩,
  ⟨217, 50, 223, 50, 1, 7, 0, 2, 19⟩,
  ⟨223, 50, 93, 20, 2, 9, 0, 4, 9⟩,
  ⟨93, 20, 4687, 1000, 1, 6, 0, 1, 89⟩,
  ⟨4687, 1000, 1181, 250, 2, 8, 0, 3, 39⟩,
  ⟨1181, 250, 26, 5, 1, 6, 0, 2, 9⟩,
  ⟨26, 5, 521, 100, 4, 6, 0, 3, 19⟩,
  ⟨521, 100, 5210007, 1000000, 4, 6, 0, 3, 19⟩,
  ⟨5210007, 1000000, 52100073, 10000000, 2, 11, 0, 0, 764379⟩,
  ⟨52100073, 10000000, 651251, 125000, 2, 10, 1, 0, 3127009⟩,
  ⟨651251, 125000, 13025023, 2500000, 2, 7, 2, 0, 1824089⟩,
  ⟨13025023, 2500000, 521000999, 100000000, 1, 1, 6, 0, 5210009⟩,
  ⟨521000999, 100000000, 5210023, 1000000, 2, 7, 1, 0, 182409⟩,
  ⟨5210023, 1000000, 1302511, 250000, 1, 7, 2, 0, 233409⟩,
  ⟨1302511, 250000, 260507, 50000, 4, 8, 0, 2, 5429⟩,
  ⟨260507, 50000, 260517, 50000, 4, 5, 0, 0, 3839⟩,
  ⟨260517, 50000, 521041, 100000, 2, 9, 0, 1, 12509⟩,
  ⟨521041, 100000, 521129, 100000, 1, 11, 0, 1, 5869⟩,
  ⟨521129, 100000, 13031, 2500, 1, 5, 1, 0, 4169⟩,
  ⟨13031, 2500, 521267, 100000, 1, 9, 0, 0, 12009⟩,
  ⟨521267, 100000, 521309, 100000, 2, 8, 0, 1, 4869⟩,
  ⟨521309, 100000, 13037, 2500, 1, 10, 0, 1, 2669⟩,
  ⟨13037, 2500, 13039, 2500, 4, 4, 0, 0, 739⟩,
  ⟨13039, 2500, 521577, 100000, 4, 10, 0, 4, 1489⟩,
  ⟨521577, 100000, 52187, 10000, 1, 4, 1, 0, 1669⟩,
  ⟨52187, 10000, 260963, 50000, 4, 10, 0, 5, 149⟩,
  ⟨260963, 50000, 52201, 10000, 2, 5, 0, 0, 2179⟩,
  ⟨52201, 10000, 3263, 625, 2, 10, 0, 2, 3139⟩,
  ⟨3263, 625, 261049, 50000, 1, 7, 1, 0, 23389⟩,
  ⟨261049, 50000, 104427, 20000, 1, 9, 0, 0, 12029⟩,
  ⟨104427, 20000, 6529, 1250, 1, 7, 0, 0, 2339⟩,
  ⟨6529, 1250, 52249, 10000, 1, 2, 2, 0, 2089⟩,
  ⟨52249, 10000, 1311, 250, 4, 9, 0, 5, 29⟩,
  ⟨1311, 250, 133, 25, 1, 11, 0, 3, 59⟩,
  ⟨133, 25, 109, 20, 2, 7, 0, 3, 19⟩,
  ⟨109, 20, 5477, 1000, 2, 2, 0, 0, 29⟩,
  ⟨5477, 1000, 5499, 1000, 1, 2, 1, 0, 219⟩,
  ⟨5499, 1000, 281, 50, 4, 4, 0, 2, 9⟩,
  ⟨281, 50, 2821, 500, 1, 9, 0, 2, 129⟩,
  ⟨2821, 500, 577, 100, 2, 3, 0, 1, 19⟩,
  ⟨577, 100, 119, 20, 2, 11, 0, 5, 9⟩,
  ⟨119, 20, 156, 25, 1, 4, 0, 1, 19⟩,
  ⟨156, 25, 129, 20, 2, 4, 0, 2, 9⟩,
  ⟨129, 20, 329, 50, 2, 9, 0, 4, 19⟩,
  ⟨329, 50, 669, 100, 1, 7, 0, 2, 29⟩,
  ⟨669, 100, 6699, 1000, 1, 1, 2, 0, 669⟩,
  ⟨6699, 1000, 681, 100, 4, 6, 0, 4, 9⟩,
  ⟨681, 100, 1367, 200, 1, 8, 0, 2, 69⟩,
  ⟨1367, 200, 3421, 500, 4, 5, 0, 2, 149⟩,
  ⟨3421, 500, 856, 125, 4, 4, 0, 1, 219⟩,
  ⟨856, 125, 3437, 500, 1, 4, 0, 0, 219⟩,
  ⟨3437, 500, 13753, 2000, 4, 8, 0, 5, 49⟩,
  ⟨13753, 2000, 687659, 100000, 2, 5, 1, 0, 37829⟩,
  ⟨687659, 100000, 3439, 500, 2, 9, 0, 2, 2179⟩,
  ⟨3439, 500, 6879, 1000, 2, 7, 0, 1, 3179⟩,
  ⟨6879, 1000, 68799, 10000, 1, 1, 3, 0, 6879⟩,
]

private def chain3 : List Step := [
  ⟨68799, 10000, 344023, 50000, 4, 7, 0, 3, 729⟩,
  ⟨344023, 50000, 6880487, 1000000, 4, 6, 0, 1, 10609⟩,
  ⟨6880487, 1000000, 6880499, 1000000, 1, 2, 4, 0, 275219⟩,
  ⟨6880499, 1000000, 430033, 62500, 2, 4, 2, 0, 113619⟩,
  ⟨430033, 62500, 13761057, 2000000, 4, 7, 0, 0, 730049⟩,
  ⟨13761057, 2000000, 6880531, 1000000, 1, 4, 4, 0, 2201769⟩,
  ⟨6880531, 1000000, 6880539, 1000000, 4, 5, 1, 0, 154209⟩,
  ⟨6880539, 1000000, 13761081, 2000000, 4, 8, 0, 1, 502319⟩,
  ⟨13761081, 2000000, 2150169, 312500, 4, 4, 3, 0, 2241249⟩,
  ⟨2150169, 312500, 3440271, 500000, 4, 7, 0, 0, 730059⟩,
  ⟨3440271, 500000, 688054207, 100000000, 4, 9, 0, 1, 3456239⟩,
  ⟨688054207, 100000000, 3440271069, 500000000, 2, 7, 3, 0, 31813729⟩,
  ⟨3440271069, 500000000, 2752217, 400000, 1, 9, 3, 0, 15852769⟩,
  ⟨2752217, 400000, 8600679, 1250000, 2, 5, 3, 0, 3787349⟩,
  ⟨8600679, 1250000, 6880543229, 1000000000, 1, 6, 5, 0, 132106429⟩,
  ⟨6880543229, 1000000000, 137610867, 20000000, 4, 7, 1, 0, 7300609⟩,
  ⟨137610867, 20000000, 6880543359, 1000000000, 1, 8, 5, 0, 704567639⟩,
  ⟨6880543359, 1000000000, 344027169, 50000000, 4, 10, 0, 1, 23780849⟩,
  ⟨344027169, 50000000, 3440271701, 500000000, 1, 9, 4, 0, 158527719⟩,
  ⟨3440271701, 500000000, 68805434027, 10000000000, 1, 9, 4, 0, 158527719⟩,
  ⟨68805434027, 10000000000, 17201358509, 2500000000, 2, 7, 5, 0, 3181374169⟩,
  ⟨17201358509, 2500000000, 6880543409, 1000000000, 2, 10, 3, 0, 545378429⟩,
  ⟨6880543409, 1000000000, 6880543437, 1000000000, 1, 4, 6, 0, 220177389⟩,
  ⟨6880543437, 1000000000, 34402717193, 5000000000, 4, 10, 0, 0, 237808519⟩,
  ⟨34402717193, 5000000000, 344027187, 50000000, 1, 4, 5, 0, 22017739⟩,
  ⟨344027187, 50000000, 137610877, 20000000, 2, 9, 2, 0, 21815139⟩,
  ⟨137610877, 20000000, 13761089, 2000000, 3, 3, 4, 0, 3257379⟩,
  ⟨13761089, 2000000, 1376109, 200000, 2, 2, 5, 0, 4734189⟩,
  ⟨1376109, 200000, 68805477, 10000000, 4, 10, 0, 3, 237809⟩,
  ⟨68805477, 10000000, 6880553, 1000000, 2, 10, 0, 0, 545379⟩,
  ⟨6880553, 1000000, 13761117, 2000000, 3, 3, 3, 0, 325739⟩,
  ⟨13761117, 2000000, 344029, 50000, 1, 7, 2, 0, 308249⟩,
  ⟨344029, 50000, 1720147, 250000, 2, 5, 2, 0, 378739⟩,
  ⟨1720147, 250000, 68805959, 10000000, 4, 6, 0, 0, 106109⟩,
  ⟨68805959, 10000000, 430039, 62500, 1, 4, 3, 0, 220179⟩,
  ⟨430039, 62500, 6880679, 1000000, 2, 10, 0, 1, 54539⟩,
  ⟨6880679, 1000000, 137617, 20000, 1, 10, 0, 0, 35229⟩,
  ⟨137617, 20000, 688109, 100000, 4, 10, 0, 5, 2379⟩,
  ⟨688109, 100000, 172031, 25000, 1, 4, 2, 0, 22019⟩,
  ⟨172031, 25000, 688137, 100000, 4, 9, 0, 4, 3459⟩,
  ⟨688137, 100000, 3440693, 500000, 4, 10, 0, 4, 23809⟩,
  ⟨3440693, 500000, 430087, 62500, 1, 11, 1, 0, 775119⟩,
  ⟨430087, 62500, 6881403, 1000000, 4, 7, 0, 1, 73069⟩,
  ⟨6881403, 1000000, 3440703, 500000, 1, 6, 3, 0, 1321229⟩,
  ⟨3440703, 500000, 68814093, 10000000, 2, 8, 1, 0, 848579⟩,
  ⟨68814093, 10000000, 1720359, 250000, 2, 4, 2, 0, 113649⟩,
  ⟨1720359, 250000, 6881453, 1000000, 2, 11, 0, 1, 133349⟩,
  ⟨6881453, 1000000, 688149, 100000, 2, 8, 0, 0, 84859⟩,
  ⟨688149, 100000, 688169, 100000, 1, 7, 1, 0, 30829⟩,
  ⟨688169, 100000, 344119, 50000, 3, 3, 1, 0, 3259⟩,
  ⟨344119, 50000, 68829, 10000, 2, 5, 0, 0, 3789⟩,
  ⟨68829, 10000, 68833, 10000, 1, 3, 2, 0, 8259⟩,
  ⟨68833, 10000, 1723, 250, 2, 5, 0, 1, 379⟩,
  ⟨1723, 250, 69, 10, 2, 7, 0, 2, 319⟩,
  ⟨69, 10, 699, 100, 1, 1, 1, 0, 69⟩,
  ⟨699, 100, 707, 100, 2, 3, 0, 1, 29⟩,
  ⟨707, 100, 71, 10, 1, 11, 0, 3, 79⟩,
  ⟨71, 10, 747, 100, 2, 8, 0, 4, 9⟩,
  ⟨747, 100, 7499, 1000, 1, 2, 0, 0, 29⟩,
  ⟨7499, 1000, 7511, 1000, 2, 9, 0, 3, 259⟩,
  ⟨7511, 1000, 83, 10, 1, 3, 0, 1, 9⟩,
  ⟨83, 10, 887, 100, 1, 11, 0, 4, 9⟩,
  ⟨887, 100, 97, 10, 1, 8, 0, 3, 9⟩,
  ⟨97, 10, 999, 100, 1, 1, 0, 0, 9⟩,
  ⟨999, 100, 10, 1, 1, 6, 0, 2, 19⟩,
]

private lemma chain0_ok : checkChain 1 1 63409 20000 chain0 = true := by decide
private lemma chain1_ok : checkChain 63409 20000 1677 500 chain1 = true := by decide
private lemma chain2_ok : checkChain 1677 500 68799 10000 chain2 = true := by decide
private lemma chain3_ok : checkChain 68799 10000 10 1 chain3 = true := by decide

private lemma nine_mem_digits_of_div_mod : ∀ (j x : ℕ), x / 10 ^ j % 10 = 9 → 9 ∈ Nat.digits 10 x
  | 0, x, h => by
    have hx : x ≠ 0 := by intro hx0; subst hx0; simp at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    simp at h
    rw [h]
    exact List.mem_cons_self
  | j + 1, x, h => by
    have hdiv : (x / 10) / 10 ^ j % 10 = 9 := by
      rwa [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
    have hx10 : x / 10 ≠ 0 := by
      intro h0; rw [h0] at hdiv; simp at hdiv
    have hx : 0 < x := by omega
    rw [Nat.digits_def' (by decide) hx]
    exact List.mem_cons_of_mem _ (nine_mem_digits_of_div_mod j (x / 10) hdiv)

private lemma digit_eq_nine_of_bounds {X Q T : ℕ}
    (hlo : Q * 10 ^ T ≤ X) (hhi : X < (Q + 1) * 10 ^ T) (hQ : Q % 10 = 9) :
    X / 10 ^ T % 10 = 9 := by
  have hpos : 0 < 10 ^ T := by positivity
  have h1 : Q ≤ X / 10 ^ T := (Nat.le_div_iff_mul_le hpos).mpr hlo
  have h2 : X / 10 ^ T < Q + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
  have hdiv : X / 10 ^ T = Q := by omega
  rw [hdiv, hQ]

private lemma cube_div_exact {a r : ℕ} (hr : 0 < r) (hq : 28160 * a ^ 2 < 10 ^ r) :
    (2 + 10 ^ r * a) ^ 3 / (10 ^ r) ^ 4 = a ^ 3 / 10 ^ r := by
  set D := 10 ^ r
  have hDpos : 0 < D := by positivity
  have hD10 : 10 ≤ D := by
    calc 10 = 10 ^ 1 := by decide
      _ ≤ 10 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hD4pos : 0 < D ^ 4 := by positivity
  have hrem_small : 6 * a ^ 2 * D ^ 2 + 12 * a * D + 8 < D ^ 3 := by
    have h1 : 6 * a ^ 2 + 1 ≤ D := by omega
    have h2 : 12 * a * D + 8 < D ^ 2 := by
      have : 12 * a + 1 ≤ D := by nlinarith
      nlinarith
    nlinarith
  have hexp : (2 + D * a) ^ 3 =
      (a ^ 3 / D) * D ^ 4 + ((a ^ 3 % D) * D ^ 3 + (6 * a ^ 2 * D ^ 2 + 12 * a * D + 8)) := by
    have hdiv := Nat.div_add_mod (a ^ 3) D
    have hcube : (2 + D * a) ^ 3 = a ^ 3 * D ^ 3 + (6 * a ^ 2 * D ^ 2 + 12 * a * D + 8) := by ring
    rw [hcube]
    have hmul : a ^ 3 * D ^ 3 = (a ^ 3 / D) * D ^ 4 + (a ^ 3 % D) * D ^ 3 := by
      calc a ^ 3 * D ^ 3 = (D * (a ^ 3 / D) + a ^ 3 % D) * D ^ 3 := by rw [hdiv]
        _ = (a ^ 3 / D) * D ^ 4 + (a ^ 3 % D) * D ^ 3 := by ring
    omega
  have hrem_lt : (a ^ 3 % D) * D ^ 3 + (6 * a ^ 2 * D ^ 2 + 12 * a * D + 8) < D ^ 4 := by
    have hmod : a ^ 3 % D + 1 ≤ D := Nat.mod_lt (a ^ 3) hDpos
    have h3 : (a ^ 3 % D) * D ^ 3 + D ^ 3 ≤ D ^ 4 := by
      calc (a ^ 3 % D) * D ^ 3 + D ^ 3 = (a ^ 3 % D + 1) * D ^ 3 := by ring
        _ ≤ D * D ^ 3 := Nat.mul_le_mul_right _ hmod
        _ = D ^ 4 := by ring
    omega
  rw [hexp, add_comm, Nat.add_mul_div_right _ _ hD4pos, Nat.div_eq_of_lt hrem_lt, zero_add]

private lemma pow_approx_bounds {a r k : ℕ} (hk4 : 4 ≤ k) (hk11 : k ≤ 11)
    (hbig : 2 * 10 ^ 15 ≤ 10 ^ r * a) :
    a ^ k * 10 ^ (r * (k - 4)) ≤ (2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4 ∧
    10 ^ 13 * ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) ≤
      (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4))) := by
  have hD4pos : 0 < (10 ^ r) ^ 4 := by positivity
  have hfac : (10 ^ r * a) ^ k = a ^ k * 10 ^ (r * (k - 4)) * (10 ^ r) ^ 4 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (10 ^ (r * k)) (a ^ k), mul_assoc, ← pow_add]
    congr 2; rw [← mul_add, Nat.sub_add_cancel hk4]
  constructor
  · have hle : (10 ^ r * a) ^ k ≤ (2 + 10 ^ r * a) ^ k := Nat.pow_le_pow_left (by omega) k
    rw [hfac] at hle
    exact (Nat.le_div_iff_mul_le hD4pos).mpr hle
  · have hlin : 10 ^ 15 * (2 + 10 ^ r * a) ≤ (10 ^ 15 + 1) * (10 ^ r * a) := by omega
    have hpow := Nat.pow_le_pow_left hlin k
    rw [mul_pow, mul_pow] at hpow
    have hconst : 10 ^ 13 * (10 ^ 15 + 1) ^ k ≤ (10 ^ 13 + 1) * (10 ^ 15) ^ k := by
      interval_cases k <;> decide
    have hmul : (10 ^ 15) ^ k * (10 ^ 13 * (2 + 10 ^ r * a) ^ k) ≤
        (10 ^ 15) ^ k * ((10 ^ 13 + 1) * (10 ^ r * a) ^ k) := by
      calc (10 ^ 15) ^ k * (10 ^ 13 * (2 + 10 ^ r * a) ^ k)
          = 10 ^ 13 * ((10 ^ 15) ^ k * (2 + 10 ^ r * a) ^ k) := by ring
        _ ≤ 10 ^ 13 * ((10 ^ 15 + 1) ^ k * (10 ^ r * a) ^ k) := Nat.mul_le_mul_left _ hpow
        _ = (10 ^ 13 * (10 ^ 15 + 1) ^ k) * (10 ^ r * a) ^ k := by ring
        _ ≤ ((10 ^ 13 + 1) * (10 ^ 15) ^ k) * (10 ^ r * a) ^ k := Nat.mul_le_mul_right _ hconst
        _ = (10 ^ 15) ^ k * ((10 ^ 13 + 1) * (10 ^ r * a) ^ k) := by ring
    have hmain : 10 ^ 13 * (2 + 10 ^ r * a) ^ k ≤ (10 ^ 13 + 1) * (10 ^ r * a) ^ k :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    rw [hfac] at hmain
    have hdiv_le : 10 ^ 13 * ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) * (10 ^ r) ^ 4 ≤
        (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4))) * (10 ^ r) ^ 4 := by
      calc 10 ^ 13 * ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) * (10 ^ r) ^ 4
          = 10 ^ 13 * (((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) * (10 ^ r) ^ 4) := by ring
        _ ≤ 10 ^ 13 * (2 + 10 ^ r * a) ^ k := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4)) * (10 ^ r) ^ 4) := hmain
        _ = (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4))) * (10 ^ r) ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_right hdiv_le hD4pos

private lemma step_elim {a r m : ℕ} (hm : 7 ≤ m)
    (hno9_lin : ∀ k, 1 ≤ k → k ≤ 11 → ∀ j, (k * 2 ^ (k - 1) * a) / 10 ^ j % 10 ≠ 9)
    (hno9_quad : ∀ k, 2 ≤ k → k ≤ 11 → ∀ j, (k.choose 2 * 2 ^ (k - 2) * a ^ 2) / 10 ^ j % 10 ≠ 9)
    (hno9_cube : ∀ j, a ^ 3 / 10 ^ j % 10 ≠ 9)
    (hno9_pow : ∀ k, 4 ≤ k → k ≤ 11 → ∀ j, ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) / 10 ^ j % 10 ≠ 9)
    (hpow_bnd : ∀ k, 4 ≤ k → k ≤ 11 →
      a ^ k * 10 ^ (r * (k - 4)) ≤ (2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4 ∧
      10 ^ 13 * ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) ≤ (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4))))
    {s : Step} (hchk : checkStep s = true)
    (hlo : s.p1 * 10 ^ m ≤ s.q1 * a) (hhi : s.q2 * a ≤ s.p2 * 10 ^ m) : False := by
  unfold checkStep at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hq1, hq2⟩, hQ9⟩, hshL⟩, hkind⟩, hlo_ineq⟩, hhi_ineq⟩ := hchk
  have hpow_lo : ∀ d : ℕ, s.p1 ^ d * 10 ^ (d * m) ≤ s.q1 ^ d * a ^ d := by
    intro d
    have := Nat.pow_le_pow_left hlo d
    rwa [mul_pow, mul_pow, ← pow_mul, mul_comm m d] at this
  have hpow_hi : ∀ d : ℕ, s.q2 ^ d * a ^ d ≤ s.p2 ^ d * 10 ^ (d * m) := by
    intro d
    have := Nat.pow_le_pow_left hhi d
    rwa [mul_pow, mul_pow, ← pow_mul, mul_comm m d] at this
  rcases hkind with ((⟨⟨hk1, hklo⟩, hkhi⟩ | ⟨⟨hk2, hklo⟩, hkhi⟩) | ⟨hk3, hkeq⟩) | ⟨⟨hk4, hklo⟩, hkhi⟩
  · have hc : stepCoeff s.kind s.k = s.k * 2 ^ (s.k - 1) := by simp [stepCoeff, hk1]
    have hd : stepDeg s.kind s.k = 1 := by simp [stepDeg, hk1]
    rw [hc, hd, pow_one, pow_one] at hlo_ineq hhi_ineq
    simp [hk1] at hhi_ineq
    set X := s.k * 2 ^ (s.k - 1) * a
    set T := m + s.shR - s.shL
    have hT : T + s.shL = m + s.shR := by omega
    have hXlo : s.Q * 10 ^ T ≤ X := by
      have h1 : s.q1 * (s.Q * 10 ^ T) * 10 ^ s.shL ≤ s.q1 * X * 10 ^ s.shL := by
        calc s.q1 * (s.Q * 10 ^ T) * 10 ^ s.shL
            = s.Q * 10 ^ (T + s.shL) * s.q1 := by rw [pow_add]; ring
          _ = (s.Q * 10 ^ s.shR * s.q1) * 10 ^ m := by rw [hT, pow_add]; ring
          _ ≤ (s.k * 2 ^ (s.k - 1) * s.p1 * 10 ^ s.shL) * 10 ^ m := Nat.mul_le_mul_right _ hlo_ineq
          _ = s.k * 2 ^ (s.k - 1) * (s.p1 * 10 ^ m) * 10 ^ s.shL := by ring
          _ ≤ s.k * 2 ^ (s.k - 1) * (s.q1 * a) * 10 ^ s.shL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
          _ = s.q1 * X * 10 ^ s.shL := by dsimp only [X]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < 10 ^ s.shL)
      exact Nat.le_of_mul_le_mul_left h2 hq1
    have hXhi : X < (s.Q + 1) * 10 ^ T := by
      have h1 : s.q2 * X * 10 ^ s.shL < s.q2 * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by
        calc s.q2 * X * 10 ^ s.shL
            = s.k * 2 ^ (s.k - 1) * (s.q2 * a) * 10 ^ s.shL := by dsimp only [X]; ring
          _ ≤ s.k * 2 ^ (s.k - 1) * (s.p2 * 10 ^ m) * 10 ^ s.shL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi)
          _ = (s.k * 2 ^ (s.k - 1) * s.p2 * 10 ^ s.shL) * 10 ^ m := by ring
          _ < ((s.Q + 1) * 10 ^ s.shR * s.q2) * 10 ^ m := Nat.mul_lt_mul_of_pos_right hhi_ineq (by positivity)
          _ = (s.Q + 1) * 10 ^ (T + s.shL) * s.q2 := by rw [hT, pow_add]; ring
          _ = s.q2 * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by rw [pow_add]; ring
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      exact Nat.lt_of_mul_lt_mul_left h2
    exact hno9_lin s.k hklo hkhi T (digit_eq_nine_of_bounds hXlo hXhi hQ9)
  · have hc : stepCoeff s.kind s.k = s.k.choose 2 * 2 ^ (s.k - 2) := by simp [stepCoeff, hk2]
    have hd : stepDeg s.kind s.k = 2 := by simp [stepDeg, hk2]
    rw [hc, hd] at hlo_ineq hhi_ineq
    simp [hk2] at hhi_ineq
    set X := s.k.choose 2 * 2 ^ (s.k - 2) * a ^ 2
    set T := 2 * m + s.shR - s.shL
    have hT : T + s.shL = 2 * m + s.shR := by omega
    have hlo2 := hpow_lo 2
    have hhi2 := hpow_hi 2
    have hXlo : s.Q * 10 ^ T ≤ X := by
      have h1 : s.q1 ^ 2 * (s.Q * 10 ^ T) * 10 ^ s.shL ≤ s.q1 ^ 2 * X * 10 ^ s.shL := by
        calc s.q1 ^ 2 * (s.Q * 10 ^ T) * 10 ^ s.shL
            = s.Q * 10 ^ (T + s.shL) * s.q1 ^ 2 := by rw [pow_add]; ring
          _ = (s.Q * 10 ^ s.shR * s.q1 ^ 2) * 10 ^ (2 * m) := by rw [hT, pow_add]; ring
          _ ≤ (s.k.choose 2 * 2 ^ (s.k - 2) * s.p1 ^ 2 * 10 ^ s.shL) * 10 ^ (2 * m) := Nat.mul_le_mul_right _ hlo_ineq
          _ = s.k.choose 2 * 2 ^ (s.k - 2) * (s.p1 ^ 2 * 10 ^ (2 * m)) * 10 ^ s.shL := by ring
          _ ≤ s.k.choose 2 * 2 ^ (s.k - 2) * (s.q1 ^ 2 * a ^ 2) * 10 ^ s.shL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo2)
          _ = s.q1 ^ 2 * X * 10 ^ s.shL := by dsimp only [X]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < 10 ^ s.shL)
      exact Nat.le_of_mul_le_mul_left h2 (pow_pos hq1 2)
    have hXhi : X < (s.Q + 1) * 10 ^ T := by
      have h1 : s.q2 ^ 2 * X * 10 ^ s.shL < s.q2 ^ 2 * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by
        calc s.q2 ^ 2 * X * 10 ^ s.shL
            = s.k.choose 2 * 2 ^ (s.k - 2) * (s.q2 ^ 2 * a ^ 2) * 10 ^ s.shL := by dsimp only [X]; ring
          _ ≤ s.k.choose 2 * 2 ^ (s.k - 2) * (s.p2 ^ 2 * 10 ^ (2 * m)) * 10 ^ s.shL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi2)
          _ = (s.k.choose 2 * 2 ^ (s.k - 2) * s.p2 ^ 2 * 10 ^ s.shL) * 10 ^ (2 * m) := by ring
          _ < ((s.Q + 1) * 10 ^ s.shR * s.q2 ^ 2) * 10 ^ (2 * m) := Nat.mul_lt_mul_of_pos_right hhi_ineq (by positivity)
          _ = (s.Q + 1) * 10 ^ (T + s.shL) * s.q2 ^ 2 := by rw [hT, pow_add]; ring
          _ = s.q2 ^ 2 * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by rw [pow_add]; ring
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      exact Nat.lt_of_mul_lt_mul_left h2
    exact hno9_quad s.k hklo hkhi T (digit_eq_nine_of_bounds hXlo hXhi hQ9)
  · have hc : stepCoeff s.kind s.k = 1 := by simp [stepCoeff, hk3]
    have hd : stepDeg s.kind s.k = 3 := by simp [stepDeg, hk3, hkeq]
    rw [hc, hd, one_mul] at hlo_ineq hhi_ineq
    simp [hk3] at hhi_ineq
    set T := 3 * m + s.shR - s.shL
    have hT : T + s.shL = 3 * m + s.shR := by omega
    have hlo3 := hpow_lo 3
    have hhi3 := hpow_hi 3
    have hXlo : s.Q * 10 ^ T ≤ a ^ 3 := by
      have h1 : s.q1 ^ 3 * (s.Q * 10 ^ T) * 10 ^ s.shL ≤ s.q1 ^ 3 * a ^ 3 * 10 ^ s.shL := by
        calc s.q1 ^ 3 * (s.Q * 10 ^ T) * 10 ^ s.shL
            = s.Q * 10 ^ (T + s.shL) * s.q1 ^ 3 := by rw [pow_add]; ring
          _ = (s.Q * 10 ^ s.shR * s.q1 ^ 3) * 10 ^ (3 * m) := by rw [hT, pow_add]; ring
          _ ≤ (s.p1 ^ 3 * 10 ^ s.shL) * 10 ^ (3 * m) := Nat.mul_le_mul_right _ hlo_ineq
          _ = (s.p1 ^ 3 * 10 ^ (3 * m)) * 10 ^ s.shL := by ring
          _ ≤ (s.q1 ^ 3 * a ^ 3) * 10 ^ s.shL := Nat.mul_le_mul_right _ hlo3
      have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < 10 ^ s.shL)
      exact Nat.le_of_mul_le_mul_left h2 (pow_pos hq1 3)
    have hXhi : a ^ 3 < (s.Q + 1) * 10 ^ T := by
      have h1 : s.q2 ^ 3 * a ^ 3 * 10 ^ s.shL < s.q2 ^ 3 * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by
        calc s.q2 ^ 3 * a ^ 3 * 10 ^ s.shL
            ≤ (s.p2 ^ 3 * 10 ^ (3 * m)) * 10 ^ s.shL := Nat.mul_le_mul_right _ hhi3
          _ = (s.p2 ^ 3 * 10 ^ s.shL) * 10 ^ (3 * m) := by ring
          _ < ((s.Q + 1) * 10 ^ s.shR * s.q2 ^ 3) * 10 ^ (3 * m) := Nat.mul_lt_mul_of_pos_right hhi_ineq (by positivity)
          _ = (s.Q + 1) * 10 ^ (T + s.shL) * s.q2 ^ 3 := by rw [hT, pow_add]; ring
          _ = s.q2 ^ 3 * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by rw [pow_add]; ring
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      exact Nat.lt_of_mul_lt_mul_left h2
    exact hno9_cube T (digit_eq_nine_of_bounds hXlo hXhi hQ9)
  · have hc : stepCoeff s.kind s.k = 1 := by simp [stepCoeff, hk4]
    have hd : stepDeg s.kind s.k = s.k := by simp [stepDeg, hk4]
    rw [hc, hd, one_mul] at hlo_ineq hhi_ineq
    simp [hk4] at hhi_ineq
    set Y := (2 + 10 ^ r * a) ^ s.k / (10 ^ r) ^ 4
    obtain ⟨hYlo_raw, hYhi_raw⟩ := hpow_bnd s.k hklo hkhi
    set T := s.k * m + r * (s.k - 4) + s.shR - s.shL
    have hT : T + s.shL = s.k * m + r * (s.k - 4) + s.shR := by
      have : 4 * 7 ≤ s.k * m := Nat.mul_le_mul hklo hm
      omega
    have hlok := hpow_lo s.k
    have hhik := hpow_hi s.k
    have hYlo : s.Q * 10 ^ T ≤ Y := by
      have h1 : s.q1 ^ s.k * (s.Q * 10 ^ T) * 10 ^ s.shL ≤ s.q1 ^ s.k * Y * 10 ^ s.shL := by
        calc s.q1 ^ s.k * (s.Q * 10 ^ T) * 10 ^ s.shL
            = s.Q * 10 ^ (T + s.shL) * s.q1 ^ s.k := by rw [pow_add]; ring
          _ = (s.Q * 10 ^ s.shR * s.q1 ^ s.k) * 10 ^ (s.k * m) * 10 ^ (r * (s.k - 4)) := by
                rw [hT, pow_add, pow_add]; ring
          _ ≤ (s.p1 ^ s.k * 10 ^ s.shL) * 10 ^ (s.k * m) * 10 ^ (r * (s.k - 4)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlo_ineq)
          _ = (s.p1 ^ s.k * 10 ^ (s.k * m)) * 10 ^ (r * (s.k - 4)) * 10 ^ s.shL := by ring
          _ ≤ (s.q1 ^ s.k * a ^ s.k) * 10 ^ (r * (s.k - 4)) * 10 ^ s.shL :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlok)
          _ = s.q1 ^ s.k * (a ^ s.k * 10 ^ (r * (s.k - 4))) * 10 ^ s.shL := by ring
          _ ≤ s.q1 ^ s.k * Y * 10 ^ s.shL :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hYlo_raw)
      have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity : 0 < 10 ^ s.shL)
      exact Nat.le_of_mul_le_mul_left h2 (pow_pos hq1 s.k)
    have hYhi : Y < (s.Q + 1) * 10 ^ T := by
      have h1 : 10 ^ 13 * s.q2 ^ s.k * Y * 10 ^ s.shL <
          10 ^ 13 * s.q2 ^ s.k * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by
        calc 10 ^ 13 * s.q2 ^ s.k * Y * 10 ^ s.shL
            = s.q2 ^ s.k * (10 ^ 13 * Y) * 10 ^ s.shL := by ring
          _ ≤ s.q2 ^ s.k * ((10 ^ 13 + 1) * (a ^ s.k * 10 ^ (r * (s.k - 4)))) * 10 ^ s.shL :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hYhi_raw)
          _ = (10 ^ 13 + 1) * (s.q2 ^ s.k * a ^ s.k) * 10 ^ (r * (s.k - 4)) * 10 ^ s.shL := by ring
          _ ≤ (10 ^ 13 + 1) * (s.p2 ^ s.k * 10 ^ (s.k * m)) * 10 ^ (r * (s.k - 4)) * 10 ^ s.shL :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhik))
          _ = ((10 ^ 13 + 1) * s.p2 ^ s.k * 10 ^ s.shL) * 10 ^ (s.k * m) * 10 ^ (r * (s.k - 4)) := by ring
          _ < (10 ^ 13 * (s.Q + 1) * 10 ^ s.shR * s.q2 ^ s.k) * 10 ^ (s.k * m) * 10 ^ (r * (s.k - 4)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hhi_ineq (by positivity)) (by positivity)
          _ = 10 ^ 13 * (s.Q + 1) * 10 ^ (T + s.shL) * s.q2 ^ s.k := by
                rw [hT, pow_add, pow_add]; ring
          _ = 10 ^ 13 * s.q2 ^ s.k * ((s.Q + 1) * 10 ^ T) * 10 ^ s.shL := by rw [pow_add]; ring
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      exact Nat.lt_of_mul_lt_mul_left h2
    exact hno9_pow s.k hklo hkhi T (digit_eq_nine_of_bounds hYlo hYhi hQ9)

private lemma checkChain_advance {a r m : ℕ} (hm : 7 ≤ m)
    (hno9_lin : ∀ k, 1 ≤ k → k ≤ 11 → ∀ j, (k * 2 ^ (k - 1) * a) / 10 ^ j % 10 ≠ 9)
    (hno9_quad : ∀ k, 2 ≤ k → k ≤ 11 → ∀ j, (k.choose 2 * 2 ^ (k - 2) * a ^ 2) / 10 ^ j % 10 ≠ 9)
    (hno9_cube : ∀ j, a ^ 3 / 10 ^ j % 10 ≠ 9)
    (hno9_pow : ∀ k, 4 ≤ k → k ≤ 11 → ∀ j, ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) / 10 ^ j % 10 ≠ 9)
    (hpow_bnd : ∀ k, 4 ≤ k → k ≤ 11 →
      a ^ k * 10 ^ (r * (k - 4)) ≤ (2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4 ∧
      10 ^ 13 * ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) ≤ (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4)))) :
    ∀ (pS qS pE qE : ℕ) (L : List Step),
      checkChain pS qS pE qE L = true → pS * 10 ^ m ≤ qS * a → pE * 10 ^ m ≤ qE * a
  | pS, qS, pE, qE, [], hchk, hlo => by
    unfold checkChain at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [← hchk.1, ← hchk.2]; exact hlo
  | pS, qS, pE, qE, s :: rest, hchk, hlo => by
    unfold checkChain at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hp1, hq1⟩, hstep⟩, hrest⟩ := hchk
    have hlo' : s.p1 * 10 ^ m ≤ s.q1 * a := by rw [hp1, hq1]; exact hlo
    by_cases hle : s.q2 * a ≤ s.p2 * 10 ^ m
    · exfalso
      exact step_elim hm hno9_lin hno9_quad hno9_cube hno9_pow hpow_bnd hstep hlo' hle
    · exact checkChain_advance hm hno9_lin hno9_quad hno9_cube hno9_pow hpow_bnd
        s.p2 s.q2 pE qE rest hrest (by omega)

private theorem main_H2 :
    ∀ a r : ℕ, 0 < r → a % 10 ≠ 0 → 28160 * a ^ 2 < 10 ^ r → 1000 * 10 ^ r ≤ a ^ 3 →
      (∀ k ≤ 11, ∀ j < r, k * a * 2 ^ (k - 1) / 10 ^ j % 10 ≠ 9 ∧
        k.choose 2 * a ^ 2 * 2 ^ (k - 2) / 10 ^ j % 10 ≠ 9 ∧
        k.choose 3 * a ^ 3 * 2 ^ (k - 3) / 10 ^ j % 10 ≠ 9) →
      ∃ k ≤ 11, 9 ∈ Nat.digits 10 ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) := by
  intro a r hr ha10 hq hc hmiss
  by_contra hnone
  simp only [not_exists, not_and] at hnone
  have ha_pos : 0 < a := by omega
  have ha_big : 28160000 < a := by
    have h1 : 28160000 * a ^ 2 < a ^ 3 := by omega
    have ha2 : 0 < a ^ 2 := by positivity
    nlinarith
  set m := Nat.log 10 a
  have hm_ge : 7 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have h10ra : 2 * 10 ^ 15 ≤ 10 ^ r * a := by
    have h1 : 28160 * a ^ 3 < 10 ^ r * a := by nlinarith
    have h2 : 2 * 10 ^ 15 ≤ 28160 * a ^ 3 := by nlinarith
    omega
  have hno9_lin : ∀ k, 1 ≤ k → k ≤ 11 → ∀ j, (k * 2 ^ (k - 1) * a) / 10 ^ j % 10 ≠ 9 := by
    intro k hk1 hk11 j
    by_cases hj : j < r
    · have h1 := (hmiss k hk11 j hj).1
      rwa [mul_right_comm] at h1
    · have hc_le : k * 2 ^ (k - 1) ≤ 11264 := by interval_cases k <;> decide
      have hlt : k * 2 ^ (k - 1) * a < 10 ^ j := by
        have h1 : k * 2 ^ (k - 1) * a < 10 ^ r := by nlinarith
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt]; decide
  have hno9_quad : ∀ k, 2 ≤ k → k ≤ 11 → ∀ j, (k.choose 2 * 2 ^ (k - 2) * a ^ 2) / 10 ^ j % 10 ≠ 9 := by
    intro k hk2 hk11 j
    by_cases hj : j < r
    · have h1 := (hmiss k hk11 j hj).2.1
      rwa [mul_right_comm] at h1
    · have hc_le : k.choose 2 * 2 ^ (k - 2) ≤ 28160 := by interval_cases k <;> decide
      have hlt : k.choose 2 * 2 ^ (k - 2) * a ^ 2 < 10 ^ j := by
        have h1 : k.choose 2 * 2 ^ (k - 2) * a ^ 2 < 10 ^ r := by nlinarith
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt]; decide
  have hno9_cube : ∀ j, a ^ 3 / 10 ^ j % 10 ≠ 9 := by
    intro j
    by_cases hj : j < r
    · have h1 := (hmiss 3 (by decide) j hj).2.2
      simpa using h1
    · intro h9
      have hdiv_eq : a ^ 3 / 10 ^ j = ((2 + 10 ^ r * a) ^ 3 / (10 ^ r) ^ 4) / 10 ^ (j - r) := by
        rw [cube_div_exact hr hq, Nat.div_div_eq_div_mul, ← pow_add, show r + (j - r) = j by omega]
      rw [hdiv_eq] at h9
      exact hnone 3 (by decide) (nine_mem_digits_of_div_mod (j - r) _ h9)
  have hno9_pow : ∀ k, 4 ≤ k → k ≤ 11 → ∀ j, ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) / 10 ^ j % 10 ≠ 9 := by
    intro k _ hk11 j h9
    exact hnone k hk11 (nine_mem_digits_of_div_mod j _ h9)
  have hpow_bnd : ∀ k, 4 ≤ k → k ≤ 11 →
      a ^ k * 10 ^ (r * (k - 4)) ≤ (2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4 ∧
      10 ^ 13 * ((2 + 10 ^ r * a) ^ k / (10 ^ r) ^ 4) ≤ (10 ^ 13 + 1) * (a ^ k * 10 ^ (r * (k - 4))) :=
    fun k hk4 hk11 => pow_approx_bounds hk4 hk11 h10ra
  have h0 : 1 * 10 ^ m ≤ 1 * a := by
    simpa using Nat.pow_log_le_self 10 ha_pos.ne'
  have h1 := checkChain_advance hm_ge hno9_lin hno9_quad hno9_cube hno9_pow hpow_bnd _ _ _ _ chain0 chain0_ok h0
  have h2 := checkChain_advance hm_ge hno9_lin hno9_quad hno9_cube hno9_pow hpow_bnd _ _ _ _ chain1 chain1_ok h1
  have h3 := checkChain_advance hm_ge hno9_lin hno9_quad hno9_cube hno9_pow hpow_bnd _ _ _ _ chain2 chain2_ok h2
  have h4 := checkChain_advance hm_ge hno9_lin hno9_quad hno9_cube hno9_pow hpow_bnd _ _ _ _ chain3 chain3_ok h3
  have hlt : a < 10 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) a
  rw [pow_succ'] at hlt
  omega

end A391120H2

theorem OMA.solution : OMA.R_oeis_a391120_R3_H1_R1.H2 := A391120H2.main_H2
