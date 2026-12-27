import OMAReductions.R_oeis_a398229_R2

/-!
# Binary continuants through degree ten and translation by one

Credit: @Qwert-ly

Each octal digit encodes a quotient. The low digit is the head of the word.
The checker evaluates its tail first, with seven digits of fuel.
-/

namespace OMA.R_oeis_a398229_R2_H1_R2

open Polynomial OMA.S_oeis_a398229

def H1 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 10 < s.natDegree →
    Irreducible s →
    (∀ i : ℕ, (∀ j : ℕ, j < i → s.coeff j = (s.comp (X + 1)).coeff j) →
      s.coeff i = 0 ∨ (s.comp (X + 1)).coeff i = 1) →
    ∃ u : List (ZMod 2)[X], (∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont u = s

def H2 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 10 < s.natDegree →
    ¬ Irreducible s → s.eval 0 = 1 → s.eval 1 = 1 →
    (∀ i : ℕ, (∀ j : ℕ, j < i → s.coeff j = (s.comp (X + 1)).coeff j) →
      s.coeff i = 0 ∨ (s.comp (X + 1)).coeff i = 1) →
    ∃ u : List (ZMod 2)[X], (∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont u = s

def H3 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 10 < s.natDegree →
    s.eval 0 = 0 →
    (∀ i : ℕ, (∀ j : ℕ, j < i → s.coeff j = (s.comp (X + 1)).coeff j) →
      s.coeff i = 0 ∨ (s.comp (X + 1)).coeff i = 1) →
    ∃ u : List (ZMod 2)[X], (∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont u = s

section Helpers

private abbrev P := (ZMod 2)[X]

private def Valid (u : List P) : Prop :=
  ∀ q ∈ u, q.natDegree = 1 ∨ q.natDegree = 2

private def Rep (s : P) : Prop := ∃ u, Valid u ∧ cont u = s

private lemma binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private noncomputable def E (n : ℕ) : P :=
  ∑ j ∈ Finset.range n, if n.testBit j then X ^ j else 0

private lemma bit (n i : ℕ) :
    (E n).coeff i = if n.testBit i then 1 else 0 := by
  unfold E
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · cases h : n.testBit i <;> simp [h, coeff_X_pow]
  · intro j _ h
    cases hb : n.testBit j <;> simp [hb, coeff_X_pow, Ne.symm h]
  · intro h
    have hi : n ≤ i := by simpa using h
    simp [Nat.testBit_lt_two_pow (lt_of_le_of_lt hi Nat.lt_two_pow_self)]

private lemma e0 : E 0 = 0 := by simp [E]
private lemma e1 : E 1 = 1 := by simp [E, Nat.testBit_zero]

private lemma exor (a b : ℕ) : E (a ^^^ b) = E a + E b := by
  apply Polynomial.ext
  intro i
  rw [coeff_add, bit, bit, bit, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private lemma sh (a : ℕ) : E (a <<< 1) = X * E a := by
  apply Polynomial.ext
  intro i
  cases i with
  | zero => rw [bit, Nat.testBit_shiftLeft, coeff_X_mul_zero] <;> rfl
  | succ i => rw [coeff_X_mul, bit, bit, Nat.testBit_shiftLeft] <;> simp

private lemma sh2 (a : ℕ) : E (a <<< 2) = X * (X * E a) := by
  change E (a <<< (1 + 1)) = _
  rw [Nat.shiftLeft_add, sh, sh]

private lemma bound {n k : ℕ} (hn : n < 2 ^ (k+1)) : (E n).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h : n < 2 ^ i := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hi)
  simp [bit, Nat.testBit_lt_two_pow h]

private lemma encode (s : P) (k : ℕ) :
    ∃ n : ℕ, n < 2 ^ k ∧ ∀ i < k, (E n).coeff i = s.coeff i := by
  induction k with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, he⟩ := ih
    rcases binary (s.coeff k) with h | h
    · refine ⟨n, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · simp [bit, Nat.testBit_lt_two_pow hn, h]
      · exact he i hl
    · refine ⟨2^k + n, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · simp [bit, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn, h]
      · rw [bit, Nat.testBit_two_pow_add_gt hl, ← bit, he i hl]

private lemma digit (q : ℕ) (lo : 2 ≤ q) (hi : q < 8) :
    (E q).natDegree = 1 ∨ (E q).natDegree = 2 := by
  have h : (E q).natDegree ≤ 2 := bound (k := 2) hi
  have hb : q.testBit 1 = true ∨ q.testBit 2 = true := by
    interval_cases q <;> decide
  by_contra bad
  have hz := natDegree_le_iff_coeff_eq_zero.mp (show (E q).natDegree ≤ 0 by omega)
  rcases hb with hb | hb
  · simpa [bit, hb] using hz 1 (by decide)
  · simpa [bit, hb] using hz 2 (by decide)

private def mulDigit (q a : ℕ) : ℕ :=
  match q with
  | 2 => a <<< 1
  | 3 => (a <<< 1) ^^^ a
  | 4 => a <<< 2
  | 5 => (a <<< 2) ^^^ a
  | 6 => (a <<< 2) ^^^ (a <<< 1)
  | _ => ((a <<< 2) ^^^ (a <<< 1)) ^^^ a

private lemma mul_ok (q a : ℕ) (lo : 2 ≤ q) (hi : q < 8) :
    E (mulDigit q a) = E q * E a := by
  have he : q = mulDigit q 1 := by interval_cases q <;> decide
  rw [show E q = E (mulDigit q 1) from congrArg E he]
  interval_cases q <;> simp only [mulDigit, exor, sh2, sh, e1] <;> ring

private def decode : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, w => if w == 0 then some (1, 0) else none
  | k+1, w =>
    if w == 0 then some (1, 0)
    else if w % 8 < 2 then none
    else match decode k (w / 8) with
      | none => none
      | some (a,b) => some (mulDigit (w % 8) a ^^^ b, a)

private lemma basePair : ∃ u, Valid u ∧ aux u = (E 1, E 0) :=
  ⟨[], by simp [Valid], by simp [aux, e1, e0]⟩

private lemma sound (k w a b : ℕ) (h : decode k w = some (a,b)) :
    ∃ u, Valid u ∧ aux u = (E a, E b) := by
  induction k generalizing w a b with
  | zero =>
    rw [decode] at h
    split at h
    · cases h
      exact basePair
    · contradiction
  | succ k ih =>
    rw [decode] at h
    split at h
    · cases h
      exact basePair
    split at h
    · contradiction
    have lo : 2 ≤ w % 8 := by omega
    have hi : w % 8 < 8 := Nat.mod_lt _ (by decide)
    cases hd : decode k (w / 8) with
    | none => simp [hd] at h
    | some p =>
      obtain ⟨x,y⟩ := p
      obtain ⟨u,hu,ha⟩ := ih _ _ _ hd
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨E (w % 8) :: u, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact digit _ lo hi
        · exact hu q hq
      · simp only [aux, ha, exor, mul_ok _ _ lo hi]

private def checkBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w :: ws =>
    (match decode 7 w with
     | none => false
     | some p => p.1 == n) && checkBlock (n+1) ws

private def Covers (l r : ℕ) : Prop := ∀ n, l ≤ n → n < r → Rep (E n)

private lemma block {n : ℕ} {ws : List ℕ} (h : checkBlock n ws = true) :
    Covers n (n + ws.length) := by
  induction ws generalizing n with
  | nil => intro i hl hr; simp only [List.length_nil] at hr; omega
  | cons w ws ih =>
    rw [checkBlock, Bool.and_eq_true] at h
    intro i hl hr
    rw [List.length_cons] at hr
    rcases Nat.eq_or_lt_of_le hl with rfl | lt
    · have he := h.1
      cases hd : decode 7 w with
      | none => simp [hd] at he
      | some p =>
        obtain ⟨a,b⟩ := p
        simp only [hd, beq_iff_eq] at he
        obtain ⟨u,hu,ha⟩ := sound _ _ _ _ hd
        exact ⟨u,hu,by simp only [cont, ha, he]⟩
    · exact ih h.2 i lt (by omega)

private lemma joinBlocks {a b c : ℕ} (l : Covers a b) (r : Covers b c) : Covers a c := by
  intro n hn hn'
  by_cases h : n < b
  · exact l n hn h
  · exact r n (by omega) hn'

private theorem blk_0 : checkBlock 8
    [31,20,211,21,154,22,29,23,45,36,1179,55,63,37,148,159,178,38,47,222,150,39,156,46,190,183,341,252,245,173,164,238] = true := by decide

private theorem blk_1 : checkBlock 40
    [406,239,286,253,182,230,172,165,284,189,247,175,166,237,180,228,174,246,229,181,414,167,188,342,292,495,1815,383,357,301,1311,374] = true := by decide

private theorem blk_2 : checkBlock 72
    [1263,423,318,311,1277,1206,1339,1365,300,293,310,1214,487,365,1375,319,375,382,1197,431,1515,1188,1403,1310,308,1212,294,1260,1387,366,373,1191] = true := by decide

private theorem blk_3 : checkBlock 104
    [1373,1205,2205,511,446,317,359,303,316,1190,1876,295,1309,367,1503,381,438,309,302,358,1199,1767,503,447,2790,9570,10402,1917,2020,1335,2725,1342] = true := by decide

private theorem blk_4 : checkBlock 136
    [1831,1468,2461,1510,9957,1852,3327,1447,13558,1316,1407,2238,1845,1983,9902,1454,1519,2518,1325,1398,1533,1381,10146,1388,13717,1406,2038,1399,1975,2230,10910,1982] = true := by decide

private theorem blk_5 : checkBlock 168
    [1469,1518,1916,1839,1455,1853,2910,1525,1902,1334,2525,1380,2399,1324,2301,1317,9975,1446,1343,9407,3030,1460,2287,1830,1341,1383,1535,1980,1327,2326,1959,1404] = true := by decide

private theorem blk_6 : checkBlock 200
    [2741,1463,14550,1470,10140,1854,1847,1526,9892,1828,13495,1397,2463,1390,1973,2526,2839,1332,1453,2295,1910,1318,2237,1837,3038,1452,1892,1445,2044,1462,1829,9893] = true := by decide

private theorem blk_7 : checkBlock 232
    [9620,1958,1471,1326,2814,1333,9910,1382,1391,1981,2030,2229,1405,10452,3263,1508,1918,2284,1517,1319,9404,1340,10170,2222,2853,2412,75606,2485,2349,2405,9717,10991] = true := by decide

private theorem blk_8 : checkBlock 264
    [14771,2422,12060,13620,10101,16213,11186,2478,4023,2340,10036,10647,11050,11229,2557,3575,2431,3047,10471,9598,10022,11732,2543,2879,10213,9581,9638,9535,3439,10167,11438,3005] = true := by decide

private theorem blk_9 : checkBlock 296
    [3054,10230,14319,2935,14678,2991,2942,11243,9526,9724,10516,10738,10404,2492,13751,3367,11038,2471,9516,2366,13814,2534,9703,2359,16251,2556,10166,11679,2413,10594,10942,10493] = true := by decide

private theorem blk_10 : checkBlock 328
    [2367,10746,13670,2990,10156,2535,2934,13815,15147,2341,11733,10086,12090,2348,10674,9639,9660,2470,10983,2943,10231,2358,13733,3055,10652,11943,9508,10023,10711,9653,10422,9599] = true := by decide

private theorem blk_11 : checkBlock 360
    [18389,4031,9646,10221,10526,11067,3583,10990,2983,2878,10646,2423,2871,14516,2479,2430,3375,3431,11235,3518,11763,3511,2493,2549,16315,9709,2869,11734,2477,9511,10658,2421] = true := by decide

private theorem blk_12 : checkBlock 392
    [10940,11051,9532,2414,10164,2862,2918,11122,3070,2342,14127,11551,10038,3063,10215,3007,12247,2356,10028,3959,3567,9700,3455,9597,9719,2550,2855,2494,14253,2407,2351,2487] = true := by decide

private theorem blk_13 : checkBlock 424
    [17751,2428,10524,3495,9518,2533,2365,3390,10644,2941,9654,11037,10420,10159,10229,10589,2559,11437,11747,2927,15606,9637,11706,10222,3503,11429,21750,2877,2541,3454,2429,10722] = true := by decide

private theorem blk_14 : checkBlock 456
    [9636,2863,2999,2919,3062,10214,2415,3006,10046,2343,9524,3071,11156,15803,11446,10039,9510,11508,12007,10486,11030,2364,14676,14262,10999,2933,3895,9596,13676,3559,3391,9519] = true := by decide

private theorem blk_15 : checkBlock 488
    [2495,13807,11221,2551,9575,9533,2926,2558,10595,10092,12052,2854,10428,2406,10085,2350,15275,2469,9662,2357,9701,2420,12218,9655,14631,11183,18596,17845,17700,11134,20215,16246] = true := by decide

private theorem blk_16 : checkBlock 520
    [19126,15861,11580,11246,12070,15805,11127,20446,77717,22999,12084,23278,14820,22382,11253,11197,16173,16309,77163,15791,12196,11559,15359,16229,10684,10740,19116,23285,16255,15340,16367,11645] = true := by decide

private theorem blk_17 : checkBlock 552
    [15165,11757,96507,15333,76471,12142,18773,19637,17765,18292,75622,10726,15151,10551,16381,18430,20311,14829,18423,10663,10558,11631,18222,20143,12135,10677,11174,14839,15653,15221,15277,10604] = true := by decide

private theorem blk_18 : checkBlock 584
    [15716,18413,76786,22005,11062,10541,10597,15660,11767,11045,77149,11711,11188,10614,17726,15214,23327,11108,10670,15782,75135,11774,24543,12093,20134,12287,10532,14638,14694,11685,11239,11636] = true := by decide

private theorem blk_19 : checkBlock 616
    [11692,11071,24030,11573,18622,16183,17852,10749,14757,19623,11702,10623,14645,17831,95595,11117,75053,75126,75247,11260,11566,10735,14708,24478,17895,11756,12214,20247,14775,11581,81815,15164] = true := by decide

private theorem blk_20 : checkBlock 648
    [12078,14782,76063,11644,11749,17701,14838,18623,109499,22454,21941,12197,14828,12148,14716,11703,16237,12085,11710,11766,11623,17764,18214,11567,87831,11238,20156,11063,15229,10685,10741,83189] = true := by decide

private theorem blk_21 : checkBlock 680
    [11070,11175,23733,16294,12279,12223,15860,16182,15671,22701,18293,23966,11196,76586,18903,10622,15215,21999,75197,15678,24239,10734,10615,16172,20382,15351,23293,12269,77566,18300,11109,10559] = true := by decide

private theorem blk_22 : checkBlock 712
    [11558,12157,27838,14644,76565,11116,10727,11189,15797,14630,11182,15717,17783,10748,26046,12143,11684,18237,21815,11126,77279,10605,75949,19871,76189,15743,10662,12260,17909,15855,16317,11630] = true := by decide

private theorem blk_23 : checkBlock 744
    [10550,11261,12092,17839,19134,15150,21990,14709,10676,26878,18405,10533,85243,11135,16303,25903,14702,11693,10540,10596,28631,15269,110253,11247,23277,19869,12198,11119,12086,24247,22381,14654] = true := by decide

private theorem blk_24 : checkBlock 776
    [11708,16238,14647,24534,22774,11764,14822,15741,18598,16245,107884,19423,11582,11133,17702,11245,16301,11575,12076,10751,12212,12132,77662,11687,18277,19229,75638,10543,10599,15223,18710,12284] = true := by decide

private theorem blk_25 : checkBlock 808
    [21862,24295,10686,15230,15279,18284,24351,10742,15293,10557,18612,19180,10725,12095,12263,11047,19701,18221,76542,16166,81687,10732,15844,10620,10534,18406,14773,15158,83686,15807,14700,15863] = true := by decide

private theorem blk_26 : checkBlock 840
    [18775,11638,11694,14693,15870,76731,20439,16252,10660,11199,10548,11628,11255,14766,16175,15284,18901,11565,76255,18420,14710,11701,11621,11262,11054,12158,11190,11773,16383,24302,15213,11110] = true := by decide

private theorem blk_27 : checkBlock 872
    [10613,19926,15781,14719,19646,10669,12151,23294,22447,11124,84219,10606,11180,19639,12277,15798,75181,11759,77674,97003,20374,11061,15718,11173,10668,28639,81636,10612,11046,12262,15149,15205] = true := by decide

private theorem blk_28 : checkBlock 904
    [19413,10661,27326,15285,26471,12199,91884,10549,22782,10598,10678,18414,10542,15222,16253,22439,16365,14701,76534,11583,12220,15654,11751,17703,11574,10750,11686,76702,11125,27902,15726,11181] = true := by decide

private theorem blk_29 : checkBlock 936
    [10743,24470,18620,16356,76125,21821,14692,10687,23959,77565,76219,15140,18295,14646,20309,11557,11700,11118,11564,14758,15357,22327,26558,11620,14718,11709,12206,19700,16319,16375,11765,12150] = true := by decide

private theorem blk_30 : checkBlock 968
    [75620,10724,10556,15292,24317,11263,14830,92830,18407,10535,85907,11646,20199,15334,12133,15159,19638,12140,75119,11695,19862,19733,11639,18668,15862,15806,12068,11244,21870,11132,19927,15663] = true := by decide

private theorem blk_31 : checkBlock 1000
    [11237,10607,15799,11069,17846,75686,18356,16300,83875,15677,11198,16230,18342,11254,15852,17829,11111,11191,81181,10621,22511,10733,17836,16310,23341,22893,604396,27967,18724,28583,84787,28471] = true := by decide

private theorem blk_32 : checkBlock 1032
    [118587,20285,28135,80292,92459,88037,80894,19452,76788,19309,20453,23477,28478,20348,87991,76732,31159,76158,96699,18941,92142,27134,108910,109951,23918,76606,19959,18815,89052,89557,142815,19903] = true := by decide

private theorem blk_33 : checkBlock 1064
    [77822,84778,609942,19263,88054,20407,83751,85684,19431,23414,20327,20271,76221,20470,76774,109860,96605,18927,85882,19966,88317,126295,130807,22847,32575,18796,23549,31231,19244,19828,27062,19877] = true := by decide

private theorem blk_34 : checkBlock 1096
    [26926,85853,97014,18869,84395,77302,96949,77246,18789,19237,77733,77239,24445,18733,80301,80686,122654,80245,85732,93491,77684,19765,19380,84220,24431,80812,23535,18806,85994,77180,81790,121021] = true := by decide

private theorem blk_35 : checkBlock 1128
    [126749,77285,91517,94138,19894,22950,19254,85782,89503,81783,161183,141662,19366,77292,19758,19814,18862,77750,84255,22838,80693,84719,77117,20479,118100,27647,88814,84466,19772,80252,81916,76797] = true := by decide

private theorem blk_36 : checkBlock 1160
    [80679,85334,93675,81773,96055,28543,77796,28655,80189,93428,117084,88476,116084,26919,94172,83381,84381,32127,31679,85810,97236,76198,18876,18932,93050,76076,95535,76132,85471,84451,18750,80231] = true := by decide

private theorem blk_37 : checkBlock 1192
    [141599,24574,89437,77173,80175,18855,83877,19751,87359,76212,24511,24567,87405,84318,125172,18743,92445,81727,97707,87925,77229,18918,20262,81895,83245,97463,83814,81319,19445,19389,76095,28030] = true := by decide

private theorem blk_38 : checkBlock 1224
    [116543,20397,113462,80751,81701,19949,27582,76589,81764,26991,20341,91958,27495,84206,153269,19837,92004,27439,76725,23029,122020,77805,76652,22973,97203,19326,84283,24422,23022,19823,88255,22903] = true := by decide

private theorem blk_39 : checkBlock 1256
    [84645,85238,96244,76284,91583,23526,84141,19375,83828,24502,22910,23911,19319,20334,84820,23855,76662,23463,24054,19438,83966,77108,76141,23358,23405,28591,28535,88045,18732,18788,600866,28031] = true := by decide

private theorem blk_40 : checkBlock 1288
    [92523,28143,89978,20349,91647,23037,81908,84851,24381,28542,96735,80181,93042,18725,18868,19453,85750,20461,89082,31671,81215,77620,124390,27646,81261,94167,113596,24566,24367,24423,18742,23023] = true := by decide

private theorem blk_41 : checkBlock 1320
    [129812,23527,24062,84387,93471,83759,97975,19327,179671,20335,96252,92503,18854,24055,19750,76663,81719,91516,603967,22911,81831,19439,76782,85918,19301,19245,114604,76094,20284,18797,88995,83902] = true := by decide

private theorem blk_42 : checkBlock 1352
    [22965,89878,19829,81206,93107,77741,85846,76199,32639,22829,31743,18940,23861,19308,27574,19381,92335,129268,83389,76262,129206,19885,77167,26990,18919,19822,85740,20263,84732,84767,77181,81252] = true := by decide

private theorem blk_43 : checkBlock 1384
    [19374,23990,22902,80757,94036,80375,126907,81332,140797,141542,89828,80382,23910,23854,93973,18751,85909,91621,24575,81189,77293,23462,77678,19318,19902,19958,95613,18863,94202,18814,80764,85859] = true := by decide

private theorem blk_44 : checkBlock 1416
    [22839,19367,19815,88758,20406,76710,19262,19759,88820,81903,92603,77758,18807,77615,124268,18926,23847,19430,96126,19255,84830,22846,20270,84198,87423,18877,76581,76150,18933,85276,27070,77629] = true := by decide

private theorem blk_45 : checkBlock 1448
    [27966,85172,19941,20389,80823,80743,130295,117014,26983,76588,113076,19444,85229,80830,19388,77303,157349,20277,85874,26927,77692,19773,80886,27063,83309,23919,23471,109037,83263,77221,145390,20478] = true := by decide

private theorem blk_46 : checkBlock 1480
    [76285,125243,84718,83876,93357,76607,81782,23422,110575,24430,84347,19967,85435,76068,81341,98133,88062,77228,20471,20415,94115,81397,92853,23415,76796,77238,23485,23541,76271,32063,88237,31167] = true := by decide

private theorem blk_47 : checkBlock 1512
    [88853,81278,87535,97699,97059,81390,87861,27503,128375,28479,28647,80188,87341,80356,81327,81765,81845,77158,83822,27135,110589,92005,76159,23933,23469,31095,27623,19965,18740,27119,18852,31543] = true := by decide

private theorem blk_48 : checkBlock 1544
    [109357,80228,89565,28095,28151,20413,76668,87356,116135,84274,93483,27007,84915,27455,89950,87983,97723,28158,83261,92412,28519,28463,28606,80879,81325,24375,600311,19391,113468,24039,18726,96052] = true := by decide

private theorem blk_49 : checkBlock 1576
    [83767,20350,19447,76734,23038,80893,98227,77695,76157,19951,88830,23406,20343,109988,634548,20399,76727,23031,81703,19839,93691,81269,76269,19454,83942,84222,122542,19302,85279,85975,85669,77742] = true := by decide

private theorem blk_50 : checkBlock 1608
    [128804,18798,118195,80359,19382,23974,19246,23862,85734,22830,80821,84835,96747,122604,80191,81316,19886,22966,22886,19830,95597,23334,109551,89522,32703,32255,113982,77182,80758,77669,19372,77294] = true := by decide

private theorem blk_51 : checkBlock 1640
    [109934,19316,114612,81901,77749,77613,22837,81190,19813,19253,83956,19365,88867,18861,77231,96428,97118,80814,18805,85676,77676,19757,129302,77175,83820,77100,23343,22895,98038,77236,90076,24438] = true := by decide

private theorem blk_52 : checkBlock 1672
    [23934,23399,24046,18943,86010,97139,84205,23479,20455,23542,92006,20287,85307,85802,81213,23927,96495,19311,89579,23983,76654,77093,81766,23486,122260,23021,23357,109500,84716,23997,124735,87852] = true := by decide

private theorem blk_53 : checkBlock 1704
    [85811,22909,95677,24053,92916,28015,108926,31039,81780,19437,83830,19325,84317,27567,76223,20476,87845,20333,81829,76279,88954,27518,88319,84467,83373,27943,31615,80702,19260,84252,128956,19956] = true := by decide

private theorem blk_54 : checkBlock 1736
    [80317,18812,85405,18924,91519,80373,19900,89500,26942,76214,117439,76708,116076,18749,110070,76134,120118,20261,18917,92076,24573,76596,77812,27047,18878,81855,112934,81911,85923,19879,22823,85342] = true := by decide

private theorem blk_55 : checkBlock 1768
    [24559,18934,24447,76197,77798,84959,98134,19767,92837,18871,92475,122875,20390,19942,19774,18735,77735,120101,18791,19239,77165,76204,20278,89075,23533,83878,23421,88342,18748,88805,88301,18916] = true := by decide

private theorem blk_56 : checkBlock 1800
    [28663,28607,31551,31103,85974,83365,148717,20477,89403,76070,85756,77230,114086,77174,81263,88554,85183,98235,601559,28670,93863,32191,85911,80316,81389,24551,23407,84660,89907,85164,118571,19455] = true := by decide

private theorem blk_57 : checkBlock 1832
    [91501,84923,84447,80183,91455,77164,76798,88468,88413,77157,84970,23039,85371,20463,81277,18727,121815,76196,85866,98141,77101,76084,94164,85463,76646,77743,19303,22974,83391,19383,23863,20342] = true := by decide

private theorem blk_58 : checkBlock 1864
    [20398,76726,113572,19247,142589,18799,23975,19950,19390,22831,112942,81212,19831,24374,22967,76149,140591,23335,24038,19887,88918,19446,76205,22887,20325,19261,19429,28087,19957,18925,76660,88442] = true := by decide

private theorem blk_59 : checkBlock 1896
    [89261,19901,83964,27006,27454,76142,77295,18813,32767,27118,26999,27447,83749,80815,28094,19436,28007,81828,113068,22845,76709,19324,110509,27951,81788,77286,89844,27631,19252,125343,19892,77118] = true := by decide

private theorem blk_60 : checkBlock 1928
    [77605,31607,83838,96046,600994,18804,18860,93653,93148,77612,121022,24061,126359,18741,80173,84786,24509,27519,83311,76669,26934,19749,113511,18853,94101,85411,80677,77622,96669,23935,18734,89558] = true := by decide

private theorem blk_61 : checkBlock 1960
    [116206,83428,81847,84655,18870,24047,19238,18790,129198,77244,84475,85749,19878,24446,19766,22822,81910,77300,83325,80684,179959,24558,80740,23543,19943,20391,22894,18942,88038,76261,116094,110519] = true := by decide

private theorem blk_62 : checkBlock 1992
    [88946,87479,89515,81324,76093,23398,80255,19775,143031,20454,18935,76268,83950,88875,120636,76156,80367,98155,96998,77631,23926,19310,20286,18879,76079,19373,19317,27510,80381,84403,20412,26943] = true := by decide

private theorem blk_63 : checkBlock 2024
    [87975,97694,84734,19964,93599,19821,97108,89083,76772,22957,634597,23349,85742,83260,31031,76222,86002,76604,27111,93662,93079,22901,23989,76278] = true := by decide

private lemma cover_8_72 : Covers 8 72 :=
  joinBlocks (block blk_0) (block blk_1)
private lemma cover_72_136 : Covers 72 136 :=
  joinBlocks (block blk_2) (block blk_3)
private lemma cover_136_200 : Covers 136 200 :=
  joinBlocks (block blk_4) (block blk_5)
private lemma cover_200_264 : Covers 200 264 :=
  joinBlocks (block blk_6) (block blk_7)
private lemma cover_264_328 : Covers 264 328 :=
  joinBlocks (block blk_8) (block blk_9)
private lemma cover_328_392 : Covers 328 392 :=
  joinBlocks (block blk_10) (block blk_11)
private lemma cover_392_456 : Covers 392 456 :=
  joinBlocks (block blk_12) (block blk_13)
private lemma cover_456_520 : Covers 456 520 :=
  joinBlocks (block blk_14) (block blk_15)
private lemma cover_520_584 : Covers 520 584 :=
  joinBlocks (block blk_16) (block blk_17)
private lemma cover_584_648 : Covers 584 648 :=
  joinBlocks (block blk_18) (block blk_19)
private lemma cover_648_712 : Covers 648 712 :=
  joinBlocks (block blk_20) (block blk_21)
private lemma cover_712_776 : Covers 712 776 :=
  joinBlocks (block blk_22) (block blk_23)
private lemma cover_776_840 : Covers 776 840 :=
  joinBlocks (block blk_24) (block blk_25)
private lemma cover_840_904 : Covers 840 904 :=
  joinBlocks (block blk_26) (block blk_27)
private lemma cover_904_968 : Covers 904 968 :=
  joinBlocks (block blk_28) (block blk_29)
private lemma cover_968_1032 : Covers 968 1032 :=
  joinBlocks (block blk_30) (block blk_31)
private lemma cover_1032_1096 : Covers 1032 1096 :=
  joinBlocks (block blk_32) (block blk_33)
private lemma cover_1096_1160 : Covers 1096 1160 :=
  joinBlocks (block blk_34) (block blk_35)
private lemma cover_1160_1224 : Covers 1160 1224 :=
  joinBlocks (block blk_36) (block blk_37)
private lemma cover_1224_1288 : Covers 1224 1288 :=
  joinBlocks (block blk_38) (block blk_39)
private lemma cover_1288_1352 : Covers 1288 1352 :=
  joinBlocks (block blk_40) (block blk_41)
private lemma cover_1352_1416 : Covers 1352 1416 :=
  joinBlocks (block blk_42) (block blk_43)
private lemma cover_1416_1480 : Covers 1416 1480 :=
  joinBlocks (block blk_44) (block blk_45)
private lemma cover_1480_1544 : Covers 1480 1544 :=
  joinBlocks (block blk_46) (block blk_47)
private lemma cover_1544_1608 : Covers 1544 1608 :=
  joinBlocks (block blk_48) (block blk_49)
private lemma cover_1608_1672 : Covers 1608 1672 :=
  joinBlocks (block blk_50) (block blk_51)
private lemma cover_1672_1736 : Covers 1672 1736 :=
  joinBlocks (block blk_52) (block blk_53)
private lemma cover_1736_1800 : Covers 1736 1800 :=
  joinBlocks (block blk_54) (block blk_55)
private lemma cover_1800_1864 : Covers 1800 1864 :=
  joinBlocks (block blk_56) (block blk_57)
private lemma cover_1864_1928 : Covers 1864 1928 :=
  joinBlocks (block blk_58) (block blk_59)
private lemma cover_1928_1992 : Covers 1928 1992 :=
  joinBlocks (block blk_60) (block blk_61)
private lemma cover_1992_2048 : Covers 1992 2048 :=
  joinBlocks (block blk_62) (block blk_63)
private lemma cover_8_136 : Covers 8 136 :=
  joinBlocks cover_8_72 cover_72_136
private lemma cover_136_264 : Covers 136 264 :=
  joinBlocks cover_136_200 cover_200_264
private lemma cover_264_392 : Covers 264 392 :=
  joinBlocks cover_264_328 cover_328_392
private lemma cover_392_520 : Covers 392 520 :=
  joinBlocks cover_392_456 cover_456_520
private lemma cover_520_648 : Covers 520 648 :=
  joinBlocks cover_520_584 cover_584_648
private lemma cover_648_776 : Covers 648 776 :=
  joinBlocks cover_648_712 cover_712_776
private lemma cover_776_904 : Covers 776 904 :=
  joinBlocks cover_776_840 cover_840_904
private lemma cover_904_1032 : Covers 904 1032 :=
  joinBlocks cover_904_968 cover_968_1032
private lemma cover_1032_1160 : Covers 1032 1160 :=
  joinBlocks cover_1032_1096 cover_1096_1160
private lemma cover_1160_1288 : Covers 1160 1288 :=
  joinBlocks cover_1160_1224 cover_1224_1288
private lemma cover_1288_1416 : Covers 1288 1416 :=
  joinBlocks cover_1288_1352 cover_1352_1416
private lemma cover_1416_1544 : Covers 1416 1544 :=
  joinBlocks cover_1416_1480 cover_1480_1544
private lemma cover_1544_1672 : Covers 1544 1672 :=
  joinBlocks cover_1544_1608 cover_1608_1672
private lemma cover_1672_1800 : Covers 1672 1800 :=
  joinBlocks cover_1672_1736 cover_1736_1800
private lemma cover_1800_1928 : Covers 1800 1928 :=
  joinBlocks cover_1800_1864 cover_1864_1928
private lemma cover_1928_2048 : Covers 1928 2048 :=
  joinBlocks cover_1928_1992 cover_1992_2048
private lemma cover_8_264 : Covers 8 264 :=
  joinBlocks cover_8_136 cover_136_264
private lemma cover_264_520 : Covers 264 520 :=
  joinBlocks cover_264_392 cover_392_520
private lemma cover_520_776 : Covers 520 776 :=
  joinBlocks cover_520_648 cover_648_776
private lemma cover_776_1032 : Covers 776 1032 :=
  joinBlocks cover_776_904 cover_904_1032
private lemma cover_1032_1288 : Covers 1032 1288 :=
  joinBlocks cover_1032_1160 cover_1160_1288
private lemma cover_1288_1544 : Covers 1288 1544 :=
  joinBlocks cover_1288_1416 cover_1416_1544
private lemma cover_1544_1800 : Covers 1544 1800 :=
  joinBlocks cover_1544_1672 cover_1672_1800
private lemma cover_1800_2048 : Covers 1800 2048 :=
  joinBlocks cover_1800_1928 cover_1928_2048
private lemma cover_8_520 : Covers 8 520 :=
  joinBlocks cover_8_264 cover_264_520
private lemma cover_520_1032 : Covers 520 1032 :=
  joinBlocks cover_520_776 cover_776_1032
private lemma cover_1032_1544 : Covers 1032 1544 :=
  joinBlocks cover_1032_1288 cover_1288_1544
private lemma cover_1544_2048 : Covers 1544 2048 :=
  joinBlocks cover_1544_1800 cover_1800_2048
private lemma cover_8_1032 : Covers 8 1032 :=
  joinBlocks cover_8_520 cover_520_1032
private lemma cover_1032_2048 : Covers 1032 2048 :=
  joinBlocks cover_1032_1544 cover_1544_2048
private lemma cover_8_2048 : Covers 8 2048 :=
  joinBlocks cover_8_1032 cover_1032_2048

private lemma small (s : P) (lo : 3 ≤ s.natDegree) (hi : s.natDegree ≤ 10) : Rep s := by
  obtain ⟨n, hn, he⟩ := encode s 11
  have hb : (E n).natDegree ≤ 10 := bound (k := 10) hn
  have hs : E n = s := by
    apply Polynomial.ext
    intro i
    by_cases h : i < 11
    · exact he i h
    · rw [coeff_eq_zero_of_natDegree_lt (show (E n).natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show s.natDegree < i by omega)]
  have hl : 8 ≤ n := by
    by_contra! h
    have hh : (E n).natDegree ≤ 2 := bound (k := 2) h
    rw [hs] at hh
    omega
  rw [← hs]
  exact cover_8_2048 n hl hn

private noncomputable def tr (s : P) : P := s.comp (X + 1)

private lemma twice (s : P) : tr (tr s) = s := by
  unfold tr
  rw [comp_assoc, add_comp, X_comp, one_comp, add_assoc,
      CharTwo.add_self_eq_zero, add_zero, comp_X]

private lemma trDegree (s : P) : (tr s).natDegree = s.natDegree := by
  have h : (X + 1 : P).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ZMod 2)
  rw [tr, natDegree_comp, h, mul_one]

private lemma trSquarefree (s : P) (hs : Squarefree s) : Squarefree (tr s) := by
  rintro d ⟨b,h⟩
  have he := congrArg tr h
  rw [twice] at he
  have hu : IsUnit (tr d) := hs (tr d) ⟨tr b, by
    rw [he]
    simp only [tr, mul_comp]⟩
  have hv : IsUnit (tr (tr d)) := hu.map (compRingHom (X + 1 : P))
  rwa [twice] at hv

private lemma trAux (u : List P) :
    aux (u.map tr) = (tr (aux u).1, tr (aux u).2) := by
  induction u with
  | nil => simp only [List.map_nil, aux, tr, one_comp, zero_comp]
  | cons a u ih =>
    simp only [List.map_cons, aux, ih, tr, add_comp, mul_comp]

private lemma back (s : P) (h : Rep (tr s)) : Rep s := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨u.map tr, ?_, ?_⟩
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    rw [trDegree]
    exact hu a ha
  · change (aux (u.map tr)).1 = s
    rw [trAux]
    change tr (cont u) = s
    rw [he, twice]

private def Canon (s : P) : Prop :=
  ∀ i : ℕ, (∀ j : ℕ, j < i → s.coeff j = (tr s).coeff j) →
    s.coeff i = 0 ∨ (tr s).coeff i = 1

-- Two failures would each force its index to precede the other.
private lemma orient (s : P) : Canon s ∨ Canon (tr s) := by
  by_cases h : Canon s
  · exact Or.inl h
  right
  unfold Canon at *
  rw [twice]
  push Not at h
  obtain ⟨i,hi,ha,hb⟩ := h
  have a := (binary _).resolve_left ha
  have b := (binary _).resolve_right hb
  intro k hk
  rcases lt_trichotomy k i with lt | rfl | gt
  · rw [hi k lt]
    exact binary _
  · exact Or.inl b
  · have he := hk i gt
    rw [a,b] at he
    exact (zero_ne_one he).elim

private lemma large (h₁ : H1) (h₂ : H2) (h₃ : H3) (s : P)
    (hf : Squarefree s) (hd : 10 < s.natDegree) (hc : Canon s) : Rep s := by
  have hm := OMA.R_oeis_a398229_R2.binary_monic (f := s) (by
    intro h
    rw [h, natDegree_zero] at hd
    omega)
  by_cases hir : Irreducible s
  · exact h₁ s hm hf hd hir hc
  rcases binary (s.eval 0) with hz | hz
  · exact h₃ s hm hf hd hz hc
  have h := hc 0 (by simp)
  rw [coeff_zero_eq_eval_zero, hz, tr, coeff_zero_eq_eval_zero, eval_comp,
      eval_add, eval_X, eval_one, zero_add] at h
  exact h₂ s hm hf hd hir hz (h.resolve_left one_ne_zero) hc

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398229_R2.H1 := by
  intro h₁ h₂ h₃ s _ hf hd
  by_cases h : s.natDegree ≤ 10
  · exact small s hd h
  rcases orient s with hc | hc
  · exact large h₁ h₂ h₃ s hf (by omega) hc
  · exact back s (large h₁ h₂ h₃ _ (trSquarefree s hf) (by rw [trDegree]; omega) hc)

end OMA.R_oeis_a398229_R2_H1_R2
