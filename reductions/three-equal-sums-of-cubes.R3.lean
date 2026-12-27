import OMAStatements.S_three_equal_sums_of_cubes

/-!
A modular sieve rules out a positive solution when the larger gap
between consecutive cube partners is at most 1500. The residue tables
are checked against the quartic equation obtained by eliminating the
three consecutive bases.

Source: Applegate and Pratt, arXiv:2609.20505, Conjecture 5.2.
-/

namespace OMA.R_three_equal_sums_of_cubes_R3

private def lowerDifference (d b : ℤ) : ℤ :=
  b ^ 3 - (b - d) ^ 3

private def upperDifference (e b : ℤ) : ℤ :=
  (b + e) ^ 3 - b ^ 3

private def gapPolynomial (d e b : ℤ) : ℤ :=
  let g := lowerDifference d b
  let h := upperDifference e b
  (g - h + 3) ^ 2 + 3 - 12 * g

private theorem gapPolynomial_mod {d e b m : ℕ} :
    gapPolynomial (d % m : ℕ) (e % m : ℕ) (b % m : ℕ) ≡
      gapPolynomial d e b [ZMOD (m : ℤ)] := by
  have hd : ((d % m : ℕ) : ℤ) ≡ d [ZMOD (m : ℤ)] := by
    simpa only [Int.natCast_mod] using Int.mod_modEq (d : ℤ) (m : ℤ)
  have he : ((e % m : ℕ) : ℤ) ≡ e [ZMOD (m : ℤ)] := by
    simpa only [Int.natCast_mod] using Int.mod_modEq (e : ℤ) (m : ℤ)
  have hb : ((b % m : ℕ) : ℤ) ≡ b [ZMOD (m : ℤ)] := by
    simpa only [Int.natCast_mod] using Int.mod_modEq (b : ℤ) (m : ℤ)
  unfold gapPolynomial lowerDifference upperDifference
  dsimp only
  have hg := (hb.pow 3).sub ((hb.sub hd).pow 3)
  have hh := ((hb.add he).pow 3).sub (hb.pow 3)
  exact ((((hg.sub hh).add (Int.ModEq.refl 3)).pow 2).add (Int.ModEq.refl 3)).sub
    ((Int.ModEq.refl 12).mul hg)

private def blocked (rows : List ℕ) (d e : ℕ) : Bool :=
  (rows[d]?.getD 0).testBit e

private def validTable (m : ℕ) (rows : List ℕ) : Bool :=
  (0 < m) && (List.range m).all (fun d =>
    (List.range m).all (fun e =>
      !blocked rows d e || (List.range m).all (fun b =>
        gapPolynomial d e b % (m : ℤ) != 0)))

private theorem table_sound {m : ℕ} {rows : List ℕ} (hv : validTable m rows = true)
    {d e b : ℕ} (hz : gapPolynomial d e b = 0) :
    blocked rows (d % m) (e % m) = false := by
  unfold validTable at hv
  obtain ⟨hpos, ht⟩ := Bool.and_eq_true_iff.mp hv
  have hm : 0 < m := of_decide_eq_true hpos
  have hd := List.all_eq_true.mp ht (d % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have he := List.all_eq_true.mp hd (e % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  cases hbit : blocked rows (d % m) (e % m) with
  | false => rfl
  | true =>
    simp only [hbit, Bool.not_true, Bool.false_or] at he
    have hb := List.all_eq_true.mp he (b % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have hp := (gapPolynomial_mod (d := d) (e := e) (b := b) (m := m)).eq
    simp only [hz, Int.zero_emod] at hp
    change (gapPolynomial (d % m : ℕ) (e % m : ℕ) (b % m : ℕ) % (m : ℤ) != 0) = true at hb
    rw [hp] at hb
    contradiction

private theorem cube_strict : StrictMono (fun x : ℤ => x ^ 3) :=
  (show Odd (3 : ℕ) by decide).strictMono_pow

private theorem cube_mod_six (x : ℤ) : x ^ 3 ≡ x [ZMOD 6] := by
  have hx := Int.mod_modEq x 6
  have h0 : 0 ≤ x % 6 := Int.emod_nonneg _ (by decide)
  have h1 : x % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  have hc : (x % 6) ^ 3 ≡ x % 6 [ZMOD 6] := by
    interval_cases x % 6 <;> decide
  exact (hx.pow 3).symm.trans (hc.trans hx)

private theorem gap_residues {a b c t : ℤ}
    (h1 : t ^ 3 + a ^ 3 = (t - 1) ^ 3 + b ^ 3)
    (h2 : (t - 1) ^ 3 + b ^ 3 = (t - 2) ^ 3 + c ^ 3) :
    (b - a) % 6 = 1 ∧ (c - b) % 6 = 1 := by
  have hd := (cube_mod_six b).sub (cube_mod_six a)
  have he := (cube_mod_six c).sub (cube_mod_six b)
  have d_eq : b ^ 3 - a ^ 3 = t ^ 3 - (t - 1) ^ 3 := by linarith
  have e_eq : c ^ 3 - b ^ 3 = (t - 1) ^ 3 - (t - 2) ^ 3 := by linarith
  rw [d_eq] at hd
  rw [e_eq] at he
  have dt := (cube_mod_six t).sub (cube_mod_six (t - 1))
  have et := (cube_mod_six (t - 1)).sub (cube_mod_six (t - 2))
  rw [show t - (t - 1) = 1 by ring] at dt
  rw [show t - 1 - (t - 2) = 1 by ring] at et
  exact ⟨(hd.symm.trans dt).eq, (he.symm.trans et).eq⟩

private theorem differences {a b c t : ℤ}
    (h1 : t ^ 3 + a ^ 3 = (t - 1) ^ 3 + b ^ 3)
    (h2 : (t - 1) ^ 3 + b ^ 3 = (t - 2) ^ 3 + c ^ 3) :
    b ^ 3 - a ^ 3 = 3 * (t - 1) ^ 2 + 3 * (t - 1) + 1 ∧
      c ^ 3 - b ^ 3 = 3 * (t - 1) ^ 2 - 3 * (t - 1) + 1 := by
  constructor <;> linarith [h1, h2,
    show t ^ 3 - (t - 1) ^ 3 = 3 * (t - 1) ^ 2 + 3 * (t - 1) + 1 by ring,
    show (t - 1) ^ 3 - (t - 2) ^ 3 = 3 * (t - 1) ^ 2 - 3 * (t - 1) + 1 by ring]

private theorem gap_order {a b c t : ℤ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hg : b ^ 3 - a ^ 3 = 3 * (t - 1) ^ 2 + 3 * (t - 1) + 1)
    (hh : c ^ 3 - b ^ 3 = 3 * (t - 1) ^ 2 - 3 * (t - 1) + 1) :
    a < b ∧ b < c ∧ 1 < t ∧ c - b < b - a := by
  have hab : a < b := cube_strict.lt_iff_lt.mp (by nlinarith [sq_nonneg (2 * t - 1)])
  have hbc : b < c := cube_strict.lt_iff_lt.mp (by nlinarith [sq_nonneg (2 * t - 3)])
  have ht1 : 1 < t := by
    by_contra! h
    have hval : t = 1 := by omega
    subst t
    have hcub := cube_strict.monotone (show a + 1 ≤ b by omega)
    nlinarith [sq_nonneg a]
  refine ⟨hab, hbc, ht1, ?_⟩
  by_contra! h
  have hcub := cube_strict.monotone (show b + (b - a) ≤ c by omega)
  have heq : (b + (b - a)) ^ 3 - b ^ 3 - (b ^ 3 - a ^ 3) = 6 * (b * (b - a) ^ 2) := by ring
  have hnonneg : 0 ≤ b * (b - a) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  linarith

private theorem second_gap_ne_one {a b c t : ℤ} (ha : 0 < a) (hb : 0 < b) (ht : 1 < t)
    (hg : b ^ 3 - a ^ 3 = 3 * (t - 1) ^ 2 + 3 * (t - 1) + 1)
    (hh : c ^ 3 - b ^ 3 = 3 * (t - 1) ^ 2 - 3 * (t - 1) + 1) :
    c - b ≠ 1 := by
  intro h
  have hc : c = b + 1 := by omega
  rw [hc] at hh
  have hz : (b - (t - 2)) * (b + (t - 2) + 1) = 0 := by nlinarith [hh]
  have hb0 : b = t - 2 := by
    rcases mul_eq_zero.mp hz with hzero | hzero <;> omega
  have hcube : a ^ 3 = t ^ 3 - 9 * t ^ 2 + 15 * t - 9 := by
    rw [hb0] at hg
    nlinarith [hg]
  by_cases ht9 : 9 ≤ t
  · have hlow : (t - 4) ^ 3 < a ^ 3 := by nlinarith [sq_nonneg (t - 9)]
    have hhigh : a ^ 3 < (t - 3) ^ 3 := by nlinarith
    have hl := cube_strict.lt_iff_lt.mp hlow
    have hr := cube_strict.lt_iff_lt.mp hhigh
    omega
  · have ht3 : 3 ≤ t := by omega
    interval_cases t <;> norm_num at hcube <;>
      first
      | nlinarith only [hcube, pow_pos ha 3]
      | rcases (show a ≤ 3 ∨ 4 ≤ a by omega) with hle | hge
        · have hpow := cube_strict.monotone hle
          norm_num at hpow
          omega
        · have hpow := cube_strict.monotone hge
          norm_num at hpow
          omega

private def table5 : List ℕ :=
  [31, 17, 9, 5, 19]

private def table7 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0]

private def table11 : List ℕ :=
  [2047, 1065, 517, 307, 713, 75, 113, 145, 265, 1045,
  1539]

private def table13 : List ℕ :=
  [5137, 0, 4, 0, 129, 32, 64, 144, 4352, 0,
  2049, 3072, 257]

private def table17 : List ℕ :=
  [131071, 100945, 49797, 88065, 8755, 37969, 6435, 15365, 15169, 17175,
  98465, 459, 489, 24977, 74253, 33831, 82955]

private def table19 : List ℕ :=
  [196641, 0, 181576, 127492, 21072, 316449, 262740, 0, 229892, 856,
  385060, 0, 73784, 250888, 271420, 140588, 79113, 434437, 148576]

private def table23 : List ℕ :=
  [8388607, 4397901, 2694211, 5378563, 2635521, 827489, 3080231, 6363521, 311443, 5394459,
  1139733, 3160199, 4237983, 613425, 288513, 2396449, 4465863, 131675, 115041, 1581173,
  5770761, 2132181, 5313419]

private def table29 : List ℕ :=
  [503291902, 495981889, 526582312, 337119301, 104925459, 83920004, 159394265, 24250593, 136343634, 5898759,
  8984867, 15730136, 141968643, 9282368, 75796737, 465584160, 37954709, 856708, 11171840, 210118152,
  303176330, 8657285, 12688021, 82634752, 16810214, 102072341, 42484031, 688454, 269221903]

private def table31 : List ℕ :=
  [57857, 0, 677907668, 806355201, 8938772, 0, 537002752, 705156, 345411929, 1087472321,
  1075316884, 4, 273163520, 153391641, 1147412633, 538970569, 805569024, 545259968, 8448, 763367568,
  5768972, 1082434564, 9572868, 1080689424, 40960, 0, 4985096, 532480, 268767496, 754252,
  10560000]

private def table37 : List ℕ :=
  [39208501249, 0, 134220292, 2163034176, 301990244, 9680455728, 142647384, 19328925696, 1082130528, 68740517888,
  0, 16793640, 7516391424, 278608, 39730552841, 77846315072, 34897920520, 73553809409, 75430494217, 5394399368,
  384, 34393423880, 6476005376, 0, 39241910817, 16777232, 0, 2147483728, 36520067096, 87124156433,
  39227244840, 407388312, 1229340673, 16416, 13421781140, 70061654017, 35467067392]

private def table41 : List ℕ :=
  [0, 1855640612864, 2319451136, 272654592, 137507110992, 146028904448, 277327380608, 551979319552, 403794035592, 201335040,
  592706539520, 2147516416, 3036742144, 1116691628298, 134283264, 77644955654, 275956977664, 4295239680, 77611532288, 1103806595136,
  17179869252, 35692544, 8, 283480490146, 69323722752, 8272, 85899350656, 268488704, 554118193216, 268451872,
  4295032832, 3221295248, 5637275648, 17184325632, 1383056146688, 8439040, 206194647360, 687195291908, 4194624, 550057803782,
  1133874520582]

private def table43 : List ℕ :=
  [4325384, 0, 262144, 268435456, 8392704, 68096, 0, 17179869184, 0, 139854872576,
  0, 1073745920, 2199560127488, 604013339660, 154618823184, 4398054933760, 4, 17179869440, 0, 34376517648,
  528384, 1109658112, 0, 4399120515072, 262144, 0, 0, 8589976064, 537142272, 0,
  2048, 5515006443520, 2147483648, 671088648, 268444160, 4295364608, 0, 0, 67108864, 1040,
  549755813888, 274895212544, 4831838208]

private def table47 : List ℕ :=
  [0, 0, 19327353024, 139586437120, 35717184, 2097152, 17592186077204, 36, 5497558138944, 262144,
  8796128673792, 69273133072, 70368745226368, 4398050713608, 35201551958016, 4740, 67108992, 2192, 8590491648, 8796101672960,
  67108864, 0, 35192963072000, 8589934624, 35434530816, 536870918, 9998683869192, 69809996032, 4297064448, 65536,
  160, 8388608, 35184439197696, 8598323344, 17596481019908, 4398113619968, 0, 1048592, 2164260864, 34494218240,
  8388624, 2147483648, 0, 67649536, 1100048515072, 4210720, 107642618880]

private def table49 : List ℕ :=
  [0, 0, 17592186044420, 0, 0, 0, 128, 134217728, 0, 0,
  0, 0, 268435456, 268435584, 67117088, 8796097216512, 137439019008, 2097152, 0, 2097153,
  34359738368, 17179869184, 4194304, 0, 0, 0, 0, 0, 274878431232, 0,
  0, 0, 0, 0, 0, 0, 256, 0, 0, 0,
  0, 34359738369, 140737488355328, 0, 4, 268435457, 16, 0, 1]

private def table53 : List ℕ :=
  [0, 34359738880, 4521191813447680, 35184439197696, 8796093022208, 4399120252932, 0, 0, 4398046511104, 68719476736,
  17180000256, 16777216, 8388608, 0, 16777216, 0, 13194139541504, 2251799813685248, 128, 0,
  0, 0, 4504699273216016, 0, 140737488355328, 0, 8813272891392, 4362076160, 655360, 2251799813685248,
  16, 2199023255552, 2048, 524288, 0, 35184372088832, 0, 268435456, 0, 2147483648,
  352943232516096, 562949953421312, 32, 2147549184, 17594333528064, 16, 274877908480, 0, 16777216, 67108864,
  4398046511232, 536871040, 36508270592]

private def table59 : List ℕ :=
  [0, 0, 0, 0, 0, 68786585728, 0, 16, 17592186044416, 0,
  0, 1048576, 0, 0, 65920, 2199023255552, 0, 0, 0, 0,
  536870912, 0, 562949953486848, 4398046511232, 0, 0, 1125900175278080, 0, 0, 1099512676352,
  17592454481920, 0, 512, 134217728, 9437184, 0, 137438953472, 17592194433024, 0, 0,
  281474976710656, 301989888, 0, 18014398509481984, 0, 0, 0, 4503599627370496, 0, 0,
  36507222080, 0, 144115196665921792, 0, 0, 4398046511104, 0, 0, 1125899906842624]

private def table61 : List ℕ :=
  [0, 0, 4398046511104, 0, 72057594037927936, 4, 0, 0, 0, 1073741824,
  4096, 18014398509481984, 0, 0, 67109376, 0, 0, 0, 0, 33554436,
  0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 0,
  67108864, 0, 2251799813685248, 0, 4096, 0, 0, 0, 0, 0,
  137438953601, 0, 0, 0, 0, 4294967296, 2251799813685248, 0, 0, 0,
  4294967296, 0, 1103806595072, 0, 0, 0, 0, 131072, 64, 0,
  0]

private def table67 : List ℕ :=
  [0, 0, 0, 0, 73786976294838206464, 4611686018427387904, 0, 8796093022208, 0, 0,
  0, 0, 274877906944, 0, 36893488147419103232, 128, 0, 0, 4611686018427387904, 512,
  0, 32, 0, 0, 0, 0, 0, 0, 9007199254740992, 0,
  0, 18446779258081640448, 0, 0, 4294967296, 0, 0, 0, 0, 65536,
  0, 0, 0, 0, 0, 0, 128, 0, 0, 0,
  0, 0, 72057594037927936, 268435968, 0, 0, 64, 0, 0, 524288,
  0, 0, 0, 128, 0, 0, 0]

private def table71 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 576460752303423488, 0, 1073741824, 0, 0,
  0, 0, 0, 1125899906842624, 0, 0, 0, 0, 0, 0,
  549755813888, 0, 0, 8192, 0, 0, 0, 0, 0, 549755813888,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  147573952589676412928, 0, 0, 0, 16777216, 35184372088832, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]

private def table73 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 4096, 0, 0, 0, 0, 0, 590295810358705651712, 0, 0,
  0, 0, 0, 0, 0, 0, 32, 0, 0, 268435456,
  524288, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 137438953472, 70368744177664, 0, 0, 0,
  0, 0, 0]

private def table79 : List ℕ :=
  [0, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 137438953472, 0,
  0, 0, 0, 0, 0, 0, 73786976294838206464, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2305843009213693952, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 75557863725914323419136, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0,
  0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 0]

private def table83 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 4096, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0]

private def table89 : List ℕ :=
  [0, 0, 0, 0, 0, 137438953472, 0, 0, 0, 0,
  0, 0, 8589934592, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0]

private def table97 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

private def table101 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 137438953472, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0]

private def table113 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 536870912, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0]

private def tables : List (ℕ × List ℕ) :=
  [(5, table5), (7, table7), (11, table11), (13, table13), (17, table17), (19, table19), (23, table23), (29, table29), (31, table31), (37, table37), (41, table41), (43, table43), (47, table47), (49, table49), (53, table53), (59, table59), (61, table61), (67, table67), (71, table71), (73, table73), (79, table79), (83, table83), (89, table89), (97, table97), (101, table101), (113, table113)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert5 : validTable 5 table5 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert7 : validTable 7 table7 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert11 : validTable 11 table11 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert13 : validTable 13 table13 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert17 : validTable 17 table17 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert19 : validTable 19 table19 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert23 : validTable 23 table23 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert29 : validTable 29 table29 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert31 : validTable 31 table31 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert37 : validTable 37 table37 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert41 : validTable 41 table41 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert43 : validTable 43 table43 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert47 : validTable 47 table47 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert49 : validTable 49 table49 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert53 : validTable 53 table53 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert59 : validTable 59 table59 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert61 : validTable 61 table61 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert67 : validTable 67 table67 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert71 : validTable 71 table71 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert73 : validTable 73 table73 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert79 : validTable 79 table79 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert83 : validTable 83 table83 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert89 : validTable 89 table89 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert97 : validTable 97 table97 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert101 : validTable 101 table101 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private theorem cert113 : validTable 113 table113 = true := by
  decide +kernel

private theorem allTablesValid : tables.all (fun entry => validTable entry.1 entry.2) = true := by
  simp only [tables, List.all_cons, List.all_nil, cert5, cert7, cert11, cert13, cert17, cert19, cert23, cert29, cert31, cert37, cert41, cert43, cert47, cert49, cert53, cert59, cert61, cert67, cert71, cert73, cert79, cert83, cert89, cert97, cert101, cert113, Bool.and_self]


private def rowPasses (i : ℕ) : Bool :=
  (List.range i).all (fun j =>
    tables.any (fun entry => blocked entry.2 ((6 * i + 7) % entry.1) ((6 * j + 7) % entry.1)))

private def sweep (start count : ℕ) : Bool :=
  (List.range' start count).all rowPasses

private theorem sweep_append {start count extra : ℕ}
    (h1 : sweep start count = true) (h2 : sweep (start + count) extra = true) :
    sweep start (count + extra) = true := by
  unfold sweep at *
  rw [← List.range'_append_1, List.all_append, h1, h2]
  rfl


private theorem sweep_prefix {count extra : ℕ}
    (h1 : sweep 0 count = true) (h2 : sweep count extra = true) :
    sweep 0 (count + extra) = true :=
  sweep_append h1 (by simpa only [Nat.zero_add] using h2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass0 : sweep 0 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass5 : sweep 5 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass10 : sweep 10 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass15 : sweep 15 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass20 : sweep 20 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass25 : sweep 25 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass30 : sweep 30 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass35 : sweep 35 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass40 : sweep 40 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass45 : sweep 45 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass50 : sweep 50 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass55 : sweep 55 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass60 : sweep 60 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass65 : sweep 65 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass70 : sweep 70 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass75 : sweep 75 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass80 : sweep 80 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass85 : sweep 85 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass90 : sweep 90 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass95 : sweep 95 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass100 : sweep 100 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass105 : sweep 105 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass110 : sweep 110 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass115 : sweep 115 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass120 : sweep 120 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass125 : sweep 125 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass130 : sweep 130 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass135 : sweep 135 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass140 : sweep 140 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass145 : sweep 145 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass150 : sweep 150 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass155 : sweep 155 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass160 : sweep 160 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass165 : sweep 165 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass170 : sweep 170 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass175 : sweep 175 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass180 : sweep 180 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass185 : sweep 185 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass190 : sweep 190 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass195 : sweep 195 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass200 : sweep 200 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass205 : sweep 205 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass210 : sweep 210 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass215 : sweep 215 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass220 : sweep 220 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass225 : sweep 225 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass230 : sweep 230 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass235 : sweep 235 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass240 : sweep 240 5 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem pass245 : sweep 245 4 = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem checkedSweep : sweep 0 249 = true := by
  have upto5 : sweep 0 5 = true := pass0
  have upto10 : sweep 0 10 = true := sweep_prefix (count := 5) (extra := 5) upto5 pass5
  have upto15 : sweep 0 15 = true := sweep_prefix (count := 10) (extra := 5) upto10 pass10
  have upto20 : sweep 0 20 = true := sweep_prefix (count := 15) (extra := 5) upto15 pass15
  have upto25 : sweep 0 25 = true := sweep_prefix (count := 20) (extra := 5) upto20 pass20
  have upto30 : sweep 0 30 = true := sweep_prefix (count := 25) (extra := 5) upto25 pass25
  have upto35 : sweep 0 35 = true := sweep_prefix (count := 30) (extra := 5) upto30 pass30
  have upto40 : sweep 0 40 = true := sweep_prefix (count := 35) (extra := 5) upto35 pass35
  have upto45 : sweep 0 45 = true := sweep_prefix (count := 40) (extra := 5) upto40 pass40
  have upto50 : sweep 0 50 = true := sweep_prefix (count := 45) (extra := 5) upto45 pass45
  have upto55 : sweep 0 55 = true := sweep_prefix (count := 50) (extra := 5) upto50 pass50
  have upto60 : sweep 0 60 = true := sweep_prefix (count := 55) (extra := 5) upto55 pass55
  have upto65 : sweep 0 65 = true := sweep_prefix (count := 60) (extra := 5) upto60 pass60
  have upto70 : sweep 0 70 = true := sweep_prefix (count := 65) (extra := 5) upto65 pass65
  have upto75 : sweep 0 75 = true := sweep_prefix (count := 70) (extra := 5) upto70 pass70
  have upto80 : sweep 0 80 = true := sweep_prefix (count := 75) (extra := 5) upto75 pass75
  have upto85 : sweep 0 85 = true := sweep_prefix (count := 80) (extra := 5) upto80 pass80
  have upto90 : sweep 0 90 = true := sweep_prefix (count := 85) (extra := 5) upto85 pass85
  have upto95 : sweep 0 95 = true := sweep_prefix (count := 90) (extra := 5) upto90 pass90
  have upto100 : sweep 0 100 = true := sweep_prefix (count := 95) (extra := 5) upto95 pass95
  have upto105 : sweep 0 105 = true := sweep_prefix (count := 100) (extra := 5) upto100 pass100
  have upto110 : sweep 0 110 = true := sweep_prefix (count := 105) (extra := 5) upto105 pass105
  have upto115 : sweep 0 115 = true := sweep_prefix (count := 110) (extra := 5) upto110 pass110
  have upto120 : sweep 0 120 = true := sweep_prefix (count := 115) (extra := 5) upto115 pass115
  have upto125 : sweep 0 125 = true := sweep_prefix (count := 120) (extra := 5) upto120 pass120
  have upto130 : sweep 0 130 = true := sweep_prefix (count := 125) (extra := 5) upto125 pass125
  have upto135 : sweep 0 135 = true := sweep_prefix (count := 130) (extra := 5) upto130 pass130
  have upto140 : sweep 0 140 = true := sweep_prefix (count := 135) (extra := 5) upto135 pass135
  have upto145 : sweep 0 145 = true := sweep_prefix (count := 140) (extra := 5) upto140 pass140
  have upto150 : sweep 0 150 = true := sweep_prefix (count := 145) (extra := 5) upto145 pass145
  have upto155 : sweep 0 155 = true := sweep_prefix (count := 150) (extra := 5) upto150 pass150
  have upto160 : sweep 0 160 = true := sweep_prefix (count := 155) (extra := 5) upto155 pass155
  have upto165 : sweep 0 165 = true := sweep_prefix (count := 160) (extra := 5) upto160 pass160
  have upto170 : sweep 0 170 = true := sweep_prefix (count := 165) (extra := 5) upto165 pass165
  have upto175 : sweep 0 175 = true := sweep_prefix (count := 170) (extra := 5) upto170 pass170
  have upto180 : sweep 0 180 = true := sweep_prefix (count := 175) (extra := 5) upto175 pass175
  have upto185 : sweep 0 185 = true := sweep_prefix (count := 180) (extra := 5) upto180 pass180
  have upto190 : sweep 0 190 = true := sweep_prefix (count := 185) (extra := 5) upto185 pass185
  have upto195 : sweep 0 195 = true := sweep_prefix (count := 190) (extra := 5) upto190 pass190
  have upto200 : sweep 0 200 = true := sweep_prefix (count := 195) (extra := 5) upto195 pass195
  have upto205 : sweep 0 205 = true := sweep_prefix (count := 200) (extra := 5) upto200 pass200
  have upto210 : sweep 0 210 = true := sweep_prefix (count := 205) (extra := 5) upto205 pass205
  have upto215 : sweep 0 215 = true := sweep_prefix (count := 210) (extra := 5) upto210 pass210
  have upto220 : sweep 0 220 = true := sweep_prefix (count := 215) (extra := 5) upto215 pass215
  have upto225 : sweep 0 225 = true := sweep_prefix (count := 220) (extra := 5) upto220 pass220
  have upto230 : sweep 0 230 = true := sweep_prefix (count := 225) (extra := 5) upto225 pass225
  have upto235 : sweep 0 235 = true := sweep_prefix (count := 230) (extra := 5) upto230 pass230
  have upto240 : sweep 0 240 = true := sweep_prefix (count := 235) (extra := 5) upto235 pass235
  have upto245 : sweep 0 245 = true := sweep_prefix (count := 240) (extra := 5) upto240 pass240
  have upto249 : sweep 0 249 = true := sweep_prefix (count := 245) (extra := 4) upto245 pass245
  exact upto249



private theorem no_small_gap_root {d e b : ℕ}
    (hd : d ≤ 1500) (he : 7 ≤ e) (hed : e < d)
    (hdm : d % 6 = 1) (hem : e % 6 = 1) : gapPolynomial d e b ≠ 0 := by
  intro hz
  let i := (d - 7) / 6
  let j := (e - 7) / 6
  have di : d = 6 * i + 7 := by dsimp [i]; omega
  have ej : e = 6 * j + 7 := by dsimp [j]; omega
  have hi : i ∈ List.range' 0 249 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  have hj : j ∈ List.range i := List.mem_range.mpr (by omega)
  have hr := List.all_eq_true.mp checkedSweep i hi
  have htest := List.all_eq_true.mp hr j hj
  obtain ⟨⟨m, rows⟩, hmem, hreject⟩ := List.any_eq_true.mp htest
  have hv := List.all_eq_true.mp allTablesValid (m, rows) hmem
  change blocked rows ((6 * i + 7) % m) ((6 * j + 7) % m) = true at hreject
  rw [← di, ← ej, table_sound hv hz] at hreject
  contradiction

private theorem collision_gap_polynomial {a b c t : ℤ}
    (hg : b ^ 3 - a ^ 3 = 3 * (t - 1) ^ 2 + 3 * (t - 1) + 1)
    (hh : c ^ 3 - b ^ 3 = 3 * (t - 1) ^ 2 - 3 * (t - 1) + 1) :
    gapPolynomial (b - a) (c - b) b = 0 := by
  unfold gapPolynomial lowerDifference upperDifference
  dsimp only
  rw [show b - (b - a) = a by ring, show b + (c - b) = c by ring, hg, hh]
  ring

/-- Every positive collision of the three cube sums would have a first gap above 1500. -/
theorem first_gap_gt_1500 {a b c t : ℤ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h1 : t ^ 3 + a ^ 3 = (t - 1) ^ 3 + b ^ 3)
    (h2 : (t - 1) ^ 3 + b ^ 3 = (t - 2) ^ 3 + c ^ 3) :
    1500 < b - a := by
  obtain ⟨hg, hh⟩ := differences h1 h2
  obtain ⟨hab, hbc, ht1, horder⟩ := gap_order ha hb ht hg hh
  obtain ⟨hdm, hem⟩ := gap_residues h1 h2
  have hne := second_gap_ne_one ha hb ht1 hg hh
  by_contra! hd
  let d := (b - a).toNat
  let e := (c - b).toNat
  let v := b.toNat
  have hdc : (d : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hec : (e : ℤ) = c - b := Int.toNat_of_nonneg (by omega)
  have hvc : (v : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hsmall : d ≤ 1500 := by omega
  have helow : 7 ≤ e := by omega
  have he_lt : e < d := by omega
  have hdm' : d % 6 = 1 := by exact_mod_cast (show (d : ℤ) % 6 = 1 by rwa [hdc])
  have hem' : e % 6 = 1 := by exact_mod_cast (show (e : ℤ) % 6 = 1 by rwa [hec])
  apply no_small_gap_root (b := v) hsmall helow he_lt hdm' hem'
  rw [hdc, hec, hvc]
  exact collision_gap_polynomial hg hh

/-- Quartic roots with the second gap at most half the first. -/
def H1 : Prop :=
  ∀ d e b : ℤ, 1500 < d → 7 ≤ e → 2 * e ≤ d →
    d % 6 = 1 → e % 6 = 1 → d < b →
    upperDifference e b < lowerDifference d b → gapPolynomial d e b ≠ 0

/-- Quartic roots with the second gap strictly between half and all of the first. -/
def H2 : Prop :=
  ∀ d e b : ℤ, 1500 < d → 7 ≤ e → d < 2 * e → e < d →
    d % 6 = 1 → e % 6 = 1 → d < b →
    upperDifference e b < lowerDifference d b → gapPolynomial d e b ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_three_equal_sums_of_cubes.main := by
  intro hlo hhi a b c t ha hb _ ht heq
  obtain ⟨h1, h2⟩ := heq
  obtain ⟨hg, hh⟩ := differences h1 h2
  obtain ⟨_, hbc, ht1, horder⟩ := gap_order ha hb ht hg hh
  obtain ⟨hdm, hem⟩ := gap_residues h1 h2
  have hne := second_gap_ne_one ha hb ht1 hg hh
  have hlarge := first_gap_gt_1500 ha hb ht h1 h2
  have helow : 7 ≤ c - b := by omega
  have hineq : upperDifference (c - b) b < lowerDifference (b - a) b := by
    unfold upperDifference lowerDifference
    rw [show b + (c - b) = c by ring, show b - (b - a) = a by ring, hh, hg]
    linarith
  have hzero := collision_gap_polynomial hg hh
  by_cases hend : 2 * (c - b) ≤ b - a
  · exact hlo (b - a) (c - b) b hlarge helow hend hdm hem (by omega) hineq hzero
  · exact hhi (b - a) (c - b) b hlarge helow (by omega) horder hdm hem (by omega) hineq hzero

end OMA.R_three_equal_sums_of_cubes_R3

