import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Polynomial certificates for the even exponents from 4 through 40. -/

namespace OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H2

open Finset OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1

private def alternatingPower {R : Type*} [CommRing R] (m n : ℕ) : R :=
  ∑ i ∈ range m, (-1) ^ (i + 1) * ((i + 1 : ℕ) : R) ^ n

private theorem alternating_telescopes {R : Type*} [CommRing R] (m n : ℕ)
    (scale : R) (F : R → R) (hF : ∀ x, F (x + 1) + F x = scale * (x + 1) ^ n) :
    scale * alternatingPower m n = (-1) ^ m * F (m : R) - F 0 := by
  induction m with
  | zero => simp [alternatingPower]
  | succ m ih =>
    unfold alternatingPower at ih ⊢
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ (-1 : R)]
    linear_combination (-1 : R) ^ m * hF (m : R)

private theorem no_pair_of_cert {p m n : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) (c d : ℤ) (F G : ZMod p → ZMod p)
    (hF : ∀ x, F (2 * (x + 1) + 1) + F (2 * x + 1) = 2 ^ (n + 1) * (x + 1) ^ n)
    (hG : ∀ x, G (2 * (x + 1) + 1) + G (2 * x + 1) =
      2 ^ (n + 2) * (x + 1) ^ (n + 1))
    (f0 : F 0 = (c : ZMod p)) (f1 : F 1 = 0)
    (g0 : G 0 = 0) (g1 : G 1 = (d : ZMod p))
    (positive : 0 < Nat.gcd c.natAbs d.natAbs)
    (small : Nat.gcd c.natAbs d.natAbs < 101) :
    ¬ ((alternatingPower m n : ZMod p) = 0 ∧ (alternatingPower m (n + 1) : ZMod p) = 0) := by
  rintro ⟨hx, hy⟩
  have : Fact p.Prime := ⟨hp⟩
  have fx := alternating_telescopes m n (2 ^ (n + 1)) (fun x => F (2 * x + 1)) hF
  have gy := alternating_telescopes m (n + 1) (2 ^ (n + 2)) (fun x => G (2 * x + 1)) hG
  simp only [hx, hy, hm, mul_zero, zero_add, f0, f1, g0, g1, sub_zero, zero_sub] at fx gy
  have nc : (c : ZMod p) = 0 :=
    (mul_eq_zero.mp fx.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have nd : (d : ZMod p) = 0 := neg_eq_zero.mp gy.symm
  have dc : p ∣ c.natAbs :=
    Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff (ZMod p) p c).mp nc)
  have dd : p ∣ d.natAbs :=
    Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff (ZMod p) p d).mp nd)
  exact Nat.not_dvd_of_pos_of_lt positive (small.trans_le large) (Nat.dvd_gcd dc dd)


set_option maxHeartbeats 1500000 in
private theorem exponent_4 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 4 : ZMod p) = 0 ∧
      (alternatingPower m 5 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 4) (5) (16)
      (fun x => 1 * x ^ 4 - 6 * x ^ 2 + 5)
      (fun x => 1 * x ^ 5 - 10 * x ^ 3 + 25 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_6 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 6 : ZMod p) = 0 ∧
      (alternatingPower m 7 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 6) (-61) (-272)
      (fun x => 1 * x ^ 6 - 15 * x ^ 4 + 75 * x ^ 2
        - 61)
      (fun x => 1 * x ^ 7 - 21 * x ^ 5 + 175 * x ^ 3
        - 427 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_8 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 8 : ZMod p) = 0 ∧
      (alternatingPower m 9 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 8) (1385) (7936)
      (fun x => 1 * x ^ 8 - 28 * x ^ 6 + 350 * x ^ 4
        - 1708 * x ^ 2 + 1385)
      (fun x => 1 * x ^ 9 - 36 * x ^ 7 + 630 * x ^ 5
        - 5124 * x ^ 3 + 12465 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_10 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 10 : ZMod p) = 0 ∧
      (alternatingPower m 11 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 10) (-50521) (-353792)
      (fun x => 1 * x ^ 10 - 45 * x ^ 8 + 1050 * x ^ 6
        - 12810 * x ^ 4 + 62325 * x ^ 2 - 50521)
      (fun x => 1 * x ^ 11 - 55 * x ^ 9 + 1650 * x ^ 7
        - 28182 * x ^ 5 + 228525 * x ^ 3 - 555731 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_12 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 12 : ZMod p) = 0 ∧
      (alternatingPower m 13 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 12) (2702765) (22368256)
      (fun x => 1 * x ^ 12 - 66 * x ^ 10 + 2475 * x ^ 8
        - 56364 * x ^ 6 + 685575 * x ^ 4 - 3334386 * x ^ 2
        + 2702765)
      (fun x => 1 * x ^ 13 - 78 * x ^ 11 + 3575 * x ^ 9
        - 104676 * x ^ 7 + 1782495 * x ^ 5 - 14449006 * x ^ 3
        + 35135945 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_14 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 14 : ZMod p) = 0 ∧
      (alternatingPower m 15 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 14) (-199360981) (-1903757312)
      (fun x => 1 * x ^ 14 - 91 * x ^ 12 + 5005 * x ^ 10
        - 183183 * x ^ 8 + 4159155 * x ^ 6 - 50571521 * x ^ 4
        + 245951615 * x ^ 2 - 199360981)
      (fun x => 1 * x ^ 15 - 105 * x ^ 13 + 6825 * x ^ 11
        - 305305 * x ^ 9 + 8912475 * x ^ 7 - 151714563 * x ^ 5
        + 1229758075 * x ^ 3 - 2990414715 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_16 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 16 : ZMod p) = 0 ∧
      (alternatingPower m 17 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 16) (19391512145) (209865342976)
      (fun x => 1 * x ^ 16 - 120 * x ^ 14 + 9100 * x ^ 12
        - 488488 * x ^ 10 + 17824950 * x ^ 8 - 404572168 * x ^ 6
        + 4919032300 * x ^ 4 - 23923317720 * x ^ 2 + 19391512145)
      (fun x => 1 * x ^ 17 - 136 * x ^ 15 + 11900 * x ^ 13
        - 754936 * x ^ 11 + 33669350 * x ^ 9 - 982532408 * x ^ 7
        + 16724709820 * x ^ 5 - 135565467080 * x ^ 3 + 329655706465 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_18 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 18 : ZMod p) = 0 ∧
      (alternatingPower m 19 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 18) (-2404879675441) (-29088885112832)
      (fun x => 1 * x ^ 18 - 153 * x ^ 16 + 15300 * x ^ 14
        - 1132404 * x ^ 12 + 60604830 * x ^ 10 - 2210697918 * x ^ 8
        + 50174129460 * x ^ 6 - 610044601860 * x ^ 4 + 2966901358185 * x ^ 2
        - 2404879675441)
      (fun x => 1 * x ^ 19 - 171 * x ^ 17 + 19380 * x ^ 15
        - 1655052 * x ^ 13 + 104681070 * x ^ 11 - 4667028938 * x ^ 9
        + 136186922820 * x ^ 7 - 2318169487068 * x ^ 5 + 18790375268505 * x ^ 3
        - 45692713833379 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_20 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 20 : ZMod p) = 0 ∧
      (alternatingPower m 21 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 20) (370371188237525) (4951498053124096)
      (fun x => 1 * x ^ 20 - 190 * x ^ 18 + 24225 * x ^ 16
        - 2364360 * x ^ 14 + 174468450 * x ^ 12 - 9334057876 * x ^ 10
        + 340467307050 * x ^ 8 - 7727231623560 * x ^ 6 + 93951876342525 * x ^ 4
        - 456927138333790 * x ^ 2 + 370371188237525)
      (fun x => 1 * x ^ 21 - 210 * x ^ 19 + 29925 * x ^ 17
        - 3310104 * x ^ 15 + 281833650 * x ^ 13 - 17819565036 * x ^ 11
        + 794423716450 * x ^ 9 - 23181694870680 * x ^ 7 + 394597880638605 * x ^ 5
        - 3198489968336530 * x ^ 3 + 7777794952988025 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_22 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 22 : ZMod p) = 0 ∧
      (alternatingPower m 23 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 22) (-69348874393137901) (-1015423886506852352)
      (fun x => 1 * x ^ 22 - 231 * x ^ 20 + 36575 * x ^ 18
        - 4551393 * x ^ 16 + 442881450 * x ^ 14 - 32669202566 * x ^ 12
        + 1747732176190 * x ^ 10 - 63749660894370 * x ^ 8 + 1446858895674885 * x ^ 6
        - 17591694825850915 * x ^ 4 + 85555744482868275 * x ^ 2 - 69348874393137901)
      (fun x => 1 * x ^ 23 - 253 * x ^ 21 + 44275 * x ^ 19
        - 6157767 * x ^ 17 + 679084890 * x ^ 15 - 57799358386 * x ^ 13
        + 3654349095670 * x ^ 11 - 162915800063390 * x ^ 9 + 4753964942931765 * x ^ 7
        - 80921796198914209 * x ^ 5 + 655927374368656775 * x ^ 3 - 1595024111042171723 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_24 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 24 : ZMod p) = 0 ∧
      (alternatingPower m 25 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 24) (15514534163557086905) (246921480190207983616)
      (fun x => 1 * x ^ 24 - 276 * x ^ 22 + 53130 * x ^ 20
        - 8210356 * x ^ 18 + 1018627335 * x ^ 16 - 99084614376 * x ^ 14
        + 7308698191340 * x ^ 12 - 390997920152136 * x ^ 10 + 14261894828795295 * x ^ 8
        - 323687184795656836 * x ^ 6 + 3935564246211940650 * x ^ 4 - 19140289332506060676 * x ^ 2
        + 15514534163557086905)
      (fun x => 1 * x ^ 25 - 300 * x ^ 23 + 63250 * x ^ 21
        - 10803100 * x ^ 19 + 1497981375 * x ^ 17 - 165141023960 * x ^ 15
        + 14055188829500 * x ^ 13 - 888631636709400 * x ^ 11 + 39616374524431375 * x ^ 9
        - 1156025659984488700 * x ^ 7 + 19677821231059703250 * x ^ 5 - 159502411104217172300 * x ^ 3
        + 387863354088927172625 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_26 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 26 : ZMod p) = 0 ∧
      (alternatingPower m 27 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 26) (-4087072509293123892361) (-70251601603943959887872)
      (fun x => 1 * x ^ 26 - 325 * x ^ 24 + 74750 * x ^ 22
        - 14044030 * x ^ 20 + 2163750875 * x ^ 18 - 268354163935 * x ^ 16
        + 26102493540500 * x ^ 14 - 1925368546203700 * x ^ 12 + 103002573763521575 * x ^ 10
        - 3757083394949588275 * x ^ 8 + 85270558667925380750 * x ^ 6 - 1036765672177411619950 * x ^ 4
        + 5042223603156053244125 * x ^ 2 - 4087072509293123892361)
      (fun x => 1 * x ^ 27 - 351 * x ^ 25 + 87750 * x ^ 23
        - 18056610 * x ^ 21 + 3074803875 * x ^ 19 - 426209554485 * x ^ 17
        + 46984488372900 * x ^ 15 - 3998842365192300 * x ^ 13 + 252824499237734775 * x ^ 11
        - 11271250184848764825 * x ^ 9 + 328900726290569325750 * x ^ 7 - 5598534629758022747730 * x ^ 5
        + 45380012428404479197125 * x ^ 3 - 110350957750914345093747 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_28 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 28 : ZMod p) = 0 ∧
      (alternatingPower m 29 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 28) (1252259641403629865468285) (23119184187809597841473536)
      (fun x => 1 * x ^ 28 - 378 * x ^ 26 + 102375 * x ^ 24
        - 22981140 * x ^ 22 + 4304725425 * x ^ 20 - 662992640310 * x ^ 18
        + 82222854652575 * x ^ 16 - 7997684730384600 * x ^ 14 + 589923831554714475 * x ^ 12
        - 31559500517576541510 * x ^ 10 + 1151152542016992640125 * x ^ 8 - 26126494938870772822740 * x ^ 6
        + 317660086998831354379875 * x ^ 4 - 1544913408512800831312458 * x ^ 2 + 1252259641403629865468285)
      (fun x => 1 * x ^ 29 - 406 * x ^ 27 + 118755 * x ^ 25
        - 28976220 * x ^ 23 + 5944620825 * x ^ 21 - 1011936135210 * x ^ 19
        + 140262516760275 * x ^ 17 - 15462190478743560 * x ^ 15 + 1315983931929747675 * x ^ 13
        - 83202319546338154890 * x ^ 11 + 3709269302054754062625 * x ^ 9 - 108238336175321773122780 * x ^ 7
        + 1842428504593221855403275 * x ^ 5 - 14934162948957074702687094 * x ^ 3 + 36315529600705266098580265 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_30 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 30 : ZMod p) = 0 ∧
      (alternatingPower m 31 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 30) (-441543893249023104553682821) (-8713962757125169296170811392)
      (fun x => 1 * x ^ 30 - 435 * x ^ 28 + 137025 * x ^ 26
        - 36220275 * x ^ 24 + 8106301125 * x ^ 22 - 1517904202815 * x ^ 20
        + 233770861267125 * x ^ 18 - 28991607147644175 * x ^ 16 + 2819965568420887875 * x ^ 14
        - 208005798865845387225 * x ^ 12 + 11127807906164262187875 * x ^ 10 - 405893760657456649210425 * x ^ 8
        + 9212142522966109277016375 * x ^ 6 - 112006222117178060270153205 * x ^ 4 + 544732944010578991478703975 * x ^ 2
        - 441543893249023104553682821)
      (fun x => 1 * x ^ 31 - 465 * x ^ 29 + 157325 * x ^ 27
        - 44913141 * x ^ 25 + 10925884125 * x ^ 23 - 2240715727965 * x ^ 21
        + 381415615751625 * x ^ 19 - 52867048328057025 * x ^ 17 + 5827928841403168275 * x ^ 15
        - 496013828064708231075 * x ^ 13 + 31360185917372011620375 * x ^ 11 - 1398078508931239569502575 * x ^ 9
        + 40796631173135626798215375 * x ^ 7 - 694438577126503973674949871 * x ^ 5 + 5628907088109316245279941075 * x ^ 3
        - 13687860690719716241164167451 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_32 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 32 : ZMod p) = 0 ∧
      (alternatingPower m 33 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 32) (177519391579539289436664789665) (3729407703720529571097509625856)
      (fun x => 1 * x ^ 32 - 496 * x ^ 30 + 179800 * x ^ 28
        - 55277712 * x ^ 26 + 14567845500 * x ^ 24 - 3259222877040 * x ^ 22
        + 610264985202600 * x ^ 20 - 93985863694323600 * x ^ 18 + 11655857682806336550 * x ^ 16
        - 1133745892719333099600 * x ^ 14 + 83627162446325364321000 * x ^ 12 - 4473851228579966622408240 * x ^ 10
        + 163186524692542507192861500 * x ^ 8 - 3703672411341354526266399312 * x ^ 6 + 45031256704874529962239528600 * x ^ 4
        - 219005771051515459858626679216 * x ^ 2 + 177519391579539289436664789665)
      (fun x => 1 * x ^ 33 - 528 * x ^ 31 + 204600 * x ^ 29
        - 67561648 * x ^ 27 + 19229556060 * x ^ 25 - 4676276301840 * x ^ 23
        + 958987833889800 * x ^ 21 - 163238605363825200 * x ^ 19 + 22626076678388770950 * x ^ 17
        - 2494240963982532819120 * x ^ 15 + 212284335440672078661000 * x ^ 13 - 13421553685739899867224720 * x ^ 11
        + 598350590539322526373825500 * x ^ 9 - 17460169939180671338113025328 * x ^ 7 + 297206294252171897750780888760 * x ^ 5
        - 2409063481566670058444893471376 * x ^ 3 + 5858139922124796551409938058945 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_34 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 34 : ZMod p) = 0 ∧
      (alternatingPower m 35 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 34) (-80723299235887898062168247453281) (-1798651693450888780071750349094912)
      (fun x => 1 * x ^ 34 - 561 * x ^ 32 + 231880 * x ^ 30
        - 82039144 * x ^ 28 + 25146342540 * x ^ 26 - 6624724760940 * x ^ 24
        + 1482072106920600 * x ^ 22 - 277505629118502840 * x ^ 20 + 42738144836956567350 * x ^ 18
        - 5300262048462882240630 * x ^ 16 + 515547671784489333891000 * x ^ 14 - 38027735442929716290470040 * x ^ 12
        + 2034392007833696589671006700 * x ^ 10 - 74205722241517853186980357644 * x ^ 8 + 1684169000762307420587758369640 * x ^ 6
        - 20477039593316695496781594506696 * x ^ 4 + 99588378676121541373968947002065 * x ^ 2 - 80723299235887898062168247453281)
      (fun x => 1 * x ^ 35 - 595 * x ^ 33 + 261800 * x ^ 31
        - 99012760 * x ^ 29 + 32597110700 * x ^ 27 - 9274614665316 * x ^ 25
        + 2255327119227000 * x ^ 23 - 462509381864171400 * x ^ 21 + 78728161541762097750 * x ^ 19
        - 10912304217423581083650 * x ^ 17 + 1202944567497141779079000 * x ^ 15 - 102382364654041543858957800 * x ^ 13
        + 6473065479470852785316839500 * x ^ 11 - 288577808717013873504923613060 * x ^ 9 + 8420845003811537102938791848200 * x ^ 7
        - 143339277153216868477471161546872 * x ^ 5 + 1161864417888084649362971048357425 * x ^ 3 - 2825315473256076432175888660864835 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_36 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 36 : ZMod p) = 0 ∧
      (alternatingPower m 37 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 36) (41222060339517702122347079671259045) (970982810785059112379399707952152576)
      (fun x => 1 * x ^ 36 - 630 * x ^ 34 + 294525 * x ^ 32
        - 118815312 * x ^ 30 + 41910570900 * x ^ 28 - 12841774151976 * x ^ 26
        + 3382990678840500 * x ^ 24 - 756833533959553200 * x ^ 22 + 141710690775171775950 * x ^ 20
        - 21824608434847162167300 * x ^ 18 + 2706625276868569002927750 * x ^ 16 - 263268937681821112780177200 * x ^ 14
        + 19419196438412558355950518500 * x ^ 12 - 1038880111381249944617725007016 * x ^ 10 + 37893802517151916963224563316900 * x ^ 8
        - 860035662919301210864826969281232 * x ^ 6 + 10456779760992761844266739435216825 * x ^ 4 - 50855678518609375779165995895567030 * x ^ 2
        + 41222060339517702122347079671259045)
      (fun x => 1 * x ^ 37 - 666 * x ^ 35 + 330225 * x ^ 33
        - 141811824 * x ^ 31 + 53472107700 * x ^ 29 - 17597986800856 * x ^ 27
        + 5006826204683940 * x ^ 25 - 1217514815500150800 * x ^ 23 + 249680740889588367150 * x ^ 21
        - 42500553267860263167900 * x ^ 19 + 5890890308478650182842750 * x ^ 17 - 649396712948492078191103760 * x ^ 15
        + 55270020632404973782320706500 * x ^ 13 - 3494414920100567995532347750872 * x ^ 11 + 155785632570513436404367649191700 * x ^ 9
        - 4545902789716306400285513980486512 * x ^ 7 + 77380170231346437647573871820604505 * x ^ 5 - 627220035062848967943047282711993370 * x ^ 3
        + 1525216232562154978526841947836584665 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_38 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 38 : ZMod p) = 0 ∧
      (alternatingPower m 39 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 38) (-23489580527043108252017828576198947741) (-583203324917310043943191641625494290432)
      (fun x => 1 * x ^ 38 - 703 * x ^ 36 + 369075 * x ^ 34
        - 168401541 * x ^ 32 + 67731336420 * x ^ 30 - 23882982086876 * x ^ 28
        + 7317669068384220 * x ^ 26 - 1927731791208572100 * x ^ 24 + 431266734263834452350 * x ^ 22
        - 80751051208934500019010 * x ^ 20 + 12436323984566039274890250 * x ^ 18 - 1542317193252668685703871430 * x ^ 16
        + 150018627430813500266299060500 * x ^ 14 - 11065647246985131985852434544428 * x ^ 12 + 591985403767951058336597066928460 * x ^ 10
        - 21593038251152455401356191407310932 * x ^ 8 + 490074411465194105101301188197161865 * x ^ 6 - 5958590333097065195458949185763937015 * x ^ 4
        + 28979108418680944592009997008895108635 * x ^ 2 - 23489580527043108252017828576198947741)
      (fun x => 1 * x ^ 39 - 741 * x ^ 37 + 411255 * x ^ 35
        - 199020003 * x ^ 33 + 85210390980 * x ^ 31 - 32118493151316 * x ^ 29
        + 10569966432110540 * x ^ 27 - 3007261594285372476 * x ^ 25 + 731278375490849723550 * x ^ 23
        - 149966237959449785749590 * x ^ 21 + 25527191336740817458985250 * x ^ 19 - 3538257090403181102497116810 * x ^ 17
        + 390048431320115100692377557300 * x ^ 15 - 33196941740955395957557303633284 * x ^ 13 + 2098857340631826479557025964564540 * x ^ 11
        - 93569832421660640072543496098347372 * x ^ 9 + 2730414578163224299850106619955616105 * x ^ 7 - 46477004598157108524579803648958708717 * x ^ 5
        + 376728409442852279696129961115636412255 * x ^ 3 - 916093640554681221828695314471758961899 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem exponent_40 {p m : ℕ} (hp : p.Prime) (large : 101 ≤ p)
    (hm : 2 * (m : ZMod p) + 1 = 0) :
    ¬ ((alternatingPower m 40 : ZMod p) = 0 ∧
      (alternatingPower m 41 : ZMod p) = 0) := by
  exact no_pair_of_cert hp large hm (n := 40) (14851150718114980017877156781405826684425) (387635983772083031828014624002175135645696)
      (fun x => 1 * x ^ 40 - 780 * x ^ 38 + 456950 * x ^ 36
        - 234141180 * x ^ 34 + 106512988725 * x ^ 32 - 42824657535088 * x ^ 30
        + 15099952045872200 * x ^ 28 - 4626556298900573040 * x ^ 26 + 1218797292484749539250 * x ^ 24
        - 272665887198999610453800 * x ^ 22 + 51054382673481634917970500 * x ^ 20 - 7862793534229291338882481800 * x ^ 18
        + 975121078300287751730943893250 * x ^ 16 - 94848404974158274164449438952240 * x ^ 14 + 6996191135439421598523419881881800 * x ^ 12
        - 374279329686642560290173984393389488 * x ^ 10 + 13652072890816121499250533099778080525 * x ^ 8 - 309846697321047390163865357659724724780 * x ^ 6
        + 3767284094428522796961299611156364122550 * x ^ 4 - 18321872811093624436573906289435179237980 * x ^ 2 + 14851150718114980017877156781405826684425)
      (fun x => 1 * x ^ 41 - 820 * x ^ 39 + 506350 * x ^ 37
        - 274279668 * x ^ 35 + 132334319325 * x ^ 33 - 56639063191568 * x ^ 31
        + 21348208064853800 * x ^ 29 - 7025511416849018320 * x ^ 27 + 1998827559674989244370 * x ^ 25
        - 486056581528651479504600 * x ^ 23 + 99677604267273668173180500 * x ^ 21 - 16967080784389523415483250200 * x ^ 19
        + 2351762600606576342409923507250 * x ^ 17 - 259252306929365949382828466469456 * x ^ 15 + 22064910504078175810727708858242600 * x ^ 13
        - 1395041137922940451990648487284451728 * x ^ 11 + 62192776502606775718807984121211255725 * x ^ 9 - 1814816370023277570959782809149816245140 * x ^ 7
        + 30891729574313886935082656811482185804910 * x ^ 5 - 250398928418279533966510052622280782919060 * x ^ 3 + 608897179442714180732963428037638894061425 * x)
      (by intro x; ring) (by intro x; ring)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

theorem fixed_bases : H2 := by
  intro p hp large a lo hi he
  let m := p / 2
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have eq : 2 * m + 1 = p := by
    obtain ⟨k, hk⟩ := hpOdd
    dsimp [m]
    omega
  have hm : 2 * (m : ZMod p) + 1 = 0 := by
    calc
      _ = ((2 * m + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add (2 * m) 1, Nat.cast_mul 2 m, Nat.cast_two, Nat.cast_one]
      _ = 0 := by rw [eq, ZMod.natCast_self]
  change ¬ ((alternatingPower m a : ZMod p) = 0 ∧
      (alternatingPower m (a + 1) : ZMod p) = 0)
  interval_cases a <;> try (exact False.elim ((by decide : ¬ Even _) he))
  · exact exponent_4 hp large hm
  · exact exponent_6 hp large hm
  · exact exponent_8 hp large hm
  · exact exponent_10 hp large hm
  · exact exponent_12 hp large hm
  · exact exponent_14 hp large hm
  · exact exponent_16 hp large hm
  · exact exponent_18 hp large hm
  · exact exponent_20 hp large hm
  · exact exponent_22 hp large hm
  · exact exponent_24 hp large hm
  · exact exponent_26 hp large hm
  · exact exponent_28 hp large hm
  · exact exponent_30 hp large hm
  · exact exponent_32 hp large hm
  · exact exponent_34 hp large hm
  · exact exponent_36 hp large hm
  · exact exponent_38 hp large hm
  · exact exponent_40 hp large hm

end OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H2

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1.H2 :=
  OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H2.fixed_bases
