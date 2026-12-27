import OMAStatements.S_oeis_a084644
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A084644
-- Source: https://oeis.org/A084644/b084644.txt
-- Source: https://www.packomania.com/cci/cci.html (E. Specht, entry 301, reference 21)
-- Source: https://www.packomania.com/cci/txt/cci301.txt (X. Lai, J.-K. Hao, D. Yue, Z. Lu and Z.-H. Fu)

/-!
# Strict density comparisons with rational witnesses

The OEIS table lists 295 and then 343. The published configuration
for 301 discs suggests a possible intervening record. A lower bound
alone cannot establish a record, as the optimum for 295 is unknown.

We prove the lower bound 0.847705 for 301 discs by an integer certificate
and remove all smaller thresholds from the gap test at 295. For the
other comparisons the strict lower cuts of the optimum are exactly the
densities beaten by a rational packing. The three remaining conditions
are the prefix, increases between consecutive entries, and domination
of the intervening counts.
-/

namespace OMA.R_oeis_a084644_R1
open OMA.S_oeis_a084644
open Classical

private lemma nsq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma bounded (m : ℕ) (hm : 0 < m) : BddAbove (feasibleDensities m) := by
  refine ⟨(m:ℝ),?_⟩
  rintro d ⟨r,c,hr,hw,_,rfl⟩
  have hu : r ≤ 1 := by linarith [hw ⟨0,hm⟩,norm_nonneg (c ⟨0,hm⟩)]
  exact mul_le_of_le_one_right (by positivity) (by nlinarith)

private lemma nonneg (m : ℕ) : 0 ≤ optimalDensity m := by
  apply Real.sSup_nonneg
  rintro d ⟨r,c,hr,_,_,rfl⟩
  positivity

private lemma near (z : ℂ) {δ : ℝ} (h : 0 < δ) :
    ∃ x y : ℚ, dist z (⟨x,y⟩ : ℂ) < δ := by
  obtain ⟨x,a,b⟩ := exists_rat_btwn (show z.re < z.re + δ/2 by linarith)
  obtain ⟨y,c,d⟩ := exists_rat_btwn (show z.im < z.im + δ/2 by linarith)
  refine ⟨x,y,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simp only [Complex.sub_re, Complex.sub_im]
  rw [abs_of_neg (sub_neg.mpr a),abs_of_neg (sub_neg.mpr c)]
  linarith

/-- A strict lower cut of the real optimum has a purely rational witness.
First shrink the discs, then perturb the centres by less than the slack. -/
private lemma cut (m : ℕ) (hm : 0 < m) (q : ℚ) (hq : 0 ≤ q) :
    let L := fun (m : ℕ) (q : ℚ) =>
    ∃ r : ℚ, ∃ x y : Fin m → ℚ, 0 < r ∧ r < 1 ∧
      (∀ i, x i ^ 2 + y i ^ 2 ≤ (1-r)^2) ∧
      (∀ i j, i ≠ j → (2*r)^2 ≤ (x i-x j)^2 + (y i-y j)^2) ∧
      q < m*r^2
    (q:ℝ) < optimalDensity m ↔ L m q := by
  dsimp only
  constructor
  · intro h
    have q0 : (0:ℝ) ≤ q := by exact_mod_cast hq
    have ne : (feasibleDensities m).Nonempty := by
      by_contra h'
      rw [optimalDensity,Set.not_nonempty_iff_eq_empty.mp h',Real.sSup_empty] at h
      exact h.not_ge q0
    obtain ⟨_,⟨r,c,hr,hw,hs,rfl⟩,hgt⟩ := exists_lt_of_lt_csSup ne h
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hq' : Real.sqrt ((q:ℝ)/m) < r :=
      (Real.sqrt_lt (by positivity) hr.le).mpr ((div_lt_iff₀ hm').mpr (by linarith))
    obtain ⟨s,hl,hu⟩ := exists_rat_btwn hq'
    have sp : (0:ℝ) < s := (Real.sqrt_nonneg _).trans_lt hl
    have r1 : r ≤ 1 := by linarith [hw ⟨0,hm⟩,norm_nonneg (c ⟨0,hm⟩)]
    choose x y hxy using fun i => near (c i) (sub_pos.mpr hu)
    let f (i) : ℂ := ⟨x i,y i⟩
    change ∀ i, dist (c i) (f i) < r - s at hxy
    refine ⟨s,x,y,by exact_mod_cast sp,by exact_mod_cast (hu.trans_le r1),?_,?_,?_⟩
    · intro i
      have ab : ‖f i‖ ≤ 1 - (s:ℝ) := by
        have g := dist_triangle (f i) (c i) 0
        rw [dist_zero_right,dist_zero_right,dist_comm (f i) (c i)] at g
        linarith [hw i,hxy i]
      have hg := pow_le_pow_left₀ (norm_nonneg _) ab 2
      rw [nsq] at hg
      dsimp only [f] at hg
      exact_mod_cast hg
    · intro i j hne
      have sep : 2*(s:ℝ) ≤ dist (f i) (f j) := by
        have g := dist_triangle (c i) (f i) (c j)
        have t := dist_triangle (f i) (f j) (c j)
        rw [dist_comm (f j) (c j)] at t
        linarith [hs i j hne, hxy i, hxy j]
      have he := pow_le_pow_left₀ (by positivity) sep 2
      rw [dist_eq_norm, nsq, Complex.sub_re, Complex.sub_im] at he
      dsimp only [f] at he
      exact_mod_cast he
    have ht : (q:ℝ) < (m:ℝ) * (s:ℝ)^2 := by
      rw [mul_comm, ← div_lt_iff₀ hm']
      exact (Real.sqrt_lt (by positivity) sp.le).mp hl
    exact_mod_cast ht
  rintro ⟨r,x,y,hr,hu,hw,hs,hd⟩
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have h1 : (r:ℝ) < 1 := by exact_mod_cast hu
  have hx : (q:ℝ) < (m:ℝ)*(r:ℝ)^2 := by exact_mod_cast hd
  apply lt_of_lt_of_le hx
  apply le_csSup (bounded m hm)
  refine ⟨r,(fun i => ⟨x i,y i⟩), hp, ?_, ?_, rfl⟩
  · intro i
    rw [← le_sub_iff_add_le, ← sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr h1.le), nsq]
    dsimp only
    exact_mod_cast hw i
  intro i j hne
  rw [← sq_le_sq₀ (by positivity) dist_nonneg,dist_eq_norm,nsq,Complex.sub_re,Complex.sub_im]
  dsimp only
  exact_mod_cast hs i j hne

private lemma sqDiff (x y : ℕ) :
    (↑(x-y+(y-x)) : ℚ)^2 = ((x:ℚ)-y)^2 := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

private lemma disk_cert (L : List (ℕ × ℕ)) {D R m : ℕ}
    (hp : 0 < R) (hd : R < D) (hL : L.length = m) (hm : 0 < m)
    (wall : L.all (fun p => decide
      ((p.1-D+(D-p.1))^2 + (p.2-D+(D-p.2))^2 ≤ (D-R)^2)) = true)
    (sep : L.Pairwise fun p q => (2*R)^2 ≤
      (p.1-q.1+(q.1-p.1))^2 + (p.2-q.2+(q.2-p.2))^2)
    (dens : D^2 * 847705 < 1000000 * m * R^2) :
    ((847705/1000000:ℚ):ℝ) < optimalDensity m := by
  apply (cut m hm _ (by norm_num)).mpr
  subst m
  have hr : (0:ℚ) < R := by exact_mod_cast hp
  have hD : (0:ℚ) < D := by exact_mod_cast (hp.trans hd)
  let u (i : Fin L.length) := L.get i
  refine ⟨(R:ℚ)/D,fun i => ((u i).1-(D:ℚ))/D,fun i => ((u i).2-(D:ℚ))/D,
    by positivity, (div_lt_one hD).mpr (by exact_mod_cast hd),?_,?_,?_⟩
  · intro i
    have hw : ((u i).1-D+(D-(u i).1))^2 + ((u i).2-D+(D-(u i).2))^2 ≤ (D-R)^2 :=
      of_decide_eq_true (List.all_eq_true.mp wall _ (List.get_mem _ _))
    have h : (↑((u i).1-D+(D-(u i).1)):ℚ)^2 + (↑((u i).2-D+(D-(u i).2)):ℚ)^2 ≤
        (↑(D-R):ℚ)^2 := by exact_mod_cast hw
    rw [sqDiff,sqDiff,Nat.cast_sub hd.le] at h
    have ek : 1-(R:ℚ)/D = ((D:ℚ)-R)/D := by rw [sub_div, div_self hD.ne']
    rw [ek,div_pow,div_pow,← add_div,div_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  · have delta (i j : Fin L.length) (lt : i < j) :
        (2*(R:ℚ))^2 ≤ ((u i).1-((u j).1:ℚ))^2 + ((u i).2-((u j).2:ℚ))^2 := by
      have h : (2*(R:ℚ))^2 ≤
          (↑((u i).1-(u j).1+((u j).1-(u i).1)):ℚ)^2 +
          (↑((u i).2-(u j).2+((u j).2-(u i).2)):ℚ)^2 := by
        exact_mod_cast (List.pairwise_iff_get.mp sep i j lt)
      rwa [sqDiff,sqDiff] at h
    intro i j ne
    simp only [← sub_div, sub_sub_sub_cancel_right, ← mul_div_assoc, div_pow, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases lt_or_gt_of_ne ne with h|h
    · exact delta i j h
    rw [sub_sq_comm ((u i).1:ℚ),sub_sq_comm ((u i).2:ℚ)]
    exact delta j i h
  have he : (D:ℚ)^2 * 847705 < 1000000 * (L.length:ℚ) * R^2 := by exact_mod_cast dens
  rw [div_pow,←mul_div_assoc, div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

-- The 301-centre integer witness, rounded from the Packomania entry.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
private lemma known301 : ((847705/1000000:ℚ):ℝ) < optimalDensity 301 := by
  let pts : List (ℕ × ℕ) := [
    (131841280,155150715), (41624320,109191786), (36317440,136767143), (121227520,155150715),
    (62851840,90808214), (121659275,7817232), (142455040,155150715), (110642448,6784049),
    (174295782,81723292), (52238080,127575357), (121227520,81616428), (194659498,102523178),
    (36317440,81616428), (78680202,173480389), (84538315,17023811), (78772480,100000000),
    (110613760,100000000), (32476212,48659247), (179266645,48198118), (41178235,164070093),
    (25703680,118383572), (172971147,39651627), (94693120,72424643), (115920640,127575357),
    (126534400,127575357), (186784987,137883414), (36317440,118383572), (105306880,127575357),
    (84079360,90808214), (148266750,167696822), (24856085,100544570), (178224290,67193061),
    (158375680,109191786), (169846240,91359343), (115920640,35657499), (89386240,63232857),
    (69467502,178833569), (57544960,100000000), (115920640,54041071), (147761920,109191786),
    (174296320,118383572), (142455040,81616428), (84079360,109191786), (46931200,81616428),
    (135940487,12392533), (41624320,72424643), (20894200,47951375), (105306880,164342501),
    (100000000,100000000), (175051167,155529211), (126534400,90808214), (59516798,175140944),
    (137148160,54041071), (62851840,72424643), (31010560,109191786), (17307438,108020273),
    (59829045,185750110), (131841280,100000000), (35871355,154878307), (167679877,48933839),
    (153297534,34188497), (73924555,17023811), (15089963,118414044), (121227520,63232857),
    (131841280,118383572), (138043569,164804254), (94948989,14957468), (158402048,164327227),
    (110613760,26465713), (169002982,164848867), (126534400,72424643), (158375680,54041071),
    (47024016,44796319), (110613760,44849285), (129918232,189842564), (28876512,146895570),
    (46931200,63232857), (126534400,109191786), (94477469,194531945), (84079360,35657499),
    (126534400,54041071), (153068800,100000000), (100000000,63232857), (89386240,44849285),
    (94693120,90808214), (149151048,180938010), (26143019,57176439), (163682560,118383572),
    (154525345,22580534), (27215858,39425618), (126534400,145958929), (78772480,155150715),
    (41624320,54041071), (84079360,164342501), (184897210,118906097), (137100346,34651176),
    (9337743,127333902), (15503834,57267670), (68158720,44849285), (110613760,173534287),
    (41624320,90808214), (158375680,127575357), (78772480,118383572), (139784551,185930067),
    (164537091,62744495), (21935469,66920587), (51577992,167749568), (94693120,164342501),
    (121317824,173481555), (89386240,136767143), (30569319,164390741), (62900732,34639924),
    (131841280,81616428), (52238080,145958929), (137148160,127575357), (105306880,35657499),
    (158375680,90808214), (17898712,147107901), (65609180,23994067), (100123020,5307690),
    (73465600,54041071), (62851840,109191786), (126534400,35657499), (46931200,100000000),
    (131841280,44849285), (52238080,109191786), (69677653,189706980), (145003162,27566164),
    (100000000,44849285), (50485115,180715941), (78772480,136767143), (121227520,118383572),
    (73465600,35657499), (193782515,113100645), (110613760,81616428), (110613760,63232857),
    (94693120,35657499), (137148160,145958929), (105306880,17273928), (68158720,155150715),
    (94693120,145958929), (121227520,44849285), (23799508,156216296), (164154268,155407369),
    (78951323,7675896), (105306880,72424643), (137148160,90808214), (184628331,57516680),
    (142407226,43842962), (153068800,118383572), (147761920,127575357), (62851840,145958929),
    (131841280,63232857), (168989440,145958929), (157900049,174929109), (163682560,136767143),
    (142455040,100000000), (153068800,81616428), (100000000,81616428), (175153120,100551129),
    (64454234,12231637), (68158720,136767143), (163682560,100000000), (142455040,136767143),
    (57593852,43831710), (147761920,145958929), (99955041,174608506), (162846827,29168769),
    (105306880,145958929), (46931200,118383572), (137148160,72424643), (73465600,90808214),
    (183494076,87025317), (41763251,174667718), (19938677,127855542), (130345666,179062770),
    (16356800,86748733), (181924782,147434968), (163682560,81616428), (73465600,72424643),
    (115920640,72424643), (153068800,136767143), (30162965,91352784), (52238080,54041071),
    (7234941,80988666), (168989440,109191786), (5330103,102097052), (134423109,24364220),
    (120998271,184090503), (13141086,137550112), (153068800,63232857), (73465600,109191786),
    (121227520,26465713), (68158720,100000000), (105306880,54041071), (68158720,81616428),
    (73465600,127575357), (89415505,5900290), (52238080,90808214), (142455040,63232857),
    (89386240,155150715), (147761920,90808214), (152977981,44797446), (179590330,128097882),
    (105267389,194545436), (168989440,127575357), (115907055,16737090), (99842199,185373802),
    (192849697,81406432), (137148160,109191786), (62851840,54041071), (5690103,91489399),
    (94693120,127575357), (94693120,54041071), (105306880,109191786), (84079360,54041071),
    (37829396,39494350), (153068800,155150715), (46931200,155150715), (183484732,76411502),
    (145518848,16964939), (72559908,164808947), (78772480,26465713), (147761920,72424643),
    (162325377,39769712), (182141104,108603351), (78772480,63232857), (100000000,26465713),
    (115920640,164342501), (73465600,145958929), (57544960,155150715), (174014782,57449758),
    (89386240,118383572), (115920640,145958929), (89386240,173534287), (37472650,28886588),
    (115920640,90808214), (16676352,76139785), (126507989,17258729), (57544960,136767143),
    (105306880,90808214), (61946148,164808947), (158375680,145958929), (57544960,63232857),
    (89386240,26465713), (46931200,136767143), (185315567,97489009), (47010074,34161800),
    (115817478,193360616), (121227520,136767143), (84079360,145958929), (176174499,138146962),
    (62851840,127575357), (78685872,184094147), (194347251,91914012), (110613760,155150715),
    (11250005,66991731), (83933117,193320106), (78772480,44849285), (110384654,184145574),
    (31010560,127575357), (57544960,118383572), (52238080,72424643), (89386240,100000000),
    (140227961,175190800), (100000000,155150715), (41624320,145958929), (78772480,81616428),
    (158375680,72424643), (100000000,136767143), (131841280,136767143), (68158720,63232857),
    (14768876,97243036), (45823704,22335878), (35442647,62679226), (115920640,109191786),
    (57544960,81616428), (127429809,164804254), (84079360,72424643), (25704195,81721000),
    (190479358,127933363), (41624320,127575357), (94693120,109191786), (142455040,118383572),
    (31010560,72424643), (121227520,100000000), (55167634,27370047), (54855388,16760881),
    (168989440,72424643), (147761920,54041071), (110613760,118383572), (100000000,118383572),
    (188851024,67254275), (89299497,184147692), (89386240,81616428), (36317440,100000000),
    (84079360,127575357), (68158720,118383572), (6159464,112678359), (110613760,136767143),
    (25703680,136767143)]
  refine disk_cert pts (R:=5306879) (D:=100000000)
    (by decide) (by decide) ?_ (by decide) ?_ ?_ (by decide)
  all_goals unfold pts; decide +kernel

private lemma next_rank (a b : ℕ) (ha : IsRecord a) (hab : a < b)
    (hi : optimalDensity a < optimalDensity b)
    (lo : ∀ j, a < j → j < b → optimalDensity j ≤ optimalDensity a) :
    IsRecord b ∧ Nat.count IsRecord b = Nat.count IsRecord a + 1 := by
  have h : 1 < a := ha.1
  have nob (j) (l : a < j) (u : j < b) : ¬ IsRecord j :=
    fun r => (lo j l u).not_gt (r.2 a h l)
  constructor
  · refine ⟨h.trans hab,?_⟩
    intro j hj uj
    rcases lt_trichotomy j a with lt|rfl|gt
    · exact (ha.2 j hj lt).trans hi
    · exact hi
    exact (lo j gt uj).trans_lt hi
  have claim (k) (hk : a+1 ≤ k) (uk : k ≤ b) :
      Nat.count IsRecord k = Nat.count IsRecord a + 1 := by
    induction k, hk using Nat.le_induction with
    | base => rw [Nat.count_succ,if_pos ha]
    | succ j hj ih =>
      rw [Nat.count_succ,if_neg (nob j hj (by omega)),Nat.add_zero]
      exact ih (by omega)
  exact claim b hab le_rfl

private lemma increasing (i : ℕ) (hi : 5 ≤ i) (hu : i < 84) :
    listedRecords.getD i 0 < listedRecords.getD (i+1) 0 := by
  have h : ∀ j : Fin 79, listedRecords.getD (j.val+5) 0 <
      listedRecords.getD (j.val+5+1) 0 := by decide +kernel
  simpa only [Nat.sub_add_cancel hi] using h ⟨i-5,by omega⟩

/-- Exactly five earlier records, and a strict certificate beating each
earlier count at the 37-disc entry. -/
def H1 : Prop :=
  let L := fun (m : ℕ) (q : ℚ) =>
    ∃ r : ℚ, ∃ x y : Fin m → ℚ, 0 < r ∧ r < 1 ∧
      (∀ i, x i ^ 2 + y i ^ 2 ≤ (1-r)^2) ∧
      (∀ i j, i ≠ j → (2*r)^2 ≤ (x i-x j)^2 + (y i-y j)^2) ∧
      q < m*r^2
  Nat.count IsRecord 37 = 5 ∧
    ∀ j : ℕ, 1 < j → j < 37 → ∃ q : ℚ, 0 ≤ q ∧ L 37 q ∧ ¬ L j q

/-- A rational separating threshold for neighbouring entries. -/
def H2 : Prop :=
  let L := fun (m : ℕ) (q : ℚ) =>
    ∃ r : ℚ, ∃ x y : Fin m → ℚ, 0 < r ∧ r < 1 ∧
      (∀ i, x i ^ 2 + y i ^ 2 ≤ (1-r)^2) ∧
      (∀ i j, i ≠ j → (2*r)^2 ≤ (x i-x j)^2 + (y i-y j)^2) ∧
      q < m*r^2
  ∀ i : ℕ, 5 ≤ i → i < 84 → ∃ q : ℚ, 0 ≤ q ∧
    L (listedRecords.getD (i+1) 0) q ∧ ¬ L (listedRecords.getD i 0) q

/-- Between listed neighbours, every strict rational lower bound transfers
back to the earlier entry. Around 301 only high thresholds are needed. -/
def H3 : Prop :=
  let L := fun (m : ℕ) (q : ℚ) =>
    ∃ r : ℚ, ∃ x y : Fin m → ℚ, 0 < r ∧ r < 1 ∧
      (∀ i, x i ^ 2 + y i ^ 2 ≤ (1-r)^2) ∧
      (∀ i j, i ≠ j → (2*r)^2 ≤ (x i-x j)^2 + (y i-y j)^2) ∧
      q < m*r^2
  ∀ i : ℕ, 5 ≤ i → i < 84 →
    let a := listedRecords.getD i 0
    let b := listedRecords.getD (i+1) 0
    ∀ k : ℕ, a < k → k < b → ∀ q : ℚ, 0 ≤ q →
      (a = 295 ∧ 301 < b → 847705/1000000 ≤ q) → L k q → L a q

lemma gap (h : H3) (i : ℕ) (hi : 5 ≤ i) (hu : i < 84)
    (ha : 1 < listedRecords.getD i 0) (j : ℕ)
    (l : listedRecords.getD i 0 < j) (u : j < listedRecords.getD (i+1) 0) :
    optimalDensity j ≤ optimalDensity (listedRecords.getD i 0) := by
  let a := listedRecords.getD i 0
  let b := listedRecords.getD (i+1) 0
  by_contra! bad
  obtain ⟨q,hq,hj⟩ := exists_rat_btwn bad
  have hq0 : 0 ≤ q := by exact_mod_cast ((nonneg a).trans hq.le : (0:ℝ) ≤ q)
  have ap : 0 < a := by dsimp [a]; omega
  by_cases hc : a = 295 ∧ 301 < b → (847705/1000000 : ℚ) ≤ q
  · have hl := (cut j (by omega) q hq0).mp hj
    exact hq.not_ge ((cut a ap q hq0).mpr (h i hi hu j l u q hq0 hc hl)).le
  push Not at hc
  have hl := (cut 301 (by decide) _ (by norm_num : (0:ℚ) ≤ 847705/1000000)).mp known301
  have hb := h i hi hu 301 (show a < 301 by omega) hc.1.2 _ (by norm_num) (fun _ => le_rfl) hl
  have hk := (cut a ap _ (by norm_num : (0:ℚ) ≤ 847705/1000000)).mpr hb
  exact (hq.trans (Rat.cast_lt.mpr hc.2)).not_ge hk.le

lemma ranks (h₁ : H1) (h₂ : H2) (h₃ : H3) (i : ℕ) (l : 5 ≤ i) (u : i ≤ 84) :
    IsRecord (listedRecords.getD i 0) ∧ Nat.count IsRecord (listedRecords.getD i 0) = i := by
  induction i, l using Nat.le_induction with
  | base =>
    change IsRecord 37 ∧ Nat.count IsRecord 37 = 5
    refine ⟨⟨by decide,?_⟩,h₁.1⟩
    intro j hj hu
    obtain ⟨q,hq,hg,hb⟩ := h₁.2 j hj hu
    exact (le_of_not_gt (mt (cut j (by omega) q hq).mp hb)).trans_lt
      ((cut 37 (by decide) q hq).mpr hg)
  | succ i li ih =>
    obtain ⟨ha,ct⟩ := ih (by omega)
    have him := increasing i li u
    have hl := ha.1
    obtain ⟨q,hq,hg,hb⟩ := h₂ i li u
    have cmp := (le_of_not_gt (mt (cut (listedRecords.getD i 0) (by omega) q hq).mp hb)).trans_lt
      ((cut (listedRecords.getD (i+1) 0) (by omega) q hq).mpr hg)
    obtain ⟨hr,he⟩ := next_rank _ _ ha him cmp (gap h₃ i li u hl)
    exact ⟨hr,by rw [he,ct]⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084644.main := by
  intro h₁ h₂ h₃ n m hn hm
  have hlen : listedRecords.length = 85 := by decide
  have hlt := (List.getElem?_eq_some_iff.mp hm).choose
  obtain ⟨hp,he⟩ := ranks h₁ h₂ h₃ (n-1) (by omega) (by omega)
  have h := Nat.nth_count hp
  rw [he] at h
  rw [h,List.getD_eq_getElem?_getD,hm]
  rfl

end OMA.R_oeis_a084644_R1
