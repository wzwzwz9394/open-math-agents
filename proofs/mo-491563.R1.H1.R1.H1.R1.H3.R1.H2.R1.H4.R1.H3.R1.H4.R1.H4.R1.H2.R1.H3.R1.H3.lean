import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

import Mathlib

-- Credit: @huurou
-- Reused packed sieve and soundness proof by @bigdegenenergy from
-- https://github.com/lefttosolve2/open-math-agents/blob/3b0316cac3d6427921c7bcde71c55e80a674f3e3/proofs/mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.lean
-- The central trinomial recurrence and digit-evaluation credits in that proof also apply here.

/-!
Z.-W. Sun's perfect-power conjecture on central trinomial coefficients (MO 491563):
the local square obstruction for the upper half of the binary readings of ternary indices
in the band [3 ^ 23, 3 ^ 24). The lower eight digits vary inside each of 16,384 windows.
The packed Lucas sieve checks 32 windows at a time. Its single exception,
n = 130618343217, has a separate nonresidue witness at p = 139.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

open OMA.S_mo_491563
open scoped BigOperators

private theorem binom_id (n i : ℕ) :
    ((n : ℤ) + 2) * ((n + 2).choose (i + 1) : ℤ) +
        4 * ((i : ℤ) + 2) * ((n + 1).choose (i + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (i + 1) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) +
          ((i : ℤ) + 1) * ((n + 1).choose i : ℤ) := by
  by_cases hi : i ≤ n + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have h1n : (n + 2).choose (i + 1) = (n + 1).choose i + (n + 1).choose (i + 1) :=
      Nat.choose_succ_succ (n + 1) i
    have h2n : (n + 1).choose (i + 1) = n.choose i + n.choose (i + 1) :=
      Nat.choose_succ_succ n i
    have h3n : (n + 1) * n.choose (i + 1) = (n + 1).choose (i + 2) * (i + 2) :=
      Nat.add_one_mul_choose_eq n (i + 1)
    have h4n : n.choose i * (n + 1) = (n + 1).choose i * d := by
      have h := Nat.choose_mul_succ_eq n i
      rw [show n + 1 - i = d by omega] at h
      exact h
    have h1 : ((n + 2).choose (i + 1) : ℤ) =
        ((n + 1).choose i : ℤ) + ((n + 1).choose (i + 1) : ℤ) := by exact_mod_cast h1n
    have h2 : ((n + 1).choose (i + 1) : ℤ) = (n.choose i : ℤ) + (n.choose (i + 1) : ℤ) := by
      exact_mod_cast h2n
    have h3 : ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) =
        ((n + 1).choose (i + 2) : ℤ) * ((i : ℤ) + 2) := by exact_mod_cast h3n
    have h4 : (n.choose i : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose i : ℤ) * (d : ℤ) := by
      exact_mod_cast h4n
    have h5 : (n : ℤ) + 1 = (i : ℤ) + (d : ℤ) := by exact_mod_cast hd
    linear_combination ((n : ℤ) + 2) * h1 - 4 * h3 - ((n : ℤ) + 1) * h2 +
      ((n + 1).choose i : ℤ) * h5 - h4
  · have hlt : n + 1 < i := by omega
    rw [Nat.choose_eq_zero_of_lt (show n + 2 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n < i + 1 by omega),
      Nat.choose_eq_zero_of_lt hlt]
    simp

private def F (n k : ℕ) : ℤ := (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

private def G (n k : ℕ) : ℤ :=
  4 * (2 * (k : ℤ) + 1) * ((n + 1).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)

private theorem term_id (n k : ℕ) :
    ((n : ℤ) + 2) * F (n + 2) (k + 1) + G n (k + 1) =
      (2 * (n : ℤ) + 3) * F (n + 1) (k + 1) + 3 * ((n : ℤ) + 1) * F n (k + 1) + G n k := by
  have hb : ((n : ℤ) + 2) * ((n + 2).choose (2 * (k + 1)) : ℤ) +
        4 * (2 * (k : ℤ) + 3) * ((n + 1).choose (2 * (k + 1) + 1) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (2 * (k + 1)) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (2 * (k + 1)) : ℤ) +
          (2 * (k : ℤ) + 2) * ((n + 1).choose (2 * k + 1) : ℤ) := by
    have h := binom_id n (2 * k + 1)
    have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e1, e2] at h
    push_cast at h
    linear_combination h
  have hc : ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
    have h := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  simp only [F, G]
  push_cast
  linear_combination ((2 * (k + 1)).choose (k + 1) : ℤ) * hb +
    2 * ((n + 1).choose (2 * k + 1) : ℤ) * hc

private theorem telescope (n N : ℕ) :
    ((n : ℤ) + 2) * ∑ k ∈ Finset.range (N + 1), F (n + 2) k + G n N =
      (2 * (n : ℤ) + 3) * ∑ k ∈ Finset.range (N + 1), F (n + 1) k +
        3 * ((n : ℤ) + 1) * ∑ k ∈ Finset.range (N + 1), F n k := by
  induction N with
  | zero =>
    have h0 : ∀ a : ℕ, F a 0 = 1 := fun a => by simp [F]
    have hG : G n 0 = 4 * ((n : ℤ) + 1) := by simp [G]
    simp only [zero_add, Finset.sum_range_one]
    rw [h0, h0, h0, hG]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have ht := term_id n N
    linear_combination ih + ht

private theorem sum_F (n N : ℕ) (h : n / 2 + 1 ≤ N) :
    ∑ k ∈ Finset.range N, F n k = (centralTrinomial n : ℤ) := by
  unfold centralTrinomial
  simp only [F]
  push_cast
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    have hlt : n < 2 * x := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem recurrence (n : ℕ) :
    (n + 2) * centralTrinomial (n + 2) =
      (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n := by
  have h := telescope n (n / 2 + 1)
  rw [sum_F (n + 2) (n / 2 + 1 + 1) (by omega), sum_F (n + 1) (n / 2 + 1 + 1) (by omega),
    sum_F n (n / 2 + 1 + 1) (by omega)] at h
  have hlt : n + 1 < 2 * (n / 2 + 1) + 1 := by omega
  have hG : G n (n / 2 + 1) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hG, add_zero] at h
  exact_mod_cast h

def fastTAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | fuel + 1, k, a, b =>
      fastTAux fuel (k + 1) b (((2 * k + 3) * b + 3 * (k + 1) * a) / (k + 2))

def fastT (n : ℕ) : ℕ := fastTAux n 0 1 1

private lemma fastTAux_eq (fuel k : ℕ) :
    fastTAux fuel k (centralTrinomial k) (centralTrinomial (k + 1)) =
      centralTrinomial (k + fuel) := by
  induction fuel generalizing k with
  | zero => simp [fastTAux]
  | succ fuel ih =>
    have hrec := recurrence k
    have hdiv : ((2 * k + 3) * centralTrinomial (k + 1) + 3 * (k + 1) * centralTrinomial k) /
        (k + 2) = centralTrinomial (k + 2) := by
      rw [← hrec, mul_comm, Nat.mul_div_cancel _ (by omega)]
    simp only [fastTAux, hdiv]
    rw [ih (k + 1)]
    congr 1
    omega

lemma fastT_eq (n : ℕ) : fastT n = centralTrinomial n := by
  have h := fastTAux_eq n 0
  rw [OMA.R_mo_491563_R1_H1_R1.a_0, OMA.R_mo_491563_R1_H1_R1.a_1, zero_add] at h
  exact h


def TB : ℕ := 52866801305949397812431028255776686954127866029632635004380929643235403432497792477159185136489610573556873091883017190894027828167787666327725460722157083808528430775419054844972979058486361825962199321317819826235465861671342345826116849397096269731588556335381655336703297659984371231829015141382882138868603326103440028112784333393110379298776942675686970930379703841794922526149505319282681468240110340304824271157045528567167816310299890774814432158624702156988844947641192971235261345749055601670887995781422572441989208604601119308039815141715155077372010077999284675029176208858825424057488640197898065103768014747634793912737372061835515894697286032745988043891826927024984065213363131096820357272126418292283514274241796306397946422063129718216860924144733975393262880407217299552110298486642059007271495771876052592158257402542991806250300477798600709295280293614264116851007863457311399857438293006828919770338214858215584025802926703588512737068728072820914995562419904938765204640796924037859898574699005437672212807718453684607009980695253436233287434069581348476533967107884124265195096621716247300096345387869982245409868317901491777490034118731457210115984016773941618664455270998720709098040007176777460468501866031323023038652832647678630408179029540194881266280769458529751767454153939806241092528583722306636708956617340082076570807520933210148543546408255060499237926207696596366907531196154783101758068720779648013614675480687952704401340666775841575261900335881127931760786754548178794087720456544543550736541394865535979804417373918568644386159993271222193507221008860295909092111199020079130126902220246226460558841681994621993280650503752592715102159978055627587741486152683056649204135324914687504682023759690217742004220921896411353767121392155987762901842508261463392617886354093804554197295664792511952904937507156486375900118755707601962491286799487045913273968701306112757465600457935741878396805296678767329619929425856731366893633480990716338695058641179533527623999957444817781200515209726472214439188712348611678194240163934310949320996639627824630569106746022144926794031317084942678085808775469374183022569435786699955552377091761981006643612138106301761222228211017041075939612962744334851913785599353626323274407850270516456548368635854607886251630222235819607060474533200518605298890614033329395457223256298523382043398062998838160634423896000859690336300742079743348583330893073446904897791683622288101492728493626834068199584633223379337729937289283656318277800989909482592774867830627926998255440015967321828231356065110988730721942289228992391517872791908163575060420950801875030825601205495538550744957772338094557973086725168696110334352083229175862217297680430891490932339110265756867229665032679776723550691380602219790202824341344130360771592739816720351028469899694393786720792640711055642341508737608864634452002008122089963706320033099775534466055585322508493690148366830238971031605595623061546347152251977158778064736469178697425573972815883021996063799976455983349904195543180343018291114967444162832959359091971131876957031752071155125266223332774901878301445059580727629190318182016857398560249019043395259364376740090834248761172642536353188984635142810786329608563795585935352535711726269479773795911214364848571172278576571870400776367867911501009567312321184329073907894383194899149875185035245715285316334180168114581251550596549350562637444440831280122667180211555869280637564553731242405846636888006172661316472538249421513240813661476156032127917266003244870845967765494111204850372714989273582979572870944919191332782474019336076729333537282800711768956239734322501034956231388197453854854574548057714104510460072673844723815112000339768045384617075311333515638343507174199799272519033874878186425549998910018007371497283812147374852772808305571557836971875678868431472657821131671850091427156678486137842459843427797725244650989529707877470085902320189887481124195886771113301928952664880872721595824466465065928758144494877187433766591013293906985828395642915446572940563346947142983035767015193655908135697404216334734593766609795260938909542240511655068603404116360313834711896244259809267936071147620186357571227428136761621642716710630024291888312582209253236829584872800131231717919989751466700131562854866964455635671526188282853848710492155187657949473257306165006764544500579298348474296185422362399629871820978366833807538064372113479212962319320061366961683594742159697601627149207547767336280814006493969941971775857808167286614508091630229448559006008206571614395781555220212500736985836928406765034734672896853080187366698118761021189753438089251661103973226809714120284444384072212303169804157918351365082108916653037895223300950606704177884171957835537719557454046946686693130508056299616208028924349358948141096885875586502492968949657481187632170741711184090707888561433452194519352613666930699661056533360747594033576544829729191021971153733393398424626437801981487948517802854353207536996436011553146749571396247217667049432315104590060781310630287587975091320342012142149330839387244879883999168570635375824832755316221134753450207290200334342398455054556332342266850723794116816132878382855022431575848885642904224703721820471158222759410324905258579214878784015925362865460030775327244405708850094495394296970053600855787084492830964729465802607576626959187800325127540106157540614364719347788809362979706608114999922400640938372929755675190726045597904377979306973481493368184344322552217630057314254365526536308896787411660876767671622022797341852500684151136206408112674237816624804409400239269231198046690503100550240996225257936649147996920615512651987471218610252184830300249980057692943961607134530681988363622148736321836513439207552252910178896720547924543094529483751658408864183411149124010905285868660182489813466288147760519621864606610192260944435344034285802059950999447519934585164033805939620309038138913739216848133912748849502964578880893057900767505912452796143848379140158813912552208949717861619955474026959568987791111041464049334361850350499633243976161549011843402052064674587041658736513364824129107000948626840287028468518058240868060759687733253651515153783644802613023125782747384603640337957723271894940340595199265131968020946504966337313431504912112783890010748430281056629136370005423624033036856895865127374563300000509891291000745585639249450729412180658754300664873235838632344708017687655611755104023286624227011205644650670022495975317132664790823060801298261321546305178622403989160691676841420215010128772946763894069012586347879911263135907140599809

def tb (d : ℕ) : ℕ := (TB >>> (192 * d)) &&& (2 ^ 192 - 1)

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

private lemma tb_all : (List.range 114).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 114) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 113) (f : ℕ) :
    ∀ m a : ℕ, m < p ^ f →
      dpR p f m a % p = (a * ((Nat.digits p m).map centralTrinomial).prod) % p := by
  induction f with
  | zero =>
    intro m a hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [dpR]
  | succ f ih =>
    intro m a hm
    show (cond (Nat.beq m 0) a (dpR p f (m / p) (a * (tb (m % p) % p) % p))) % p = _
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hb : Nat.beq m 0 = false := by
        cases h : Nat.beq m 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hm0
      rw [hb, cond_false]
      have hlt_p : m % p < p := Nat.mod_lt m (by omega)
      have hts : tb (m % p) = centralTrinomial (m % p) := tb_eq (m % p) (by omega)
      have hdiv_lt : m / p < p ^ f := by
        have hmul : p * (m / p) ≤ m := Nat.mul_div_le m p
        have hpow : p ^ (f + 1) = p * p ^ f := by rw [pow_succ, mul_comm]
        rw [hpow] at hm
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hm)
      rw [ih (m / p) _ hdiv_lt, hts, Nat.digits_eq_cons_digits_div (by omega) hm0,
        List.map_cons, List.prod_cons]
      generalize centralTrinomial (m % p) = c
      generalize ((Nat.digits p (m / p)).map centralTrinomial).prod = P
      show Nat.ModEq p _ _
      calc a * (c % p) % p * P ≡ a * (c % p) * P [MOD p] := (Nat.mod_modEq _ p).mul_right _
        _ ≡ a * c * P [MOD p] := ((Nat.mod_modEq c p).mul_left a).mul_right P
        _ = a * (c * P) := by ring

lemma ternR_spec (f : ℕ) : ∀ m : ℕ, m < 2 ^ f → ternR f m = Nat.ofDigits 3 (Nat.digits 2 m) := by
  induction f with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [ternR]
  | succ f ih =>
    intro m hm
    show m % 2 + 3 * ternR f (m / 2) = _
    have hdiv : m / 2 < 2 ^ f := by
      rw [pow_succ] at hm
      omega
    rw [ih (m / 2) hdiv]
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · rw [Nat.digits_eq_cons_digits_div (by norm_num) hm0, Nat.ofDigits_cons]

/-- The Lucas digit product of `n` in base `p`. -/
def lp (p n : ℕ) : ℕ := ((Nat.digits p n).map centralTrinomial).prod

private lemma lp_zero (p : ℕ) : lp p 0 = 1 := by simp [lp]

private lemma lp_step {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    lp p m = centralTrinomial (m % p) * lp p (m / p) := by
  by_cases h : m = 0
  · subst h
    simp [lp, OMA.R_mo_491563_R1_H1_R1.a_0]
  · unfold lp
    rw [Nat.digits_eq_cons_digits_div (by omega) h, List.map_cons, List.prod_cons]

private lemma lp_split {p : ℕ} (hp : 2 ≤ p) (q k : ℕ) :
    ∀ r : ℕ, r < p ^ k → lp p (q * p ^ k + r) = lp p q * lp p r := by
  induction k with
  | zero =>
    intro r hr
    have h0 : r = 0 := by simpa using hr
    subst h0
    simp [lp_zero]
  | succ k ih =>
    intro r hr
    have hp0 : 0 < p := by omega
    have e : q * p ^ (k + 1) + r = p * (q * p ^ k) + r := by ring
    have h1 : (q * p ^ (k + 1) + r) % p = r % p := by rw [e, Nat.mul_add_mod]
    have h2 : (q * p ^ (k + 1) + r) / p = q * p ^ k + r / p := by
      rw [e, Nat.mul_add_div hp0]
    have h3 : r / p < p ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [pow_succ, mul_comm] at hr
      exact hr
    rw [lp_step hp (q * p ^ (k + 1) + r), h1, h2, ih _ h3, lp_step hp r]
    ring

/-- Euler power of the digit product. -/
def eu (p n : ℕ) : ZMod p := (lp p n : ZMod p) ^ (p / 2)

private lemma eu_split {p : ℕ} (hp : 2 ≤ p) (q k r : ℕ) (hr : r < p ^ k) :
    eu p (q * p ^ k + r) = eu p q * eu p r := by
  unfold eu
  rw [lp_split hp q k r hr, Nat.cast_mul, mul_pow]

def ev (p m : ℕ) : ℕ := (dpR p 17 m 1) ^ (p / 2) % p

private lemma ev_cast {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (hm : m < p ^ 17) :
    ((ev p m : ℕ) : ZMod p) = eu p m := by
  have h := dpR_mod p hp hp' 17 m 1 hm
  rw [one_mul] at h
  have hc : ((dpR p 17 m 1 : ℕ) : ZMod p) = (lp p m : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
  unfold ev eu
  rw [ZMod.natCast_mod, Nat.cast_pow, hc]

/-- `true` stands for the character value `-1` and `false` for `1`. -/
def sg (p : ℕ) (s : Bool) : ZMod p := cond s (-1) 1

def pick (p e : ℕ) (s : Bool) (t : Bool → ℕ) : ℕ :=
  cond (Nat.beq e 1) (t s) (cond (Nat.beq e (p - 1)) (t (!s)) 0)

private lemma pick_sound {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (hm : m < p ^ 17)
    (s : Bool) (t : Bool → ℕ) (j : ℕ) (h : (pick p (ev p m) s t).testBit j = true) :
    ∃ s' : Bool, (t s').testBit j = true ∧ eu p m * sg p s' = sg p s := by
  have hc := ev_cast hp hp' hm
  unfold pick at h
  cases h1 : Nat.beq (ev p m) 1 with
  | true =>
    rw [h1, cond_true] at h
    refine ⟨s, h, ?_⟩
    rw [← hc, Nat.eq_of_beq_eq_true h1]
    simp
  | false =>
    rw [h1, cond_false] at h
    cases h2 : Nat.beq (ev p m) (p - 1) with
    | true =>
      rw [h2, cond_true] at h
      refine ⟨!s, h, ?_⟩
      rw [← hc, Nat.eq_of_beq_eq_true h2, Nat.cast_sub (by omega)]
      cases s <;> simp [sg]
    | false =>
      rw [h2, cond_false] at h
      simp at h

/-- Bit `i < p ^ k` of `tab p k s` is set if the character at `i` is the one of `s`. -/
def tab (p k : ℕ) : Bool → ℕ :=
  Nat.rec (fun s => cond s 0 1)
    (fun k ih s => Nat.rec 0
      (fun d acc => acc ||| (pick p (ev p d) s ih <<< (d * Nat.pow p k))) p) k

private lemma tab_sound {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (k : ℕ) :
    ∀ (s : Bool) (i : ℕ), (tab p k s).testBit i = true → i < p ^ k ∧ eu p i = sg p s := by
  induction k with
  | zero =>
    intro s i h
    cases s with
    | true =>
      have h' : (0 : ℕ).testBit i = true := h
      simp at h'
    | false =>
      have h' : (1 : ℕ).testBit i = true := h
      have hi : i = 0 := by
        by_contra hne
        have := Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hne)
        rw [this] at h'
        exact absurd h' (by decide)
      subst hi
      simp [eu, lp_zero, sg]
  | succ k ih =>
    intro s i h
    have key : ∀ D : ℕ, D ≤ p →
        (Nat.rec (motive := fun _ => ℕ) 0
          (fun d acc => acc ||| (pick p (ev p d) s (tab p k) <<< (d * Nat.pow p k))) D).testBit i
            = true →
        ∃ d, d < p ∧ d * p ^ k ≤ i ∧
          (pick p (ev p d) s (tab p k)).testBit (i - d * p ^ k) = true := by
      intro D
      induction D with
      | zero =>
        intro _ h0
        have h0' : (0 : ℕ).testBit i = true := h0
        simp at h0'
      | succ D iD =>
        intro hD h0
        have h1 := h0
        change Nat.testBit ((Nat.rec (motive := fun _ => ℕ) 0
          (fun d acc => acc ||| (pick p (ev p d) s (tab p k) <<< (d * Nat.pow p k))) D : ℕ) |||
            (pick p (ev p D) s (tab p k) <<< (D * p ^ k))) i = true at h1
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact iD (by omega) h1
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨D, by omega, h1.1, h1.2⟩
    obtain ⟨d, hd, hle, hb⟩ := key p le_rfl h
    have hd17 : d < p ^ 17 := lt_of_lt_of_le hd (Nat.le_self_pow (by norm_num) p)
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' hd17 s (tab p k) _ hb
    obtain ⟨hj, hej⟩ := ih s' _ hs'
    have hi : i = d * p ^ k + (i - d * p ^ k) := by omega
    constructor
    · have h1 : (d + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hd
      rw [pow_succ, mul_comm (p ^ k) p]
      rw [add_mul, one_mul] at h1
      omega
    · rw [hi, eu_split hp d k _ hj, hej, he]

/-- Bit `j` is set only if the character at `b + j` is `-1`. -/
def win (p k b : ℕ) : ℕ :=
  (pick p (ev p (b / Nat.pow p k)) true (tab p k) >>> (b % Nat.pow p k)) |||
    (pick p (ev p (b / Nat.pow p k + 1)) true (tab p k) <<< (Nat.pow p k - b % Nat.pow p k))

private lemma win_sound {p k b j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 113) (hb : b + 1 < p ^ 17)
    (h : (win p k b).testBit j = true) : eu p (b + j) = -1 := by
  have hw : 0 < p ^ k := Nat.pow_pos (by omega)
  have hq : b / p ^ k ≤ b := Nat.div_le_self _ _
  have hdm : b / p ^ k * p ^ k + b % p ^ k = b := Nat.div_add_mod' _ _
  have hlt : b % p ^ k < p ^ k := Nat.mod_lt _ hw
  unfold win at h
  change ((pick p (ev p (b / p ^ k)) true (tab p k) >>> (b % p ^ k)) |||
    (pick p (ev p (b / p ^ k + 1)) true (tab p k) <<< (p ^ k - b % p ^ k))).testBit j = true at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' (by omega) true (tab p k) _ h
    obtain ⟨hj, hej⟩ := tab_sound hp hp' k s' _ hs'
    have hi : b + j = b / p ^ k * p ^ k + (b % p ^ k + j) := by omega
    rw [hi, eu_split hp _ k _ hj, hej, he]
    rfl
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' (by omega) true (tab p k) _ h2
    obtain ⟨hj, hej⟩ := tab_sound hp hp' k s' _ hs'
    have hi : b + j = (b / p ^ k + 1) * p ^ k + (j - (p ^ k - b % p ^ k)) := by
      rw [add_mul, one_mul]
      omega
    rw [hi, eu_split hp _ k _ hj, hej, he]
    rfl

/-- Remove from the packed set `A` the indices that fail at the listed primes. -/
def kill (b : ℕ) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun A => Nat.beq A 0)
    (fun pk _ ih A => cond (Nat.beq A 0) true (ih (A ^^^ (A &&& win pk.1 pk.2 b)))) l

private lemma kill_sound (b j : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ pk ∈ l, 2 ≤ pk.1 ∧ pk.1 ≤ 113 ∧ b + 1 < pk.1 ^ 17) :
    ∀ A : ℕ, kill b l A = true → A.testBit j = true → ∃ pk ∈ l, eu pk.1 (b + j) = -1 := by
  induction l with
  | nil =>
    intro A h hA
    have h0 : A = 0 := Nat.eq_of_beq_eq_true h
    subst h0
    simp at hA
  | cons pk l ih =>
    intro A h hA
    have h' : cond (Nat.beq A 0) true (kill b l (A ^^^ (A &&& win pk.1 pk.2 b))) = true := h
    cases h0 : Nat.beq A 0 with
    | true =>
      have h1 : A = 0 := Nat.eq_of_beq_eq_true h0
      subst h1
      simp at hA
    | false =>
      rw [h0, cond_false] at h'
      cases hw : (win pk.1 pk.2 b).testBit j with
      | true =>
        obtain ⟨h1, h2, h3⟩ := hl pk List.mem_cons_self
        exact ⟨pk, List.mem_cons_self, win_sound h1 h2 h3 hw⟩
      | false =>
        have hA' : (A ^^^ (A &&& win pk.1 pk.2 b)).testBit j = true := by
          rw [Nat.testBit_xor, Nat.testBit_and, hw, hA]
          rfl
        obtain ⟨x, hx, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ h' hA'
        exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- The sieve primes, with the digit length of the tables. -/
def sieve : List (ℕ × ℕ) :=
  [(5, 6), (7, 5), (11, 4), (13, 4), (19, 3), (23, 3), (17, 4), (29, 3), (31, 3), (83, 2), (89, 2), (97, 2), (101, 2), (103, 2), (107, 2), (109, 2), (113, 2), (37, 3), (41, 3), (43, 3), (47, 3), (53, 3), (59, 3), (61, 3), (67, 3), (71, 3), (73, 3), (79, 3)]

private lemma sieve_spec :
    ∀ pk ∈ sieve, pk.1.Prime ∧ 5 ≤ pk.1 ∧ pk.1 ≤ 113 ∧ pk.1 % 2 = 1 := by
  decide +kernel

private lemma not_sq_of_eu {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (h : eu p n = -1) : ∀ x : ZMod p, x ^ 2 ≠ (lp p n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨by omega⟩
  intro x hx
  have h2 : 2 * (p / 2) = p - 1 := by omega
  unfold eu at h
  rw [← hx, ← pow_mul, h2] at h
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega)] at h
    exact absurd h.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [ZMod.pow_card_sub_one_eq_one hx0] at h
    exact ZMod.neg_one_ne_one h.symm

private lemma ternR_add (a c : ℕ) : ∀ m : ℕ,
    ternR (a + c) m = 3 ^ a * ternR c (m / 2 ^ a) + ternR a m := by
  induction a with
  | zero =>
    intro m
    simp [ternR]
  | succ a ih =>
    intro m
    have e : a + 1 + c = (a + c) + 1 := by omega
    rw [e]
    change m % 2 + 3 * ternR (a + c) (m / 2) = _ + (m % 2 + 3 * ternR a (m / 2))
    rw [ih (m / 2), Nat.div_div_eq_div_mul, pow_succ 2 a, mul_comm (2 ^ a) 2, pow_succ 3 a]
    ring

private lemma ternR_low (a : ℕ) : ∀ m : ℕ, ternR a (m % 2 ^ a) = ternR a m := by
  induction a with
  | zero => intro m; rfl
  | succ a ih =>
    intro m
    change (m % 2 ^ (a + 1)) % 2 + 3 * ternR a (m % 2 ^ (a + 1) / 2) = m % 2 + 3 * ternR a (m / 2)
    rw [pow_succ, mul_comm (2 ^ a) 2, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

/-- The set of the integers below `3 ^ 8` without a ternary digit `2`. -/
def MASK : ℕ := 4040889426609794578597725497944437973853709184376588715401878372542401705136288577909043134451077309202306767090998974385410917479974365432184274655467685728676168025156578076213618205686225447896071143561290354641206737516664749988501448510145536295110692015903085112951546018718573480369501220298194805874806906973258268683239864748246368753197391833533922260098194378435367617465210466098006901195772713677146862957918307492919914772078363805246805802198200655072831898594808323973282473525788040808517929939718913475723814567358891939380034076467339344957847077606910322385964772560164678734081795005372936970552958083789559512156918243045821128096849236778906385518647108219168479365282249855341756384613598285723440214118211663739880172262859447295449079358620309395045800784145650472740948347237894107140180502577266363644256287125839857721193082286947698560332553979994590638041109990044127734833606664604894806255314058097361768784447187230163154304317311863753680000379823076891

private lemma mask_all : (List.range 256).all (fun i => MASK.testBit (ternR 8 i)) = true := by
  decide +kernel

private lemma mask_mem (m : ℕ) : MASK.testBit (ternR 8 m) = true := by
  rw [← ternR_low 8 m]
  exact List.all_eq_true.mp mask_all _ (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))

/-- p = 139 certifies the one index excluded from the packed windows. -/
private lemma exceptional_eu : eu 139 130618343217 = -1 := by
  have hprod : lp 139 130618343217 =
      ((Nat.digits 139 130618343217).map fastT).prod := by
    simp only [lp, show fastT = centralTrinomial from funext fastT_eq]
  unfold eu
  rw [hprod]
  decide +kernel

/-- At the exceptional window, remove the bit for the separately checked index. -/
def windowMask (t : ℕ) : ℕ :=
  if t = 56717 then 4040889426609794578597725497944437973853709184376588715401878372542401705136288577909043134451077309202306767090998974385410917479974365432184274655467685728676168025156578076213618205686225447896071143561290354641206737516664749988501448510145536295110692015903085112951546018718573480369501220298194805874806906973258268683239864748246368753197391833533922260098194378435367617465210466098006901195772713677146862957918307492919914772078363805246805802198200655072831898594808323973282473525788040808517929939718913475723814567358891939380034076467339344957847077606910322385964772560164678734081795005372936970552958083789559512156918243045821128096849236778906385518647108219168479365282249855341756384613598285723440214118211663739880172262859447295449079358620309395045800784145650472740948347237894107140180502577266363644256287125839857721193082286947698560332553979994590638041109990044127734833606664604894806255314058097361768784447187230163154304317311863753679999830067263003 else MASK

private lemma exception_mask_all :
    (List.range 256).all
      (fun i => (i == 14) || (windowMask 56717).testBit (ternR 8 i)) = true := by
  decide +kernel

private lemma window_mask_mem (m : ℕ) (hne : m ≠ 14519566) :
    (windowMask (m / 256)).testBit (ternR 8 m) = true := by
  by_cases h : m / 256 = 56717
  · rw [h, ← ternR_low 8 m]
    have hmem : m % 256 ∈ List.range 256 :=
      List.mem_range.mpr (Nat.mod_lt _ (by norm_num))
    have hb := List.all_eq_true.mp exception_mask_all _ hmem
    rw [Bool.or_eq_true] at hb
    rcases hb with heq | ht
    · have heq' := beq_iff_eq.mp heq
      exact False.elim (hne (by omega))
    · exact ht
  · rw [windowMask, if_neg h]
    exact mask_mem m

def chk (lo len : ℕ) : Bool :=
  Nat.rec true (fun i acc => kill (6561 * ternR 16 (lo + i)) sieve (windowMask (lo + i)) && acc) len

private lemma chk_sound (lo len : ℕ) (h : chk lo len = true) :
    ∀ i, i < len → kill (6561 * ternR 16 (lo + i)) sieve (windowMask (lo + i)) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (kill (6561 * ternR 16 (lo + len)) sieve (windowMask (lo + len)) && chk lo len) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · subst hi
      exact h'.1

set_option maxHeartbeats 0 in
private def c_0 : chk 49152 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_1 : chk 49184 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_2 : chk 49216 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_3 : chk 49248 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_4 : chk 49280 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_5 : chk 49312 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_6 : chk 49344 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_7 : chk 49376 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_8 : chk 49408 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_9 : chk 49440 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_10 : chk 49472 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_11 : chk 49504 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_12 : chk 49536 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_13 : chk 49568 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_14 : chk 49600 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_15 : chk 49632 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_16 : chk 49664 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_17 : chk 49696 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_18 : chk 49728 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_19 : chk 49760 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_20 : chk 49792 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_21 : chk 49824 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_22 : chk 49856 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_23 : chk 49888 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_24 : chk 49920 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_25 : chk 49952 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_26 : chk 49984 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_27 : chk 50016 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_28 : chk 50048 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_29 : chk 50080 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_30 : chk 50112 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_31 : chk 50144 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_32 : chk 50176 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_33 : chk 50208 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_34 : chk 50240 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_35 : chk 50272 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_36 : chk 50304 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_37 : chk 50336 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_38 : chk 50368 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_39 : chk 50400 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_40 : chk 50432 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_41 : chk 50464 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_42 : chk 50496 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_43 : chk 50528 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_44 : chk 50560 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_45 : chk 50592 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_46 : chk 50624 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_47 : chk 50656 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_48 : chk 50688 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_49 : chk 50720 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_50 : chk 50752 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_51 : chk 50784 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_52 : chk 50816 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_53 : chk 50848 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_54 : chk 50880 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_55 : chk 50912 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_56 : chk 50944 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_57 : chk 50976 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_58 : chk 51008 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_59 : chk 51040 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_60 : chk 51072 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_61 : chk 51104 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_62 : chk 51136 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_63 : chk 51168 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_64 : chk 51200 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_65 : chk 51232 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_66 : chk 51264 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_67 : chk 51296 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_68 : chk 51328 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_69 : chk 51360 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_70 : chk 51392 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_71 : chk 51424 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_72 : chk 51456 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_73 : chk 51488 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_74 : chk 51520 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_75 : chk 51552 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_76 : chk 51584 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_77 : chk 51616 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_78 : chk 51648 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_79 : chk 51680 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_80 : chk 51712 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_81 : chk 51744 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_82 : chk 51776 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_83 : chk 51808 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_84 : chk 51840 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_85 : chk 51872 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_86 : chk 51904 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_87 : chk 51936 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_88 : chk 51968 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_89 : chk 52000 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_90 : chk 52032 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_91 : chk 52064 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_92 : chk 52096 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_93 : chk 52128 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_94 : chk 52160 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_95 : chk 52192 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_96 : chk 52224 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_97 : chk 52256 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_98 : chk 52288 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_99 : chk 52320 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_100 : chk 52352 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_101 : chk 52384 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_102 : chk 52416 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_103 : chk 52448 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_104 : chk 52480 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_105 : chk 52512 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_106 : chk 52544 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_107 : chk 52576 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_108 : chk 52608 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_109 : chk 52640 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_110 : chk 52672 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_111 : chk 52704 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_112 : chk 52736 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_113 : chk 52768 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_114 : chk 52800 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_115 : chk 52832 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_116 : chk 52864 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_117 : chk 52896 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_118 : chk 52928 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_119 : chk 52960 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_120 : chk 52992 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_121 : chk 53024 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_122 : chk 53056 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_123 : chk 53088 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_124 : chk 53120 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_125 : chk 53152 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_126 : chk 53184 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_127 : chk 53216 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_128 : chk 53248 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_129 : chk 53280 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_130 : chk 53312 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_131 : chk 53344 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_132 : chk 53376 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_133 : chk 53408 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_134 : chk 53440 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_135 : chk 53472 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_136 : chk 53504 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_137 : chk 53536 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_138 : chk 53568 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_139 : chk 53600 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_140 : chk 53632 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_141 : chk 53664 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_142 : chk 53696 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_143 : chk 53728 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_144 : chk 53760 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_145 : chk 53792 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_146 : chk 53824 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_147 : chk 53856 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_148 : chk 53888 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_149 : chk 53920 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_150 : chk 53952 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_151 : chk 53984 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_152 : chk 54016 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_153 : chk 54048 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_154 : chk 54080 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_155 : chk 54112 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_156 : chk 54144 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_157 : chk 54176 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_158 : chk 54208 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_159 : chk 54240 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_160 : chk 54272 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_161 : chk 54304 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_162 : chk 54336 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_163 : chk 54368 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_164 : chk 54400 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_165 : chk 54432 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_166 : chk 54464 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_167 : chk 54496 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_168 : chk 54528 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_169 : chk 54560 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_170 : chk 54592 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_171 : chk 54624 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_172 : chk 54656 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_173 : chk 54688 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_174 : chk 54720 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_175 : chk 54752 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_176 : chk 54784 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_177 : chk 54816 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_178 : chk 54848 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_179 : chk 54880 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_180 : chk 54912 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_181 : chk 54944 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_182 : chk 54976 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_183 : chk 55008 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_184 : chk 55040 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_185 : chk 55072 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_186 : chk 55104 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_187 : chk 55136 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_188 : chk 55168 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_189 : chk 55200 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_190 : chk 55232 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_191 : chk 55264 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_192 : chk 55296 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_193 : chk 55328 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_194 : chk 55360 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_195 : chk 55392 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_196 : chk 55424 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_197 : chk 55456 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_198 : chk 55488 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_199 : chk 55520 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_200 : chk 55552 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_201 : chk 55584 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_202 : chk 55616 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_203 : chk 55648 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_204 : chk 55680 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_205 : chk 55712 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_206 : chk 55744 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_207 : chk 55776 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_208 : chk 55808 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_209 : chk 55840 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_210 : chk 55872 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_211 : chk 55904 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_212 : chk 55936 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_213 : chk 55968 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_214 : chk 56000 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_215 : chk 56032 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_216 : chk 56064 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_217 : chk 56096 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_218 : chk 56128 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_219 : chk 56160 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_220 : chk 56192 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_221 : chk 56224 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_222 : chk 56256 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_223 : chk 56288 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_224 : chk 56320 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_225 : chk 56352 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_226 : chk 56384 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_227 : chk 56416 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_228 : chk 56448 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_229 : chk 56480 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_230 : chk 56512 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_231 : chk 56544 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_232 : chk 56576 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_233 : chk 56608 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_234 : chk 56640 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_235 : chk 56672 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_236 : chk 56704 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_237 : chk 56736 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_238 : chk 56768 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_239 : chk 56800 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_240 : chk 56832 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_241 : chk 56864 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_242 : chk 56896 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_243 : chk 56928 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_244 : chk 56960 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_245 : chk 56992 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_246 : chk 57024 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_247 : chk 57056 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_248 : chk 57088 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_249 : chk 57120 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_250 : chk 57152 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_251 : chk 57184 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_252 : chk 57216 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_253 : chk 57248 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_254 : chk 57280 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_255 : chk 57312 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_256 : chk 57344 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_257 : chk 57376 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_258 : chk 57408 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_259 : chk 57440 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_260 : chk 57472 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_261 : chk 57504 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_262 : chk 57536 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_263 : chk 57568 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_264 : chk 57600 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_265 : chk 57632 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_266 : chk 57664 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_267 : chk 57696 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_268 : chk 57728 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_269 : chk 57760 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_270 : chk 57792 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_271 : chk 57824 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_272 : chk 57856 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_273 : chk 57888 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_274 : chk 57920 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_275 : chk 57952 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_276 : chk 57984 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_277 : chk 58016 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_278 : chk 58048 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_279 : chk 58080 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_280 : chk 58112 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_281 : chk 58144 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_282 : chk 58176 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_283 : chk 58208 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_284 : chk 58240 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_285 : chk 58272 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_286 : chk 58304 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_287 : chk 58336 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_288 : chk 58368 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_289 : chk 58400 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_290 : chk 58432 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_291 : chk 58464 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_292 : chk 58496 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_293 : chk 58528 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_294 : chk 58560 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_295 : chk 58592 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_296 : chk 58624 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_297 : chk 58656 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_298 : chk 58688 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_299 : chk 58720 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_300 : chk 58752 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_301 : chk 58784 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_302 : chk 58816 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_303 : chk 58848 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_304 : chk 58880 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_305 : chk 58912 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_306 : chk 58944 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_307 : chk 58976 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_308 : chk 59008 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_309 : chk 59040 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_310 : chk 59072 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_311 : chk 59104 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_312 : chk 59136 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_313 : chk 59168 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_314 : chk 59200 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_315 : chk 59232 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_316 : chk 59264 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_317 : chk 59296 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_318 : chk 59328 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_319 : chk 59360 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_320 : chk 59392 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_321 : chk 59424 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_322 : chk 59456 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_323 : chk 59488 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_324 : chk 59520 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_325 : chk 59552 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_326 : chk 59584 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_327 : chk 59616 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_328 : chk 59648 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_329 : chk 59680 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_330 : chk 59712 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_331 : chk 59744 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_332 : chk 59776 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_333 : chk 59808 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_334 : chk 59840 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_335 : chk 59872 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_336 : chk 59904 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_337 : chk 59936 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_338 : chk 59968 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_339 : chk 60000 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_340 : chk 60032 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_341 : chk 60064 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_342 : chk 60096 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_343 : chk 60128 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_344 : chk 60160 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_345 : chk 60192 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_346 : chk 60224 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_347 : chk 60256 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_348 : chk 60288 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_349 : chk 60320 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_350 : chk 60352 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_351 : chk 60384 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_352 : chk 60416 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_353 : chk 60448 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_354 : chk 60480 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_355 : chk 60512 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_356 : chk 60544 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_357 : chk 60576 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_358 : chk 60608 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_359 : chk 60640 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_360 : chk 60672 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_361 : chk 60704 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_362 : chk 60736 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_363 : chk 60768 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_364 : chk 60800 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_365 : chk 60832 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_366 : chk 60864 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_367 : chk 60896 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_368 : chk 60928 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_369 : chk 60960 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_370 : chk 60992 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_371 : chk 61024 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_372 : chk 61056 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_373 : chk 61088 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_374 : chk 61120 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_375 : chk 61152 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_376 : chk 61184 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_377 : chk 61216 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_378 : chk 61248 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_379 : chk 61280 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_380 : chk 61312 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_381 : chk 61344 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_382 : chk 61376 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_383 : chk 61408 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_384 : chk 61440 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_385 : chk 61472 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_386 : chk 61504 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_387 : chk 61536 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_388 : chk 61568 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_389 : chk 61600 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_390 : chk 61632 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_391 : chk 61664 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_392 : chk 61696 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_393 : chk 61728 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_394 : chk 61760 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_395 : chk 61792 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_396 : chk 61824 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_397 : chk 61856 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_398 : chk 61888 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_399 : chk 61920 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_400 : chk 61952 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_401 : chk 61984 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_402 : chk 62016 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_403 : chk 62048 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_404 : chk 62080 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_405 : chk 62112 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_406 : chk 62144 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_407 : chk 62176 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_408 : chk 62208 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_409 : chk 62240 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_410 : chk 62272 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_411 : chk 62304 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_412 : chk 62336 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_413 : chk 62368 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_414 : chk 62400 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_415 : chk 62432 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_416 : chk 62464 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_417 : chk 62496 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_418 : chk 62528 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_419 : chk 62560 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_420 : chk 62592 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_421 : chk 62624 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_422 : chk 62656 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_423 : chk 62688 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_424 : chk 62720 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_425 : chk 62752 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_426 : chk 62784 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_427 : chk 62816 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_428 : chk 62848 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_429 : chk 62880 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_430 : chk 62912 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_431 : chk 62944 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_432 : chk 62976 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_433 : chk 63008 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_434 : chk 63040 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_435 : chk 63072 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_436 : chk 63104 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_437 : chk 63136 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_438 : chk 63168 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_439 : chk 63200 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_440 : chk 63232 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_441 : chk 63264 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_442 : chk 63296 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_443 : chk 63328 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_444 : chk 63360 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_445 : chk 63392 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_446 : chk 63424 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_447 : chk 63456 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_448 : chk 63488 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_449 : chk 63520 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_450 : chk 63552 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_451 : chk 63584 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_452 : chk 63616 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_453 : chk 63648 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_454 : chk 63680 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_455 : chk 63712 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_456 : chk 63744 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_457 : chk 63776 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_458 : chk 63808 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_459 : chk 63840 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_460 : chk 63872 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_461 : chk 63904 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_462 : chk 63936 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_463 : chk 63968 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_464 : chk 64000 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_465 : chk 64032 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_466 : chk 64064 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_467 : chk 64096 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_468 : chk 64128 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_469 : chk 64160 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_470 : chk 64192 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_471 : chk 64224 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_472 : chk 64256 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_473 : chk 64288 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_474 : chk 64320 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_475 : chk 64352 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_476 : chk 64384 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_477 : chk 64416 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_478 : chk 64448 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_479 : chk 64480 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_480 : chk 64512 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_481 : chk 64544 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_482 : chk 64576 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_483 : chk 64608 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_484 : chk 64640 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_485 : chk 64672 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_486 : chk 64704 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_487 : chk 64736 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_488 : chk 64768 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_489 : chk 64800 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_490 : chk 64832 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_491 : chk 64864 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_492 : chk 64896 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_493 : chk 64928 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_494 : chk 64960 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_495 : chk 64992 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_496 : chk 65024 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_497 : chk 65056 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_498 : chk 65088 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_499 : chk 65120 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_500 : chk 65152 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_501 : chk 65184 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_502 : chk 65216 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_503 : chk 65248 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_504 : chk 65280 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_505 : chk 65312 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_506 : chk 65344 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_507 : chk 65376 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_508 : chk 65408 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_509 : chk 65440 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_510 : chk 65472 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private def c_511 : chk 65504 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
private lemma block_0 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 0 + r)) 32 = true := by
  interval_cases r
  · exact c_0
  · exact c_1
  · exact c_2
  · exact c_3
  · exact c_4
  · exact c_5
  · exact c_6
  · exact c_7
  · exact c_8
  · exact c_9
  · exact c_10
  · exact c_11
  · exact c_12
  · exact c_13
  · exact c_14
  · exact c_15
  · exact c_16
  · exact c_17
  · exact c_18
  · exact c_19
  · exact c_20
  · exact c_21
  · exact c_22
  · exact c_23
  · exact c_24
  · exact c_25
  · exact c_26
  · exact c_27
  · exact c_28
  · exact c_29
  · exact c_30
  · exact c_31

set_option maxHeartbeats 0 in
private lemma block_1 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 1 + r)) 32 = true := by
  interval_cases r
  · exact c_32
  · exact c_33
  · exact c_34
  · exact c_35
  · exact c_36
  · exact c_37
  · exact c_38
  · exact c_39
  · exact c_40
  · exact c_41
  · exact c_42
  · exact c_43
  · exact c_44
  · exact c_45
  · exact c_46
  · exact c_47
  · exact c_48
  · exact c_49
  · exact c_50
  · exact c_51
  · exact c_52
  · exact c_53
  · exact c_54
  · exact c_55
  · exact c_56
  · exact c_57
  · exact c_58
  · exact c_59
  · exact c_60
  · exact c_61
  · exact c_62
  · exact c_63

set_option maxHeartbeats 0 in
private lemma block_2 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 2 + r)) 32 = true := by
  interval_cases r
  · exact c_64
  · exact c_65
  · exact c_66
  · exact c_67
  · exact c_68
  · exact c_69
  · exact c_70
  · exact c_71
  · exact c_72
  · exact c_73
  · exact c_74
  · exact c_75
  · exact c_76
  · exact c_77
  · exact c_78
  · exact c_79
  · exact c_80
  · exact c_81
  · exact c_82
  · exact c_83
  · exact c_84
  · exact c_85
  · exact c_86
  · exact c_87
  · exact c_88
  · exact c_89
  · exact c_90
  · exact c_91
  · exact c_92
  · exact c_93
  · exact c_94
  · exact c_95

set_option maxHeartbeats 0 in
private lemma block_3 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 3 + r)) 32 = true := by
  interval_cases r
  · exact c_96
  · exact c_97
  · exact c_98
  · exact c_99
  · exact c_100
  · exact c_101
  · exact c_102
  · exact c_103
  · exact c_104
  · exact c_105
  · exact c_106
  · exact c_107
  · exact c_108
  · exact c_109
  · exact c_110
  · exact c_111
  · exact c_112
  · exact c_113
  · exact c_114
  · exact c_115
  · exact c_116
  · exact c_117
  · exact c_118
  · exact c_119
  · exact c_120
  · exact c_121
  · exact c_122
  · exact c_123
  · exact c_124
  · exact c_125
  · exact c_126
  · exact c_127

set_option maxHeartbeats 0 in
private lemma block_4 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 4 + r)) 32 = true := by
  interval_cases r
  · exact c_128
  · exact c_129
  · exact c_130
  · exact c_131
  · exact c_132
  · exact c_133
  · exact c_134
  · exact c_135
  · exact c_136
  · exact c_137
  · exact c_138
  · exact c_139
  · exact c_140
  · exact c_141
  · exact c_142
  · exact c_143
  · exact c_144
  · exact c_145
  · exact c_146
  · exact c_147
  · exact c_148
  · exact c_149
  · exact c_150
  · exact c_151
  · exact c_152
  · exact c_153
  · exact c_154
  · exact c_155
  · exact c_156
  · exact c_157
  · exact c_158
  · exact c_159

set_option maxHeartbeats 0 in
private lemma block_5 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 5 + r)) 32 = true := by
  interval_cases r
  · exact c_160
  · exact c_161
  · exact c_162
  · exact c_163
  · exact c_164
  · exact c_165
  · exact c_166
  · exact c_167
  · exact c_168
  · exact c_169
  · exact c_170
  · exact c_171
  · exact c_172
  · exact c_173
  · exact c_174
  · exact c_175
  · exact c_176
  · exact c_177
  · exact c_178
  · exact c_179
  · exact c_180
  · exact c_181
  · exact c_182
  · exact c_183
  · exact c_184
  · exact c_185
  · exact c_186
  · exact c_187
  · exact c_188
  · exact c_189
  · exact c_190
  · exact c_191

set_option maxHeartbeats 0 in
private lemma block_6 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 6 + r)) 32 = true := by
  interval_cases r
  · exact c_192
  · exact c_193
  · exact c_194
  · exact c_195
  · exact c_196
  · exact c_197
  · exact c_198
  · exact c_199
  · exact c_200
  · exact c_201
  · exact c_202
  · exact c_203
  · exact c_204
  · exact c_205
  · exact c_206
  · exact c_207
  · exact c_208
  · exact c_209
  · exact c_210
  · exact c_211
  · exact c_212
  · exact c_213
  · exact c_214
  · exact c_215
  · exact c_216
  · exact c_217
  · exact c_218
  · exact c_219
  · exact c_220
  · exact c_221
  · exact c_222
  · exact c_223

set_option maxHeartbeats 0 in
private lemma block_7 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 7 + r)) 32 = true := by
  interval_cases r
  · exact c_224
  · exact c_225
  · exact c_226
  · exact c_227
  · exact c_228
  · exact c_229
  · exact c_230
  · exact c_231
  · exact c_232
  · exact c_233
  · exact c_234
  · exact c_235
  · exact c_236
  · exact c_237
  · exact c_238
  · exact c_239
  · exact c_240
  · exact c_241
  · exact c_242
  · exact c_243
  · exact c_244
  · exact c_245
  · exact c_246
  · exact c_247
  · exact c_248
  · exact c_249
  · exact c_250
  · exact c_251
  · exact c_252
  · exact c_253
  · exact c_254
  · exact c_255

set_option maxHeartbeats 0 in
private lemma block_8 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 8 + r)) 32 = true := by
  interval_cases r
  · exact c_256
  · exact c_257
  · exact c_258
  · exact c_259
  · exact c_260
  · exact c_261
  · exact c_262
  · exact c_263
  · exact c_264
  · exact c_265
  · exact c_266
  · exact c_267
  · exact c_268
  · exact c_269
  · exact c_270
  · exact c_271
  · exact c_272
  · exact c_273
  · exact c_274
  · exact c_275
  · exact c_276
  · exact c_277
  · exact c_278
  · exact c_279
  · exact c_280
  · exact c_281
  · exact c_282
  · exact c_283
  · exact c_284
  · exact c_285
  · exact c_286
  · exact c_287

set_option maxHeartbeats 0 in
private lemma block_9 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 9 + r)) 32 = true := by
  interval_cases r
  · exact c_288
  · exact c_289
  · exact c_290
  · exact c_291
  · exact c_292
  · exact c_293
  · exact c_294
  · exact c_295
  · exact c_296
  · exact c_297
  · exact c_298
  · exact c_299
  · exact c_300
  · exact c_301
  · exact c_302
  · exact c_303
  · exact c_304
  · exact c_305
  · exact c_306
  · exact c_307
  · exact c_308
  · exact c_309
  · exact c_310
  · exact c_311
  · exact c_312
  · exact c_313
  · exact c_314
  · exact c_315
  · exact c_316
  · exact c_317
  · exact c_318
  · exact c_319

set_option maxHeartbeats 0 in
private lemma block_10 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 10 + r)) 32 = true := by
  interval_cases r
  · exact c_320
  · exact c_321
  · exact c_322
  · exact c_323
  · exact c_324
  · exact c_325
  · exact c_326
  · exact c_327
  · exact c_328
  · exact c_329
  · exact c_330
  · exact c_331
  · exact c_332
  · exact c_333
  · exact c_334
  · exact c_335
  · exact c_336
  · exact c_337
  · exact c_338
  · exact c_339
  · exact c_340
  · exact c_341
  · exact c_342
  · exact c_343
  · exact c_344
  · exact c_345
  · exact c_346
  · exact c_347
  · exact c_348
  · exact c_349
  · exact c_350
  · exact c_351

set_option maxHeartbeats 0 in
private lemma block_11 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 11 + r)) 32 = true := by
  interval_cases r
  · exact c_352
  · exact c_353
  · exact c_354
  · exact c_355
  · exact c_356
  · exact c_357
  · exact c_358
  · exact c_359
  · exact c_360
  · exact c_361
  · exact c_362
  · exact c_363
  · exact c_364
  · exact c_365
  · exact c_366
  · exact c_367
  · exact c_368
  · exact c_369
  · exact c_370
  · exact c_371
  · exact c_372
  · exact c_373
  · exact c_374
  · exact c_375
  · exact c_376
  · exact c_377
  · exact c_378
  · exact c_379
  · exact c_380
  · exact c_381
  · exact c_382
  · exact c_383

set_option maxHeartbeats 0 in
private lemma block_12 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 12 + r)) 32 = true := by
  interval_cases r
  · exact c_384
  · exact c_385
  · exact c_386
  · exact c_387
  · exact c_388
  · exact c_389
  · exact c_390
  · exact c_391
  · exact c_392
  · exact c_393
  · exact c_394
  · exact c_395
  · exact c_396
  · exact c_397
  · exact c_398
  · exact c_399
  · exact c_400
  · exact c_401
  · exact c_402
  · exact c_403
  · exact c_404
  · exact c_405
  · exact c_406
  · exact c_407
  · exact c_408
  · exact c_409
  · exact c_410
  · exact c_411
  · exact c_412
  · exact c_413
  · exact c_414
  · exact c_415

set_option maxHeartbeats 0 in
private lemma block_13 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 13 + r)) 32 = true := by
  interval_cases r
  · exact c_416
  · exact c_417
  · exact c_418
  · exact c_419
  · exact c_420
  · exact c_421
  · exact c_422
  · exact c_423
  · exact c_424
  · exact c_425
  · exact c_426
  · exact c_427
  · exact c_428
  · exact c_429
  · exact c_430
  · exact c_431
  · exact c_432
  · exact c_433
  · exact c_434
  · exact c_435
  · exact c_436
  · exact c_437
  · exact c_438
  · exact c_439
  · exact c_440
  · exact c_441
  · exact c_442
  · exact c_443
  · exact c_444
  · exact c_445
  · exact c_446
  · exact c_447

set_option maxHeartbeats 0 in
private lemma block_14 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 14 + r)) 32 = true := by
  interval_cases r
  · exact c_448
  · exact c_449
  · exact c_450
  · exact c_451
  · exact c_452
  · exact c_453
  · exact c_454
  · exact c_455
  · exact c_456
  · exact c_457
  · exact c_458
  · exact c_459
  · exact c_460
  · exact c_461
  · exact c_462
  · exact c_463
  · exact c_464
  · exact c_465
  · exact c_466
  · exact c_467
  · exact c_468
  · exact c_469
  · exact c_470
  · exact c_471
  · exact c_472
  · exact c_473
  · exact c_474
  · exact c_475
  · exact c_476
  · exact c_477
  · exact c_478
  · exact c_479

set_option maxHeartbeats 0 in
private lemma block_15 (r : ℕ) (hr : r < 32) :
    chk (49152 + 32 * (32 * 15 + r)) 32 = true := by
  interval_cases r
  · exact c_480
  · exact c_481
  · exact c_482
  · exact c_483
  · exact c_484
  · exact c_485
  · exact c_486
  · exact c_487
  · exact c_488
  · exact c_489
  · exact c_490
  · exact c_491
  · exact c_492
  · exact c_493
  · exact c_494
  · exact c_495
  · exact c_496
  · exact c_497
  · exact c_498
  · exact c_499
  · exact c_500
  · exact c_501
  · exact c_502
  · exact c_503
  · exact c_504
  · exact c_505
  · exact c_506
  · exact c_507
  · exact c_508
  · exact c_509
  · exact c_510
  · exact c_511

private lemma all_windows (t : ℕ) (hlo : 49152 ≤ t) (hhi : t < 65536) :
    kill (6561 * ternR 16 t) sieve (windowMask t) = true := by
  obtain ⟨c, hc⟩ : ∃ c, c = (t - 49152) / 32 := ⟨_, rfl⟩
  have hc' : c < 512 := by omega
  have ht : t = (49152 + 32 * c) + (t - 49152) % 32 := by omega
  have hr : (t - 49152) % 32 < 32 := by omega
  rw [ht]
  refine chk_sound (49152 + 32 * c) 32 ?_ _ hr
  clear ht hr hc
  generalize hq : c / 32 = q
  generalize hr : c % 32 = r
  have hql : q < 16 := by omega
  have hrl : r < 32 := by omega
  have hc_eq : c = 32 * q + r := by omega
  rw [hc_eq]
  clear hc_eq hc' hq hr
  interval_cases q
  · exact block_0 r hrl
  · exact block_1 r hrl
  · exact block_2 r hrl
  · exact block_3 r hrl
  · exact block_4 r hrl
  · exact block_5 r hrl
  · exact block_6 r hrl
  · exact block_7 r hrl
  · exact block_8 r hrl
  · exact block_9 r hrl
  · exact block_10 r hrl
  · exact block_11 r hrl
  · exact block_12 r hrl
  · exact block_13 r hrl
  · exact block_14 r hrl
  · exact block_15 r hrl

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro n hlo hhi h2 hmb
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact absurd hlo (by norm_num)
  set L := Nat.digits 3 n with hL
  have hl2 : ∀ l ∈ L, l < 2 := by
    intro l hl
    have h3 : l < 3 := Nat.digits_lt_base (by norm_num) hl
    have hne : l ≠ 2 := by
      rintro rfl
      exact h2 hl
    omega
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := fun h => Nat.getLast_digit_ne_zero 3 hn0
  have hdig : Nat.digits 2 (Nat.ofDigits 2 L) = L := Nat.digits_ofDigits 2 (by norm_num) L hl2 hlast
  have hlen : L.length ≤ 24 := (Nat.digits_length_le_iff (by norm_num) n).mpr hhi
  have hlen' : ¬ L.length ≤ 23 := by
    intro h
    have := (Nat.digits_length_le_iff (by norm_num) n).mp h
    omega
  have hmlt : Nat.ofDigits 2 L < 2 ^ 24 := by
    have h1 := Nat.ofDigits_lt_base_pow_length (b := 2) (by norm_num) hl2
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hlen'
    simp at hlen'
  have hM0 : Nat.ofDigits 2 L ≠ 0 := by
    intro h
    rw [h] at hdig
    simp at hdig
    exact hLne hdig
  have hmge : 2 ^ 23 ≤ Nat.ofDigits 2 L := by
    have hb := Nat.base_pow_length_digits_le 2 (Nat.ofDigits 2 L) (by norm_num) hM0
    rw [hdig] at hb
    have hp : 2 ^ 24 ≤ 2 ^ L.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hp
    omega
  have hn_eq : ternR 24 (Nat.ofDigits 2 L) = n := by
    rw [ternR_spec 24 _ hmlt, hdig, hL, Nat.ofDigits_digits]
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.ofDigits 2 L := ⟨_, rfl⟩
  rw [← hm] at hn_eq hmge hmlt hmb

  by_cases hexc : m = 14519566
  · rw [show n = 130618343217 from hn_eq.symm.trans (by rw [hexc]; decide +kernel)]
    have hp : Nat.Prime 139 := by decide +kernel
    exact ⟨139, hp, by norm_num, not_sq_of_eu hp (by norm_num) (by norm_num) exceptional_eu⟩
  · have hk := all_windows (m / 256) (by omega) (by omega)
    have hdec : 6561 * ternR 16 (m / 256) + ternR 8 m = n := by
      rw [← hn_eq]
      exact (ternR_add 8 16 m).symm
    have hbig : ∀ pk ∈ sieve, 2 ≤ pk.1 ∧ pk.1 ≤ 113 ∧ 6561 * ternR 16 (m / 256) + 1 < pk.1 ^ 17 := by
      intro pk hpk
      obtain ⟨_, h5, h113, _⟩ := sieve_spec pk hpk
      refine ⟨by omega, h113, ?_⟩
      have h1 : (5 : ℕ) ^ 17 ≤ pk.1 ^ 17 := Nat.pow_le_pow_left h5 17
      have h3 : (3 : ℕ) ^ 24 + 1 < 5 ^ 17 := by norm_num
      omega
    obtain ⟨pk, hpk, he⟩ := kill_sound _ (ternR 8 m) sieve hbig (windowMask _) hk (window_mask_mem m hexc)
    obtain ⟨hp, h5, h113, hodd⟩ := sieve_spec pk hpk
    rw [hdec] at he
    exact ⟨pk.1, hp, by omega, not_sq_of_eu hp h5 hodd he⟩
