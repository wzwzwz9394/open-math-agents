import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel check of `H2`: every `3 ^ 20 ≤ n < 3 ^ 21` with `n % 9 = 1` and no ternary digit `2` fails
the local Lucas square test at one of 28 primes `5 ≤ p ≤ 113`. The 2 ^ 18 indices are
enumerated by binary masks `m` with `2 ^ 20 ≤ m < 2 ^ 21` and `m % 4 = 1`, read in base `3`;
Euler's criterion certifies the non-residue. The recurrence, `fastT` and the checker are adapted
from the steps `mo-491563.R1.H1.R1.H1.R1.H2`, `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3` and
`mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2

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

def PL : ℕ := 89337393184448750630653672961574046264541998402966758015877

def tb (d : ℕ) : ℕ := (TB >>> (192 * d)) &&& (2 ^ 192 - 1)

def pr (i : ℕ) : ℕ := (PL >>> (7 * i)) &&& 127

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def failsAt (n p : ℕ) : Bool :=
  Nat.ble p n && Nat.beq ((dpR p 17 n 1) ^ (p / 2) % p) (p - 1)

def hasWk (n k : ℕ) : Bool := Nat.rec false (fun i acc => acc || failsAt n (pr i)) k

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

def okM (n : ℕ) : Bool := hasWk n 28

def chk (lo len : ℕ) : Bool := Nat.rec true (fun i acc => okM (ternR 21 (lo + 4 * i)) && acc) len

private lemma tb_all : (List.range 114).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 114) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

def witnessPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private lemma witnessPrimes_spec :
    ∀ p ∈ witnessPrimes, p.Prime ∧ 5 ≤ p ∧ p ≤ 113 ∧ p % 2 = 1 := by
  decide +kernel

private lemma pr_mem : ∀ i, i < 28 → pr i ∈ witnessPrimes := by
  decide +kernel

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

private lemma not_sq_of_euler {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (heul : (a ^ (p / 2)) % p = p - 1) :
    ∀ x : ZMod p, x ^ 2 ≠ (a : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2div : 2 * (p / 2) = p - 1 := by omega
  intro x hx
  have hcast : ((a ^ (p / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by rw [heul, Nat.mod_eq_of_lt (by omega)])
  have hpow : ((a ^ (p / 2) : ℕ) : ZMod p) = x ^ (p - 1) := by
    push_cast
    rw [← hx, ← pow_mul, h2div]
  rw [hpow] at hcast
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega)] at hcast
    have h0 : (0 : ℕ) % p = (p - 1) % p :=
      (ZMod.natCast_eq_natCast_iff' 0 (p - 1) p).mp (by simpa using hcast)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · rw [ZMod.pow_card_sub_one_eq_one hx0] at hcast
    have h1 : (1 : ℕ) % p = (p - 1) % p :=
      (ZMod.natCast_eq_natCast_iff' 1 (p - 1) p).mp (by simpa using hcast)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega


lemma failsAt_sound {n p : ℕ} (hp : p ∈ witnessPrimes) (hn : n < 3 ^ 21)
    (hf : failsAt n p = true) :
    p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) := by
  obtain ⟨hp_prime, hp5, hp83, hp_odd⟩ := witnessPrimes_spec p hp
  simp only [failsAt, Bool.and_eq_true] at hf
  obtain ⟨hpn, heul⟩ := hf
  have hpn' : p ≤ n := Nat.le_of_ble_eq_true hpn
  have heul' : (dpR p 17 n 1) ^ (p / 2) % p = p - 1 := Nat.eq_of_beq_eq_true heul
  have hn_pow : n < p ^ 17 := by
    have h1 : (5 : ℕ) ^ 17 ≤ p ^ 17 := Nat.pow_le_pow_left hp5 17
    have h2 : (3 : ℕ) ^ 21 < 5 ^ 17 := by norm_num
    omega
  have hdp := dpR_mod p (by omega) hp83 17 n 1 hn_pow
  rw [one_mul] at hdp
  have hcast : ((dpR p 17 n 1 : ℕ) : ZMod p) =
      ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hdp
  refine ⟨hp_prime, hpn', ?_⟩
  rw [← hcast]
  exact not_sq_of_euler hp_prime hp5 hp_odd heul'

lemma hasWk_sound (n : ℕ) (k : ℕ) (hk : k ≤ 28) (h : hasWk n k = true) :
    ∃ i, i < k ∧ failsAt n (pr i) = true := by
  induction k with
  | zero => exact absurd h (by simp [hasWk])
  | succ k ih =>
    have h' : (hasWk n k || failsAt n (pr k)) = true := h
    rcases Bool.or_eq_true_iff.mp h' with h1 | h1
    · obtain ⟨i, hi, hf⟩ := ih (by omega) h1
      exact ⟨i, by omega, hf⟩
    · exact ⟨k, by omega, h1⟩

lemma chk_sound (lo len : ℕ) (h : chk lo len = true) :
    ∀ i, i < len → okM (ternR 21 (lo + 4 * i)) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (okM (ternR 21 (lo + 4 * len)) && chk lo len) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · subst hi
      exact h'.1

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

set_option maxHeartbeats 0 in
private def c1_256 : {_u : Unit // chk 1048577 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_257 : {_u : Unit // chk 1052673 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_258 : {_u : Unit // chk 1056769 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_259 : {_u : Unit // chk 1060865 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_260 : {_u : Unit // chk 1064961 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_261 : {_u : Unit // chk 1069057 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_262 : {_u : Unit // chk 1073153 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_263 : {_u : Unit // chk 1077249 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_264 : {_u : Unit // chk 1081345 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_265 : {_u : Unit // chk 1085441 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_266 : {_u : Unit // chk 1089537 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_267 : {_u : Unit // chk 1093633 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_268 : {_u : Unit // chk 1097729 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_269 : {_u : Unit // chk 1101825 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_270 : {_u : Unit // chk 1105921 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_271 : {_u : Unit // chk 1110017 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_272 : {_u : Unit // chk 1114113 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_273 : {_u : Unit // chk 1118209 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_274 : {_u : Unit // chk 1122305 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_275 : {_u : Unit // chk 1126401 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_276 : {_u : Unit // chk 1130497 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_277 : {_u : Unit // chk 1134593 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_278 : {_u : Unit // chk 1138689 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_279 : {_u : Unit // chk 1142785 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_280 : {_u : Unit // chk 1146881 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_281 : {_u : Unit // chk 1150977 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_282 : {_u : Unit // chk 1155073 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_283 : {_u : Unit // chk 1159169 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_284 : {_u : Unit // chk 1163265 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_285 : {_u : Unit // chk 1167361 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_286 : {_u : Unit // chk 1171457 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_287 : {_u : Unit // chk 1175553 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_288 : {_u : Unit // chk 1179649 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_289 : {_u : Unit // chk 1183745 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_290 : {_u : Unit // chk 1187841 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_291 : {_u : Unit // chk 1191937 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_292 : {_u : Unit // chk 1196033 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_293 : {_u : Unit // chk 1200129 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_294 : {_u : Unit // chk 1204225 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_295 : {_u : Unit // chk 1208321 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_296 : {_u : Unit // chk 1212417 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_297 : {_u : Unit // chk 1216513 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_298 : {_u : Unit // chk 1220609 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_299 : {_u : Unit // chk 1224705 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_300 : {_u : Unit // chk 1228801 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_301 : {_u : Unit // chk 1232897 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_302 : {_u : Unit // chk 1236993 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_303 : {_u : Unit // chk 1241089 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_304 : {_u : Unit // chk 1245185 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_305 : {_u : Unit // chk 1249281 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_306 : {_u : Unit // chk 1253377 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_307 : {_u : Unit // chk 1257473 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_308 : {_u : Unit // chk 1261569 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_309 : {_u : Unit // chk 1265665 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_310 : {_u : Unit // chk 1269761 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_311 : {_u : Unit // chk 1273857 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_312 : {_u : Unit // chk 1277953 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_313 : {_u : Unit // chk 1282049 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_314 : {_u : Unit // chk 1286145 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_315 : {_u : Unit // chk 1290241 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_316 : {_u : Unit // chk 1294337 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_317 : {_u : Unit // chk 1298433 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_318 : {_u : Unit // chk 1302529 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_319 : {_u : Unit // chk 1306625 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_320 : {_u : Unit // chk 1310721 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_321 : {_u : Unit // chk 1314817 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_322 : {_u : Unit // chk 1318913 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_323 : {_u : Unit // chk 1323009 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_324 : {_u : Unit // chk 1327105 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_325 : {_u : Unit // chk 1331201 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_326 : {_u : Unit // chk 1335297 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_327 : {_u : Unit // chk 1339393 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_328 : {_u : Unit // chk 1343489 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_329 : {_u : Unit // chk 1347585 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_330 : {_u : Unit // chk 1351681 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_331 : {_u : Unit // chk 1355777 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_332 : {_u : Unit // chk 1359873 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_333 : {_u : Unit // chk 1363969 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_334 : {_u : Unit // chk 1368065 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_335 : {_u : Unit // chk 1372161 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_336 : {_u : Unit // chk 1376257 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_337 : {_u : Unit // chk 1380353 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_338 : {_u : Unit // chk 1384449 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_339 : {_u : Unit // chk 1388545 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_340 : {_u : Unit // chk 1392641 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_341 : {_u : Unit // chk 1396737 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_342 : {_u : Unit // chk 1400833 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_343 : {_u : Unit // chk 1404929 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_344 : {_u : Unit // chk 1409025 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_345 : {_u : Unit // chk 1413121 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_346 : {_u : Unit // chk 1417217 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_347 : {_u : Unit // chk 1421313 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_348 : {_u : Unit // chk 1425409 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_349 : {_u : Unit // chk 1429505 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_350 : {_u : Unit // chk 1433601 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_351 : {_u : Unit // chk 1437697 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_352 : {_u : Unit // chk 1441793 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_353 : {_u : Unit // chk 1445889 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_354 : {_u : Unit // chk 1449985 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_355 : {_u : Unit // chk 1454081 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_356 : {_u : Unit // chk 1458177 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_357 : {_u : Unit // chk 1462273 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_358 : {_u : Unit // chk 1466369 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_359 : {_u : Unit // chk 1470465 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_360 : {_u : Unit // chk 1474561 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_361 : {_u : Unit // chk 1478657 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_362 : {_u : Unit // chk 1482753 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_363 : {_u : Unit // chk 1486849 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_364 : {_u : Unit // chk 1490945 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_365 : {_u : Unit // chk 1495041 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_366 : {_u : Unit // chk 1499137 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_367 : {_u : Unit // chk 1503233 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_368 : {_u : Unit // chk 1507329 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_369 : {_u : Unit // chk 1511425 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_370 : {_u : Unit // chk 1515521 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_371 : {_u : Unit // chk 1519617 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_372 : {_u : Unit // chk 1523713 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_373 : {_u : Unit // chk 1527809 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_374 : {_u : Unit // chk 1531905 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_375 : {_u : Unit // chk 1536001 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_376 : {_u : Unit // chk 1540097 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_377 : {_u : Unit // chk 1544193 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_378 : {_u : Unit // chk 1548289 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_379 : {_u : Unit // chk 1552385 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_380 : {_u : Unit // chk 1556481 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_381 : {_u : Unit // chk 1560577 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_382 : {_u : Unit // chk 1564673 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_383 : {_u : Unit // chk 1568769 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_384 : {_u : Unit // chk 1572865 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_385 : {_u : Unit // chk 1576961 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_386 : {_u : Unit // chk 1581057 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_387 : {_u : Unit // chk 1585153 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_388 : {_u : Unit // chk 1589249 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_389 : {_u : Unit // chk 1593345 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_390 : {_u : Unit // chk 1597441 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_391 : {_u : Unit // chk 1601537 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_392 : {_u : Unit // chk 1605633 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_393 : {_u : Unit // chk 1609729 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_394 : {_u : Unit // chk 1613825 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_395 : {_u : Unit // chk 1617921 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_396 : {_u : Unit // chk 1622017 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_397 : {_u : Unit // chk 1626113 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_398 : {_u : Unit // chk 1630209 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_399 : {_u : Unit // chk 1634305 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_400 : {_u : Unit // chk 1638401 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_401 : {_u : Unit // chk 1642497 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_402 : {_u : Unit // chk 1646593 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_403 : {_u : Unit // chk 1650689 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_404 : {_u : Unit // chk 1654785 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_405 : {_u : Unit // chk 1658881 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_406 : {_u : Unit // chk 1662977 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_407 : {_u : Unit // chk 1667073 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_408 : {_u : Unit // chk 1671169 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_409 : {_u : Unit // chk 1675265 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_410 : {_u : Unit // chk 1679361 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_411 : {_u : Unit // chk 1683457 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_412 : {_u : Unit // chk 1687553 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_413 : {_u : Unit // chk 1691649 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_414 : {_u : Unit // chk 1695745 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_415 : {_u : Unit // chk 1699841 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_416 : {_u : Unit // chk 1703937 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_417 : {_u : Unit // chk 1708033 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_418 : {_u : Unit // chk 1712129 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_419 : {_u : Unit // chk 1716225 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_420 : {_u : Unit // chk 1720321 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_421 : {_u : Unit // chk 1724417 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_422 : {_u : Unit // chk 1728513 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_423 : {_u : Unit // chk 1732609 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_424 : {_u : Unit // chk 1736705 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_425 : {_u : Unit // chk 1740801 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_426 : {_u : Unit // chk 1744897 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_427 : {_u : Unit // chk 1748993 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_428 : {_u : Unit // chk 1753089 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_429 : {_u : Unit // chk 1757185 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_430 : {_u : Unit // chk 1761281 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_431 : {_u : Unit // chk 1765377 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_432 : {_u : Unit // chk 1769473 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_433 : {_u : Unit // chk 1773569 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_434 : {_u : Unit // chk 1777665 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_435 : {_u : Unit // chk 1781761 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_436 : {_u : Unit // chk 1785857 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_437 : {_u : Unit // chk 1789953 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_438 : {_u : Unit // chk 1794049 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_439 : {_u : Unit // chk 1798145 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_440 : {_u : Unit // chk 1802241 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_441 : {_u : Unit // chk 1806337 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_442 : {_u : Unit // chk 1810433 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_443 : {_u : Unit // chk 1814529 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_444 : {_u : Unit // chk 1818625 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_445 : {_u : Unit // chk 1822721 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_446 : {_u : Unit // chk 1826817 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_447 : {_u : Unit // chk 1830913 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_448 : {_u : Unit // chk 1835009 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_449 : {_u : Unit // chk 1839105 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_450 : {_u : Unit // chk 1843201 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_451 : {_u : Unit // chk 1847297 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_452 : {_u : Unit // chk 1851393 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_453 : {_u : Unit // chk 1855489 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_454 : {_u : Unit // chk 1859585 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_455 : {_u : Unit // chk 1863681 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_456 : {_u : Unit // chk 1867777 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_457 : {_u : Unit // chk 1871873 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_458 : {_u : Unit // chk 1875969 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_459 : {_u : Unit // chk 1880065 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_460 : {_u : Unit // chk 1884161 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_461 : {_u : Unit // chk 1888257 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_462 : {_u : Unit // chk 1892353 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_463 : {_u : Unit // chk 1896449 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_464 : {_u : Unit // chk 1900545 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_465 : {_u : Unit // chk 1904641 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_466 : {_u : Unit // chk 1908737 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_467 : {_u : Unit // chk 1912833 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_468 : {_u : Unit // chk 1916929 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_469 : {_u : Unit // chk 1921025 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_470 : {_u : Unit // chk 1925121 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_471 : {_u : Unit // chk 1929217 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_472 : {_u : Unit // chk 1933313 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_473 : {_u : Unit // chk 1937409 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_474 : {_u : Unit // chk 1941505 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_475 : {_u : Unit // chk 1945601 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_476 : {_u : Unit // chk 1949697 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_477 : {_u : Unit // chk 1953793 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_478 : {_u : Unit // chk 1957889 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_479 : {_u : Unit // chk 1961985 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_480 : {_u : Unit // chk 1966081 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_481 : {_u : Unit // chk 1970177 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_482 : {_u : Unit // chk 1974273 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_483 : {_u : Unit // chk 1978369 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_484 : {_u : Unit // chk 1982465 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_485 : {_u : Unit // chk 1986561 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_486 : {_u : Unit // chk 1990657 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_487 : {_u : Unit // chk 1994753 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_488 : {_u : Unit // chk 1998849 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_489 : {_u : Unit // chk 2002945 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_490 : {_u : Unit // chk 2007041 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_491 : {_u : Unit // chk 2011137 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_492 : {_u : Unit // chk 2015233 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_493 : {_u : Unit // chk 2019329 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_494 : {_u : Unit // chk 2023425 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_495 : {_u : Unit // chk 2027521 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_496 : {_u : Unit // chk 2031617 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_497 : {_u : Unit // chk 2035713 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_498 : {_u : Unit // chk 2039809 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_499 : {_u : Unit // chk 2043905 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_500 : {_u : Unit // chk 2048001 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_501 : {_u : Unit // chk 2052097 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_502 : {_u : Unit // chk 2056193 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_503 : {_u : Unit // chk 2060289 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_504 : {_u : Unit // chk 2064385 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_505 : {_u : Unit // chk 2068481 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_506 : {_u : Unit // chk 2072577 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_507 : {_u : Unit // chk 2076673 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_508 : {_u : Unit // chk 2080769 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_509 : {_u : Unit // chk 2084865 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_510 : {_u : Unit // chk 2088961 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c1_511 : {_u : Unit // chk 2093057 1024 = true} := ⟨(), by decide +kernel⟩

lemma all_masks_1 (m : ℕ) (hlo : 2 ^ 20 ≤ m) (hm : m < 2 ^ 21) (hr : m % 4 = 1) :
    okM (ternR 21 m) = true := by
  have hj : m / 4096 < 512 := by
    have : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    omega
  have hj' : 256 ≤ m / 4096 := by
    have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  have hm' : m = (4096 * (m / 4096) + 1) + 4 * (m % 4096 / 4) := by omega
  have hi : m % 4096 / 4 < 1024 := by omega
  rw [hm']
  refine chk_sound (4096 * (m / 4096) + 1) 1024 ?_ (m % 4096 / 4) hi
  generalize m / 4096 = j at hj hj'
  interval_cases j
  · exact c1_256.2
  · exact c1_257.2
  · exact c1_258.2
  · exact c1_259.2
  · exact c1_260.2
  · exact c1_261.2
  · exact c1_262.2
  · exact c1_263.2
  · exact c1_264.2
  · exact c1_265.2
  · exact c1_266.2
  · exact c1_267.2
  · exact c1_268.2
  · exact c1_269.2
  · exact c1_270.2
  · exact c1_271.2
  · exact c1_272.2
  · exact c1_273.2
  · exact c1_274.2
  · exact c1_275.2
  · exact c1_276.2
  · exact c1_277.2
  · exact c1_278.2
  · exact c1_279.2
  · exact c1_280.2
  · exact c1_281.2
  · exact c1_282.2
  · exact c1_283.2
  · exact c1_284.2
  · exact c1_285.2
  · exact c1_286.2
  · exact c1_287.2
  · exact c1_288.2
  · exact c1_289.2
  · exact c1_290.2
  · exact c1_291.2
  · exact c1_292.2
  · exact c1_293.2
  · exact c1_294.2
  · exact c1_295.2
  · exact c1_296.2
  · exact c1_297.2
  · exact c1_298.2
  · exact c1_299.2
  · exact c1_300.2
  · exact c1_301.2
  · exact c1_302.2
  · exact c1_303.2
  · exact c1_304.2
  · exact c1_305.2
  · exact c1_306.2
  · exact c1_307.2
  · exact c1_308.2
  · exact c1_309.2
  · exact c1_310.2
  · exact c1_311.2
  · exact c1_312.2
  · exact c1_313.2
  · exact c1_314.2
  · exact c1_315.2
  · exact c1_316.2
  · exact c1_317.2
  · exact c1_318.2
  · exact c1_319.2
  · exact c1_320.2
  · exact c1_321.2
  · exact c1_322.2
  · exact c1_323.2
  · exact c1_324.2
  · exact c1_325.2
  · exact c1_326.2
  · exact c1_327.2
  · exact c1_328.2
  · exact c1_329.2
  · exact c1_330.2
  · exact c1_331.2
  · exact c1_332.2
  · exact c1_333.2
  · exact c1_334.2
  · exact c1_335.2
  · exact c1_336.2
  · exact c1_337.2
  · exact c1_338.2
  · exact c1_339.2
  · exact c1_340.2
  · exact c1_341.2
  · exact c1_342.2
  · exact c1_343.2
  · exact c1_344.2
  · exact c1_345.2
  · exact c1_346.2
  · exact c1_347.2
  · exact c1_348.2
  · exact c1_349.2
  · exact c1_350.2
  · exact c1_351.2
  · exact c1_352.2
  · exact c1_353.2
  · exact c1_354.2
  · exact c1_355.2
  · exact c1_356.2
  · exact c1_357.2
  · exact c1_358.2
  · exact c1_359.2
  · exact c1_360.2
  · exact c1_361.2
  · exact c1_362.2
  · exact c1_363.2
  · exact c1_364.2
  · exact c1_365.2
  · exact c1_366.2
  · exact c1_367.2
  · exact c1_368.2
  · exact c1_369.2
  · exact c1_370.2
  · exact c1_371.2
  · exact c1_372.2
  · exact c1_373.2
  · exact c1_374.2
  · exact c1_375.2
  · exact c1_376.2
  · exact c1_377.2
  · exact c1_378.2
  · exact c1_379.2
  · exact c1_380.2
  · exact c1_381.2
  · exact c1_382.2
  · exact c1_383.2
  · exact c1_384.2
  · exact c1_385.2
  · exact c1_386.2
  · exact c1_387.2
  · exact c1_388.2
  · exact c1_389.2
  · exact c1_390.2
  · exact c1_391.2
  · exact c1_392.2
  · exact c1_393.2
  · exact c1_394.2
  · exact c1_395.2
  · exact c1_396.2
  · exact c1_397.2
  · exact c1_398.2
  · exact c1_399.2
  · exact c1_400.2
  · exact c1_401.2
  · exact c1_402.2
  · exact c1_403.2
  · exact c1_404.2
  · exact c1_405.2
  · exact c1_406.2
  · exact c1_407.2
  · exact c1_408.2
  · exact c1_409.2
  · exact c1_410.2
  · exact c1_411.2
  · exact c1_412.2
  · exact c1_413.2
  · exact c1_414.2
  · exact c1_415.2
  · exact c1_416.2
  · exact c1_417.2
  · exact c1_418.2
  · exact c1_419.2
  · exact c1_420.2
  · exact c1_421.2
  · exact c1_422.2
  · exact c1_423.2
  · exact c1_424.2
  · exact c1_425.2
  · exact c1_426.2
  · exact c1_427.2
  · exact c1_428.2
  · exact c1_429.2
  · exact c1_430.2
  · exact c1_431.2
  · exact c1_432.2
  · exact c1_433.2
  · exact c1_434.2
  · exact c1_435.2
  · exact c1_436.2
  · exact c1_437.2
  · exact c1_438.2
  · exact c1_439.2
  · exact c1_440.2
  · exact c1_441.2
  · exact c1_442.2
  · exact c1_443.2
  · exact c1_444.2
  · exact c1_445.2
  · exact c1_446.2
  · exact c1_447.2
  · exact c1_448.2
  · exact c1_449.2
  · exact c1_450.2
  · exact c1_451.2
  · exact c1_452.2
  · exact c1_453.2
  · exact c1_454.2
  · exact c1_455.2
  · exact c1_456.2
  · exact c1_457.2
  · exact c1_458.2
  · exact c1_459.2
  · exact c1_460.2
  · exact c1_461.2
  · exact c1_462.2
  · exact c1_463.2
  · exact c1_464.2
  · exact c1_465.2
  · exact c1_466.2
  · exact c1_467.2
  · exact c1_468.2
  · exact c1_469.2
  · exact c1_470.2
  · exact c1_471.2
  · exact c1_472.2
  · exact c1_473.2
  · exact c1_474.2
  · exact c1_475.2
  · exact c1_476.2
  · exact c1_477.2
  · exact c1_478.2
  · exact c1_479.2
  · exact c1_480.2
  · exact c1_481.2
  · exact c1_482.2
  · exact c1_483.2
  · exact c1_484.2
  · exact c1_485.2
  · exact c1_486.2
  · exact c1_487.2
  · exact c1_488.2
  · exact c1_489.2
  · exact c1_490.2
  · exact c1_491.2
  · exact c1_492.2
  · exact c1_493.2
  · exact c1_494.2
  · exact c1_495.2
  · exact c1_496.2
  · exact c1_497.2
  · exact c1_498.2
  · exact c1_499.2
  · exact c1_500.2
  · exact c1_501.2
  · exact c1_502.2
  · exact c1_503.2
  · exact c1_504.2
  · exact c1_505.2
  · exact c1_506.2
  · exact c1_507.2
  · exact c1_508.2
  · exact c1_509.2
  · exact c1_510.2
  · exact c1_511.2

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro n hlo hhi hr9 h2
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
  have hlen : L.length ≤ 21 := (Nat.digits_length_le_iff (by norm_num) n).mpr hhi
  have hlen' : ¬ L.length ≤ 20 := by
    intro h
    have := (Nat.digits_length_le_iff (by norm_num) n).mp h
    omega
  have hmlt : Nat.ofDigits 2 L < 2 ^ 21 := by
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
  have hmge : 2 ^ 20 ≤ Nat.ofDigits 2 L := by
    have hb := Nat.base_pow_length_digits_le 2 (Nat.ofDigits 2 L) (by norm_num) hM0
    rw [hdig] at hb
    have hp : 2 ^ 21 ≤ 2 ^ L.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hp
    omega
  have hn_eq : ternR 21 (Nat.ofDigits 2 L) = n := by
    rw [ternR_spec 21 _ hmlt, hdig, hL, Nat.ofDigits_digits]
  have hpar : Nat.ofDigits 2 L % 4 = 1 := by
    have e : ternR 21 (Nat.ofDigits 2 L) = Nat.ofDigits 2 L % 2 +
        3 * (Nat.ofDigits 2 L / 2 % 2 + 3 * ternR 19 (Nat.ofDigits 2 L / 2 / 2)) := rfl
    omega
  have hok := all_masks_1 _ hmge hmlt hpar
  rw [hn_eq] at hok
  simp only [okM] at hok
  obtain ⟨i, hi, hf⟩ := hasWk_sound n 28 le_rfl hok
  obtain ⟨hp, hpn, hns⟩ := failsAt_sound (pr_mem i hi) hhi hf
  exact ⟨pr i, hp, hpn, hns⟩
