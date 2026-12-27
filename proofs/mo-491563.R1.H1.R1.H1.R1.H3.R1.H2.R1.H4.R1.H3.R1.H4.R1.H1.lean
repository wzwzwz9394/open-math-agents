import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel check of `H1`: every `3 ^ 20 ≤ n < 3 ^ 21` with `n % 9 = 0` and no ternary digit `2` fails
the local Lucas square test at one of 28 primes `5 ≤ p ≤ 113`. The 2 ^ 18 indices are
enumerated by binary masks `m` with `2 ^ 20 ≤ m < 2 ^ 21` and `m % 4 = 0`, read in base `3`;
Euler's criterion certifies the non-residue. The recurrence, `fastT` and the checker are adapted
from the steps `mo-491563.R1.H1.R1.H1.R1.H2`, `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3` and
`mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1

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
private def c0_256 : {_u : Unit // chk 1048576 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_257 : {_u : Unit // chk 1052672 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_258 : {_u : Unit // chk 1056768 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_259 : {_u : Unit // chk 1060864 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_260 : {_u : Unit // chk 1064960 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_261 : {_u : Unit // chk 1069056 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_262 : {_u : Unit // chk 1073152 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_263 : {_u : Unit // chk 1077248 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_264 : {_u : Unit // chk 1081344 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_265 : {_u : Unit // chk 1085440 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_266 : {_u : Unit // chk 1089536 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_267 : {_u : Unit // chk 1093632 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_268 : {_u : Unit // chk 1097728 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_269 : {_u : Unit // chk 1101824 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_270 : {_u : Unit // chk 1105920 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_271 : {_u : Unit // chk 1110016 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_272 : {_u : Unit // chk 1114112 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_273 : {_u : Unit // chk 1118208 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_274 : {_u : Unit // chk 1122304 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_275 : {_u : Unit // chk 1126400 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_276 : {_u : Unit // chk 1130496 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_277 : {_u : Unit // chk 1134592 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_278 : {_u : Unit // chk 1138688 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_279 : {_u : Unit // chk 1142784 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_280 : {_u : Unit // chk 1146880 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_281 : {_u : Unit // chk 1150976 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_282 : {_u : Unit // chk 1155072 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_283 : {_u : Unit // chk 1159168 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_284 : {_u : Unit // chk 1163264 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_285 : {_u : Unit // chk 1167360 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_286 : {_u : Unit // chk 1171456 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_287 : {_u : Unit // chk 1175552 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_288 : {_u : Unit // chk 1179648 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_289 : {_u : Unit // chk 1183744 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_290 : {_u : Unit // chk 1187840 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_291 : {_u : Unit // chk 1191936 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_292 : {_u : Unit // chk 1196032 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_293 : {_u : Unit // chk 1200128 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_294 : {_u : Unit // chk 1204224 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_295 : {_u : Unit // chk 1208320 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_296 : {_u : Unit // chk 1212416 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_297 : {_u : Unit // chk 1216512 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_298 : {_u : Unit // chk 1220608 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_299 : {_u : Unit // chk 1224704 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_300 : {_u : Unit // chk 1228800 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_301 : {_u : Unit // chk 1232896 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_302 : {_u : Unit // chk 1236992 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_303 : {_u : Unit // chk 1241088 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_304 : {_u : Unit // chk 1245184 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_305 : {_u : Unit // chk 1249280 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_306 : {_u : Unit // chk 1253376 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_307 : {_u : Unit // chk 1257472 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_308 : {_u : Unit // chk 1261568 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_309 : {_u : Unit // chk 1265664 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_310 : {_u : Unit // chk 1269760 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_311 : {_u : Unit // chk 1273856 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_312 : {_u : Unit // chk 1277952 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_313 : {_u : Unit // chk 1282048 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_314 : {_u : Unit // chk 1286144 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_315 : {_u : Unit // chk 1290240 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_316 : {_u : Unit // chk 1294336 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_317 : {_u : Unit // chk 1298432 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_318 : {_u : Unit // chk 1302528 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_319 : {_u : Unit // chk 1306624 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_320 : {_u : Unit // chk 1310720 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_321 : {_u : Unit // chk 1314816 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_322 : {_u : Unit // chk 1318912 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_323 : {_u : Unit // chk 1323008 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_324 : {_u : Unit // chk 1327104 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_325 : {_u : Unit // chk 1331200 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_326 : {_u : Unit // chk 1335296 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_327 : {_u : Unit // chk 1339392 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_328 : {_u : Unit // chk 1343488 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_329 : {_u : Unit // chk 1347584 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_330 : {_u : Unit // chk 1351680 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_331 : {_u : Unit // chk 1355776 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_332 : {_u : Unit // chk 1359872 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_333 : {_u : Unit // chk 1363968 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_334 : {_u : Unit // chk 1368064 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_335 : {_u : Unit // chk 1372160 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_336 : {_u : Unit // chk 1376256 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_337 : {_u : Unit // chk 1380352 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_338 : {_u : Unit // chk 1384448 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_339 : {_u : Unit // chk 1388544 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_340 : {_u : Unit // chk 1392640 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_341 : {_u : Unit // chk 1396736 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_342 : {_u : Unit // chk 1400832 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_343 : {_u : Unit // chk 1404928 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_344 : {_u : Unit // chk 1409024 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_345 : {_u : Unit // chk 1413120 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_346 : {_u : Unit // chk 1417216 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_347 : {_u : Unit // chk 1421312 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_348 : {_u : Unit // chk 1425408 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_349 : {_u : Unit // chk 1429504 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_350 : {_u : Unit // chk 1433600 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_351 : {_u : Unit // chk 1437696 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_352 : {_u : Unit // chk 1441792 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_353 : {_u : Unit // chk 1445888 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_354 : {_u : Unit // chk 1449984 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_355 : {_u : Unit // chk 1454080 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_356 : {_u : Unit // chk 1458176 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_357 : {_u : Unit // chk 1462272 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_358 : {_u : Unit // chk 1466368 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_359 : {_u : Unit // chk 1470464 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_360 : {_u : Unit // chk 1474560 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_361 : {_u : Unit // chk 1478656 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_362 : {_u : Unit // chk 1482752 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_363 : {_u : Unit // chk 1486848 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_364 : {_u : Unit // chk 1490944 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_365 : {_u : Unit // chk 1495040 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_366 : {_u : Unit // chk 1499136 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_367 : {_u : Unit // chk 1503232 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_368 : {_u : Unit // chk 1507328 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_369 : {_u : Unit // chk 1511424 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_370 : {_u : Unit // chk 1515520 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_371 : {_u : Unit // chk 1519616 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_372 : {_u : Unit // chk 1523712 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_373 : {_u : Unit // chk 1527808 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_374 : {_u : Unit // chk 1531904 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_375 : {_u : Unit // chk 1536000 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_376 : {_u : Unit // chk 1540096 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_377 : {_u : Unit // chk 1544192 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_378 : {_u : Unit // chk 1548288 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_379 : {_u : Unit // chk 1552384 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_380 : {_u : Unit // chk 1556480 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_381 : {_u : Unit // chk 1560576 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_382 : {_u : Unit // chk 1564672 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_383 : {_u : Unit // chk 1568768 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_384 : {_u : Unit // chk 1572864 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_385 : {_u : Unit // chk 1576960 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_386 : {_u : Unit // chk 1581056 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_387 : {_u : Unit // chk 1585152 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_388 : {_u : Unit // chk 1589248 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_389 : {_u : Unit // chk 1593344 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_390 : {_u : Unit // chk 1597440 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_391 : {_u : Unit // chk 1601536 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_392 : {_u : Unit // chk 1605632 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_393 : {_u : Unit // chk 1609728 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_394 : {_u : Unit // chk 1613824 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_395 : {_u : Unit // chk 1617920 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_396 : {_u : Unit // chk 1622016 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_397 : {_u : Unit // chk 1626112 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_398 : {_u : Unit // chk 1630208 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_399 : {_u : Unit // chk 1634304 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_400 : {_u : Unit // chk 1638400 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_401 : {_u : Unit // chk 1642496 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_402 : {_u : Unit // chk 1646592 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_403 : {_u : Unit // chk 1650688 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_404 : {_u : Unit // chk 1654784 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_405 : {_u : Unit // chk 1658880 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_406 : {_u : Unit // chk 1662976 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_407 : {_u : Unit // chk 1667072 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_408 : {_u : Unit // chk 1671168 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_409 : {_u : Unit // chk 1675264 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_410 : {_u : Unit // chk 1679360 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_411 : {_u : Unit // chk 1683456 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_412 : {_u : Unit // chk 1687552 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_413 : {_u : Unit // chk 1691648 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_414 : {_u : Unit // chk 1695744 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_415 : {_u : Unit // chk 1699840 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_416 : {_u : Unit // chk 1703936 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_417 : {_u : Unit // chk 1708032 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_418 : {_u : Unit // chk 1712128 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_419 : {_u : Unit // chk 1716224 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_420 : {_u : Unit // chk 1720320 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_421 : {_u : Unit // chk 1724416 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_422 : {_u : Unit // chk 1728512 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_423 : {_u : Unit // chk 1732608 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_424 : {_u : Unit // chk 1736704 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_425 : {_u : Unit // chk 1740800 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_426 : {_u : Unit // chk 1744896 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_427 : {_u : Unit // chk 1748992 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_428 : {_u : Unit // chk 1753088 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_429 : {_u : Unit // chk 1757184 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_430 : {_u : Unit // chk 1761280 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_431 : {_u : Unit // chk 1765376 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_432 : {_u : Unit // chk 1769472 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_433 : {_u : Unit // chk 1773568 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_434 : {_u : Unit // chk 1777664 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_435 : {_u : Unit // chk 1781760 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_436 : {_u : Unit // chk 1785856 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_437 : {_u : Unit // chk 1789952 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_438 : {_u : Unit // chk 1794048 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_439 : {_u : Unit // chk 1798144 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_440 : {_u : Unit // chk 1802240 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_441 : {_u : Unit // chk 1806336 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_442 : {_u : Unit // chk 1810432 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_443 : {_u : Unit // chk 1814528 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_444 : {_u : Unit // chk 1818624 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_445 : {_u : Unit // chk 1822720 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_446 : {_u : Unit // chk 1826816 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_447 : {_u : Unit // chk 1830912 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_448 : {_u : Unit // chk 1835008 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_449 : {_u : Unit // chk 1839104 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_450 : {_u : Unit // chk 1843200 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_451 : {_u : Unit // chk 1847296 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_452 : {_u : Unit // chk 1851392 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_453 : {_u : Unit // chk 1855488 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_454 : {_u : Unit // chk 1859584 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_455 : {_u : Unit // chk 1863680 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_456 : {_u : Unit // chk 1867776 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_457 : {_u : Unit // chk 1871872 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_458 : {_u : Unit // chk 1875968 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_459 : {_u : Unit // chk 1880064 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_460 : {_u : Unit // chk 1884160 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_461 : {_u : Unit // chk 1888256 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_462 : {_u : Unit // chk 1892352 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_463 : {_u : Unit // chk 1896448 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_464 : {_u : Unit // chk 1900544 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_465 : {_u : Unit // chk 1904640 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_466 : {_u : Unit // chk 1908736 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_467 : {_u : Unit // chk 1912832 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_468 : {_u : Unit // chk 1916928 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_469 : {_u : Unit // chk 1921024 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_470 : {_u : Unit // chk 1925120 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_471 : {_u : Unit // chk 1929216 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_472 : {_u : Unit // chk 1933312 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_473 : {_u : Unit // chk 1937408 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_474 : {_u : Unit // chk 1941504 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_475 : {_u : Unit // chk 1945600 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_476 : {_u : Unit // chk 1949696 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_477 : {_u : Unit // chk 1953792 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_478 : {_u : Unit // chk 1957888 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_479 : {_u : Unit // chk 1961984 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_480 : {_u : Unit // chk 1966080 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_481 : {_u : Unit // chk 1970176 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_482 : {_u : Unit // chk 1974272 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_483 : {_u : Unit // chk 1978368 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_484 : {_u : Unit // chk 1982464 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_485 : {_u : Unit // chk 1986560 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_486 : {_u : Unit // chk 1990656 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_487 : {_u : Unit // chk 1994752 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_488 : {_u : Unit // chk 1998848 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_489 : {_u : Unit // chk 2002944 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_490 : {_u : Unit // chk 2007040 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_491 : {_u : Unit // chk 2011136 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_492 : {_u : Unit // chk 2015232 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_493 : {_u : Unit // chk 2019328 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_494 : {_u : Unit // chk 2023424 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_495 : {_u : Unit // chk 2027520 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_496 : {_u : Unit // chk 2031616 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_497 : {_u : Unit // chk 2035712 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_498 : {_u : Unit // chk 2039808 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_499 : {_u : Unit // chk 2043904 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_500 : {_u : Unit // chk 2048000 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_501 : {_u : Unit // chk 2052096 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_502 : {_u : Unit // chk 2056192 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_503 : {_u : Unit // chk 2060288 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_504 : {_u : Unit // chk 2064384 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_505 : {_u : Unit // chk 2068480 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_506 : {_u : Unit // chk 2072576 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_507 : {_u : Unit // chk 2076672 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_508 : {_u : Unit // chk 2080768 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_509 : {_u : Unit // chk 2084864 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_510 : {_u : Unit // chk 2088960 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_511 : {_u : Unit // chk 2093056 1024 = true} := ⟨(), by decide +kernel⟩

lemma all_masks_0 (m : ℕ) (hlo : 2 ^ 20 ≤ m) (hm : m < 2 ^ 21) (hr : m % 4 = 0) :
    okM (ternR 21 m) = true := by
  have hj : m / 4096 < 512 := by
    have : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    omega
  have hj' : 256 ≤ m / 4096 := by
    have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  have hm' : m = (4096 * (m / 4096) + 0) + 4 * (m % 4096 / 4) := by omega
  have hi : m % 4096 / 4 < 1024 := by omega
  rw [hm']
  refine chk_sound (4096 * (m / 4096) + 0) 1024 ?_ (m % 4096 / 4) hi
  generalize m / 4096 = j at hj hj'
  interval_cases j
  · exact c0_256.2
  · exact c0_257.2
  · exact c0_258.2
  · exact c0_259.2
  · exact c0_260.2
  · exact c0_261.2
  · exact c0_262.2
  · exact c0_263.2
  · exact c0_264.2
  · exact c0_265.2
  · exact c0_266.2
  · exact c0_267.2
  · exact c0_268.2
  · exact c0_269.2
  · exact c0_270.2
  · exact c0_271.2
  · exact c0_272.2
  · exact c0_273.2
  · exact c0_274.2
  · exact c0_275.2
  · exact c0_276.2
  · exact c0_277.2
  · exact c0_278.2
  · exact c0_279.2
  · exact c0_280.2
  · exact c0_281.2
  · exact c0_282.2
  · exact c0_283.2
  · exact c0_284.2
  · exact c0_285.2
  · exact c0_286.2
  · exact c0_287.2
  · exact c0_288.2
  · exact c0_289.2
  · exact c0_290.2
  · exact c0_291.2
  · exact c0_292.2
  · exact c0_293.2
  · exact c0_294.2
  · exact c0_295.2
  · exact c0_296.2
  · exact c0_297.2
  · exact c0_298.2
  · exact c0_299.2
  · exact c0_300.2
  · exact c0_301.2
  · exact c0_302.2
  · exact c0_303.2
  · exact c0_304.2
  · exact c0_305.2
  · exact c0_306.2
  · exact c0_307.2
  · exact c0_308.2
  · exact c0_309.2
  · exact c0_310.2
  · exact c0_311.2
  · exact c0_312.2
  · exact c0_313.2
  · exact c0_314.2
  · exact c0_315.2
  · exact c0_316.2
  · exact c0_317.2
  · exact c0_318.2
  · exact c0_319.2
  · exact c0_320.2
  · exact c0_321.2
  · exact c0_322.2
  · exact c0_323.2
  · exact c0_324.2
  · exact c0_325.2
  · exact c0_326.2
  · exact c0_327.2
  · exact c0_328.2
  · exact c0_329.2
  · exact c0_330.2
  · exact c0_331.2
  · exact c0_332.2
  · exact c0_333.2
  · exact c0_334.2
  · exact c0_335.2
  · exact c0_336.2
  · exact c0_337.2
  · exact c0_338.2
  · exact c0_339.2
  · exact c0_340.2
  · exact c0_341.2
  · exact c0_342.2
  · exact c0_343.2
  · exact c0_344.2
  · exact c0_345.2
  · exact c0_346.2
  · exact c0_347.2
  · exact c0_348.2
  · exact c0_349.2
  · exact c0_350.2
  · exact c0_351.2
  · exact c0_352.2
  · exact c0_353.2
  · exact c0_354.2
  · exact c0_355.2
  · exact c0_356.2
  · exact c0_357.2
  · exact c0_358.2
  · exact c0_359.2
  · exact c0_360.2
  · exact c0_361.2
  · exact c0_362.2
  · exact c0_363.2
  · exact c0_364.2
  · exact c0_365.2
  · exact c0_366.2
  · exact c0_367.2
  · exact c0_368.2
  · exact c0_369.2
  · exact c0_370.2
  · exact c0_371.2
  · exact c0_372.2
  · exact c0_373.2
  · exact c0_374.2
  · exact c0_375.2
  · exact c0_376.2
  · exact c0_377.2
  · exact c0_378.2
  · exact c0_379.2
  · exact c0_380.2
  · exact c0_381.2
  · exact c0_382.2
  · exact c0_383.2
  · exact c0_384.2
  · exact c0_385.2
  · exact c0_386.2
  · exact c0_387.2
  · exact c0_388.2
  · exact c0_389.2
  · exact c0_390.2
  · exact c0_391.2
  · exact c0_392.2
  · exact c0_393.2
  · exact c0_394.2
  · exact c0_395.2
  · exact c0_396.2
  · exact c0_397.2
  · exact c0_398.2
  · exact c0_399.2
  · exact c0_400.2
  · exact c0_401.2
  · exact c0_402.2
  · exact c0_403.2
  · exact c0_404.2
  · exact c0_405.2
  · exact c0_406.2
  · exact c0_407.2
  · exact c0_408.2
  · exact c0_409.2
  · exact c0_410.2
  · exact c0_411.2
  · exact c0_412.2
  · exact c0_413.2
  · exact c0_414.2
  · exact c0_415.2
  · exact c0_416.2
  · exact c0_417.2
  · exact c0_418.2
  · exact c0_419.2
  · exact c0_420.2
  · exact c0_421.2
  · exact c0_422.2
  · exact c0_423.2
  · exact c0_424.2
  · exact c0_425.2
  · exact c0_426.2
  · exact c0_427.2
  · exact c0_428.2
  · exact c0_429.2
  · exact c0_430.2
  · exact c0_431.2
  · exact c0_432.2
  · exact c0_433.2
  · exact c0_434.2
  · exact c0_435.2
  · exact c0_436.2
  · exact c0_437.2
  · exact c0_438.2
  · exact c0_439.2
  · exact c0_440.2
  · exact c0_441.2
  · exact c0_442.2
  · exact c0_443.2
  · exact c0_444.2
  · exact c0_445.2
  · exact c0_446.2
  · exact c0_447.2
  · exact c0_448.2
  · exact c0_449.2
  · exact c0_450.2
  · exact c0_451.2
  · exact c0_452.2
  · exact c0_453.2
  · exact c0_454.2
  · exact c0_455.2
  · exact c0_456.2
  · exact c0_457.2
  · exact c0_458.2
  · exact c0_459.2
  · exact c0_460.2
  · exact c0_461.2
  · exact c0_462.2
  · exact c0_463.2
  · exact c0_464.2
  · exact c0_465.2
  · exact c0_466.2
  · exact c0_467.2
  · exact c0_468.2
  · exact c0_469.2
  · exact c0_470.2
  · exact c0_471.2
  · exact c0_472.2
  · exact c0_473.2
  · exact c0_474.2
  · exact c0_475.2
  · exact c0_476.2
  · exact c0_477.2
  · exact c0_478.2
  · exact c0_479.2
  · exact c0_480.2
  · exact c0_481.2
  · exact c0_482.2
  · exact c0_483.2
  · exact c0_484.2
  · exact c0_485.2
  · exact c0_486.2
  · exact c0_487.2
  · exact c0_488.2
  · exact c0_489.2
  · exact c0_490.2
  · exact c0_491.2
  · exact c0_492.2
  · exact c0_493.2
  · exact c0_494.2
  · exact c0_495.2
  · exact c0_496.2
  · exact c0_497.2
  · exact c0_498.2
  · exact c0_499.2
  · exact c0_500.2
  · exact c0_501.2
  · exact c0_502.2
  · exact c0_503.2
  · exact c0_504.2
  · exact c0_505.2
  · exact c0_506.2
  · exact c0_507.2
  · exact c0_508.2
  · exact c0_509.2
  · exact c0_510.2
  · exact c0_511.2

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have hpar : Nat.ofDigits 2 L % 4 = 0 := by
    have e : ternR 21 (Nat.ofDigits 2 L) = Nat.ofDigits 2 L % 2 +
        3 * (Nat.ofDigits 2 L / 2 % 2 + 3 * ternR 19 (Nat.ofDigits 2 L / 2 / 2)) := rfl
    omega
  have hok := all_masks_0 _ hmge hmlt hpar
  rw [hn_eq] at hok
  simp only [okM] at hok
  obtain ⟨i, hi, hf⟩ := hasWk_sound n 28 le_rfl hok
  obtain ⟨hp, hpn, hns⟩ := failsAt_sound (pr_mem i hi) hhi hf
  exact ⟨pr i, hp, hpn, hns⟩
