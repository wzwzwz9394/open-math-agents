import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Kernel check of `H1`: every `3 ^ 19 ≤ n < 3 ^ 20` with `n % 9 = 0` and no ternary digit `2` fails
the local Lucas square test at one of 25 primes `5 ≤ p ≤ 103`. The 2 ^ 17 indices are
enumerated by binary masks `m` with `2 ^ 19 ≤ m < 2 ^ 20` and `m % 4 = 0`, read in base `3`;
Euler's criterion certifies the non-residue. The recurrence, `fastT` and the checker are adapted
from the steps `mo-491563.R1.H1.R1.H1.R1.H2`, `mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3` and
`mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1`.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1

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


def TB : ℕ := 63032370925944059535290490645339214296536826806318568680201398459664546958031527269637494693378815601713785658620753074744800641240677041310925942177631801021629753472540079331833711352050334315022490441304039356943516863711244086600433454112615563716595484820516393461782616064405184136630486887846162484100733272799830216360785693398863154261472176763430755840285276222421804027386981720819228031782192658120798085020798130784646306933659524161880315220874393450913759502415477460234692515612287822670645482268991159370033703911122286229500056627432422234304530378519141897833190428075224246471337593242103929669873584698637269034384162468339130523581940539689119404754969167896518148321431187794267430265394063243914473562685076167006161153134250280429435293627829171951248615946101603227735253073497363255968896466288206908007621322859247564557452615309147599085059798747986315701268210191878995758266901595684104711959328674058964129520326689098005552972027574637802539419584184108400012717102049329398819690881693243965155807558277112982687907958778216209603882608197360715658299506555219415455186171263221723079771379397707403540526544791373735958760188294101481674780721995252182375906219071558420251008227005857146771316715726530468306314851373512347560974181952381133527036669310774807070122451694029149341550818665477866920160268441378360680576664958882297031772884435813829838188834320303715144698932258297065662075266507300195605150179659758582653312259973082396323745309697397603598052353049580596487278429851089519018477735874522835087991699474387312595085335731567150136034955787006775824792302802071756153101037455814500649687830350941576966458548584680427165548810469801207455743109511918593206696727236189689910477281475531610970355561085115855312203507397957699888387571978110125046916200893488818666381699956890169435407538038720876870866489044591063537288767598536665120647884626093288870304833387332602650075570594959910800944969865145103371599072646973998115576261553519883388513349634530567165235724529351491098881906679464277232523336637407003689285617691498804568480208220717847602727595069259936438448032237854549028913659469889041388591711925452445120045206782283195983545322755760209428567115890708169619609509400532790872746059035233632434962109087367117515792235550479878561009201266926945859002822861846804933955631671057469331240294702826995176798144167970749339884853776069329826002815285349466041769047187286486709028872792883340465946760964898664974337557501045595075625905548643063048908841352610269422559563350912097912365431417311904639755710739679461320477840665495053358891912560509563643516294013370787365789669486720849700500914408988171556668412455963223412518841645463065822186861664636955548516065342993472250344197258363059783839847024061647400321257664527759546007275036199755610185556871537171839311537054129186093501382406111395105681552328327258531210180700697176100599510648878289310833421520941840782542181627163075927573025300498491867315173797017147393912000928067515092958989179366042558489972426582448306933213264473887765903060311368188255902493433014159871098985594624915293865788943654907770230607482244453741282105198774548623688925323018818476750602498006020853250221393442211129780797986547083968165071822613380054647813848604633179854854621023064331497880077417041980250558970377604357526998128339245210224423459807315962938325242838221442487087287103230317789154087251014663714167913177828942998300950167705002210554934623224596875437781456269121799343524152331203369931914975165244135030341253307843756554640784764814924308161422858886520993667043148835174465877897624233764854331163988176917138860104069049268865174965820541356296614304922439246916992181522673854263544024805199558854223207615923224653395900469268983327983890796706841197871927795462343088986013036443733427886316022607547683111405644543060725558348222807091661669719429664452081835935624734997547028634760122787869383642351580210896190715926264606382282306718159121590398434347615451298545282145878895782739813074219163315296839636883747181259243134980944182781079404327363619717164508757081688102239348044577757764248167259257453804568334531628397902333635386271450289709080212506599517824943757087830864668726389559069204535128317927667662869084750967629043643189521420000321695955611440471741145080184606357360112576715859952034262266620331935701668661507389946468901875223751649282439147107279600973506659964397033211575230488895079439634049441380282617062333558124501862616530822746510018453912405918511021571427100857572858405344691049069896074911074731233724203413558211620034232568033027021786053577446340068620203098727033879085837585065455523358328608760468255860533387498995752798032949311455390153507757935133197222758441281632895548514732528676175922426151528393598667375774098469149498339909321622615620407462456568224831009511542012875911337985397605736998405256406239406918410442612977483791268870039572149313178462157689215866134924122001290632857181487105

def PL : ℕ := 38834329586983358772332056189486705732333700418552709

def tb (d : ℕ) : ℕ := (TB >>> (160 * d)) &&& (2 ^ 160 - 1)

def pr (i : ℕ) : ℕ := (PL >>> (7 * i)) &&& 127

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

def failsAt (n p : ℕ) : Bool :=
  Nat.ble p n && Nat.beq ((dpR p 17 n 1) ^ (p / 2) % p) (p - 1)

def hasWk (n k : ℕ) : Bool := Nat.rec false (fun i acc => acc || failsAt n (pr i)) k

def ternR : ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ => 0) (fun _ ih m => m % 2 + 3 * ih (m / 2)) f

def okM (n : ℕ) : Bool := hasWk n 25

def chk (lo len : ℕ) : Bool := Nat.rec true (fun i acc => okM (ternR 20 (lo + 4 * i)) && acc) len

private lemma tb_all : (List.range 104).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 104) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

def witnessPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private lemma witnessPrimes_spec :
    ∀ p ∈ witnessPrimes, p.Prime ∧ 5 ≤ p ∧ p ≤ 103 ∧ p % 2 = 1 := by
  decide +kernel

private lemma pr_mem : ∀ i, i < 25 → pr i ∈ witnessPrimes := by
  decide +kernel

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 103) (f : ℕ) :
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


lemma failsAt_sound {n p : ℕ} (hp : p ∈ witnessPrimes) (hn : n < 3 ^ 20)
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
    have h2 : (3 : ℕ) ^ 20 < 5 ^ 17 := by norm_num
    omega
  have hdp := dpR_mod p (by omega) hp83 17 n 1 hn_pow
  rw [one_mul] at hdp
  have hcast : ((dpR p 17 n 1 : ℕ) : ZMod p) =
      ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hdp
  refine ⟨hp_prime, hpn', ?_⟩
  rw [← hcast]
  exact not_sq_of_euler hp_prime hp5 hp_odd heul'

lemma hasWk_sound (n : ℕ) (k : ℕ) (hk : k ≤ 25) (h : hasWk n k = true) :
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
    ∀ i, i < len → okM (ternR 20 (lo + 4 * i)) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (okM (ternR 20 (lo + 4 * len)) && chk lo len) = true := h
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
private def c0_128 : {_u : Unit // chk 524288 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_129 : {_u : Unit // chk 528384 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_130 : {_u : Unit // chk 532480 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_131 : {_u : Unit // chk 536576 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_132 : {_u : Unit // chk 540672 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_133 : {_u : Unit // chk 544768 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_134 : {_u : Unit // chk 548864 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_135 : {_u : Unit // chk 552960 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_136 : {_u : Unit // chk 557056 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_137 : {_u : Unit // chk 561152 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_138 : {_u : Unit // chk 565248 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_139 : {_u : Unit // chk 569344 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_140 : {_u : Unit // chk 573440 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_141 : {_u : Unit // chk 577536 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_142 : {_u : Unit // chk 581632 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_143 : {_u : Unit // chk 585728 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_144 : {_u : Unit // chk 589824 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_145 : {_u : Unit // chk 593920 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_146 : {_u : Unit // chk 598016 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_147 : {_u : Unit // chk 602112 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_148 : {_u : Unit // chk 606208 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_149 : {_u : Unit // chk 610304 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_150 : {_u : Unit // chk 614400 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_151 : {_u : Unit // chk 618496 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_152 : {_u : Unit // chk 622592 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_153 : {_u : Unit // chk 626688 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_154 : {_u : Unit // chk 630784 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_155 : {_u : Unit // chk 634880 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_156 : {_u : Unit // chk 638976 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_157 : {_u : Unit // chk 643072 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_158 : {_u : Unit // chk 647168 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_159 : {_u : Unit // chk 651264 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_160 : {_u : Unit // chk 655360 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_161 : {_u : Unit // chk 659456 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_162 : {_u : Unit // chk 663552 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_163 : {_u : Unit // chk 667648 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_164 : {_u : Unit // chk 671744 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_165 : {_u : Unit // chk 675840 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_166 : {_u : Unit // chk 679936 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_167 : {_u : Unit // chk 684032 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_168 : {_u : Unit // chk 688128 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_169 : {_u : Unit // chk 692224 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_170 : {_u : Unit // chk 696320 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_171 : {_u : Unit // chk 700416 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_172 : {_u : Unit // chk 704512 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_173 : {_u : Unit // chk 708608 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_174 : {_u : Unit // chk 712704 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_175 : {_u : Unit // chk 716800 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_176 : {_u : Unit // chk 720896 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_177 : {_u : Unit // chk 724992 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_178 : {_u : Unit // chk 729088 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_179 : {_u : Unit // chk 733184 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_180 : {_u : Unit // chk 737280 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_181 : {_u : Unit // chk 741376 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_182 : {_u : Unit // chk 745472 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_183 : {_u : Unit // chk 749568 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_184 : {_u : Unit // chk 753664 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_185 : {_u : Unit // chk 757760 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_186 : {_u : Unit // chk 761856 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_187 : {_u : Unit // chk 765952 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_188 : {_u : Unit // chk 770048 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_189 : {_u : Unit // chk 774144 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_190 : {_u : Unit // chk 778240 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_191 : {_u : Unit // chk 782336 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_192 : {_u : Unit // chk 786432 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_193 : {_u : Unit // chk 790528 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_194 : {_u : Unit // chk 794624 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_195 : {_u : Unit // chk 798720 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_196 : {_u : Unit // chk 802816 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_197 : {_u : Unit // chk 806912 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_198 : {_u : Unit // chk 811008 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_199 : {_u : Unit // chk 815104 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_200 : {_u : Unit // chk 819200 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_201 : {_u : Unit // chk 823296 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_202 : {_u : Unit // chk 827392 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_203 : {_u : Unit // chk 831488 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_204 : {_u : Unit // chk 835584 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_205 : {_u : Unit // chk 839680 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_206 : {_u : Unit // chk 843776 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_207 : {_u : Unit // chk 847872 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_208 : {_u : Unit // chk 851968 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_209 : {_u : Unit // chk 856064 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_210 : {_u : Unit // chk 860160 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_211 : {_u : Unit // chk 864256 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_212 : {_u : Unit // chk 868352 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_213 : {_u : Unit // chk 872448 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_214 : {_u : Unit // chk 876544 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_215 : {_u : Unit // chk 880640 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_216 : {_u : Unit // chk 884736 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_217 : {_u : Unit // chk 888832 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_218 : {_u : Unit // chk 892928 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_219 : {_u : Unit // chk 897024 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_220 : {_u : Unit // chk 901120 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_221 : {_u : Unit // chk 905216 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_222 : {_u : Unit // chk 909312 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_223 : {_u : Unit // chk 913408 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_224 : {_u : Unit // chk 917504 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_225 : {_u : Unit // chk 921600 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_226 : {_u : Unit // chk 925696 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_227 : {_u : Unit // chk 929792 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_228 : {_u : Unit // chk 933888 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_229 : {_u : Unit // chk 937984 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_230 : {_u : Unit // chk 942080 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_231 : {_u : Unit // chk 946176 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_232 : {_u : Unit // chk 950272 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_233 : {_u : Unit // chk 954368 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_234 : {_u : Unit // chk 958464 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_235 : {_u : Unit // chk 962560 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_236 : {_u : Unit // chk 966656 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_237 : {_u : Unit // chk 970752 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_238 : {_u : Unit // chk 974848 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_239 : {_u : Unit // chk 978944 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_240 : {_u : Unit // chk 983040 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_241 : {_u : Unit // chk 987136 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_242 : {_u : Unit // chk 991232 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_243 : {_u : Unit // chk 995328 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_244 : {_u : Unit // chk 999424 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_245 : {_u : Unit // chk 1003520 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_246 : {_u : Unit // chk 1007616 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_247 : {_u : Unit // chk 1011712 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_248 : {_u : Unit // chk 1015808 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_249 : {_u : Unit // chk 1019904 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_250 : {_u : Unit // chk 1024000 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_251 : {_u : Unit // chk 1028096 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_252 : {_u : Unit // chk 1032192 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_253 : {_u : Unit // chk 1036288 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_254 : {_u : Unit // chk 1040384 1024 = true} := ⟨(), by decide +kernel⟩
set_option maxHeartbeats 0 in
private def c0_255 : {_u : Unit // chk 1044480 1024 = true} := ⟨(), by decide +kernel⟩

lemma all_masks_0 (m : ℕ) (hlo : 2 ^ 19 ≤ m) (hm : m < 2 ^ 20) (hr : m % 4 = 0) :
    okM (ternR 20 m) = true := by
  have hj : m / 4096 < 256 := by
    have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  have hj' : 128 ≤ m / 4096 := by
    have : (2 : ℕ) ^ 19 = 524288 := by norm_num
    omega
  have hm' : m = (4096 * (m / 4096) + 0) + 4 * (m % 4096 / 4) := by omega
  have hi : m % 4096 / 4 < 1024 := by omega
  rw [hm']
  refine chk_sound (4096 * (m / 4096) + 0) 1024 ?_ (m % 4096 / 4) hi
  generalize m / 4096 = j at hj hj'
  interval_cases j
  · exact c0_128.2
  · exact c0_129.2
  · exact c0_130.2
  · exact c0_131.2
  · exact c0_132.2
  · exact c0_133.2
  · exact c0_134.2
  · exact c0_135.2
  · exact c0_136.2
  · exact c0_137.2
  · exact c0_138.2
  · exact c0_139.2
  · exact c0_140.2
  · exact c0_141.2
  · exact c0_142.2
  · exact c0_143.2
  · exact c0_144.2
  · exact c0_145.2
  · exact c0_146.2
  · exact c0_147.2
  · exact c0_148.2
  · exact c0_149.2
  · exact c0_150.2
  · exact c0_151.2
  · exact c0_152.2
  · exact c0_153.2
  · exact c0_154.2
  · exact c0_155.2
  · exact c0_156.2
  · exact c0_157.2
  · exact c0_158.2
  · exact c0_159.2
  · exact c0_160.2
  · exact c0_161.2
  · exact c0_162.2
  · exact c0_163.2
  · exact c0_164.2
  · exact c0_165.2
  · exact c0_166.2
  · exact c0_167.2
  · exact c0_168.2
  · exact c0_169.2
  · exact c0_170.2
  · exact c0_171.2
  · exact c0_172.2
  · exact c0_173.2
  · exact c0_174.2
  · exact c0_175.2
  · exact c0_176.2
  · exact c0_177.2
  · exact c0_178.2
  · exact c0_179.2
  · exact c0_180.2
  · exact c0_181.2
  · exact c0_182.2
  · exact c0_183.2
  · exact c0_184.2
  · exact c0_185.2
  · exact c0_186.2
  · exact c0_187.2
  · exact c0_188.2
  · exact c0_189.2
  · exact c0_190.2
  · exact c0_191.2
  · exact c0_192.2
  · exact c0_193.2
  · exact c0_194.2
  · exact c0_195.2
  · exact c0_196.2
  · exact c0_197.2
  · exact c0_198.2
  · exact c0_199.2
  · exact c0_200.2
  · exact c0_201.2
  · exact c0_202.2
  · exact c0_203.2
  · exact c0_204.2
  · exact c0_205.2
  · exact c0_206.2
  · exact c0_207.2
  · exact c0_208.2
  · exact c0_209.2
  · exact c0_210.2
  · exact c0_211.2
  · exact c0_212.2
  · exact c0_213.2
  · exact c0_214.2
  · exact c0_215.2
  · exact c0_216.2
  · exact c0_217.2
  · exact c0_218.2
  · exact c0_219.2
  · exact c0_220.2
  · exact c0_221.2
  · exact c0_222.2
  · exact c0_223.2
  · exact c0_224.2
  · exact c0_225.2
  · exact c0_226.2
  · exact c0_227.2
  · exact c0_228.2
  · exact c0_229.2
  · exact c0_230.2
  · exact c0_231.2
  · exact c0_232.2
  · exact c0_233.2
  · exact c0_234.2
  · exact c0_235.2
  · exact c0_236.2
  · exact c0_237.2
  · exact c0_238.2
  · exact c0_239.2
  · exact c0_240.2
  · exact c0_241.2
  · exact c0_242.2
  · exact c0_243.2
  · exact c0_244.2
  · exact c0_245.2
  · exact c0_246.2
  · exact c0_247.2
  · exact c0_248.2
  · exact c0_249.2
  · exact c0_250.2
  · exact c0_251.2
  · exact c0_252.2
  · exact c0_253.2
  · exact c0_254.2
  · exact c0_255.2

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hlen : L.length ≤ 20 := (Nat.digits_length_le_iff (by norm_num) n).mpr hhi
  have hlen' : ¬ L.length ≤ 19 := by
    intro h
    have := (Nat.digits_length_le_iff (by norm_num) n).mp h
    omega
  have hmlt : Nat.ofDigits 2 L < 2 ^ 20 := by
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
  have hmge : 2 ^ 19 ≤ Nat.ofDigits 2 L := by
    have hb := Nat.base_pow_length_digits_le 2 (Nat.ofDigits 2 L) (by norm_num) hM0
    rw [hdig] at hb
    have hp : 2 ^ 20 ≤ 2 ^ L.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hp
    omega
  have hn_eq : ternR 20 (Nat.ofDigits 2 L) = n := by
    rw [ternR_spec 20 _ hmlt, hdig, hL, Nat.ofDigits_digits]
  have hpar : Nat.ofDigits 2 L % 4 = 0 := by
    have e : ternR 20 (Nat.ofDigits 2 L) = Nat.ofDigits 2 L % 2 +
        3 * (Nat.ofDigits 2 L / 2 % 2 + 3 * ternR 18 (Nat.ofDigits 2 L / 2 / 2)) := rfl
    omega
  have hok := all_masks_0 _ hmge hmlt hpar
  rw [hn_eq] at hok
  simp only [okM] at hok
  obtain ⟨i, hi, hf⟩ := hasWk_sound n 25 le_rfl hok
  obtain ⟨hp, hpn, hns⟩ := failsAt_sound (pr_mem i hi) hhi hf
  exact ⟨pr i, hp, hpn, hns⟩
