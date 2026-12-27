import OMAReductions.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1.H1Cert

def smallPrimes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

def primesLe101 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def prims : List Nat :=
  [1, 1, 2, 6, 6, 30, 30, 210, 210, 210, 210, 2310, 2310, 30030, 30030, 30030, 30030, 510510, 510510, 9699690, 9699690, 9699690, 9699690, 223092870, 223092870, 223092870, 223092870, 223092870, 223092870, 6469693230, 6469693230, 200560490130, 200560490130, 200560490130, 200560490130, 200560490130, 200560490130, 7420738134810, 7420738134810, 7420738134810, 7420738134810, 304250263527210, 304250263527210, 13082761331670030, 13082761331670030, 13082761331670030, 13082761331670030, 614889782588491410, 614889782588491410, 614889782588491410, 614889782588491410, 614889782588491410, 614889782588491410, 32589158477190044730, 32589158477190044730, 32589158477190044730, 32589158477190044730, 32589158477190044730, 32589158477190044730, 1922760350154212639070, 1922760350154212639070, 117288381359406970983270, 117288381359406970983270, 117288381359406970983270, 117288381359406970983270, 117288381359406970983270, 117288381359406970983270, 7858321551080267055879090, 7858321551080267055879090, 7858321551080267055879090, 7858321551080267055879090, 557940830126698960967415390, 557940830126698960967415390, 40729680599249024150621323470, 40729680599249024150621323470, 40729680599249024150621323470, 40729680599249024150621323470, 40729680599249024150621323470, 40729680599249024150621323470, 3217644767340672907899084554130, 3217644767340672907899084554130, 3217644767340672907899084554130, 3217644767340672907899084554130, 267064515689275851355624017992790, 267064515689275851355624017992790, 267064515689275851355624017992790, 267064515689275851355624017992790, 267064515689275851355624017992790, 267064515689275851355624017992790, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 23768741896345550770650537601358310, 2305567963945518424753102147331756070, 2305567963945518424753102147331756070, 2305567963945518424753102147331756070, 2305567963945518424753102147331756070, 232862364358497360900063316880507363070]

def primorial (b : Nat) : Nat := prims.getD b 1
def prim1000 : Nat := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

def multMask (q base w : Nat) : Nat :=
  let r := base % q
  let first0 := if r == 0 then base else base + (q - r)
  let first := if first0 % 2 == 0 then first0 + q else first0
  if first ≥ base + 2 * w then 0
  else
    let off := (first - base) / 2
    let m := (w - 1 - off) / q + 1
    (((1 <<< (m * q)) - 1) / ((1 <<< q) - 1)) <<< off

def sieveMask (pbase pw : Nat) : Nat :=
  smallPrimes.foldl (fun acc q => acc ||| multMask q pbase pw) 0

def primeMask (pbase pw : Nat) : Nat :=
  ((1 <<< pw) - 1) ^^^ sieveMask pbase pw

def coveredMask (base w klo pbase pw : Nat) : Nat :=
  let pm := primeMask pbase pw
  let maskW := (1 <<< w) - 1
  (List.range (klo + 1)).foldl (fun acc k =>
    let tk := k * (k + 1) / 2
    if tk % 2 == 1 && pbase + tk ≤ base then
      let shift := (base - tk - pbase) / 2
      acc ||| ((pm >>> shift) &&& maskW)
    else acc) 0

def icbrtAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let c := acc + 2 ^ b
    if c * c * c ≤ n then icbrtAux n b c else icbrtAux n b acc
def icbrt (n : Nat) : Nat := icbrtAux n 7 0

def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let c := acc + 2 ^ b
    if c * c ≤ n then isqrtAux n b c else isqrtAux n b acc
def isqrt (n : Nat) : Nat := isqrtAux n 12 0

def isEdgeWitness (n k : Nat) : Bool :=
  let K := (isqrt (8 * n + 1) - 1) / 2
  let z := icbrt n
  let tk := k * (k + 1) / 2
  let r := n - tk
  k ≤ K && tk ≤ n && r < 1000000 && (k ≤ max 128 (2 * z) || r ≤ (z + 1) ^ 2) &&
  (r == 0 || r == 2 || smallPrimes.contains r || (1000 ≤ r && Nat.gcd r prim1000 == 1))

def countAB (n : Nat) : Nat × Nat :=
  let K := (isqrt (8 * n + 1) - 1) / 2
  let Pz := primorial (icbrt n)
  let Ps := primorial (isqrt (isqrt n))
  (List.range (K + 1)).foldl (fun (ab : Nat × Nat) k =>
    let r := n - k * (k + 1) / 2
    if r < 2 then ab
    else
      (if Nat.gcd r Ps == 1 then ab.1 + 1 else ab.1,
       if Nat.gcd r Pz == 1 then ab.2 + 1 else ab.2)) (0, 0)

def checkAB (n : Nat) : Bool :=
  let ab := countAB n
  ab.1 < 2 * ab.2

private lemma icbrtAux_eq (n b acc : Nat) (hlo : acc ^ 3 ≤ n) (hhi : n < (acc + 2 ^ b) ^ 3) :
    (icbrtAux n b acc) ^ 3 ≤ n ∧ n < (icbrtAux n b acc + 1) ^ 3 := by
  induction b generalizing acc with
  | zero => simpa [icbrtAux] using And.intro hlo hhi
  | succ b ih =>
    simp only [icbrtAux]
    have hpow2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
    by_cases hle : (acc + 2 ^ b) * (acc + 2 ^ b) * (acc + 2 ^ b) ≤ n
    · rw [if_pos hle]
      refine ih (acc + 2 ^ b) ?_ ?_
      · simpa [pow_succ, pow_zero, mul_assoc] using hle
      · rw [add_assoc, ← hpow2]; exact hhi
    · rw [if_neg hle]
      refine ih acc hlo ?_
      have : (acc + 2 ^ b) ^ 3 = (acc + 2 ^ b) * (acc + 2 ^ b) * (acc + 2 ^ b) := by ring
      omega

private lemma isqrtAux_eq (n b acc : Nat) (hlo : acc ^ 2 ≤ n) (hhi : n < (acc + 2 ^ b) ^ 2) :
    (isqrtAux n b acc) ^ 2 ≤ n ∧ n < (isqrtAux n b acc + 1) ^ 2 := by
  induction b generalizing acc with
  | zero => simpa [isqrtAux] using And.intro hlo hhi
  | succ b ih =>
    simp only [isqrtAux]
    have hpow2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
    by_cases hle : (acc + 2 ^ b) * (acc + 2 ^ b) ≤ n
    · rw [if_pos hle]
      refine ih (acc + 2 ^ b) ?_ ?_
      · simpa [pow_two] using hle
      · rw [add_assoc, ← hpow2]; exact hhi
    · rw [if_neg hle]
      refine ih acc hlo ?_
      have : (acc + 2 ^ b) ^ 2 = (acc + 2 ^ b) * (acc + 2 ^ b) := by ring
      omega

private lemma icbrt_eq_nthRoot {n : Nat} (hn : n < 128 ^ 3) : icbrt n = Nat.nthRoot 3 n := by
  obtain ⟨hlo, hhi⟩ := icbrtAux_eq n 7 0 (by simp) (by simpa using hn)
  change icbrt n ^ 3 ≤ n at hlo
  change n < (icbrt n + 1) ^ 3 at hhi
  have h1 : icbrt n ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hlo
  have h2 : Nat.nthRoot 3 n < icbrt n + 1 := by
    by_contra hge; push Not at hge
    have hp := Nat.pow_le_pow_left hge 3
    have hle : Nat.nthRoot 3 n ^ 3 ≤ n := (Nat.le_nthRoot_iff (a := Nat.nthRoot 3 n) (b := n) (by decide : 3 ≠ 0)).mp le_rfl
    omega
  omega

private lemma isqrt_eq_sqrt {n : Nat} (hn : n < 4096 ^ 2) : isqrt n = n.sqrt := by
  obtain ⟨hlo, hhi⟩ := isqrtAux_eq n 12 0 (by simp) (by simpa using hn)
  change isqrt n ^ 2 ≤ n at hlo
  change n < (isqrt n + 1) ^ 2 at hhi
  have h1 : isqrt n ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hlo)
  have h2 : n.sqrt < isqrt n + 1 := by
    by_contra hge; push Not at hge
    have hp := Nat.pow_le_pow_left hge 2
    have hle : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
    omega
  omega

private lemma geom_sum_mul (q m : Nat) :
    ((2 ^ q) - 1) * (Finset.range m).sum (fun j => 2 ^ (j * q)) = 2 ^ (m * q) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_mul, pow_add]
    have h1 : 1 ≤ 2 ^ (m * q) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have h3 : 2 ^ (m * q) ≤ 2 ^ q * 2 ^ (m * q) := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_sub_right_distrib, one_mul, mul_comm (2 ^ (m * q)) (2 ^ q)]
    omega

private lemma testBit_geom_complete (q m t : Nat) (hq : 0 < q) (ht : t < m) :
    (((1 <<< (m * q)) - 1) / ((1 <<< q) - 1)).testBit (t * q) = true := by
  have hpow : ∀ k, (1 : Nat) <<< k = 2 ^ k := fun k => by simp [Nat.shiftLeft_eq]
  rw [hpow, hpow]
  have hpos : 0 < 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq
    omega
  have hdiv : ((2 ^ (m * q) - 1) / (2 ^ q - 1)) = (Finset.range m).sum (fun j => 2 ^ (j * q)) := by
    rw [← geom_sum_mul q m, Nat.mul_div_cancel_left _ hpos]
  rw [hdiv]
  have hsum : ∀ k, t < k → ((Finset.range k).sum (fun j => 2 ^ (j * q))).testBit (t * q) = true := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hlt
      rw [Finset.sum_range_succ]
      have hdisj : (Finset.range k).sum (fun j => 2 ^ (j * q)) < 2 ^ (k * q) := by
        have h1 : (2 ^ q - 1) * (Finset.range k).sum (fun j => 2 ^ (j * q)) = 2 ^ (k * q) - 1 := geom_sum_mul q k
        have h2 : 1 ≤ 2 ^ q - 1 := hpos
        have h3 := Nat.mul_le_mul_right ((Finset.range k).sum (fun j => 2 ^ (j * q))) h2
        have h4 : 1 ≤ 2 ^ (k * q) := Nat.one_le_two_pow
        omega
      have hxor : (Finset.range k).sum (fun j => 2 ^ (j * q)) + 2 ^ (k * q) =
          (Finset.range k).sum (fun j => 2 ^ (j * q)) ||| 2 ^ (k * q) := by
        rw [add_comm, Nat.or_comm]
        simpa using Nat.two_pow_add_eq_or_of_lt hdisj 1
      rw [hxor, Nat.testBit_or, Bool.or_eq_true]
      by_cases heq : t = k
      · right; subst heq; simp
      · left; exact ih (by omega)
  exact hsum m ht

private lemma multMask_complete (q pbase pw i : Nat) (hq : 3 ≤ q) (hodd : q % 2 = 1)
    (hpbase : pbase % 2 = 1) (hi : i < pw) (hdvd : q ∣ pbase + 2 * i) :
    (multMask q pbase pw).testBit i = true := by
  unfold multMask
  dsimp only
  set r := pbase % q
  set first0 := if r == 0 then pbase else pbase + (q - r)
  set first := if first0 % 2 == 0 then first0 + q else first0
  have hf0_ge : pbase ≤ first0 := by dsimp only [first0]; split_ifs <;> omega
  have hf0_lt : first0 < pbase + q := by
    dsimp only [first0]
    split_ifs with hr
    · omega
    · have : r ≠ 0 := by simpa using hr
      omega
  have hf0_dvd : q ∣ first0 := by
    dsimp only [first0]
    split_ifs with hr
    · exact Nat.dvd_of_mod_eq_zero (by simpa [r] using hr)
    · have : r < q := Nat.mod_lt pbase (by omega)
      have hadd : pbase + (q - r) = q * (pbase / q + 1) := by
        have hm := Nat.mod_add_div pbase q
        rw [Nat.mul_add, mul_one]; omega
      exact ⟨pbase / q + 1, hadd⟩
  have hf_dvd : q ∣ first := by
    dsimp only [first]; split_ifs
    · exact dvd_add hf0_dvd dvd_rfl
    · exact hf0_dvd
  have hf_ge : pbase ≤ first := by dsimp only [first]; split_ifs <;> omega
  have hf_odd : first % 2 = 1 := by
    dsimp only [first]
    split_ifs with he
    · have : first0 % 2 = 0 := by simpa using he
      omega
    · have : first0 % 2 ≠ 0 := by simpa using he
      omega
  have hf_le_cur : first ≤ pbase + 2 * i := by
    by_contra hgt
    push Not at hgt
    have hdiff_pos : 0 < first - (pbase + 2 * i) := by omega
    have hdiff_dvd : q ∣ first - (pbase + 2 * i) := Nat.dvd_sub hf_dvd hdvd
    have hdiff_even : (first - (pbase + 2 * i)) % 2 = 0 := by omega
    have h2q : 2 * q ≤ first - (pbase + 2 * i) := by
      rcases hdiff_dvd with ⟨t, ht⟩
      have ht_even : t % 2 = 0 := by
        have : (q * t) % 2 = 0 := by omega
        rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
      have ht_pos : 0 < t := by
        by_contra h0
        have : t = 0 := by omega
        rw [this] at ht; omega
      have ht_ge2 : 2 ≤ t := by omega
      nlinarith
    have hf_lt_2q : first < pbase + 2 * q := by
      dsimp only [first]; split_ifs <;> omega
    omega
  have hnot_ge : ¬ (first ≥ pbase + 2 * pw) := by omega
  rw [if_neg hnot_ge]
  set off := (first - pbase) / 2
  set m := (pw - 1 - off) / q + 1
  rw [Nat.testBit_shiftLeft]
  have hoff_le : off ≤ i := by omega
  simp only [decide_eq_true hoff_le, Bool.true_and]
  have hdiff_eq : pbase + 2 * i - first = 2 * (i - off) := by omega
  have hdiff_dvd : q ∣ 2 * (i - off) := by
    rw [← hdiff_eq]; exact Nat.dvd_sub hdvd hf_dvd
  have hcop : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hdvd_ioff : q ∣ i - off := hcop.dvd_of_dvd_mul_left hdiff_dvd
  rcases hdvd_ioff with ⟨t, ht⟩
  have hioff_eq : i - off = t * q := by rw [ht, mul_comm]
  rw [hioff_eq]
  have ht_lt : t < m := by
    have : t * q ≤ pw - 1 - off := by omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr this
    omega
  exact testBit_geom_complete q m t (by omega) ht_lt

private lemma foldl_or_complete (pbase pw i : Nat) (ps : List Nat) (acc : Nat)
    (h : acc.testBit i = true ∨ ∃ q ∈ ps, (multMask q pbase pw).testBit i = true) :
    (ps.foldl (fun a q => a ||| multMask q pbase pw) acc).testBit i = true := by
  induction ps generalizing acc with
  | nil => simpa using h
  | cons q qs ih =>
    simp only [List.foldl_cons]
    refine ih (acc ||| multMask q pbase pw) ?_
    rcases h with ha | ⟨r, hr, hm⟩
    · left; rw [Nat.testBit_or, ha]; simp
    · rcases List.mem_cons.mp hr with rfl | hr'
      · left; rw [Nat.testBit_or, hm]; simp
      · right; exact ⟨r, hr', hm⟩

private lemma prim1000_eq : prim1000 = 2 * smallPrimes.prod := by decide +kernel

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by
  -- Prove via primesLe101
  have hp101 : ∀ q ∈ primesLe101, q.Prime := by
    intro q hq
    have hcheck101 : primesLe101.all (fun r => 2 ≤ r && (r == 2 || (List.range 12).all (fun d => d < 2 || d ≥ r || r % d != 0))) = true := by
      decide +kernel
    have hq101 := (List.all_eq_true.mp hcheck101) q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hq101
    obtain ⟨h2, hcase⟩ := hq101
    rcases hcase with rfl | hcase
    · exact Nat.prime_two
    · by_contra hnp
      let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
      have hsq : p * p ≤ q := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < q) hnp
      have hlt : q ≤ 101 := by
        have hb : primesLe101.all (fun r => decide (r ≤ 101)) = true := by decide +kernel
        simpa using (List.all_eq_true.mp hb) q hq
      have hple : p < 12 := by nlinarith
      rcases hcase p (List.mem_range.mpr hple) with (h1 | h1) | h1
      · have := hp.two_le; omega
      · have : p < q := by nlinarith [hp.two_le]
        omega
      · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))
  have hcheck : smallPrimes.all (fun q => 3 ≤ q && q % 2 == 1 && primesLe101.all (fun p => p * p > q || q % p != 0)) = true := by
    decide +kernel
  intro q hq
  have hq_ok := (List.all_eq_true.mp hcheck) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hq_ok
  obtain ⟨⟨h3, ho⟩, hall⟩ := hq_ok
  by_contra hnp
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
  have hsq : p * p ≤ q := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hqlt : q < 1000 := by
    have hb : smallPrimes.all (fun r => decide (r < 1000)) = true := by decide +kernel
    simpa using (List.all_eq_true.mp hb) q hq
  have hple : p ≤ 101 := by nlinarith
  have hp_mem : p ∈ primesLe101 := by
    have hc : (List.range 102).all (fun r => !(2 ≤ r && (r == 2 || (r % 2 == 1 && primesLe101.all (fun d => d * d > r || r % d != 0)))) || primesLe101.contains r) = true := by
      decide +kernel
    have hok := (List.all_eq_true.mp hc) p (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hok
    refine hok.resolve_left ?_
    have ht : (2 ≤ p && (p == 2 || (p % 2 == 1 && primesLe101.all (fun d => d * d > p || p % d != 0)))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨hp.two_le, ?_⟩
      rcases hp.eq_two_or_odd with h2 | hpo
      · exact Or.inl h2
      · right
        refine ⟨hpo, ?_⟩
        rw [List.all_eq_true]; intro d hd
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
        by_cases hdsq : d * d > p
        · exact Or.inl hdsq
        · right; intro hmod
          have hdp := hp101 d hd
          rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
          · exact hdp.ne_one rfl
          · have := hdp.two_le; nlinarith
    simp [ht]
  rcases hall p hp_mem with hgt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))

private lemma primesLe101_prime : ∀ q ∈ primesLe101, q.Prime := by
  have hsub : primesLe101.all (fun q => q == 2 || smallPrimes.contains q) = true := by decide +kernel
  intro q hq
  have hok := (List.all_eq_true.mp hsub) q hq
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hok
  rcases hok with rfl | hm
  · exact Nat.prime_two
  · exact smallPrimes_prime q hm

private lemma primesLe101_complete : ∀ q : Nat, q.Prime → q ≤ 101 → q ∈ primesLe101 := by
  have h : (List.range 102).all (fun q =>
    !(2 ≤ q && (q == 2 || (q % 2 == 1 && primesLe101.all (fun p => p * p > q || q % p != 0)))) ||
    primesLe101.contains q) = true := by decide +kernel
  intro q hq hle
  have hq_ok := (List.all_eq_true.mp h) q (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hq_ok
  refine hq_ok.resolve_left ?_
  have ht : (2 ≤ q && (q == 2 || (q % 2 == 1 && primesLe101.all (fun p => p * p > q || q % p != 0)))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hq.two_le, ?_⟩
    rcases hq.eq_two_or_odd with rfl | ho
    · exact Or.inl rfl
    · right
      refine ⟨ho, ?_⟩
      rw [List.all_eq_true]; intro p hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      by_cases hsq : p * p > q
      · exact Or.inl hsq
      · right; intro hmod
        have hp_p := primesLe101_prime p hp
        rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
        · exact hp_p.ne_one rfl
        · have := hp_p.two_le; nlinarith
  simp [ht]

private lemma smallPrimes_complete : ∀ q : Nat, q.Prime → q < 1000 → q ≠ 2 → q ∈ smallPrimes := by
  have h : (List.range 1000).all (fun q =>
    !(3 ≤ q && q % 2 == 1 && primesLe101.all (fun p => p * p > q || q % p != 0)) ||
    smallPrimes.contains q) = true := by decide +kernel
  intro q hq hlt hne2
  have hq_ok := (List.all_eq_true.mp h) q (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hq_ok
  refine hq_ok.resolve_left ?_
  have ht : (3 ≤ q && q % 2 == 1 && primesLe101.all (fun p => p * p > q || q % p != 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨by have := hq.two_le; omega, ?_⟩, ?_⟩
    · rcases hq.eq_two_or_odd with h2 | ho
      · exact (hne2 h2).elim
      · exact ho
    · rw [List.all_eq_true]; intro p hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      by_cases hsq : p * p > q
      · exact Or.inl hsq
      · right; intro hmod
        have hp_p := primesLe101_prime p hp
        rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
        · exact hp_p.ne_one h1
        · have hle_sq : p * p ≤ q := Nat.le_of_not_gt hsq
          have hp2 : 2 ≤ p := hp_p.two_le
          have hmul : 2 * q ≤ q * q := Nat.mul_le_mul_right q (h2 ▸ hp2)
          rw [h2] at hle_sq
          omega
  simp [ht]

private lemma primorial_spec : (List.range 102).all (fun b =>
    primorial b == (primesLe101.filter (· ≤ b)).prod) = true := by decide +kernel

private lemma primorial_dvd_iff {b q : Nat} (hb : b ≤ 101) (hq : q.Prime) :
    q ∣ primorial b ↔ q ≤ b := by
  have heq : primorial b = (primesLe101.filter (· ≤ b)).prod := by
    have := (List.all_eq_true.mp primorial_spec) b (List.mem_range.mpr (by omega))
    simpa using this
  rw [heq]
  constructor
  · intro hd
    have hmem : ∃ p ∈ primesLe101.filter (· ≤ b), q ∣ p := by
      have haux : ∀ (ps : List Nat), q ∣ ps.prod → ∃ p ∈ ps, q ∣ p := by
        intro ps
        induction ps with
        | nil => intro h; exact absurd h hq.not_dvd_one
        | cons p ps ih =>
          intro h; simp only [List.prod_cons] at h
          rcases hq.dvd_mul.mp h with h1 | h2
          · exact ⟨p, List.mem_cons_self .., h1⟩
          · obtain ⟨r, hr, hqr⟩ := ih h2
            exact ⟨r, List.mem_cons_of_mem p hr, hqr⟩
      exact haux _ hd
    obtain ⟨p, hp, hqp⟩ := hmem
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    have hpp := primesLe101_prime p hp.1
    have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
    exact hEq ▸ hp.2
  · intro hle
    have hmem : q ∈ primesLe101.filter (· ≤ b) :=
      List.mem_filter.mpr ⟨primesLe101_complete q hq (hle.trans hb), by simpa using hle⟩
    exact List.dvd_prod hmem

private lemma gcd_primorial_iff {b m : Nat} (hb : b ≤ 101) (hm : 2 ≤ m) :
    (Nat.gcd m (primorial b) == 1) = true ↔ b < m.minFac := by
  simp only [beq_iff_eq]
  constructor
  · intro hcop
    by_contra hle; push Not at hle
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have h1 : q ∣ m := Nat.minFac_dvd m
    have h2 : q ∣ primorial b := (primorial_dvd_iff hb hq).mpr hle
    have h3 : q ∣ Nat.gcd m (primorial b) := Nat.dvd_gcd h1 h2
    rw [hcop] at h3
    exact hq.not_dvd_one h3
  · intro hgt
    by_contra hne
    have hpos : 0 < Nat.gcd m (primorial b) := Nat.gcd_pos_of_pos_left _ (by omega)
    let q := (Nat.gcd m (primorial b)).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hd : q ∣ Nat.gcd m (primorial b) := Nat.minFac_dvd _
    have h1 : q ∣ m := hd.trans (Nat.gcd_dvd_left _ _)
    have h2 : q ∣ primorial b := hd.trans (Nat.gcd_dvd_right _ _)
    have hle1 : q ≤ b := (primorial_dvd_iff hb hq).mp h2
    have hle2 : m.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le h1
    omega

private lemma primeMask_sound (pbase pw i : Nat) (hpbase_odd : pbase % 2 = 1)
    (hpbase_ge : 1001 ≤ pbase) (hupper : pbase + 2 * pw ≤ 1000001)
    (hi : i < pw) (hbit : (primeMask pbase pw).testBit i = true) :
    (pbase + 2 * i).Prime := by
  unfold primeMask at hbit
  rw [Nat.testBit_xor, show (1 : Nat) <<< pw = 2 ^ pw by simp [Nat.shiftLeft_eq],
    Nat.testBit_two_pow_sub_one] at hbit
  have hs_false : (sieveMask pbase pw).testBit i = false := by
    have : decide (i < pw) = true := by simpa using hi
    rw [this] at hbit; simpa using hbit
  set r := pbase + 2 * i
  by_contra hnp
  have hr2 : 2 ≤ r := by omega
  let q := r.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : r ≠ 1)
  have hq_dvd : q ∣ r := Nat.minFac_dvd r
  have hq_sq : q * q ≤ r := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < r) hnp
  have hq_lt : q < 1000 := by
    have hr_lt : r < 1000000 := by omega
    nlinarith
  have hq_ne2 : q ≠ 2 := by intro h2; rw [h2] at hq_dvd; rcases hq_dvd with ⟨t, ht⟩; omega
  have hq_mem : q ∈ smallPrimes := smallPrimes_complete q hq hq_lt hq_ne2
  have hq_odd : q % 2 = 1 := by rcases hq.eq_two_or_odd with h2 | ho; exact (hq_ne2 h2).elim; exact ho
  have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
  have hm := multMask_complete q pbase pw i hq_ge3 hq_odd hpbase_odd hi hq_dvd
  have hs_true : (sieveMask pbase pw).testBit i = true :=
    foldl_or_complete pbase pw i smallPrimes 0 (Or.inr ⟨q, hq_mem, hm⟩)
  rw [hs_true] at hs_false; simp at hs_false

private lemma coveredMask_sound (base w klo pbase pw j : Nat)
    (hpbase_odd : pbase % 2 = 1) (hpbase_ge : 1001 ≤ pbase)
    (hupper : pbase + 2 * pw ≤ 1000001) (hbase_even : base % 2 = 0)
    (hfit : base + 2 * (w - 1) - 1 ≤ pbase + 2 * (pw - 1)) (hw_pos : 0 < w) (hj : j < w)
    (hbit : (coveredMask base w klo pbase pw).testBit j = true) :
    ∃ k ≤ klo, k * (k + 1) / 2 ≤ base + 2 * j ∧ (base + 2 * j - k * (k + 1) / 2).Prime := by
  unfold coveredMask at hbit
  have haux : ∀ (ks : List Nat) (acc : Nat),
      (ks.foldl (fun a k =>
        let tk := k * (k + 1) / 2
        if tk % 2 == 1 && pbase + tk ≤ base then
          a ||| ((primeMask pbase pw >>> ((base - tk - pbase) / 2)) &&& ((1 <<< w) - 1))
        else a) acc).testBit j = true →
      acc.testBit j = true ∨ ∃ k ∈ ks, k * (k + 1) / 2 ≤ base + 2 * j ∧ (base + 2 * j - k * (k + 1) / 2).Prime := by
    intro ks
    induction ks with
    | nil => intro acc h; exact Or.inl h
    | cons k ks ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨k', hk', ht', hp'⟩
      · by_cases hc : ((k * (k + 1) / 2) % 2 == 1 && pbase + k * (k + 1) / 2 ≤ base) = true
        · rw [if_pos hc, Nat.testBit_or, Bool.or_eq_true] at h1
          rcases h1 with ha | hpm
          · exact Or.inl ha
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hpm
            set tk := k * (k + 1) / 2
            set shift := (base - tk - pbase) / 2
            have hi_eq : pbase + 2 * (shift + j) = base + 2 * j - tk := by omega
            have htk_ge1 : 1 ≤ tk := by
              have h1 : (k * (k + 1) / 2) % 2 = 1 := hc.1
              change 1 ≤ k * (k + 1) / 2
              omega
            have hpw_pos : 0 < pw := by
              by_contra h0
              have hp0 : pw = 0 := by omega
              rw [hp0] at hpm
              have hsm0 : sieveMask pbase 0 = 0 := by
                unfold sieveMask
                have hmm0 : ∀ q, multMask q pbase 0 = 0 := fun q => by
                  unfold multMask; dsimp only
                  have hge : pbase ≤ (if (if pbase % q == 0 then pbase else pbase + (q - pbase % q)) % 2 == 0 then (if pbase % q == 0 then pbase else pbase + (q - pbase % q)) + q else (if pbase % q == 0 then pbase else pbase + (q - pbase % q))) := by
                    split_ifs <;> omega
                  rw [if_pos (by simpa using hge)]
                have hf0 : ∀ (ps : List Nat), ps.foldl (fun a q => a ||| multMask q pbase 0) 0 = 0 := by
                  intro ps; induction ps with
                  | nil => rfl
                  | cons q qs ih => rw [List.foldl_cons, hmm0, Nat.or_zero, ih]
                exact hf0 smallPrimes
              have hpm0 : primeMask pbase 0 = 0 := by simp [primeMask, hsm0]
              rw [hpm0] at hpm
              simp at hpm
            have hi_lt : shift + j < pw := by omega
            have hpr := primeMask_sound pbase pw (shift + j) hpbase_odd hpbase_ge hupper hi_lt hpm.1
            rw [hi_eq] at hpr
            exact Or.inr ⟨k, List.mem_cons_self .., by omega, hpr⟩
        · rw [if_neg hc] at h1; exact Or.inl h1
      · exact Or.inr ⟨k', List.mem_cons_of_mem k hk', ht', hp'⟩
  rcases haux (List.range (klo + 1)) 0 hbit with h0 | ⟨k, hk, ht, hp⟩
  · simp at h0
  · exact ⟨k, Nat.le_of_lt_succ (List.mem_range.mp hk), ht, hp⟩

private lemma isEdgeWitness_sound {n k : Nat} (hn : n ≤ 1000000) (h : isEdgeWitness n k = true) :
    ∃ k' ≤ ((8 * n + 1).sqrt - 1) / 2, k' * (k' + 1) / 2 ≤ n ∧
      (k' ≤ max 128 (2 * Nat.nthRoot 3 n) ∨ n - k' * (k' + 1) / 2 ≤ (Nat.nthRoot 3 n + 1) ^ 2) ∧
      (n - k' * (k' + 1) / 2 = 0 ∨ (n - k' * (k' + 1) / 2).Prime) := by
  unfold isEdgeWitness at h
  rw [icbrt_eq_nthRoot (by omega), isqrt_eq_sqrt (by omega)] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hk, ht⟩, hbound⟩, hside⟩, hpr⟩ := h
  refine ⟨k, hk, ht, hside, ?_⟩
  rcases hpr with ((h0 | h2) | hm) | ⟨hge, hcop⟩
  · exact Or.inl h0
  · right; rw [h2]; exact Nat.prime_two
  · right; exact smallPrimes_prime _ hm
  · right
    set r := n - k * (k + 1) / 2
    by_contra hnp
    let q := r.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : r ≠ 1)
    have hq_sq : q * q ≤ r := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < r) hnp
    have hq_lt : q < 1000 := by by_contra hge; push Not at hge; nlinarith
    have hq_dvd_prim : q ∣ prim1000 := by
      rw [prim1000_eq]
      rcases hq.eq_two_or_odd with h2 | ho
      · rw [h2]; exact dvd_mul_right 2 _
      · refine dvd_mul_of_dvd_right ?_ 2
        exact List.dvd_prod (smallPrimes_complete q hq hq_lt (by omega))
    have h3 : q ∣ Nat.gcd r prim1000 := Nat.dvd_gcd (Nat.minFac_dvd r) hq_dvd_prim
    rw [hcop] at h3
    exact hq.not_dvd_one h3

private lemma countAB_eq (n : Nat) (hn : n ≤ 1000000) :
    let K := ((8 * n + 1).sqrt - 1) / 2
    let r := fun k : ℕ => n - k * (k + 1) / 2
    let z := Nat.nthRoot 3 n
    let I := Finset.range (K + 1)
    let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
    let A := I.filter fun k => 2 ≤ r k ∧ n.sqrt.sqrt < (r k).minFac
    countAB n = (A.card, B.card) := by
  dsimp only
  have hz_le : Nat.nthRoot 3 n ≤ 101 := by
    by_contra hgt; push Not at hgt
    have h1 : 102 ^ 3 ≤ Nat.nthRoot 3 n ^ 3 := Nat.pow_le_pow_left hgt 3
    have h2 : Nat.nthRoot 3 n ^ 3 ≤ n := (Nat.le_nthRoot_iff (a := Nat.nthRoot 3 n) (b := n) (by decide : 3 ≠ 0)).mp le_rfl
    omega
  have hs_le : n.sqrt ≤ 1000 := by
    have h1 := Nat.sqrt_le' n
    by_contra hgt; push Not at hgt; nlinarith
  have hs4_le : n.sqrt.sqrt ≤ 101 := by
    have h2 := Nat.sqrt_le' n.sqrt
    by_contra hgt; push Not at hgt; nlinarith
  unfold countAB
  rw [icbrt_eq_nthRoot (by omega : n < 128 ^ 3),
      isqrt_eq_sqrt (by omega : 8 * n + 1 < 4096 ^ 2),
      isqrt_eq_sqrt (by omega : n < 4096 ^ 2),
      isqrt_eq_sqrt (by omega : n.sqrt < 4096 ^ 2)]
  have hfold : ∀ (ks : List Nat) (a0 b0 : Nat),
      ks.foldl (fun (ab : Nat × Nat) k =>
        let r := n - k * (k + 1) / 2
        if r < 2 then ab
        else (if Nat.gcd r (primorial n.sqrt.sqrt) == 1 then ab.1 + 1 else ab.1,
              if Nat.gcd r (primorial (Nat.nthRoot 3 n)) == 1 then ab.2 + 1 else ab.2)) (a0, b0) =
      (a0 + (ks.filter fun k => decide (2 ≤ n - k * (k + 1) / 2) && decide (n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac)).length,
       b0 + (ks.filter fun k => decide (2 ≤ n - k * (k + 1) / 2) && decide (Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac)).length) := by
    intro ks
    induction ks with
    | nil => intro a0 b0; simp
    | cons k ks ih =>
      intro a0 b0
      simp only [List.foldl_cons]
      by_cases hlt : n - k * (k + 1) / 2 < 2
      · rw [if_pos hlt, ih]
        simp [show ¬ (2 ≤ n - k * (k + 1) / 2) by omega]
      · rw [if_neg hlt]
        have h2 : 2 ≤ n - k * (k + 1) / 2 := by omega
        have hA_iff := gcd_primorial_iff (m := n - k * (k + 1) / 2) hs4_le h2
        have hB_iff := gcd_primorial_iff (m := n - k * (k + 1) / 2) hz_le h2
        by_cases hA : (Nat.gcd (n - k * (k + 1) / 2) (primorial n.sqrt.sqrt) == 1) = true <;>
        by_cases hB : (Nat.gcd (n - k * (k + 1) / 2) (primorial (Nat.nthRoot 3 n)) == 1) = true
        · have hA' := hA_iff.mp hA
          have hB' := hB_iff.mp hB
          have hfA : (decide (2 ≤ n - k * (k + 1) / 2) && decide (n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac)) = true := by simp [h2, hA']
          have hfB : (decide (2 ≤ n - k * (k + 1) / 2) && decide (Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac)) = true := by simp [h2, hB']
          rw [if_pos hA, if_pos hB, ih]
          simp only [List.filter_cons, hfA, hfB, ↓reduceIte, List.length_cons]
          congr 1 <;> omega
        · have hA' := hA_iff.mp hA
          have hB' : ¬ Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac := fun h => hB (hB_iff.mpr h)
          have hfA : (decide (2 ≤ n - k * (k + 1) / 2) && decide (n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac)) = true := by simp [h2, hA']
          have hfB : (decide (2 ≤ n - k * (k + 1) / 2) && decide (Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac)) = false := by
            rw [decide_eq_true h2, decide_eq_false hB']; rfl
          rw [if_pos hA, if_neg hB, ih]
          simp only [List.filter_cons, hfA, hfB, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          congr 1; omega
        · have hA' : ¬ n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac := fun h => hA (hA_iff.mpr h)
          have hB' := hB_iff.mp hB
          have hfA : (decide (2 ≤ n - k * (k + 1) / 2) && decide (n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac)) = false := by
            rw [decide_eq_true h2, decide_eq_false hA']; rfl
          have hfB : (decide (2 ≤ n - k * (k + 1) / 2) && decide (Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac)) = true := by simp [h2, hB']
          rw [if_neg hA, if_pos hB, ih]
          simp only [List.filter_cons, hfA, hfB, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          congr 1; omega
        · have hA' : ¬ n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac := fun h => hA (hA_iff.mpr h)
          have hB' : ¬ Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac := fun h => hB (hB_iff.mpr h)
          have hfA : (decide (2 ≤ n - k * (k + 1) / 2) && decide (n.sqrt.sqrt < (n - k * (k + 1) / 2).minFac)) = false := by
            rw [decide_eq_true h2, decide_eq_false hA']; rfl
          have hfB : (decide (2 ≤ n - k * (k + 1) / 2) && decide (Nat.nthRoot 3 n < (n - k * (k + 1) / 2).minFac)) = false := by
            rw [decide_eq_true h2, decide_eq_false hB']; rfl
          rw [if_neg hA, if_neg hB, ih]
          simp only [List.filter_cons, hfA, hfB, Bool.false_eq_true, ↓reduceIte]
  rw [hfold (List.range (((8 * n + 1).sqrt - 1) / 2 + 1)) 0 0]
  simp only [zero_add]
  congr 1
  · have hnd : (List.range (((8 * n + 1).sqrt - 1) / 2 + 1)).Nodup := List.nodup_range
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext k; simp
  · have hnd : (List.range (((8 * n + 1).sqrt - 1) / 2 + 1)).Nodup := List.nodup_range
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext k; simp

private lemma checkAB_sound {n : Nat} (hn : n ≤ 1000000) (h : checkAB n = true) :
    let K := ((8 * n + 1).sqrt - 1) / 2
    let r := fun k : ℕ => n - k * (k + 1) / 2
    let z := Nat.nthRoot 3 n
    let I := Finset.range (K + 1)
    let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
    let A := I.filter fun k => 2 ≤ r k ∧ n.sqrt.sqrt < (r k).minFac
    A.card < 2 * B.card := by
  unfold checkAB at h
  rw [countAB_eq n hn] at h
  simpa using h

private lemma checkChunk_sound {base w klo pbase pw : Nat} {expected : List Nat}
    (hcheck : ((((1 <<< w) - 1) &&& ((((1 <<< w) - 1) ^^^ coveredMask base w klo pbase pw))) == expected.foldl (fun a j => a ||| (1 <<< j)) 0) = true)
    (hpbase_odd : pbase % 2 = 1) (hpbase_ge : 1001 ≤ pbase)
    (hupper : pbase + 2 * pw ≤ 1000001) (hbase_even : base % 2 = 0)
    (hfit : base + 2 * (w - 1) - 1 ≤ pbase + 2 * (pw - 1)) (hw_pos : 0 < w)
    {n : Nat} (hlo : base ≤ n) (hhi : n < base + 2 * w) (heven : Even n)
    (hno_edge : ¬ ∃ k ≤ ((8 * n + 1).sqrt - 1) / 2, k * (k + 1) / 2 ≤ n ∧
      (k ≤ max 128 (2 * Nat.nthRoot 3 n) ∨ n - k * (k + 1) / 2 ≤ (Nat.nthRoot 3 n + 1) ^ 2) ∧
      (n - k * (k + 1) / 2 = 0 ∨ (n - k * (k + 1) / 2).Prime))
    (hklo : klo ≤ max 128 (2 * Nat.nthRoot 3 n)) :
    (n - base) / 2 ∈ expected := by
  set j := (n - base) / 2
  have hj_lt : j < w := by obtain ⟨t, ht⟩ := heven; omega
  have hn_eq : base + 2 * j = n := by obtain ⟨t, ht⟩ := heven; omega
  by_contra hnot
  have hexp_false : (expected.foldl (fun a x => a ||| (1 <<< x)) 0).testBit j = false := by
    have haux : ∀ (xs : List Nat) (acc : Nat), acc.testBit j = false → j ∉ xs →
        (xs.foldl (fun a x => a ||| (1 <<< x)) acc).testBit j = false := by
      intro xs
      induction xs with
      | nil => intro acc ha _; exact ha
      | cons x xs ih =>
        intro acc ha hnm
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun h => hnm (List.mem_cons_of_mem x h))
        rw [Nat.testBit_or, ha, show (1 : Nat) <<< x = 2 ^ x by simp [Nat.shiftLeft_eq],
          Nat.testBit_two_pow]
        have hne : x ≠ j := fun h => hnm (h ▸ List.mem_cons_self ..)
        simp [hne]
    exact haux expected 0 (by simp) hnot
  have hcov_false : (coveredMask base w klo pbase pw).testBit j = false := by
    by_contra htrue
    push Not at htrue
    have hct : (coveredMask base w klo pbase pw).testBit j = true := by
      cases hc : (coveredMask base w klo pbase pw).testBit j <;> simp_all
    obtain ⟨k, hk_le, ht_le, hpr⟩ := coveredMask_sound base w klo pbase pw j hpbase_odd hpbase_ge hupper hbase_even hfit hw_pos hj_lt hct
    rw [hn_eq] at ht_le hpr
    have hk_le_K : k ≤ ((8 * n + 1).sqrt - 1) / 2 := by
      have h1 : (2 * k + 1) ^ 2 ≤ 8 * n + 1 := by
        have h2 : k * (k + 1) ≤ 2 * n := by have hmul := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_succ_self k))); omega
        nlinarith
      have h3 : 2 * k + 1 ≤ (8 * n + 1).sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using h1)
      omega
    exact hno_edge ⟨k, hk_le_K, ht_le, Or.inl (hk_le.trans hklo), Or.inr hpr⟩
  simp only [beq_iff_eq] at hcheck
  have hbit := congrArg (fun m : Nat => m.testBit j) hcheck
  rw [hexp_false, Nat.testBit_and, Nat.testBit_xor,
    show (1 : Nat) <<< w = 2 ^ w by simp [Nat.shiftLeft_eq],
    Nat.testBit_two_pow_sub_one, hcov_false] at hbit
  have : decide (j < w) = true := by simpa using hj_lt
  rw [this] at hbit
  simp at hbit

def edgeB0 : List (Nat × Nat) := [(8128, 126), (8256, 128), (8646, 130), (8778, 130), (9180, 133), (9316, 134), (9730, 137), (9870, 140), (10296, 143), (10440, 144), (10878, 145), (11026, 148), (11476, 150), (11628, 152), (12090, 155), (12246, 154), (12720, 157), (12880, 160), (13366, 162), (13530, 164), (14028, 166), (14196, 168), (14706, 171), (14878, 172), (15400, 173), (15576, 176), (16110, 178), (16290, 178), (16836, 183), (17020, 182), (17058, 118), (17550, 118), (17578, 185), (17766, 188), (18336, 190), (18390, 118), (18528, 190), (19110, 193), (19306, 196), (19900, 197), (20100, 200), (20706, 203), (20910, 204), (21120, 202), (21528, 207), (21736, 208), (21750, 121), (22366, 209), (22578, 212), (23220, 215), (23436, 214), (24090, 219), (24310, 218), (24976, 222), (25200, 224), (25878, 226), (26106, 228), (26796, 229), (27028, 230), (27730, 235), (27966, 236), (28680, 238), (28920, 238), (29646, 243), (29890, 242), (30628, 247), (30876, 248), (31626, 250), (31878, 250), (32640, 253), (32896, 256), (33670, 259), (33930, 260), (34716, 262), (34980, 264), (35778, 267), (36046, 268), (36856, 269), (37128, 272), (37950, 275), (38118, 274), (38226, 276), (39060, 277), (39340, 280), (40186, 282), (40470, 284), (41328, 287), (41616, 288), (42486, 291), (42778, 292), (43660, 295), (43956, 296), (44850, 299), (45150, 298), (46038, 301), (46056, 303), (46360, 302), (47278, 305), (47586, 308), (48516, 310), (48828, 312), (49770, 315), (50086, 314), (51040, 319), (51360, 320), (52326, 323), (52650, 322), (53628, 325), (53956, 328), (54946, 329), (55278, 332), (56280, 335), (56616, 336), (57630, 337), (57970, 340), (58996, 343), (59340, 344), (60378, 346), (60726, 348), (61776, 349), (62128, 352), (63190, 353), (63546, 356), (64620, 358), (64980, 358), (66066, 363), (66430, 362), (67528, 365), (67896, 368), (69006, 371), (69378, 370), (70206, 370), (70500, 375), (70876, 374), (72010, 377), (72390, 380), (73536, 382), (73920, 384), (75078, 385), (75466, 388), (76636, 391), (77028, 392), (78210, 395), (78606, 396), (79800, 397), (80200, 400), (81406, 403), (81810, 404), (83028, 407), (83436, 408), (84666, 409), (85078, 410), (86320, 413), (86736, 416), (87990, 418), (88410, 418), (89676, 423), (90100, 424), (91378, 425), (91806, 428), (93096, 430), (93528, 430), (94830, 435), (95266, 436), (96580, 437), (97020, 440), (98346, 442), (98790, 442), (100128, 447), (100576, 448), (101926, 451), (102378, 452), (103740, 455), (104196, 454), (105570, 459), (106030, 458), (106896, 457), (107416, 462), (107880, 464), (109278, 466), (109746, 468), (111156, 469), (111628, 472), (113050, 475), (113526, 476), (114960, 478), (115440, 480), (115920, 478), (116886, 483), (117288, 481), (117370, 482), (118828, 486), (119316, 488), (120786, 490), (121278, 490), (122760, 495), (123256, 494), (124750, 497), (125250, 500), (126756, 502), (127200, 502), (127260, 504), (128778, 505), (129286, 508), (130356, 505), (130816, 509), (131328, 512), (132870, 515), (133386, 514), (134940, 519), (135460, 518), (137026, 522), (137550, 524), (139128, 527), (139656, 528), (139860, 526), (141246, 529), (141778, 530), (143380, 533), (143916, 536), (145530, 539), (146070, 540), (146958, 541), (147696, 543), (148240, 542), (149878, 545), (150426, 548), (152076, 551), (152628, 550), (153636, 550), (154290, 553), (154846, 556), (156520, 557), (157080, 560), (158766, 562), (159330, 564), (161028, 567), (161596, 568), (163306, 570), (163878, 572), (165600, 575), (165726, 574), (166176, 574), (167580, 577), (167910, 579), (168490, 580), (170236, 583), (170820, 584), (172230, 586), (172578, 586), (173166, 588), (174936, 589), (175528, 592), (175896, 589), (177310, 595), (177906, 596), (179700, 598), (180300, 600), (182106, 603), (182710, 604), (182808, 601), (184528, 605), (185136, 608), (186966, 611), (187578, 610), (189420, 613), (190036, 614), (191890, 617), (192510, 620), (194376, 623), (195000, 624), (195966, 622), (196878, 627), (197506, 628), (199396, 630), (200028, 632), (201930, 635), (202566, 636), (203796, 637), (204480, 637), (205120, 638), (207046, 642), (207690, 644), (209628, 646), (210276, 648), (212226, 649), (212878, 650), (213066, 649), (214840, 655), (215496, 656), (217080, 658), (217470, 658), (218130, 658), (219180, 661), (220116, 663), (220780, 662), (221190, 661), (222778, 667), (223446, 668), (225456, 671), (226128, 672), (228150, 675), (228826, 676), (230860, 679), (231540, 680), (233586, 682), (233766, 682), (234270, 682), (234930, 682), (236328, 685), (237016, 688), (239086, 689), (239778, 692), (241860, 695), (242556, 696), (244650, 699), (245350, 698), (247456, 703), (248160, 704), (250278, 707), (250986, 708), (252336, 709), (253116, 711), (253828, 710), (255970, 713), (256686, 716), (258840, 718), (259560, 718), (260760, 721), (261726, 723), (261744, 718), (261990, 721), (262450, 722), (264628, 725), (265356, 728), (267546, 731), (268278, 732), (269856, 730), (270480, 735), (271216, 734), (273430, 738), (274170, 740), (275946, 130), (276396, 742), (277140, 742), (279378, 745), (280126, 748), (280416, 745), (280686, 130), (281556, 745), (282376, 750), (283128, 752), (285096, 130), (285390, 755), (286146, 754), (286266, 130), (287106, 130), (288420, 759), (288918, 754), (289180, 760), (291466, 763), (292230, 764), (293940, 766), (294528, 767), (295296, 768), (297300, 766), (297606, 771), (298378, 770), (300700, 773), (301476, 776), (302310, 133), (303810, 779), (304590, 778), (306936, 783), (307720, 782), (310078, 786), (310866, 788)]
def edgeB1 : List (Nat × Nat) := [(313236, 791), (314028, 790), (316410, 795), (317206, 796), (319600, 797), (320400, 800), (322806, 803), (323610, 802), (326028, 805), (326836, 808), (328506, 805), (329266, 809), (330078, 812), (332520, 815), (333336, 816), (335790, 817), (336610, 820), (339076, 822), (339900, 824), (342378, 826), (343206, 828), (345696, 831), (346528, 830), (349030, 833), (349866, 836), (352380, 838), (353220, 840), (354168, 841), (355746, 843), (356590, 844), (359128, 845), (359976, 848), (362526, 851), (363246, 850), (363378, 852), (365940, 853), (366796, 856), (369370, 858), (370230, 860), (372396, 862), (372816, 862), (373680, 864), (376278, 865), (377146, 868), (377916, 865), (379476, 865), (379756, 869), (380628, 872), (383250, 875), (383526, 874), (384126, 876), (386016, 877), (386760, 879), (386766, 874), (387640, 878), (390286, 882), (391170, 884), (391236, 145), (393828, 886), (394716, 888), (397386, 891), (398278, 890), (400960, 893), (401856, 896), (404550, 899), (405156, 145), (405450, 900), (408156, 903), (409060, 904), (410130, 901), (411778, 906), (412686, 908), (415416, 910), (416328, 910), (419070, 915), (419986, 914), (422740, 918), (423660, 920), (426426, 923), (427350, 922), (427416, 922), (430128, 927), (431056, 928), (433846, 929), (434778, 932), (437580, 935), (438516, 934), (439176, 934), (441150, 937), (441330, 937), (442270, 938), (443790, 937), (445096, 943), (446040, 944), (448878, 946), (449190, 946), (449826, 948), (451038, 949), (452376, 949), (452676, 949), (453628, 952), (456490, 955), (457038, 154), (457446, 956), (460320, 959), (461280, 960), (463440, 958), (464166, 963), (464670, 958), (465130, 964), (466476, 154), (468028, 965), (468270, 961), (468996, 968), (471906, 970), (472878, 972), (475800, 973), (476776, 974), (479710, 979), (480690, 980), (483636, 982), (484620, 984), (485046, 982), (487116, 982), (487578, 985), (488566, 988), (488796, 982), (491536, 990), (492528, 992), (495510, 995), (496506, 996), (499500, 997), (500500, 998), (503506, 1003), (504510, 1004), (507528, 1007), (507990, 157), (508536, 1008), (511566, 1011), (511668, 1006), (512578, 1012), (515620, 1013), (516636, 1016), (519690, 1018), (520710, 1018), (521580, 1018), (523776, 1023), (524800, 1024), (527878, 1025), (528906, 1028), (531996, 1030), (533028, 1030), (535470, 1033), (536130, 1033), (537166, 1036), (540280, 1038), (541320, 1040), (544446, 1043), (545490, 1042), (548628, 1047), (549676, 1048), (552826, 1050), (553878, 1052), (557040, 1055), (558096, 1054), (561270, 1059), (562330, 1060), (565516, 1062), (566580, 1064), (569778, 1067), (570846, 1068), (571956, 1069), (574056, 1069), (575128, 1070), (576966, 1069), (578350, 1075), (578760, 166), (579426, 1076), (582660, 1079), (583740, 1080), (586986, 1083), (588070, 1084), (591328, 1086), (592416, 1088), (595686, 1090), (596778, 1092), (600060, 1095), (601156, 1096), (601800, 1093), (604450, 1099), (605550, 1100), (608856, 1102), (609960, 1102), (611430, 1102), (613278, 1105), (613806, 1102), (614386, 1108), (617716, 1109), (618828, 1112), (622170, 1115), (623286, 1116), (626640, 1117), (627264, 1117), (627760, 1118), (631126, 1122), (632250, 1124), (635628, 1127), (636756, 1128), (640146, 1131), (641070, 1126), (641278, 1132), (644680, 1133), (645816, 1136), (649230, 1139), (650070, 1138), (650370, 1140), (653796, 1143), (654940, 1142), (658378, 1145), (659526, 1148), (662976, 1150), (663198, 1150), (664128, 1152), (667590, 1153), (668746, 1154), (672220, 1159), (673380, 1160), (676866, 1162), (678030, 1164), (681528, 1165), (682696, 1168), (686206, 1169), (687378, 1172), (690900, 1175), (692076, 1174), (695610, 1177), (696790, 1180), (699570, 1177), (700336, 1183), (701520, 1184), (705078, 1186), (706266, 1188), (709566, 1189), (709836, 1189), (709896, 1189), (711028, 1190), (712986, 1189), (714610, 1193), (715806, 1196), (719400, 1199), (720600, 1198), (724206, 1203), (725130, 1201), (725410, 1204), (729028, 1207), (730236, 1208), (732666, 1210), (733866, 1211), (735078, 1210), (738720, 1215), (739936, 1216), (743590, 1217), (744810, 1220), (748476, 1222), (749700, 1222), (753378, 1227), (754606, 1228), (755196, 1225), (755940, 181), (756570, 181), (758296, 1230), (759528, 1232), (763230, 1235), (764466, 1236), (768180, 1237), (769420, 1240), (773146, 1243), (774390, 1244), (778128, 1247), (779376, 1248), (783126, 1251), (784378, 1250), (787116, 1249), (788140, 1255), (789396, 1256), (793170, 1258), (794430, 1260), (798216, 1263), (799480, 1264), (803278, 1267), (804546, 1268), (808356, 1271), (809628, 1270), (813450, 1273), (814726, 1274), (818560, 1277), (819840, 1280), (823686, 1282), (824970, 1284), (828828, 1287), (829650, 1282), (830116, 1288), (833986, 1290), (835278, 1292), (839160, 1295), (840456, 1294), (844350, 1299), (845650, 1300), (849556, 1302), (850860, 1304), (854778, 1306), (856086, 1308), (860016, 1309), (861328, 1312), (865270, 1315), (866586, 1316), (870540, 1318), (871860, 1320), (873378, 1318), (875826, 1323), (877150, 1322), (877920, 1318), (881128, 1326), (882456, 1328), (886446, 1331), (887778, 1330), (891780, 1335), (893116, 1334), (897130, 1337), (898470, 1340), (902496, 1343), (903840, 1342), (905646, 1342), (905772, 1345), (906744, 1342), (907878, 1345), (909226, 1348), (913276, 1351), (914628, 1352), (918690, 1355), (920046, 1354), (921420, 1357), (923418, 193), (924120, 1359), (925480, 1358), (926136, 1357), (926850, 193), (929286, 1357), (929566, 1363), (930930, 1364), (935028, 1366), (936396, 1368), (940506, 1369), (941878, 1372), (946000, 1373), (947376, 1376), (951510, 1379), (952020, 1378), (952890, 1380), (957036, 1383), (958420, 1382), (962578, 1387), (963966, 1388), (968136, 1391), (969528, 1392), (973710, 1393), (975106, 1394), (976020, 1393), (979300, 1397), (980700, 1400), (984906, 1403), (986310, 1404), (990528, 1407), (991536, 1405), (991936, 1408), (996166, 1411), (997578, 1412)]
private lemma edgeB0_ok : edgeB0.all (fun p => isEdgeWitness p.1 p.2) = true := by decide +kernel
private lemma edgeB1_ok : edgeB1.all (fun p => isEdgeWitness p.1 p.2) = true := by decide +kernel

def trueB0 : List Nat := [40926, 45906, 47466, 48324, 55290, 61236, 62520, 63966, 64296, 66186, 66726, 68376, 72450, 72906, 83736, 88956, 91266, 92826, 94416, 98976, 100290, 106800, 107520, 109110, 111450, 117216, 118770, 119706, 121080, 125580, 126888, 128010, 129930, 131274, 131526, 134970, 136086, 139608, 143454, 144606]
private lemma trueOk0 : trueB0.all checkAB = true := by decide +kernel
def trueB1 : List Nat := [148704, 157206, 161850, 161946, 162216, 166050, 166566, 169830, 171510, 171876, 178230, 179790, 182406, 185130, 187596, 188100, 189738, 189786, 190806, 193908, 194334, 197940, 198396, 201516, 207336, 208440, 209406, 212766, 212850, 214980, 216090, 216468, 218826, 221286, 221430, 222666, 223866, 224136, 229446, 231168]
private lemma trueOk1 : trueB1.all checkAB = true := by decide +kernel
def trueB2 : List Nat := [231246, 231798, 232476, 233628, 237156, 238986, 239346, 243030, 245388, 245658, 246060, 248130, 249546, 252036, 254166, 254646, 256530, 257586, 258006, 260946, 261996, 264036, 267156, 267618, 268170, 269550, 271476, 276466, 276990, 281016, 283920, 285420, 286770, 286980, 290610, 291906, 292008, 294450, 299040, 299298]
private lemma trueOk2 : trueB2.all checkAB = true := by decide +kernel
def trueB3 : List Nat := [299580, 301140, 301470, 303456, 304410, 307056, 309156, 311676, 314562, 315276, 321408, 329616, 333840, 338850, 340350, 340476, 344400, 344470, 346866, 356070, 356280, 356700, 357960, 359040, 360300, 360426, 361236, 361290, 361620, 363090, 367356, 371580, 371868, 373968, 376260, 379140, 379620, 379926, 380016, 380856]
private lemma trueOk3 : trueB3.all checkAB = true := by decide +kernel
def trueB4 : List Nat := [384576, 388710, 394488, 400428, 402720, 403266, 408180, 408990, 410256, 410406, 412986, 422106, 423030, 426510, 431556, 433380, 434610, 435480, 439320, 443430, 450306, 452316, 454620, 456450, 460866, 466896, 468930, 473970, 479010, 483066, 483138, 485370, 509190, 515070, 530160, 531180, 534360, 540060, 543810, 548166]
private lemma trueOk4 : trueB4.all checkAB = true := by decide +kernel
def trueB5 : List Nat := [552510, 553470, 554736, 554796, 563706, 573840, 575046, 591606, 593820, 604500, 604506, 607170, 609720, 610116, 610536, 614356, 614706, 619620, 628596, 629826, 637260, 640290, 640806, 641250, 660570, 662070, 671616, 672948, 672990, 673800, 676236, 678510, 688290, 691230, 701142, 701688, 702474, 712086, 715716, 719706]
private lemma trueOk5 : trueB5.all checkAB = true := by decide +kernel
def trueB6 : List Nat := [721596, 721680, 728448, 736596, 737058, 739350, 749400, 752940, 753360, 761190, 774516, 790686, 794676, 804156, 820116, 836430, 846966, 853020, 854430, 856320, 875976, 882246, 890838, 899298, 902616, 911100, 913080, 915888, 920580, 934992, 936300, 939786, 949476, 951000, 958356, 963360, 965100, 976566, 983646, 993150]
private lemma trueOk6 : trueB6.all checkAB = true := by decide +kernel

private def exp0 : List Nat := [63, 127, 322, 388, 589, 657, 864, 934, 1147, 1219, 1438, 1512, 1737, 1813, 2044, 2122, 2359, 2439, 2682, 2764, 3013, 3097, 3352, 3438, 3699, 3787, 4054, 4144, 4417, 4509, 4528, 4774, 4788, 4882, 5167, 5194, 5263, 5554, 5652, 5949, 6049, 6352, 6454, 6559, 6763, 6867, 6874, 7182, 7288, 7609, 7717, 8044, 8154, 8487, 8599, 8938, 9052, 9397, 9513, 9864, 9982]
private lemma ok0 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 8002 10000 117 1099 13451))) == exp0.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp1 : List Nat := [339, 459, 822, 944, 1313, 1437, 1812, 1938, 2319, 2447, 2834, 2964, 3357, 3489, 3888, 4022, 4427, 4563, 4974, 5058, 5112, 5529, 5669, 6092, 6234, 6462, 6663, 6807, 7242, 7388, 7829, 7977, 8424, 8574, 8952, 9018, 9027, 9179, 9638, 9732, 9792]
private lemma ok1 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 28002 10000 128 19745 14128))) == exp1.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp2 : List Nat := [161, 257, 413, 884, 1042, 1519, 1679, 2162, 2324, 2813, 2977, 3472, 3638, 3644, 4139, 4307, 4814, 4984, 5497, 5669, 6188, 6362, 6617, 6887, 7063, 7259, 7594, 7772, 7982, 8147, 8309, 8489, 9032, 9092, 9214, 9362, 9763, 9947]
private lemma ok2 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 48002 10000 128 39745 14128))) == exp2.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp3 : List Nat := [187, 502, 688, 1102, 1249, 1437, 2004, 2194, 2224, 2452, 2767, 2959, 3538, 3732, 4317, 4513, 5104, 5302, 5899, 6099, 6702, 6904, 7513, 7717, 7867, 8332, 8538, 9159, 9367, 9994]
private lemma ok3 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 68002 10000 128 59745 14128))) == exp3.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp4 : List Nat := [204, 477, 837, 1049, 1632, 1688, 1902, 2412, 2547, 2763, 3207, 3414, 3632, 4289, 4509, 5172, 5394, 5487, 6063, 6144, 6287, 6962, 7188, 7869, 8097, 8784, 9014, 9399, 9447, 9707, 9759, 9939]
private lemma ok4 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 88002 10000 128 79745 14128))) == exp4.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp5 : List Nat := [554, 638, 872, 1577, 1724, 1813, 2524, 2762, 3479, 3719, 3959, 4442, 4607, 4643, 4684, 5384, 5413, 5657, 5852, 6392, 6539, 6638, 7379, 7627, 8374, 8624, 8789, 9377, 9443, 9599, 9629]
private lemma ok5 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 108002 10000 128 99745 14128))) == exp5.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp6 : List Nat := [4, 388, 642, 964, 1177, 1407, 1636, 1663, 1762, 2434, 2692, 3469, 3484, 3729, 4042, 4512, 4774, 5563, 5803, 5827, 5929, 6622, 6888, 7689, 7726, 7957, 8302, 8764, 9034, 9478, 9847]
private lemma ok6 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 128002 10000 128 119745 14128))) == exp6.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp7 : List Nat := [119, 351, 938, 1212, 2037, 2313, 2817, 3144, 3422, 4259, 4539, 4602, 5382, 5664, 6513, 6797, 6924, 6972, 7107, 7652, 7938, 8799, 8862, 9024, 9087, 9282, 9789, 9954]
private lemma ok7 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 148002 10000 128 139745 14128))) == exp7.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp8 : List Nat := [244, 914, 1117, 1409, 1754, 1937, 2114, 2288, 2582, 3467, 3763, 3947, 4654, 4952, 5114, 5849, 5894, 6149, 7052, 7202, 7354, 7403, 8263, 8564, 8567, 9482, 9788, 9797]
private lemma ok8 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 168002 10000 128 159745 14128))) == exp8.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp9 : List Nat := [49, 709, 868, 892, 1017, 1402, 1944, 2254, 2953, 3166, 3187, 3499, 3982, 4438, 4752, 4969, 5197, 5697, 6013, 6757, 6964, 7282, 7897, 8239, 8559, 9522, 9667, 9844]
private lemma ok9 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 188002 10000 128 179745 14128))) == exp9.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp10 : List Nat := [219, 702, 813, 1137, 2112, 2382, 2424, 2438, 2532, 3419, 3489, 3747, 4044, 4233, 4539, 4734, 5064, 5412, 5589, 6057, 6389, 6594, 6642, 6714, 7332, 7388, 7722, 7932, 8067, 8727, 9063]
private lemma ok10 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 208002 10000 128 199745 14128))) == exp10.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp11 : List Nat := [74, 412, 722, 1429, 1583, 1622, 1769, 1898, 2237, 2792, 2813, 2882, 3134, 3464, 4163, 4507, 4577, 5492, 5542, 5672, 5888, 6929, 7277, 7514, 8324, 8674, 8693, 8828, 9029, 9727]
private lemma ok11 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 228002 10000 128 219745 14128))) == exp11.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp12 : List Nat := [64, 79, 772, 1138, 1492, 2017, 2167, 2557, 2913, 3082, 3322, 3984, 4264, 4342, 4792, 5002, 5419, 5779, 6379, 6472, 6862, 6871, 6994, 6997, 7224, 8017, 8313, 8677, 9577, 9772, 9808]
private lemma ok12 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 248002 10000 128 239745 14128))) == exp12.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp13 : List Nat := [84, 138, 774, 927, 1239, 1607, 1737, 2714, 3084, 3972, 4197, 4232, 4494, 4569, 5688, 6062, 6207, 6342, 6507, 6777, 7187, 7563, 7959, 8547, 8694, 8709, 9072, 9132, 9384, 9489, 9552]
private lemma ok13 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 268002 10000 128 259745 14128))) == exp13.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp14 : List Nat := [209, 458, 589, 1304, 1732, 1952, 2003, 2114, 2969, 3224, 3263, 3647, 4649, 4802, 5188, 5519, 5648, 5789, 6349, 6569, 6734, 6737, 7154, 7727, 7904, 8204, 8294, 9467, 9527, 9859]
private lemma ok14 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 288002 10000 132 279223 14389))) == exp14.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp15 : List Nat := [577, 1038, 1432, 1837, 2617, 3013, 3280, 3637, 4204, 4602, 5799, 6199, 6703, 7402, 7804, 9013, 9417]
private lemma ok15 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 308002 10000 134 298957 14522))) == exp15.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp16 : List Nat := [252, 632, 807, 1038, 2259, 2667, 2919, 3894, 4304, 5424, 5537, 5949, 6174, 6237, 7188, 7602, 8199, 8234, 8847, 9263, 9432]
private lemma ok16 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 328002 10000 136 318685 14658))) == exp16.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp17 : List Nat := [514, 932, 2189, 2609, 3083, 3872, 4034, 4139, 4294, 4349, 4979, 5519, 5563, 5987, 6149, 6212, 6617, 6644, 6809, 7262, 7544, 7622, 7688, 8969, 9397, 9677]
private lemma ok17 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 348002 10000 140 338131 14935))) == exp17.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp18 : List Nat := [684, 1114, 1789, 1933, 2197, 2407, 2839, 2983, 4129, 4138, 4572, 4957, 5569, 5737, 5809, 5877, 5962, 6007, 6313, 6427, 7624, 7762, 8062, 8287, 9007, 9379, 9382, 9819]
private lemma ok18 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 368002 10000 142 357849 15076))) == exp18.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp19 : List Nat := [354, 1142, 1584, 1617, 2913, 3243, 3357, 4692, 5138, 6213, 6479, 6927, 7359, 7632, 8274, 8577, 8724]
private lemma ok19 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 388002 10000 144 377561 15220))) == exp19.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp20 : List Nat := [77, 89, 494, 529, 1064, 1127, 1202, 1888, 2342, 2492, 3707, 4163, 5534, 5992, 7052, 7369, 7514, 7829, 9212, 9254, 9674, 9707]
private lemma ok20 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 408002 10000 148 396975 15513))) == exp20.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp21 : List Nat := [1063, 1527, 1777, 2689, 2922, 3304, 3388, 3739, 4789, 5257, 5587, 5659, 6574, 6664, 7134, 7714, 7894, 8547, 9019]
private lemma ok21 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 428002 10000 150 416677 15662))) == exp21.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp22 : List Nat := [438, 594, 912, 1152, 1518, 2157, 2187, 2337, 2813, 3309, 4224, 4244, 4518, 4722, 6159, 6432, 6639, 7719, 8082, 8334, 8564, 9237, 9447]
private lemma ok22 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 448002 10000 152 436373 15814))) == exp22.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp23 : List Nat := [13, 134, 464, 497, 1952, 2438, 2984, 3899, 4387, 5504, 5854, 6344, 7532, 7568, 7817, 8309, 8522, 8684, 9557, 9788]
private lemma ok23 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 468002 10000 154 456067 15967))) == exp23.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp24 : List Nat := [282, 397, 1767, 2263, 3754, 4252, 5749, 6249, 7752, 8254, 9763, 9994]
private lemma ok24 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 488002 10000 156 475755 16123))) == exp24.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp25 : List Nat := [267, 594, 1782, 1833, 2288, 3534, 3809, 4317, 5844, 6354, 6789, 7887, 8399, 9938]
private lemma ok25 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 508002 10000 158 495441 16280))) == exp25.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp26 : List Nat := [452, 1079, 1589, 1997, 2513, 3179, 3734, 4064, 4582, 6029, 6139, 6659, 7904, 8222, 8744]
private lemma ok26 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 528002 10000 160 515121 16440))) == exp26.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp27 : List Nat := [82, 313, 837, 2254, 2412, 2734, 2938, 3367, 3397, 4519, 5047, 6634, 7164, 7852, 8757, 9289]
private lemma ok27 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 548002 10000 162 534799 16601))) == exp27.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp28 : List Nat := [888, 1422, 1977, 2919, 3027, 3522, 3563, 4482, 5174, 5379, 5712, 7329, 7869, 9492]
private lemma ok28 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 568002 10000 164 554471 16765))) == exp28.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp29 : List Nat := [34, 1663, 1802, 2207, 2909, 3842, 4388, 6029, 6577, 6899, 8224, 8249, 8252, 8774, 9584]
private lemma ok29 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 588002 10000 166 574141 16930))) == exp29.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp30 : List Nat := [427, 859, 979, 1057, 1267, 1714, 2638, 2902, 3177, 3192, 3352, 4857, 5413, 5809, 7084, 7642, 9319, 9631, 9879]
private lemma ok30 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 608002 10000 168 593805 17098))) == exp30.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp31 : List Nat := [297, 912, 1562, 2124, 3813, 4377, 4629, 6072, 6144, 6402, 6534, 6624, 6638, 8339, 8907]
private lemma ok31 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 628002 10000 170 613467 17267))) == exp31.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp32 : List Nat := [614, 1034, 1184, 2897, 3469, 5188, 5762, 6284, 7034, 7487, 7598, 8063, 9794]
private lemma ok32 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 648002 10000 172 633123 17439))) == exp32.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp33 : List Nat := [372, 1807, 2109, 2473, 2494, 2689, 2899, 4117, 4432, 5014, 5254, 6763, 7347, 9102, 9688]
private lemma ok33 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 668002 10000 174 652777 17612))) == exp33.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp34 : List Nat := [144, 1449, 1614, 2037, 3804, 4394, 5784, 6167, 6570, 6759, 6843, 7236, 8538, 9132]
private lemma ok34 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 688002 10000 176 672425 17788))) == exp34.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp35 : List Nat := [782, 917, 947, 1513, 2042, 2492, 3304, 3857, 3902, 5699, 5852, 6299, 6797, 6839, 8102, 8564, 8704]
private lemma ok35 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 708002 10000 178 692071 17965))) == exp35.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp36 : List Nat := [223, 513, 1117, 2332, 2932, 3538, 4297, 4528, 5359, 5674, 5967, 7794, 8404]
private lemma ok36 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 728002 10000 178 712071 17965))) == exp36.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp37 : List Nat := [237, 699, 849, 2469, 2679, 2688, 3302, 3597, 3969, 4284, 5147, 5763, 6594, 7614, 8232]
private lemma ok37 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 748002 10000 180 731711 18145))) == exp37.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp38 : List Nat := [89, 709, 2572, 3194, 3257, 5063, 5687, 7562, 8188, 9557]
private lemma ok38 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 768002 10000 182 751349 18326))) == exp38.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp39 : List Nat := [69, 697, 1342, 2584, 3214, 3337, 5107, 5739, 7638, 8077, 8272]
private lemma ok39 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 788002 10000 184 770981 18510))) == exp39.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp40 : List Nat := [177, 813, 2724, 3362, 5279, 5919, 6057, 7842, 8484]
private lemma ok40 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 808002 10000 186 790611 18695))) == exp40.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp41 : List Nat := [413, 824, 1057, 2992, 3638, 4214, 5579, 6227, 8174, 8824, 9482]
private lemma ok41 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 828002 10000 186 810611 18695))) == exp41.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp42 : List Nat := [777, 1429, 2509, 3214, 3388, 4042, 4159, 6007, 6663, 8634, 9292]
private lemma ok42 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 848002 10000 188 830235 18883))) == exp42.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp43 : List Nat := [1269, 1929, 2688, 3912, 3987, 4574, 4959, 6563, 7122, 7227, 9222, 9888]
private lemma ok43 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 868002 10000 190 849857 19072))) == exp43.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp44 : List Nat := [1418, 1889, 2557, 4564, 5234, 5648, 7247, 7307, 7919, 8822, 8885, 9371, 9938]
private lemma ok44 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 888002 10000 192 869473 19264))) == exp44.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp45 : List Nat := [612, 1549, 2539, 2637, 3313, 3943, 5344, 6022, 6289, 6709, 7708, 8059, 8739, 9067, 9424]
private lemma ok45 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 908002 10000 192 889473 19264))) == exp45.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp46 : List Nat := [642, 782, 1464, 3495, 3513, 4149, 4197, 5892, 6252, 6938, 8999, 9687]
private lemma ok46 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 928002 10000 194 909087 19457))) == exp46.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp47 : List Nat := [737, 1499, 1754, 2009, 2444, 4517, 5177, 5209, 7288, 7679, 7982, 8549]
private lemma ok47 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 948002 10000 196 928695 19653))) == exp47.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp48 : List Nat := [67, 763, 2854, 3552, 4009, 4282, 5649, 6349, 7822, 8452, 9154]
private lemma ok48 : ((((1 <<< 10000) - 1) &&& ((((1 <<< 10000) - 1) ^^^ coveredMask 968002 10000 196 948695 19653))) == exp48.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel
private def exp49 : List Nat := [1263, 1767, 1967, 2574, 4082, 4788]
private lemma ok49 : ((((1 <<< 6000) - 1) &&& ((((1 <<< 6000) - 1) ^^^ coveredMask 988002 6000 198 968301 15850))) == exp49.foldl (fun a j => a ||| (1 <<< j)) 0) = true := by decide +kernel

private def isCoveredN (n : Nat) : Bool :=
  edgeB0.any (fun p => p.1 == n) || edgeB1.any (fun p => p.1 == n) ||
  trueB0.contains n ||
  trueB1.contains n ||
  trueB2.contains n ||
  trueB3.contains n ||
  trueB4.contains n ||
  trueB5.contains n ||
  trueB6.contains n

private lemma isCoveredN_sound {n : Nat} (hn : n ≤ 1000000) (h : isCoveredN n = true)
    (hno_edge : ¬ ∃ k ≤ ((8 * n + 1).sqrt - 1) / 2, k * (k + 1) / 2 ≤ n ∧
      (k ≤ max 128 (2 * Nat.nthRoot 3 n) ∨ n - k * (k + 1) / 2 ≤ (Nat.nthRoot 3 n + 1) ^ 2) ∧
      (n - k * (k + 1) / 2 = 0 ∨ (n - k * (k + 1) / 2).Prime)) :
    let K := ((8 * n + 1).sqrt - 1) / 2
    let r := fun k : ℕ => n - k * (k + 1) / 2
    let z := Nat.nthRoot 3 n
    let I := Finset.range (K + 1)
    let B := I.filter fun k => 2 ≤ r k ∧ z < (r k).minFac
    let A := I.filter fun k => 2 ≤ r k ∧ n.sqrt.sqrt < (r k).minFac
    A.card < 2 * B.card := by
  unfold isCoveredN at h
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with (((((((h0 | h1) | ht0) | ht1) | ht2) | ht3) | ht4) | ht5) | ht6
  · obtain ⟨⟨m, k⟩, hm, rfl⟩ := h0
    exact (hno_edge (isEdgeWitness_sound hn ((List.all_eq_true.mp edgeB0_ok) (m, k) hm))).elim
  · obtain ⟨⟨m, k⟩, hm, rfl⟩ := h1
    exact (hno_edge (isEdgeWitness_sound hn ((List.all_eq_true.mp edgeB1_ok) (m, k) hm))).elim
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk0) n ht0)
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk1) n ht1)
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk2) n ht2)
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk3) n ht3)
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk4) n ht4)
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk5) n ht5)
  · exact checkAB_sound hn ((List.all_eq_true.mp trueOk6) n ht6)

private lemma expOk0 : exp0.all (fun j => isCoveredN (8002 + 2 * j)) = true := by decide +kernel
private lemma expOk1 : exp1.all (fun j => isCoveredN (28002 + 2 * j)) = true := by decide +kernel
private lemma expOk2 : exp2.all (fun j => isCoveredN (48002 + 2 * j)) = true := by decide +kernel
private lemma expOk3 : exp3.all (fun j => isCoveredN (68002 + 2 * j)) = true := by decide +kernel
private lemma expOk4 : exp4.all (fun j => isCoveredN (88002 + 2 * j)) = true := by decide +kernel
private lemma expOk5 : exp5.all (fun j => isCoveredN (108002 + 2 * j)) = true := by decide +kernel
private lemma expOk6 : exp6.all (fun j => isCoveredN (128002 + 2 * j)) = true := by decide +kernel
private lemma expOk7 : exp7.all (fun j => isCoveredN (148002 + 2 * j)) = true := by decide +kernel
private lemma expOk8 : exp8.all (fun j => isCoveredN (168002 + 2 * j)) = true := by decide +kernel
private lemma expOk9 : exp9.all (fun j => isCoveredN (188002 + 2 * j)) = true := by decide +kernel
private lemma expOk10 : exp10.all (fun j => isCoveredN (208002 + 2 * j)) = true := by decide +kernel
private lemma expOk11 : exp11.all (fun j => isCoveredN (228002 + 2 * j)) = true := by decide +kernel
private lemma expOk12 : exp12.all (fun j => isCoveredN (248002 + 2 * j)) = true := by decide +kernel
private lemma expOk13 : exp13.all (fun j => isCoveredN (268002 + 2 * j)) = true := by decide +kernel
private lemma expOk14 : exp14.all (fun j => isCoveredN (288002 + 2 * j)) = true := by decide +kernel
private lemma expOk15 : exp15.all (fun j => isCoveredN (308002 + 2 * j)) = true := by decide +kernel
private lemma expOk16 : exp16.all (fun j => isCoveredN (328002 + 2 * j)) = true := by decide +kernel
private lemma expOk17 : exp17.all (fun j => isCoveredN (348002 + 2 * j)) = true := by decide +kernel
private lemma expOk18 : exp18.all (fun j => isCoveredN (368002 + 2 * j)) = true := by decide +kernel
private lemma expOk19 : exp19.all (fun j => isCoveredN (388002 + 2 * j)) = true := by decide +kernel
private lemma expOk20 : exp20.all (fun j => isCoveredN (408002 + 2 * j)) = true := by decide +kernel
private lemma expOk21 : exp21.all (fun j => isCoveredN (428002 + 2 * j)) = true := by decide +kernel
private lemma expOk22 : exp22.all (fun j => isCoveredN (448002 + 2 * j)) = true := by decide +kernel
private lemma expOk23 : exp23.all (fun j => isCoveredN (468002 + 2 * j)) = true := by decide +kernel
private lemma expOk24 : exp24.all (fun j => isCoveredN (488002 + 2 * j)) = true := by decide +kernel
private lemma expOk25 : exp25.all (fun j => isCoveredN (508002 + 2 * j)) = true := by decide +kernel
private lemma expOk26 : exp26.all (fun j => isCoveredN (528002 + 2 * j)) = true := by decide +kernel
private lemma expOk27 : exp27.all (fun j => isCoveredN (548002 + 2 * j)) = true := by decide +kernel
private lemma expOk28 : exp28.all (fun j => isCoveredN (568002 + 2 * j)) = true := by decide +kernel
private lemma expOk29 : exp29.all (fun j => isCoveredN (588002 + 2 * j)) = true := by decide +kernel
private lemma expOk30 : exp30.all (fun j => isCoveredN (608002 + 2 * j)) = true := by decide +kernel
private lemma expOk31 : exp31.all (fun j => isCoveredN (628002 + 2 * j)) = true := by decide +kernel
private lemma expOk32 : exp32.all (fun j => isCoveredN (648002 + 2 * j)) = true := by decide +kernel
private lemma expOk33 : exp33.all (fun j => isCoveredN (668002 + 2 * j)) = true := by decide +kernel
private lemma expOk34 : exp34.all (fun j => isCoveredN (688002 + 2 * j)) = true := by decide +kernel
private lemma expOk35 : exp35.all (fun j => isCoveredN (708002 + 2 * j)) = true := by decide +kernel
private lemma expOk36 : exp36.all (fun j => isCoveredN (728002 + 2 * j)) = true := by decide +kernel
private lemma expOk37 : exp37.all (fun j => isCoveredN (748002 + 2 * j)) = true := by decide +kernel
private lemma expOk38 : exp38.all (fun j => isCoveredN (768002 + 2 * j)) = true := by decide +kernel
private lemma expOk39 : exp39.all (fun j => isCoveredN (788002 + 2 * j)) = true := by decide +kernel
private lemma expOk40 : exp40.all (fun j => isCoveredN (808002 + 2 * j)) = true := by decide +kernel
private lemma expOk41 : exp41.all (fun j => isCoveredN (828002 + 2 * j)) = true := by decide +kernel
private lemma expOk42 : exp42.all (fun j => isCoveredN (848002 + 2 * j)) = true := by decide +kernel
private lemma expOk43 : exp43.all (fun j => isCoveredN (868002 + 2 * j)) = true := by decide +kernel
private lemma expOk44 : exp44.all (fun j => isCoveredN (888002 + 2 * j)) = true := by decide +kernel
private lemma expOk45 : exp45.all (fun j => isCoveredN (908002 + 2 * j)) = true := by decide +kernel
private lemma expOk46 : exp46.all (fun j => isCoveredN (928002 + 2 * j)) = true := by decide +kernel
private lemma expOk47 : exp47.all (fun j => isCoveredN (948002 + 2 * j)) = true := by decide +kernel
private lemma expOk48 : exp48.all (fun j => isCoveredN (968002 + 2 * j)) = true := by decide +kernel
private lemma expOk49 : exp49.all (fun j => isCoveredN (988002 + 2 * j)) = true := by decide +kernel

end OMA.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1.H1Cert

theorem OMA.solution : OMA.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi heven
  dsimp only
  intro hno_edge
  open OMA.R_oeis_a137996_R1_H1_R1_H2_R1_H1_R1.H1Cert in
  by_cases h0 : n < 28002
  · have hmem := checkChunk_sound ok0 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h0 heven hno_edge (by
      exact le_max_of_le_left (by decide))
    have hcov := (List.all_eq_true.mp expOk0) ((n - 8002) / 2) hmem
    have heq : 8002 + 2 * ((n - 8002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h1 : n < 48002
  · have hmem := checkChunk_sound ok1 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h1 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 28002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 28002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 28002) (b := 28002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk1) ((n - 28002) / 2) hmem
    have heq : 28002 + 2 * ((n - 28002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h2 : n < 68002
  · have hmem := checkChunk_sound ok2 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h2 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 48002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 48002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 48002) (b := 48002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk2) ((n - 48002) / 2) hmem
    have heq : 48002 + 2 * ((n - 48002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h3 : n < 88002
  · have hmem := checkChunk_sound ok3 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h3 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 68002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 68002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 68002) (b := 68002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk3) ((n - 68002) / 2) hmem
    have heq : 68002 + 2 * ((n - 68002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h4 : n < 108002
  · have hmem := checkChunk_sound ok4 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h4 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 88002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 88002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 88002) (b := 88002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk4) ((n - 88002) / 2) hmem
    have heq : 88002 + 2 * ((n - 88002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h5 : n < 128002
  · have hmem := checkChunk_sound ok5 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h5 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 108002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 108002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 108002) (b := 108002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk5) ((n - 108002) / 2) hmem
    have heq : 108002 + 2 * ((n - 108002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h6 : n < 148002
  · have hmem := checkChunk_sound ok6 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h6 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 128002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 128002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 128002) (b := 128002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk6) ((n - 128002) / 2) hmem
    have heq : 128002 + 2 * ((n - 128002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h7 : n < 168002
  · have hmem := checkChunk_sound ok7 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h7 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 148002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 148002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 148002) (b := 148002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk7) ((n - 148002) / 2) hmem
    have heq : 148002 + 2 * ((n - 148002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h8 : n < 188002
  · have hmem := checkChunk_sound ok8 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h8 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 168002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 168002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 168002) (b := 168002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk8) ((n - 168002) / 2) hmem
    have heq : 168002 + 2 * ((n - 168002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h9 : n < 208002
  · have hmem := checkChunk_sound ok9 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h9 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 188002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 188002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 188002) (b := 188002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk9) ((n - 188002) / 2) hmem
    have heq : 188002 + 2 * ((n - 188002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h10 : n < 228002
  · have hmem := checkChunk_sound ok10 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h10 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 208002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 208002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 208002) (b := 208002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk10) ((n - 208002) / 2) hmem
    have heq : 208002 + 2 * ((n - 208002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h11 : n < 248002
  · have hmem := checkChunk_sound ok11 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h11 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 228002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 228002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 228002) (b := 228002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk11) ((n - 228002) / 2) hmem
    have heq : 228002 + 2 * ((n - 228002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h12 : n < 268002
  · have hmem := checkChunk_sound ok12 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h12 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 248002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 248002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 248002) (b := 248002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk12) ((n - 248002) / 2) hmem
    have heq : 248002 + 2 * ((n - 248002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h13 : n < 288002
  · have hmem := checkChunk_sound ok13 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h13 heven hno_edge (by
      have hval : 128 ≤ max 128 (2 * icbrt 268002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 268002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 268002) (b := 268002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk13) ((n - 268002) / 2) hmem
    have heq : 268002 + 2 * ((n - 268002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h14 : n < 308002
  · have hmem := checkChunk_sound ok14 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h14 heven hno_edge (by
      have hval : 132 ≤ max 128 (2 * icbrt 288002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 288002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 288002) (b := 288002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk14) ((n - 288002) / 2) hmem
    have heq : 288002 + 2 * ((n - 288002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h15 : n < 328002
  · have hmem := checkChunk_sound ok15 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h15 heven hno_edge (by
      have hval : 134 ≤ max 128 (2 * icbrt 308002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 308002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 308002) (b := 308002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk15) ((n - 308002) / 2) hmem
    have heq : 308002 + 2 * ((n - 308002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h16 : n < 348002
  · have hmem := checkChunk_sound ok16 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h16 heven hno_edge (by
      have hval : 136 ≤ max 128 (2 * icbrt 328002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 328002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 328002) (b := 328002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk16) ((n - 328002) / 2) hmem
    have heq : 328002 + 2 * ((n - 328002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h17 : n < 368002
  · have hmem := checkChunk_sound ok17 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h17 heven hno_edge (by
      have hval : 140 ≤ max 128 (2 * icbrt 348002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 348002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 348002) (b := 348002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk17) ((n - 348002) / 2) hmem
    have heq : 348002 + 2 * ((n - 348002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h18 : n < 388002
  · have hmem := checkChunk_sound ok18 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h18 heven hno_edge (by
      have hval : 142 ≤ max 128 (2 * icbrt 368002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 368002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 368002) (b := 368002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk18) ((n - 368002) / 2) hmem
    have heq : 368002 + 2 * ((n - 368002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h19 : n < 408002
  · have hmem := checkChunk_sound ok19 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h19 heven hno_edge (by
      have hval : 144 ≤ max 128 (2 * icbrt 388002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 388002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 388002) (b := 388002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk19) ((n - 388002) / 2) hmem
    have heq : 388002 + 2 * ((n - 388002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h20 : n < 428002
  · have hmem := checkChunk_sound ok20 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h20 heven hno_edge (by
      have hval : 148 ≤ max 128 (2 * icbrt 408002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 408002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 408002) (b := 408002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk20) ((n - 408002) / 2) hmem
    have heq : 408002 + 2 * ((n - 408002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h21 : n < 448002
  · have hmem := checkChunk_sound ok21 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h21 heven hno_edge (by
      have hval : 150 ≤ max 128 (2 * icbrt 428002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 428002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 428002) (b := 428002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk21) ((n - 428002) / 2) hmem
    have heq : 428002 + 2 * ((n - 428002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h22 : n < 468002
  · have hmem := checkChunk_sound ok22 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h22 heven hno_edge (by
      have hval : 152 ≤ max 128 (2 * icbrt 448002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 448002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 448002) (b := 448002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk22) ((n - 448002) / 2) hmem
    have heq : 448002 + 2 * ((n - 448002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h23 : n < 488002
  · have hmem := checkChunk_sound ok23 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h23 heven hno_edge (by
      have hval : 154 ≤ max 128 (2 * icbrt 468002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 468002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 468002) (b := 468002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk23) ((n - 468002) / 2) hmem
    have heq : 468002 + 2 * ((n - 468002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h24 : n < 508002
  · have hmem := checkChunk_sound ok24 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h24 heven hno_edge (by
      have hval : 156 ≤ max 128 (2 * icbrt 488002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 488002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 488002) (b := 488002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk24) ((n - 488002) / 2) hmem
    have heq : 488002 + 2 * ((n - 488002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h25 : n < 528002
  · have hmem := checkChunk_sound ok25 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h25 heven hno_edge (by
      have hval : 158 ≤ max 128 (2 * icbrt 508002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 508002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 508002) (b := 508002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk25) ((n - 508002) / 2) hmem
    have heq : 508002 + 2 * ((n - 508002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h26 : n < 548002
  · have hmem := checkChunk_sound ok26 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h26 heven hno_edge (by
      have hval : 160 ≤ max 128 (2 * icbrt 528002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 528002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 528002) (b := 528002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk26) ((n - 528002) / 2) hmem
    have heq : 528002 + 2 * ((n - 528002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h27 : n < 568002
  · have hmem := checkChunk_sound ok27 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h27 heven hno_edge (by
      have hval : 162 ≤ max 128 (2 * icbrt 548002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 548002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 548002) (b := 548002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk27) ((n - 548002) / 2) hmem
    have heq : 548002 + 2 * ((n - 548002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h28 : n < 588002
  · have hmem := checkChunk_sound ok28 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h28 heven hno_edge (by
      have hval : 164 ≤ max 128 (2 * icbrt 568002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 568002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 568002) (b := 568002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk28) ((n - 568002) / 2) hmem
    have heq : 568002 + 2 * ((n - 568002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h29 : n < 608002
  · have hmem := checkChunk_sound ok29 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h29 heven hno_edge (by
      have hval : 166 ≤ max 128 (2 * icbrt 588002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 588002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 588002) (b := 588002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk29) ((n - 588002) / 2) hmem
    have heq : 588002 + 2 * ((n - 588002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h30 : n < 628002
  · have hmem := checkChunk_sound ok30 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h30 heven hno_edge (by
      have hval : 168 ≤ max 128 (2 * icbrt 608002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 608002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 608002) (b := 608002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk30) ((n - 608002) / 2) hmem
    have heq : 608002 + 2 * ((n - 608002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h31 : n < 648002
  · have hmem := checkChunk_sound ok31 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h31 heven hno_edge (by
      have hval : 170 ≤ max 128 (2 * icbrt 628002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 628002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 628002) (b := 628002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk31) ((n - 628002) / 2) hmem
    have heq : 628002 + 2 * ((n - 628002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h32 : n < 668002
  · have hmem := checkChunk_sound ok32 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h32 heven hno_edge (by
      have hval : 172 ≤ max 128 (2 * icbrt 648002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 648002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 648002) (b := 648002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk32) ((n - 648002) / 2) hmem
    have heq : 648002 + 2 * ((n - 648002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h33 : n < 688002
  · have hmem := checkChunk_sound ok33 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h33 heven hno_edge (by
      have hval : 174 ≤ max 128 (2 * icbrt 668002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 668002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 668002) (b := 668002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk33) ((n - 668002) / 2) hmem
    have heq : 668002 + 2 * ((n - 668002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h34 : n < 708002
  · have hmem := checkChunk_sound ok34 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h34 heven hno_edge (by
      have hval : 176 ≤ max 128 (2 * icbrt 688002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 688002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 688002) (b := 688002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk34) ((n - 688002) / 2) hmem
    have heq : 688002 + 2 * ((n - 688002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h35 : n < 728002
  · have hmem := checkChunk_sound ok35 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h35 heven hno_edge (by
      have hval : 178 ≤ max 128 (2 * icbrt 708002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 708002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 708002) (b := 708002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk35) ((n - 708002) / 2) hmem
    have heq : 708002 + 2 * ((n - 708002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h36 : n < 748002
  · have hmem := checkChunk_sound ok36 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h36 heven hno_edge (by
      have hval : 178 ≤ max 128 (2 * icbrt 728002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 728002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 728002) (b := 728002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk36) ((n - 728002) / 2) hmem
    have heq : 728002 + 2 * ((n - 728002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h37 : n < 768002
  · have hmem := checkChunk_sound ok37 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h37 heven hno_edge (by
      have hval : 180 ≤ max 128 (2 * icbrt 748002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 748002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 748002) (b := 748002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk37) ((n - 748002) / 2) hmem
    have heq : 748002 + 2 * ((n - 748002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h38 : n < 788002
  · have hmem := checkChunk_sound ok38 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h38 heven hno_edge (by
      have hval : 182 ≤ max 128 (2 * icbrt 768002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 768002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 768002) (b := 768002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk38) ((n - 768002) / 2) hmem
    have heq : 768002 + 2 * ((n - 768002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h39 : n < 808002
  · have hmem := checkChunk_sound ok39 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h39 heven hno_edge (by
      have hval : 184 ≤ max 128 (2 * icbrt 788002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 788002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 788002) (b := 788002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk39) ((n - 788002) / 2) hmem
    have heq : 788002 + 2 * ((n - 788002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h40 : n < 828002
  · have hmem := checkChunk_sound ok40 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h40 heven hno_edge (by
      have hval : 186 ≤ max 128 (2 * icbrt 808002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 808002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 808002) (b := 808002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk40) ((n - 808002) / 2) hmem
    have heq : 808002 + 2 * ((n - 808002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h41 : n < 848002
  · have hmem := checkChunk_sound ok41 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h41 heven hno_edge (by
      have hval : 186 ≤ max 128 (2 * icbrt 828002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 828002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 828002) (b := 828002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk41) ((n - 828002) / 2) hmem
    have heq : 828002 + 2 * ((n - 828002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h42 : n < 868002
  · have hmem := checkChunk_sound ok42 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h42 heven hno_edge (by
      have hval : 188 ≤ max 128 (2 * icbrt 848002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 848002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 848002) (b := 848002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk42) ((n - 848002) / 2) hmem
    have heq : 848002 + 2 * ((n - 848002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h43 : n < 888002
  · have hmem := checkChunk_sound ok43 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h43 heven hno_edge (by
      have hval : 190 ≤ max 128 (2 * icbrt 868002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 868002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 868002) (b := 868002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk43) ((n - 868002) / 2) hmem
    have heq : 868002 + 2 * ((n - 868002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h44 : n < 908002
  · have hmem := checkChunk_sound ok44 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h44 heven hno_edge (by
      have hval : 192 ≤ max 128 (2 * icbrt 888002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 888002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 888002) (b := 888002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk44) ((n - 888002) / 2) hmem
    have heq : 888002 + 2 * ((n - 888002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h45 : n < 928002
  · have hmem := checkChunk_sound ok45 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h45 heven hno_edge (by
      have hval : 192 ≤ max 128 (2 * icbrt 908002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 908002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 908002) (b := 908002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk45) ((n - 908002) / 2) hmem
    have heq : 908002 + 2 * ((n - 908002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h46 : n < 948002
  · have hmem := checkChunk_sound ok46 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h46 heven hno_edge (by
      have hval : 194 ≤ max 128 (2 * icbrt 928002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 928002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 928002) (b := 928002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk46) ((n - 928002) / 2) hmem
    have heq : 928002 + 2 * ((n - 928002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h47 : n < 968002
  · have hmem := checkChunk_sound ok47 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h47 heven hno_edge (by
      have hval : 196 ≤ max 128 (2 * icbrt 948002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 948002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 948002) (b := 948002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk47) ((n - 948002) / 2) hmem
    have heq : 948002 + 2 * ((n - 948002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h48 : n < 988002
  · have hmem := checkChunk_sound ok48 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h48 heven hno_edge (by
      have hval : 196 ≤ max 128 (2 * icbrt 968002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 968002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 968002) (b := 968002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk48) ((n - 968002) / 2) hmem
    have heq : 968002 + 2 * ((n - 968002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  by_cases h49 : n < 1000002
  · have hmem := checkChunk_sound ok49 (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) (by obtain ⟨t, ht⟩ := heven; omega) h49 heven hno_edge (by
      have hval : 198 ≤ max 128 (2 * icbrt 988002) := by decide +kernel
      rw [icbrt_eq_nthRoot (by omega)] at hval
      have hz : Nat.nthRoot 3 988002 ≤ Nat.nthRoot 3 n := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (((Nat.le_nthRoot_iff (a := Nat.nthRoot 3 988002) (b := 988002) (by decide : 3 ≠ 0)).mp le_rfl).trans (by omega))
      omega)
    have hcov := (List.all_eq_true.mp expOk49) ((n - 988002) / 2) hmem
    have heq : 988002 + 2 * ((n - 988002) / 2) = n := by obtain ⟨t, ht⟩ := heven; omega
    rw [heq] at hcov
    exact isCoveredN_sound hhi hcov hno_edge
  omega
