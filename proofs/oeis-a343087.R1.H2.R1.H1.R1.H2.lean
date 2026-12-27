import OMAReductions.R_oeis_a343087_R1_H2_R1_H1_R1
-- Credit: @justinehler, @Pampasgras, @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef1d15ca92132f65a7caada23311e71ae78545d9/reductions/oeis-a343087.R1.H2.R1.H1.R1.lean
-- Source: https://github.com/ddanila/lefttosolve/blob/369a8245/proofs/oeis-a213653.R1.H2.R1.H1.lean
-- Source: https://github.com/ddanila/lefttosolve/blob/84f09ca9/proofs/oeis-a343087.R1.H2.R1.H1.R1.H1.lean

/-!
For each n from 257 through 512, take the first n-1 primes and a larger
prime r. Their product plus one is q. The product is squarefree with
exactly n prime factors, so its divisor count is 2^n.

The proof adapts @justinehler's Pocklington argument and divisor-count
lemmas from the parent, with modular arithmetic from @Pampasgras and
@survexman. A balanced tree shares the powers for the order checks.
Only one base and one sublist boundary are needed for each q.
-/

namespace ShiftedPrime

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

private lemma coprime_prime_list_prod {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hpr : ∀ q ∈ L, q.Prime) (hnot : p ∉ L) :
    Nat.Coprime p L.prod := by
  induction L with
  | nil => simp
  | cons q t ih =>
    rw [List.prod_cons]
    have hq : q.Prime := hpr q (by simp)
    have hne : p ≠ q := fun heq => hnot (by simp [heq])
    exact ((Nat.coprime_primes hp hq).mpr hne).mul_right
      (ih (fun x hx => hpr x (by simp [hx])) (fun hm => hnot (by simp [hm])))

private lemma not_sq_dvd_nodup_primes {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hnd : L.Nodup) (hpr : ∀ q ∈ L, q.Prime) :
    ¬ p * p ∣ L.prod := by
  induction L with
  | nil =>
    intro h
    have hle := Nat.le_of_dvd Nat.zero_lt_one h
    have := hp.two_le
    nlinarith
  | cons q t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have hq : q.Prime := hpr q (by simp)
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hpr x (by simp [hx])
    intro h
    by_cases hpq : p = q
    · subst hpq
      have hcop := coprime_prime_list_prod hp ht hnd.1
      have hd : p ∣ t.prod := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hk]; ring)⟩
      exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hd)
    · have hcop : Nat.Coprime (p * p) q :=
        (((Nat.coprime_primes hp hq).mpr hpq).mul_left ((Nat.coprime_primes hp hq).mpr hpq))
      exact ih hnd.2 ht (hcop.dvd_of_dvd_mul_left h)

private lemma dvd_list_prod_of_mem {p : ℕ} {L : List ℕ} (hp : p ∈ L) : p ∣ L.prod := by
  induction L with
  | nil => simp at hp
  | cons q t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with rfl | ht
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih ht) q

private lemma nodup_prod_dvd_of_forall_dvd {d : ℕ} {T : List ℕ}
    (hnd : T.Nodup) (hpr : ∀ p ∈ T, p.Prime) (hdvd : ∀ p ∈ T, p ∣ d) :
    T.prod ∣ d := by
  induction T with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have hp : p.Prime := hpr p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hpr q (by simp [hq])
    have hpd : p ∣ d := hdvd p (by simp)
    have htd : t.prod ∣ d := ih hnd.2 ht (fun q hq => hdvd q (by simp [hq]))
    have hcop : Nat.Coprime p t.prod := coprime_prime_list_prod hp ht hnd.1
    exact hcop.mul_dvd_of_dvd_of_dvd hpd htd

private lemma card_divisors_nodup_primes {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) :
    L.prod.divisors.card = 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hpr q (by simp [hq])
    have hcop : Nat.Coprime p t.prod := coprime_prime_list_prod hp ht hnd.1
    rw [List.prod_cons, List.length_cons, pow_succ']
    have hmul : (p * t.prod).divisors.card = p.divisors.card * t.prod.divisors.card :=
      OMA.R_oeis_a343087_R1.card_divisors_mul_of_coprime hcop
    rw [hmul, ih hnd.2 ht, hp.divisors, Finset.card_pair hp.one_lt.ne]

private lemma pocklington_list {q a : ℕ} {T : List ℕ}
    (hq : 2 ≤ q) (hnd : T.Nodup) (hpr : ∀ p ∈ T, p.Prime)
    (hdvd : ∀ p ∈ T, p ∣ q - 1)
    (hsqf : ∀ p ∈ T, ¬ p * p ∣ q - 1)
    (hFsq : q < T.prod * T.prod)
    (hfermat : a ^ (q - 1) % q = 1)
    (hgcd : ∀ p ∈ T, Nat.gcd (a ^ ((q - 1) / p) % q - 1) q = 1) :
    q.Prime := by
  by_contra hnotp
  let r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r ∣ q := Nat.minFac_dvd q
  have hrsq : r * r ≤ q := by
    have := Nat.minFac_sq_le_self (by omega : 0 < q) hnotp
    simpa [sq] using this
  have hr_lt_F : r < T.prod := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul hge hge
    omega
  have : Fact r.Prime := ⟨hr⟩
  have hpos_p : 1 ≤ a ^ (q - 1) := by
    by_contra h0; have : a ^ (q - 1) = 0 := by omega
    rw [this, Nat.zero_mod] at hfermat; omega
  have ha_pow_r : (a : ZMod r) ^ (q - 1) = 1 := by
    have hq_d : q ∣ a ^ (q - 1) - 1 := by
      have hdm : q * (a ^ (q - 1) / q) + a ^ (q - 1) % q = a ^ (q - 1) := Nat.div_add_mod _ _
      rw [hfermat] at hdm
      exact ⟨a ^ (q - 1) / q, by omega⟩
    have hd : r ∣ a ^ (q - 1) - 1 := hrq.trans hq_d
    have hmod : a ^ (q - 1) % r = 1 % r := by
      have heq_m : a ^ (q - 1) = (a ^ (q - 1) - 1) + 1 := by omega
      rw [heq_m, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
    have hcast : ((a ^ (q - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  have ha_ne : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : q - 1 ≠ 0)] at ha_pow_r
    exact zero_ne_one ha_pow_r
  let d := orderOf (a : ZMod r)
  have hd_dvd_q : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one ha_pow_r
  have hd_dvd_r : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne)
  have hF_dvd_d : T.prod ∣ d := by
    refine nodup_prod_dvd_of_forall_dvd hnd hpr fun p hpT => ?_
    have hpp : p.Prime := hpr p hpT
    have hpq1 : p ∣ q - 1 := hdvd p hpT
    have hpsqf : ¬ p * p ∣ q - 1 := hsqf p hpT
    obtain ⟨m, hm⟩ := hpq1
    have hnot_pm : ¬ p ∣ m := fun ⟨w, hw⟩ => hpsqf ⟨w, by rw [hm, hw]; ring⟩
    by_contra hnot_pd
    have hcop_pd : Nat.Coprime d p := (hpp.coprime_iff_not_dvd.mpr hnot_pd).symm
    have hd_dvd_m : d ∣ m := hcop_pd.dvd_of_dvd_mul_left (by simpa [hm] using hd_dvd_q)
    have hdiv_eq : (q - 1) / p = m := by
      rw [hm, Nat.mul_div_cancel_left m hpp.pos]
    have hpow_m : (a : ZMod r) ^ m = 1 := by
      obtain ⟨c, hc⟩ := hd_dvd_m
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod_r : a ^ m % r = 1 % r := by
      have hcast : ((a ^ m : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa using hpow_m
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have h1_lt_r : 1 < r := hr.one_lt
    have hpos_m : 1 ≤ a ^ m % q := by
      by_contra h0
      have hz : a ^ m % q = 0 := by omega
      have hq_am : q ∣ a ^ m := Nat.dvd_of_mod_eq_zero hz
      have hr_am : r ∣ a ^ m := hrq.trans hq_am
      have : a ^ m % r = 0 := Nat.mod_eq_zero_of_dvd hr_am
      rw [Nat.mod_eq_of_lt h1_lt_r] at hmod_r
      omega
    have hr_dvd_sub : r ∣ a ^ m % q - 1 := by
      have hq_eq : a ^ m = q * (a ^ m / q) + a ^ m % q := (Nat.div_add_mod _ _).symm
      have hmod1 : (a ^ m % q) % r = 1 := by
        rw [hq_eq, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hrq, zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.mod_mod] at hmod_r
        rw [Nat.mod_eq_of_lt h1_lt_r] at hmod_r
        exact hmod_r
      have hdm := Nat.div_add_mod (a ^ m % q) r
      rw [hmod1] at hdm
      exact ⟨(a ^ m % q) / r, by omega⟩
    have hg := hgcd p hpT
    rw [hdiv_eq] at hg
    have hr_dvd_gcd : r ∣ Nat.gcd (a ^ m % q - 1) q := Nat.dvd_gcd hr_dvd_sub hrq
    rw [hg] at hr_dvd_gcd
    exact hr.not_dvd_one hr_dvd_gcd
  have hF_le_d : T.prod ≤ d := Nat.le_of_dvd (orderOf_pos_iff.mpr (by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, by omega, ha_pow_r⟩)) hF_dvd_d
  have hd_le_r : d ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hd_dvd_r
  omega

private def basePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
   907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
   1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
   1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
   1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
   1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
   1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
   1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
   1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
   1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
   1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
   2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
   2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
   2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
   2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
   2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
   2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
   2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023,
   3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
   3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
   3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373,
   3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
   3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659]

private def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => decide (x < y) && isSortedStrict (y :: t)

private lemma nodup_of_isSortedStrict : ∀ {L : List ℕ}, isSortedStrict L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: t, h => by
    unfold isSortedStrict at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt_all : ∀ {a : ℕ} {l : List ℕ}, isSortedStrict (a :: l) = true → ∀ b ∈ l, a < b := by
      intro a l
      induction l generalizing a with
      | nil => intro _ b hb; simp at hb
      | cons c l' ih =>
        intro hs b hb
        unfold isSortedStrict at hs
        rw [Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hs.1
        · exact lt_trans hs.1 (ih hs.2 b hb')
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_isSortedStrict h.2⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ (lt_trans h.1 (hlt_all h.2 x ht))

private def mp (x e q : ℕ) : ℕ := powMod q e x e 1

/-- At each fork, each side gets the base raised to the other side's product.
Thus the leaf for p receives the base raised to the product with p removed. -/
private def treeTest (q : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, L, x =>
    if L.length == 1 then (x % q - 1).gcd q == 1
    else
      let A := L.take (L.length / 2)
      let B := L.drop (L.length / 2)
      treeTest q f A (mp x B.prod q) && treeTest q f B (mp x A.prod q)

private def checkCert (n r j a : ℕ) : Bool :=
  let S := basePrimes.take (n - 1)
  let L := S ++ [r]
  let T := S.drop j ++ [r]
  let q := L.prod + 1
  let base := mp a (S.take j).prod q
  (L.length == n) && (j ≤ n - 1) &&
  isSortedStrict L && Nat.blt q (T.prod * T.prod) &&
  (mp base T.prod q == 1) &&
  treeTest q 11 T base &&
  Nat.blt L.prod (Nat.factorial (2 * n + 1))

private theorem mp_eq (x e q : ℕ) : mp x e q = x ^ e % q := by
  unfold mp
  rw [powMod_eq q e x e 1 e.lt_two_pow_self, one_mul]

private theorem mp_pow (x q e d : ℕ) :
    (mp x e q) ^ d % q = x ^ (e * d) % q := by
  rw [mp_eq, pow_mul]
  exact (Nat.mod_modEq _ _).pow d

private theorem tree_sound {q f x p : ℕ} {L : List ℕ}
    (hp : p.Prime) (hm : p ∈ L) (h : treeTest q f L x = true) :
    Nat.gcd (x ^ (L.prod / p) % q - 1) q = 1 := by
  induction f generalizing L x with
  | zero => simp [treeTest] at h
  | succ f ih =>
    rw [treeTest] at h
    split at h
    · rename_i hlen
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hlen)
      obtain rfl := List.mem_singleton.mp hm
      simpa only [List.prod_singleton, Nat.div_self hp.pos, pow_one] using (beq_iff_eq.mp h)
    · let A := L.take (L.length / 2)
      let B := L.drop (L.length / 2)
      have join : A ++ B = L := List.take_append_drop _ _
      have prod : L.prod = A.prod * B.prod := by rw [← List.prod_append, join]
      obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp h
      rw [← join] at hm
      rcases List.mem_append.mp hm with ha | hb
      · have result := ih ha hA
        rw [mp_pow] at result
        rw [prod, Nat.mul_comm A.prod, Nat.mul_div_assoc B.prod (dvd_list_prod_of_mem ha)]
        exact result
      · have result := ih hb hB
        rw [mp_pow] at result
        rw [prod, Nat.mul_div_assoc A.prod (dvd_list_prod_of_mem hb)]
        exact result

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem basePrimes_prime : ∀ p ∈ basePrimes, p.Prime := by
  have all : basePrimes.all smallOK = true := by decide +kernel
  exact fun p hp => small_sound p (List.all_eq_true.mp all p hp)

private lemma cert_sound {n r j a : ℕ} (hr : r.Prime) (h : checkCert n r j a = true) :
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧ q - 1 < Nat.factorial (2 * n + 1) := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, _⟩, hsort⟩, hFsq⟩, hfermat⟩, hgcd⟩, hfac⟩ := h
  set S := basePrimes.take (n - 1)
  set L := S ++ [r]
  set T := S.drop j ++ [r]
  set q := L.prod + 1
  have hL_nd : L.Nodup := nodup_of_isSortedStrict hsort
  have hL_pr : ∀ p ∈ L, p.Prime := by
    intro p hp
    rcases List.mem_append.mp hp with hs | hrm
    · exact basePrimes_prime p (List.mem_of_mem_take hs)
    · rw [List.mem_singleton.mp hrm]; exact hr
  have hT_sub : ∀ p ∈ T, p ∈ L := by
    intro p hp
    rcases List.mem_append.mp hp with hs | hrm
    · exact List.mem_append_left _ (List.mem_of_mem_drop hs)
    · exact List.mem_append_right _ hrm
  have hT_nd : T.Nodup := by
    have hsub : T.Sublist L := List.Sublist.append (List.drop_sublist j S) (List.Sublist.refl [r])
    exact hsub.nodup hL_nd
  have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hL_pr p (hT_sub p hp)
  have hL_pos : 1 ≤ L.prod := by
    refine List.prod_pos fun p hp => (hL_pr p hp).pos
  have hprod : q - 1 = (S.take j).prod * T.prod := by
    change (S ++ [r]).prod + 1 - 1 = (S.take j).prod * (S.drop j ++ [r]).prod
    rw [Nat.add_sub_cancel, ← List.prod_append, ← List.append_assoc, List.take_append_drop]
  have hpow : a ^ (q - 1) % q = 1 := by
    rw [hprod, ← mp_pow, ← mp_eq]
    exact hfermat
  have htest (p : ℕ) (hp : p ∈ T) : Nat.gcd (a ^ ((q - 1) / p) % q - 1) q = 1 := by
    rw [hprod, Nat.mul_div_assoc _ (dvd_list_prod_of_mem hp), ← mp_pow]
    exact tree_sound (hT_pr p hp) hp hgcd
  have hq_prime : q.Prime :=
    pocklington_list (show 2 ≤ q by omega) hT_nd hT_pr
      (fun p hp => by simpa [q] using dvd_list_prod_of_mem (hT_sub p hp))
      (fun p hp => by simpa [q] using not_sq_dvd_nodup_primes (hT_pr p hp) hL_nd hL_pr)
      hFsq
      hpow htest
  have hdiv : (q - 1).divisors.card = 2 ^ n := by
    have h1 := card_divisors_nodup_primes hL_nd hL_pr
    rw [hlen] at h1
    simpa [q] using h1
  exact ⟨q, hq_prime, hdiv, by simpa [q] using hfac⟩


-- At index n - 257, store (additional prime r, length j of the
-- initial segment outside the Pocklington product, witness base a).
private def cases : List (ℕ × ℕ × ℕ) :=
  [(2837, 144, 2), (5821, 145, 2), (4973, 145, 2), (2381, 146, 2), (5527, 146, 2),
   (1933, 147, 3), (2339, 148, 2), (2153, 148, 2), (2879, 149, 3), (1979, 149, 2),
   (2657, 150, 2), (2269, 150, 2), (2293, 151, 2), (2003, 151, 2), (2131, 152, 2),
   (3677, 153, 2), (2371, 153, 2), (7459, 154, 2), (1823, 154, 2), (2741, 155, 2),
   (3457, 155, 2), (2113, 156, 3), (3727, 156, 2), (3301, 157, 2), (2711, 157, 2),
   (3109, 158, 2), (3109, 159, 2), (2791, 159, 2), (5501, 160, 2), (8101, 160, 2),
   (2311, 161, 2), (4273, 161, 2), (2969, 162, 2), (3119, 162, 2), (2243, 163, 3),
   (2351, 163, 2), (2287, 164, 2), (2423, 165, 2), (4253, 165, 2), (3331, 166, 2),
   (3617, 166, 2), (2903, 167, 2), (2371, 167, 2), (3457, 168, 2), (2179, 168, 2),
   (2473, 169, 2), (2179, 169, 3), (2441, 170, 2), (3209, 171, 2), (2099, 171, 2),
   (3583, 172, 2), (2237, 172, 2), (2411, 173, 2), (2557, 173, 2), (2381, 174, 2),
   (2267, 174, 2), (3257, 175, 2), (2243, 176, 2), (3169, 176, 2), (2551, 177, 2),
   (2273, 177, 2), (2689, 178, 2), (2473, 178, 2), (2683, 179, 2), (2333, 179, 2),
   (4721, 180, 3), (3083, 180, 2), (2411, 181, 2), (3271, 182, 2), (2671, 182, 2),
   (3217, 183, 2), (3389, 183, 2), (3407, 184, 2), (4021, 184, 2), (2909, 185, 2),
   (3671, 185, 2), (4861, 186, 2), (2927, 187, 2), (2551, 187, 2), (2309, 188, 2),
   (4001, 188, 2), (2657, 189, 3), (3079, 189, 2), (2309, 190, 2), (4127, 190, 2),
   (2557, 191, 2), (4621, 191, 2), (5953, 192, 2), (2399, 193, 2), (3331, 193, 2),
   (3373, 194, 2), (3181, 194, 3), (2617, 195, 2), (2887, 195, 2), (3911, 196, 2),
   (3083, 196, 2), (2551, 197, 2), (3251, 197, 2), (3821, 198, 2), (2593, 199, 2),
   (3343, 199, 2), (3457, 200, 2), (2459, 200, 2), (2543, 201, 2), (2797, 201, 2),
   (4243, 202, 2), (2917, 202, 2), (4159, 203, 2), (2671, 204, 2), (2909, 204, 5),
   (6581, 205, 2), (6221, 205, 2), (2707, 206, 2), (4259, 206, 2), (3547, 207, 2),
   (3167, 207, 2), (2557, 208, 2), (4027, 208, 2), (2789, 209, 2), (2711, 210, 2),
   (3469, 210, 2), (4721, 211, 3), (3319, 211, 2), (3331, 212, 2), (3947, 212, 2),
   (6217, 213, 2), (7333, 213, 2), (2657, 214, 2), (3767, 214, 2), (2819, 215, 2),
   (4483, 216, 2), (4127, 216, 2), (7079, 217, 2), (3221, 217, 2), (3023, 218, 2),
   (6079, 218, 2), (2711, 219, 2), (6101, 219, 2), (3931, 220, 2), (4219, 221, 2),
   (3061, 221, 2), (2953, 222, 2), (4603, 222, 2), (4093, 223, 2), (6343, 223, 2),
   (3001, 224, 3), (3307, 224, 3), (8419, 225, 2), (5449, 225, 2), (5407, 226, 2),
   (3343, 226, 2), (3457, 227, 2), (4679, 228, 2), (5059, 228, 2), (4253, 229, 2),
   (3307, 229, 2), (4513, 230, 2), (4229, 230, 2), (4051, 231, 2), (3407, 231, 2),
   (4091, 232, 2), (3121, 232, 2), (3719, 233, 2), (9533, 234, 2), (3943, 234, 2),
   (5281, 235, 2), (3079, 235, 2), (4789, 236, 3), (3659, 236, 2), (4339, 237, 2),
   (5897, 237, 2), (3391, 238, 2), (4027, 239, 2), (4003, 239, 2), (3203, 240, 2),
   (4201, 240, 2), (3259, 241, 2), (5807, 241, 3), (5009, 242, 2), (5813, 242, 2),
   (4289, 243, 2), (3331, 243, 2), (4597, 244, 2), (5197, 245, 2), (3559, 245, 2),
   (5827, 246, 2), (3559, 246, 2), (4447, 247, 2), (5279, 247, 2), (15859, 248, 2),
   (5347, 248, 2), (4349, 249, 2), (6863, 249, 2), (11833, 250, 2), (4241, 251, 2),
   (3719, 251, 2), (3863, 252, 2), (3671, 252, 2), (5179, 253, 3), (4889, 253, 2),
   (3229, 254, 2), (4421, 254, 2), (4051, 255, 2), (3307, 255, 2), (4517, 256, 2),
   (3613, 257, 2), (3671, 257, 2), (3833, 258, 2), (4153, 258, 2), (5783, 259, 2),
   (4211, 259, 2), (4253, 260, 2), (9497, 260, 2), (3659, 261, 2), (13103, 262, 2),
   (3529, 262, 2), (6247, 263, 2), (8273, 263, 3), (3671, 264, 2), (7393, 264, 3),
   (4091, 265, 2), (4363, 265, 2), (3571, 266, 2), (3907, 266, 2), (4943, 267, 2),
   (4649, 268, 2), (3911, 268, 2), (6427, 269, 3), (5903, 269, 2), (7253, 270, 2),
   (4159, 270, 3), (4261, 271, 2), (5839, 271, 2), (4093, 272, 2), (4691, 272, 2),
   (3623, 273, 2), (4441, 274, 2), (4517, 274, 2), (3673, 275, 2), (4073, 275, 2),
   (7681, 276, 3), (8293, 276, 2), (10903, 277, 2), (5081, 277, 2), (3659, 278, 2),
   (5851, 278, 2), (4073, 279, 2), (4129, 280, 2), (5843, 280, 3), (4243, 281, 2),
   (4909, 281, 2), (4583, 282, 2), (4133, 282, 2), (3821, 283, 2), (4273, 283, 2),
   (4889, 284, 2)]

private def checkAt (n : ℕ) : Bool :=
  let v := cases.getD (n - 257) (0, 0, 0)
  smallOK v.1 && checkCert n v.1 v.2.1 v.2.2

private def Covers (l u : ℕ) : Prop := ∀ n : ℕ, l ≤ n → n < u → checkAt n = true

private theorem covers_range (l len : ℕ) (h : (List.range' l len).all checkAt = true) :
    Covers l (l + len) := by
  intro n lo hi
  exact List.all_eq_true.mp h n (List.mem_range'.mpr ⟨n - l, by omega, by omega⟩)

private theorem covers_join {l m u : ℕ} (a : Covers l m) (b : Covers m u) :
    Covers l u := by
  intro n lo hi
  exact (lt_or_ge n m).elim (a n lo) (fun h => b n h hi)

-- Each kernel decision checks one row. Group the resulting lemmas
-- to limit the number of large computations in flight.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block257 : Covers 257 273 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 257 1 (by decide +kernel))
          (covers_range 258 1 (by decide +kernel)))
        (covers_join
          (covers_range 259 1 (by decide +kernel))
          (covers_range 260 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 261 1 (by decide +kernel))
          (covers_range 262 1 (by decide +kernel)))
        (covers_join
          (covers_range 263 1 (by decide +kernel))
          (covers_range 264 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 265 1 (by decide +kernel))
          (covers_range 266 1 (by decide +kernel)))
        (covers_join
          (covers_range 267 1 (by decide +kernel))
          (covers_range 268 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 269 1 (by decide +kernel))
          (covers_range 270 1 (by decide +kernel)))
        (covers_join
          (covers_range 271 1 (by decide +kernel))
          (covers_range 272 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block273 : Covers 273 289 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 273 1 (by decide +kernel))
          (covers_range 274 1 (by decide +kernel)))
        (covers_join
          (covers_range 275 1 (by decide +kernel))
          (covers_range 276 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 277 1 (by decide +kernel))
          (covers_range 278 1 (by decide +kernel)))
        (covers_join
          (covers_range 279 1 (by decide +kernel))
          (covers_range 280 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 281 1 (by decide +kernel))
          (covers_range 282 1 (by decide +kernel)))
        (covers_join
          (covers_range 283 1 (by decide +kernel))
          (covers_range 284 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 285 1 (by decide +kernel))
          (covers_range 286 1 (by decide +kernel)))
        (covers_join
          (covers_range 287 1 (by decide +kernel))
          (covers_range 288 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block289 : Covers 289 305 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 289 1 (by decide +kernel))
          (covers_range 290 1 (by decide +kernel)))
        (covers_join
          (covers_range 291 1 (by decide +kernel))
          (covers_range 292 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 293 1 (by decide +kernel))
          (covers_range 294 1 (by decide +kernel)))
        (covers_join
          (covers_range 295 1 (by decide +kernel))
          (covers_range 296 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 297 1 (by decide +kernel))
          (covers_range 298 1 (by decide +kernel)))
        (covers_join
          (covers_range 299 1 (by decide +kernel))
          (covers_range 300 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 301 1 (by decide +kernel))
          (covers_range 302 1 (by decide +kernel)))
        (covers_join
          (covers_range 303 1 (by decide +kernel))
          (covers_range 304 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block305 : Covers 305 321 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 305 1 (by decide +kernel))
          (covers_range 306 1 (by decide +kernel)))
        (covers_join
          (covers_range 307 1 (by decide +kernel))
          (covers_range 308 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 309 1 (by decide +kernel))
          (covers_range 310 1 (by decide +kernel)))
        (covers_join
          (covers_range 311 1 (by decide +kernel))
          (covers_range 312 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 313 1 (by decide +kernel))
          (covers_range 314 1 (by decide +kernel)))
        (covers_join
          (covers_range 315 1 (by decide +kernel))
          (covers_range 316 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 317 1 (by decide +kernel))
          (covers_range 318 1 (by decide +kernel)))
        (covers_join
          (covers_range 319 1 (by decide +kernel))
          (covers_range 320 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block321 : Covers 321 337 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 321 1 (by decide +kernel))
          (covers_range 322 1 (by decide +kernel)))
        (covers_join
          (covers_range 323 1 (by decide +kernel))
          (covers_range 324 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 325 1 (by decide +kernel))
          (covers_range 326 1 (by decide +kernel)))
        (covers_join
          (covers_range 327 1 (by decide +kernel))
          (covers_range 328 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 329 1 (by decide +kernel))
          (covers_range 330 1 (by decide +kernel)))
        (covers_join
          (covers_range 331 1 (by decide +kernel))
          (covers_range 332 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 333 1 (by decide +kernel))
          (covers_range 334 1 (by decide +kernel)))
        (covers_join
          (covers_range 335 1 (by decide +kernel))
          (covers_range 336 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block337 : Covers 337 353 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 337 1 (by decide +kernel))
          (covers_range 338 1 (by decide +kernel)))
        (covers_join
          (covers_range 339 1 (by decide +kernel))
          (covers_range 340 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 341 1 (by decide +kernel))
          (covers_range 342 1 (by decide +kernel)))
        (covers_join
          (covers_range 343 1 (by decide +kernel))
          (covers_range 344 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 345 1 (by decide +kernel))
          (covers_range 346 1 (by decide +kernel)))
        (covers_join
          (covers_range 347 1 (by decide +kernel))
          (covers_range 348 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 349 1 (by decide +kernel))
          (covers_range 350 1 (by decide +kernel)))
        (covers_join
          (covers_range 351 1 (by decide +kernel))
          (covers_range 352 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block353 : Covers 353 369 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 353 1 (by decide +kernel))
          (covers_range 354 1 (by decide +kernel)))
        (covers_join
          (covers_range 355 1 (by decide +kernel))
          (covers_range 356 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 357 1 (by decide +kernel))
          (covers_range 358 1 (by decide +kernel)))
        (covers_join
          (covers_range 359 1 (by decide +kernel))
          (covers_range 360 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 361 1 (by decide +kernel))
          (covers_range 362 1 (by decide +kernel)))
        (covers_join
          (covers_range 363 1 (by decide +kernel))
          (covers_range 364 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 365 1 (by decide +kernel))
          (covers_range 366 1 (by decide +kernel)))
        (covers_join
          (covers_range 367 1 (by decide +kernel))
          (covers_range 368 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block369 : Covers 369 385 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 369 1 (by decide +kernel))
          (covers_range 370 1 (by decide +kernel)))
        (covers_join
          (covers_range 371 1 (by decide +kernel))
          (covers_range 372 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 373 1 (by decide +kernel))
          (covers_range 374 1 (by decide +kernel)))
        (covers_join
          (covers_range 375 1 (by decide +kernel))
          (covers_range 376 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 377 1 (by decide +kernel))
          (covers_range 378 1 (by decide +kernel)))
        (covers_join
          (covers_range 379 1 (by decide +kernel))
          (covers_range 380 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 381 1 (by decide +kernel))
          (covers_range 382 1 (by decide +kernel)))
        (covers_join
          (covers_range 383 1 (by decide +kernel))
          (covers_range 384 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block385 : Covers 385 401 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 385 1 (by decide +kernel))
          (covers_range 386 1 (by decide +kernel)))
        (covers_join
          (covers_range 387 1 (by decide +kernel))
          (covers_range 388 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 389 1 (by decide +kernel))
          (covers_range 390 1 (by decide +kernel)))
        (covers_join
          (covers_range 391 1 (by decide +kernel))
          (covers_range 392 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 393 1 (by decide +kernel))
          (covers_range 394 1 (by decide +kernel)))
        (covers_join
          (covers_range 395 1 (by decide +kernel))
          (covers_range 396 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 397 1 (by decide +kernel))
          (covers_range 398 1 (by decide +kernel)))
        (covers_join
          (covers_range 399 1 (by decide +kernel))
          (covers_range 400 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block401 : Covers 401 417 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 401 1 (by decide +kernel))
          (covers_range 402 1 (by decide +kernel)))
        (covers_join
          (covers_range 403 1 (by decide +kernel))
          (covers_range 404 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 405 1 (by decide +kernel))
          (covers_range 406 1 (by decide +kernel)))
        (covers_join
          (covers_range 407 1 (by decide +kernel))
          (covers_range 408 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 409 1 (by decide +kernel))
          (covers_range 410 1 (by decide +kernel)))
        (covers_join
          (covers_range 411 1 (by decide +kernel))
          (covers_range 412 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 413 1 (by decide +kernel))
          (covers_range 414 1 (by decide +kernel)))
        (covers_join
          (covers_range 415 1 (by decide +kernel))
          (covers_range 416 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block417 : Covers 417 433 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 417 1 (by decide +kernel))
          (covers_range 418 1 (by decide +kernel)))
        (covers_join
          (covers_range 419 1 (by decide +kernel))
          (covers_range 420 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 421 1 (by decide +kernel))
          (covers_range 422 1 (by decide +kernel)))
        (covers_join
          (covers_range 423 1 (by decide +kernel))
          (covers_range 424 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 425 1 (by decide +kernel))
          (covers_range 426 1 (by decide +kernel)))
        (covers_join
          (covers_range 427 1 (by decide +kernel))
          (covers_range 428 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 429 1 (by decide +kernel))
          (covers_range 430 1 (by decide +kernel)))
        (covers_join
          (covers_range 431 1 (by decide +kernel))
          (covers_range 432 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block433 : Covers 433 449 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 433 1 (by decide +kernel))
          (covers_range 434 1 (by decide +kernel)))
        (covers_join
          (covers_range 435 1 (by decide +kernel))
          (covers_range 436 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 437 1 (by decide +kernel))
          (covers_range 438 1 (by decide +kernel)))
        (covers_join
          (covers_range 439 1 (by decide +kernel))
          (covers_range 440 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 441 1 (by decide +kernel))
          (covers_range 442 1 (by decide +kernel)))
        (covers_join
          (covers_range 443 1 (by decide +kernel))
          (covers_range 444 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 445 1 (by decide +kernel))
          (covers_range 446 1 (by decide +kernel)))
        (covers_join
          (covers_range 447 1 (by decide +kernel))
          (covers_range 448 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block449 : Covers 449 465 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 449 1 (by decide +kernel))
          (covers_range 450 1 (by decide +kernel)))
        (covers_join
          (covers_range 451 1 (by decide +kernel))
          (covers_range 452 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 453 1 (by decide +kernel))
          (covers_range 454 1 (by decide +kernel)))
        (covers_join
          (covers_range 455 1 (by decide +kernel))
          (covers_range 456 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 457 1 (by decide +kernel))
          (covers_range 458 1 (by decide +kernel)))
        (covers_join
          (covers_range 459 1 (by decide +kernel))
          (covers_range 460 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 461 1 (by decide +kernel))
          (covers_range 462 1 (by decide +kernel)))
        (covers_join
          (covers_range 463 1 (by decide +kernel))
          (covers_range 464 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block465 : Covers 465 481 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 465 1 (by decide +kernel))
          (covers_range 466 1 (by decide +kernel)))
        (covers_join
          (covers_range 467 1 (by decide +kernel))
          (covers_range 468 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 469 1 (by decide +kernel))
          (covers_range 470 1 (by decide +kernel)))
        (covers_join
          (covers_range 471 1 (by decide +kernel))
          (covers_range 472 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 473 1 (by decide +kernel))
          (covers_range 474 1 (by decide +kernel)))
        (covers_join
          (covers_range 475 1 (by decide +kernel))
          (covers_range 476 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 477 1 (by decide +kernel))
          (covers_range 478 1 (by decide +kernel)))
        (covers_join
          (covers_range 479 1 (by decide +kernel))
          (covers_range 480 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block481 : Covers 481 497 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 481 1 (by decide +kernel))
          (covers_range 482 1 (by decide +kernel)))
        (covers_join
          (covers_range 483 1 (by decide +kernel))
          (covers_range 484 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 485 1 (by decide +kernel))
          (covers_range 486 1 (by decide +kernel)))
        (covers_join
          (covers_range 487 1 (by decide +kernel))
          (covers_range 488 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 489 1 (by decide +kernel))
          (covers_range 490 1 (by decide +kernel)))
        (covers_join
          (covers_range 491 1 (by decide +kernel))
          (covers_range 492 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 493 1 (by decide +kernel))
          (covers_range 494 1 (by decide +kernel)))
        (covers_join
          (covers_range 495 1 (by decide +kernel))
          (covers_range 496 1 (by decide +kernel))))))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block497 : Covers 497 513 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_range 497 1 (by decide +kernel))
          (covers_range 498 1 (by decide +kernel)))
        (covers_join
          (covers_range 499 1 (by decide +kernel))
          (covers_range 500 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 501 1 (by decide +kernel))
          (covers_range 502 1 (by decide +kernel)))
        (covers_join
          (covers_range 503 1 (by decide +kernel))
          (covers_range 504 1 (by decide +kernel)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_range 505 1 (by decide +kernel))
          (covers_range 506 1 (by decide +kernel)))
        (covers_join
          (covers_range 507 1 (by decide +kernel))
          (covers_range 508 1 (by decide +kernel))))
      (covers_join
        (covers_join
          (covers_range 509 1 (by decide +kernel))
          (covers_range 510 1 (by decide +kernel)))
        (covers_join
          (covers_range 511 1 (by decide +kernel))
          (covers_range 512 1 (by decide +kernel))))))

private theorem all_cases : Covers 257 513 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          block257
          block273)
        (covers_join
          block289
          block305))
      (covers_join
        (covers_join
          block321
          block337)
        (covers_join
          block353
          block369)))
    (covers_join
      (covers_join
        (covers_join
          block385
          block401)
        (covers_join
          block417
          block433))
      (covers_join
        (covers_join
          block449
          block465)
        (covers_join
          block481
          block497))))

theorem produce (n : ℕ) (lo : 257 ≤ n) (hi : n ≤ 512) :
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧
      q - 1 < Nat.factorial (2 * n + 1) := by
  have hc := all_cases n lo (by omega)
  unfold checkAt at hc
  obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp hc
  exact cert_sound (small_sound _ hp) ht

end ShiftedPrime

theorem OMA.solution : OMA.R_oeis_a343087_R1_H2_R1_H1_R1.H2 :=
  ShiftedPrime.produce
