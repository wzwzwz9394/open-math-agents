import OMAReductions.R_oeis_a343087_R1_H2_R1_H1_R1
-- Credit: @justinehler, @Pampasgras, @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef1d15ca92132f65a7caada23311e71ae78545d9/reductions/oeis-a343087.R1.H2.R1.H1.R1.lean
-- Source: https://github.com/ddanila/lefttosolve/blob/369a8245/proofs/oeis-a213653.R1.H2.R1.H1.lean

/-!
For each n from 22 through 256, take the first n-1 primes and a larger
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
   1607, 1609, 1613]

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


-- At index n - 22, store (additional prime r, length j of the
-- initial segment outside the Pocklington product, witness base a).
private def cases : List (ℕ × ℕ × ℕ) :=
  [(113, 13, 3), (139, 14, 2), (179, 14, 2), (131, 15, 2), (233, 15, 2),
   (127, 16, 2), (137, 16, 2), (113, 17, 2), (191, 18, 2), (223, 18, 2),
   (191, 19, 2), (151, 19, 2), (241, 20, 2), (311, 21, 2), (167, 21, 2),
   (199, 22, 2), (167, 22, 2), (191, 23, 2), (401, 23, 2), (227, 24, 2),
   (277, 25, 2), (197, 25, 2), (257, 26, 2), (263, 26, 2), (233, 27, 2),
   (277, 27, 2), (389, 28, 2), (251, 29, 2), (263, 29, 2), (373, 30, 3),
   (499, 30, 2), (503, 31, 2), (311, 31, 2), (487, 32, 2), (433, 33, 2),
   (283, 33, 2), (281, 34, 3), (587, 34, 3), (457, 35, 2), (739, 35, 2),
   (373, 36, 2), (313, 36, 2), (709, 37, 2), (797, 38, 2), (463, 38, 2),
   (353, 39, 2), (389, 39, 2), (449, 40, 2), (509, 40, 2), (379, 41, 2),
   (541, 42, 2), (983, 42, 2), (379, 43, 2), (379, 43, 2), (647, 44, 2),
   (853, 44, 2), (479, 45, 2), (631, 46, 2), (461, 46, 2), (691, 47, 2),
   (647, 47, 2), (653, 48, 2), (449, 48, 2), (607, 49, 2), (751, 49, 2),
   (461, 50, 2), (463, 51, 2), (491, 51, 2), (523, 52, 2), (617, 52, 2),
   (509, 53, 2), (691, 53, 2), (691, 54, 3), (509, 54, 2), (521, 55, 3),
   (941, 56, 2), (673, 56, 2), (827, 57, 2), (743, 57, 2), (577, 58, 2),
   (571, 58, 2), (691, 59, 2), (643, 59, 2), (1049, 60, 3), (1187, 61, 2),
   (677, 61, 2), (911, 62, 2), (683, 62, 2), (1367, 63, 2), (797, 63, 2),
   (709, 64, 2), (859, 65, 2), (683, 65, 2), (719, 66, 2), (719, 66, 3),
   (1181, 67, 2), (1021, 67, 2), (1583, 68, 2), (1249, 68, 2), (881, 69, 2),
   (997, 70, 2), (997, 70, 2), (839, 71, 2), (743, 71, 2), (929, 72, 2),
   (1103, 72, 2), (1171, 73, 2), (733, 73, 3), (883, 74, 2), (863, 75, 2),
   (773, 75, 2), (1861, 76, 2), (3089, 76, 2), (1051, 77, 2), (2339, 77, 2),
   (1601, 78, 2), (809, 78, 2), (877, 79, 2), (937, 80, 2), (1667, 80, 2),
   (863, 81, 2), (1061, 81, 2), (1009, 82, 2), (1109, 82, 2), (1153, 83, 2),
   (1019, 83, 2), (1609, 84, 2), (1103, 85, 2), (1259, 85, 2), (2371, 86, 2),
   (2633, 86, 2), (907, 87, 2), (967, 87, 2), (997, 88, 2), (1327, 88, 2),
   (1009, 89, 2), (1033, 90, 2), (2441, 90, 2), (1117, 91, 5), (1033, 91, 2),
   (1723, 92, 2), (1091, 92, 2), (1933, 93, 2), (1663, 93, 3), (1301, 94, 2),
   (1223, 95, 2), (1109, 95, 2), (1709, 96, 2), (1193, 96, 2), (1019, 97, 2),
   (1021, 97, 2), (1303, 98, 2), (1693, 98, 2), (1427, 99, 2), (1483, 100, 2),
   (1879, 100, 2), (1697, 101, 2), (1103, 101, 2), (1301, 102, 2), (1459, 102, 2),
   (2347, 103, 2), (1657, 103, 2), (1307, 104, 2), (2063, 105, 2), (2221, 105, 2),
   (1307, 106, 2), (1471, 106, 2), (2687, 107, 2), (1367, 107, 2), (2089, 108, 3),
   (1543, 108, 2), (2039, 109, 2), (1549, 109, 3), (1697, 110, 2), (1993, 111, 2),
   (1483, 111, 3), (1433, 112, 2), (2131, 112, 2), (1571, 113, 2), (1627, 113, 2),
   (1307, 114, 2), (1553, 114, 2), (1877, 115, 2), (1423, 116, 3), (1499, 116, 3),
   (1699, 117, 2), (2053, 117, 2), (2063, 118, 2), (1303, 118, 2), (3079, 119, 2),
   (1451, 119, 2), (2857, 120, 2), (1483, 120, 2), (1459, 121, 2), (1361, 122, 3),
   (1459, 122, 2), (4271, 123, 2), (3461, 123, 2), (4051, 124, 2), (1627, 124, 2),
   (1523, 125, 2), (1583, 125, 2), (2281, 126, 2), (3607, 127, 2), (1753, 127, 3),
   (1523, 128, 2), (1553, 128, 3), (1453, 129, 2), (3607, 129, 2), (1619, 130, 2),
   (2243, 130, 2), (4093, 131, 2), (4007, 132, 2), (2459, 132, 2), (1511, 133, 2),
   (1741, 133, 2), (2591, 134, 2), (2207, 134, 2), (1613, 135, 2), (2269, 135, 2),
   (1993, 136, 2), (1667, 137, 2), (2131, 137, 2), (3259, 138, 2), (1669, 138, 2),
   (4691, 139, 2), (2237, 139, 2), (1913, 140, 2), (2789, 140, 2), (1657, 141, 2),
   (1721, 141, 2), (2003, 142, 2), (2423, 143, 2), (2017, 143, 2), (3257, 144, 2)]

private def checkAt (n : ℕ) : Bool :=
  let v := cases.getD (n - 22) (0, 0, 0)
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

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block22 : Covers 22 27 :=
  covers_range 22 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block27 : Covers 27 32 :=
  covers_range 27 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block32 : Covers 32 37 :=
  covers_range 32 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block37 : Covers 37 42 :=
  covers_range 37 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block42 : Covers 42 47 :=
  covers_range 42 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block47 : Covers 47 52 :=
  covers_range 47 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block52 : Covers 52 57 :=
  covers_range 52 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block57 : Covers 57 62 :=
  covers_range 57 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block62 : Covers 62 67 :=
  covers_range 62 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block67 : Covers 67 72 :=
  covers_range 67 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block72 : Covers 72 77 :=
  covers_range 72 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block77 : Covers 77 82 :=
  covers_range 77 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block82 : Covers 82 87 :=
  covers_range 82 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block87 : Covers 87 92 :=
  covers_range 87 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block92 : Covers 92 97 :=
  covers_range 92 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block97 : Covers 97 102 :=
  covers_range 97 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block102 : Covers 102 107 :=
  covers_range 102 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block107 : Covers 107 112 :=
  covers_range 107 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block112 : Covers 112 117 :=
  covers_range 112 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block117 : Covers 117 122 :=
  covers_range 117 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block122 : Covers 122 127 :=
  covers_range 122 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block127 : Covers 127 132 :=
  covers_range 127 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block132 : Covers 132 137 :=
  covers_range 132 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block137 : Covers 137 142 :=
  covers_range 137 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block142 : Covers 142 147 :=
  covers_range 142 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block147 : Covers 147 152 :=
  covers_range 147 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block152 : Covers 152 157 :=
  covers_range 152 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block157 : Covers 157 162 :=
  covers_range 157 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block162 : Covers 162 167 :=
  covers_range 162 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block167 : Covers 167 172 :=
  covers_range 167 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block172 : Covers 172 177 :=
  covers_range 172 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block177 : Covers 177 182 :=
  covers_range 177 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block182 : Covers 182 187 :=
  covers_range 182 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block187 : Covers 187 192 :=
  covers_range 187 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block192 : Covers 192 197 :=
  covers_range 192 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block197 : Covers 197 202 :=
  covers_range 197 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block202 : Covers 202 207 :=
  covers_range 202 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block207 : Covers 207 212 :=
  covers_range 207 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block212 : Covers 212 217 :=
  covers_range 212 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block217 : Covers 217 222 :=
  covers_range 217 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block222 : Covers 222 227 :=
  covers_range 222 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block227 : Covers 227 232 :=
  covers_range 227 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block232 : Covers 232 237 :=
  covers_range 232 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block237 : Covers 237 242 :=
  covers_range 237 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block242 : Covers 242 247 :=
  covers_range 242 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block247 : Covers 247 252 :=
  covers_range 247 5 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem block252 : Covers 252 257 :=
  covers_range 252 5 (by decide +kernel)

private theorem all_cases : Covers 22 257 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join block22 block27)
          (covers_join block32 (covers_join block37 block42)))
        (covers_join
          (covers_join block47 (covers_join block52 block57))
          (covers_join block62 (covers_join block67 block72))))
      (covers_join
        (covers_join
          (covers_join block77 (covers_join block82 block87))
          (covers_join block92 (covers_join block97 block102)))
        (covers_join
          (covers_join block107 (covers_join block112 block117))
          (covers_join block122 (covers_join block127 block132)))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join block137 (covers_join block142 block147))
          (covers_join block152 (covers_join block157 block162)))
        (covers_join
          (covers_join block167 (covers_join block172 block177))
          (covers_join block182 (covers_join block187 block192))))
      (covers_join
        (covers_join
          (covers_join block197 (covers_join block202 block207))
          (covers_join block212 (covers_join block217 block222)))
        (covers_join
          (covers_join block227 (covers_join block232 block237))
          (covers_join block242 (covers_join block247 block252))))))

theorem produce (n : ℕ) (lo : 22 ≤ n) (hi : n ≤ 256) :
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧
      q - 1 < Nat.factorial (2 * n + 1) := by
  have hc := all_cases n lo (by omega)
  unfold checkAt at hc
  obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp hc
  exact cert_sound (small_sound _ hp) ht

end ShiftedPrime

theorem OMA.solution : OMA.R_oeis_a343087_R1_H2_R1_H1_R1.H1 :=
  ShiftedPrime.produce
