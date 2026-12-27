import FormalConjectures.OEIS.«234360»

/-!
# Disproof of `OeisA234360.conjecture_1`

We refute `OeisA234360.conjecture_1` using the explicit counterexample `n = 4722 > 1`:
for every `1 ≤ k < 4722`, the integer `(k + 1) ^ (4722 - k).totient + k` is composite,
so `OeisA234360.a 4722 = 0`.

All finite checks are verified inside the Lean 4 kernel by pure `rfl` without `native_decide`:
1. Euler's totient `(4722 - k).totient` is computed on `[1, 4721]` by certified trial factoring
   (`fastTotient_eq`).
2. 4329 cases are eliminated by an explicit proper divisor `q_k ∣ (k + 1) ^ m_k + k`
   checked via modular exponentiation and capped-growth lower bounds (`not_prime_of_divCheck`).
3. The remaining 392 cases are eliminated by Fermat's Little Theorem base 2
   (`2 ^ (N_k - 1) % N_k ≠ 1`) using single-occurrence squaring `(acc ^ 2) % n` in 8-bit
   windowed, 64-bit chunked GMP modular exponentiation with strict chunk forcing; the
   42 largest cases are midpoint-split across two independent `rfl` halves
   (`not_prime_of_fermat2Mid`) to keep peak kernel memory low.
-/

namespace OeisA234360C1Disproof

/- ### Section 1: Certified Euler totient on [1, 4721] -/

def findOddFacAux (d : Nat) : Nat → Nat → Nat
  | 0, _ => d
  | fuel + 1, f =>
    if f * f > d then d
    else if d % f == 0 then f
    else findOddFacAux d fuel (f + 2)

def findFac (d : Nat) : Nat :=
  if d % 2 == 0 then 2 else findOddFacAux d 35 3

def fastTotAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, d =>
    if d ≤ 1 then 1
    else
      let p := findFac d
      let q := d / p
      if q % p == 0 then p * fastTotAux fuel q
      else (p - 1) * fastTotAux fuel q

def fastTotient (d : Nat) : Nat := fastTotAux 13 d

private lemma prime_of_no_small_dvd (n B : Nat) (hn : 2 ≤ n)
    (hB : n < B * B) (hno : ∀ g, 2 ≤ g → g < B → ¬ (g ∣ n)) : Nat.Prime n := by
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime hne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_ge2 : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_sq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  have hmf_lt : n.minFac < B := by nlinarith
  exact hno n.minFac hmf_ge2 hmf_lt hmf_dvd

private lemma findOddFacAux_spec (d : Nat) (hd2 : 2 ≤ d) (hdodd : d % 2 = 1) :
    ∀ fuel f, f % 2 = 1 → 3 ≤ f →
      (∀ g, 2 ≤ g → g < f → ¬ (g ∣ d)) →
      d < (f + 2 * fuel) * (f + 2 * fuel) →
      Nat.Prime (findOddFacAux d fuel f) ∧ findOddFacAux d fuel f ∣ d
  | 0, f, _, _, hno, hlt => by
    unfold findOddFacAux
    have hff : d < f * f := by simpa using hlt
    exact ⟨prime_of_no_small_dvd d f hd2 hff hno, dvd_refl d⟩
  | fuel + 1, f, hfodd, hf3, hno, hlt => by
    unfold findOddFacAux
    by_cases hstop : f * f > d
    · rw [if_pos hstop]
      exact ⟨prime_of_no_small_dvd d f hd2 hstop hno, dvd_refl d⟩
    · rw [if_neg hstop]
      by_cases hdvd : d % f == 0
      · rw [if_pos hdvd]
        have hfdvd : f ∣ d := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
        have hfprime : Nat.Prime f := by
          refine prime_of_no_small_dvd f f (by omega) (by nlinarith) ?_
          intro g hg2 hgf hgf_dvd
          exact hno g hg2 hgf (dvd_trans hgf_dvd hfdvd)
        exact ⟨hfprime, hfdvd⟩
      · rw [if_neg hdvd]
        have hnotf : ¬ (f ∣ d) := by
          intro h
          have : (d % f == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h)
          exact hdvd this
        have hnotf1 : ¬ (f + 1 ∣ d) := by
          rintro ⟨q, hq⟩
          have hev : (f + 1) % 2 = 0 := by omega
          have : d % 2 = 0 := by
            rw [hq, Nat.mul_mod, hev]; simp
          omega
        have hno' : ∀ g, 2 ≤ g → g < f + 2 → ¬ (g ∣ d) := by
          intro g hg2 hglt
          by_cases hltf : g < f
          · exact hno g hg2 hltf
          · by_cases heq : g = f
            · subst heq; exact hnotf
            · have heq1 : g = f + 1 := by omega
              subst heq1; exact hnotf1
        have hlt' : d < (f + 2 + 2 * fuel) * (f + 2 + 2 * fuel) := by
          have : f + 2 + 2 * fuel = f + 2 * (fuel + 1) := by ring
          rwa [this]
        exact findOddFacAux_spec d hd2 hdodd fuel (f + 2) (by omega) (by omega) hno' hlt'

private lemma findFac_spec (d : Nat) (hd2 : 2 ≤ d) (hdle : d ≤ 4721) :
    Nat.Prime (findFac d) ∧ findFac d ∣ d := by
  unfold findFac
  by_cases hev : (d % 2 == 0) = true
  · rw [if_pos hev]
    exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hev)⟩
  · rw [if_neg hev]
    have hodd : d % 2 = 1 := by
      have : d % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
      omega
    have hno3 : ∀ g, 2 ≤ g → g < 3 → ¬ (g ∣ d) := by
      intro g hg2 hg3 hgd
      have hg : g = 2 := by omega
      subst hg
      have := Nat.mod_eq_zero_of_dvd hgd
      omega
    exact findOddFacAux_spec d hd2 hodd 35 3 (by omega) (by omega) hno3 (by omega)

private lemma fastTotAux_eq :
    ∀ fuel d, 1 ≤ d → d ≤ 4721 → d < 2 ^ fuel → fastTotAux fuel d = Nat.totient d
  | 0, d, hd1, _, hlt => by
    simp at hlt; omega
  | fuel + 1, d, hd1, hdle, hlt => by
    unfold fastTotAux
    by_cases hdle1 : d ≤ 1
    · rw [if_pos hdle1]
      have hdeq : d = 1 := by omega
      subst hdeq; rfl
    · rw [if_neg hdle1]
      have hd2 : 2 ≤ d := by omega
      rcases findFac_spec d hd2 hdle with ⟨hp, hpdvd⟩
      set p := findFac d
      set q := d / p
      have hp2 : 2 ≤ p := hp.two_le
      have hpq : p * q = d := Nat.mul_div_cancel' hpdvd
      have hq1 : 1 ≤ q := by nlinarith
      have hq_le : q ≤ 4721 := by
        have : q ≤ d := Nat.div_le_self d p
        omega
      have hq_lt : q < 2 ^ fuel := by
        have h2q : 2 * q ≤ d := by nlinarith
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hih : fastTotAux fuel q = Nat.totient q := fastTotAux_eq fuel q hq1 hq_le hq_lt
      by_cases hqp : (q % p == 0) = true
      · rw [if_pos hqp, hih]
        have hdvd_q : p ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hqp)
        rw [← hpq, Nat.totient_mul_of_prime_of_dvd hp hdvd_q]
      · rw [if_neg hqp, hih]
        have hndvd : ¬ (p ∣ q) := by
          intro h
          exact hqp (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hndvd
        rw [← hpq, Nat.totient_mul hcop, Nat.totient_prime hp]

private lemma fastTotient_eq (d : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 4721) :
    fastTotient d = Nat.totient d := by
  unfold fastTotient
  exact fastTotAux_eq 13 d hd1 hd (by omega)

/- ### Section 2: Modular-divisor verifier and soundness -/

def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, q =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % q else acc
      powModAux fuel acc' ((b * b) % q) (e / 2) q

def capPowAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, cap =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then min (acc * b) cap else acc
      capPowAux fuel acc' (min (b * b) cap) (e / 2) cap

def divCheck (k q : Nat) : Bool :=
  let m := fastTotient (4722 - k)
  q ≥ 2 &&
    (powModAux 13 1 ((k + 1) % q) m q + k) % q == 0 &&
    min (capPowAux 13 1 (k + 1) m (q + 1) + k) (q + 1) == q + 1

private lemma powModAux_eq (q : Nat) :
    ∀ fuel acc b e, e < 2 ^ fuel →
      powModAux fuel acc b e q % q = (acc * b ^ e) % q
  | 0, acc, b, e, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModAux]
  | fuel + 1, acc, b, e, he => by
    unfold powModAux
    by_cases he0 : (e == 0) = true
    · rw [if_pos he0]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0; simp
    · rw [if_neg he0]
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_eq q fuel _ _ (e / 2) hdiv]
      have hsq : ((b * b) % q) ^ (e / 2) % q = (b ^ (2 * (e / 2))) % q := by
        rw [← Nat.pow_mod, show b * b = b ^ 2 by ring, ← pow_mul]
      by_cases hodd : (e % 2 == 1) = true
      · rw [if_pos hodd]
        have he1 : e % 2 = 1 := beq_iff_eq.mp hodd
        have heeq : 2 * (e / 2) + 1 = e := by omega
        calc (((acc * b) % q) * ((b * b) % q) ^ (e / 2)) % q
            = (((acc * b) % q) % q * (((b * b) % q) ^ (e / 2) % q)) % q := by
                rw [Nat.mul_mod]
          _ = (((acc * b) % q) * (b ^ (2 * (e / 2)) % q)) % q := by
                rw [Nat.mod_mod, hsq]
          _ = (acc * b * b ^ (2 * (e / 2))) % q := by
                rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % q := by
                rw [mul_assoc, ← pow_succ', heeq]
      · rw [if_neg hodd]
        have he0' : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        have heeq : 2 * (e / 2) = e := by omega
        calc (acc * ((b * b) % q) ^ (e / 2)) % q
            = (acc % q * (((b * b) % q) ^ (e / 2) % q)) % q := by
                rw [Nat.mul_mod]
          _ = (acc % q * (b ^ (2 * (e / 2)) % q)) % q := by
                rw [hsq]
          _ = (acc * b ^ (2 * (e / 2))) % q := by
                rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % q := by
                rw [heeq]

private lemma capPowAux_le (cap : Nat) :
    ∀ fuel acc b e, 1 ≤ b → capPowAux fuel acc b e cap ≤ acc * b ^ e
  | 0, acc, b, e, hb => by
    unfold capPowAux
    have h1 : 1 ≤ b ^ e := Nat.one_le_pow e b (by omega)
    calc acc = acc * 1 := (mul_one acc).symm
      _ ≤ acc * b ^ e := Nat.mul_le_mul_left acc h1
  | fuel + 1, acc, b, e, hb => by
    unfold capPowAux
    by_cases he0 : (e == 0) = true
    · rw [if_pos he0]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0; simp
    · rw [if_neg he0]
      have hbb_le : min (b * b) cap ≤ b * b := Nat.min_le_left _ _
      by_cases hcap0 : cap = 0
      · subst hcap0
        have hzero : ∀ f a bb ee, capPowAux f a bb ee 0 ≤ a := by
          intro f
          induction f with
          | zero => intro a bb ee; simp [capPowAux]
          | succ f ih =>
            intro a bb ee
            unfold capPowAux
            split_ifs
            · exact le_refl a
            · exact le_trans (ih _ _ _) (by simp)
            · exact ih _ _ _
        have h1 : 1 ≤ b ^ e := Nat.one_le_pow e b (by omega)
        by_cases hodd : (e % 2 == 1) = true
        · rw [if_pos hodd]
          dsimp only
          have hle0 := hzero fuel (min (acc * b) 0) (min (b * b) 0) (e / 2)
          rw [Nat.min_zero] at hle0 ⊢
          exact le_trans hle0 (Nat.zero_le _)
        · rw [if_neg hodd]
          calc capPowAux fuel acc (min (b * b) 0) (e / 2) 0
              ≤ acc := hzero fuel acc _ (e / 2)
            _ = acc * 1 := (mul_one acc).symm
            _ ≤ acc * b ^ e := Nat.mul_le_mul_left acc h1
      · have hbb_ge1 : 1 ≤ min (b * b) cap := by
          have h1 : 1 ≤ b * b := by nlinarith
          omega
        have hpow_le : (min (b * b) cap) ^ (e / 2) ≤ b ^ (2 * (e / 2)) := by
          calc (min (b * b) cap) ^ (e / 2)
              ≤ (b * b) ^ (e / 2) := Nat.pow_le_pow_left hbb_le _
            _ = (b ^ 2) ^ (e / 2) := by rw [sq]
            _ = b ^ (2 * (e / 2)) := (pow_mul b 2 _).symm
        by_cases hodd : (e % 2 == 1) = true
        · rw [if_pos hodd]
          have he1 : e % 2 = 1 := beq_iff_eq.mp hodd
          have heeq : 2 * (e / 2) + 1 = e := by omega
          calc capPowAux fuel (min (acc * b) cap) (min (b * b) cap) (e / 2) cap
              ≤ min (acc * b) cap * (min (b * b) cap) ^ (e / 2) :=
                capPowAux_le cap fuel (min (acc * b) cap) (min (b * b) cap) (e / 2) hbb_ge1
            _ ≤ (acc * b) * b ^ (2 * (e / 2)) :=
                Nat.mul_le_mul (Nat.min_le_left _ _) hpow_le
            _ = acc * b ^ e := by rw [mul_assoc, ← pow_succ', heeq]
        · rw [if_neg hodd]
          have he0' : e % 2 = 0 := by
            have : e % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
            omega
          have heeq : 2 * (e / 2) = e := by omega
          calc capPowAux fuel acc (min (b * b) cap) (e / 2) cap
              ≤ acc * (min (b * b) cap) ^ (e / 2) :=
                capPowAux_le cap fuel acc (min (b * b) cap) (e / 2) hbb_ge1
            _ ≤ acc * b ^ (2 * (e / 2)) := Nat.mul_le_mul_left acc hpow_le
            _ = acc * b ^ e := by rw [heeq]

private lemma not_prime_of_divCheck (k q : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721)
    (hcheck : divCheck k q = true) :
    ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k) := by
  dsimp only [divCheck] at hcheck
  have htot : fastTotient (4722 - k) = (4722 - k).totient :=
    fastTotient_eq (4722 - k) (by omega) (by omega)
  rw [htot] at hcheck
  set m := (4722 - k).totient
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨hq2, hmod⟩, hgrow⟩
  have hm_lt : m < 2 ^ 13 := by
    have hle : m ≤ 4722 - k := Nat.totient_le (4722 - k)
    omega
  have hpm : powModAux 13 1 ((k + 1) % q) m q % q = ((k + 1) ^ m) % q := by
    rw [powModAux_eq q 13 1 ((k + 1) % q) m hm_lt, one_mul, ← Nat.pow_mod]
  have hNmod : ((k + 1) ^ m + k) % q = 0 := by
    calc ((k + 1) ^ m + k) % q
        = (((k + 1) ^ m % q) + k % q) % q := Nat.add_mod _ _ _
      _ = ((powModAux 13 1 ((k + 1) % q) m q % q) + k % q) % q := by rw [hpm]
      _ = (powModAux 13 1 ((k + 1) % q) m q + k) % q := (Nat.add_mod _ _ _).symm
      _ = 0 := hmod
  have hcap_le : q + 1 ≤ (k + 1) ^ m + k := by
    have h1 : q + 1 ≤ capPowAux 13 1 (k + 1) m (q + 1) + k := by
      have := Nat.min_le_left (capPowAux 13 1 (k + 1) m (q + 1) + k) (q + 1)
      omega
    have h2 : capPowAux 13 1 (k + 1) m (q + 1) ≤ 1 * (k + 1) ^ m :=
      capPowAux_le (q + 1) 13 1 (k + 1) m (by omega)
    rw [one_mul] at h2
    omega
  have hq_lt : q < (k + 1) ^ m + k := by omega
  have hq_dvd : q ∣ (k + 1) ^ m + k := Nat.dvd_of_mod_eq_zero hNmod
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hq_dvd with h1 | hself
  · omega
  · omega

/- ### Section 3: Single-occurrence `^ 2 % n` GMP Fermat base-2 verifier and midpoint-split soundness -/

def powMulAux : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then acc * b else acc
      powMulAux fuel acc' (b * b) (e / 2)

def powNat (b e : Nat) : Nat := powMulAux 15 1 b e

def splitChunksAux (base : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if e == 0 then acc
    else splitChunksAux base fuel (e / base) ((e % base) :: acc)

def pow2Win8Pow (acc n w : Nat) : Nat :=
  let a1 := (acc ^ 2) % n
  let a2 := (a1 ^ 2) % n
  let a3 := (a2 ^ 2) % n
  let a4 := (a3 ^ 2) % n
  let a5 := (a4 ^ 2) % n
  let a6 := (a5 ^ 2) % n
  let a7 := (a6 ^ 2) % n
  let a8 := (a7 ^ 2) % n
  (a8 * (2 ^ w)) % n

def pow2Chunk64Pow (acc n c : Nat) : Nat :=
  let a0 := pow2Win8Pow acc n (c / 72057594037927936)
  let c1 := c % 72057594037927936
  let a1 := pow2Win8Pow a0 n (c1 / 281474976710656)
  let c2 := c1 % 281474976710656
  let a2 := pow2Win8Pow a1 n (c2 / 1099511627776)
  let c3 := c2 % 1099511627776
  let a3 := pow2Win8Pow a2 n (c3 / 4294967296)
  let c4 := c3 % 4294967296
  let a4 := pow2Win8Pow a3 n (c4 / 16777216)
  let c5 := c4 % 16777216
  let a5 := pow2Win8Pow a4 n (c5 / 65536)
  let c6 := c5 % 65536
  let a6 := pow2Win8Pow a5 n (c6 / 256)
  pow2Win8Pow a6 n (c6 % 256)

def pow2ModChunks64Pow (n : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc =>
    let acc' := pow2Chunk64Pow acc n c
    if acc' == 0 then 0 else pow2ModChunks64Pow n cs acc'

def cand (k : Nat) : Nat :=
  powNat (k + 1) (fastTotient (4722 - k)) + k

def fermat2Fail (k : Nat) : Bool :=
  let n := cand k
  let chunks := splitChunksAux 18446744073709551616 1000 (n - 1) []
  pow2ModChunks64Pow n chunks 1 % n != 1

-- Recompute the stored midpoint residue before independently checking both halves.
private def midpoint (k midIdx : Nat) : Nat :=
  let n := cand k
  let chunks := splitChunksAux 18446744073709551616 1000 (n - 1) []
  pow2ModChunks64Pow n (chunks.take midIdx) 1 % n

def fermat2Mid1 (k midIdx midVal : Nat) : Bool :=
  let n := cand k
  let chunks := splitChunksAux 18446744073709551616 1000 (n - 1) []
  pow2ModChunks64Pow n (chunks.take midIdx) 1 % n == midVal

def fermat2Mid2 (k midIdx midVal : Nat) : Bool :=
  let n := cand k
  let chunks := splitChunksAux 18446744073709551616 1000 (n - 1) []
  pow2ModChunks64Pow n (chunks.drop midIdx) midVal % n != 1

private lemma powMulAux_eq :
    ∀ fuel acc b e, e < 2 ^ fuel → powMulAux fuel acc b e = acc * b ^ e
  | 0, acc, b, e, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powMulAux]
  | fuel + 1, acc, b, e, he => by
    unfold powMulAux
    by_cases he0 : (e == 0) = true
    · rw [if_pos he0]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0; simp
    · rw [if_neg he0]
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powMulAux_eq fuel _ (b * b) (e / 2) hdiv]
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [show b * b = b ^ 2 by ring, ← pow_mul]
      by_cases hodd : (e % 2 == 1) = true
      · rw [if_pos hodd, hsq]
        have he1 : e % 2 = 1 := beq_iff_eq.mp hodd
        have heeq : 2 * (e / 2) + 1 = e := by omega
        rw [mul_assoc, ← pow_succ', heeq]
      · rw [if_neg hodd, hsq]
        have he0' : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        have heeq : 2 * (e / 2) = e := by omega
        rw [heeq]

private lemma powNat_eq (b e : Nat) (he : e < 2 ^ 15) : powNat b e = b ^ e := by
  unfold powNat
  rw [powMulAux_eq 15 1 b e he, one_mul]

private lemma cand_eq (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721) :
    cand k = (k + 1) ^ (4722 - k).totient + k := by
  unfold cand
  have htot : fastTotient (4722 - k) = (4722 - k).totient :=
    fastTotient_eq (4722 - k) (by omega) (by omega)
  have hm_lt : (4722 - k).totient < 2 ^ 15 := by
    have hle : (4722 - k).totient ≤ 4722 - k := Nat.totient_le (4722 - k)
    omega
  rw [htot, powNat_eq (k + 1) _ hm_lt]

private lemma cand_ge_three (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721) :
    3 ≤ (k + 1) ^ (4722 - k).totient + k := by
  have hm_pos : 1 ≤ (4722 - k).totient := Nat.totient_pos.mpr (by omega)
  have hpow : k + 1 ≤ (k + 1) ^ (4722 - k).totient := by
    calc k + 1 = (k + 1) ^ 1 := (pow_one (k + 1)).symm
      _ ≤ (k + 1) ^ (4722 - k).totient := Nat.pow_le_pow_right (by omega) hm_pos
  omega

private lemma cand_bound_gen (k m a b c d : Nat)
    (hm_le : m ≤ b) (hk1_le : k + 1 ≤ 2 ^ a) (hk_lt : k < 2 ^ a)
    (h1 : a ≤ a * b) (h2 : a * b + 1 ≤ c * d) :
    ((k + 1) ^ m + k) - 1 < (2 ^ c) ^ d := by
  have hpow_le : (k + 1) ^ m ≤ (2 ^ a) ^ b :=
    le_trans (Nat.pow_le_pow_left hk1_le m)
      (Nat.pow_le_pow_right (Nat.two_pow_pos a) hm_le)
  have hsum : (k + 1) ^ m + k < (2 ^ a) ^ b + 2 ^ a :=
    Nat.add_lt_add_of_le_of_lt hpow_le hk_lt
  have h2_le : (2 ^ a) ^ b + 2 ^ a ≤ (2 ^ c) ^ d := by
    rw [← pow_mul, ← pow_mul]
    have hle1 : 2 ^ a ≤ 2 ^ (a * b) := Nat.pow_le_pow_right Nat.zero_lt_two h1
    have hadd : 2 ^ (a * b) + 2 ^ (a * b) = 2 ^ (a * b + 1) := by
      rw [pow_succ, mul_two]
    have hle2 : 2 ^ (a * b + 1) ≤ 2 ^ (c * d) := Nat.pow_le_pow_right Nat.zero_lt_two h2
    exact le_trans (Nat.add_le_add_left hle1 _) (hadd ▸ hle2)
  exact lt_of_le_of_lt (Nat.sub_le _ 1) (lt_of_lt_of_le hsum h2_le)

private lemma cand_sub_one_lt (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721) :
    ((k + 1) ^ (4722 - k).totient + k) - 1 < (2 ^ 64) ^ 1000 :=
  cand_bound_gen k (4722 - k).totient 13 4721 64 1000
    (le_trans (Nat.totient_le (4722 - k)) (by omega)) (by omega) (by omega)
    (by decide) (by decide)

private def evalChunks (base : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => evalChunks base cs (acc * base + c)

private lemma evalChunks_append (base : Nat) :
    ∀ l1 l2 acc, evalChunks base (l1 ++ l2) acc = evalChunks base l2 (evalChunks base l1 acc)
  | [], _, _ => rfl
  | c :: cs, l2, acc => evalChunks_append base cs l2 (acc * base + c)

private lemma evalChunks_acc (base : Nat) :
    ∀ cs x, evalChunks base cs x = x * base ^ cs.length + evalChunks base cs 0
  | [], x => by simp [evalChunks]
  | c :: cs, x => by
    simp only [evalChunks, List.length_cons, zero_mul, zero_add]
    rw [evalChunks_acc base cs (x * base + c), evalChunks_acc base cs c]
    have hpow : base ^ (cs.length + 1) = base * base ^ cs.length := by
      rw [pow_succ, mul_comm]
    rw [hpow]
    ring

private lemma splitChunksAux_eval (base : Nat) (hbase : 2 ≤ base) :
    ∀ fuel e acc, e < base ^ fuel →
      evalChunks base (splitChunksAux base fuel e acc) 0 =
        e * base ^ acc.length + evalChunks base acc 0
  | 0, e, acc, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [splitChunksAux]
  | fuel + 1, e, acc, he => by
    unfold splitChunksAux
    by_cases he0 : (e == 0) = true
    · rw [if_pos he0]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0; simp
    · rw [if_neg he0]
      have hdiv_lt : e / base < base ^ fuel := by
        have hpow : base ^ (fuel + 1) = base * base ^ fuel := by
          rw [pow_succ, mul_comm]
        rw [hpow] at he
        exact Nat.div_lt_of_lt_mul he
      rw [splitChunksAux_eval base hbase fuel (e / base) ((e % base) :: acc) hdiv_lt]
      simp only [List.length_cons, evalChunks, zero_mul, zero_add]
      rw [evalChunks_acc base acc (e % base)]
      have hpow : base ^ (acc.length + 1) = base * base ^ acc.length := by
        rw [pow_succ, mul_comm]
      have hdm : base * (e / base) + e % base = e := Nat.div_add_mod e base
      rw [hpow]
      calc e / base * (base * base ^ acc.length) + (e % base * base ^ acc.length + evalChunks base acc 0)
          = (base * (e / base) + e % base) * base ^ acc.length + evalChunks base acc 0 := by ring
        _ = e * base ^ acc.length + evalChunks base acc 0 := by rw [hdm]

private lemma sq_mod_step (a b k n : Nat) (h : a % n = b ^ k % n) :
    ((a ^ 2) % n) % n = b ^ (2 * k) % n := by
  rw [Nat.mod_mod, Nat.pow_mod, h, ← Nat.pow_mod, ← pow_mul, mul_comm k 2]

private lemma pow2Win8Pow_mod (acc n w : Nat) :
    pow2Win8Pow acc n w % n = (acc ^ 256 * 2 ^ w) % n := by
  dsimp only [pow2Win8Pow]
  have h0 : acc % n = acc ^ 1 % n := by simp
  have h1 := sq_mod_step _ acc 1 n h0
  have h2 := sq_mod_step _ acc 2 n h1
  have h3 := sq_mod_step _ acc 4 n h2
  have h4 := sq_mod_step _ acc 8 n h3
  have h5 := sq_mod_step _ acc 16 n h4
  have h6 := sq_mod_step _ acc 32 n h5
  have h7 := sq_mod_step _ acc 64 n h6
  have h8 := sq_mod_step _ acc 128 n h7
  rw [Nat.mod_mod, Nat.mul_mod, h8, ← Nat.mul_mod]

private lemma pow2Win8Pow_compose (a acc A E w n : Nat)
    (h : a % n = (acc ^ A * 2 ^ E) % n) :
    pow2Win8Pow a n w % n = (acc ^ (A * 256) * 2 ^ (E * 256 + w)) % n := by
  rw [pow2Win8Pow_mod]
  calc (a ^ 256 * 2 ^ w) % n
      = ((a ^ 256 % n) * (2 ^ w % n)) % n := Nat.mul_mod _ _ _
    _ = (((a % n) ^ 256 % n) * (2 ^ w % n)) % n := by rw [Nat.pow_mod]
    _ = ((((acc ^ A * 2 ^ E) % n) ^ 256 % n) * (2 ^ w % n)) % n := by rw [h]
    _ = (((acc ^ A * 2 ^ E) ^ 256 % n) * (2 ^ w % n)) % n := by rw [← Nat.pow_mod]
    _ = ((acc ^ A * 2 ^ E) ^ 256 * 2 ^ w) % n := (Nat.mul_mod _ _ _).symm
    _ = (acc ^ (A * 256) * 2 ^ (E * 256 + w)) % n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]

private lemma pow2Chunk64Pow_mod (acc n c : Nat) :
    pow2Chunk64Pow acc n c % n = (acc ^ (2 ^ 64) * 2 ^ c) % n := by
  dsimp only [pow2Chunk64Pow]
  have h0 : acc % n = (acc ^ 1 * 2 ^ 0) % n := by simp
  have h1 := pow2Win8Pow_compose _ acc 1 0 (c / 72057594037927936) n h0
  have h2 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 / 281474976710656) n h1
  have h3 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 % 281474976710656 / 1099511627776) n h2
  have h4 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 % 281474976710656 % 1099511627776 / 4294967296) n h3
  have h5 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 / 16777216) n h4
  have h6 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 % 16777216 / 65536) n h5
  have h7 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 % 16777216 % 65536 / 256) n h6
  have h8 := pow2Win8Pow_compose _ acc _ _ (c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 % 16777216 % 65536 % 256) n h7
  rw [h8]
  have hexpA : 1 * 256 * 256 * 256 * 256 * 256 * 256 * 256 * 256 = 2 ^ 64 := by decide
  have hexpE :
      (((((((0 * 256 + c / 72057594037927936) * 256 +
        c % 72057594037927936 / 281474976710656) * 256 +
        c % 72057594037927936 % 281474976710656 / 1099511627776) * 256 +
        c % 72057594037927936 % 281474976710656 % 1099511627776 / 4294967296) * 256 +
        c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 / 16777216) * 256 +
        c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 % 16777216 / 65536) * 256 +
        c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 % 16777216 % 65536 / 256) * 256 +
        c % 72057594037927936 % 281474976710656 % 1099511627776 % 4294967296 % 16777216 % 65536 % 256 = c := by
    omega
  rw [hexpA, hexpE]

private lemma pow2ModChunks64Pow_mod (n : Nat) :
    ∀ cs acc e, acc % n = 2 ^ e % n →
      pow2ModChunks64Pow n cs acc % n = 2 ^ (evalChunks (2 ^ 64) cs e) % n
  | [], acc, e, hacc => by simpa [pow2ModChunks64Pow, evalChunks] using hacc
  | c :: cs, acc, e, hacc => by
    unfold pow2ModChunks64Pow
    have hstep : pow2Chunk64Pow acc n c % n = 2 ^ (e * 2 ^ 64 + c) % n := by
      rw [pow2Chunk64Pow_mod]
      calc (acc ^ (2 ^ 64) * 2 ^ c) % n
          = ((acc ^ (2 ^ 64) % n) * (2 ^ c % n)) % n := Nat.mul_mod _ _ _
        _ = (((acc % n) ^ (2 ^ 64) % n) * (2 ^ c % n)) % n := by rw [Nat.pow_mod]
        _ = (((2 ^ e % n) ^ (2 ^ 64) % n) * (2 ^ c % n)) % n := by rw [hacc]
        _ = (((2 ^ e) ^ (2 ^ 64) % n) * (2 ^ c % n)) % n := by rw [← Nat.pow_mod]
        _ = ((2 ^ e) ^ (2 ^ 64) * 2 ^ c) % n := (Nat.mul_mod _ _ _).symm
        _ = 2 ^ (e * 2 ^ 64 + c) % n := by rw [← pow_mul, ← pow_add]
    by_cases h0 : (pow2Chunk64Pow acc n c == 0) = true
    · rw [if_pos h0]
      have hzero : pow2Chunk64Pow acc n c = 0 := beq_iff_eq.mp h0
      rw [hzero, Nat.zero_mod] at hstep
      simp only [evalChunks]
      rw [evalChunks_acc (2 ^ 64) cs (e * 2 ^ 64 + c)]
      have hpow_pos : 1 ≤ (2 ^ 64) ^ cs.length := Nat.one_le_pow _ _ (by positivity)
      have h2zero : (2 ^ (e * 2 ^ 64 + c)) ^ ((2 ^ 64) ^ cs.length) % n = 0 := by
        rw [Nat.pow_mod, ← hstep, zero_pow (by omega), Nat.zero_mod]
      rw [pow_add, pow_mul, Nat.mul_mod, h2zero, zero_mul, Nat.zero_mod]
    · rw [if_neg h0]
      exact pow2ModChunks64Pow_mod n cs (pow2Chunk64Pow acc n c) (e * 2 ^ 64 + c) hstep

private lemma not_prime_of_fermat2_fail (n : Nat) (hn3 : 3 ≤ n)
    (hfail : 2 ^ (n - 1) % n ≠ 1) : ¬ n.Prime := by
  intro hp
  have : Fact n.Prime := ⟨hp⟩
  have h2ne : ((2 : Nat) : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h0
    have hle : n ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hflt : ((2 : Nat) : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hcast : ((2 ^ (n - 1) : Nat) : ZMod n) = ((1 : Nat) : ZMod n) := by
    simpa using hflt
  have hmodeq : 2 ^ (n - 1) ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmod : 2 ^ (n - 1) % n = 1 % n := hmodeq
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod
  exact hfail hmod

private lemma not_prime_of_fermat2Fail (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721)
    (hcheck : fermat2Fail k = true) :
    ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k) := by
  dsimp only [fermat2Fail] at hcheck
  rw [cand_eq k hk1 hk2] at hcheck
  set n := (k + 1) ^ (4722 - k).totient + k
  have hn3 : 3 ≤ n := cand_ge_three k hk1 hk2
  have hn_lt : n - 1 < (2 ^ 64) ^ 1000 := cand_sub_one_lt k hk1 hk2
  have hne1 : pow2ModChunks64Pow n (splitChunksAux 18446744073709551616 1000 (n - 1) []) 1 % n ≠ 1 :=
    bne_iff_ne.mp hcheck
  have hbase_eq : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
  rw [hbase_eq] at hne1
  have heval := splitChunksAux_eval (2 ^ 64) (by decide) 1000 (n - 1) [] hn_lt
  simp only [List.length_nil, pow_zero, mul_one, evalChunks, add_zero] at heval
  have hmod := pow2ModChunks64Pow_mod n (splitChunksAux (2 ^ 64) 1000 (n - 1) []) 1 0 (by simp)
  rw [heval] at hmod
  rw [hmod] at hne1
  exact not_prime_of_fermat2_fail n hn3 hne1

private lemma not_prime_of_fermat2Mid (k midIdx midVal : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721)
    (h1 : fermat2Mid1 k midIdx midVal = true)
    (h2 : fermat2Mid2 k midIdx midVal = true) :
    ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k) := by
  dsimp only [fermat2Mid1] at h1
  dsimp only [fermat2Mid2] at h2
  rw [cand_eq k hk1 hk2] at h1 h2
  set n := (k + 1) ^ (4722 - k).totient + k
  have hn3 : 3 ≤ n := cand_ge_three k hk1 hk2
  have hn_lt : n - 1 < (2 ^ 64) ^ 1000 := cand_sub_one_lt k hk1 hk2
  have hbase_eq : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
  rw [hbase_eq] at h1 h2
  set cs := splitChunksAux (2 ^ 64) 1000 (n - 1) []
  have h1eq : pow2ModChunks64Pow n (cs.take midIdx) 1 % n = midVal := beq_iff_eq.mp h1
  have h2ne : pow2ModChunks64Pow n (cs.drop midIdx) midVal % n ≠ 1 := bne_iff_ne.mp h2
  have hmod1 := pow2ModChunks64Pow_mod n (cs.take midIdx) 1 0 (by simp)
  set e1 := evalChunks (2 ^ 64) (cs.take midIdx) 0
  have hmid : midVal % n = 2 ^ e1 % n := by
    rw [← h1eq, Nat.mod_mod, hmod1]
  have hmod2 := pow2ModChunks64Pow_mod n (cs.drop midIdx) midVal e1 hmid
  have happ : evalChunks (2 ^ 64) (cs.drop midIdx) e1 = evalChunks (2 ^ 64) cs 0 := by
    rw [← evalChunks_append, List.take_append_drop]
  have heval := splitChunksAux_eval (2 ^ 64) (by decide) 1000 (n - 1) [] hn_lt
  simp only [List.length_nil, pow_zero, mul_one, evalChunks, add_zero] at heval
  rw [happ, heval] at hmod2
  rw [hmod2] at h2ne
  exact not_prime_of_fermat2_fail n hn3 h2ne

/- ### Section 4: Certificate data (all defs grouped before parallel theorems) -/

def mid_583 : Nat := eval% midpoint 583 297
def mid_779 : Nat := eval% midpoint 779 296
def mid_805 : Nat := eval% midpoint 805 295
def mid_953 : Nat := eval% midpoint 953 291
def mid_1025 : Nat := eval% midpoint 1025 289
def mid_745 : Nat := eval% midpoint 745 286
def mid_1105 : Nat := eval% midpoint 1105 286
def mid_1115 : Nat := eval% midpoint 1115 285
def mid_301 : Nat := eval% midpoint 301 284
def mid_379 : Nat := eval% midpoint 379 281
def mid_1253 : Nat := eval% midpoint 1253 279
def mid_323 : Nat := eval% midpoint 323 278
def mid_1073 : Nat := eval% midpoint 1073 277
def mid_1039 : Nat := eval% midpoint 1039 276
def mid_455 : Nat := eval% midpoint 455 276
def mid_253 : Nat := eval% midpoint 253 270
def mid_509 : Nat := eval% midpoint 509 268
def mid_1043 : Nat := eval% midpoint 1043 265
def mid_1069 : Nat := eval% midpoint 1069 264
def mid_1553 : Nat := eval% midpoint 1553 262
def mid_1601 : Nat := eval% midpoint 1601 259
def mid_1483 : Nat := eval% midpoint 1483 257
def mid_191 : Nat := eval% midpoint 191 256
def mid_1673 : Nat := eval% midpoint 1673 255
def mid_725 : Nat := eval% midpoint 725 254
def mid_781 : Nat := eval% midpoint 781 253
def mid_893 : Nat := eval% midpoint 893 251
def mid_389 : Nat := eval% midpoint 389 249
def mid_119 : Nat := eval% midpoint 119 248
def mid_1729 : Nat := eval% midpoint 1729 242
def mid_1735 : Nat := eval% midpoint 1735 240
def mid_607 : Nat := eval% midpoint 607 238
def mid_1739 : Nat := eval% midpoint 1739 236
def mid_917 : Nat := eval% midpoint 917 234
def mid_1993 : Nat := eval% midpoint 1993 234
def mid_1631 : Nat := eval% midpoint 1631 233
def mid_193 : Nat := eval% midpoint 193 230
def mid_1087 : Nat := eval% midpoint 1087 229
def mid_1127 : Nat := eval% midpoint 1127 228
def mid_89 : Nat := eval% midpoint 89 227
def mid_1097 : Nat := eval% midpoint 1097 221
def mid_2183 : Nat := eval% midpoint 2183 220

def midFermatKs : List Nat := [
  583, 779, 805, 953, 1025, 745, 1105, 1115, 301, 379, 1253, 323, 1073, 1039, 455, 253,
  509, 1043, 1069, 1553, 1601, 1483, 191, 1673, 725, 781, 893, 389, 119, 1729, 1735, 607,
  1739, 917, 1993, 1631, 193, 1087, 1127, 89, 1097, 2183
]

def fermatBucket_0 : List Nat := [827]
def fermatBucket_1 : List Nat := [1979]
def fermatBucket_2 : List Nat := [1457]
def fermatBucket_3 : List Nat := [91]
def fermatBucket_4 : List Nat := [2081]
def fermatBucket_5 : List Nat := [1447]
def fermatBucket_6 : List Nat := [1789]
def fermatBucket_7 : List Nat := [2305]
def fermatBucket_8 : List Nat := [109]
def fermatBucket_9 : List Nat := [2345]
def fermatBucket_10 : List Nat := [2071]
def fermatBucket_11 : List Nat := [2215]
def fermatBucket_12 : List Nat := [227]
def fermatBucket_13 : List Nat := [2455]
def fermatBucket_14 : List Nat := [1565]
def fermatBucket_15 : List Nat := [1663]
def fermatBucket_16 : List Nat := [1787]
def fermatBucket_17 : List Nat := [813]
def fermatBucket_18 : List Nat := [849]
def fermatBucket_19 : List Nat := [405]
def fermatBucket_20 : List Nat := [2111]
def fermatBucket_21 : List Nat := [557]
def fermatBucket_22 : List Nat := [2561]
def fermatBucket_23 : List Nat := [2153]
def fermatBucket_24 : List Nat := [321]
def fermatBucket_25 : List Nat := [1149]
def fermatBucket_26 : List Nat := [279]
def fermatBucket_27 : List Nat := [591]
def fermatBucket_28 : List Nat := [513]
def fermatBucket_29 : List Nat := [2251]
def fermatBucket_30 : List Nat := [1311]
def fermatBucket_31 : List Nat := [231]
def fermatBucket_32 : List Nat := [1777]
def fermatBucket_33 : List Nat := [1371]
def fermatBucket_34 : List Nat := [2293]
def fermatBucket_35 : List Nat := [1419]
def fermatBucket_36 : List Nat := [2147]
def fermatBucket_37 : List Nat := [1397]
def fermatBucket_38 : List Nat := [2551]
def fermatBucket_39 : List Nat := [2177]
def fermatBucket_40 : List Nat := [2645]
def fermatBucket_41 : List Nat := [1807]
def fermatBucket_42 : List Nat := [1545]
def fermatBucket_43 : List Nat := [2423]
def fermatBucket_44 : List Nat := [2227]
def fermatBucket_45 : List Nat := [2651]
def fermatBucket_46 : List Nat := [1623]
def fermatBucket_47 : List Nat := [1665]
def fermatBucket_48 : List Nat := [2599]
def fermatBucket_49 : List Nat := [2821]
def fermatBucket_50 : List Nat := [1059]
def fermatBucket_51 : List Nat := [2287]
def fermatBucket_52 : List Nat := [1695]
def fermatBucket_53 : List Nat := [501]
def fermatBucket_54 : List Nat := [921]
def fermatBucket_55 : List Nat := [1773]
def fermatBucket_56 : List Nat := [2765]
def fermatBucket_57 : List Nat := [2573]
def fermatBucket_58 : List Nat := [2933]
def fermatBucket_59 : List Nat := [2801]
def fermatBucket_60 : List Nat := [
  2507, 2240, 690, 1842, 3847, 4200
]
def fermatBucket_61 : List Nat := [
  3025, 592, 2440, 126, 4095, 4312
]
def fermatBucket_62 : List Nat := [
  3029, 3629, 2588, 1712, 4029
]
def fermatBucket_63 : List Nat := [
  2317, 3033, 1476, 2636, 3777, 4142, 4590
]
def fermatBucket_64 : List Nat := [
  2713, 2733, 2102, 3799, 3963, 3978, 4673, 4689
]
def fermatBucket_65 : List Nat := [
  2103, 3515, 540, 2252, 4265, 3624
]
def fermatBucket_66 : List Nat := [
  688, 1838, 3217, 3805, 3638, 3966, 4703
]
def fermatBucket_67 : List Nat := [
  560, 2054, 1374, 2884, 3752, 4194
]
def fermatBucket_68 : List Nat := [
  724, 1462, 3287, 1236, 3700, 3798
]
def fermatBucket_69 : List Nat := [
  548, 2018, 1584, 1776, 3958, 4284
]
def fermatBucket_70 : List Nat := [
  764, 202, 3781, 1938, 3306, 3678
]
def fermatBucket_71 : List Nat := [
  518, 2056, 2614, 3351, 3498, 4400
]
def fermatBucket_72 : List Nat := [
  496, 2224, 2770, 2104, 3602, 4561
]
def fermatBucket_73 : List Nat := [
  790, 1282, 3695, 2920, 4011, 3336
]
def fermatBucket_74 : List Nat := [
  470, 1917, 156, 372, 3246, 4373
]
def fermatBucket_75 : List Nat := [
  63, 2204, 82, 198, 3528, 4465
]
def fermatBucket_76 : List Nat := [
  386, 1996, 1732, 2004, 2412, 4329
]
def fermatBucket_77 : List Nat := [
  1034, 2865, 2704, 2907, 3486, 4012
]
def fermatBucket_78 : List Nat := [
  1046, 1774, 1440, 552, 3512, 3864
]
def fermatBucket_79 : List Nat := [
  1060, 2475, 2517, 3465, 3806, 3918, 4476
]
def fermatBucket_80 : List Nat := [
  3155, 2265, 1432, 2967, 3592, 4082
]
def fermatBucket_81 : List Nat := [
  1148, 2086, 2811, 1524, 4125, 4186, 4633
]
def fermatBucket_82 : List Nat := [
  3163, 2391, 3739, 78, 4255, 3372
]
def fermatBucket_83 : List Nat := [
  628, 2078, 2620, 2184, 2472, 4342
]
def fermatBucket_84 : List Nat := [
  1010, 2217, 1230, 3134, 2706, 4146, 4588
]
def fermatBucket_85 : List Nat := [
  3089, 1257, 1308, 3737, 4133, 4110
]
def fermatBucket_86 : List Nat := [
  2377, 3331, 246, 3207, 3694, 3600
]
def fermatBucket_87 : List Nat := [
  808, 2000, 3195, 2272, 3939, 4409
]
def fermatBucket_88 : List Nat := [
  766, 1954, 2660, 1332, 2592, 4317, 4446
]
def fermatBucket_89 : List Nat := [
  1304, 752, 1386, 2462, 3945, 4389, 4546
]
def fermatBucket_90 : List Nat := [
  428, 532, 3069, 3040, 3448, 3742
]
def fermatBucket_91 : List Nat := [
  614, 1466, 1912, 1302, 3849, 4172
]
def fermatBucket_92 : List Nat := [
  1408, 1096, 2188, 1686, 3656, 3908
]
def fermatBucket_93 : List Nat := [
  1450, 134, 3601, 3603, 3458, 4621
]
def fermatBucket_94 : List Nat := [
  916, 2067, 576, 3110, 2822
]
def fermatBucket_95 : List Nat := [
  586, 1886, 810, 162, 2214
]
def fermatBucket_96 : List Nat := [
  1520, 1868, 924, 3501, 2700, 4597
]
def fermatBucket_97 : List Nat := [
  3275, 2661, 382, 3677, 8, 4455
]
def fermatBucket_98 : List Nat := [
  1030, 1054, 786, 1908, 72, 4449
]
def fermatBucket_99 : List Nat := [
  13, 1947, 122, 3561, 2352, 4487
]
def fermatBucket_100 : List Nat := [
  344, 368, 3689, 2016, 4103
]
def fermatBucket_101 : List Nat := [
  3293, 704, 2973, 2356, 4339, 4555
]
def fermatBucket_102 : List Nat := [
  1364, 2619, 2955, 2888, 2676, 4202, 4599
]
def fermatBucket_103 : List Nat := [
  1136, 2139, 3583, 3757, 3464, 4477
]
def fermatBucket_104 : List Nat := [
  1678, 424, 2450, 1422, 3304
]
def fermatBucket_105 : List Nat := [
  620, 1424, 2048, 3637, 2692
]
def fermatBucket_106 : List Nat := [
  1114, 844, 302, 3147, 3483
]
def fermatBucket_107 : List Nat := [
  3091, 494, 2138, 3663, 3070
]

def fermatBuckets : List (List Nat) := [fermatBucket_0, fermatBucket_1, fermatBucket_2, fermatBucket_3, fermatBucket_4, fermatBucket_5, fermatBucket_6, fermatBucket_7, fermatBucket_8, fermatBucket_9, fermatBucket_10, fermatBucket_11, fermatBucket_12, fermatBucket_13, fermatBucket_14, fermatBucket_15, fermatBucket_16, fermatBucket_17, fermatBucket_18, fermatBucket_19, fermatBucket_20, fermatBucket_21, fermatBucket_22, fermatBucket_23, fermatBucket_24, fermatBucket_25, fermatBucket_26, fermatBucket_27, fermatBucket_28, fermatBucket_29, fermatBucket_30, fermatBucket_31, fermatBucket_32, fermatBucket_33, fermatBucket_34, fermatBucket_35, fermatBucket_36, fermatBucket_37, fermatBucket_38, fermatBucket_39, fermatBucket_40, fermatBucket_41, fermatBucket_42, fermatBucket_43, fermatBucket_44, fermatBucket_45, fermatBucket_46, fermatBucket_47, fermatBucket_48, fermatBucket_49, fermatBucket_50, fermatBucket_51, fermatBucket_52, fermatBucket_53, fermatBucket_54, fermatBucket_55, fermatBucket_56, fermatBucket_57, fermatBucket_58, fermatBucket_59, fermatBucket_60, fermatBucket_61, fermatBucket_62, fermatBucket_63, fermatBucket_64, fermatBucket_65, fermatBucket_66, fermatBucket_67, fermatBucket_68, fermatBucket_69, fermatBucket_70, fermatBucket_71, fermatBucket_72, fermatBucket_73, fermatBucket_74, fermatBucket_75, fermatBucket_76, fermatBucket_77, fermatBucket_78, fermatBucket_79, fermatBucket_80, fermatBucket_81, fermatBucket_82, fermatBucket_83, fermatBucket_84, fermatBucket_85, fermatBucket_86, fermatBucket_87, fermatBucket_88, fermatBucket_89, fermatBucket_90, fermatBucket_91, fermatBucket_92, fermatBucket_93, fermatBucket_94, fermatBucket_95, fermatBucket_96, fermatBucket_97, fermatBucket_98, fermatBucket_99, fermatBucket_100, fermatBucket_101, fermatBucket_102, fermatBucket_103, fermatBucket_104, fermatBucket_105, fermatBucket_106, fermatBucket_107]

def inFermatBuckets (k : Nat) : Bool := fermatBuckets.any (fun b => b.contains k)

def checkDivChunk : Nat → List Nat → Bool
  | _, [] => true
  | k, w :: ws =>
    (if w == 0 then inFermatBuckets k
     else if w == 1 then midFermatKs.contains k
     else divCheck k w) && checkDivChunk (k + 1) ws

def divChunk_0 : List Nat := [
  65537, 30403, 1021, 41, 61, 13159, 1077161, 0, 19661, 23, 199, 1237, 0, 61, 593, 2638517461414323934721, 7, 11, 2543, 11527,
  1543, 2221, 211, 11, 402214093, 131, 1783, 366559146832937941, 11, 11, 5, 7303651, 47, 19, 149, 25395817, 207412089253, 17, 983, 33487,
  47, 1607, 26480191, 113, 41, 11, 37649, 279211, 13, 89, 29, 7, 2546430052911872431, 461, 16811, 262166279, 53, 37, 29, 23,
  14245177483993, 4531789, 0, 1117, 23, 47, 421, 5531, 2131, 19, 5, 0, 7, 11, 97, 149, 37, 0, 11, 24495995683,
  50871283585942649, 0, 6337, 11, 127, 1711153, 443, 43, 1, 2521, 0, 435300097, 29, 11, 103, 2503, 20056973, 8291, 1136779469611, 13009
]

def divChunk_1 : List Nat := [
  1931, 1723, 1987, 937, 461, 11, 19, 31, 0, 641, 2903, 2221, 79, 32971, 83, 11, 331, 282059, 1, 3701,
  167784644749, 0, 11, 107, 1723, 0, 11, 281, 331463649362389, 14033, 5, 1217296603, 19777, 0, 459293, 307, 13903, 157, 4153, 211,
  19, 367, 23, 797, 103, 2861, 409, 18371001797, 61, 163061, 7639813903, 23, 6049246633, 29, 17, 0, 7, 23, 327347, 104731862903,
  43, 0, 223, 179, 11833, 2777, 149759, 378793, 709, 47, 1794523, 2887, 11, 103867367, 1204219, 31, 463, 23, 19, 1123,
  21313, 26849, 1201, 11, 857, 3169, 353, 9173, 46681365727, 59, 1, 179623, 1, 193, 1171, 15817, 10361453, 0, 7, 313
]

def divChunk_2 : List Nat := [
  83, 0, 53, 347, 13, 9416423, 39070523, 269, 29, 131, 11, 127037, 31, 3389, 223, 42649, 11, 13, 563, 971,
  1613, 89, 211, 23, 17, 45641, 0, 41, 19079, 12487, 0, 79, 11, 463, 1653923, 5, 11, 127, 48523, 595817,
  7, 13931, 19, 31, 3041, 0, 23, 7, 15859, 41, 11799869, 911, 1, 3313, 19, 2113, 251, 13162809551, 11, 631,
  443, 7669301, 25050241, 41, 139, 739799, 29, 317, 59, 1213, 5, 3067, 17, 29, 89, 293, 7229, 8659513, 0, 547,
  56828792623, 88801, 17168709091, 4793, 991, 349211, 19, 538049, 20470575973, 43, 22027, 49391, 11, 79, 79, 13, 7, 397, 11, 487
]

def divChunk_3 : List Nat := [
  1, 0, 6231750635482783, 4553677, 3463, 1405367, 5243597, 7337269, 3327302261879, 1493, 7, 239, 179, 5791, 211, 5, 37, 52666463, 198049361, 974009,
  0, 13, 1, 10193, 7, 1399, 724777, 29, 4799, 1867, 5, 11, 315448949, 59, 13, 14557, 11, 1481, 10259, 6949,
  3187, 23, 69827, 0, 5598833, 61, 4931, 816971, 257, 19, 2329053523, 29, 7, 11, 16529, 100166327, 61, 17, 3391, 1303,
  1753, 30839, 1578361, 279731, 127, 43, 641, 0, 16025327, 1336637, 43, 0, 2090461, 2311, 53, 293, 67, 2741, 1, 11,
  37, 0, 43, 227, 237689, 0, 13, 7, 1, 29, 977927, 233, 952921, 71, 89, 331, 569, 727, 47, 4649
]

def divChunk_4 : List Nat := [
  71, 11, 409, 5857, 0, 47, 881, 571, 17, 101, 23, 8997102367919, 313981, 6277, 2252900059, 7, 1791301957301, 61, 11287, 375212993,
  101, 81097, 42473, 0, 2202913, 101, 2689, 0, 101503, 21499, 11, 439, 53, 37, 491, 5, 7, 461, 19, 31,
  20149, 1999, 26717, 139, 619640237, 241, 23, 653, 103, 83, 5, 79, 6449, 491, 1, 461, 151429, 438616963, 11543767, 499,
  47, 1433, 4157, 109, 26203, 79, 15437943173, 19, 3637, 0, 1484386391, 7, 509, 41, 43, 269, 25307, 127, 11, 74719,
  42709, 883, 202327, 181, 1617437, 7, 19, 53, 4399987, 397, 5, 54907, 7, 0, 193, 0, 388697, 29, 800441, 7
]

def divChunk_5 : List Nat := [
  0, 19, 11, 5202479, 4791911, 19, 547, 863916499, 1, 311, 5, 181537, 0, 6551, 29, 1153, 307, 0, 281, 114451,
  19, 67, 1015624889, 1291, 179, 107, 29, 1493208083, 130829, 13, 75678817, 0, 31, 11, 29, 5387, 7772730077029, 1109, 199, 0,
  11, 80387, 47, 23, 347, 11, 887, 0, 114102949, 101, 1103, 0, 27529, 304021, 15643, 5, 0, 5715071, 239644033, 0,
  157, 709, 278651, 83, 10169, 50741, 14628937, 2672303, 13337, 4507670483, 10321, 2584279, 29, 331183, 1231, 0, 54331243, 89, 199, 23,
  2185871, 19, 1, 7, 11, 0, 691, 67, 11, 11, 0, 0, 107, 839, 37, 5, 61, 1801, 4809881, 543971
]

def divChunk_6 : List Nat := [
  19, 9133, 19, 19613527, 7, 239333, 1, 4127, 109, 101, 5, 6373, 17, 0, 29, 17, 418207, 23535779, 521, 0,
  1877, 12343, 18439, 727, 2901985337, 379, 373, 0, 11, 59, 5, 2633, 83, 1301, 2273, 179, 359, 1621, 107, 11,
  43, 29, 7194908883887750191, 31982720183, 1367, 35975431, 43, 307, 73, 4287743, 11, 2886774433, 2890267, 1847, 23, 2080223, 52567, 13753634632733299, 28657, 11939,
  1487571979, 59, 16433, 17, 5443, 1303, 535842776033, 7, 91753, 361640161, 5, 43, 13, 107, 132472441, 345089, 11, 11, 352226612561, 23813,
  13560089, 7, 347, 102229, 6841, 23, 19, 0, 6551, 0, 563, 97103, 1949, 894206128087, 64153, 19, 3203, 61, 1097, 499
]

def divChunk_7 : List Nat := [
  17, 107, 7, 0, 29, 19, 769, 507079, 6193609, 23, 773, 13, 67, 107, 2893805729, 5, 11, 109, 1380259, 41,
  25943, 59, 7687, 0, 1, 53, 53, 31, 193, 107, 29, 53, 6353, 19, 499, 1151, 89, 7, 401, 59,
  143490590753, 769, 37, 354337, 1, 1489, 23, 941, 65233509667, 48626219, 59, 0, 822946175203079, 1931, 13, 3119, 64301, 3279264733, 1913, 223,
  11, 59, 17053, 0, 131, 0, 11, 4441, 17, 23, 31, 19, 7, 131, 2549, 11, 6761, 14369, 1, 223,
  1, 19, 48571, 293, 1567, 0, 51449, 409, 619159, 0, 5, 7589, 23, 7, 47, 3714061339537, 1123, 113, 647, 56393
]

def divChunk_8 : List Nat := [
  19, 359, 251, 79, 1, 9001, 67, 0, 67, 0, 5, 53, 0, 149, 37, 29, 107, 179, 16317917657, 13,
  359370889, 1553, 131, 18691510001, 43, 881, 0, 1093, 19, 509867, 11, 8638234483, 11, 47, 359, 751, 953, 23, 73, 12443339,
  1193, 761, 157, 0, 4267926149, 13103, 29, 19, 0, 709, 17, 461, 153895778041, 131, 563, 47917, 7, 14633, 7075853, 99793,
  23, 390151, 59, 22853, 11, 140983, 85843, 13, 44621, 172399, 5, 229, 5791, 599, 2267, 113, 107, 37, 9801645223, 3673,
  13, 89, 80677, 301583, 17, 11, 11, 601, 31, 457, 7309, 7, 1, 13, 80240603, 97373, 83, 11, 137, 253853
]

def divChunk_9 : List Nat := [
  409, 61, 149, 23189, 17, 13982057, 53, 631, 2029, 241, 23, 191, 19421, 23, 3096623, 0, 1, 103, 11, 7,
  0, 227, 459883776376289, 0, 5281, 31, 19, 593, 101, 43, 46567757, 1901, 2251, 19, 1601, 17, 83, 5657, 494651, 857,
  521, 11, 11, 9127, 31, 1795543, 337, 11, 461083613, 518831, 103, 11027, 1, 11, 7, 23827, 23, 1399, 13, 41512905647,
  10429, 163, 547, 6163, 53, 887, 201731, 811, 1291, 5009, 612407, 13, 211, 11, 89, 149, 19, 503, 61, 743,
  11, 19, 12373, 1279, 23, 11, 11, 827, 37, 7, 733, 29, 35257, 23, 17, 13597, 33754501111, 461, 251, 23
]

def divChunk_10 : List Nat := [
  487, 3061, 24836359841, 23, 1871, 73, 572027, 137, 11, 0, 331, 467, 53503, 1663, 109, 83, 117681887, 197, 19, 99289,
  17, 1723, 13627, 7753, 1, 37, 241169, 1117, 23, 0, 5, 6723641, 98959338719, 0, 103, 76819, 25771, 106438372955249, 1, 11,
  79, 11, 1, 181, 257, 0, 2381, 32993, 23, 29, 5, 11, 1429, 0, 199, 51713, 19, 4815337, 0, 0,
  30517, 10501, 1229, 1381, 991, 223, 239, 3011, 1, 277481203, 31, 131, 1, 1103, 23, 5, 31, 197, 307, 11,
  658176114259, 563, 43, 167, 3203, 29, 1, 199, 61, 163, 5, 107, 167, 65051599, 599, 0, 1, 8263, 69492893, 1193
]

def divChunk_11 : List Nat := [
  109125975606757, 129460777, 1020839, 2939, 1, 11, 349, 29, 59, 151, 2804237, 31, 1787, 0, 1, 1281523, 771245179, 11, 333031468691, 47,
  914443, 53, 42727, 103, 89, 3550351357019, 1, 125117, 2063, 7, 503, 41, 110206627639, 6414519967, 181, 0, 8693, 2063, 11, 17,
  13, 167, 10729, 29, 2011, 24889, 15331, 0, 0, 719, 5, 11, 167, 5227, 11471, 5, 47, 2309, 4120141, 23,
  11, 5393653, 11, 61493449781, 7, 34413623, 107, 1873, 1319, 23, 19, 366961139, 29, 17, 149, 199, 841400101, 23, 89, 1987,
  401, 7349, 263, 86209, 56848747, 19, 71, 43, 7127, 647, 229, 18793, 23, 233, 1553, 1994897, 3088961, 1246925089, 733, 19
]

def divChunk_12 : List Nat := [
  11, 235559, 421, 167, 19, 13, 487, 17, 83, 34637149609, 5, 73318974266726408332451, 4697645273, 41, 13318611109, 11, 67, 188291, 307, 133073,
  1321, 9127, 13, 29, 53, 449, 3154103, 71, 11, 0, 5, 101, 4181202738991, 503, 7, 0, 47, 75389, 54767, 4241,
  5, 158832691, 19, 169598327, 1547593, 103, 107, 277747, 509, 4507, 49853, 5879, 1, 1123, 31, 7, 0, 1619, 16901, 11,
  37, 47, 31, 1789, 736436927279, 127, 1423, 20295727, 19, 23, 1033, 30449, 11, 1549, 23, 5, 3499, 1423, 5813, 1409806589,
  104870833, 0, 97, 26099316403, 37, 31, 884269, 1025153, 11, 631, 2083, 2887, 17, 41, 1361, 17, 6982957, 7, 881, 373
]

def divChunk_13 : List Nat := [
  496365241, 0, 23, 0, 79, 112670431, 3947, 0, 12407440469, 127, 0, 53, 17, 78277, 67, 181, 11, 39236369, 7, 467,
  27632791, 233, 9391, 21347, 23, 545863, 11, 131, 1109, 23, 5, 0, 7, 163, 2426730987894853, 5981, 1015392869, 11, 11, 63323609,
  7757, 8037847, 2687, 17, 2963, 4007, 491, 6173, 2659, 271, 5, 6491, 14713, 23, 11, 2377, 19, 743, 97, 653,
  19, 5280703, 210403769, 0, 127, 861089, 164826821, 20297, 41, 11, 0, 71, 37, 0, 7, 19, 823, 45197, 13, 45659,
  11, 29710643, 83, 43, 23, 0, 3041, 67, 229, 52804931, 5, 11273, 30293, 233, 1833487, 5, 0, 67, 11, 181
]

def divChunk_14 : List Nat := [
  691, 44851, 661, 673, 12111263, 132247, 19391054681, 0, 101, 31, 8803, 79, 23, 11, 41, 11, 37, 2014423, 0, 8177957,
  263, 0, 1010473, 0, 11, 277, 13, 719, 81533, 227, 71, 0, 6959, 29, 719, 508810969111, 23, 19, 39863, 0,
  113, 167, 293, 98317, 7, 89, 0, 43, 17, 0, 5, 211, 199, 11, 29, 43, 0, 107, 71, 41,
  499, 0, 14821, 230693, 19, 0, 57038591, 2243, 11, 43, 5, 5969597, 997, 263, 2141, 0, 919, 433, 347, 17,
  161377, 13217, 1, 19, 12343, 11437, 7, 986659, 23, 345413, 23, 23, 11, 7, 163, 73, 133391, 191, 223, 5223227
]

def divChunk_15 : List Nat := [
  7, 379, 31, 11, 23, 7757, 43, 7, 4013, 39381487741, 915611, 331, 6121, 29, 79, 42624088739, 29, 83, 17977, 0,
  53, 53, 23, 0, 217773503677, 26699, 47, 37, 199, 132863, 5, 23, 607, 19, 13, 11, 23, 313, 61, 41,
  29, 11, 29, 37, 0, 53, 373, 17, 359, 3301, 18665849849, 1949, 1, 4063356233, 23, 5, 69389, 11, 79, 23,
  6827, 269, 1327, 97, 0, 74896313, 557, 17, 103, 11, 7, 109, 4470143, 199, 487, 103, 61, 385599293, 71, 127,
  11, 1123, 1063, 0, 7, 487, 43, 1069, 47, 109, 30649, 11, 67, 37, 197, 4093, 764131, 199, 17, 7109
]

def divChunk_16 : List Nat := [
  1, 23, 11, 23, 3089, 257, 1849663, 11, 421, 2098333580129, 5998380301, 4898863, 61, 149, 397, 479, 29, 37, 448045144199, 383,
  23, 1063, 0, 47, 2659, 456923689, 933269, 809, 19, 19, 1, 2749, 163, 23917, 11, 5, 203213, 61, 83, 197,
  11, 19, 2651344727, 40697887, 97861, 12799, 1301963771533, 7, 4327277, 17246179, 251, 23, 67, 53, 37, 283, 1093, 11, 71, 29,
  3119, 29, 0, 11789, 0, 94207, 9927917, 71, 487, 23, 229, 23735561, 1, 61, 29, 5, 7431749477, 0, 9749, 78273141409,
  433, 84731, 244003, 17, 41, 0, 541, 1595952847, 31, 167, 44579, 7103, 3407, 3257, 0, 347, 7, 101, 23, 593
]

def divChunk_17 : List Nat := [
  743, 134639007751, 19, 18741386448853, 1489, 109, 137, 149, 463321, 179, 5, 0, 19, 457, 45131, 142061, 165603211, 17, 3191, 67,
  53, 23, 443, 11, 131, 875299, 67, 43, 1, 239, 252536143, 0, 4969, 11, 1, 439, 1801, 103, 1, 307,
  78713, 23, 23549, 23, 23, 21924091643, 43, 43, 8329, 71, 5, 12495761, 7, 8123, 109033693, 5, 11, 764317, 175084420669, 7,
  221909, 11, 25439, 101, 13, 13630156429, 597086122131173, 47, 2803, 389, 131, 149, 0, 0, 2203771, 0, 0, 13, 28866151, 59,
  7, 23, 149, 257903, 179, 6469919, 0, 11, 0, 31, 47, 197, 592895959, 19, 7, 994670359, 173, 19, 12281718571, 67
]

def divChunk_18 : List Nat := [
  967, 9794506879, 71, 1470488207, 23, 11, 0, 1815449, 18199, 11, 379, 11, 167, 746749, 17404531, 409, 157, 4437725191, 31, 271,
  11, 1223, 7400807, 1465611205772878771, 373, 1039, 1030272705239, 43, 353, 76736411, 191, 907, 29, 11, 257, 67, 241, 0, 1579, 17,
  239, 0, 107, 7, 647, 4027, 139, 319849, 41, 11, 19, 839, 12289, 11, 227, 13, 19, 4391, 443, 1283,
  42718927, 67, 131, 53, 97, 53, 69601849, 0, 59, 19, 5, 2203, 23, 1505539577206771, 1171, 5, 223, 83, 7, 6840941,
  487, 13, 2999, 5683, 89213, 0, 271, 157, 19, 73, 29, 43220267, 1011137, 19406599, 13, 259784616131, 1063, 599, 323478263, 7
]

def divChunk_19 : List Nat := [
  127, 19, 330793598957519, 227, 11, 5541397, 7, 0, 7691, 20441, 41, 0, 19, 31, 47, 44939, 0, 181, 41, 11,
  7, 150747217, 29, 1288691, 347, 89, 12433, 2137, 3678841, 862307, 5, 13669, 11, 67, 599, 493082209, 10613, 0, 17, 173,
  14251001, 23, 25951, 27773, 71, 23, 0, 383, 7, 1669, 1543, 29, 59, 0, 233, 29, 101693, 223, 71, 89,
  277, 1441841803, 2477, 101, 29, 11, 433, 10459, 71, 3433, 47, 157769, 17, 200983, 3938990009, 107, 239, 803053, 0, 929,
  137, 246923, 521, 1427, 541, 1493, 11, 46760797, 19, 17, 5, 197, 1, 72169810403, 23, 0, 59, 7, 11, 0
]

def divChunk_20 : List Nat := [
  1049, 89, 13, 0, 277, 23, 42937, 103, 37, 19, 5, 1553129, 19373, 103183, 47, 0, 33047897339, 0, 184969, 139,
  1710197, 71, 454213, 17, 37, 19, 8247945191, 26830681, 23, 773, 11, 41, 1998477402637427, 211, 241, 1291, 116329, 263, 23, 61,
  11, 2551, 43, 167, 19, 1637029, 4758043, 0, 149, 463, 5, 443, 149, 0, 22583418201193, 0, 131, 39541, 11, 2713,
  4674797, 389, 89, 11, 29311, 23, 0, 13, 359, 2273, 0, 2543, 439, 337, 408923, 16901, 503, 0, 14593, 1627,
  0, 7, 2432848900630513, 23, 11, 0, 79, 107, 7, 249217, 43, 29129, 79, 3006763, 151, 43, 3023, 557789, 1427, 765043
]

def divChunk_21 : List Nat := [
  503, 0, 0, 0, 419, 1061, 23, 96643, 167, 29, 0, 1093, 1521643, 299857, 139571189, 5, 7, 1619, 13477, 14341,
  19, 6619, 402049, 20117, 71, 29, 23, 5763827, 11, 11, 5, 137, 655757, 1019, 97, 4889, 163, 0, 0, 19,
  11, 509, 239, 43, 557, 4283, 0, 283239729511373, 103, 41, 11, 7, 0, 113, 19, 5, 53, 53, 7, 20161,
  347, 263, 11, 11, 71, 28423513, 376811, 13, 1713277273, 97, 5, 149, 7, 170846561, 241, 977, 0, 29723, 8087, 89,
  29, 401, 1, 0, 31, 37, 484609, 0, 349, 103, 5, 32443, 19, 242797, 11, 134081, 1151, 1747, 864621743, 223
]

def divChunk_22 : List Nat := [
  3343, 67, 733, 0, 281, 11, 13, 199, 29, 37, 17, 43, 59, 0, 0, 1297, 0, 2639999, 419, 43,
  1879, 7, 1432979, 0, 1487989, 2706419, 0, 54721, 71, 329428733, 15039784271, 2251877, 20786179, 10007, 1097, 7, 229, 139, 9067, 0,
  256607723, 149, 15990043, 163, 17, 118633, 17879894257, 17, 10009, 19, 0, 0, 59, 613, 29, 211, 7, 3607, 419687, 613,
  11, 499, 11, 7, 0, 47363, 7933, 29, 19, 1061403996173, 16691027, 0, 509, 11, 919, 5, 366511, 30259, 2825759, 281,
  476868919, 4960981, 653, 11, 53, 53, 0, 364682653, 3907, 11, 266937999173, 39563, 0, 11, 19, 17, 21618251102179, 151, 7, 353
]

def divChunk_23 : List Nat := [
  9426892949, 13907, 191, 197, 0, 89, 107, 12256087, 251, 1487, 5, 1127612393, 71, 233, 37, 599, 0, 23415832213, 241, 1319,
  5, 2221, 2999, 29, 8291, 1193, 7, 967, 29, 19, 920167, 144925388079122531, 17, 11, 109, 67, 691, 2341, 479, 428221,
  7, 37, 12226163231, 2184769, 0, 15423477263, 3623, 7, 19, 11, 5, 0, 37381007, 269, 29, 0, 14633, 2931239632457, 107, 479,
  97, 7, 823, 17, 4561, 1700664340357, 21008706151, 73, 2100173, 1613, 5, 6689, 65551, 681536123, 53, 2966897, 0, 59, 435709, 13,
  17, 29, 7, 17, 251, 2333, 977, 19, 11, 19, 0, 1988360191, 1667, 1200000121, 4513, 5, 43, 424861, 1266241, 5231809585019
]

def divChunk_24 : List Nat := [
  17, 31, 67, 422369, 269, 11, 4451, 149, 23, 75516289, 5, 0, 28643, 1051, 7068384147841, 59, 4133498137, 179, 3522651961, 41,
  19, 53, 0, 9511, 7, 1996220207, 3643, 491, 389, 14897, 61, 1205213578386677, 31, 23, 56377, 2727121, 3470741, 227, 1301, 0,
  21283, 74796016915729, 341647, 19, 6863, 17317, 43, 25576373, 656371, 0, 27271, 88321, 5150987, 727, 0, 1109, 83, 1711207, 1429, 3621744157,
  11, 0, 28867, 11340643, 262149488149, 269, 7, 383956801, 29, 3830666222121397, 5, 0, 83, 7, 0, 5, 11, 29, 43, 12892403,
  6916812229, 19, 11, 158272905779, 1489, 269, 47, 19697, 23, 15541, 109, 463, 11, 1831, 7, 827, 53, 256019, 23, 37
]

def divChunk_25 : List Nat := [
  47207, 43, 149, 23, 41, 37, 0, 127, 7, 7451, 1087, 61165098727, 1459, 2347, 26670132893, 5, 0, 79, 24197, 19,
  2953, 19, 97, 4831, 27799169, 674347, 29, 2145769, 140970157264291, 357823, 233, 127, 2243, 17, 61, 11, 11, 87044077, 630017, 4621,
  8369021, 61, 29, 635087, 107, 37813, 73, 863, 509, 53, 0, 40129, 206188182103, 631, 443, 593, 29, 115613, 11, 59,
  0, 139, 659, 37, 163, 3022819, 47, 17, 11, 59, 11, 137401399, 0, 37, 953, 2237, 3853, 61493, 117213377, 29339,
  1153, 11, 313, 136963, 859, 1787, 28571, 0, 67, 11831, 5, 0, 7, 29, 19609, 5, 13, 27084433, 0, 7
]

def divChunk_26 : List Nat := [
  37, 11, 11, 971, 54421, 53, 2003, 14431, 11, 13, 5, 83, 23, 0, 117133, 29, 37, 23, 0, 0,
  7, 479, 47, 22003, 43, 2293, 7070639, 41, 179827, 2055041, 506647, 33941, 353, 53, 7, 0, 3919, 191, 11443, 107,
  31, 164653, 29, 17, 0, 151523, 47, 30091, 12735773, 136769, 0, 29, 17, 19, 15361, 53, 11, 4021, 877, 0,
  0, 5653, 7, 311, 59, 92387, 1307, 3105299413, 283, 11, 191436071, 29, 17, 641, 13, 0, 127, 563, 8739637, 51246641,
  29, 113, 48002838011, 7, 1279, 35244589, 761, 41, 36241, 2689, 17489, 0, 31, 1303, 6131, 22199231, 2852970097, 7, 1217, 0
]

def divChunk_27 : List Nat := [
  11, 157, 3257491477, 0, 379, 0, 53, 83, 2029786063, 23, 5, 2473, 0, 13, 317532139, 113, 314883494953, 193, 7, 89,
  107, 233, 67, 31, 23473, 10853, 79, 37, 19, 251, 23, 1998504527, 0, 56925199, 449, 43, 2081, 787, 1497803, 823903,
  11, 6053, 6163, 19, 79, 11, 3169, 19, 31, 9581401, 23, 94317491, 13, 7, 12583, 5, 17161715624959, 17, 26053, 58217,
  59, 1399, 2213, 29, 0, 57413, 1129511, 7, 59, 0, 5, 1669, 2963, 11, 1012079, 25847, 709, 9084204907, 32693, 181,
  307, 13716361847, 1313806288037, 796259, 389, 59, 5527, 3862039, 11, 264403, 5, 1374743, 1889, 1879, 349, 3049716149, 29, 20171981, 53, 53
]

def divChunk_28 : List Nat := [
  0, 448793, 103, 59, 881, 17, 62895773909, 47, 173, 7, 0, 167, 53, 28843, 44021, 65245293143581, 31, 3581, 1529252929, 461,
  0, 0, 17, 6138149207, 23, 23, 11601893763547, 197, 2111, 3793, 1091, 562273, 19, 67, 83, 9613, 7274892812754920611, 1471133, 19, 17,
  2556234689, 191, 539155021, 31, 7, 479, 29, 6701, 107, 27357798595607, 5, 7, 17025131, 269, 761, 229, 11, 727, 59221, 17,
  4019, 19, 9857, 21701, 0, 67, 349, 31883, 1062343, 2191620849631, 2581669, 421, 163, 2777, 17, 3691, 19, 9337619, 11, 107,
  476911, 19, 43, 0, 353, 397, 267893, 0, 11, 1783, 5, 23, 241, 541, 374893, 13, 14149, 31, 11, 163
]

def divChunk_29 : List Nat := [
  23983307, 53, 2341, 193, 59, 269, 0, 23, 577, 787, 5, 278981, 387313, 59, 41, 277, 1489, 23, 19, 0,
  599, 821, 67, 59, 17, 137, 83, 241, 452629, 499, 61, 11, 0, 41, 103, 5351, 31723, 251, 11, 6347303723535686547035640769069,
  1571, 113, 761, 4217, 317, 251, 11801, 109, 1307, 167, 83, 53, 19, 2377, 0, 5, 7, 23, 167746861, 7879,
  11, 1067862307, 349, 157, 430873, 42461, 0, 238415227, 4331024499911, 439, 37, 19, 0, 1620594808109, 1913, 1051, 41, 139, 49178710243499, 28635031,
  49620143, 821, 223441, 457, 499, 1031, 13, 11, 211, 6217, 151, 7, 33113, 43, 19, 5, 2978560111, 19, 97, 2414117285689
]

def divChunk_30 : List Nat := [
  3148333, 17401, 8006893, 13, 71, 16069, 960306343, 9343, 509, 859, 127, 401, 7, 200723, 19, 11, 239, 19236963447677, 761, 11,
  29, 619, 23, 37, 0, 13, 1201, 1453, 0, 63853, 156577491209, 11, 0, 1979, 390289, 286499, 1459, 6563, 14826731, 0,
  6126664363, 107, 11, 11, 1163, 163, 101, 6317, 82997, 29, 59, 13, 23, 24247, 7, 16613389231, 4909, 155399, 977, 11,
  17, 866003, 354097, 131, 701, 11, 19, 32755318171, 0, 0, 11, 28149967, 17086543, 174257, 8893, 5, 216373, 13, 29, 577,
  17, 60161, 7, 47, 41, 19, 11, 10477, 0, 83, 0, 257, 1959090271, 277393789, 13, 3008422678783, 323467, 37, 68443, 33914219
]

def divChunk_31 : List Nat := [
  23, 147514799, 229, 7, 97, 7283, 101, 163, 5179513, 0, 179623, 59, 277, 61, 31, 17083879433, 532919, 1951, 73939, 2802062261,
  2243, 179, 149, 79, 1109, 11, 1733, 211, 17, 11, 167, 139, 139, 0, 173, 113, 677, 29, 7, 47,
  2079375510853001, 11, 11, 53, 397, 7, 0, 251, 277, 3376140521513, 5, 61, 11, 107, 0, 398863, 129917, 859, 61, 7,
  456713479, 19, 0, 47, 23, 29, 7, 47, 13, 29, 9133, 37, 41, 3727, 79, 48150752711, 31, 43, 103, 41,
  11, 733177, 5569, 239, 197, 53, 47, 47, 1190460937189, 229, 5, 3581, 37, 1619, 0, 29, 53, 1289, 79, 137
]

def divChunk_32 : List Nat := [
  101, 41, 458578151371, 2451781, 53, 929, 0, 31, 7, 229, 5, 263, 113, 11, 107, 17737, 0, 2938738499, 19, 337,
  32986999, 37, 7, 29, 10456637, 324428479, 43, 9486790771, 11, 11, 183037598729, 19, 181, 71, 3491, 5, 240271, 127, 712333217, 11,
  911, 271, 41, 465893, 15497, 0, 61, 17, 4933, 1277873309, 5, 41269, 541700267, 29, 2194437086873, 1163, 26141, 67, 19639681, 2179,
  311, 5234478421591, 59, 13, 17, 47, 37, 30559, 11, 113, 5, 8741, 11, 15511, 0, 227, 1009, 31, 1949, 11,
  271, 29, 11344427, 29, 32657887, 1069921, 0, 89597, 83243, 53, 83, 59, 0, 191, 179, 79, 48313, 31, 79423, 397
]

def divChunk_33 : List Nat := [
  31, 139, 137, 0, 34281697, 0, 38891, 19433, 23734623524273, 499, 293, 29, 3541, 7, 167, 503, 1834034459, 1657, 196081, 179,
  19, 173, 23, 1097, 293, 4957, 1381, 7, 151241, 11, 0, 2543, 17, 31, 208441, 0, 292864577, 13, 149, 23,
  37, 7, 42929, 2411, 814003, 11, 142001089, 75514499, 7, 17, 0, 786703, 17, 23, 29, 5, 29, 1823, 179, 229,
  79, 12619, 83, 64577, 19, 40658561, 72053, 4789, 61, 167, 25127, 0, 28773001, 89, 1016067331, 53, 7, 89, 167, 54709158879574501264040627,
  362166384314363, 61, 113, 11, 32065063, 59, 9307633, 163, 79, 11, 5, 229, 61031, 31, 607, 61, 19, 277, 211, 761
]

def divChunk_34 : List Nat := [
  387742463, 29, 79, 1913, 1137817, 15973, 11, 981653, 53, 5215303, 2257693, 7, 4937, 131, 191, 11, 2161, 11, 17, 383,
  17, 42430739230619, 271, 23, 31, 41, 4603, 1162277, 227, 1439, 5, 19, 7, 181, 5776871, 5, 769, 83, 829, 7,
  1767833, 83, 17, 859, 3109, 60404863, 7, 0, 91631, 26717849, 19, 20753, 72353, 30951544543, 29, 132961, 131, 0, 939007, 336206573,
  83, 11, 487, 0, 0, 919, 73, 1783, 17, 19, 6709, 17, 11, 43767677, 283, 199, 532757, 331, 1021, 17159143,
  8101, 65677, 0, 11, 60776641, 0, 3491, 8887, 41, 23, 5, 19, 29, 2406196320671881, 661, 263, 86559127, 0, 53, 11
]

def divChunk_35 : List Nat := [
  0, 71, 7, 101, 1973, 23, 53, 19, 127, 7, 11, 0, 71, 3056789, 0, 47, 22328077, 61, 9419, 71,
  59, 71507794469, 3942066531173, 7, 63419, 10211, 48857, 0, 23, 157, 71, 81677, 13, 74323, 97, 19, 167, 53, 1409987311, 28517,
  101, 29, 9221, 1049, 7, 19, 19, 151, 11, 431, 5, 239, 43, 347, 14887, 103, 53, 1327, 7, 29,
  0, 23, 2341, 199, 19, 7, 787, 53, 9689, 250583, 5, 29, 223, 281, 6173, 11173, 11, 6361, 227, 23,
  11, 14801659, 0, 83, 23, 61, 7, 17, 53, 61, 626443309691, 0, 199, 11, 157, 5, 20551, 947183, 11, 0
]

def divChunk_36 : List Nat := [
  0, 0, 0, 11, 17, 702196842301, 76105343, 7, 4436581, 11, 13, 62137, 73, 11, 16963, 11, 17891, 29, 28506197, 167,
  11, 7, 83, 0, 25314461, 11, 103, 13, 0, 56741231537, 5, 11, 156113077, 659, 1063, 653, 0, 0, 17, 88626722633,
  113363, 59, 337, 53, 23, 227, 52859, 14387, 11, 9829, 38317, 149, 37, 11, 337, 0, 383, 11, 163981, 11,
  25362577527823, 257, 0, 61, 153972540769, 3593, 23, 109, 8014631, 11, 5, 23, 139, 461, 5059, 5, 0, 0, 431, 270287,
  19, 449, 149, 12567747451153, 103, 100769, 43, 861013, 0, 1483, 5, 37761271, 11, 0, 0, 40111, 59, 11, 56632469, 0
]

def divChunk_37 : List Nat := [
  47, 13, 529747, 11, 341854489, 241, 50675423, 643, 11, 173, 1747, 107, 1429, 277, 8269, 5, 137, 71, 79, 11,
  2080808221, 89, 857, 61, 43, 11, 197, 163, 499, 67, 5, 19, 439, 1009, 11, 34031, 0, 4021, 0, 37,
  101, 0, 101, 17, 10601, 521, 29, 1217, 43, 241, 5, 0, 1907, 12527, 19, 47, 0, 49367, 166931, 67,
  5, 7, 43, 12927269, 19, 31, 13, 11, 7, 19, 1721, 157, 43, 36621317, 659, 199, 0, 9207389, 29, 8893,
  0, 4799, 100801, 101, 354050419783, 6436768700906591, 34939, 53681, 719, 311, 988306680461, 29, 13, 7823, 17, 5, 71, 0, 0, 850351
]

def divChunk_38 : List Nat := [
  11, 137, 11, 109781377, 0, 0, 1633281552611, 19, 17, 41201, 5, 113, 59, 101, 499, 168633301, 224177, 7, 233, 53,
  563, 1123713781, 84631, 1597, 11, 277, 907, 31, 41, 809, 7127, 7, 229, 1103, 29, 5, 367, 37, 9811, 51674011,
  241, 5689, 173, 17, 55603, 61, 0, 103, 0, 79, 462633515324819, 19, 619, 463, 52363, 11, 257, 11, 19, 7,
  67, 34487, 29, 0, 79156673, 1593944399, 11, 32687, 421, 83, 257, 19, 20381941, 311, 5607247, 3301, 42359, 419329, 19, 17,
  149, 15083, 331, 211, 38153, 258505231, 73, 32191, 11, 11, 29, 293, 6679, 1303, 7, 40759, 13, 23, 3271, 11
]

def divChunk_39 : List Nat := [
  2219513, 40153, 4073, 140143, 41, 23, 59, 0, 149, 389, 5, 167, 11, 128431, 23, 251, 2477, 0, 167, 23,
  3164123, 85549, 7, 59, 37, 616843, 19, 17, 419, 272829701, 751, 3593, 157889, 11769773340823, 317, 83, 1384843, 89, 0, 11,
  3617, 1538473, 43669, 7, 0, 329711, 523, 89, 13, 151, 11, 311, 29, 421, 97, 5, 2143, 0, 21851, 101,
  4250809, 101, 0, 31, 17, 0, 3541, 49681, 41236777, 433093, 5, 599, 198337, 40879, 1187, 541, 11, 0, 7, 337,
  143609, 1877, 59, 373, 6673, 7, 1811, 3848645707, 1291, 247171201, 9738049, 61, 7177, 269, 43, 17, 139, 3371, 71, 47
]

def divChunk_40 : List Nat := [
  522739979, 19, 3847, 971, 6101, 739, 37, 34649, 173219, 11, 0, 0, 17, 7, 10711, 101, 149, 58921, 13147, 1429,
  7, 3720942835931, 5939, 571, 9497, 6257, 1607, 7, 0, 349, 5, 121666771, 11, 2437, 47, 5, 37, 137, 11, 19,
  19, 7, 79, 11, 31, 10909, 439, 191, 89, 11, 2857765259, 227, 31, 11, 175699, 423416626573427, 231512063, 1873, 9901, 37,
  227, 199, 7, 17, 11, 31147, 23, 14480239375507, 94485367, 195837451, 66931, 41641, 37, 2351, 1951, 541, 596852830253, 19, 4993, 47,
  11208828121727, 0, 10613, 7, 23, 337, 383, 521, 1059137, 139, 5, 53, 29, 11, 0, 337, 317, 11, 211, 227
]

def divChunk_41 : List Nat := [
  4421, 233, 0, 33363689647, 7, 727, 7873, 23, 11, 0, 647, 19, 83, 59, 123974984169719, 199, 67, 37, 53, 11,
  56299, 79, 107609, 43, 0, 5987, 4159801, 359, 13693, 491, 11, 1231859, 0, 37, 1418687, 223, 619, 59, 61286177, 304067,
  102461, 0, 11, 8016353, 41, 0, 47, 59, 17, 19, 5, 416441, 73, 7, 43, 5, 13, 137822473, 106103, 31,
  43, 54429073607, 8957653, 151, 67, 17, 167, 12289891, 17, 107, 4234501, 0, 137, 19, 523, 11, 9319, 12874469, 367, 163,
  953, 29, 17, 193, 20449309, 0, 11, 113, 853, 2910798467, 53, 167017, 19, 0, 6329, 5, 683, 47, 9151, 0
]

def divChunk_42 : List Nat := [
  19, 0, 1123, 5669, 17749, 71, 39089, 41880697, 11, 7, 9547, 19, 6695699, 167, 11, 163, 7, 109507, 11, 19,
  97, 83, 89, 296677981, 593, 19, 29, 427619, 23, 733, 5, 11, 22111, 446936911867, 17, 5, 545176609, 7, 31, 708893,
  11, 4449589, 11, 277, 19, 41, 29, 691, 6766074192473, 190401193, 108233, 7, 4234211, 18371, 0, 71, 397, 103, 11, 97327,
  13, 31, 269, 431, 0, 23, 184831, 801841, 179, 19, 107, 2119643, 7, 11, 33191, 5, 407959, 167, 179, 2081,
  11, 59, 19, 0, 17, 127, 343037, 17, 41, 19373, 5, 47, 23, 599, 2027639, 23293, 3307831, 11, 4723351, 836623
]

def divChunk_43 : List Nat := [
  97, 19, 1297, 431, 17, 19, 4643195303, 769, 11, 233, 289765994957, 0, 234833, 29, 109, 911, 0, 61, 38873827, 119551,
  5347, 7, 14029, 79, 233, 701, 29, 3797, 0, 367, 13709, 222655547581, 2347, 29, 2371, 11, 947, 167, 0, 27763,
  439, 0, 13, 8231, 389143609, 144704069, 151, 1355849419, 5521, 21059, 11, 11, 3313, 314933, 31, 452533, 1489, 23, 15569, 13454999,
  5, 22037, 1151, 7, 487, 19, 197, 83, 11, 17747, 1468430929103, 277579, 0, 17093, 1070567, 101, 107, 19, 173, 277,
  8111, 307, 31, 3191, 308527, 31, 97, 17, 0, 17, 5, 29, 37, 131, 113591, 5, 19, 31, 103, 0
]

def divChunk_44 : List Nat := [
  29, 19, 67, 19, 57960083, 59, 11, 729511, 0, 1811, 5, 5839, 2267, 37, 10541673704603, 19, 10861, 11, 2235767, 74959,
  17, 19, 337, 17, 43, 1433, 7, 588011, 941, 1109, 38772607, 1289971, 2797645607, 83, 19, 20299211, 4373, 17, 11, 19,
  7, 590176243399, 71, 251, 1459, 0, 271, 7, 0, 557, 5, 151, 280819729, 19, 0, 61, 2198275819, 23, 127, 307,
  27034159, 151, 97, 67, 0, 326657, 647, 4931, 7, 29, 5, 17, 11, 695429466523139, 139, 0, 0, 7451, 11, 17,
  1171, 13, 7, 131, 32621, 324451, 0, 29, 75181, 7, 9996247, 1847, 79, 11, 653, 179, 30893, 103, 13, 83
]

def divChunk_45 : List Nat := [
  11, 43, 373, 43, 47, 83, 11, 71, 53, 12035857277, 5, 53, 11717, 41, 241, 5, 79, 7, 223, 269,
  383, 128993, 43, 633623, 7, 17, 26205301, 23, 1433, 227, 5, 483697, 719, 11, 1288337, 229, 43, 24788807, 137, 2063,
  23, 53, 19, 73, 304751, 0, 723387524024053543, 547, 11, 11, 11, 3863, 19, 523, 0, 5, 197, 23023097, 23, 137,
  0, 73, 223, 13, 1377924694961, 389, 617, 19, 4013, 47, 5, 59811541, 11, 41, 53893289, 41, 5849699, 61, 1117, 7883,
  3371, 28583861, 67, 517227698983, 1097, 13, 32611, 0, 7687, 0, 5, 379, 10831, 11, 53, 23, 0, 1109770771, 0, 32987
]

def divChunk_46 : List Nat := [
  5, 52069, 31, 29, 71, 3048501461, 71, 17, 7, 19, 11, 13, 372037, 4951, 3607069, 7, 11, 53, 23, 349,
  0, 53, 43, 40656977, 19, 11, 107, 40483393, 26273459336617, 3853, 3919, 3391, 0, 4513, 67, 5, 7, 11, 1486747, 23,
  5, 347779, 1433, 19, 2441, 139, 311, 317269, 743177, 150659, 5, 37, 67, 53, 13, 257, 26286601975307, 41, 17, 109,
  281, 29, 139, 13, 23, 163, 181, 13, 68178427, 241, 3739, 59, 0, 10627, 29, 5, 61, 5179, 41, 23,
  91180949, 10559, 487, 401, 72911, 19, 33739, 4570120503089, 0, 13, 5, 139, 7, 1115743, 127, 472938173841811, 5413, 219937, 11, 7
]

def divChunk_47 : List Nat := [
  9203071853, 13807, 0, 9735223, 10948387, 613, 19, 4133, 131, 17, 5, 1193, 445628537, 7, 199, 5, 283, 181, 2521, 3,
  7
]

/- ### Section 5: Parallel kernel rfl verification (48 Div chunks + 84 Midpoint halves + 108 Fermat buckets) -/

private theorem divChunk_0_len : divChunk_0.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_0_ok : checkDivChunk 1 divChunk_0 = true := rfl

private theorem divChunk_1_len : divChunk_1.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_1_ok : checkDivChunk 101 divChunk_1 = true := rfl

private theorem divChunk_2_len : divChunk_2.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_2_ok : checkDivChunk 201 divChunk_2 = true := rfl

private theorem divChunk_3_len : divChunk_3.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_3_ok : checkDivChunk 301 divChunk_3 = true := rfl

private theorem divChunk_4_len : divChunk_4.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_4_ok : checkDivChunk 401 divChunk_4 = true := rfl

private theorem divChunk_5_len : divChunk_5.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_5_ok : checkDivChunk 501 divChunk_5 = true := rfl

private theorem divChunk_6_len : divChunk_6.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_6_ok : checkDivChunk 601 divChunk_6 = true := rfl

private theorem divChunk_7_len : divChunk_7.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_7_ok : checkDivChunk 701 divChunk_7 = true := rfl

private theorem divChunk_8_len : divChunk_8.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_8_ok : checkDivChunk 801 divChunk_8 = true := rfl

private theorem divChunk_9_len : divChunk_9.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_9_ok : checkDivChunk 901 divChunk_9 = true := rfl

private theorem divChunk_10_len : divChunk_10.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_10_ok : checkDivChunk 1001 divChunk_10 = true := rfl

private theorem divChunk_11_len : divChunk_11.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_11_ok : checkDivChunk 1101 divChunk_11 = true := rfl

private theorem divChunk_12_len : divChunk_12.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_12_ok : checkDivChunk 1201 divChunk_12 = true := rfl

private theorem divChunk_13_len : divChunk_13.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_13_ok : checkDivChunk 1301 divChunk_13 = true := rfl

private theorem divChunk_14_len : divChunk_14.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_14_ok : checkDivChunk 1401 divChunk_14 = true := rfl

private theorem divChunk_15_len : divChunk_15.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_15_ok : checkDivChunk 1501 divChunk_15 = true := rfl

private theorem divChunk_16_len : divChunk_16.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_16_ok : checkDivChunk 1601 divChunk_16 = true := rfl

private theorem divChunk_17_len : divChunk_17.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_17_ok : checkDivChunk 1701 divChunk_17 = true := rfl

private theorem divChunk_18_len : divChunk_18.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_18_ok : checkDivChunk 1801 divChunk_18 = true := rfl

private theorem divChunk_19_len : divChunk_19.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_19_ok : checkDivChunk 1901 divChunk_19 = true := rfl

private theorem divChunk_20_len : divChunk_20.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_20_ok : checkDivChunk 2001 divChunk_20 = true := rfl

private theorem divChunk_21_len : divChunk_21.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_21_ok : checkDivChunk 2101 divChunk_21 = true := rfl

private theorem divChunk_22_len : divChunk_22.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_22_ok : checkDivChunk 2201 divChunk_22 = true := rfl

private theorem divChunk_23_len : divChunk_23.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_23_ok : checkDivChunk 2301 divChunk_23 = true := rfl

private theorem divChunk_24_len : divChunk_24.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_24_ok : checkDivChunk 2401 divChunk_24 = true := rfl

private theorem divChunk_25_len : divChunk_25.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_25_ok : checkDivChunk 2501 divChunk_25 = true := rfl

private theorem divChunk_26_len : divChunk_26.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_26_ok : checkDivChunk 2601 divChunk_26 = true := rfl

private theorem divChunk_27_len : divChunk_27.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_27_ok : checkDivChunk 2701 divChunk_27 = true := rfl

private theorem divChunk_28_len : divChunk_28.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_28_ok : checkDivChunk 2801 divChunk_28 = true := rfl

private theorem divChunk_29_len : divChunk_29.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_29_ok : checkDivChunk 2901 divChunk_29 = true := rfl

private theorem divChunk_30_len : divChunk_30.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_30_ok : checkDivChunk 3001 divChunk_30 = true := rfl

private theorem divChunk_31_len : divChunk_31.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_31_ok : checkDivChunk 3101 divChunk_31 = true := rfl

private theorem divChunk_32_len : divChunk_32.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_32_ok : checkDivChunk 3201 divChunk_32 = true := rfl

private theorem divChunk_33_len : divChunk_33.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_33_ok : checkDivChunk 3301 divChunk_33 = true := rfl

private theorem divChunk_34_len : divChunk_34.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_34_ok : checkDivChunk 3401 divChunk_34 = true := rfl

private theorem divChunk_35_len : divChunk_35.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_35_ok : checkDivChunk 3501 divChunk_35 = true := rfl

private theorem divChunk_36_len : divChunk_36.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_36_ok : checkDivChunk 3601 divChunk_36 = true := rfl

private theorem divChunk_37_len : divChunk_37.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_37_ok : checkDivChunk 3701 divChunk_37 = true := rfl

private theorem divChunk_38_len : divChunk_38.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_38_ok : checkDivChunk 3801 divChunk_38 = true := rfl

private theorem divChunk_39_len : divChunk_39.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_39_ok : checkDivChunk 3901 divChunk_39 = true := rfl

private theorem divChunk_40_len : divChunk_40.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_40_ok : checkDivChunk 4001 divChunk_40 = true := rfl

private theorem divChunk_41_len : divChunk_41.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_41_ok : checkDivChunk 4101 divChunk_41 = true := rfl

private theorem divChunk_42_len : divChunk_42.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_42_ok : checkDivChunk 4201 divChunk_42 = true := rfl

private theorem divChunk_43_len : divChunk_43.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_43_ok : checkDivChunk 4301 divChunk_43 = true := rfl

private theorem divChunk_44_len : divChunk_44.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_44_ok : checkDivChunk 4401 divChunk_44 = true := rfl

private theorem divChunk_45_len : divChunk_45.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_45_ok : checkDivChunk 4501 divChunk_45 = true := rfl

private theorem divChunk_46_len : divChunk_46.length = 100 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_46_ok : checkDivChunk 4601 divChunk_46 = true := rfl

private theorem divChunk_47_len : divChunk_47.length = 21 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem divChunk_47_ok : checkDivChunk 4701 divChunk_47 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_583_1 : fermat2Mid1 583 297 mid_583 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_583_2 : fermat2Mid2 583 297 mid_583 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_0_ok : fermatBucket_0.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_60_ok : fermatBucket_60.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_779_1 : fermat2Mid1 779 296 mid_779 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_779_2 : fermat2Mid2 779 296 mid_779 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_1_ok : fermatBucket_1.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_61_ok : fermatBucket_61.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_805_1 : fermat2Mid1 805 295 mid_805 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_805_2 : fermat2Mid2 805 295 mid_805 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_2_ok : fermatBucket_2.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_62_ok : fermatBucket_62.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_953_1 : fermat2Mid1 953 291 mid_953 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_953_2 : fermat2Mid2 953 291 mid_953 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_3_ok : fermatBucket_3.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_63_ok : fermatBucket_63.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1025_1 : fermat2Mid1 1025 289 mid_1025 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1025_2 : fermat2Mid2 1025 289 mid_1025 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_4_ok : fermatBucket_4.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_64_ok : fermatBucket_64.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_745_1 : fermat2Mid1 745 286 mid_745 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_745_2 : fermat2Mid2 745 286 mid_745 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_5_ok : fermatBucket_5.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_65_ok : fermatBucket_65.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1105_1 : fermat2Mid1 1105 286 mid_1105 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1105_2 : fermat2Mid2 1105 286 mid_1105 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_6_ok : fermatBucket_6.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_66_ok : fermatBucket_66.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1115_1 : fermat2Mid1 1115 285 mid_1115 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1115_2 : fermat2Mid2 1115 285 mid_1115 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_7_ok : fermatBucket_7.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_67_ok : fermatBucket_67.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_301_1 : fermat2Mid1 301 284 mid_301 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_301_2 : fermat2Mid2 301 284 mid_301 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_8_ok : fermatBucket_8.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_68_ok : fermatBucket_68.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_379_1 : fermat2Mid1 379 281 mid_379 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_379_2 : fermat2Mid2 379 281 mid_379 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_9_ok : fermatBucket_9.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_69_ok : fermatBucket_69.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1253_1 : fermat2Mid1 1253 279 mid_1253 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1253_2 : fermat2Mid2 1253 279 mid_1253 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_10_ok : fermatBucket_10.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_70_ok : fermatBucket_70.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_323_1 : fermat2Mid1 323 278 mid_323 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_323_2 : fermat2Mid2 323 278 mid_323 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_11_ok : fermatBucket_11.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_71_ok : fermatBucket_71.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1073_1 : fermat2Mid1 1073 277 mid_1073 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1073_2 : fermat2Mid2 1073 277 mid_1073 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_12_ok : fermatBucket_12.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_72_ok : fermatBucket_72.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1039_1 : fermat2Mid1 1039 276 mid_1039 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1039_2 : fermat2Mid2 1039 276 mid_1039 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_13_ok : fermatBucket_13.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_73_ok : fermatBucket_73.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_455_1 : fermat2Mid1 455 276 mid_455 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_455_2 : fermat2Mid2 455 276 mid_455 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_14_ok : fermatBucket_14.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_74_ok : fermatBucket_74.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_253_1 : fermat2Mid1 253 270 mid_253 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_253_2 : fermat2Mid2 253 270 mid_253 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_15_ok : fermatBucket_15.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_75_ok : fermatBucket_75.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_509_1 : fermat2Mid1 509 268 mid_509 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_509_2 : fermat2Mid2 509 268 mid_509 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_16_ok : fermatBucket_16.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_76_ok : fermatBucket_76.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1043_1 : fermat2Mid1 1043 265 mid_1043 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1043_2 : fermat2Mid2 1043 265 mid_1043 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_17_ok : fermatBucket_17.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_77_ok : fermatBucket_77.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1069_1 : fermat2Mid1 1069 264 mid_1069 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1069_2 : fermat2Mid2 1069 264 mid_1069 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_18_ok : fermatBucket_18.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_78_ok : fermatBucket_78.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1553_1 : fermat2Mid1 1553 262 mid_1553 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1553_2 : fermat2Mid2 1553 262 mid_1553 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_19_ok : fermatBucket_19.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_79_ok : fermatBucket_79.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1601_1 : fermat2Mid1 1601 259 mid_1601 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1601_2 : fermat2Mid2 1601 259 mid_1601 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_20_ok : fermatBucket_20.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_80_ok : fermatBucket_80.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1483_1 : fermat2Mid1 1483 257 mid_1483 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1483_2 : fermat2Mid2 1483 257 mid_1483 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_21_ok : fermatBucket_21.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_81_ok : fermatBucket_81.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_191_1 : fermat2Mid1 191 256 mid_191 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_191_2 : fermat2Mid2 191 256 mid_191 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_22_ok : fermatBucket_22.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_82_ok : fermatBucket_82.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1673_1 : fermat2Mid1 1673 255 mid_1673 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1673_2 : fermat2Mid2 1673 255 mid_1673 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_23_ok : fermatBucket_23.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_83_ok : fermatBucket_83.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_725_1 : fermat2Mid1 725 254 mid_725 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_725_2 : fermat2Mid2 725 254 mid_725 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_24_ok : fermatBucket_24.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_84_ok : fermatBucket_84.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_781_1 : fermat2Mid1 781 253 mid_781 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_781_2 : fermat2Mid2 781 253 mid_781 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_25_ok : fermatBucket_25.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_85_ok : fermatBucket_85.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_893_1 : fermat2Mid1 893 251 mid_893 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_893_2 : fermat2Mid2 893 251 mid_893 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_26_ok : fermatBucket_26.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_86_ok : fermatBucket_86.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_389_1 : fermat2Mid1 389 249 mid_389 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_389_2 : fermat2Mid2 389 249 mid_389 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_27_ok : fermatBucket_27.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_87_ok : fermatBucket_87.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_119_1 : fermat2Mid1 119 248 mid_119 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_119_2 : fermat2Mid2 119 248 mid_119 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_28_ok : fermatBucket_28.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_88_ok : fermatBucket_88.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1729_1 : fermat2Mid1 1729 242 mid_1729 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1729_2 : fermat2Mid2 1729 242 mid_1729 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_29_ok : fermatBucket_29.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_89_ok : fermatBucket_89.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1735_1 : fermat2Mid1 1735 240 mid_1735 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1735_2 : fermat2Mid2 1735 240 mid_1735 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_30_ok : fermatBucket_30.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_90_ok : fermatBucket_90.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_607_1 : fermat2Mid1 607 238 mid_607 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_607_2 : fermat2Mid2 607 238 mid_607 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_31_ok : fermatBucket_31.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_91_ok : fermatBucket_91.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1739_1 : fermat2Mid1 1739 236 mid_1739 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1739_2 : fermat2Mid2 1739 236 mid_1739 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_32_ok : fermatBucket_32.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_92_ok : fermatBucket_92.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_917_1 : fermat2Mid1 917 234 mid_917 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_917_2 : fermat2Mid2 917 234 mid_917 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_33_ok : fermatBucket_33.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_93_ok : fermatBucket_93.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1993_1 : fermat2Mid1 1993 234 mid_1993 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1993_2 : fermat2Mid2 1993 234 mid_1993 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_34_ok : fermatBucket_34.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_94_ok : fermatBucket_94.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1631_1 : fermat2Mid1 1631 233 mid_1631 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1631_2 : fermat2Mid2 1631 233 mid_1631 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_35_ok : fermatBucket_35.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_95_ok : fermatBucket_95.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_193_1 : fermat2Mid1 193 230 mid_193 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_193_2 : fermat2Mid2 193 230 mid_193 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_36_ok : fermatBucket_36.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_96_ok : fermatBucket_96.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1087_1 : fermat2Mid1 1087 229 mid_1087 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1087_2 : fermat2Mid2 1087 229 mid_1087 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_37_ok : fermatBucket_37.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_97_ok : fermatBucket_97.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1127_1 : fermat2Mid1 1127 228 mid_1127 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1127_2 : fermat2Mid2 1127 228 mid_1127 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_38_ok : fermatBucket_38.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_98_ok : fermatBucket_98.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_89_1 : fermat2Mid1 89 227 mid_89 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_89_2 : fermat2Mid2 89 227 mid_89 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_39_ok : fermatBucket_39.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_99_ok : fermatBucket_99.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1097_1 : fermat2Mid1 1097 221 mid_1097 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_1097_2 : fermat2Mid2 1097 221 mid_1097 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_40_ok : fermatBucket_40.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_100_ok : fermatBucket_100.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_2183_1 : fermat2Mid1 2183 220 mid_2183 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fmid_2183_2 : fermat2Mid2 2183 220 mid_2183 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_41_ok : fermatBucket_41.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_101_ok : fermatBucket_101.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_42_ok : fermatBucket_42.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_102_ok : fermatBucket_102.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_43_ok : fermatBucket_43.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_103_ok : fermatBucket_103.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_44_ok : fermatBucket_44.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_104_ok : fermatBucket_104.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_45_ok : fermatBucket_45.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_105_ok : fermatBucket_105.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_46_ok : fermatBucket_46.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_106_ok : fermatBucket_106.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_47_ok : fermatBucket_47.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem fermatBucket_107_ok : fermatBucket_107.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_48_ok : fermatBucket_48.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_49_ok : fermatBucket_49.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_50_ok : fermatBucket_50.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_51_ok : fermatBucket_51.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_52_ok : fermatBucket_52.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_53_ok : fermatBucket_53.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_54_ok : fermatBucket_54.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_55_ok : fermatBucket_55.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_56_ok : fermatBucket_56.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_57_ok : fermatBucket_57.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_58_ok : fermatBucket_58.all fermat2Fail = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fermatBucket_59_ok : fermatBucket_59.all fermat2Fail = true := rfl

/- ### Section 6: Combining midpoint proofs, buckets, chunks, and main disproof -/

private lemma midFermat_cons_sound {k0 : Nat} {ks : List Nat}
    (h0 : ¬ Nat.Prime ((k0 + 1) ^ (4722 - k0).totient + k0))
    (hs : ∀ x, x ∈ ks → ¬ Nat.Prime ((x + 1) ^ (4722 - x).totient + x)) :
    ∀ x, x ∈ k0 :: ks → ¬ Nat.Prime ((x + 1) ^ (4722 - x).totient + x) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | htail
  · exact h0
  · exact hs x htail

private lemma midFermat_nil_sound :
    ∀ x, x ∈ ([] : List Nat) → ¬ Nat.Prime ((x + 1) ^ (4722 - x).totient + x) := by
  intro _ hx; cases hx

private lemma midFermat_all_sound :
    ∀ x, x ∈ midFermatKs → ¬ Nat.Prime ((x + 1) ^ (4722 - x).totient + x) := by
  unfold midFermatKs
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 583 297 mid_583 (by decide) (by decide) fmid_583_1 fmid_583_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 779 296 mid_779 (by decide) (by decide) fmid_779_1 fmid_779_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 805 295 mid_805 (by decide) (by decide) fmid_805_1 fmid_805_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 953 291 mid_953 (by decide) (by decide) fmid_953_1 fmid_953_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1025 289 mid_1025 (by decide) (by decide) fmid_1025_1 fmid_1025_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 745 286 mid_745 (by decide) (by decide) fmid_745_1 fmid_745_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1105 286 mid_1105 (by decide) (by decide) fmid_1105_1 fmid_1105_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1115 285 mid_1115 (by decide) (by decide) fmid_1115_1 fmid_1115_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 301 284 mid_301 (by decide) (by decide) fmid_301_1 fmid_301_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 379 281 mid_379 (by decide) (by decide) fmid_379_1 fmid_379_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1253 279 mid_1253 (by decide) (by decide) fmid_1253_1 fmid_1253_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 323 278 mid_323 (by decide) (by decide) fmid_323_1 fmid_323_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1073 277 mid_1073 (by decide) (by decide) fmid_1073_1 fmid_1073_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1039 276 mid_1039 (by decide) (by decide) fmid_1039_1 fmid_1039_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 455 276 mid_455 (by decide) (by decide) fmid_455_1 fmid_455_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 253 270 mid_253 (by decide) (by decide) fmid_253_1 fmid_253_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 509 268 mid_509 (by decide) (by decide) fmid_509_1 fmid_509_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1043 265 mid_1043 (by decide) (by decide) fmid_1043_1 fmid_1043_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1069 264 mid_1069 (by decide) (by decide) fmid_1069_1 fmid_1069_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1553 262 mid_1553 (by decide) (by decide) fmid_1553_1 fmid_1553_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1601 259 mid_1601 (by decide) (by decide) fmid_1601_1 fmid_1601_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1483 257 mid_1483 (by decide) (by decide) fmid_1483_1 fmid_1483_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 191 256 mid_191 (by decide) (by decide) fmid_191_1 fmid_191_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1673 255 mid_1673 (by decide) (by decide) fmid_1673_1 fmid_1673_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 725 254 mid_725 (by decide) (by decide) fmid_725_1 fmid_725_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 781 253 mid_781 (by decide) (by decide) fmid_781_1 fmid_781_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 893 251 mid_893 (by decide) (by decide) fmid_893_1 fmid_893_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 389 249 mid_389 (by decide) (by decide) fmid_389_1 fmid_389_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 119 248 mid_119 (by decide) (by decide) fmid_119_1 fmid_119_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1729 242 mid_1729 (by decide) (by decide) fmid_1729_1 fmid_1729_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1735 240 mid_1735 (by decide) (by decide) fmid_1735_1 fmid_1735_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 607 238 mid_607 (by decide) (by decide) fmid_607_1 fmid_607_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1739 236 mid_1739 (by decide) (by decide) fmid_1739_1 fmid_1739_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 917 234 mid_917 (by decide) (by decide) fmid_917_1 fmid_917_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1993 234 mid_1993 (by decide) (by decide) fmid_1993_1 fmid_1993_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1631 233 mid_1631 (by decide) (by decide) fmid_1631_1 fmid_1631_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 193 230 mid_193 (by decide) (by decide) fmid_193_1 fmid_193_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1087 229 mid_1087 (by decide) (by decide) fmid_1087_1 fmid_1087_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1127 228 mid_1127 (by decide) (by decide) fmid_1127_1 fmid_1127_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 89 227 mid_89 (by decide) (by decide) fmid_89_1 fmid_89_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 1097 221 mid_1097 (by decide) (by decide) fmid_1097_1 fmid_1097_2) ?_
  refine midFermat_cons_sound (not_prime_of_fermat2Mid 2183 220 mid_2183 (by decide) (by decide) fmid_2183_1 fmid_2183_2) ?_
  exact midFermat_nil_sound

private lemma midFermat_sound (k : Nat) (hk : midFermatKs.contains k = true) :
    ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k) :=
  midFermat_all_sound k (List.contains_iff_mem.mp hk)

private lemma fb_ok {b : List Nat} {bs : List (List Nat)}
    (hb : b.all fermat2Fail = true)
    (hbs : bs.all (fun x => x.all fermat2Fail) = true) :
    (b :: bs).all (fun x => x.all fermat2Fail) = true := by
  simp [hb, hbs]

private lemma fermatBuckets_all_ok : fermatBuckets.all (fun b => b.all fermat2Fail) = true := by
  unfold fermatBuckets
  refine fb_ok fermatBucket_0_ok ?_
  refine fb_ok fermatBucket_1_ok ?_
  refine fb_ok fermatBucket_2_ok ?_
  refine fb_ok fermatBucket_3_ok ?_
  refine fb_ok fermatBucket_4_ok ?_
  refine fb_ok fermatBucket_5_ok ?_
  refine fb_ok fermatBucket_6_ok ?_
  refine fb_ok fermatBucket_7_ok ?_
  refine fb_ok fermatBucket_8_ok ?_
  refine fb_ok fermatBucket_9_ok ?_
  refine fb_ok fermatBucket_10_ok ?_
  refine fb_ok fermatBucket_11_ok ?_
  refine fb_ok fermatBucket_12_ok ?_
  refine fb_ok fermatBucket_13_ok ?_
  refine fb_ok fermatBucket_14_ok ?_
  refine fb_ok fermatBucket_15_ok ?_
  refine fb_ok fermatBucket_16_ok ?_
  refine fb_ok fermatBucket_17_ok ?_
  refine fb_ok fermatBucket_18_ok ?_
  refine fb_ok fermatBucket_19_ok ?_
  refine fb_ok fermatBucket_20_ok ?_
  refine fb_ok fermatBucket_21_ok ?_
  refine fb_ok fermatBucket_22_ok ?_
  refine fb_ok fermatBucket_23_ok ?_
  refine fb_ok fermatBucket_24_ok ?_
  refine fb_ok fermatBucket_25_ok ?_
  refine fb_ok fermatBucket_26_ok ?_
  refine fb_ok fermatBucket_27_ok ?_
  refine fb_ok fermatBucket_28_ok ?_
  refine fb_ok fermatBucket_29_ok ?_
  refine fb_ok fermatBucket_30_ok ?_
  refine fb_ok fermatBucket_31_ok ?_
  refine fb_ok fermatBucket_32_ok ?_
  refine fb_ok fermatBucket_33_ok ?_
  refine fb_ok fermatBucket_34_ok ?_
  refine fb_ok fermatBucket_35_ok ?_
  refine fb_ok fermatBucket_36_ok ?_
  refine fb_ok fermatBucket_37_ok ?_
  refine fb_ok fermatBucket_38_ok ?_
  refine fb_ok fermatBucket_39_ok ?_
  refine fb_ok fermatBucket_40_ok ?_
  refine fb_ok fermatBucket_41_ok ?_
  refine fb_ok fermatBucket_42_ok ?_
  refine fb_ok fermatBucket_43_ok ?_
  refine fb_ok fermatBucket_44_ok ?_
  refine fb_ok fermatBucket_45_ok ?_
  refine fb_ok fermatBucket_46_ok ?_
  refine fb_ok fermatBucket_47_ok ?_
  refine fb_ok fermatBucket_48_ok ?_
  refine fb_ok fermatBucket_49_ok ?_
  refine fb_ok fermatBucket_50_ok ?_
  refine fb_ok fermatBucket_51_ok ?_
  refine fb_ok fermatBucket_52_ok ?_
  refine fb_ok fermatBucket_53_ok ?_
  refine fb_ok fermatBucket_54_ok ?_
  refine fb_ok fermatBucket_55_ok ?_
  refine fb_ok fermatBucket_56_ok ?_
  refine fb_ok fermatBucket_57_ok ?_
  refine fb_ok fermatBucket_58_ok ?_
  refine fb_ok fermatBucket_59_ok ?_
  refine fb_ok fermatBucket_60_ok ?_
  refine fb_ok fermatBucket_61_ok ?_
  refine fb_ok fermatBucket_62_ok ?_
  refine fb_ok fermatBucket_63_ok ?_
  refine fb_ok fermatBucket_64_ok ?_
  refine fb_ok fermatBucket_65_ok ?_
  refine fb_ok fermatBucket_66_ok ?_
  refine fb_ok fermatBucket_67_ok ?_
  refine fb_ok fermatBucket_68_ok ?_
  refine fb_ok fermatBucket_69_ok ?_
  refine fb_ok fermatBucket_70_ok ?_
  refine fb_ok fermatBucket_71_ok ?_
  refine fb_ok fermatBucket_72_ok ?_
  refine fb_ok fermatBucket_73_ok ?_
  refine fb_ok fermatBucket_74_ok ?_
  refine fb_ok fermatBucket_75_ok ?_
  refine fb_ok fermatBucket_76_ok ?_
  refine fb_ok fermatBucket_77_ok ?_
  refine fb_ok fermatBucket_78_ok ?_
  refine fb_ok fermatBucket_79_ok ?_
  refine fb_ok fermatBucket_80_ok ?_
  refine fb_ok fermatBucket_81_ok ?_
  refine fb_ok fermatBucket_82_ok ?_
  refine fb_ok fermatBucket_83_ok ?_
  refine fb_ok fermatBucket_84_ok ?_
  refine fb_ok fermatBucket_85_ok ?_
  refine fb_ok fermatBucket_86_ok ?_
  refine fb_ok fermatBucket_87_ok ?_
  refine fb_ok fermatBucket_88_ok ?_
  refine fb_ok fermatBucket_89_ok ?_
  refine fb_ok fermatBucket_90_ok ?_
  refine fb_ok fermatBucket_91_ok ?_
  refine fb_ok fermatBucket_92_ok ?_
  refine fb_ok fermatBucket_93_ok ?_
  refine fb_ok fermatBucket_94_ok ?_
  refine fb_ok fermatBucket_95_ok ?_
  refine fb_ok fermatBucket_96_ok ?_
  refine fb_ok fermatBucket_97_ok ?_
  refine fb_ok fermatBucket_98_ok ?_
  refine fb_ok fermatBucket_99_ok ?_
  refine fb_ok fermatBucket_100_ok ?_
  refine fb_ok fermatBucket_101_ok ?_
  refine fb_ok fermatBucket_102_ok ?_
  refine fb_ok fermatBucket_103_ok ?_
  refine fb_ok fermatBucket_104_ok ?_
  refine fb_ok fermatBucket_105_ok ?_
  refine fb_ok fermatBucket_106_ok ?_
  refine fb_ok fermatBucket_107_ok ?_
  rfl

private lemma inFermatBuckets_sound (k : Nat) (hk : inFermatBuckets k = true) :
    fermat2Fail k = true := by
  unfold inFermatBuckets at hk
  rcases List.any_eq_true.mp hk with ⟨b, hb_mem, hk_b⟩
  have hall := (List.all_eq_true.mp fermatBuckets_all_ok) b hb_mem
  exact (List.all_eq_true.mp hall) k (List.contains_iff_mem.mp hk_b)

private lemma checkDivChunk_sound :
    ∀ ws k0 k,
      checkDivChunk k0 ws = true →
      1 ≤ k0 → k0 + ws.length ≤ 4722 →
      k0 ≤ k → k < k0 + ws.length →
      ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k)
  | [], k0, k, _, _, _, hk1, hk2 => by simp at hk2; omega
  | w :: ws, k0, k, hchk, hk0_1, hlen, hk1, hk2 => by
    unfold checkDivChunk at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    by_cases heq : k = k0
    · subst heq
      have hk_le : k ≤ 4721 := by simp at hlen; omega
      by_cases hw0 : (w == 0) = true
      · rw [if_pos hw0] at hhead
        exact not_prime_of_fermat2Fail k hk0_1 hk_le (inFermatBuckets_sound k hhead)
      · rw [if_neg hw0] at hhead
        by_cases hw1 : (w == 1) = true
        · rw [if_pos hw1] at hhead
          exact midFermat_sound k hhead
        · rw [if_neg hw1] at hhead
          exact not_prime_of_divCheck k w hk0_1 hk_le hhead
    · have hk1' : k0 + 1 ≤ k := by omega
      have hk2' : k < (k0 + 1) + ws.length := by simp at hk2; omega
      have hlen' : (k0 + 1) + ws.length ≤ 4722 := by simp at hlen; omega
      exact checkDivChunk_sound ws (k0 + 1) k htail (by omega) hlen' hk1' hk2'

private lemma not_prime_all_range (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 4721) :
    ¬ Nat.Prime ((k + 1) ^ (4722 - k).totient + k) := by
  if h_0_23 : k ≤ 2400 then
    if h_0_11 : k ≤ 1200 then
      if h_0_5 : k ≤ 600 then
        if h_0_2 : k ≤ 300 then
          if h_0_1 : k ≤ 200 then
            if h_0_0 : k ≤ 100 then
              exact checkDivChunk_sound divChunk_0 1 k divChunk_0_ok (by omega) (by have := divChunk_0_len; omega) (by omega) (by have := divChunk_0_len; omega)
            else
              exact checkDivChunk_sound divChunk_1 101 k divChunk_1_ok (by omega) (by have := divChunk_1_len; omega) (by omega) (by have := divChunk_1_len; omega)
          else
            exact checkDivChunk_sound divChunk_2 201 k divChunk_2_ok (by omega) (by have := divChunk_2_len; omega) (by omega) (by have := divChunk_2_len; omega)
        else
          if h_3_4 : k ≤ 500 then
            if h_3_3 : k ≤ 400 then
              exact checkDivChunk_sound divChunk_3 301 k divChunk_3_ok (by omega) (by have := divChunk_3_len; omega) (by omega) (by have := divChunk_3_len; omega)
            else
              exact checkDivChunk_sound divChunk_4 401 k divChunk_4_ok (by omega) (by have := divChunk_4_len; omega) (by omega) (by have := divChunk_4_len; omega)
          else
            exact checkDivChunk_sound divChunk_5 501 k divChunk_5_ok (by omega) (by have := divChunk_5_len; omega) (by omega) (by have := divChunk_5_len; omega)
      else
        if h_6_8 : k ≤ 900 then
          if h_6_7 : k ≤ 800 then
            if h_6_6 : k ≤ 700 then
              exact checkDivChunk_sound divChunk_6 601 k divChunk_6_ok (by omega) (by have := divChunk_6_len; omega) (by omega) (by have := divChunk_6_len; omega)
            else
              exact checkDivChunk_sound divChunk_7 701 k divChunk_7_ok (by omega) (by have := divChunk_7_len; omega) (by omega) (by have := divChunk_7_len; omega)
          else
            exact checkDivChunk_sound divChunk_8 801 k divChunk_8_ok (by omega) (by have := divChunk_8_len; omega) (by omega) (by have := divChunk_8_len; omega)
        else
          if h_9_10 : k ≤ 1100 then
            if h_9_9 : k ≤ 1000 then
              exact checkDivChunk_sound divChunk_9 901 k divChunk_9_ok (by omega) (by have := divChunk_9_len; omega) (by omega) (by have := divChunk_9_len; omega)
            else
              exact checkDivChunk_sound divChunk_10 1001 k divChunk_10_ok (by omega) (by have := divChunk_10_len; omega) (by omega) (by have := divChunk_10_len; omega)
          else
            exact checkDivChunk_sound divChunk_11 1101 k divChunk_11_ok (by omega) (by have := divChunk_11_len; omega) (by omega) (by have := divChunk_11_len; omega)
    else
      if h_12_17 : k ≤ 1800 then
        if h_12_14 : k ≤ 1500 then
          if h_12_13 : k ≤ 1400 then
            if h_12_12 : k ≤ 1300 then
              exact checkDivChunk_sound divChunk_12 1201 k divChunk_12_ok (by omega) (by have := divChunk_12_len; omega) (by omega) (by have := divChunk_12_len; omega)
            else
              exact checkDivChunk_sound divChunk_13 1301 k divChunk_13_ok (by omega) (by have := divChunk_13_len; omega) (by omega) (by have := divChunk_13_len; omega)
          else
            exact checkDivChunk_sound divChunk_14 1401 k divChunk_14_ok (by omega) (by have := divChunk_14_len; omega) (by omega) (by have := divChunk_14_len; omega)
        else
          if h_15_16 : k ≤ 1700 then
            if h_15_15 : k ≤ 1600 then
              exact checkDivChunk_sound divChunk_15 1501 k divChunk_15_ok (by omega) (by have := divChunk_15_len; omega) (by omega) (by have := divChunk_15_len; omega)
            else
              exact checkDivChunk_sound divChunk_16 1601 k divChunk_16_ok (by omega) (by have := divChunk_16_len; omega) (by omega) (by have := divChunk_16_len; omega)
          else
            exact checkDivChunk_sound divChunk_17 1701 k divChunk_17_ok (by omega) (by have := divChunk_17_len; omega) (by omega) (by have := divChunk_17_len; omega)
      else
        if h_18_20 : k ≤ 2100 then
          if h_18_19 : k ≤ 2000 then
            if h_18_18 : k ≤ 1900 then
              exact checkDivChunk_sound divChunk_18 1801 k divChunk_18_ok (by omega) (by have := divChunk_18_len; omega) (by omega) (by have := divChunk_18_len; omega)
            else
              exact checkDivChunk_sound divChunk_19 1901 k divChunk_19_ok (by omega) (by have := divChunk_19_len; omega) (by omega) (by have := divChunk_19_len; omega)
          else
            exact checkDivChunk_sound divChunk_20 2001 k divChunk_20_ok (by omega) (by have := divChunk_20_len; omega) (by omega) (by have := divChunk_20_len; omega)
        else
          if h_21_22 : k ≤ 2300 then
            if h_21_21 : k ≤ 2200 then
              exact checkDivChunk_sound divChunk_21 2101 k divChunk_21_ok (by omega) (by have := divChunk_21_len; omega) (by omega) (by have := divChunk_21_len; omega)
            else
              exact checkDivChunk_sound divChunk_22 2201 k divChunk_22_ok (by omega) (by have := divChunk_22_len; omega) (by omega) (by have := divChunk_22_len; omega)
          else
            exact checkDivChunk_sound divChunk_23 2301 k divChunk_23_ok (by omega) (by have := divChunk_23_len; omega) (by omega) (by have := divChunk_23_len; omega)
  else
    if h_24_35 : k ≤ 3600 then
      if h_24_29 : k ≤ 3000 then
        if h_24_26 : k ≤ 2700 then
          if h_24_25 : k ≤ 2600 then
            if h_24_24 : k ≤ 2500 then
              exact checkDivChunk_sound divChunk_24 2401 k divChunk_24_ok (by omega) (by have := divChunk_24_len; omega) (by omega) (by have := divChunk_24_len; omega)
            else
              exact checkDivChunk_sound divChunk_25 2501 k divChunk_25_ok (by omega) (by have := divChunk_25_len; omega) (by omega) (by have := divChunk_25_len; omega)
          else
            exact checkDivChunk_sound divChunk_26 2601 k divChunk_26_ok (by omega) (by have := divChunk_26_len; omega) (by omega) (by have := divChunk_26_len; omega)
        else
          if h_27_28 : k ≤ 2900 then
            if h_27_27 : k ≤ 2800 then
              exact checkDivChunk_sound divChunk_27 2701 k divChunk_27_ok (by omega) (by have := divChunk_27_len; omega) (by omega) (by have := divChunk_27_len; omega)
            else
              exact checkDivChunk_sound divChunk_28 2801 k divChunk_28_ok (by omega) (by have := divChunk_28_len; omega) (by omega) (by have := divChunk_28_len; omega)
          else
            exact checkDivChunk_sound divChunk_29 2901 k divChunk_29_ok (by omega) (by have := divChunk_29_len; omega) (by omega) (by have := divChunk_29_len; omega)
      else
        if h_30_32 : k ≤ 3300 then
          if h_30_31 : k ≤ 3200 then
            if h_30_30 : k ≤ 3100 then
              exact checkDivChunk_sound divChunk_30 3001 k divChunk_30_ok (by omega) (by have := divChunk_30_len; omega) (by omega) (by have := divChunk_30_len; omega)
            else
              exact checkDivChunk_sound divChunk_31 3101 k divChunk_31_ok (by omega) (by have := divChunk_31_len; omega) (by omega) (by have := divChunk_31_len; omega)
          else
            exact checkDivChunk_sound divChunk_32 3201 k divChunk_32_ok (by omega) (by have := divChunk_32_len; omega) (by omega) (by have := divChunk_32_len; omega)
        else
          if h_33_34 : k ≤ 3500 then
            if h_33_33 : k ≤ 3400 then
              exact checkDivChunk_sound divChunk_33 3301 k divChunk_33_ok (by omega) (by have := divChunk_33_len; omega) (by omega) (by have := divChunk_33_len; omega)
            else
              exact checkDivChunk_sound divChunk_34 3401 k divChunk_34_ok (by omega) (by have := divChunk_34_len; omega) (by omega) (by have := divChunk_34_len; omega)
          else
            exact checkDivChunk_sound divChunk_35 3501 k divChunk_35_ok (by omega) (by have := divChunk_35_len; omega) (by omega) (by have := divChunk_35_len; omega)
    else
      if h_36_41 : k ≤ 4200 then
        if h_36_38 : k ≤ 3900 then
          if h_36_37 : k ≤ 3800 then
            if h_36_36 : k ≤ 3700 then
              exact checkDivChunk_sound divChunk_36 3601 k divChunk_36_ok (by omega) (by have := divChunk_36_len; omega) (by omega) (by have := divChunk_36_len; omega)
            else
              exact checkDivChunk_sound divChunk_37 3701 k divChunk_37_ok (by omega) (by have := divChunk_37_len; omega) (by omega) (by have := divChunk_37_len; omega)
          else
            exact checkDivChunk_sound divChunk_38 3801 k divChunk_38_ok (by omega) (by have := divChunk_38_len; omega) (by omega) (by have := divChunk_38_len; omega)
        else
          if h_39_40 : k ≤ 4100 then
            if h_39_39 : k ≤ 4000 then
              exact checkDivChunk_sound divChunk_39 3901 k divChunk_39_ok (by omega) (by have := divChunk_39_len; omega) (by omega) (by have := divChunk_39_len; omega)
            else
              exact checkDivChunk_sound divChunk_40 4001 k divChunk_40_ok (by omega) (by have := divChunk_40_len; omega) (by omega) (by have := divChunk_40_len; omega)
          else
            exact checkDivChunk_sound divChunk_41 4101 k divChunk_41_ok (by omega) (by have := divChunk_41_len; omega) (by omega) (by have := divChunk_41_len; omega)
      else
        if h_42_44 : k ≤ 4500 then
          if h_42_43 : k ≤ 4400 then
            if h_42_42 : k ≤ 4300 then
              exact checkDivChunk_sound divChunk_42 4201 k divChunk_42_ok (by omega) (by have := divChunk_42_len; omega) (by omega) (by have := divChunk_42_len; omega)
            else
              exact checkDivChunk_sound divChunk_43 4301 k divChunk_43_ok (by omega) (by have := divChunk_43_len; omega) (by omega) (by have := divChunk_43_len; omega)
          else
            exact checkDivChunk_sound divChunk_44 4401 k divChunk_44_ok (by omega) (by have := divChunk_44_len; omega) (by omega) (by have := divChunk_44_len; omega)
        else
          if h_45_46 : k ≤ 4700 then
            if h_45_45 : k ≤ 4600 then
              exact checkDivChunk_sound divChunk_45 4501 k divChunk_45_ok (by omega) (by have := divChunk_45_len; omega) (by omega) (by have := divChunk_45_len; omega)
            else
              exact checkDivChunk_sound divChunk_46 4601 k divChunk_46_ok (by omega) (by have := divChunk_46_len; omega) (by omega) (by have := divChunk_46_len; omega)
          else
            exact checkDivChunk_sound divChunk_47 4701 k divChunk_47_ok (by omega) (by have := divChunk_47_len; omega) (by omega) (by have := divChunk_47_len; omega)

private lemma no_witness_4722 : ¬ (0 < OeisA234360.a 4722) := by
  intro hpos
  unfold OeisA234360.a at hpos
  rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
  rw [Finset.mem_filter, Finset.mem_Ico] at hk
  exact not_prime_all_range k hk.1.1 (by omega) hk.2

end OeisA234360C1Disproof

theorem OMA.disproof : ¬ (type_of% @OeisA234360.conjecture_1) := by
  intro h
  exact OeisA234360C1Disproof.no_witness_4722 (h 4722 (by omega))
