import OMAReductions.R_oeis_a217496_R1_H1_R1

/-!
Proof of `oeis-a217496.R1.H1.R1.H1`: for every `n ≤ 300` such that `p = f n = 2n^2 + 50n + 23`
is prime, `p % 5 = 1`, and `2p + 1` is composite, the Mersenne number `2^p - 1` is composite.

Out of the 20 surviving values of `n ≤ 300`:
- 19 have an explicit proper divisor `q ∣ 2^p - 1` verified via binary modular exponentiation
  (`2^p % q = 1` with `1 < q < 2^150 - 1 < 2^p - 1`).
- The remaining case `n = 53` (`p = 8291`) fails the base-3 Fermat test:
  `3^(2^8291) ≢ 9 (mod 2^8291 - 1)`.
-/

namespace OMA.P_oeis_a217496_R1_H1_R1_H1

open OMA.S_oeis_a217496

/-- Binary divide-and-conquer universal quantifier over `[lo, lo + len)` with `O(log len)` depth. -/
def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, 1 => P lo
  | lo, len + 2 =>
    let half := (len + 2) / 2
    allRange P lo half && allRange P (lo + half) (len + 2 - half)
termination_by _ len => len

lemma allRange_spec {P : ℕ → Bool} {lo len : ℕ} (h : allRange P lo len = true) :
    ∀ i : ℕ, lo ≤ i → i < lo + len → P i = true := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => intro i h1 h2; omega
    | 1 =>
      intro i h1 h2
      have hi : i = lo := by omega
      subst hi
      simpa [allRange] using h
    | len + 2 =>
      rw [allRange] at h
      simp only [Bool.and_eq_true] at h
      have h1 : (len + 2) / 2 < len + 2 := Nat.div_lt_self (by omega) (by decide)
      have h2 : len + 2 - (len + 2) / 2 < len + 2 := by omega
      intro i hlo hhi
      by_cases hmid : i < lo + (len + 2) / 2
      · exact ih _ h1 h.1 i hlo hmid
      · exact ih _ h2 h.2 i (by omega) (by omega)

lemma allRange_eq_true_of_forall {P : ℕ → Bool} {lo len : ℕ}
    (h : ∀ i : ℕ, lo ≤ i → i < lo + len → P i = true) : allRange P lo len = true := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => simp [allRange]
    | 1 =>
      simpa [allRange] using h lo le_rfl (by omega)
    | len + 2 =>
      rw [allRange, Bool.and_eq_true]
      have h1 : (len + 2) / 2 < len + 2 := Nat.div_lt_self (by omega) (by decide)
      have h2 : len + 2 - (len + 2) / 2 < len + 2 := by omega
      exact ⟨ih _ h1 (fun i a b => h i a (by omega)),
             ih _ h2 (fun i a b => h i (by omega) (by omega))⟩

/-- Fast bounded primality test for odd numbers `< 623^2` using `O(log)` recursion depth. -/
def isOddPrimeSmall (m : ℕ) : Bool :=
  decide (3 ≤ m) && decide (m < 623 * 623) && (m % 2 == 1) &&
    allRange (fun k => let d := 2 * k + 3; decide (m < d * d) || (m % d != 0)) 0 310

lemma prime_of_isOddPrimeSmall {m : ℕ} (h : isOddPrimeSmall m = true) : m.Prime := by
  unfold isOddPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hm3, hmhi⟩, hmod2⟩, hall⟩
  by_contra hnp
  have hmne1 : m ≠ 1 := by omega
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hpp : m.minFac.Prime := Nat.minFac_prime hmne1
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hne2 : m.minFac ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    omega
  have hp3 : 3 ≤ m.minFac := by
    have := hpp.two_le
    omega
  have hpodd : m.minFac % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m.minFac with h0 | h1
    · exfalso
      have h2d : 2 ∣ m.minFac := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.dvd_prime hpp).1 h2d
      omega
    · exact h1
  have hplt : m.minFac < 623 := by nlinarith
  set k := (m.minFac - 3) / 2
  have hklt : k < 310 := by omega
  have hdk : 2 * k + 3 = m.minFac := by omega
  have hstep := allRange_spec hall k (Nat.zero_le k) (by omega)
  simp only [hdk, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hstep
  rcases hstep with hlt | hndvd
  · nlinarith
  · exact hndvd (Nat.mod_eq_zero_of_dvd hdvd)

/-- Fast composite detector: checks that some odd `d = 2k + 3 < m` (`k < 225`) divides `m`. -/
def hasOddProperDiv (m : ℕ) : Bool :=
  !allRange (fun k => let d := 2 * k + 3; decide (m ≤ d) || (m % d != 0)) 0 225

lemma not_prime_of_hasOddProperDiv {m : ℕ} (h : hasOddProperDiv m = true) : ¬ m.Prime := by
  intro hp
  unfold hasOddProperDiv at h
  have hall : allRange (fun k => let d := 2 * k + 3; decide (m ≤ d) || (m % d != 0)) 0 225 = true := by
    apply allRange_eq_true_of_forall
    intro k _ _
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hle : m ≤ 2 * k + 3
    · exact Or.inl hle
    · right
      intro hmod
      have hdvd : 2 * k + 3 ∣ m := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd (2 * k + 3) hdvd with h1 | hself <;> omega
  rw [hall] at h
  exact Bool.false_ne_true h

/-- Binary modular exponentiation computing `b ^ e % m`. -/
def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    let half := powMod b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * b) % m
termination_by e _ => e

lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [powMod, ih _ hlt]
      have hsq : (b ^ ((k + 1) / 2) % m * (b ^ ((k + 1) / 2) % m)) % m =
          b ^ (2 * ((k + 1) / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      split_ifs with heven
      · rw [hsq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)]
      · rw [Nat.mul_mod, hsq, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        have hodd : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [hodd]

lemma not_prime_two_pow_sub_one_of_factor {p q : ℕ}
    (hq1 : 1 < q) (hqhi : q + 1 < 2 ^ 150) (hp : 150 ≤ p) (hpow : powMod 2 p q = 1) :
    ¬ (2 ^ p - 1).Prime := by
  have hmod : 2 ^ p % q = 1 := by
    rw [← powMod_eq]
    exact hpow
  have h1le : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hdvd : q ∣ 2 ^ p - 1 := by
    have hsub : (2 ^ p - 1) % q = 0 := by
      have hdiv := Nat.div_add_mod (2 ^ p) q
      rw [hmod] at hdiv
      have hmul : 2 ^ p - 1 = q * (2 ^ p / q) := by omega
      rw [hmul, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub
  have hpowle : 2 ^ 150 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hlt : q < 2 ^ p - 1 := by omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega

/-- Repeated squaring modulo `M`: computes `x ^ (2 ^ k) % M`. -/
def sqModN (M : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => sqModN M k ((x * x) % M)

lemma sqModN_mod (M k x : ℕ) : sqModN M k x % M = x ^ (2 ^ k) % M := by
  induction k generalizing x with
  | zero => simp [sqModN]
  | succ k ih =>
    rw [sqModN, ih, ← Nat.pow_mod, ← sq, ← pow_mul, pow_succ']

lemma sqModN_lt_of_lt {M k x : ℕ} (hM : 0 < M) (hx : x < M) : sqModN M k x < M := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (Nat.mod_lt _ hM)

lemma not_prime_mersenne_of_fermat (p : ℕ) (hp : 4 ≤ p)
    (hne : (sqModN (2 ^ p - 1) p 3 != 9) = true) : ¬ (2 ^ p - 1).Prime := by
  intro hP
  set M := 2 ^ p - 1
  have hpow16 : 16 ≤ 2 ^ p := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hM9 : 9 < M := by omega
  have hM0 : 0 < M := by omega
  have : Fact M.Prime := ⟨hP⟩
  have h30 : (3 : ZMod M) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod M) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by decide) h'
    omega
  have hflt : (3 : ZMod M) ^ (M - 1) = 1 := ZMod.pow_card_sub_one_eq_one h30
  have hmul : (3 : ZMod M) ^ (2 ^ p) = (9 : ZMod M) := by
    have hexp : 2 ^ p = (M - 1) + 2 := by omega
    rw [hexp, pow_add, hflt, one_mul]
    norm_num
  have hcast : ((3 ^ (2 ^ p) : ℕ) : ZMod M) = ((9 : ℕ) : ZMod M) := by
    push_cast
    exact hmul
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  have h9mod : 9 % M = 9 := Nat.mod_eq_of_lt hM9
  have hsq : sqModN M p 3 % M = 9 := by
    rw [sqModN_mod, hcast, h9mod]
  have hlt : sqModN M p 3 < M := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [sqModN]
    exact sqModN_lt_of_lt hM0 (Nat.mod_lt _ hM0)
  rw [Nat.mod_eq_of_lt hlt] at hsq
  simp only [bne_iff_ne] at hne
  exact hne hsq

lemma check_8291 : (sqModN (2 ^ 8291 - 1) 8291 3 != 9) = true := by
  decide +kernel

/-- Explicit proper divisor `q ∣ 2^(f n) - 1` for each of the 19 factored survivors with `n ≤ 300`. -/
def mersenneFactor : ℕ → ℕ
  | 18  => 33788630721577
  | 32  => 107423446849988119
  | 42  => 2828212481
  | 47  => 248207439687089
  | 77  => 409007
  | 102 => 27434999
  | 128 => 5124066487
  | 152 => 1566266777
  | 162 => 445271453736234815620315013716567606571177
  | 167 => 11290577
  | 168 => 3632777
  | 173 => 6236892761808473
  | 188 => 71138569
  | 197 => 6393842281
  | 212 => 15277673
  | 248 => 298219063
  | 258 => 13144591
  | 272 => 1014904217498868549823
  | 288 => 349442719
  | _   => 0

def checkOk (n : ℕ) : Bool :=
  if f n % 5 != 1 then true
  else if hasOddProperDiv (f n) then true
  else if isOddPrimeSmall (2 * f n + 1) then true
  else if n == 53 then true
  else
    let q := mersenneFactor n
    decide (1 < q) && decide (q + 1 < 2 ^ 150) && decide (150 ≤ f n) &&
      (powMod 2 (f n) q == 1)

lemma all_checkOk : allRange checkOk 0 301 = true := by
  decide +kernel

end OMA.P_oeis_a217496_R1_H1_R1_H1

open OMA.S_oeis_a217496 OMA.P_oeis_a217496_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a217496_R1_H1_R1.H1 := by
  intro n hle hp h5 h2p
  have hok := allRange_spec all_checkOk n (Nat.zero_le n) (by omega)
  unfold checkOk at hok
  have h5' : (f n % 5 != 1) = false := by simp [h5]
  have hcomp : hasOddProperDiv (f n) = false := by
    cases hd : hasOddProperDiv (f n) with
    | false => rfl
    | true => exact absurd hp (not_prime_of_hasOddProperDiv hd)
  have h2p' : isOddPrimeSmall (2 * f n + 1) = false := by
    cases hs : isOddPrimeSmall (2 * f n + 1) with
    | false => rfl
    | true => exact absurd (prime_of_isOddPrimeSmall hs) h2p
  simp only [h5', hcomp, h2p', Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hn53 : n = 53
  · subst hn53
    have hf53 : f 53 = 8291 := by decide
    rw [hf53]
    exact not_prime_mersenne_of_fermat 8291 (by decide) check_8291
  · have hn53' : (n == 53) = false := beq_false_of_ne hn53
    simp only [hn53', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hq1, hqhi⟩, hfp⟩, hpow⟩
    exact not_prime_two_pow_sub_one_of_factor hq1 hqhi hfp hpow
