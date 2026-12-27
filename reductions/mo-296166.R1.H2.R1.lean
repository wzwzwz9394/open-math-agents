import OMAReductions.R_mo_296166_R1

/-!
For `m = d*u` and `2^d + 1 = (2*m+1)*c`, reduction modulo `m` gives
`2^d ≡ c-1`. In particular `c-1` is coprime to `m`, and the Fermat condition
for `m` becomes `(c-1)^u ≡ 2`. Meanwhile every divisor of `2^d+1` sees
`(-2)^d = 1`. Quadratic reciprocity restricts its prime factors to 1 or 3
modulo 8. A prime cofactor `c > 3` would give an order dividing both `d`
and `c-1`, hence order one, a contradiction. The composite cofactor is
at least 27 if divisible by 3, and at least 187 otherwise.
-/

namespace OMA.R_mo_296166_R1_H2_R1

open OMA.S_mo_296166

private theorem neg_pow_eq_one {d n c b : ℕ} (od : Odd d)
    (he : 2 ^ d + 1 = n * c) (hb : b ∣ n * c) : (-2 : ZMod b) ^ d = 1 := by
  have hz : (((n * c : ℕ) : ZMod b)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  have h := congrArg (fun x : ℕ => (x : ZMod b)) he
  push_cast at h hz
  rw [hz] at h
  rw [od.neg_pow, show (2 : ZMod b)^d = -1 by linear_combination h]
  simp

private theorem prime_residue {d n c p : ℕ} (od : Odd d) (he : 2 ^ d + 1 = n * c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ n * c) : p % 8 = 1 ∨ p % 8 = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  have h := neg_pow_eq_one od he hdiv
  obtain ⟨k, hk⟩ := od
  refine ⟨(-2 : ZMod p) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = d + 1 by omega, pow_succ, h, one_mul]

private theorem residues {d n c : ℕ} (od : Odd d) (he : 2 ^ d + 1 = n * c)
    (hn : Odd n) (hc : Odd c) : ∀ b : ℕ, b ∣ n * c → b % 8 = 1 ∨ b % 8 = 3 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    have hbodd : Odd b := (hn.mul hc).of_dvd_nat hb
    by_cases hb1 : b = 1
    · simp [hb1]
    have hb2 : 2 ≤ b := by have := Nat.odd_iff.mp hbodd; omega
    by_cases hp : b.Prime
    · exact prime_residue od he hp (by have := Nat.odd_iff.mp hbodd; omega) hb
    obtain ⟨a, had, ha2, hab⟩ := Nat.exists_dvd_of_not_prime2 hb2 hp
    obtain ⟨k, hk⟩ := had
    have hkpos : 0 < k := by
      by_contra! hn
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      omega
    have hka : k < b := by
      have hle := Nat.mul_le_mul_right k ha2
      omega
    have hkd : k ∣ b := ⟨a, hk.trans (Nat.mul_comm a k)⟩
    have hra := ih a hab (dvd_trans ⟨k, hk⟩ hb)
    have hrk := ih k hka (dvd_trans hkd hb)
    rw [hk, Nat.mul_mod]
    rcases hra with h | h <;> rcases hrk with h' | h' <;> simp [h, h']

private theorem half_coprime {d m c : ℕ} (om : Odd m)
    (he : 2 ^ d + 1 = (2*m+1) * c) : (c - 1).Coprime m := by
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (c-1) m ≠ 1 from h)
  have hpC := hpd.trans (Nat.gcd_dvd_left (c-1) m)
  have hpM := hpd.trans (Nat.gcd_dvd_right (c-1) m)
  obtain ⟨k, hk⟩ := hpM
  obtain ⟨j, hj⟩ := hpC
  have hc : 1 ≤ c := by
    by_contra! hn
    have : c = 0 := by omega
    simp [this] at he
  have hd : p ∣ 2 ^ d := by
    refine ⟨2*k*c+j, ?_⟩
    have hj' : c = p*j+1 := by omega
    nlinarith [he, congrArg (fun x : ℕ => 2*x*c) hk]
  have hp2 := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  rcases hp2 with h1 | h2
  · exact hp.ne_one h1
  · exact om.not_two_dvd_nat (h2 ▸ (show p ∣ m from ⟨k, hk⟩))

private theorem cofactor_composite {d m c : ℕ} (od : Odd d) (hc : 5 ≤ c)
    (hdm : d ∣ m) (hcop : (c - 1).Coprime m)
    (he : 2 ^ d + 1 = (2*m+1) * c) : ¬ c.Prime := by
  intro hp
  let : Fact c.Prime := ⟨hp⟩
  have hpow := neg_pow_eq_one od he (dvd_mul_left c (2*m+1))
  have hne : (-2 : ZMod c) ≠ 0 := by
    intro h
    rw [h, zero_pow od.pos.ne'] at hpow
    exact zero_ne_one hpow
  have hadd := ZMod.orderOf_dvd_card_sub_one hne
  have hdvd := (orderOf_dvd_of_pow_eq_one hpow).trans hdm
  have hg := Nat.dvd_gcd hadd hdvd
  change Nat.gcd (c-1) m = 1 at hcop
  rw [hcop] at hg
  have h := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg)
  have hz : (3 : ZMod c) = 0 := by linear_combination -h
  have hc3 : c ∣ 3 := (ZMod.natCast_eq_zero_iff 3 c).mp (by simpa using hz)
  exact (by omega : ¬ c ≤ 3) (Nat.le_of_dvd (by decide) hc3)

private theorem strong_fermat {m : ℕ} (hm : 2 < m) (test : StrongProbablePrime m) :
    (2 : ZMod m) ^ m = 2 := by
  have h : (2 : ZMod m) ^ (m-1) = 1 := by
    rcases test with h | ⟨_, e, s, _, hms, h | ⟨r, hrs, h⟩⟩
    · omega
    · have h' : (2 : ZMod m) ^ e = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [hms, pow_mul, h', one_pow]
    · have h' : (2 : ZMod m) ^ (e * 2 ^ r) = -1 := by
        simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
      have hexp : e * 2 ^ s = (e * 2 ^ r) * (2 * 2 ^ (s-r-1)) := by
        conv_lhs => rw [show s = r + (1 + (s-r-1)) by omega, pow_add, pow_add, pow_one]
        ring
      rw [hms, hexp, pow_mul, h', pow_mul, show (-1 : ZMod m)^2 = 1 by ring, one_pow]
  calc
    (2 : ZMod m)^m = (2 : ZMod m)^(m-1+1) := congrArg _ (by omega)
    _ = 2 := by rw [pow_succ, h, one_mul]

private theorem inner_congruence {d u c : ℕ} (hm : 2 < d*u) (hc : 1 ≤ c)
    (he : 2 ^ d + 1 = (2*(d*u)+1)*c) (test : StrongProbablePrime (d*u)) :
    (c-1)^u ≡ 2 [MOD d*u] := by
  let m := d*u
  change 2 ^ d + 1 = (2*m+1)*c at he
  have h := congrArg (fun x : ℕ => (x : ZMod m)) he
  have hzero : (m : ZMod m) = 0 := ZMod.natCast_self m
  push_cast at h
  change (2 : ZMod m)^d + 1 = (2*(m : ZMod m)+1)*(c : ZMod m) at h
  simp only [hzero, mul_zero, zero_add, one_mul] at h
  have hpred : ((c-1 : ℕ) : ZMod m) = (2 : ZMod m)^d := by
    rw [Nat.cast_sub hc, Nat.cast_one]
    linear_combination -h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [hpred, ← pow_mul]
  exact strong_fermat hm test

private theorem large_cofactor {c : ℕ} (hc : 5 ≤ c) (hr : c % 8 = 3)
    (hcomp : ¬ c.Prime) (hres : ∀ b, b ∣ c → b % 8 = 1 ∨ b % 8 = 3) :
    (3 ∣ c → 27 ≤ c) ∧ (¬ 3 ∣ c → 187 ≤ c) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    obtain ⟨b, hbd, hb2, hbc⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ c) hcomp
    obtain ⟨q, hq⟩ := hbd
    have hqd : q ∣ c := ⟨b, hq.trans (Nat.mul_comm b q)⟩
    have hb3 : b % 3 ≠ 0 := fun hz => h ((Nat.dvd_of_mod_eq_zero hz).trans ⟨q, hq⟩)
    have hq3 : q % 3 ≠ 0 := fun hz => h ((Nat.dvd_of_mod_eq_zero hz).trans hqd)
    have hq2 : 2 ≤ q := by by_contra! h; interval_cases q <;> simp_all
    have hb := hres b ⟨q, hq⟩
    have hq' := hres q hqd
    have hb11 : 11 ≤ b := by omega
    have hq11 : 11 ≤ q := by omega
    have one : 17 ≤ b ∨ 17 ≤ q := by
      by_contra! hsmall
      have hb' : b % 8 = 3 := by omega
      have hq'' : q % 8 = 3 := by omega
      rw [hq, Nat.mul_mod, hb', hq''] at hr
      norm_num at hr
    rcases one with h17 | h17
    · rw [hq]
      exact Nat.mul_le_mul h17 hq11
    · rw [hq]
      exact Nat.mul_le_mul hb11 h17

/-- Residual negative-sign cases whose complementary factor is divisible by 3. -/
def H1 : Prop := ∀ d u c : ℕ, 1 < d → Odd d → 3 ≤ u → Odd u → 27 ≤ c → 3 ∣ c →
  2^d+1 = (2*(d*u)+1)*c → c % 8 = 3 → ¬ c.Prime →
  (∀ b, b ∣ (2*(d*u)+1)*c → b % 8 = 1 ∨ b % 8 = 3) →
  (c-1)^u ≡ 2 [MOD d*u] → StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

/-- Residual negative-sign cases whose complementary factor is prime to 3. -/
def H2 : Prop := ∀ d u c : ℕ, 1 < d → Odd d → 3 ≤ u → Odd u → 187 ≤ c → ¬ 3 ∣ c →
  2^d+1 = (2*(d*u)+1)*c → c % 8 = 3 → ¬ c.Prime →
  (∀ b, b ∣ (2*(d*u)+1)*c → b % 8 = 1 ∨ b % 8 = 3) →
  (c-1)^u ≡ 2 [MOD d*u] → StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

theorem main : H1 → H2 → OMA.R_mo_296166_R1.H2 := by
  intro three other d u c hd od hu ou hc he test
  let m := d*u
  let n := 2*m+1
  have om : Odd m := od.mul ou
  have on : Odd n := ⟨m, rfl⟩
  have hodd : Odd (2^d+1) := by
    have hd' : 2 ∣ (2 : ℕ)^d := dvd_pow_self 2 od.pos.ne'
    exact (even_iff_two_dvd.mpr hd').add_odd odd_one
  have oc : Odd c := (Nat.odd_mul.mp (he ▸ hodd)).2
  have hres := residues od he on oc
  have hn8 := hres n (dvd_mul_right n c)
  have hcn := hres c (dvd_mul_left c n)
  have hn3 : n % 8 = 3 := by
    have := Nat.odd_iff.mp om
    dsimp [n]
    omega
  have hd3 : 3 ≤ d := by have := Nat.odd_iff.mp od; omega
  have h2d : (2 : ℕ)^d % 8 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hd3)
  have hm8 := congrArg (fun x : ℕ => x % 8) he
  change (2^d+1)%8 = (n*c)%8 at hm8
  rw [Nat.add_mod, Nat.mul_mod, h2d, hn3] at hm8
  have hc8 : c % 8 = 3 := by omega
  have hcop := half_coprime om he
  have hcomp := cofactor_composite od hc (show d ∣ m from dvd_mul_right d u) hcop he
  have hm3 : 2 < m := by dsimp [m]; nlinarith
  have hinner := inner_congruence hm3 (by omega) he test
  have bounds := large_cofactor hc hc8 hcomp (fun b hb => hres b (hb.trans (dvd_mul_left c n)))
  by_cases h : 3 ∣ c
  · exact three d u c hd od hu ou (bounds.1 h) h he hc8 hcomp hres hinner test
  · exact other d u c hd od hu ou (bounds.2 h) h he hc8 hcomp hres hinner test

end OMA.R_mo_296166_R1_H2_R1
