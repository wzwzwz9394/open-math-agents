-- Source: https://oeis.org/A241206
-- Credit: @mradon1337

import OMAReductions.R_oeis_a241206_R2_H1_R1

/-!
Proof of `oeis-a241206.R2.H1.R1.H1`: for `1 ≤ n ≤ 300`, if `p` is an `n`-digit candidate
whose leading decimal digit is not `9` (so `p < 9 * 10^(n - 1)`), then there exists a
larger `n`-digit prime candidate `q > p` of the form `10^n - (1 + d * 10^j)` (`j < n - 1`,
`1 ≤ d ≤ 8`, with `n - 1` digits `9` and one digit `9 - d`, plus `q = 97` for `n = 2`).

Primality of `q` for `n ∈ [5, 300]` (`k = n - 1 ∈ [4, 299]`) is certified via the same
single-ladder Lucas `(N + 1)` engine (`293` standard cases with `2 * j ≥ k + 2`, plus
multi-factor `M + 1` certificates for `k ∈ {27, 116, 156}`).
-/

namespace OeisA241206R2H1

/-! ### Quadratic ring `Q D r = ZMod r[√D]` and Lucas `(N + 1)` engine -/

private structure Q (D r : ℕ) where
  re : ZMod r
  im : ZMod r
  deriving DecidableEq

namespace Q

variable {D r : ℕ}

private lemma ext {u v : Q D r} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; simp_all

private instance : Zero (Q D r) := ⟨⟨0, 0⟩⟩
private instance : One (Q D r) := ⟨⟨1, 0⟩⟩
private instance : Add (Q D r) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
private instance : Neg (Q D r) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
private instance : Sub (Q D r) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
private instance : Mul (Q D r) :=
  ⟨fun u v => ⟨u.re * v.re + (D : ZMod r) * u.im * v.im, u.re * v.im + u.im * v.re⟩⟩
private instance : NatCast (Q D r) := ⟨fun n => ⟨(n : ZMod r), 0⟩⟩
private instance : IntCast (Q D r) := ⟨fun z => ⟨(z : ZMod r), 0⟩⟩

@[simp] private lemma zero_re : (0 : Q D r).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Q D r).im = 0 := rfl
@[simp] private lemma one_re : (1 : Q D r).re = 1 := rfl
@[simp] private lemma one_im : (1 : Q D r).im = 0 := rfl
@[simp] private lemma add_re (u v : Q D r) : (u + v).re = u.re + v.re := rfl
@[simp] private lemma add_im (u v : Q D r) : (u + v).im = u.im + v.im := rfl
@[simp] private lemma neg_re (u : Q D r) : (-u).re = -u.re := rfl
@[simp] private lemma neg_im (u : Q D r) : (-u).im = -u.im := rfl
@[simp] private lemma sub_re (u v : Q D r) : (u - v).re = u.re - v.re := rfl
@[simp] private lemma sub_im (u v : Q D r) : (u - v).im = u.im - v.im := rfl
@[simp] private lemma mul_re (u v : Q D r) :
    (u * v).re = u.re * v.re + (D : ZMod r) * u.im * v.im := rfl
@[simp] private lemma mul_im (u v : Q D r) :
    (u * v).im = u.re * v.im + u.im * v.re := rfl
@[simp] private lemma natCast_re (n : ℕ) : (n : Q D r).re = (n : ZMod r) := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : Q D r).im = 0 := rfl
@[simp] private lemma intCast_re (z : ℤ) : (z : Q D r).re = (z : ZMod r) := rfl
@[simp] private lemma intCast_im (z : ℤ) : (z : Q D r).im = 0 := rfl

private instance : CommRing (Q D r) where
  add_assoc a b c := by apply Q.ext <;> simp <;> ring
  zero_add a := by apply Q.ext <;> simp
  add_zero a := by apply Q.ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply Q.ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Q.ext <;> simp
  sub_eq_add_neg a b := by apply Q.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Q.ext <;> simp <;> ring
  one_mul a := by apply Q.ext <;> simp
  mul_one a := by apply Q.ext <;> simp
  left_distrib a b c := by apply Q.ext <;> simp <;> ring
  right_distrib a b c := by apply Q.ext <;> simp <;> ring
  zero_mul a := by apply Q.ext <;> simp
  mul_zero a := by apply Q.ext <;> simp
  mul_comm a b := by apply Q.ext <;> simp <;> ring
  natCast_zero := by apply Q.ext <;> simp
  natCast_succ n := by apply Q.ext <;> simp
  intCast_ofNat n := by apply Q.ext <;> simp
  intCast_negSucc n := by apply Q.ext <;> simp [Int.cast_negSucc]

private instance : CharP (Q D r) r where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod r) = 0 := congrArg Q.re h
      exact (ZMod.natCast_eq_zero_iff n r).mp hre
    · intro h
      apply Q.ext
      · exact (ZMod.natCast_eq_zero_iff n r).mpr h
      · simp

private def conj (u : Q D r) : Q D r := ⟨u.re, -u.im⟩

@[simp] private lemma conj_one : conj (1 : Q D r) = 1 := by apply Q.ext <;> simp [conj]

private lemma conj_mul (u v : Q D r) : conj (u * v) = conj u * conj v := by
  apply Q.ext
  · simp [conj]
  · simp [conj]; ring

private lemma conj_pow (u : Q D r) (k : ℕ) : conj (u ^ k) = (conj u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]

private lemma real_pow (x : ZMod r) (k : ℕ) : (⟨x, 0⟩ : Q D r) ^ k = ⟨x ^ k, 0⟩ := by
  induction k with
  | zero => apply Q.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Q.ext <;> simp [pow_succ]

private lemma imag_pow_two_mul (y : ZMod r) (k : ℕ) :
    (⟨0, y⟩ : Q D r) ^ (2 * k) = ⟨((D : ZMod r) * y ^ 2) ^ k, 0⟩ := by
  induction k with
  | zero => apply Q.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, sq]
    apply Q.ext
    · simp [pow_succ]; ring
    · simp [pow_succ]

private lemma frobenius [Fact r.Prime] (hr2 : r ≠ 2) (hDne : (D : ZMod r) ≠ 0)
    (u : Q D r) : u ^ r = u ∨ u ^ r = conj u := by
  have hr : r.Prime := Fact.out
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with rfl | h
    · exact absurd rfl hr2
    · exact h
  have hsplit : u = ⟨u.re, 0⟩ + ⟨0, u.im⟩ := by apply Q.ext <;> simp
  have hfrob : u ^ r = ⟨u.re, (D : ZMod r) ^ ((r - 1) / 2) * u.im⟩ := by
    conv_lhs => rw [hsplit]
    rw [add_pow_char, real_pow, ZMod.pow_card]
    have hr_eq : r = 2 * ((r - 1) / 2) + 1 := by omega
    have him : (⟨0, u.im⟩ : Q D r) ^ r = ⟨0, (D : ZMod r) ^ ((r - 1) / 2) * u.im⟩ := by
      conv_lhs => arg 2; rw [hr_eq]
      rw [pow_succ, imag_pow_two_mul]
      apply Q.ext
      · simp
      · simp only [mul_im, mul_zero, add_zero]
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ, ← hr_eq, ZMod.pow_card]
    rw [him]
    apply Q.ext <;> simp
  set s : ZMod r := (D : ZMod r) ^ ((r - 1) / 2)
  have hs2 : s ^ 2 = 1 := by
    rw [← pow_mul, show (r - 1) / 2 * 2 = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne
  have hs_cases : s = 1 ∨ s = -1 := by
    have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hs_cases with hs1 | hsneg
  · left; rw [hfrob, hs1, one_mul]
  · right; rw [hfrob, hsneg, neg_one_mul]; rfl

private lemma eq_one_of_trace_two [Fact r.Prime] (hr2 : r ≠ 2) (hDne : (D : ZMod r) ≠ 0)
    {x : Q D r} (hnorm : x * conj x = 1) (htr : x + conj x = 2) : x = 1 := by
  set u : Q D r := x - 1
  have hu2 : u ^ 2 = 0 := by
    have h1 : x * (x + conj x - 2) = 0 := by rw [htr, sub_self, mul_zero]
    have h2 : u ^ 2 = x * (x + conj x - 2) + (1 - x * conj x) := by
      simp only [u]; ring
    rw [h2, h1, hnorm, sub_self, add_zero]
  have hre : u.re * u.re + (D : ZMod r) * u.im * u.im = 0 := by
    have := congrArg Q.re hu2
    simpa [sq] using this
  have him : u.re * u.im + u.im * u.re = 0 := by
    have := congrArg Q.im hu2
    simpa [sq] using this
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    have hr : r.Prime := Fact.out
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have hprod : (2 : ZMod r) * (u.re * u.im) = 0 := by linear_combination him
  have hst : u.re * u.im = 0 := (mul_eq_zero.mp hprod).resolve_left h2ne
  have hu0 : u = 0 := by
    rcases mul_eq_zero.mp hst with hs | ht
    · rw [hs, zero_mul, zero_add] at hre
      have hdt : (D : ZMod r) * (u.im * u.im) = 0 := by linear_combination hre
      have ht2 : u.im * u.im = 0 := (mul_eq_zero.mp hdt).resolve_left hDne
      have ht0 : u.im = 0 := mul_self_eq_zero.mp ht2
      apply Q.ext <;> simp [hs, ht0]
    · rw [ht, mul_zero, add_zero] at hre
      have hs0 : u.re = 0 := mul_self_eq_zero.mp hre
      apply Q.ext <;> simp [hs0, ht]
  exact sub_eq_zero.mp hu0

private lemma pow_order_of_norm_one [Fact r.Prime] (hr2 : r ≠ 2) (hDne : (D : ZMod r) ≠ 0)
    {x : Q D r} (hnorm : x * conj x = 1) :
    x ^ (r - 1) = 1 ∨ x ^ (r + 1) = 1 := by
  have hr : r.Prime := Fact.out
  have hr1 : 1 ≤ r := hr.one_le
  rcases frobenius hr2 hDne x with h1 | h2
  · left
    have hmul : x ^ (r - 1) * x = x := by
      rw [← pow_succ, show r - 1 + 1 = r by omega, h1]
    have hfin := congrArg (· * conj x) hmul
    simpa only [mul_assoc, hnorm, mul_one] using hfin
  · right
    rw [pow_succ, h2, mul_comm, hnorm]

end Q

private def lucasPair (q P : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2 % q, P % q)
  | fuel + 1, n =>
    if n = 0 then (2 % q, P % q)
    else
      let res := lucasPair q P fuel (n / 2)
      let a := res.1
      let b := res.2
      if n % 2 = 0 then
        ((a * a + q - 2) % q, (a * b + q - P) % q)
      else
        ((a * b + q - P) % q, (b * b + q - 2) % q)

private lemma mod_sub_cast {r q m c : ℕ} (hrq : r ∣ q) (hcq : c ≤ q) :
    (((m + q - c) % q : ℕ) : ZMod r) = (m : ZMod r) - (c : ZMod r) := by
  have hsub : ((m + q - c : ℕ) : ZMod r) = ((m + q : ℕ) : ZMod r) - (c : ZMod r) := by
    rw [Nat.cast_sub (by omega : c ≤ m + q)]
  have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
  have hdiv := Nat.div_add_mod (m + q - c) q
  have hcast : ((m + q - c : ℕ) : ZMod r) =
      ((q * ((m + q - c) / q) + (m + q - c) % q : ℕ) : ZMod r) := by
    rw [hdiv]
  rw [Nat.cast_add, Nat.cast_mul, hq0, zero_mul, zero_add] at hcast
  rw [← hcast, hsub, Nat.cast_add, hq0, add_zero]

private lemma natCast_sub_eq {D r m c q : ℕ} (hrq : r ∣ q) (hcq : c ≤ q) :
    (((m + q - c) % q : ℕ) : Q D r) = (m : Q D r) - (c : Q D r) := by
  apply Q.ext
  · simp [mod_sub_cast hrq hcq]
  · simp

private lemma trace_two_mul {D r : ℕ} {x : Q D r} (hnorm : x * Q.conj x = 1) (k : ℕ) :
    x ^ (2 * k) + Q.conj (x ^ (2 * k)) = (x ^ k + Q.conj (x ^ k)) ^ 2 - 2 := by
  have hnk : x ^ k * Q.conj (x ^ k) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
  have h2k : x ^ (2 * k) = (x ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h2k, Q.conj_pow]
  have h2 : 2 * (x ^ k * Q.conj (x ^ k)) = 2 := by rw [hnk, mul_one]
  linear_combination -h2

private lemma trace_two_mul_add_one {D r : ℕ} {x : Q D r} (hnorm : x * Q.conj x = 1) (k : ℕ) :
    x ^ (2 * k + 1) + Q.conj (x ^ (2 * k + 1)) =
      (x ^ k + Q.conj (x ^ k)) * (x ^ (k + 1) + Q.conj (x ^ (k + 1))) - (x + Q.conj x) := by
  have hnk : x ^ k * Q.conj (x ^ k) = 1 := by
    rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
  have h1 : x ^ k * Q.conj (x ^ (k + 1)) = Q.conj x := by
    rw [Q.conj_pow, pow_succ, ← mul_assoc, ← Q.conj_pow, hnk, one_mul]
  have h2 : Q.conj (x ^ k) * x ^ (k + 1) = x := by
    rw [pow_succ, ← mul_assoc, mul_comm (Q.conj (x ^ k)), hnk, one_mul]
  have h2k1 : x ^ (2 * k + 1) = x ^ k * x ^ (k + 1) := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
  rw [h2k1, Q.conj_mul]
  linear_combination -(h1 + h2)

private lemma lucasPair_spec {D r q P : ℕ} (hrq : r ∣ q) (hq2 : 2 ≤ q) (hPq : P < q)
    {x : Q D r} (hnorm : x * Q.conj x = 1) (htr : x + Q.conj x = (P : Q D r)) :
    ∀ fuel n, n < 2 ^ fuel →
      let res := lucasPair q P fuel n
      res.1 < q ∧ res.2 < q ∧
      x ^ n + Q.conj (x ^ n) = (res.1 : Q D r) ∧
      x ^ (n + 1) + Q.conj (x ^ (n + 1)) = (res.2 : Q D r) := by
  have h11 : (1 : Q D r) + 1 = ((2 % q : ℕ) : Q D r) := by
    have h2 : (((2 + q - 0) % q : ℕ) : Q D r) = ((2 : ℕ) : Q D r) - ((0 : ℕ) : Q D r) :=
      natCast_sub_eq hrq (Nat.zero_le q)
    simp only [Nat.sub_zero, Nat.add_mod_right, Nat.cast_zero, sub_zero] at h2
    rw [h2]
    apply Q.ext
    · simp only [Q.add_re, Q.one_re, Q.natCast_re]; norm_num
    · simp only [Q.add_im, Q.one_im, Q.natCast_im, add_zero]
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp only [lucasPair, pow_zero, Q.conj_one, Nat.mod_lt _ (by omega : 0 < q), true_and]
    exact ⟨h11, by rw [Nat.mod_eq_of_lt hPq]; simpa using htr⟩
  | succ fuel ih =>
    intro n hn
    unfold lucasPair
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, pow_zero, Q.conj_one, Nat.mod_lt _ (by omega : 0 < q), true_and]
      exact ⟨h11, by rw [Nat.mod_eq_of_lt hPq]; simpa using htr⟩
    · simp only [hn0, ↓reduceIte]
      have hklt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      obtain ⟨haq, hbq, ha, hb⟩ := ih (n / 2) hklt
      set a := (lucasPair q P fuel (n / 2)).1
      set b := (lucasPair q P fuel (n / 2)).2
      have haa : x ^ (2 * (n / 2)) + Q.conj (x ^ (2 * (n / 2))) =
          (((a * a + q - 2) % q : ℕ) : Q D r) := by
        rw [trace_two_mul hnorm, ha, natCast_sub_eq hrq hq2, Nat.cast_mul, sq]
        simp
      have hab : x ^ (2 * (n / 2) + 1) + Q.conj (x ^ (2 * (n / 2) + 1)) =
          (((a * b + q - P) % q : ℕ) : Q D r) := by
        rw [trace_two_mul_add_one hnorm, ha, hb, htr, natCast_sub_eq hrq (by omega), Nat.cast_mul]
      have hbb : x ^ (2 * (n / 2 + 1)) + Q.conj (x ^ (2 * (n / 2 + 1))) =
          (((b * b + q - 2) % q : ℕ) : Q D r) := by
        rw [trace_two_mul hnorm, hb, natCast_sub_eq hrq hq2, Nat.cast_mul, sq]
        simp
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, Nat.mod_lt _ (by omega : 0 < q), true_and]
        rw [show n = 2 * (n / 2) by omega]
        exact ⟨haa, hab⟩
      · simp only [hev, ↓reduceIte, Nat.mod_lt _ (by omega : 0 < q), true_and]
        have hn1 : 2 * (n / 2) + 1 = n := by omega
        have hn2 : 2 * (n / 2 + 1) = n + 1 := by omega
        exact ⟨by rwa [hn1] at hab, by rwa [hn2] at hbb⟩

private lemma pow_gcd_eq_one {M : Type*} [Monoid M] {u : M} {a b : ℕ}
    (ha : u ^ a = 1) (hb : u ^ b = 1) : u ^ Nat.gcd a b = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hdiv := Nat.div_add_mod b a
    have h1 : u ^ (a * (b / a) + b % a) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, ha, one_pow, one_mul] at h1
    exact h1

private lemma prime_pow_dvd_of_pow_eq_one {M : Type*} [Monoid M] {p e m : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) {y : M}
    (h1 : y ^ (p ^ e) = 1) (hne : y ^ (p ^ (e - 1)) ≠ 1) (hm : y ^ m = 1) :
    p ^ e ∣ m := by
  set d := Nat.gcd m (p ^ e)
  have hd_one : y ^ d = 1 := pow_gcd_eq_one hm h1
  obtain ⟨k, hkle, hdeq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right m (p ^ e))
  by_cases hke : k = e
  · rw [← hke, ← hdeq]; exact Nat.gcd_dvd_left m (p ^ e)
  · exfalso
    have hkle1 : k ≤ e - 1 := by omega
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hkle1
    rw [hc, pow_mul, ← hdeq, hd_one, one_pow] at hne
    exact hne rfl

private lemma prime_of_min_dvd {n B : ℕ} (hn : 2 ≤ n) (hB : n < B ^ 2)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → B ≤ r) : n.Prime := by
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hge : B ≤ n.minFac := hmin n.minFac hp hdvd
  have hge2 : B ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
  omega

private lemma zmod_ne_zero_of_gcd_eq_one {r a M : ℕ} [Fact r.Prime]
    (hrM : r ∣ M) (hg : Nat.gcd a M = 1) : (a : ZMod r) ≠ 0 := by
  intro h0
  have hra : r ∣ a := (ZMod.natCast_eq_zero_iff a r).mp h0
  have hrd : r ∣ Nat.gcd a M := Nat.dvd_gcd hra hrM
  rw [hg] at hrd
  have hr : r.Prime := Fact.out
  exact hr.not_dvd_one hrd

private lemma ne_one_of_trace_gcd {D r M v : ℕ} [Fact r.Prime]
    (hrM : r ∣ M) (hM2 : 2 ≤ M) {z : Q D r}
    (htr : z + Q.conj z = (v : Q D r))
    (hg : Nat.gcd (v + M - 2) M = 1) : z ≠ 1 := by
  intro hz1
  have htr2 : (v : Q D r) = 1 + 1 := by rw [← htr, hz1, Q.conj_one]
  have hvre : (v : ZMod r) = 2 := by
    have h := congrArg Q.re htr2
    rw [Q.natCast_re, Q.add_re, Q.one_re] at h
    exact h.trans one_add_one_eq_two
  have hsub0 : ((v + M - 2 : ℕ) : ZMod r) = 0 := by
    have hM0 : (M : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff M r).mpr hrM
    rw [Nat.cast_sub (by omega : 2 ≤ v + M), Nat.cast_add, hM0, add_zero, hvre]
    norm_num
  exact zmod_ne_zero_of_gcd_eq_one hrM hg hsub0

private lemma exists_norm_one_trace {u r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hu2 : 2 ≤ u) :
    ∃ x : Q (u * u - 4) r, x * Q.conj x = 1 ∧ x + Q.conj x = (u : Q (u * u - 4) r) := by
  have hr : r.Prime := Fact.out
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have h2inv : (2 : ZMod r) * (2 : ZMod r)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod r) * ((2 : ZMod r)⁻¹ * (2 : ZMod r)⁻¹) = 1 := by
    calc (4 : ZMod r) * ((2 : ZMod r)⁻¹ * (2 : ZMod r)⁻¹)
        = (2 * (2 : ZMod r)⁻¹) * (2 * (2 : ZMod r)⁻¹) := by ring
      _ = 1 * 1 := by rw [h2inv]
      _ = 1 := one_mul 1
  have hDcast : ((u * u - 4 : ℕ) : ZMod r) = (u : ZMod r) * (u : ZMod r) - 4 := by
    rw [Nat.cast_sub (by nlinarith : 4 ≤ u * u), Nat.cast_mul]; norm_num
  refine ⟨⟨(u : ZMod r) * (2 : ZMod r)⁻¹, (2 : ZMod r)⁻¹⟩, ?_, ?_⟩
  · apply Q.ext
    · simp only [Q.conj, Q.mul_re, Q.one_re, hDcast]
      linear_combination h4inv
    · simp only [Q.conj, Q.mul_im, Q.one_im]; ring
  · apply Q.ext
    · simp only [Q.conj, Q.add_re, Q.natCast_re]
      linear_combination (u : ZMod r) * h2inv
    · simp only [Q.conj, Q.add_im, Q.natCast_im]; ring

private lemma pow10_lt_pow2_four {m : ℕ} (hm : 1 ≤ m) : 10 ^ m < 2 ^ (4 * m) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 10 < 2 ^ 4) (by omega)

/-! ### Fast single-ladder check for standard `2 * j ≥ k + 2` cases -/

private def checkStdV (M w : ℕ) : Bool :=
  let v2 := (w * w + M - 2) % M
  let v3 := (w * v2 + M - w) % M
  let v5 := (v2 * v3 + M - w) % M
  let v10 := (v5 * v5 + M - 2) % M
  (v10 == 2) &&
  (Nat.gcd (v5 + M - 2) M == 1) &&
  (Nat.gcd (v2 + M - 2) M == 1)

private lemma checkStdV_spec {M w : ℕ} (h : checkStdV M w = true) :
    ∃ v2 v3 v5 v10 : ℕ,
      v2 = (w * w + M - 2) % M ∧
      v3 = (w * v2 + M - w) % M ∧
      v5 = (v2 * v3 + M - w) % M ∧
      v10 = (v5 * v5 + M - 2) % M ∧
      v10 = 2 ∧ Nat.gcd (v5 + M - 2) M = 1 ∧ Nat.gcd (v2 + M - 2) M = 1 := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  unfold checkStdV at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def stdCertOk (k j d u : ℕ) : Bool :=
  let M := 10 ^ (k + 1) - (1 + d * 10 ^ j)
  decide (3 ≤ u) && decide (u < M) && decide (2 ≤ M) && decide (1 ≤ j) &&
  decide (j < k) && decide (1 ≤ d) && decide (d ≤ 8) && decide (k + 2 ≤ 2 * j) &&
  (Nat.gcd (u * u - 4) M == 1) &&
  checkStdV M (lucasPair M u (4 * (k + 1)) ((M + 1) / 10)).1

private lemma stdCertOk_prime {k j d u : ℕ} (hok : stdCertOk k j d u = true) :
    j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ (10 ^ (k + 1) - (1 + d * 10 ^ j)).Prime := by
  generalize hM_def : 10 ^ (k + 1) - (1 + d * 10 ^ j) = M
  have hok' : (decide (3 ≤ u) && decide (u < M) && decide (2 ≤ M) && decide (1 ≤ j) &&
      decide (j < k) && decide (1 ≤ d) && decide (d ≤ 8) && decide (k + 2 ≤ 2 * j) &&
      (Nat.gcd (u * u - 4) M == 1) &&
      checkStdV M (lucasPair M u (4 * (k + 1)) ((M + 1) / 10)).1) = true := by
    rw [← hM_def]; exact hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hok'
  rcases hok' with ⟨hu3, huM, hM2, hj1, hjk, hd1, hd8, h2j, hDM, hV⟩
  generalize hw_def : (lucasPair M u (4 * (k + 1)) ((M + 1) / 10)).1 = w at hV
  obtain ⟨v2, v3, v5, v10, hv2_def, hv3_def, hv5_def, hv10_def, hv10, hv5g, hv2g⟩ := checkStdV_spec hV
  refine ⟨hjk, hd1, hd8, ?_⟩
  have hpow_le : d * 10 ^ j ≤ 10 ^ (k + 1) := by
    have h1 : 10 ^ (j + 1) ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc d * 10 ^ j ≤ 10 * 10 ^ j := Nat.mul_le_mul_right _ (by omega)
      _ = 10 ^ (j + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 10 ^ (k + 1) := h1
  have hsub_ge : 1 + d * 10 ^ j ≤ 10 ^ (k + 1) := by
    have h1 : 10 ^ (j + 1) ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h10j : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by omega)
    have h2 : d * 10 ^ j + 10 ^ j ≤ 10 ^ (j + 1) := by
      rw [pow_succ, mul_comm]; nlinarith
    omega
  have hM1 : M + 1 = 10 ^ (k + 1) - d * 10 ^ j := by rw [← hM_def]; omega
  have hM1_eq : M + 1 = (10 ^ (k + 1 - j) - d) * 10 ^ j := by
    rw [Nat.sub_mul, ← pow_add, show k + 1 - j + j = k + 1 by omega, hM1]
  have h10j_dvd : 10 ^ j ∣ M + 1 := ⟨10 ^ (k + 1 - j) - d, by rw [hM1_eq, mul_comm]⟩
  have h10_dvd : 10 ∣ M + 1 := dvd_trans (dvd_pow_self 10 (by omega : j ≠ 0)) h10j_dvd
  have hM_odd : M % 2 = 1 := by
    obtain ⟨t, ht⟩ := h10_dvd; omega
  have h10j_ge : 2 ≤ 10 ^ j := by
    calc 2 ≤ 10 ^ 1 := by decide
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by omega) hj1
  have hBsq : M < (10 ^ j - 1) ^ 2 := by
    have h10k2 : 10 ^ (k + 2) ≤ (10 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by omega) h2j
    have h10k1 : 10 ^ (k + 1) < 10 ^ (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      have : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ 10 (by omega)
      omega
    have h10j_lt : 2 * 10 ^ j < 10 ^ (k + 2) - 10 ^ (k + 1) := by
      have hsub9 : 10 ^ (k + 2) - 10 ^ (k + 1) = 9 * 10 ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; omega
      rw [hsub9]
      have hjk1 : 10 ^ j ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ 10 (by omega)
      omega
    have hsq : (10 ^ j - 1) ^ 2 + 2 * 10 ^ j = (10 ^ j) ^ 2 + 1 := by
      have h1 : 1 ≤ 10 ^ j := by omega
      zify [h1]; ring
    have hMlt : M < 10 ^ (k + 1) := by rw [← hM_def]; omega
    omega
  apply prime_of_min_dvd hM2 hBsq
  intro r hr hrM
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    obtain ⟨t, ht⟩ := hrM; omega
  have hDne : ((u * u - 4 : ℕ) : ZMod r) ≠ 0 := zmod_ne_zero_of_gcd_eq_one hrM hDM
  obtain ⟨x, hnorm, htr⟩ := exists_norm_one_trace (u := u) (r := r) hr2 (by omega)
  have hlt_fuel : (M + 1) / 10 < 2 ^ (4 * (k + 1)) := by
    have h1 : 10 ^ (k + 1) < 2 ^ (4 * (k + 1)) := pow10_lt_pow2_four (by omega)
    omega
  obtain ⟨hwM, _, hw_tr, _⟩ := lucasPair_spec hrM hM2 huM hnorm htr (4 * (k + 1)) ((M + 1) / 10) hlt_fuel
  rw [hw_def] at hwM hw_tr
  set y : Q (u * u - 4) r := x ^ ((M + 1) / 10)
  have hynorm : y * Q.conj y = 1 := by rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
  have hy2_tr : y ^ 2 + Q.conj (y ^ 2) = (v2 : Q (u * u - 4) r) := by
    have h := trace_two_mul hynorm 1
    simp only [mul_one, pow_one] at h
    rw [hv2_def, h, hw_tr, natCast_sub_eq hrM hM2, Nat.cast_mul, sq]; simp
  have hy3_tr : y ^ 3 + Q.conj (y ^ 3) = (v3 : Q (u * u - 4) r) := by
    have h := trace_two_mul_add_one hynorm 1
    simp only [show 2 * 1 + 1 = 3 by decide, show 1 + 1 = 2 by decide, pow_one] at h
    rw [hv3_def, h, hw_tr, hy2_tr, natCast_sub_eq hrM (by omega : w ≤ M), Nat.cast_mul]
  have hy5_tr : y ^ 5 + Q.conj (y ^ 5) = (v5 : Q (u * u - 4) r) := by
    have h := trace_two_mul_add_one hynorm 2
    simp only [show 2 * 2 + 1 = 5 by decide, show 2 + 1 = 3 by decide] at h
    rw [hv5_def, h, hy2_tr, hy3_tr, hw_tr, natCast_sub_eq hrM (by omega : w ≤ M), Nat.cast_mul]
  have hy10_tr : y ^ 10 + Q.conj (y ^ 10) = (v10 : Q (u * u - 4) r) := by
    have h := trace_two_mul hynorm 5
    simp only [show 2 * 5 = 10 by decide] at h
    rw [hv10_def, h, hy5_tr, natCast_sub_eq hrM hM2, Nat.cast_mul, sq]; simp
  have hxM1 : x ^ (M + 1) = 1 := by
    have hy10eq : y ^ 10 = x ^ (M + 1) := by
      rw [← pow_mul, Nat.div_mul_cancel h10_dvd]
    rw [← hy10eq]
    have hnorm10 : y ^ 10 * Q.conj (y ^ 10) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hynorm, one_pow]
    have htr10 : y ^ 10 + Q.conj (y ^ 10) = 2 := by
      rw [hy10_tr, hv10]; apply Q.ext <;> simp
    exact Q.eq_one_of_trace_two hr2 hDne hnorm10 htr10
  have hx_half_ne : x ^ ((M + 1) / 2) ≠ 1 := by
    have hy5eq : y ^ 5 = x ^ ((M + 1) / 2) := by
      rw [← pow_mul]
      congr 1
      obtain ⟨t, ht⟩ := h10_dvd
      have h1 : (M + 1) / 10 = t := by rw [ht]; exact Nat.mul_div_right t (by decide)
      have h2 : (M + 1) / 2 = 5 * t := by rw [ht, show 10 * t = 2 * (5 * t) by omega]; exact Nat.mul_div_right _ (by decide)
      omega
    rw [← hy5eq]
    exact ne_one_of_trace_gcd hrM hM2 hy5_tr hv5g
  have hx_fifth_ne : x ^ ((M + 1) / 5) ≠ 1 := by
    have hy2eq : y ^ 2 = x ^ ((M + 1) / 5) := by
      rw [← pow_mul]
      congr 1
      obtain ⟨t, ht⟩ := h10_dvd
      have h1 : (M + 1) / 10 = t := by rw [ht]; exact Nat.mul_div_right t (by decide)
      have h2 : (M + 1) / 5 = 2 * t := by rw [ht, show 10 * t = 5 * (2 * t) by omega]; exact Nat.mul_div_right _ (by decide)
      omega
    rw [← hy2eq]
    exact ne_one_of_trace_gcd hrM hM2 hy2_tr hv2g
  have h2j_dvd_M1 : 2 ^ j ∣ M + 1 := by
    have h10 : 10 ^ j = 2 ^ j * 5 ^ j := by rw [← mul_pow]; rfl
    exact dvd_trans ⟨5 ^ j, h10⟩ h10j_dvd
  have h5j_dvd_M1 : 5 ^ j ∣ M + 1 := by
    have h10 : 10 ^ j = 5 ^ j * 2 ^ j := by rw [← mul_pow]; rfl
    exact dvd_trans ⟨2 ^ j, h10⟩ h10j_dvd
  have hdiv_order : ∀ m : ℕ, x ^ m = 1 → 10 ^ j ∣ m := by
    intro m hm
    have h2dvd : 2 ^ j ∣ m := by
      apply prime_pow_dvd_of_pow_eq_one Nat.prime_two hj1 (y := x ^ ((M + 1) / 2 ^ j))
      · rw [← pow_mul, Nat.div_mul_cancel h2j_dvd_M1]; exact hxM1
      · rw [← pow_mul]
        have heq : (M + 1) / 2 ^ j * 2 ^ (j - 1) = (M + 1) / 2 := by
          obtain ⟨t, ht⟩ := h2j_dvd_M1
          have h1 : (M + 1) / 2 ^ j = t := by rw [ht]; exact Nat.mul_div_right t (by positivity)
          have h2 : 2 ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
          have h3 : (M + 1) / 2 = 2 ^ (j - 1) * t := by
            rw [ht, h2, mul_assoc]; exact Nat.mul_div_right _ (by decide)
          rw [h1, h3, mul_comm]
        rw [heq]; exact hx_half_ne
      · rw [← pow_mul, mul_comm _ m, pow_mul, hm, one_pow]
    have h5dvd : 5 ^ j ∣ m := by
      apply prime_pow_dvd_of_pow_eq_one (by decide : Nat.Prime 5) hj1 (y := x ^ ((M + 1) / 5 ^ j))
      · rw [← pow_mul, Nat.div_mul_cancel h5j_dvd_M1]; exact hxM1
      · rw [← pow_mul]
        have heq : (M + 1) / 5 ^ j * 5 ^ (j - 1) = (M + 1) / 5 := by
          obtain ⟨t, ht⟩ := h5j_dvd_M1
          have h1 : (M + 1) / 5 ^ j = t := by rw [ht]; exact Nat.mul_div_right t (by positivity)
          have h2 : 5 ^ j = 5 * 5 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
          have h3 : (M + 1) / 5 = 5 ^ (j - 1) * t := by
            rw [ht, h2, mul_assoc]; exact Nat.mul_div_right _ (by decide)
          rw [h1, h3, mul_comm]
        rw [heq]; exact hx_fifth_ne
      · rw [← pow_mul, mul_comm _ m, pow_mul, hm, one_pow]
    have hcop : Nat.Coprime (2 ^ j) (5 ^ j) :=
      Nat.Coprime.pow j j (by decide : Nat.Coprime 2 5)
    rw [show 10 ^ j = 2 ^ j * 5 ^ j by rw [← mul_pow]; rfl]
    exact hcop.mul_dvd_of_dvd_of_dvd h2dvd h5dvd
  rcases Q.pow_order_of_norm_one hr2 hDne hnorm with hm | hm
  · have hdvd := hdiv_order (r - 1) hm
    have hpos : 0 < r - 1 := by have := hr.two_le; omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  · have hdvd := hdiv_order (r + 1) hm
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ### General multi-factor Lucas `(N + 1)` and Pocklington for special cases `k ∈ {27, 116, 156}` -/

private lemma lucas_prime_pow_dvd {M u q e r : ℕ} [Fact r.Prime]
    (hrM : r ∣ M) (hr2 : r ≠ 2) (hM2 : 2 ≤ M) (huM : u < M)
    (hDM : Nat.gcd (u * u - 4) M = 1)
    (hq : q.Prime) (he : 1 ≤ e) (hqe : q ^ e ∣ M + 1)
    {fuel : ℕ} (hfuel : M + 1 < 2 ^ fuel)
    (hfull : (lucasPair M u fuel (M + 1)).1 = 2)
    (hsub : Nat.gcd ((lucasPair M u fuel ((M + 1) / q)).1 + M - 2) M = 1)
    {x : Q (u * u - 4) r} (hnorm : x * Q.conj x = 1) (htr : x + Q.conj x = (u : Q (u * u - 4) r))
    {m : ℕ} (hm : x ^ m = 1) : q ^ e ∣ m := by
  have hDne : ((u * u - 4 : ℕ) : ZMod r) ≠ 0 := zmod_ne_zero_of_gcd_eq_one hrM hDM
  obtain ⟨_, _, htr_full, _⟩ := lucasPair_spec hrM hM2 huM hnorm htr fuel (M + 1) hfuel
  have hxM1 : x ^ (M + 1) = 1 := by
    have hnorm1 : x ^ (M + 1) * Q.conj (x ^ (M + 1)) = 1 := by
      rw [Q.conj_pow, ← mul_pow, hnorm, one_pow]
    have htr2 : x ^ (M + 1) + Q.conj (x ^ (M + 1)) = 2 := by
      rw [htr_full, hfull]; apply Q.ext <;> simp
    exact Q.eq_one_of_trace_two hr2 hDne hnorm1 htr2
  have hlt_sub : (M + 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
  obtain ⟨_, _, htr_sub, _⟩ := lucasPair_spec hrM hM2 huM hnorm htr fuel ((M + 1) / q) hlt_sub
  have hx_sub_ne : x ^ ((M + 1) / q) ≠ 1 := ne_one_of_trace_gcd hrM hM2 htr_sub hsub
  apply prime_pow_dvd_of_pow_eq_one hq he (y := x ^ ((M + 1) / q ^ e))
  · rw [← pow_mul, Nat.div_mul_cancel hqe]; exact hxM1
  · rw [← pow_mul]
    have heq : (M + 1) / q ^ e * q ^ (e - 1) = (M + 1) / q := by
      obtain ⟨t, ht⟩ := hqe
      have hqpos : 0 < q := hq.pos
      have h1 : (M + 1) / q ^ e = t := by rw [ht]; exact Nat.mul_div_right t (pow_pos hqpos e)
      have h2 : q ^ e = q * q ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
      have h3 : (M + 1) / q = q ^ (e - 1) * t := by
        rw [ht, h2, mul_assoc]; exact Nat.mul_div_right _ hqpos
      rw [h1, h3, mul_comm]
    rw [heq]; exact hx_sub_ne
  · rw [← pow_mul, mul_comm _ m, pow_mul, hm, one_pow]

private def powMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powMod b m fuel (e / 2)
      let s := (h * h) % m
      if e % 2 = 0 then s else (s * b) % m

private lemma powMod_eq (b m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → powMod b m fuel e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [show 2 * (e / 2) = e by omega]
      · simp only [hev, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private lemma prime_of_pocklington {n p fuel : ℕ}
    (hn2 : 2 ≤ n) (hp : p.Prime) (hp_dvd : p ∣ n - 1) (hsq : n < p ^ 2)
    (hfuel : n - 1 < 2 ^ fuel)
    (h1 : powMod 2 n fuel (n - 1) = 1)
    (hg : Nat.gcd (powMod 2 n fuel ((n - 1) / p) + n - 1) n = 1) : n.Prime := by
  apply prime_of_min_dvd hn2 hsq
  intro r hr hrn
  have : Fact r.Prime := ⟨hr⟩
  have h1' : 2 ^ (n - 1) % n = 1 := by rwa [← powMod_eq 2 n fuel (n - 1) hfuel]
  have hg' : Nat.gcd (2 ^ ((n - 1) / p) % n + n - 1) n = 1 := by
    have hlt : (n - 1) / p < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rwa [← powMod_eq 2 n fuel ((n - 1) / p) hlt]
  have hcast_mod : ∀ a : ℕ, ((a % n : ℕ) : ZMod r) = (a : ZMod r) := by
    intro a
    have hn0 : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
    have hdiv := Nat.div_add_mod a n
    have h := congrArg (fun t : ℕ => (t : ZMod r)) hdiv
    simp only [Nat.cast_add, Nat.cast_mul, hn0, zero_mul, zero_add] at h
    exact h
  have h2pow : (2 : ZMod r) ^ (n - 1) = 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod r)) h1'
    rw [hcast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    exact h
  have h2ne0 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h10 : (0 : ZMod r) = 1 := by
      rw [← h2pow, h0, zero_pow (by have := hp.two_le; have := Nat.le_of_dvd (by omega) hp_dvd; omega)]
    exact zero_ne_one h10
  have h2flt : (2 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have h2sub_ne : (2 : ZMod r) ^ ((n - 1) / p) ≠ 1 := by
    intro heq
    have hn0 : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
    have h0 : ((2 ^ ((n - 1) / p) % n + n - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ ((n - 1) / p) % n + n), Nat.cast_add,
        hcast_mod, hn0, add_zero, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, heq, sub_self]
    exact zmod_ne_zero_of_gcd_eq_one hrn hg' h0
  have hpdvd : p ^ 1 ∣ r - 1 := by
    apply prime_pow_dvd_of_pow_eq_one hp (le_refl 1) (y := (2 : ZMod r) ^ ((n - 1) / p))
    · rw [pow_one, ← pow_mul, Nat.div_mul_cancel hp_dvd]; exact h2pow
    · simpa using h2sub_ne
    · rw [← pow_mul, mul_comm _ (r - 1), pow_mul, h2flt, one_pow]
  rw [pow_one] at hpdvd
  have hrpos : 0 < r - 1 := by have := hr.two_le; omega
  have hle := Nat.le_of_dvd hrpos hpdvd
  omega

private def noDivRange (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if lo + 1 = hi then n % lo != 0
    else
      let mid := (lo + hi) / 2
      noDivRange n fuel lo mid && noDivRange n fuel mid hi

private lemma noDivRange_sound {n : ℕ} :
    ∀ fuel lo hi, noDivRange n fuel lo hi = true →
      ∀ d, lo ≤ d → d < hi → ¬ (d ∣ n) := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h; simp [noDivRange] at h
  | succ fuel ih =>
    intro lo hi h d hlo hdhi
    unfold noDivRange at h
    split_ifs at h with h1 h2
    · omega
    · have hdeq : d = lo := by omega
      subst hdeq
      simp only [bne_iff_ne, ne_eq] at h
      intro hdvd; exact h (Nat.mod_eq_zero_of_dvd hdvd)
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : d < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 d hlo hlt
      · exact ih ((lo + hi) / 2) hi h.2 d (by omega) hdhi

private lemma prime_of_noDivRange {n B fuel : ℕ} (hn2 : 2 ≤ n) (hB : n < B ^ 2)
    (hok : noDivRange n fuel 2 B = true) : n.Prime := by
  apply prime_of_min_dvd hn2 hB
  intro r hr hrn
  by_contra hlt
  exact noDivRange_sound fuel 2 B hok r hr.two_le (by omega) hrn

private lemma prime_q116 : (6513641919379205078817101 : ℕ).Prime := by
  have h0 : (23269 : ℕ).Prime :=
    prime_of_noDivRange (B := 153) (fuel := 9) (by decide) (by decide) (by decide +kernel)
  have h1 : (93077 : ℕ).Prime :=
    prime_of_pocklington (fuel := 20) (by decide +kernel) h0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have h2 : (11913857 : ℕ).Prime :=
    prime_of_pocklington (fuel := 25) (by decide +kernel) h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have h3 : (505981506791 : ℕ).Prime :=
    prime_of_pocklington (fuel := 40) (by decide +kernel) h2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have h4 : (1457226739558081 : ℕ).Prime :=
    prime_of_pocklington (fuel := 52) (by decide +kernel) h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact prime_of_pocklington (fuel := 84) (by decide +kernel) h4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_k27 : (10 ^ 28 - (1 + 2 * 10 ^ 9)).Prime := by
  set M := 10 ^ 28 - (1 + 2 * 10 ^ 9)
  set F := 2 ^ 10 * 5 ^ 9 * 1871 * 3061
  have hM2 : 2 ≤ M := by decide +kernel
  have hBsq : M < (F - 1) ^ 2 := by decide +kernel
  have hModd : M % 2 = 1 := by decide +kernel
  have hDM : Nat.gcd (4 * 4 - 4) M = 1 := by decide +kernel
  have hfuel : M + 1 < 2 ^ 94 := by decide +kernel
  have hfull : (lucasPair M 4 94 (M + 1)).1 = 2 := by decide +kernel
  have hs2 : Nat.gcd ((lucasPair M 4 94 ((M + 1) / 2)).1 + M - 2) M = 1 := by decide +kernel
  have hs5 : Nat.gcd ((lucasPair M 4 94 ((M + 1) / 5)).1 + M - 2) M = 1 := by decide +kernel
  have hs1871 : Nat.gcd ((lucasPair M 4 94 ((M + 1) / 1871)).1 + M - 2) M = 1 := by decide +kernel
  have hs3061 : Nat.gcd ((lucasPair M 4 94 ((M + 1) / 3061)).1 + M - 2) M = 1 := by decide +kernel
  have hd2 : 2 ^ 10 ∣ M + 1 := by decide +kernel
  have hd5 : 5 ^ 9 ∣ M + 1 := by decide +kernel
  have hd1871 : 1871 ^ 1 ∣ M + 1 := by decide +kernel
  have hd3061 : 3061 ^ 1 ∣ M + 1 := by decide +kernel
  apply prime_of_min_dvd hM2 hBsq
  intro r hr hrM
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by intro h2; subst h2; obtain ⟨t, ht⟩ := hrM; omega
  have hDne : ((4 * 4 - 4 : ℕ) : ZMod r) ≠ 0 := zmod_ne_zero_of_gcd_eq_one hrM hDM
  obtain ⟨x, hnorm, htr⟩ := exists_norm_one_trace (u := 4) (r := r) hr2 (by decide)
  have hFdvd : ∀ m : ℕ, x ^ m = 1 → F ∣ m := by
    intro m hm
    have d1 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      Nat.prime_two (by decide) hd2 hfuel hfull hs2 hnorm htr hm
    have d2 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 5) (by decide) hd5 hfuel hfull hs5 hnorm htr hm
    have d3 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (prime_of_noDivRange (B := 44) (fuel := 7) (by decide) (by decide) (by decide +kernel))
      (by decide) hd1871 hfuel hfull hs1871 hnorm htr hm
    have d4 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (prime_of_noDivRange (B := 56) (fuel := 7) (by decide) (by decide) (by decide +kernel))
      (by decide) hd3061 hfuel hfull hs3061 hnorm htr hm
    rw [pow_one] at d3 d4
    have c1 : Nat.Coprime (2 ^ 10) (5 ^ 9) := by decide +kernel
    have d12 := c1.mul_dvd_of_dvd_of_dvd d1 d2
    have c2 : Nat.Coprime (2 ^ 10 * 5 ^ 9) 1871 := by decide +kernel
    have d123 := c2.mul_dvd_of_dvd_of_dvd d12 d3
    have c3 : Nat.Coprime (2 ^ 10 * 5 ^ 9 * 1871) 3061 := by decide +kernel
    exact c3.mul_dvd_of_dvd_of_dvd d123 d4
  rcases Q.pow_order_of_norm_one hr2 hDne hnorm with hm | hm
  · have hpos : 0 < r - 1 := by have := hr.two_le; omega
    have hle := Nat.le_of_dvd hpos (hFdvd (r - 1) hm); omega
  · have hle := Nat.le_of_dvd (by omega) (hFdvd (r + 1) hm); omega

private lemma prime_k116 : (10 ^ 117 - (1 + 5 * 10 ^ 33)).Prime := by
  set M := 10 ^ 117 - (1 + 5 * 10 ^ 33)
  set q : ℕ := 6513641919379205078817101
  set F := 2 ^ 33 * 5 ^ 34 * q
  have hM2 : 2 ≤ M := by decide +kernel
  have hBsq : M < (F - 1) ^ 2 := by decide +kernel
  have hModd : M % 2 = 1 := by decide +kernel
  have hDM : Nat.gcd (10 * 10 - 4) M = 1 := by decide +kernel
  have hfuel : M + 1 < 2 ^ (4 * 117) := by
    have h1 := pow10_lt_pow2_four (m := 117) (by decide)
    have h2 : M + 1 ≤ 10 ^ 117 := by decide +kernel
    omega
  have hfull : (lucasPair M 10 (4 * 117) (M + 1)).1 = 2 := by decide +kernel
  have hs2 : Nat.gcd ((lucasPair M 10 (4 * 117) ((M + 1) / 2)).1 + M - 2) M = 1 := by decide +kernel
  have hs5 : Nat.gcd ((lucasPair M 10 (4 * 117) ((M + 1) / 5)).1 + M - 2) M = 1 := by decide +kernel
  have hsq : Nat.gcd ((lucasPair M 10 (4 * 117) ((M + 1) / q)).1 + M - 2) M = 1 := by decide +kernel
  have hd2 : 2 ^ 33 ∣ M + 1 := by decide +kernel
  have hd5 : 5 ^ 34 ∣ M + 1 := by decide +kernel
  have hdq : q ^ 1 ∣ M + 1 := by decide +kernel
  apply prime_of_min_dvd hM2 hBsq
  intro r hr hrM
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by intro h2; subst h2; obtain ⟨t, ht⟩ := hrM; omega
  have hDne : ((10 * 10 - 4 : ℕ) : ZMod r) ≠ 0 := zmod_ne_zero_of_gcd_eq_one hrM hDM
  obtain ⟨x, hnorm, htr⟩ := exists_norm_one_trace (u := 10) (r := r) hr2 (by decide)
  have hFdvd : ∀ m : ℕ, x ^ m = 1 → F ∣ m := by
    intro m hm
    have d1 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      Nat.prime_two (by decide) hd2 hfuel hfull hs2 hnorm htr hm
    have d2 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 5) (by decide) hd5 hfuel hfull hs5 hnorm htr hm
    have d3 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      prime_q116 (by decide) hdq hfuel hfull hsq hnorm htr hm
    rw [pow_one] at d3
    have c1 : Nat.Coprime (2 ^ 33) (5 ^ 34) :=
      Nat.Coprime.pow 33 34 (by decide : Nat.Coprime 2 5)
    have d12 := c1.mul_dvd_of_dvd_of_dvd d1 d2
    have c2 : Nat.Coprime (2 ^ 33 * 5 ^ 34) q := by decide +kernel
    exact c2.mul_dvd_of_dvd_of_dvd d12 d3
  rcases Q.pow_order_of_norm_one hr2 hDne hnorm with hm | hm
  · have hpos : 0 < r - 1 := by have := hr.two_le; omega
    have hle := Nat.le_of_dvd hpos (hFdvd (r - 1) hm); omega
  · have hle := Nat.le_of_dvd (by omega) (hFdvd (r + 1) hm); omega

private lemma prime_k156 : (10 ^ 157 - (1 + 1 * 10 ^ 69)).Prime := by
  set M := 10 ^ 157 - (1 + 1 * 10 ^ 69)
  set F := 2 ^ 69 * 5 ^ 69 * (3 ^ 2 * 11 ^ 2 * 23 * 73 * 89 * 101 * 137)
  have hM2 : 2 ≤ M := by decide +kernel
  have hBsq : M < (F - 1) ^ 2 := by decide +kernel
  have hModd : M % 2 = 1 := by decide +kernel
  have hDM : Nat.gcd (27 * 27 - 4) M = 1 := by decide +kernel
  have hfuel : M + 1 < 2 ^ (4 * 157) := by
    have h1 := pow10_lt_pow2_four (m := 157) (by decide)
    have h2 : M + 1 ≤ 10 ^ 157 := by decide +kernel
    omega
  have hfull : (lucasPair M 27 (4 * 157) (M + 1)).1 = 2 := by decide +kernel
  have hs2 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 2)).1 + M - 2) M = 1 := by decide +kernel
  have hs5 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 5)).1 + M - 2) M = 1 := by decide +kernel
  have hs3 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 3)).1 + M - 2) M = 1 := by decide +kernel
  have hs11 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 11)).1 + M - 2) M = 1 := by decide +kernel
  have hs23 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 23)).1 + M - 2) M = 1 := by decide +kernel
  have hs73 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 73)).1 + M - 2) M = 1 := by decide +kernel
  have hs89 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 89)).1 + M - 2) M = 1 := by decide +kernel
  have hs101 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 101)).1 + M - 2) M = 1 := by decide +kernel
  have hs137 : Nat.gcd ((lucasPair M 27 (4 * 157) ((M + 1) / 137)).1 + M - 2) M = 1 := by decide +kernel
  have hd2 : 2 ^ 69 ∣ M + 1 := by decide +kernel
  have hd5 : 5 ^ 69 ∣ M + 1 := by decide +kernel
  have hd3 : 3 ^ 2 ∣ M + 1 := by decide +kernel
  have hd11 : 11 ^ 2 ∣ M + 1 := by decide +kernel
  have hd23 : 23 ^ 1 ∣ M + 1 := by decide +kernel
  have hd73 : 73 ^ 1 ∣ M + 1 := by decide +kernel
  have hd89 : 89 ^ 1 ∣ M + 1 := by decide +kernel
  have hd101 : 101 ^ 1 ∣ M + 1 := by decide +kernel
  have hd137 : 137 ^ 1 ∣ M + 1 := by decide +kernel
  apply prime_of_min_dvd hM2 hBsq
  intro r hr hrM
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by intro h2; subst h2; obtain ⟨t, ht⟩ := hrM; omega
  have hDne : ((27 * 27 - 4 : ℕ) : ZMod r) ≠ 0 := zmod_ne_zero_of_gcd_eq_one hrM hDM
  obtain ⟨x, hnorm, htr⟩ := exists_norm_one_trace (u := 27) (r := r) hr2 (by decide)
  have hFdvd : ∀ m : ℕ, x ^ m = 1 → F ∣ m := by
    intro m hm
    have d2 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      Nat.prime_two (by decide) hd2 hfuel hfull hs2 hnorm htr hm
    have d5 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 5) (by decide) hd5 hfuel hfull hs5 hnorm htr hm
    have d3 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 3) (by decide) hd3 hfuel hfull hs3 hnorm htr hm
    have d11 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 11) (by decide) hd11 hfuel hfull hs11 hnorm htr hm
    have d23 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 23) (by decide) hd23 hfuel hfull hs23 hnorm htr hm
    have d73 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 73) (by decide) hd73 hfuel hfull hs73 hnorm htr hm
    have d89 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 89) (by decide) hd89 hfuel hfull hs89 hnorm htr hm
    have d101 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 101) (by decide) hd101 hfuel hfull hs101 hnorm htr hm
    have d137 := lucas_prime_pow_dvd hrM hr2 hM2 (by decide +kernel) hDM
      (by decide : Nat.Prime 137) (by decide) hd137 hfuel hfull hs137 hnorm htr hm
    rw [pow_one] at d23 d73 d89 d101 d137
    have d25 : 2 ^ 69 * 5 ^ 69 ∣ m :=
      (Nat.Coprime.pow 69 69 (by decide : Nat.Coprime 2 5)).mul_dvd_of_dvd_of_dvd d2 d5
    have dsmall : 3 ^ 2 * 11 ^ 2 * 23 * 73 * 89 * 101 * 137 ∣ m := by
      have a1 : 3 ^ 2 * 11 ^ 2 ∣ m := (by decide : Nat.Coprime (3 ^ 2) (11 ^ 2)).mul_dvd_of_dvd_of_dvd d3 d11
      have a2 : 3 ^ 2 * 11 ^ 2 * 23 ∣ m := (by decide : Nat.Coprime (3 ^ 2 * 11 ^ 2) 23).mul_dvd_of_dvd_of_dvd a1 d23
      have a3 : 3 ^ 2 * 11 ^ 2 * 23 * 73 ∣ m := (by decide : Nat.Coprime (3 ^ 2 * 11 ^ 2 * 23) 73).mul_dvd_of_dvd_of_dvd a2 d73
      have a4 : 3 ^ 2 * 11 ^ 2 * 23 * 73 * 89 ∣ m := (by decide : Nat.Coprime (3 ^ 2 * 11 ^ 2 * 23 * 73) 89).mul_dvd_of_dvd_of_dvd a3 d89
      have a5 : 3 ^ 2 * 11 ^ 2 * 23 * 73 * 89 * 101 ∣ m := (by decide : Nat.Coprime (3 ^ 2 * 11 ^ 2 * 23 * 73 * 89) 101).mul_dvd_of_dvd_of_dvd a4 d101
      exact (by decide : Nat.Coprime (3 ^ 2 * 11 ^ 2 * 23 * 73 * 89 * 101) 137).mul_dvd_of_dvd_of_dvd a5 d137
    have hcop_all : Nat.Coprime (2 ^ 69 * 5 ^ 69) (3 ^ 2 * 11 ^ 2 * 23 * 73 * 89 * 101 * 137) := by
      decide +kernel
    exact hcop_all.mul_dvd_of_dvd_of_dvd d25 dsmall
  rcases Q.pow_order_of_norm_one hr2 hDne hnorm with hm | hm
  · have hpos : 0 < r - 1 := by have := hr.two_le; omega
    have hle := Nat.le_of_dvd hpos (hFdvd (r - 1) hm); omega
  · have hle := Nat.le_of_dvd (by omega) (hFdvd (r + 1) hm); omega

private def stdCerts : List (ℕ × ℕ × ℕ × ℕ) := [
  (4, 3, 1, 29), (5, 4, 1, 27), (6, 5, 1, 5), (7, 5, 1, 29), (8, 6, 1, 5), (9, 8, 7, 9),
  (10, 9, 1, 15), (11, 10, 4, 29), (12, 10, 2, 4), (13, 12, 4, 5), (14, 13, 8, 10), (15, 14, 7, 9),
  (16, 13, 8, 13), (17, 15, 5, 4), (18, 15, 1, 17), (19, 15, 4, 9), (20, 19, 1, 5), (21, 19, 7, 15),
  (22, 20, 4, 20), (23, 21, 2, 4), (24, 22, 7, 5), (25, 23, 5, 4), (26, 25, 1, 12), (28, 25, 5, 9),
  (29, 22, 5, 4), (30, 23, 8, 4), (31, 28, 5, 4), (32, 26, 8, 4), (33, 31, 2, 4), (34, 31, 5, 4),
  (35, 34, 1, 15), (36, 33, 1, 15), (37, 32, 1, 15), (38, 35, 7, 9), (39, 36, 4, 11), (40, 33, 8, 4),
  (41, 37, 8, 10), (42, 35, 1, 11), (43, 31, 8, 4), (44, 42, 2, 4), (45, 42, 5, 4), (46, 45, 8, 4),
  (47, 46, 8, 4), (48, 46, 7, 5), (49, 46, 1, 5), (50, 47, 7, 9), (51, 49, 4, 9), (52, 50, 1, 5),
  (53, 50, 8, 4), (54, 43, 1, 27), (55, 54, 7, 5), (56, 50, 8, 4), (57, 54, 7, 9), (58, 54, 7, 5),
  (59, 51, 8, 10), (60, 47, 4, 21), (61, 41, 4, 5), (62, 53, 5, 4), (63, 56, 1, 5), (64, 63, 4, 5),
  (65, 62, 1, 27), (66, 57, 8, 4), (67, 63, 2, 4), (68, 66, 2, 10), (69, 60, 1, 5), (70, 69, 4, 11),
  (71, 70, 1, 32), (72, 66, 1, 5), (73, 63, 4, 9), (74, 72, 8, 4), (75, 62, 8, 4), (76, 53, 7, 12),
  (77, 70, 5, 4), (78, 75, 8, 4), (79, 71, 4, 5), (80, 78, 2, 4), (81, 80, 7, 15), (82, 77, 1, 27),
  (83, 82, 1, 17), (84, 77, 7, 5), (85, 77, 4, 5), (86, 84, 8, 10), (87, 84, 5, 4), (88, 82, 5, 4),
  (89, 86, 4, 41), (90, 87, 1, 15), (91, 90, 2, 4), (92, 88, 4, 15), (93, 77, 1, 9), (94, 85, 4, 11),
  (95, 89, 2, 11), (96, 79, 7, 5), (97, 82, 5, 4), (98, 84, 2, 4), (99, 83, 4, 5), (100, 83, 8, 4),
  (101, 99, 2, 4), (102, 100, 5, 4), (103, 100, 5, 4), (104, 98, 8, 4), (105, 67, 4, 20), (106, 102, 5, 4),
  (107, 98, 2, 9), (108, 89, 7, 5), (109, 106, 8, 4), (110, 97, 8, 4), (111, 106, 4, 5), (112, 107, 7, 15),
  (113, 102, 1, 15), (114, 112, 5, 10), (115, 98, 2, 4), (117, 107, 8, 10), (118, 87, 1, 17), (119, 118, 8, 9),
  (120, 110, 7, 5), (121, 105, 1, 5), (122, 115, 7, 9), (123, 107, 5, 4), (124, 92, 8, 4), (125, 119, 4, 5),
  (126, 122, 2, 4), (127, 122, 7, 5), (128, 123, 1, 15), (129, 111, 5, 11), (130, 127, 8, 4), (131, 105, 4, 5),
  (132, 129, 8, 4), (133, 130, 1, 5), (134, 129, 7, 9), (135, 108, 4, 17), (136, 132, 8, 4), (137, 116, 1, 32),
  (138, 109, 7, 5), (139, 128, 2, 4), (140, 87, 4, 5), (141, 127, 4, 9), (142, 128, 5, 4), (143, 121, 1, 5),
  (144, 137, 1, 5), (145, 138, 5, 10), (146, 123, 1, 15), (147, 141, 2, 4), (148, 124, 7, 5), (149, 133, 5, 4),
  (150, 132, 4, 9), (151, 145, 2, 10), (152, 145, 7, 9), (153, 150, 5, 4), (154, 150, 5, 4), (155, 136, 1, 27),
  (157, 156, 4, 5), (158, 149, 4, 11), (159, 144, 5, 4), (160, 146, 1, 5), (161, 157, 8, 10), (162, 106, 8, 4),
  (163, 143, 4, 5), (164, 158, 1, 11), (165, 151, 2, 4), (166, 156, 7, 5), (167, 162, 8, 4), (168, 162, 8, 4),
  (169, 164, 5, 4), (170, 168, 7, 17), (171, 121, 7, 15), (172, 95, 7, 5), (173, 163, 1, 5), (174, 171, 8, 4),
  (175, 163, 1, 17), (176, 160, 5, 4), (177, 173, 4, 17), (178, 151, 8, 4), (179, 175, 2, 10), (180, 165, 8, 4),
  (181, 165, 4, 21), (182, 167, 5, 4), (183, 145, 7, 17), (184, 129, 7, 5), (185, 176, 2, 4), (186, 171, 1, 21),
  (187, 177, 1, 5), (188, 172, 7, 17), (189, 181, 5, 4), (190, 185, 7, 5), (191, 189, 8, 4), (192, 183, 7, 5),
  (193, 192, 5, 4), (194, 174, 2, 10), (195, 133, 7, 15), (196, 176, 1, 5), (197, 131, 4, 5), (198, 178, 5, 9),
  (199, 191, 7, 5), (200, 143, 4, 11), (201, 197, 8, 10), (202, 163, 7, 5), (203, 183, 5, 4), (204, 193, 8, 10),
  (205, 191, 1, 9), (206, 194, 4, 5), (207, 205, 4, 9), (208, 187, 7, 5), (209, 207, 2, 4), (210, 162, 4, 20),
  (211, 208, 4, 17), (212, 166, 5, 4), (213, 192, 4, 24), (214, 211, 4, 11), (215, 198, 2, 4), (216, 206, 2, 4),
  (217, 193, 8, 4), (218, 190, 7, 15), (219, 211, 4, 9), (220, 196, 2, 4), (221, 215, 2, 4), (222, 217, 1, 17),
  (223, 214, 8, 4), (224, 189, 5, 4), (225, 210, 1, 5), (226, 220, 7, 11), (227, 220, 4, 27), (228, 217, 1, 29),
  (229, 224, 5, 10), (230, 223, 8, 4), (231, 161, 4, 5), (232, 214, 4, 5), (233, 217, 4, 17), (234, 229, 4, 11),
  (235, 206, 1, 36), (236, 174, 1, 12), (237, 195, 7, 15), (238, 202, 5, 4), (239, 233, 4, 5), (240, 224, 7, 11),
  (241, 224, 8, 9), (242, 230, 8, 4), (243, 216, 1, 5), (244, 225, 8, 4), (245, 206, 4, 15), (246, 234, 1, 5),
  (247, 236, 5, 4), (248, 238, 7, 29), (249, 207, 2, 4), (250, 229, 7, 5), (251, 242, 2, 4), (252, 245, 1, 5),
  (253, 248, 7, 12), (254, 236, 2, 4), (255, 242, 8, 4), (256, 252, 8, 4), (257, 243, 5, 4), (258, 254, 2, 4),
  (259, 241, 7, 5), (260, 246, 8, 4), (261, 219, 5, 10), (262, 248, 4, 9), (263, 208, 5, 4), (264, 262, 5, 4),
  (265, 249, 7, 5), (266, 251, 5, 4), (267, 240, 5, 4), (268, 234, 2, 4), (269, 260, 5, 4), (270, 261, 7, 12),
  (271, 258, 4, 12), (272, 268, 1, 5), (273, 261, 7, 15), (274, 272, 4, 9), (275, 259, 1, 5), (276, 272, 2, 10),
  (277, 274, 8, 4), (278, 267, 5, 4), (279, 243, 2, 10), (280, 265, 7, 5), (281, 261, 5, 9), (282, 269, 4, 17),
  (283, 272, 5, 4), (284, 278, 1, 27), (285, 257, 5, 4), (286, 283, 4, 11), (287, 279, 2, 4), (288, 247, 7, 19),
  (289, 281, 4, 5), (290, 252, 2, 4), (291, 186, 4, 11), (292, 264, 1, 11), (293, 251, 2, 11), (294, 264, 1, 5),
  (295, 293, 4, 5), (296, 278, 5, 4), (297, 242, 1, 5), (298, 291, 1, 15), (299, 258, 5, 4)
]

private def stdAllOk : Bool :=
  stdCerts.all (fun c => stdCertOk c.1 c.2.1 c.2.2.1 c.2.2.2)

private lemma stdAllOk_true : stdAllOk = true := by decide +kernel

private def coveredStd (k : ℕ) : Bool :=
  stdCerts.any (fun c => c.1 == k)

private def allRangeCovered : Bool :=
  (List.range 296).all (fun i =>
    let k := i + 4
    k == 27 || k == 116 || k == 156 || coveredStd k)

private lemma allRangeCovered_true : allRangeCovered = true := by decide +kernel

private lemma exists_prime_for_k (k : ℕ) (hk2 : 2 ≤ k) (hk299 : k ≤ 299) :
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ (10 ^ (k + 1) - (1 + d * 10 ^ j)).Prime := by
  by_cases h2 : k = 2
  · subst h2
    exact ⟨0, 2, by decide, by decide, by decide,
      prime_of_noDivRange (B := 32) (fuel := 6) (by decide) (by decide) (by decide +kernel)⟩
  by_cases h3 : k = 3
  · subst h3
    exact ⟨1, 5, by decide, by decide, by decide,
      prime_of_noDivRange (B := 100) (fuel := 8) (by decide) (by decide) (by decide +kernel)⟩
  by_cases h27 : k = 27
  · subst h27; exact ⟨9, 2, by decide, by decide, by decide, prime_k27⟩
  by_cases h116 : k = 116
  · subst h116; exact ⟨33, 5, by decide, by decide, by decide, prime_k116⟩
  by_cases h156 : k = 156
  · subst h156; exact ⟨69, 1, by decide, by decide, by decide, prime_k156⟩
  have hmem_range : k - 4 ∈ List.range 296 := List.mem_range.mpr (by omega)
  have hcov_raw := (List.all_eq_true.mp allRangeCovered_true) (k - 4) hmem_range
  have hk_eq : k - 4 + 4 = k := by omega
  dsimp only at hcov_raw
  rw [hk_eq] at hcov_raw
  have hcov : coveredStd k = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hcov_raw
    rcases hcov_raw with ((h | h) | h) | h
    · exact absurd h h27
    · exact absurd h h116
    · exact absurd h h156
    · exact h
  obtain ⟨c, hc_mem, hc_eq⟩ := List.any_eq_true.mp hcov
  have hck : c.1 = k := beq_iff_eq.mp hc_eq
  have hok : stdCertOk c.1 c.2.1 c.2.2.1 c.2.2.2 = true :=
    (List.all_eq_true.mp stdAllOk_true) c hc_mem
  rw [hck] at hok
  exact ⟨c.2.1, c.2.2.1, stdCertOk_prime hok⟩

/-! ### Decimal digit structure of `10^(k+1) - (1 + d * 10^j)` and upper bound on `p` -/

private lemma ofDigits_append (l1 l2 : List ℕ) :
    Nat.ofDigits 10 (l1 ++ l2) = Nat.ofDigits 10 l1 + 10 ^ l1.length * Nat.ofDigits 10 l2 := by
  induction l1 with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    simp only [List.cons_append, Nat.ofDigits, List.length_cons, ih, pow_succ]
    ring

private lemma ofDigits_replicate_nine (m : ℕ) :
    Nat.ofDigits 10 (List.replicate m 9) = 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits, ih, pow_succ]
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    omega

private lemma digits_of_nine_prime {k j d : ℕ} (hjk : j < k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Nat.digits 10 (10 ^ (k + 1) - (1 + d * 10 ^ j)) =
      List.replicate j 9 ++ [9 - d] ++ List.replicate (k - j) 9 := by
  set L : List ℕ := List.replicate j 9 ++ [9 - d] ++ List.replicate (k - j) 9
  have hof : Nat.ofDigits 10 L = 10 ^ (k + 1) - (1 + d * 10 ^ j) := by
    simp only [L, List.append_assoc, ofDigits_append, List.length_replicate,
      ofDigits_replicate_nine, Nat.ofDigits, List.length_cons, List.length_nil]
    have h1 : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by omega)
    have h2 : 1 ≤ 10 ^ (k - j) := Nat.one_le_pow (k - j) 10 (by omega)
    have hpow : 10 ^ j * (10 * 10 ^ (k - j)) = 10 ^ (k + 1) := by
      rw [show 10 * 10 ^ (k - j) = 10 ^ (k - j + 1) by rw [pow_succ, mul_comm],
        ← pow_add, show j + (k - j + 1) = k + 1 by omega]
    have hsub : 10 ^ j * (9 - d + 10 * (10 ^ (k - j) - 1)) + (10 ^ j - 1) + (1 + d * 10 ^ j) =
        10 ^ (k + 1) := by
      have h9 : (9 - d) + d = 9 := by omega
      have hmul1 : 10 * (10 ^ (k - j) - 1) + 10 = 10 * 10 ^ (k - j) := by omega
      zify [h1, h2, (by omega : d ≤ 9)]
      have hpowZ : ((10 : ℤ) ^ j) * (10 * (10 : ℤ) ^ (k - j)) = (10 : ℤ) ^ (k + 1) := by
        exact_mod_cast hpow
      linarith
    have hsum : 10 ^ j - 1 + 10 ^ j * (9 - d + 10 * (10 ^ (k - j) - 1)) =
        10 ^ (k + 1) - (1 + d * 10 ^ j) := by omega
    simpa [mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using hsum
  rw [← hof]
  apply Nat.digits_ofDigits 10 (by decide) L
  · intro l hl
    simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton] at hl
    rcases hl with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) <;> omega
  · intro hne
    have hkj : 1 ≤ k - j := by omega
    have hlast : L.getLast hne = 9 := by
      have hrne : List.replicate (k - j) 9 ≠ [] := by
        intro heq
        have := congrArg List.length heq
        simp at this; omega
      simp only [L]
      rw [List.getLast_append_of_ne_nil _ hrne]
      have hmem : (List.replicate (k - j) 9).getLast hrne ∈ List.replicate (k - j) 9 :=
        List.getLast_mem hrne
      exact (List.mem_replicate.mp hmem).2
    rw [hlast]; decide

private lemma lt_nine_pow_of_last_ne_nine {n p : ℕ} (hn1 : 1 ≤ n)
    (hlen : (Nat.digits 10 p).length = n)
    (hlast : (Nat.digits 10 p).getLast? ≠ some 9) :
    p < 9 * 10 ^ (n - 1) := by
  set ds := Nat.digits 10 p
  have hne : ds ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  have hlast_eq : ds.getLast? = some (ds.getLast hne) := List.getLast?_eq_getLast_of_ne_nil hne
  have hlast_ne9 : ds.getLast hne ≠ 9 := by
    intro h9; apply hlast; rw [hlast_eq, h9]
  have hlast_lt10 : ds.getLast hne < 10 := Nat.digits_lt_base (by decide) (List.getLast_mem hne)
  have hlast_le8 : ds.getLast hne ≤ 8 := by omega
  have hsplit : ds = ds.dropLast ++ [ds.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdl_len : ds.dropLast.length = n - 1 := by simp [List.length_dropLast, hlen]
  have hp_eq : p = Nat.ofDigits 10 ds := (Nat.ofDigits_digits 10 p).symm
  have hof_split : Nat.ofDigits 10 ds =
      Nat.ofDigits 10 ds.dropLast + 10 ^ (n - 1) * ds.getLast hne := by
    conv_lhs => rw [hsplit]
    rw [ofDigits_append, hdl_len]
    simp [Nat.ofDigits]
  have hdl_lt : Nat.ofDigits 10 ds.dropLast < 10 ^ (n - 1) := by
    rw [← hdl_len]
    exact Nat.ofDigits_lt_base_pow_length (by decide) (fun x hx =>
      Nat.digits_lt_base (by decide) (List.dropLast_subset ds hx))
  have hmul : 10 ^ (n - 1) * ds.getLast hne ≤ 8 * 10 ^ (n - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ hlast_le8
  omega

end OeisA241206R2H1

theorem OMA.solution : OMA.R_oeis_a241206_R2_H1_R1.H1 := by
  intro n p hn300 hn1 hcand hcnt hlast
  rcases hcand with ⟨_, hlen, _⟩
  by_cases hn1eq : n = 1
  · subst hn1eq; omega
  by_cases hn2eq : n = 2
  · subst hn2eq
    have hp90 : p < 9 * 10 ^ (2 - 1) :=
      OeisA241206R2H1.lt_nine_pow_of_last_ne_nine (by decide) hlen hlast
    refine ⟨97, by omega, by decide, by decide, 9, by decide⟩
  have hk2 : 2 ≤ n - 1 := by omega
  have hk299 : n - 1 ≤ 299 := by omega
  obtain ⟨j, d, hjk, hd1, hd8, hprime⟩ := OeisA241206R2H1.exists_prime_for_k (n - 1) hk2 hk299
  have hnk : n - 1 + 1 = n := by omega
  set q := 10 ^ n - (1 + d * 10 ^ j)
  have hq_prime : q.Prime := by simpa [q, hnk] using hprime
  have hq_digits : Nat.digits 10 q =
      List.replicate j 9 ++ [9 - d] ++ List.replicate (n - 1 - j) 9 := by
    simpa [q, hnk] using OeisA241206R2H1.digits_of_nine_prime hjk hd1 hd8
  have hq_len : (Nat.digits 10 q).length = n := by
    rw [hq_digits]; simp; omega
  have hq_cnt : n - 1 ≤ (Nat.digits 10 q).count 9 := by
    rw [hq_digits]
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    omega
  have hp_lt : p < 9 * 10 ^ (n - 1) :=
    OeisA241206R2H1.lt_nine_pow_of_last_ne_nine hn1 hlen hlast
  have hq_gt : 9 * 10 ^ (n - 1) ≤ q := by
    have hj_le : 10 ^ j ≤ 10 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_n1 : 10 ^ (n - 1) = 10 * 10 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hpow_n : 10 ^ n = 10 * 10 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hpos : 1 ≤ 10 ^ (n - 2) := Nat.one_le_pow _ 10 (by omega)
    have hdj : 1 + d * 10 ^ j ≤ 10 ^ (n - 1) := by nlinarith
    omega
  exact ⟨q, by omega, hq_prime, hq_len, 9, hq_cnt⟩
