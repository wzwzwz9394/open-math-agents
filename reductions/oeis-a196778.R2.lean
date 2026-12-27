import OMAStatements.S_oeis_a196778

-- Credit: @teamwong111
-- A196778. The single-row quadratic certificate in desk note #1673087
-- motivated looking for a trace criterion uniform in the signs.
-- Here the sparse base-4 expansion extends the cutoff from 2k > n to 3k > n.

namespace OMA.R_oeis_a196778_R2

-- The iteration squares an element of norm one while retaining just its trace.
private theorem trace_iter {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (x : R) (z w : K) (hs : z + w = f x) (hp : z * w = 1)
    (m : ℕ) :
    f ((fun y : R => y ^ 2 - 2)^[m] x) = z ^ (2 ^ m) + w ^ (2 ^ m) := by
  induction m with
  | zero => simpa using hs.symm
  | succ m ih =>
    have hzw : z ^ (2 ^ m) * w ^ (2 ^ m) = 1 := by rw [← mul_pow, hp, one_pow]
    rw [Function.iterate_succ_apply']
    rw [map_sub, map_pow, map_ofNat, ih, pow_succ 2, pow_mul, pow_mul]
    linear_combination 2 * hzw

private theorem trace_dvd {k p q : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : 2 < q)
    (hd : q ∣ p) (x : ZMod p)
    (hx : (fun y : ZMod p => y ^ 2 - 2)^[2 * k - 2] x = 0) :
    4 ^ k ∣ q - 1 ∨ 4 ^ k ∣ q + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨ho⟩
  let K := AlgebraicClosure (ZMod q)
  let f := (algebraMap (ZMod q) K).comp (ZMod.castHom hd (ZMod q))
  have htwo : (2 : K) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff K q 2]
    exact fun h => ho.not_ge (Nat.le_of_dvd Nat.zero_lt_two h)
  obtain ⟨d, hd2⟩ := IsAlgClosed.exists_pow_nat_eq ((f x) ^ 2 - 4) Nat.zero_lt_two
  let z := (f x + d) / 2
  let w := (f x - d) / 2
  have hs : z + w = f x := by
    unfold z w
    rw [← add_div, div_eq_iff htwo]
    ring
  have hp : z * w = 1 := by
    unfold z w
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero htwo htwo)]
    linear_combination -hd2
  have ht := trace_iter f x z w hs hp (2 * k - 2)
  rw [hx, map_zero] at ht
  have hm : z ^ (2 ^ (2 * k - 2 + 1)) = -1 := by
    rw [pow_succ 2, pow_mul]
    have hzw : z ^ (2 ^ (2 * k - 2)) * w ^ (2 ^ (2 * k - 2)) = 1 := by
      rw [← mul_pow, hp, one_pow]
    linear_combination -hzw - z ^ (2 ^ (2 * k - 2)) * ht
  have horder : orderOf z = 4 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * k = 2 * k - 2 + 1 + 1 by omega]
    apply orderOf_eq_prime_pow
    · rw [hm]
      exact CharP.neg_one_ne_one K q
    · rw [pow_succ 2, pow_mul, hm, neg_one_sq]
  have hsum : z ^ q + w ^ q = z + w := by
    rw [← add_pow_char, hs]
    unfold f
    rw [RingHom.comp_apply, ← map_pow, ZMod.pow_card]
  have hprod : z ^ q * w ^ q = 1 := by rw [← mul_pow, hp, one_pow]
  have hroot : (z ^ q - z) * (z ^ q - w) = 0 := by
    linear_combination z ^ q * hsum - hprod + hp
  rw [← horder]
  rcases mul_eq_zero.mp hroot with hz | hw
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hp)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq.one_le, sub_eq_zero.mp hz]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, sub_eq_zero.mp hw, mul_comm, hp]

-- Two positive coefficients multiplying to a square cannot differ by one.
private theorem no_unit_gap {a b z : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hz : 1 ≤ z)
    (hab : a * b = z ^ 2) (h : (a - b) ^ 2 = 1) : False := by
  have he : (a + b) ^ 2 = (2 * z) ^ 2 + 1 := by linear_combination h + 4 * hab
  by_cases hle : a + b ≤ 2 * z
  · nlinarith
  · have hge : 2 * z + 1 ≤ a + b := by omega
    nlinarith

private theorem digit_bound {B a u : ℤ} (hB : 4 ≤ B) (hu : u = 1 ∨ u = -1)
    (hlo : 2 ≤ a * B + u) (hhi : 3 * (a * B + u) < B ^ 2) :
    1 ≤ a ∧ 3 * a ≤ B := by
  constructor
  · by_contra! h
    have : a ≤ 0 := by omega
    have := mul_nonpos_of_nonpos_of_nonneg this (show 0 ≤ B by omega)
    omega
  · by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show B + 1 ≤ 3 * a by omega) (show 0 ≤ B by omega)
    have : -1 ≤ u := by omega
    nlinarith

-- In base B, comparing the linear coefficients modulo B leaves no carry.
private theorem no_short_digits {B a b u v s z : ℤ} (hB : 4 ≤ B)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1)
    (hz : 1 ≤ z) (ha : 1 ≤ a) (ha' : 3*a ≤ B) (hb : 1 ≤ b) (hb' : 3*b ≤ B)
    (he : (a * B + u) * (b * B + v) = B ^ 2 * z ^ 2 + s * B + u * v) : False := by
  have hd : a * v + b * u - s = B * (z ^ 2 - a * b) := by
    apply mul_left_cancel₀ (show B ≠ 0 by omega)
    linear_combination he
  have hm : (a * v + b * u - s).natAbs < B.natAbs := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [mul_one, mul_neg] <;> omega
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.intro _ hd.symm) hm
  have hab : a * b = z ^ 2 := by
    have heq := (mul_eq_zero.mp (hd.symm.trans h0)).resolve_left (by omega)
    exact (sub_eq_zero.mp heq).symm
  apply no_unit_gap ha hb hz hab
  have : a - b = 1 ∨ a - b = -1 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [mul_one, mul_neg] at h0 <;> omega
  rcases this with h | h <;> rw [h] <;> norm_num

-- If the cofactor is less than B²/3, both factors have short leading digits.
private theorem cofactor_bound {n k : ℕ} {q r s t : ℤ}
    (hk : 0 < k) (hkn : k < n) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hq : 2 ≤ q) (hqr : q ≤ r)
    (hprod : q*r = 4^n + s*4^k + t)
    (hform : ∃ a u : ℤ, (u = 1 ∨ u = -1) ∧ q = a * 4^k + u) :
    4^k - 1 ≤ q ∧ (4^k)^2 ≤ 3*r := by
  obtain ⟨a, u, hu, hqu⟩ := hform
  let B : ℤ := 4^k
  have hB : 4 ≤ B := by
    exact le_trans (by norm_num : (4 : ℤ) ≤ 4^1) (pow_le_pow_right₀ (by norm_num) hk)
  have hlow : B - 1 ≤ q := by
    have ha : 1 ≤ a := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ B by omega)
      change q = a * B + u at hqu
      omega
    have := mul_le_mul_of_nonneg_right ha (show 0 ≤ B by omega)
    change q = a * B + u at hqu
    linarith [show -1 ≤ u by omega]
  refine ⟨hlow, ?_⟩
  change B^2 ≤ 3*r
  by_contra! hhi
  by_cases hnk : 2*k ≤ n
  · let z : ℤ := 2^(n-2*k)
    have hz : 1 ≤ z := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
    have hn : (4:ℤ)^n = B^2*z^2 := by
      unfold B z
      rw [← pow_mul, mul_comm k 2, ← pow_mul, mul_comm (n-2*k) 2, pow_mul 2 2,
        show (2:ℤ)^2 = 4 by norm_num, ← pow_add, Nat.add_sub_of_le hnk]
    rw [hn] at hprod
    change q*r = B^2*z^2 + s*B + t at hprod
    change q = a*B + u at hqu
    let v := u*t
    have hv : v = 1 ∨ v = -1 := by
      unfold v
      rcases hu with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
    have huv : u*v = t := by
      unfold v
      rcases hu with rfl | rfl <;> ring
    let b := u * (B * z^2 + s - a*r)
    have hr : r = b*B + v := by
      rw [hqu] at hprod
      unfold b v
      rcases hu with rfl | rfl
      · linear_combination hprod
      · linear_combination -hprod
    have ⟨ha, ha'⟩ := digit_bound (a := a) hB hu (by rw [← hqu]; omega) (by rw [← hqu]; omega)
    have ⟨hb, hb'⟩ := digit_bound (a := b) hB hv (by rw [← hr]; omega) (by rw [← hr]; omega)
    apply no_short_digits hB hu hv hs hz ha ha' hb hb'
    rw [← hqu, ← hr, huv, hprod]
  · have hB' : 16 ≤ B := by
      calc
        (16 : ℤ) = 4^2 := by norm_num
        _ ≤ B := pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ k)
    have hn : 4 * (4:ℤ)^n ≤ B^2 := by
      unfold B
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hs' := mul_le_mul_of_nonneg_right (show s ≤ 1 by omega) (show 0 ≤ B by omega)
    have hlo := mul_le_mul hlow (hlow.trans hqr) (show 0 ≤ B-1 by omega) (by omega)
    change q*r = 4^n + s*B + t at hprod
    nlinarith [show t ≤ 1 by omega]

-- A composite passing the trace test has a divisor q in a short, sparse list.
-- In particular no such composite exists for n < 3k and n ≥ 3.
private theorem small_factor {n k p : ℕ} {s t : ℤ} (hn : 3 ≤ n) (hk : 0 < k)
    (hkn : k < n) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (he : (p : ℤ) = 4^n + s*4^k + t) (hp : 2 < p)
    (hodd : Odd p)
    (x : ZMod p) (hx : (fun y : ZMod p => y^2 - 2)^[2*k-2] x = 0)
    (hc : ¬p.Prime) :
    3*k ≤ n ∧ ∃ q : ℕ, 2 ≤ q ∧ q^2 ≤ p ∧ q ∣ p ∧
      (4^k ∣ q-1 ∨ 4^k ∣ q+1) ∧ q * (4^k)^2 ≤ 3*p := by
  let q := p.minFac
  let r := p / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ p := Nat.minFac_dvd p
  have hprod : q*r = p := Nat.mul_div_cancel' hd
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hc
  have ho : 2 < q := by
    have h2 := hq.two_le
    by_contra! hh
    have hd2 : 2 ∣ p := by rwa [← show q = 2 by omega]
    obtain ⟨m, hm⟩ := hd2
    obtain ⟨l, hl⟩ := hodd
    omega
  have hu := trace_dvd hk hq ho hd x hx
  have hform : ∃ a u : ℤ, (u = 1 ∨ u = -1) ∧ (q : ℤ) = a * 4^k + u := by
    rcases hu with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨a, 1, Or.inl rfl, ?_⟩
      have e : q = a * 4^k + 1 := by rw [mul_comm]; omega
      exact_mod_cast e
    · refine ⟨a, -1, Or.inr rfl, ?_⟩
      have e : (q : ℤ) + 1 = (4:ℤ)^k * a := by exact_mod_cast ha
      linarith
  have hprod' : (q:ℤ)*r = (p:ℤ) := by exact_mod_cast hprod
  obtain ⟨hlo, hhi⟩ := cofactor_bound hk hkn hs ht (by omega) (by exact_mod_cast hqr)
    (hprod'.trans he) hform
  have hbound : (q:ℤ) * ((4:ℤ)^k)^2 ≤ 3 * p := by
    nlinarith [mul_le_mul_of_nonneg_left hhi (show 0 ≤ (q:ℤ) by omega)]
  refine ⟨?_, q, hq.two_le, Nat.minFac_sq_le_self (by omega) hc, hd, hu, by exact_mod_cast hbound⟩
  by_contra! hnk
  let B : ℤ := 4^k
  have hB : 16 ≤ B :=
    le_trans (by norm_num : (16:ℤ) ≤ 4^2) (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ k))
  have hcub : 4*(4:ℤ)^n ≤ B^3 := by
    unfold B
    rw [← pow_succ', ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs' := mul_le_mul_of_nonneg_right (show s ≤ 1 by omega) (show 0 ≤ B by omega)
  change (p : ℤ) = 4^n + s*B + t at he
  change B-1 ≤ (q:ℤ) at hlo
  change (q : ℤ) * B^2 ≤ 3*p at hbound
  have hcube := mul_le_mul_of_nonneg_right hB (sq_nonneg B)
  have hql := mul_le_mul_of_nonneg_right hlo (sq_nonneg B)
  nlinarith [show t ≤ 1 by omega]

/-- If p is an odd prime in either allowed residue class, a zero of the trace
iteration exists. A root of z^(2^(2*k-1)) = -1 suffices. -/
private theorem trace_converse {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (ho : 2 < p)
    (hd : 4 ^ k ∣ p - 1 ∨ 4 ^ k ∣ p + 1) :
    ∃ x : ZMod p, (fun y : ZMod p => y ^ 2 - 2)^[2 * k - 2] x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let m := 2 * k - 2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < 2 ^ m * 2 by positivity)
  have hzero : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : 2 ^ m * 2 ≠ 0)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  have hpow : z ^ (4 ^ k) = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * k = m + 1 + 1 by unfold m; omega,
      pow_succ 2, pow_succ 2, pow_mul z, hz, neg_one_sq]
  have hdiv (a : ℕ) (ha : 4 ^ k ∣ a) : z ^ a = 1 := by
    obtain ⟨b, rfl⟩ := ha
    rw [pow_mul, hpow, one_pow]
  have ht : z + z⁻¹ ∈ (⊥ : Subfield K) := by
    rw [Subfield.mem_bot_iff_pow_eq_self K p, add_pow_char, inv_pow]
    rcases hd with hd | hd
    · have he : z ^ p = z := by
        calc
          z ^ p = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
          _ = z := by rw [hdiv _ hd, one_mul]
      rw [he]
    · have he : z ^ p = z⁻¹ := by
        apply mul_right_cancel₀ hzero
        rw [← pow_succ, inv_mul_cancel₀ hzero, hdiv _ hd]
      rw [he, inv_inv, add_comm]
  rw [← ZMod.fieldRange_castHom_eq_bot p] at ht
  let f := ZMod.castHom (m := p) dvd_rfl K
  obtain ⟨x, hx⟩ : ∃ x : ZMod p, f x = z + z⁻¹ := ht
  refine ⟨x, f.injective ?_⟩
  rw [map_zero, trace_iter f x z z⁻¹ hx.symm (mul_inv_cancel₀ hzero), inv_pow]
  change z ^ (2 ^ m) + (z ^ (2 ^ m))⁻¹ = 0
  apply mul_right_cancel₀ (pow_ne_zero (2 ^ m) hzero)
  rw [add_mul, inv_mul_cancel₀ (pow_ne_zero _ hzero), ← sq, ← pow_mul, hz, neg_add_cancel, zero_mul]

/-- Exact test for the upper part of a row. The implication from right to
left is the cubic cutoff. The other direction shows that this loses no prime. -/
theorem prime_iff_trace {n k p : ℕ} {s t : ℤ} (hn : 3 ≤ n) (hk : 0 < k)
    (hkn : k < n) (hcub : n < 3*k) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (he : (p : ℤ) = 4^n + s*4^k + t) (hp : 2 < p) (ho : Odd p) :
    p.Prime ↔ ∃ x : ZMod p, (fun y : ZMod p => y^2 - 2)^[2*k-2] x = 0 := by
  constructor
  · intro h
    apply trace_converse hk h hp
    have hd : (4:ℤ)^k ∣ (p:ℤ) - t := by
      rw [he, add_sub_cancel_right]
      exact dvd_add (pow_dvd_pow _ hkn.le) (dvd_mul_left _ _)
    rcases ht with rfl | rfl
    · left
      have : ((4^k : ℕ) : ℤ) ∣ ((p-1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]
        push_cast
        exact hd
      exact_mod_cast this
    · right
      rw [sub_neg_eq_add] at hd
      exact_mod_cast hd
  · rintro ⟨x, hx⟩
    by_contra h
    exact hcub.not_ge (small_factor hn hk hkn hs ht he hp ho x hx h).1

/-- Find a trace zero in each row. Below the cubic cutoff require a base-two
Fermat test as well, because the trace test alone is vacuous for k = 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k p : ℕ,
    0 < k ∧ k < n ∧ 2 < p ∧ Odd p ∧
    (∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      (p : ℤ) = 4^n + s*4^k + t) ∧
    (∃ x : ZMod p, (fun y : ZMod p => y^2 - 2)^[2*k-2] x = 0) ∧
    (3*k ≤ n → (2 : ZMod p)^(p-1) = 1)

/-- Only rows with survivors confined to low indices need the extra sieve.
In such a row, one survivor must avoid the indicated divisors in the two residue classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let pass := fun k p : ℕ =>
      0 < k ∧ k < n ∧ 2 < p ∧ Odd p ∧
      (∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (p : ℤ) = 4^n + s*4^k + t) ∧
      (∃ x : ZMod p, (fun y : ZMod p => y^2 - 2)^[2*k-2] x = 0) ∧
      (3*k ≤ n → (2 : ZMod p)^(p-1) = 1)
    (∃ k p, pass k p) → (∀ k p, pass k p → 3*k ≤ n) →
      ∃ k p, pass k p ∧ ∀ q : ℕ, 2 ≤ q → q^2 ≤ p →
        (4^k ∣ q-1 ∨ 4^k ∣ q+1) → q * (4^k)^2 ≤ 3*p → ¬q ∣ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196778.main := by
  intro h1 h2 n hn
  by_cases hn' : 3 ≤ n
  · by_contra hnone
    specialize h2 n hn' (h1 n hn')
    obtain ⟨k, p, ⟨hk, hkn, hp, ho, ⟨s, t, hs, ht, he⟩, ⟨x, hx⟩, _⟩, sieve⟩ :=
      h2 (by
        rintro k p ⟨hk, hkn, hp, ho, ⟨s, t, hs, ht, he⟩, hx, _⟩
        by_contra! hhigh
        have hprime := (prime_iff_trace hn' hk hkn hhigh hs ht he hp ho).mpr hx
        exact hnone ⟨k, hkn, s, t, hs, ht, p, hprime, he⟩)
    obtain ⟨_, q, hq, hsq, hd, hu, hbound⟩ :=
      small_factor hn' hk hkn hs ht he hp ho x hx
        (fun h => hnone ⟨k, hkn, s, t, hs, ht, p, h, he⟩)
    exact sieve q hq hsq hu hbound hd
  · have : n ≤ 2 := by omega
    interval_cases n
    · exact ⟨0, by decide, -1, -1, Or.inr rfl, Or.inr rfl, 2, Nat.prime_two, by norm_num⟩
    · exact ⟨1, by decide, -1, -1, Or.inr rfl, Or.inr rfl, 11, by norm_num, by norm_num⟩

end OMA.R_oeis_a196778_R2
