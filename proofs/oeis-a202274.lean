import OMAStatements.S_oeis_a202274

/-!
# A202274. Odd prime powers whose divisor sum is a binary repunit

Put n = e + 1. We have (p − 1) 2^m = p^n + p − 2 and n = 2d + 1 with d odd.
The case d = 1 follows from the Ramanujan–Nagell theorem proved below.
Assume d ≥ 3 and write k = ⌊d/3⌋, r = d + 2k, L = r + k.

We approximate f(X) = sqrt((1 − aX)/(1 − X)) by P/Q of degrees at most r and
2k. The coefficient identity in `coeff_den_mul` gives order L + 1. A power of
two clears the denominators. After rescaling, the coefficient of X^r in P
is odd and the lower coefficients are even. This prevents vanishing in both
applications, the first with X = p, the second with X = 1/p.

* For odd m, one of ±2^((m−1)/2) agrees with f(p) modulo p^(L+1), for a = 1/2.
  The scaled integer difference is too small to be a nonzero multiple of this
  modulus if p ≥ 2^19.
* For even m, 2^(m/2) / p^d is close to f(1/p), for a = 0. A convergent series
  estimate now makes the corresponding odd integer smaller than 1 in absolute
  value if p ≥ 2^19.
* For smaller p, lifting the repunit equation modulo 2^16 determines n modulo
  2^16. This suffices to test the displayed equation modulo 2^32 − 1 via the
  five Fermat primes. Kernel-checked finite tests finish the proof.
-/

/- This section adapts @jleguina's solution of oeis-a202274.R1.H1.
Source (Apache License 2.0)
https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/oeis-a202274.R1.H1.lean
The standalone conclusion is restated explicitly and renamed, with the reductions import removed. -/

/-!
# Step oeis-a202274.R1.H1: the Ramanujan-Nagell case

If `p` is an odd prime and `σ(p^2) = 2^m - 1`, then `p = 5`. Since `σ(p^2) = p^2 + p + 1`, the
hypothesis says `(2p+1)^2 + 7 = 2^(m+2)`. We prove the Ramanujan-Nagell theorem (Nagell 1948):
the only solutions of `x^2 + 7 = 2^n` in natural numbers have `x ∈ {1, 3, 5, 11, 181}`. With
`2p + 1 ≥ 7` this leaves `p ∈ {5, 90}`, and `90` is not prime.

Proof of Ramanujan-Nagell (classical, organized to use only integer arithmetic):
* `n` even: `(2^(n/2) - x)(2^(n/2) + x) = 7`, so `x = 3`.
* `n = k + 2` odd: write `ω = (1 + √-7)/2`, so `ω^2 = ω - 2`, and `ω^j = A j + B j ω`. The norm
  of `u + vω` is `u^2 + uv + 2v^2`. A descent on the norm (`descent`) shows that every primitive
  element of norm `2^j` is `±ω^j` or `±conj(ω)^j`. The element `(x-1)/2 + ω` has norm `2^k`, so
  `B k = ±1`. Modulo 4 the sequence `B` alternates (`B_mod`), so `B k = -1` for odd `k ≥ 3`.
* With `S k = ∑_{j odd} C(k,j) (-7)^((j-1)/2)` one has `2 S k = 2^k B k` (`ST`). If
  `B k = B k0 = -1` with `k ≡ k0 (mod 3)` and `k0 < k`, then `2 (S k - S k0) = -2^k0 (8^s - 1)` is
  divisible by `7^(v+1)` (`v` the 7-adic valuation of `k - k0`), while `S k - S k0 ≡ k - k0`
  modulo `7^(v+1)` because `7^v` divides `j! (C(k,j) - C(k0,j))` and `v_7((2i+1)!) ≤ i - 1`
  (`no_two`). Since `B 3 = B 5 = B 13 = -1` and `3, 5, 13` fill the classes modulo 3, every
  solution of `B k = -1` is `3`, `5` or `13`, so `n ∈ {5, 7, 15}`.
-/

namespace OMArn202274H1

open Finset

/-- `ω ^ j = (AB j).1 + (AB j).2 * ω` for `ω = (1 + √-7)/2`, which satisfies `ω ^ 2 = ω - 2`. -/
def AB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (-2 * (AB j).2, (AB j).1 + (AB j).2)

/-- The rational coordinate of `ω ^ j`. -/
def A (j : ℕ) : ℤ := (AB j).1

/-- The `ω`-coordinate of `ω ^ j`. -/
def B (j : ℕ) : ℤ := (AB j).2

theorem A_zero : A 0 = 1 := rfl

theorem B_zero : B 0 = 0 := rfl

theorem A_succ (j : ℕ) : A (j + 1) = -2 * B j := rfl

theorem B_succ (j : ℕ) : B (j + 1) = A j + B j := rfl

theorem B_two_step (j : ℕ) : B (j + 2) = -2 * B j + B (j + 1) := by
  rw [show j + 2 = (j + 1) + 1 by ring, B_succ, A_succ]

/-- Descent: a primitive element `x + yω` of norm `2^j` is `±ω^j` or `±conj(ω)^j`, where
`conj(ω)^j = (A j + B j) - B j ω`. -/
theorem descent (j : ℕ) : ∀ x y : ℤ, x ^ 2 + x * y + 2 * y ^ 2 = 2 ^ j → (x % 2 = 1 ∨ y % 2 = 1) →
    (x = A j ∧ y = B j) ∨ (x = -A j ∧ y = -B j) ∨ (x = A j + B j ∧ y = -B j) ∨
      (x = -(A j + B j) ∧ y = B j) := by
  induction j with
  | zero =>
    intro x y h _
    have hy1 : y < 1 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy2 : -1 < y := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy : y = 0 := by omega
    subst hy
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left
      rw [A_zero, B_zero]
      constructor <;> omega
    · right; left
      rw [A_zero, B_zero]
      constructor <;> omega
  | succ j ih =>
    intro x y h hodd
    have h' : x ^ 2 + x * y + 2 * y ^ 2 = 2 * 2 ^ j := by rw [h]; ring
    have hev : Even (x * (x + y)) := ⟨2 ^ j - y ^ 2, by linear_combination h'⟩
    rcases Int.even_mul.mp hev with ⟨c, hc⟩ | ⟨d, hd⟩
    · -- `x = 2c`, so `x + yω = ω (u + vω)` with `u = y + c`, `v = -c`
      have hN : (y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2 = 2 ^ j := by
        have h2 : 2 * ((y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2) = 2 * 2 ^ j := by
          rw [← h', hc]; ring
        linarith
      have hodd' : (y + c) % 2 = 1 ∨ (-c) % 2 = 1 := by omega
      rcases ih (y + c) (-c) hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · cases j with
        | zero =>
          left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
    · -- `x + y = 2d`, so `x + yω = conj(ω) (u + vω)` with `u = -y`, `v = d`
      have hN : (-y) ^ 2 + (-y) * d + 2 * d ^ 2 = 2 ^ j := by
        have h2 : 2 * ((-y) ^ 2 + (-y) * d + 2 * d ^ 2) = 2 * 2 ^ j := by
          rw [← h']
          have hx : x = d + d - y := by linarith
          rw [hx]; ring
        linarith
      have hodd' : (-y) % 2 = 1 ∨ d % 2 = 1 := by omega
      rcases ih (-y) d hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases j with
        | zero =>
          right; right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; right; right
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · right; right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; right; right
        rw [A_succ, B_succ]
        constructor <;> omega

/-- Modulo 4, `B` alternates between `1` (even index) and `3` (odd index) from index 2 on. -/
theorem B_mod (i : ℕ) : B (2 * i + 2) % 4 = 1 ∧ B (2 * i + 2 + 1) % 4 = 3 := by
  induction i with
  | zero => exact ⟨by decide, by decide⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : B (2 * (i + 1) + 2) = -2 * B (2 * i + 2) + B (2 * i + 2 + 1) := by
      rw [show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by ring]
      exact B_two_step _
    have e2 : B (2 * (i + 1) + 2 + 1) = -2 * B (2 * i + 2 + 1) + B (2 * (i + 1) + 2) := by
      rw [show 2 * (i + 1) + 2 + 1 = 2 * i + 2 + 1 + 2 by ring, B_two_step,
        show 2 * i + 2 + 1 + 1 = 2 * (i + 1) + 2 by ring]
    rw [e2, e1]
    constructor <;> omega

/-- The odd-index part of the binomial expansion of `(1 + √-7)^k`. -/
def fS (j : ℕ) : ℤ := if j % 2 = 1 then (-7) ^ (j / 2) else 0

/-- The even-index part of the binomial expansion of `(1 + √-7)^k`. -/
def fT (j : ℕ) : ℤ := if j % 2 = 0 then (-7) ^ (j / 2) else 0

/-- `(1 + √-7)^k = T k + S k √-7`. -/
def S (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * fS j

/-- `(1 + √-7)^k = T k + S k √-7`. -/
def T (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * fT j

theorem fS_succ (j : ℕ) : fS (j + 1) = fT j := by
  unfold fS fT
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega,
      show 2 * i / 2 = i by omega]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem fT_succ (j : ℕ) : fT (j + 1) = -7 * fS j := by
  unfold fS fT
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1 + 1) / 2 = i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega, pow_succ]
    ring

/-- Pascal's rule for weighted binomial sums. -/
theorem pascal (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range (k + 1 + 1), ((k + 1).choose j : ℤ) * f j =
      ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f j +
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f (j + 1) := by
  rw [sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  have hlast : ((k.choose (k + 1) : ℕ) : ℤ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have e := sum_range_succ' (fun j => (k.choose j : ℤ) * f j) (k + 1)
  have e2 := sum_range_succ (fun j => (k.choose j : ℤ) * f j) (k + 1)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at e
  simp only [hlast, zero_mul, add_zero] at e2
  linarith

theorem S_succ (k : ℕ) : S (k + 1) = S k + T k := by
  unfold S T
  rw [pascal]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fS_succ])

theorem T_succ (k : ℕ) : T (k + 1) = T k - 7 * S k := by
  unfold S T
  rw [pascal, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fT_succ]; ring)

/-- `(1 + √-7)^k = 2^k ω^k`, read in coordinates. -/
theorem ST (k : ℕ) : T k - S k = 2 ^ k * A k ∧ 2 * S k = 2 ^ k * B k := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [S_succ, T_succ, A_succ, B_succ, pow_succ]
    constructor
    · linear_combination (-4 : ℤ) * h2
    · linear_combination 2 * h1 + 2 * h2

/-- `k - k0` divides `j! (C(k,j) - C(k0,j))`: both are values of one integer polynomial. -/
theorem choose_diff (k k0 j : ℕ) :
    ((k : ℤ) - (k0 : ℤ)) ∣ (j.factorial : ℤ) * ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
  have h := Polynomial.sub_dvd_eval_sub (k : ℤ) (k0 : ℤ) (descPochhammer ℤ j)
  rw [descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  rwa [mul_sub]

/-- If `7^v` divides `(2i+1)! E` with `i ≥ 1`, then `7^(v+1)` divides `(-7)^i E`, because
`v_7((2i+1)!) ≤ i - 1`. -/
theorem seven_gain (v i : ℕ) (E : ℤ) (hi : 1 ≤ i)
    (h : (7 : ℤ) ^ v ∣ ((2 * i + 1).factorial : ℤ) * E) : (7 : ℤ) ^ (v + 1) ∣ (-7) ^ i * E := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  by_cases hE : E = 0
  · simp [hE]
  have hF : ((2 * i + 1).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' := (padicValInt_dvd_iff (p := 7) v (((2 * i + 1).factorial : ℤ) * E)).mp
    (by exact_mod_cast h)
  rcases h' with h0 | hle
  · exact absurd h0 (mul_ne_zero hF hE)
  rw [padicValInt.mul hF hE, padicValInt.of_nat] at hle
  have hfac : 6 * padicValNat 7 (2 * i + 1).factorial ≤ 2 * i + 1 := by
    have := sub_one_mul_padicValNat_factorial (p := 7) (2 * i + 1)
    omega
  have hne : ((-7 : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h7i : padicValInt 7 ((-7 : ℤ) ^ i) = i := by
    rw [padicValInt, Int.natAbs_pow]
    simp
  have goal := (padicValInt_dvd_iff (p := 7) (v + 1) ((-7 : ℤ) ^ i * E)).mpr
    (Or.inr (by rw [padicValInt.mul hne hE, h7i]; omega))
  exact_mod_cast goal

/-- `7^(v+1)` divides `8^(7^v) - 1`. -/
theorem eight_pow (v : ℕ) : (7 : ℤ) ^ (v + 1) ∣ 8 ^ (7 ^ v) - 1 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    obtain ⟨q, hq⟩ := ih
    have hy0 : (8 : ℤ) ^ (7 ^ v) = 1 + 7 ^ (v + 1) * q := by linarith
    have hy : (8 : ℤ) ^ (7 ^ (v + 1)) = ((8 : ℤ) ^ (7 ^ v)) ^ 7 := by
      rw [← pow_mul, ← pow_succ]
    rw [hy, hy0]
    exact ⟨q * (1 + 3 * (7 ^ (v + 1) * q) + 5 * (7 ^ (v + 1) * q) ^ 2 + 5 * (7 ^ (v + 1) * q) ^ 3 +
      3 * (7 ^ (v + 1) * q) ^ 4 + (7 ^ (v + 1) * q) ^ 5 + 7 ^ (6 * v + 5) * q ^ 6), by ring⟩

/-- Two solutions of `B k = -1` in one residue class modulo 3 coincide. -/
theorem no_two (k0 k : ℕ) (hlt : k0 < k) (h3 : 3 ∣ k - k0) (hb0 : B k0 = -1) (hb : B k = -1) :
    False := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  obtain ⟨s, hs⟩ := h3
  have hD0 : k - k0 ≠ 0 := by omega
  have hnd : ¬ 7 ^ (padicValNat 7 (k - k0) + 1) ∣ k - k0 := pow_succ_padicValNat_not_dvd hD0
  have hdD : 7 ^ padicValNat 7 (k - k0) ∣ k - k0 := pow_padicValNat_dvd
  set v := padicValNat 7 (k - k0) with hv
  have hds : 7 ^ v ∣ s := by
    have h3s : 7 ^ v ∣ 3 * s := hs ▸ hdD
    exact (Nat.Coprime.pow_left v (by norm_num : Nat.Coprime 7 3)).dvd_of_dvd_mul_left h3s
  have hDZ : ((k : ℤ) - (k0 : ℤ)) = ((k - k0 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
  -- `7^(v+1)` divides `S k - S k0`
  have hA : (7 : ℤ) ^ (v + 1) ∣ S k - S k0 := by
    have e1 : 2 * (S k - S k0) = -(2 ^ k0 * (8 ^ s - 1)) := by
      have h1 := (ST k).2
      have h2 := (ST k0).2
      rw [hb] at h1
      rw [hb0] at h2
      have hk : k = k0 + 3 * s := by omega
      have hpow : (2 : ℤ) ^ k = 2 ^ k0 * 8 ^ s := by
        rw [hk, pow_add, pow_mul]
        norm_num
      linear_combination h1 - h2 - hpow
    have h8 : (7 : ℤ) ^ (v + 1) ∣ 8 ^ s - 1 := by
      obtain ⟨t, ht⟩ := hds
      rw [ht, pow_mul]
      have := sub_dvd_pow_sub_pow ((8 : ℤ) ^ 7 ^ v) 1 t
      rw [one_pow] at this
      exact dvd_trans (eight_pow v) this
    have h2X : (7 : ℤ) ^ (v + 1) ∣ 2 * (S k - S k0) := by
      rw [e1]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right h8 _)
    have hcop : IsCoprime ((7 : ℤ) ^ (v + 1)) 2 :=
      IsCoprime.pow_left ⟨1, -3, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h2X
  -- `S k - S k0 ≡ k - k0` modulo `7^(v+1)`
  have hB : (7 : ℤ) ^ (v + 1) ∣ (S k - S k0) - ((k - k0 : ℕ) : ℤ) := by
    have hext : S k0 = ∑ j ∈ range (k + 1), (k0.choose j : ℤ) * fS j := by
      unfold S
      apply sum_subset
      · intro j hj
        simp only [mem_range] at hj ⊢
        omega
      · intro j hj hj'
        simp only [mem_range] at hj hj'
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have hsum : S k - S k0 =
        ∑ j ∈ range (k + 1), ((k.choose j : ℤ) - (k0.choose j : ℤ)) * fS j := by
      rw [hext]
      unfold S
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    have h1mem : 1 ∈ range (k + 1) := by
      simp only [mem_range]
      omega
    rw [hsum, ← add_sum_erase _ _ h1mem]
    have hf1 : fS 1 = 1 := by decide
    rw [hf1, Nat.choose_one_right, Nat.choose_one_right, mul_one, hDZ, add_sub_cancel_left]
    apply dvd_sum
    intro j hj
    rw [mem_erase] at hj
    unfold fS
    split_ifs with hodd
    · have hj2 : j = 2 * (j / 2) + 1 := by omega
      have hi : 1 ≤ j / 2 := by omega
      have hdiv : (7 : ℤ) ^ v ∣ ((2 * (j / 2) + 1).factorial : ℤ) *
          ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
        rw [← hj2]
        have h7 : ((7 ^ v : ℕ) : ℤ) ∣ ((k - k0 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdD
        push_cast at h7
        have hc := choose_diff k k0 j
        rw [hDZ] at hc
        exact dvd_trans h7 hc
      rw [mul_comm]
      exact seven_gain v (j / 2) _ hi hdiv
    · simp
  have hD : (7 : ℤ) ^ (v + 1) ∣ ((k - k0 : ℕ) : ℤ) := by
    have := dvd_sub hA hB
    simpa using this
  exact hnd (by exact_mod_cast hD)

/-- The solutions of `B k = -1` are `3`, `5` and `13`. -/
theorem B_neg_one (k : ℕ) (h : B k = -1) : k = 3 ∨ k = 5 ∨ k = 13 := by
  have hB3 : B 3 = -1 := by decide
  have hB5 : B 5 = -1 := by decide
  have hB13 : B 13 = -1 := by decide
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · rcases lt_trichotomy k 3 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inl heq
    · exact (no_two 3 k hgt (by omega) hB3 h).elim
  · rcases lt_trichotomy k 13 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inr heq)
    · exact (no_two 13 k hgt (by omega) hB13 h).elim
  · rcases lt_trichotomy k 5 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inl heq)
    · exact (no_two 5 k hgt (by omega) hB5 h).elim

/-- The Ramanujan-Nagell theorem: `x^2 + 7 = 2^n` only for `x = 1, 3, 5, 11, 181`. -/
theorem ramanujan_nagell (x n : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 11 ∨ x = 181 := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hM : x ^ 2 + 7 = (2 ^ q) ^ 2 := by rw [h, ← pow_mul]; ring_nf
    have hpos : 0 < 2 ^ q := by positivity
    generalize 2 ^ q = M at hM hpos
    have hxM : x < M := by nlinarith
    have hx3 : x ≤ 3 := by nlinarith
    have hM4 : M ≤ 4 := by nlinarith
    interval_cases x <;> interval_cases M <;> simp_all
  · rcases Nat.even_or_odd' x with ⟨c, rfl | rfl⟩
    · exfalso
      have e : (2 * c) ^ 2 + 7 = 2 * (2 * c ^ 2 + 3) + 1 := by ring
      have e2 : (2 : ℕ) ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by ring
      rw [e, e2] at h
      omega
    · rcases q with _ | r
      · exfalso
        norm_num at h
        omega
      · have hk : (c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2 = 2 ^ (2 * r + 1) := by
          have hz : ((2 * c + 1 : ℕ) : ℤ) ^ 2 + 7 = ((2 : ℕ) : ℤ) ^ (2 * (r + 1) + 1) := by
            exact_mod_cast h
          push_cast at hz
          have e : (2 : ℤ) ^ (2 * (r + 1) + 1) = 4 * 2 ^ (2 * r + 1) := by ring
          rw [e] at hz
          have h4 : 4 * ((c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2) = 4 * 2 ^ (2 * r + 1) := by
            linear_combination hz
          linarith
        have hd := descent (2 * r + 1) (c : ℤ) 1 hk (Or.inr (by norm_num))
        have hB : B (2 * r + 1) = 1 ∨ B (2 * r + 1) = -1 := by
          rcases hd with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
        rcases r with _ | r
        · -- `n = 3`
          left
          have : c = 0 := by norm_num at h; nlinarith
          omega
        · have hm := (B_mod r).2
          rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by ring] at hB
          have hBm : B (2 * r + 2 + 1) = -1 := by omega
          rcases B_neg_one _ hBm with h3 | h5 | h13
          · have hr : r = 0 := by omega
            subst hr
            norm_num at h
            right; right; left
            have h1 : 2 * c + 1 ≤ 5 := by nlinarith
            have h2 : 5 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 1 := by omega
            subst hr
            norm_num at h
            right; right; right; left
            have h1 : 2 * c + 1 ≤ 11 := by nlinarith
            have h2 : 11 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 5 := by omega
            subst hr
            norm_num at h
            right; right; right; right
            have h1 : 2 * c + 1 ≤ 181 := by nlinarith
            have h2 : 181 ≤ 2 * c + 1 := by nlinarith
            omega

end OMArn202274H1

theorem OMArn202274H1.solve : ∀ p m : ℕ, p.Prime → Odd p →
    ArithmeticFunction.sigma 1 (p ^ 2) = 2 ^ m - 1 → p = 5 := by
  intro p m hp hodd hs
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hs
  have hm : 2 ^ m = p ^ 2 + p + 2 := by omega
  have h2 : (2 * p + 1) ^ 2 + 7 = 2 ^ (m + 2) := by
    rw [pow_add, hm]
    ring
  have hp2 := hp.two_le
  have hp1 := Nat.odd_iff.mp hodd
  rcases OMArn202274H1.ramanujan_nagell (2 * p + 1) (m + 2) h2 with h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · exfalso
    have h90 : p = 90 := by omega
    subst h90
    norm_num at hp

/-! ## Formal power series and the approximation identity -/

noncomputable section
namespace BinaryRepunit

open Finset PowerSeries
open scoped PowerSeries
abbrev S := PowerSeries ℚ
abbrev Poly := Polynomial ℚ

def ch (b : ℚ) (i : ℕ) := Ring.choose b i

@[simp] lemma ch_nat (k i : ℕ) : ch (k : ℚ) i = ↑(k.choose i) := Ring.choose_natCast k i
@[simp] lemma ch_zero (b : ℚ) : ch b 0 = 1 := Ring.choose_zero_right b

lemma ch_add (a b : ℚ) (n : ℕ) :
    ch (a+b) n = ∑ i ∈ range (n+1), ch a i * ch b (n-i) := by
  unfold ch
  rw [Ring.add_choose_eq n (Commute.all a b), Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Ring.choose a i * Ring.choose b j)]

lemma ch_swap (b : ℚ) (i j : ℕ) :
    ch b j * ch (b-j) i = ch b i * ch (b-i) j := by
  have h₁ := Ring.choose_smul_choose b (show j ≤ i+j by omega)
  have h₂ := Ring.choose_smul_choose b (show i ≤ i+j by omega)
  rw [Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  rw [Nat.add_sub_cancel_left, nsmul_eq_mul] at h₂
  rw [Nat.choose_symm_add] at h₂
  unfold ch
  rw [← h₁, ← h₂]

def series (a b : ℚ) := rescale (-a) (binomialSeries ℚ b)
@[simp] lemma series_cf (a b : ℚ) (i : ℕ) :
    coeff i (series a b) = (-a)^i * ch b i := by
  simp [series, coeff_rescale, ch]
lemma series_add (a b c : ℚ) :
    series a (b+c) = series a b * series a c := by
  simp [series]

def lin (a : ℚ) : Poly := 1 - Polynomial.C a * Polynomial.X

lemma series_nat (a : ℚ) (n : ℕ) : series a n = ((lin a ^ n : Poly) : S) := by
  simp [series, lin, sub_eq_add_neg, rescale_X]

def root (a : ℚ) := series a (1/2) * series 1 (-1/2)
def aux (a : ℚ) (k : ℕ) := series a (k+1/2) * series 1 (k-1/2)
def pair (a : ℚ) (k b c : ℕ) : Poly :=
  Polynomial.C (ch (k+1/2) b * ch (k-1/2) c) * lin a ^ (k-b) * lin 1 ^ (k-c)
def triple {R : Type} [AddCommMonoid R] (k : ℕ) (g : ℕ → ℕ → ℕ → R) :=
  ∑ j ∈ range (k+1), ∑ b ∈ range (k-j+1), g j b (k-j-b)
def den (a : ℚ) (d k : ℕ) : Poly :=
  triple k fun j b c ↦ Polynomial.C ((d+k).choose j : ℚ) * pair a k b c
def num (a : ℚ) (d k : ℕ) : Poly :=
  ∑ i ∈ range (d+2*k+1),
    Polynomial.C (((d+3*k-i).choose k : ℚ) * coeff i (aux a k)) * Polynomial.X ^ i

lemma root_sq (a : ℚ) : (lin 1 : S) * root a ^ 2 = (lin a : S) := by
  rw [root, mul_pow, pow_two, pow_two, ← series_add, ← series_add]
  rw [show (1/2+1/2:ℚ) = (↑(1 : ℕ) : ℚ) by norm_num, series_nat]
  rw [pow_one, mul_left_comm]
  have h : (lin 1 : S) = series 1 (↑(1 : ℕ) : ℚ) := by rw [series_nat, pow_one]
  rw [h, ← series_add, show (↑(1 : ℕ) : ℚ) + (-1/2 + -1/2) = ↑(0:ℕ) by norm_num]
  simp [series]

lemma pair_mul (a : ℚ) (k b c : ℕ) (hb : b ≤ k) (hc : c ≤ k) :
    (pair a k b c : S) * root a =
      C (ch (k+1/2) b * ch (k-1/2) c) *
        (series a (k+1/2-b) * series 1 (k-1/2-c)) := by
  rw [show (k:ℚ)+1/2-b = ↑(k-b) + (1/2:ℚ) by rw [Nat.cast_sub hb]; ring,
      show (k:ℚ)-1/2-c = ↑(k-c) + (-1/2:ℚ) by rw [Nat.cast_sub hc]; ring,
      series_add, series_add, series_nat, series_nat]
  simp only [pair, root, Polynomial.coe_C, Polynomial.coe_mul]
  ring

lemma conv_cf (f g : S) (i : ℕ) : coeff i (f*g) =
    ∑ j ∈ range (i+1), coeff j f * coeff (i-j) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j h ↦ coeff j f * coeff h g)]

lemma poly_sum {α : Type} (s : Finset α) (F : α → Poly) :
    ((∑ i ∈ s, F i : Poly) : S) = ∑ i ∈ s, ((F i : Poly) : S) := by
  exact map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) _ _

lemma coeff_pair (a : ℚ) (k b c i : ℕ) (hb : b ≤ k) (hc : c ≤ k) :
    coeff i ((pair a k b c : S) * root a) =
      ∑ h ∈ range (i+1),
        ((-a)^h * ch (k+1/2) h * ((-1:ℚ)^(i-h) * ch (k-1/2) (i-h))) *
          (ch (k+1/2-h) b * ch (k-1/2-↑(i-h)) c) := by
  rw [pair_mul a k b c hb hc, coeff_C_mul, conv_cf, Finset.mul_sum]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [series_cf, series_cf]
  calc
    _ = ((-a)^h * ((-1:ℚ)^(i-h))) *
          ((ch (k+1/2) b * ch (k+1/2-b) h) *
            (ch (k-1/2) c * ch (k-1/2-c) (i-h))) := by ring
    _ = _ := by rw [ch_swap (k+1/2) h b, ch_swap (k-1/2) (i-h) c]; ring

lemma coeff_den_mul (a : ℚ) (d k i : ℕ) :
    coeff i ((den a d k : S) * root a) =
    ch (↑(d+3*k) - (i:ℚ)) k * coeff i (aux a k) := by
  simp only [den, triple, poly_sum, Polynomial.coe_mul, Polynomial.coe_C,
    sum_mul, map_sum, mul_assoc, coeff_C_mul]
  rw [aux, conv_cf, Finset.mul_sum]
  have he : ∀ j b : ℕ, b ∈ range (k-j+1) →
      coeff i ((pair a k b (k-j-b) : S) * root a) =
      ∑ h ∈ range (i+1),
        ((-a)^h * ch (k+1/2) h * ((-1:ℚ)^(i-h) * ch (k-1/2) (i-h))) *
          (ch (k+1/2-h) b * ch (k-1/2-↑(i-h)) (k-j-b)) :=
    fun j b hb ↦ coeff_pair a k b _ i (by simp at hb; omega) (by omega)
  simp +contextual only [he]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  have hi : h ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hh)
  rw [series_cf, series_cf]
  rw [show (↑(d+3*k) - (i:ℚ)) = ↑(d+k) + ((k+1/2-h) + (k-1/2-↑(i-h))) by
    rw [Nat.cast_sub hi]; push_cast; ring, ch_add (↑(d+k)) _ k, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [ch_nat, ch_add (k+1/2-h) _ (k-j), Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma cf_num (a : ℚ) (d k i : ℕ) :
    (num a d k).coeff i = if i ≤ d+2*k then
      ((d+3*k-i).choose k : ℚ) * coeff i (aux a k) else 0 := by
  simp only [num, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp [mul_ite]

lemma match_low (a : ℚ) (d k i : ℕ) (hi : i ≤ d+3*k) :
    coeff i ((den a d k : S) * root a) = (num a d k).coeff i := by
  rw [coeff_den_mul, ← Nat.cast_sub hi, ch_nat, cf_num]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (show d+3*k-i < k by omega), Nat.cast_zero, zero_mul]

lemma triple_nat (d k : ℕ) : triple k (fun j b c ↦
    (↑((d+k).choose j) * (ch (k+1/2) b * ch (k-1/2) c) : ℚ)) =
    ↑((d+3*k).choose k) := by
  rw [← ch_nat, show (↑(d+3*k):ℚ) = ↑(d+k) + ((k+1/2)+(k-1/2):ℚ) by push_cast; ring]
  rw [ch_add]
  apply sum_congr rfl
  intro j _
  rw [ch_nat, ch_add (k+1/2) (k-1/2), Finset.mul_sum]

lemma ch_rec (b : ℚ) (i : ℕ) :
    (i+1:ℚ) * ch b (i+1) = (b-i) * ch b i := by
  have h := Ring.choose_smul_choose b (show i ≤ i+1 by omega)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm (Ring.choose b i)] at h
  exact h

lemma ch_half_neg (i : ℕ) : (-4:ℚ)^i * ch (-1/2) i = ↑(Nat.centralBinom i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ i)
    push_cast at h
    apply mul_left_cancel₀ (a := (i:ℚ)+1) (by positivity)
    rw [h, ← ih, pow_succ]
    linear_combination -4*(-4:ℚ)^i * ch_rec (-1/2) i

lemma ch_next (k i : ℕ) :
    ch ((↑(k+1):ℚ)-1/2) (i+1) = ch (k-1/2) i + ch (k-1/2) (i+1) := by
  rw [show (↑(k+1):ℚ)-1/2 = (k-1/2:ℚ)+1 by push_cast; ring]
  exact Ring.choose_succ_succ _ _

lemma ch_abs (k i : ℕ) : |ch (k-1/2) i| ≤ (2:ℚ)^k := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, pow_zero, ← neg_div]
    have h := congrArg abs (ch_half_neg i)
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℚ)<4),
      abs_of_nonneg (by positivity : 0 ≤ (↑(Nat.centralBinom i):ℚ))] at h
    apply (mul_le_mul_iff_right₀ (show (0:ℚ) < 4^i by positivity)).mp
    rw [h, mul_one]
    exact_mod_cast Nat.centralBinom_le_four_pow i
  | succ k ih =>
    cases i with
    | zero => simpa using (one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := k+1))
    | succ i =>
      rw [ch_next, pow_succ, mul_two]
      exact (abs_add_le _ _).trans (add_le_add (ih _) (ih _))

lemma ch_nonneg (k i : ℕ) (hi : i ≤ k) :
    0 ≤ ch (k-1/2) i ∧ ch (k-1/2) i ≤ ↑(k.choose i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    have hk : (i:ℚ)+1 ≤ k := by exact_mod_cast hi
    have he := ch_rec (k-1/2) i
    have hs := ch_rec (↑k) i
    rw [ch_nat, ch_nat] at hs
    constructor
    · apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℚ) < i+1)
      rw [he]
      exact mul_nonneg (by linarith) h0
    · apply (mul_le_mul_iff_right₀ (by positivity : (0:ℚ) < i+1)).mp
      rw [he, hs]
      exact mul_le_mul (by linarith) h1 h0 (by linarith)

end BinaryRepunit
end

/-! ## Exact dyadic denominators and the odd leading coefficient -/

noncomputable section
namespace BinaryRepunit
open Finset PowerSeries

def Whole (x : ℚ) : Prop := ∃ a : ℤ, x = a
def Oq (x : ℚ) : Prop := ∃ a : ℤ, x = a ∧ Odd a
def Eqv (x : ℚ) : Prop := ∃ a : ℤ, x = a ∧ Even a
def Dy (x : ℚ) : Prop := ∃ n : ℕ, Whole (2^n*x)

variable {x y : ℚ}
lemma Whole.int (z : ℤ) : Whole z := ⟨z,rfl⟩
lemma Whole.nat (n : ℕ) : Whole n := ⟨n, by simp⟩
lemma Whole.zero : Whole 0 := ⟨0,by simp⟩
lemma Whole.one : Whole 1 := ⟨1,by simp⟩
lemma Whole.two : Whole 2 := ⟨2,by simp⟩
lemma Whole.add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by simp⟩
lemma Whole.sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by simp⟩
lemma Whole.mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by simp⟩
lemma Whole.pow (hx : Whole x) (m : ℕ) : Whole (x^m) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^m, by simp⟩
lemma Whole.sum {α : Type} (s : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) :=
  sum_induction f Whole (fun _ _ ↦ Whole.add) Whole.zero h
lemma Whole.raise {i j : ℕ} (h : Whole (2^i*x)) (hij : i ≤ j) : Whole (2^j*x) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, mul_right_comm]
  exact h.mul (Whole.two.pow u)
lemma Whole.dy (h : Whole x) : Dy x := ⟨0, by simpa using h⟩
lemma Dy.add (hx : Dy x) (hy : Dy y) : Dy (x+y) := by
  obtain ⟨i,hi⟩ := hx; obtain ⟨j,hj⟩ := hy
  exact ⟨i+j, by rw [mul_add]; exact (hi.raise (by omega)).add (hj.raise (by omega))⟩
lemma Dy.sub (hx : Dy x) (hy : Dy y) : Dy (x-y) := by
  obtain ⟨i,hi⟩ := hx; obtain ⟨j,hj⟩ := hy
  exact ⟨i+j, by rw [mul_sub]; exact (hi.raise (by omega)).sub (hj.raise (by omega))⟩
lemma Dy.mul (hx : Dy x) (hy : Dy y) : Dy (x*y) := by
  obtain ⟨i,hi⟩ := hx; obtain ⟨j,hj⟩ := hy
  exact ⟨i+j, by rw [pow_add, mul_mul_mul_comm]; exact hi.mul hj⟩
lemma Dy.pow (hx : Dy x) (j : ℕ) : Dy (x^j) := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i*j, by rw [pow_mul, ← mul_pow]; exact hi.pow j⟩
lemma Dy.sum {α : Type} (s : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ s, Dy (f i)) : Dy (∑ i ∈ s, f i) :=
  sum_induction f Dy (fun _ _ ↦ Dy.add) Whole.zero.dy h
lemma Oq.whole (h : Oq x) : Whole x := by
  obtain ⟨a,ha,_⟩ := h; exact ⟨a,ha⟩
lemma Oq.mul (hx : Oq x) (hy : Oq y) : Oq (x*y) := by
  obtain ⟨a,rfl,ha⟩ := hx; obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a*b, by simp, ha.mul hb⟩
lemma Oq.pow (hx : Oq x) (n : ℕ) : Oq (x^n) := by
  obtain ⟨a,rfl,ha⟩ := hx; exact ⟨a^n, by simp, ha.pow⟩
lemma Oq.one : Oq 1 := ⟨1, by simp, by decide⟩
lemma Oq.neg_one : Oq (-1) := ⟨-1, by simp, by decide⟩
lemma Oq.add (hx : Oq x) (hy : Eqv y) : Oq (x+y) := by
  obtain ⟨a,rfl,ha⟩ := hx; obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a+b, by simp, ha.add_even hb⟩
lemma Oq.sub (hx : Oq x) (hy : Eqv y) : Oq (x-y) := by
  obtain ⟨a,rfl,ha⟩ := hx; obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a-b, by simp, ha.sub_even hb⟩
lemma Eqv.mul (hx : Eqv x) (hy : Whole y) : Eqv (x*y) := by
  obtain ⟨a,rfl,ha⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by simp, ha.mul_right _⟩
lemma Eqv.add (hx : Eqv x) (hy : Eqv y) : Eqv (x+y) := by
  obtain ⟨a,rfl,ha⟩ := hx; obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a+b, by simp, ha.add hb⟩
lemma Eqv.sum {α : Type} (s : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ s, Eqv (f i)) : Eqv (∑ i ∈ s, f i) :=
  sum_induction f Eqv (fun _ _ ↦ Eqv.add) ⟨0,by simp,by simp⟩ h
lemma Whole.even {i j : ℕ} (h : Whole (2^i*x)) (hij : i < j) : Eqv (2^j*x) := by
  have h' : Whole (2^(j-1)*x) := h.raise (by omega)
  rw [show j = j-1+1 by omega, pow_succ', mul_assoc]
  exact Eqv.mul ⟨2,by norm_num,even_two⟩ h'
lemma Dy.odd_of_mul {a : ℕ} (hx : Dy x) (ha : Odd a) (hh : Oq (a*x)) : Oq x := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨r,s,e⟩ := ((Nat.coprime_two_right.mpr ha).pow_right n).isCoprime
  have ec := congrArg (Int.cast : ℤ → ℚ) e
  push_cast at ec
  have hw : Whole x := by
    convert ((Whole.int r).mul hh.whole).add ((Whole.int s).mul hn) using 1
    linear_combination -x * ec
  obtain ⟨b,rfl⟩ := hw
  obtain ⟨c,hc,hco⟩ := hh
  have h : (a:ℤ)*b = c := by exact_mod_cast hc
  rw [← h] at hco
  exact ⟨b,rfl,(Int.odd_mul.mp hco).2⟩

lemma ch_dy (k i : ℕ) : Dy (ch (k-1/2) i) := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, ← neg_div]
    refine ⟨2*i, ?_⟩
    rw [pow_mul, show (2:ℚ)^2 = (-1)*(-4) by norm_num, mul_pow, mul_assoc, ch_half_neg]
    exact (Oq.neg_one.pow i).whole.mul (Whole.nat _)
  | succ k ih =>
    cases i with
    | zero => rw [ch_zero]; exact Whole.one.dy
    | succ i => rw [ch_next]; exact (ih i).add (ih _)

def v (i : ℕ) := padicValNat 2 i.factorial
def sc (u i : ℕ) := u*i + v i

lemma v_le (i : ℕ) : v i ≤ i := padicValNat_factorial_le 2 i
lemma v_add (i j l : ℕ) (h : i+j ≤ l) : v i + v j ≤ v l := by
  have h₁ : i.factorial * j.factorial ∣ l.factorial := by
    have h₀ := Nat.factorial_mul_factorial_dvd_factorial (show i ≤ i+j by omega)
    rw [Nat.add_sub_cancel_left] at h₀
    exact dvd_trans h₀ (Nat.factorial_dvd_factorial h)
  apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero l)).mp
  rw [pow_add]
  exact dvd_trans (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd) h₁
lemma v_mono {i j : ℕ} (h : i ≤ j) : v i ≤ v j := by
  have := v_add i 0 j (by omega)
  omega

lemma ch_scale (k i : ℕ) : Oq (2^(sc 1 i) * ch (k-1/2) i) := by
  have hh : Oq (((i.factorial:ℚ)*2^i) * ch (k-1/2) i) := by
    induction i with
    | zero => simpa using Oq.one
    | succ i ih =>
      have ht : Oq (2*((k:ℚ)-1/2-i)) := by
        refine ⟨2*((k:ℤ)-i)-1, by push_cast; ring, ?_⟩
        rw [Int.odd_iff]; omega
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      convert ht.mul ih using 1
      linear_combination (i.factorial:ℚ)*2^i*2 * ch_rec (k-1/2) i
  obtain ⟨a,ha⟩ : 2 ^ v i ∣ i.factorial := pow_padicValNat_dvd
  have ho : Odd a := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h
    apply pow_succ_padicValNat_not_dvd (p := 2) (Nat.factorial_ne_zero i)
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left (2^v i) h) (dvd_of_eq ha.symm)
  apply Dy.odd_of_mul (((Whole.two.pow _).dy).mul (ch_dy k i)) ho
  rw [ha, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hh
  rw [sc, one_mul, pow_add]
  convert hh using 1
  ring

lemma ch_left (k : ℕ) : (k:ℚ)+1/2 = ↑(k+1)-1/2 := by push_cast; ring

lemma sc_sum {i j l u : ℕ} (h : i+j ≤ l) :
    sc u i + sc u j ≤ sc u l := by
  have hi := Nat.mul_le_mul_left u h
  rw [Nat.mul_add] at hi
  unfold sc
  have := v_add _ _ _ h
  omega

lemma Whole.pair {i j : ℕ} (hx : Whole (2^i*x)) (hy : Whole (2^j*y)) :
    Whole (2^(i+j)*(x*y)) := by
  rw [pow_add, mul_mul_mul_comm]
  exact hx.mul hy

lemma scale_a (k i : ℕ) :
    Oq (2^(sc 2 i) * coeff i (series (1/2) (k+1/2))) := by
  rw [series_cf, ch_left, show sc 2 i = i + sc 1 i by unfold sc; omega,
    pow_add, mul_mul_mul_comm, ← mul_pow, show 2*(-(1/2):ℚ) = -1 by norm_num]
  exact (Oq.neg_one.pow i).mul (ch_scale _ _)

lemma scale_b (k i : ℕ) :
    Oq (2^(sc 1 i) * coeff i (series 1 (k-1/2))) := by
  rw [series_cf, mul_left_comm]
  exact (Oq.neg_one.pow i).mul (ch_scale _ _)

lemma series_zero (b : ℚ) : series 0 b = 1 := by
  ext i
  cases i <;> simp [coeff_one]

lemma aux_scale (k i : ℕ) {a : ℚ} {u : ℕ}
    (ha : (a = 0 ∧ u = 1) ∨ (a = 1/2 ∧ u = 2)) :
    Oq (2^(sc u i) * coeff i (aux a k)) := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [aux, series_zero, one_mul]; exact scale_b k i
  rw [aux, conv_cf, sum_range_succ, mul_add, add_comm]
  apply Oq.add
  · simpa using scale_a k i
  · rw [mul_sum]
    apply Eqv.sum
    intro j hj
    apply ((scale_a k j).whole.pair (scale_b k (i-j)).whole).even
    have hj' := mem_range.mp hj
    have := v_add j (i-j) i (by omega)
    unfold sc; omega

lemma num_eval (a : ℚ) (d k : ℕ) (x : ℚ) :
    (num a d k).eval x = ∑ i ∈ range (d+2*k+1), ((d+3*k-i).choose k : ℚ) *
       coeff i (aux a k) * x^i := by
  unfold num
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma den_eval (a : ℚ) (d k : ℕ) (x : ℚ) :
    (den a d k).eval x = triple k fun j b c ↦
      (↑((d+k).choose j) * (ch (k+1/2) b * ch (k-1/2) c) : ℚ) *
        ((1-a*x)^(k-b) * (1-x)^(k-c)) := by
  simp only [den, pair, triple, lin, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, one_mul, mul_assoc]

lemma num_odd {a : ℚ} {u : ℕ} (d k : ℕ)
    (ha : (a = 0 ∧ u = 1) ∨ (a = 1/2 ∧ u = 2))
    {x z : ℚ} (hx : Oq x) (hz : Whole z) (hn : z ≠ 0) :
    Oq (2^(sc u (d+2*k)) * (z^(d+2*k)*(num a d k).eval (x/z))) := by
  rw [num_eval, sum_range_succ, mul_add, mul_add, add_comm]
  apply Oq.add
  · rw [show d+3*k-(d+2*k) = k by omega, Nat.choose_self, Nat.cast_one, one_mul,
      div_pow, mul_left_comm (z^_), mul_div_cancel₀ _ (pow_ne_zero _ hn), ← mul_assoc]
    exact (aux_scale _ _ ha).mul (hx.pow _)
  · rw [mul_sum, mul_sum]
    apply Eqv.sum
    intro i hi
    have h := mem_range.mp hi
    rw [div_pow, show z^(d+2*k) = z^(d+2*k-i) * z^i by
      rw [← pow_add, Nat.sub_add_cancel h.le]]
    have ht := (aux_scale k i ha).whole.even (j := sc u (d+2*k)) (by
      have hm := v_mono h.le
      unfold sc
      rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega)
    convert ht.mul (((hz.pow (d+2*k-i)).mul (Whole.nat ((d+3*k-i).choose k))).mul
      (hx.whole.pow i)) using 1
    field_simp

lemma den_whole {a : ℚ} {u : ℕ} (d k : ℕ)
    (ha : (a = 0 ∧ u = 1) ∨ (a = 1/2 ∧ u = 2))
    {x z : ℚ} (hx : Whole x) (hz : Whole z) (hn : z ≠ 0) :
    Whole (2^(sc u (d+2*k)) * (z^(2*k)*(den a d k).eval (x/z))) := by
  have h₀ : Whole (2*a) := by
    rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩
    · simpa using Whole.zero
    · simpa using Whole.one
  rw [den_eval, triple, mul_sum, mul_sum]
  apply Whole.sum
  intro j hj
  rw [mul_sum, mul_sum]
  apply Whole.sum
  intro b hb
  let c := k-j-b
  have hb' := mem_range.mp hb
  have hb₁ : b ≤ k := by omega
  have hc₁ : c ≤ k := by unfold c; omega
  have ht := (ch_scale (k+1) b).whole.pair (ch_scale k c).whole
  rw [← ch_left] at ht
  have hh : Whole (2^(k-b) * ((z-a*x)^(k-b) * (z-x)^(k-c) * z^(b+c))) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_sub, ← mul_assoc]
    exact ((((Whole.two.mul hz).sub (h₀.mul hx)).pow _).mul ((hz.sub hx).pow _)).mul (hz.pow _)
  have hs : sc 1 b + sc 1 c + (k-b) ≤ sc u (d+2*k) := by
    have hv := v_add b c (d+2*k) (by omega)
    unfold sc
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have H := (ht.pair hh).raise hs
  convert (Whole.nat ((d+k).choose j)).mul H using 1
  rw [show 1-a*(x/z) = (z-a*x)/z by field_simp, show 1-x/z = (z-x)/z by field_simp,
    div_pow, div_pow, show 2*k = (k-b)+(k-c)+(b+c) by omega,
    pow_add z, pow_add z]
  dsimp [c]
  field_simp

end BinaryRepunit
end

/-! ## Truncated series over the dyadic rationals modulo prime powers -/

noncomputable section
namespace BinaryRepunit
open Finset PowerSeries

def Dseries (f : S) := ∀ i, Dy (coeff i f)

lemma Dseries.mul {f g : S} (hf : Dseries f) (hg : Dseries g) :
    Dseries (f*g) := by
  intro i
  rw [conv_cf]
  exact Dy.sum _ _ (fun _ _ ↦ (hf _).mul (hg _))

lemma Dseries.sub {f g : S} (hf : Dseries f) (hg : Dseries g) :
    Dseries (f-g) := by
  intro i
  rw [map_sub]
  exact (hf _).sub (hg _)

lemma Dseries.poly_pow {f : Poly} (hf : Dseries f) (m : ℕ) :
    Dseries ((f^m : Poly) : S) := by
  induction m with
  | zero =>
    intro i
    rw [pow_zero, Polynomial.coeff_coe, Polynomial.coeff_one]
    split; exacts [Whole.one.dy, Whole.zero.dy]
  | succ m ih => rw [pow_succ, Polynomial.coe_mul]; exact ih.mul hf

lemma Dseries.con {x : ℚ} (h : Dy x) : Dseries ((Polynomial.C x : Poly) : S) := by
  intro i
  rw [Polynomial.coeff_coe, Polynomial.coeff_C]
  split; exacts [h,Whole.zero.dy]

lemma Dseries.poly_sum {α : Type} {s : Finset α} {g : α → Poly}
    (h : ∀ i ∈ s, Dseries (g i)) : Dseries ((∑ i ∈ s, g i : Poly) : S) := by
  intro j
  rw [BinaryRepunit.poly_sum, map_sum]
  exact Dy.sum _ _ fun i hi ↦ h i hi _

lemma Dseries.poly_eval {f : Poly} (hf : Dseries f) (p : ℕ) : Dy (f.eval (p:ℚ)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine Dy.sum _ _ fun i _ ↦ Dy.mul ?_ ((Whole.nat _).pow _).dy
  simpa only [Polynomial.coeff_coe] using hf i

lemma dy_half : Dy (1/2) := ⟨1, by norm_num; exact Whole.one⟩

lemma dy_lin {a : ℚ} (ha : Dy a) : Dseries (lin a) := by
  rw [lin, Polynomial.coe_sub, Polynomial.coe_mul]
  apply Dseries.sub _ ((Dseries.con ha).mul _)
  · intro i
    rw [Polynomial.coeff_coe, Polynomial.coeff_one]
    split; exacts [Whole.one.dy, Whole.zero.dy]
  · intro i
    rw [Polynomial.coeff_coe, Polynomial.coeff_X]
    split; exacts [Whole.one.dy, Whole.zero.dy]

lemma dy_den (d k : ℕ) : Dseries (den (1/2) d k) := by
  unfold den triple
  apply Dseries.poly_sum
  intro j _
  apply Dseries.poly_sum
  intro b _
  simp only [pair, Polynomial.coe_mul, ch_left]
  exact (Dseries.con (Whole.nat _).dy).mul (((Dseries.con
    ((ch_dy _ _).mul (ch_dy _ _))).mul ((dy_lin dy_half).poly_pow _)).mul
      ((dy_lin Whole.one.dy).poly_pow _))

lemma dy_root : Dseries (root (1/2)) := by
  apply Dseries.mul
  · intro i
    rw [series_cf, show (1/2:ℚ) = (↑(1:ℕ):ℚ)-1/2 by norm_num]
    apply Dy.mul _ (ch_dy 1 i)
    norm_num
    simpa using ((Whole.zero.dy.sub dy_half).pow i)
  · intro i
    rw [series_cf, show (-1/2:ℚ) = (↑(0:ℕ):ℚ)-1/2 by norm_num]
    exact ((Oq.neg_one.pow i).whole.dy).mul (ch_dy 0 i)

lemma dy_trunc (n : ℕ) : Dseries ((trunc n (root (1/2)) : Poly) : S) := by
  intro i
  rw [Polynomial.coeff_coe, coeff_trunc]
  split; exacts [dy_root i, Whole.zero.dy]

lemma dy_num (d k : ℕ) : Dseries (num (1/2) d k) := by
  intro i
  rw [Polynomial.coeff_coe]
  by_cases h : i ≤ d + 2*k
  · rw [← match_low _ _ _ _ (by omega)]
    exact ((dy_den d k).mul dy_root) _
  · rw [cf_num, if_neg h]; exact Whole.zero.dy

def DivAt (p n : ℕ) (x : ℚ) : Prop := ∃ z : ℚ, Dy z ∧ x = (p:ℚ)^n*z

variable {p n : ℕ} {x y : ℚ}
lemma DivAt.zero (p n : ℕ) : DivAt p n 0 := ⟨0, Whole.zero.dy, by ring⟩
lemma DivAt.add (hx : DivAt p n x) (hy : DivAt p n y) : DivAt p n (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx; obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,ha.add hb,by ring⟩
lemma DivAt.sub (hx : DivAt p n x) (hy : DivAt p n y) : DivAt p n (x-y) := by
  obtain ⟨a,ha,rfl⟩ := hx; obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a-b,ha.sub hb,by ring⟩
lemma DivAt.mul (hx : DivAt p n x) (hy : Dy y) : DivAt p n (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a*y,ha.mul hy,by ring⟩

lemma DivAt.of_poly {f : Poly} (hf : Dseries f)
    (h : ∀ i < n, f.coeff i = 0) : DivAt p n (f.eval (p:ℚ)) := by
  rw [Polynomial.eval_eq_sum_range]
  apply sum_induction _ (DivAt p n) (fun _ _ ↦ DivAt.add) (DivAt.zero _ _)
  intro i _
  rcases lt_or_ge i n with hi|hi
  · rw [h i hi, zero_mul]; exact DivAt.zero _ _
  have hd := hf i
  rw [Polynomial.coeff_coe] at hd
  refine ⟨f.coeff i * (p:ℚ)^(i-n), hd.mul ((Whole.nat _).pow _).dy, ?_⟩
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hi]

lemma DivAt.int (hp : p.Prime) (hp2 : 2 < p) {z : ℤ} (hh : DivAt p n (z:ℚ)) :
    (p:ℤ)^n ∣ z := by
  obtain ⟨u,⟨t,w,hw⟩,h⟩ := hh
  have ht : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have h₂ : ¬ (p:ℤ) ∣ 2 := by
    intro h'
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h'
    omega
  apply ht.pow_dvd_of_dvd_mul_left n (show ¬(p:ℤ) ∣ 2^t from fun h' ↦ h₂ (ht.dvd_of_dvd_pow h'))
  refine ⟨w, ?_⟩
  have e : (2:ℚ)^t*z = p^n*(w:ℚ) := by rw [h, ← hw]; ring
  exact_mod_cast e

lemma DivAt.cancel (hp : p.Prime) (hp2 : 2 < p) (z : ℤ) (hz : ¬(p:ℤ) ∣ z)
    (hx : Dy x) (hh : DivAt p n (z*x)) : DivAt p n x := by
  obtain ⟨t,a,ha⟩ := hx
  have h := hh.mul ((Whole.two.pow t).dy)
  rw [mul_assoc, mul_comm x, ha, ← Int.cast_mul] at h
  have ht : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  obtain ⟨b,hb⟩ := ht.pow_dvd_of_dvd_mul_left n hz (h.int hp hp2)
  refine ⟨(b:ℚ)/2^t, ⟨t, by rw [mul_div_cancel₀ _ (by positivity)]; exact Whole.int _⟩, ?_⟩
  rw [hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at ha
  rw [← mul_div_assoc, ← ha, mul_div_cancel_left₀ _ (by positivity)]

lemma DivAt.square (hp : p.Prime) (hp2 : 2 < p) (h : ℕ) (hx : Dy x)
    (hh : DivAt p n (x^2-((2:ℚ)^h)^2)) :
    DivAt p n (x-2^h) ∨ DivAt p n (x- -(2^h)) := by
  obtain ⟨t,a,ha⟩ := hx
  have hs := hh.mul ((Whole.two.pow (2*t)).dy)
  let b : ℤ := 2^(t+h)
  have he : (x^2-((2:ℚ)^h)^2)*2^(2*t) = ((a+b)*(a-b):ℤ) := by
    dsimp [b]
    push_cast
    rw [← ha, pow_add, mul_comm 2 t, pow_mul]
    ring
  rw [he] at hs
  have ht : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hd : (p:ℤ)^n ∣ (a+b)*(a-b) := hs.int hp hp2
  have elim : ∀ (z : ℤ) (q : ℚ), (p:ℤ)^n ∣ z → 2^t*q=z → DivAt p n q := by
    rintro z q ⟨w,rfl⟩ hw
    refine ⟨(w:ℚ)/2^t, ⟨t, by rw [mul_div_cancel₀ _ (by positivity)]; exact Whole.int _⟩, ?_⟩
    push_cast at hw
    rw [← mul_div_assoc, ← hw, mul_div_cancel_left₀ _ (by positivity)]
  by_cases hb : (p:ℤ) ∣ a+b
  · have h' : ¬ (p:ℤ) ∣ a-b := by
      intro hc
      have hh' := dvd_sub hb hc
      rw [show a+b-(a-b)=2^(t+h+1) by dsimp [b]; rw [pow_succ]; ring] at hh'
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) (ht.dvd_of_dvd_pow hh')
      omega
    right
    apply elim _ _ (ht.pow_dvd_of_dvd_mul_right n h' hd)
    dsimp [b]; push_cast; rw [← ha, pow_add]; ring
  · left
    apply elim _ _ (ht.pow_dvd_of_dvd_mul_left n hb hd)
    dsimp [b]; push_cast; rw [← ha, pow_add]; ring

lemma DivAt.root (p n : ℕ) :
    DivAt p n ((1-p) * ((trunc n (BinaryRepunit.root (1/2))).eval (p:ℚ))^2 - (1-p/2)) := by
  let W := trunc n (BinaryRepunit.root (1/2))
  have hd : Dseries ((lin 1 * W^2 - lin (1/2) : Poly) : S) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul]
    exact ((dy_lin Whole.one.dy).mul ((dy_trunc _).poly_pow _)).sub (dy_lin dy_half)
  have hc : ∀ i < n, (lin 1 * W^2 - lin (1/2) : Poly).coeff i = 0 := by
    intro i hi
    have h : trunc n ((lin 1 * W^2 : Poly) : S) = trunc n (lin (1/2) : S) := by
      simp only [Polynomial.coe_mul, pow_two, W]
      rw [← mul_assoc, trunc_mul_trunc, mul_right_comm, trunc_mul_trunc, mul_assoc, ← pow_two,
        root_sq]
    have hs := congrArg (fun f : Poly ↦ f.coeff i) h
    simp only [coeff_trunc, if_pos hi, Polynomial.coeff_coe] at hs
    exact (Polynomial.coeff_sub _ _ _).trans (sub_eq_zero.mpr hs)
  have h := DivAt.of_poly (p := p) hd hc
  simp only [lin, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, one_mul] at h
  rw [show (1/2:ℚ)*(p:ℚ) = (p:ℚ)/2 by ring] at h
  exact h

lemma DivAt.pade (p d k : ℕ) :
    DivAt p (d+3*k+1) ((num (1/2) d k).eval (p:ℚ) - (den (1/2) d k).eval (p:ℚ) *
      (trunc (d+3*k+1) (BinaryRepunit.root (1/2))).eval (p:ℚ)) := by
  let W := trunc (d+3*k+1) (BinaryRepunit.root (1/2))
  have hd : Dseries ((num (1/2) d k - den (1/2) d k * W : Poly) : S) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul]
    exact (dy_num _ _).sub ((dy_den _ _).mul (dy_trunc _))
  have hc : ∀ i < d+3*k+1, (num (1/2) d k - den (1/2) d k * W).coeff i = 0 := by
    intro i hi
    have h := trunc_mul_trunc (n := d+3*k+1) (den (1/2) d k : S) (BinaryRepunit.root (1/2))
    have hs := congrArg (fun f : Poly ↦ f.coeff i) h
    simp only [coeff_trunc, if_pos hi, ← Polynomial.coe_mul, Polynomial.coeff_coe,
      match_low (1/2) d k i (by omega)] at hs
    exact (Polynomial.coeff_sub _ _ _).trans (sub_eq_zero.mpr hs.symm)
  simpa [W] using DivAt.of_poly (p := p) hd hc

lemma odd_local {p d k h : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 3*k ≤ d)
    (he : (1-(p:ℚ))*(2^h)^2 = 1-p/2-(p:ℚ)^(2*d+1)/2) :
    ∃ y : ℚ, |y| = 2^h ∧ (y = 2^h ∨ y = -(2^h)) ∧
      DivAt p (d+3*k+1) ((num (1/2) d k).eval (p:ℚ) -
        y * (den (1/2) d k).eval (p:ℚ)) := by
  let W := trunc (d+3*k+1) (root (1/2))
  let w := W.eval (p:ℚ)
  have hw : Dy w := (dy_trunc _).poly_eval p
  have hs : DivAt p (d+3*k+1) (w^2-(2^h)^2) := by
    have hn : ¬ (p:ℤ) ∣ 1 - (p:ℤ) := by
      intro hh
      have h₁ := dvd_add hh (dvd_refl (p:ℤ))
      rw [sub_add_cancel] at h₁
      have := Int.le_of_dvd (by decide : (0:ℤ)<1) h₁
      omega
    apply DivAt.cancel hp hp2 _ hn ((hw.pow 2).sub ((Whole.two.pow h).pow 2).dy)
    push_cast
    rw [mul_sub, he, show (1-(p:ℚ))*w^2-(1-(p:ℚ)/2-(p:ℚ)^(2*d+1)/2) =
        ((1-p)*w^2-(1-p/2)) + (p:ℚ)^(2*d+1)/2 by ring]
    apply (DivAt.root _ _).add
    refine ⟨(p:ℚ)^(d-3*k)*(1/2), ((Whole.nat p).pow _).dy.mul dy_half, ?_⟩
    rw [← mul_assoc, ← pow_add, show d+3*k+1+(d-3*k) = 2*d+1 by omega]
    ring
  have finish : ∀ y : ℚ, DivAt p (d+3*k+1) (w-y) →
      DivAt p (d+3*k+1) ((num (1/2) d k).eval (p:ℚ) -
        y * (den (1/2) d k).eval (p:ℚ)) := by
    intro y hy
    convert (DivAt.pade p d k).add (hy.mul ((dy_den d k).poly_eval p)) using 1
    dsimp [w,W]; ring
  rcases DivAt.square hp hp2 h hw hs with h₁|h₂
  · exact ⟨_,abs_of_nonneg (by positivity),Or.inl rfl,finish _ h₁⟩
  · exact ⟨_,by rw [abs_neg, abs_of_nonneg (by positivity)],Or.inr rfl,finish _ h₂⟩

end BinaryRepunit
end

/-! ## Archimedean estimates for the odd exponent m -/

noncomputable section
namespace BinaryRepunit
open Finset PowerSeries

lemma half_sum (n : ℕ) : ∑ i ∈ range n, (1/2:ℚ)^i ≤ 2 := by
  have h := geom_sum_mul (1/2:ℚ) n
  linarith [show 0 ≤ (1/2:ℚ)^n by positivity]

lemma aux_abs (k i : ℕ) :
    |coeff i (aux (1/2) k)| ≤ (2:ℚ)^(2*k+2) := by
  rw [aux, conv_cf]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (i+1), (1/2:ℚ)^j * 2^(2*k+1) := by
      apply sum_le_sum
      intro j _
      rw [series_cf, series_cf, ch_left]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (show (0:ℚ) ≤ 1/2 by norm_num)]
      rw [mul_assoc, show 2*k+1 = k+1+k by omega, pow_add (2:ℚ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ch_abs _ _) (ch_abs _ _) (abs_nonneg _) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, show 2*k+2 = 2*k+1+1 by omega, pow_succ' (2:ℚ) (2*k+1)]
      exact mul_le_mul_of_nonneg_right (half_sum _) (by positivity)

lemma num_bound (d k : ℕ) (x : ℚ) (hx : 4 ≤ x) :
    |(num (1/2) d k).eval x| ≤ x^(d+2*k) * 2^(3*k+3) := by
  have hx0 : 0 < x := by linarith
  rw [num_eval]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_range_reflect]
  calc
    _ ≤ ∑ j ∈ range (d+2*k+1), ((1/2:ℚ)^j * (x^(d+2*k)*2^(3*k+2))) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      let i := d+2*k+1-1-j
      have hi : i+j=d+2*k := by unfold i; omega
      have he : d+3*k-i=k+j := by omega
      have hc : (((d+3*k-i).choose k:ℕ):ℚ) ≤ 2^(k+j) := by
        rw [he]; exact_mod_cast Nat.choose_le_two_pow _ _
      simp only [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hx0]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul hc (aux_abs k i) (abs_nonneg _) (by positivity)) (pow_nonneg hx0.le i)).trans ?_
      have he' : (2:ℚ)^j ≤ (1/2*x)^j := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith) _
      rw [pow_add, show 3*k+2=k+(2*k+2) by omega, pow_add (2:ℚ) k, ← hi, pow_add x]
      convert mul_le_mul_of_nonneg_right he' (show (0:ℚ) ≤ 2^k*2^(2*k+2)*x^i by positivity)
        using 1 <;> ring
    _ ≤ _ := by
      rw [← sum_mul, show 3*k+3 = 3*k+2+1 by omega, pow_succ' (2:ℚ) (3*k+2)]
      rw [mul_left_comm (x^_)]
      exact mul_le_mul_of_nonneg_right (half_sum _) (by positivity)

lemma weighted_sum (n : ℕ) :
    ∑ j ∈ range (n+1), ((n.choose j:ℕ):ℚ)*(1/4)^j = (5/4:ℚ)^n := by
  rw [show (5/4:ℚ) = 1/4 + 1 by norm_num, add_pow]
  exact sum_congr rfl fun _ _ ↦ by simp [mul_comm]

lemma weighted_le {n r : ℕ} (h : r ≤ n) :
    ∑ j ∈ range (r+1), ((n.choose j:ℕ):ℚ)*(1/4)^j ≤ (5/4:ℚ)^n := by
  rw [← weighted_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)

lemma den_term (d k b c j : ℕ) (hb : b ≤ k) (hc : c ≤ k)
    (x : ℚ) (hx : 8 ≤ x) :
    |(↑((d+k).choose j) * (ch (k+1/2) b * ch (k-1/2) c) : ℚ) *
        ((1-1/2*x)^(k-b) * (1-x)^(k-c))| ≤
    (x^(2*k)*2^d) * (((k+1).choose b:ℚ)*(1/4)^b) * ((k.choose c:ℚ)*(1/4)^c) := by
  have hx0 : 0 < x := by linarith
  have hb' := ch_nonneg (k+1) b (by omega)
  have hc' := ch_nonneg k c hc
  rw [ch_left]
  simp only [abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hb'.1, abs_of_nonneg hc'.1]
  have hj : (↑((d+k).choose j):ℚ) ≤ 2^(d+k) := by exact_mod_cast Nat.choose_le_two_pow _ _
  have h₁ : |1-1/2*x|^(k-b) ≤ (x/2)^k*(1/4)^b := by
    calc
      _ ≤ (x/2)^(k-b) * (x/2*(1/4))^b := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ?_)
        · exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith) _
        · exact one_le_pow₀ (by linarith)
      _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  have h₂ : |1-x|^(k-c) ≤ x^k*(1/4)^c := by
    calc
      _ ≤ x^(k-c) * (x*(1/4))^c := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ?_)
        · exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith) _
        · exact one_le_pow₀ (by linarith)
      _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hc]
  refine (mul_le_mul (mul_le_mul hj (mul_le_mul hb'.2 hc'.2 hc'.1 (by positivity))
    (mul_nonneg hb'.1 hc'.1) (by positivity)) (mul_le_mul h₁ h₂ (by positivity)
      (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [div_pow, pow_add, two_mul, pow_add]
  field_simp
  exact le_rfl

lemma vd_weight (k h : ℕ) :
    ∑ b ∈ range (h+1), (((k+1).choose b:ℚ)*(1/4)^b) * ((k.choose (h-b):ℚ)*(1/4)^(h-b)) =
      ((2*k+1).choose h:ℚ)*(1/4)^h := by
  rw [← ch_nat, show (↑(2*k+1):ℚ) = ↑(k+1)+(k:ℚ) by push_cast; ring, ch_add, sum_mul]
  apply sum_congr rfl
  intro b hb
  have hh : b ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hb)
  rw [ch_nat, ch_nat, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hh]

lemma den_bound (d k : ℕ) (hd : d ≤ 3*k+2) (x : ℚ) (hx : 8 ≤ x) :
    |(den (1/2) d k).eval x| ≤ x^(2*k)*2^(4*k+3) := by
  have hx0 : 0 < x := by linarith
  rw [den_eval, triple, ← sum_range_reflect]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (k+1), x^(2*k)*2^d * (((2*k+1).choose j:ℚ)*(1/4)^j) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [show k-(k+1-1-j)=j by omega, ← vd_weight, mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b hb
      have hb' := mem_range.mp hb
      rw [← mul_assoc (x^_*_)]
      exact den_term _ _ _ _ _ (by omega) (by omega) _ hx
    _ ≤ x^(2*k)*2^d * (5/4:ℚ)^(2*k+1) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_le (by omega)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, show 4*k+3=d+(4*k+3-d) by omega, pow_add (2:ℚ) d]
      have he : (5/4:ℚ)^(2*k+1) ≤ 2^(k+1) := by
        rw [pow_succ, pow_mul, pow_succ (2:ℚ)]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) k)
          (by norm_num) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (he.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)) (by positivity)

lemma odd_bound (d k : ℕ) (hd : d ≤ 3*k+2) (x y : ℚ) (hx : 2^19 ≤ x)
    (hy : |y| ≤ x^d) :
    |2^(sc 2 (d+2*k)) * ((num (1/2) d k).eval x - y * (den (1/2) d k).eval x)| <
      x^(d+3*k+1) := by
  have hx0 : 0 < x := by linarith
  have hd' : sc 2 (d+2*k) ≤ 15*k+6 := by
    unfold sc
    have := v_le (d+2*k)
    omega
  have h₁ := num_bound d k x (by linarith)
  have h₂ := den_bound d k hd x (by linarith)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^(sc 2 (d+2*k)))]
  have h₃ : |y * (den (1/2) d k).eval x| ≤ x^d * (x^(2*k)*2^(4*k+3)) := by
    rw [abs_mul]; exact mul_le_mul hy h₂ (abs_nonneg _) (by positivity)
  refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_right₀ (by norm_num) hd')
    ((abs_sub _ _).trans (add_le_add h₁ h₃)) (abs_nonneg _) (by positivity)) ?_
  · have he : (2:ℚ)^(3*k+3) ≤ 2^(4*k+3) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← mul_assoc (x^d), ← pow_add, ← mul_add, mul_left_comm ((2:ℚ)^_)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add he (le_refl _)) (by positivity)) (by positivity)) ?_
    rw [← two_mul, ← pow_succ', ← pow_add,
      show d+3*k+1 = (d+2*k)+(k+1) by omega, pow_add x (d+2*k)]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_left₀ (by positivity) hx (k+1))) (by positivity)

lemma odd_exclude {p d k h : ℕ} (hp : p.Prime) (hx : 2^19 ≤ p) (hh : 0 < h)
    (hk : 3*k ≤ d) (hd : d ≤ 3*k+2)
    (he : (1-(p:ℚ))*(2^h)^2 = 1-p/2-(p:ℚ)^(2*d+1)/2) : False := by
  have hp2 : 2 < p := by omega
  have hx' : (2:ℚ)^19 ≤ p := by exact_mod_cast hx
  have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp2
  obtain ⟨y,hy,hs,hl⟩ := odd_local hp hp2 hk he
  have hyle : |y| ≤ (p:ℚ)^d := by
    rw [hy]
    by_contra! hgt
    have hg := pow_lt_pow_left₀ hgt (by positivity) (show 2 ≠ (0:ℕ) by norm_num)
    rw [pow_succ (p:ℚ) (2*d), mul_comm 2 d, pow_mul] at he
    have h₁ : (1:ℚ) ≤ ((p:ℚ)^d)^2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (2:ℚ) ≤ p by linarith)) (sub_nonneg.mpr h₁),
      mul_pos (sub_pos.mpr (show (1:ℚ) < p by linarith)) (sub_pos.mpr hg)]
  have hy₂ : Eqv y := by
    have h' : Even ((2:ℤ)^h) := Even.pow_of_ne_zero even_two hh.ne'
    rcases hs with rfl|rfl
    · exact ⟨(2:ℤ)^h, by simp,h'⟩
    · exact ⟨-((2:ℤ)^h), by simp,h'.neg⟩
  have hn := num_odd d k (Or.inr ⟨rfl,rfl⟩) (a := 1/2) (u := 2)
    (show Oq (p:ℚ) from ⟨p, by simp, by exact_mod_cast hp.odd_of_ne_two (by omega)⟩)
    Whole.one (by norm_num)
  have hw := den_whole d k (Or.inr ⟨rfl,rfl⟩) (a := 1/2) (u := 2) (Whole.nat p)
    Whole.one (by norm_num)
  simp only [div_one, one_pow, one_mul] at hn hw
  have heq := hn.sub (hy₂.mul hw)
  rw [mul_left_comm y, ← mul_sub] at heq
  obtain ⟨z,hz,hzo⟩ := heq
  have hw' := hl.mul (Whole.two.pow (sc 2 (d+2*k))).dy
  rw [mul_comm _ ((2:ℚ)^_), hz] at hw'
  have hdz := hw'.int hp hp2
  have hnz : 0 < z.natAbs := Int.natAbs_pos.mpr (by intro hz; rw [hz] at hzo; simp at hzo)
  have hsz := Nat.le_of_dvd hnz (Int.natAbs_dvd_natAbs.mpr hdz)
  have hb := odd_bound d k hd p y hx' hyle
  rw [hz] at hb
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at hsz
  have : (p:ℚ)^(d+3*k+1) ≤ |(z:ℚ)| := by
    have hs := Nat.cast_le (α := ℤ) |>.mpr hsz
    rw [Int.natCast_natAbs] at hs
    exact_mod_cast hs
  exact hb.not_ge this

end BinaryRepunit
end

/-! ## Convergence and the tail at the reciprocal of the base -/

noncomputable section
namespace BinaryRepunit
open Finset PowerSeries

def term (x : ℚ) (f : S) (i : ℕ) : ℝ := (↑(coeff i f):ℝ) * (x:ℝ)^i
def Conv (x : ℚ) (f : S) := Summable fun i ↦ ‖term x f i‖
def value (x : ℚ) (f : S) := ∑' i, term x f i

lemma term_mul (x : ℚ) (f g : S) (n : ℕ) : term x (f*g) n =
    ∑ i ∈ range (n+1), term x f i * term x g (n-i) := by
  unfold term
  rw [conv_cf, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Rat.cast_mul, mul_mul_mul_comm (↑(coeff i f) : ℝ) ((x:ℝ)^i), ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]

lemma conv_mul {x : ℚ} {f g : S} (hf : Conv x f) (hg : Conv x g) : Conv x (f*g) := by
  unfold Conv
  simp_rw [term_mul]
  exact summable_norm_sum_mul_range_of_summable_norm hf hg

lemma value_mul {x : ℚ} {f g : S} (hf : Conv x f) (hg : Conv x g) :
    value x (f*g) = value x f * value x g := by
  unfold value
  simp_rw [term_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg).symm

lemma term_poly_zero (x : ℚ) (f : Poly) : ∀ i ∉ range (f.natDegree+1), term x f i = 0 := by
  intro i hi
  simp only [mem_range] at hi
  simp [term, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
    (show f.natDegree < i by omega)]

lemma conv_poly (x : ℚ) (f : Poly) : Conv x f := by
  apply summable_of_ne_finset_zero (s := range (f.natDegree+1))
  intro i hi
  simp [term_poly_zero x f i hi]

lemma value_poly (x : ℚ) (f : Poly) : value x f = (↑(f.eval x):ℝ) := by
  rw [value, (hasSum_sum_of_ne_finset_zero (term_poly_zero x f)).tsum_eq,
    Polynomial.eval_eq_sum_range]
  simp only [term, Polynomial.coeff_coe, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow]

lemma cf_root_zero (i : ℕ) : coeff i (root 0) = (-1)^i * ch (-1/2) i := by
  rw [root, series_zero, one_mul, series_cf]

lemma conv_root {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x < 1) : Conv x (root 0) := by
  have h₀' : 0 ≤ (x:ℝ) := by exact_mod_cast h₀
  apply (summable_geometric_of_lt_one h₀' (by exact_mod_cast h₁)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
  intro i
  have h := ch_abs 0 i
  simp only [Nat.cast_zero, zero_sub, pow_zero, ← neg_div] at h
  unfold term
  rw [cf_root_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h₀' _),
    ← Rat.cast_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact mul_le_of_le_one_left (pow_nonneg h₀' _) (by exact_mod_cast h)

lemma value_root {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    0 ≤ value x (root 0) ∧ (1-(x:ℝ)) * value x (root 0)^2 = 1 := by
  constructor
  · apply tsum_nonneg
    intro i
    have h : 0 ≤ coeff i (root 0) := by
      rw [cf_root_zero]
      have hc := ch_half_neg i
      rw [show (-4:ℚ)=4*(-1) by norm_num, mul_pow, mul_assoc] at hc
      apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℚ)<4^i)
      rw [hc]; positivity
    exact mul_nonneg (Rat.cast_nonneg.mpr h) (pow_nonneg (Rat.cast_nonneg.mpr h₀) _)
  · have hc := conv_root h₀ h₁
    have he := congrArg (value x) (root_sq 0)
    rw [pow_two, value_mul (conv_poly _ _) (conv_mul hc hc), value_mul hc hc,
      value_poly, value_poly] at he
    simpa [lin, pow_two] using he

lemma negative_bound (k h : ℕ) : |ch (-(↑(h+1):ℚ)) k| ≤ (2:ℚ)^(h+k) := by
  rw [ch, Ring.choose_neg, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    show (↑(h+1):ℚ)+k-1=↑(h+k) by push_cast; ring, Ring.choose_natCast, Nat.abs_cast]
  exact_mod_cast Nat.choose_le_two_pow _ _

lemma tail_term {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) (d k i : ℕ) :
    ‖term x ((den 0 d k:S) * root 0) (i+(d+3*k+1))‖ ≤
      (2^(2*k)*(x:ℝ)^(d+3*k+1))*(1/2)^i := by
  have hx : (0:ℝ) ≤ x := by exact_mod_cast h₀
  have hl : (x:ℝ) ≤ 1/4 := by simpa using (Rat.cast_mono (K := ℝ) h₁)
  have ht : |coeff (i+(d+3*k+1)) ((den 0 d k:S) * root 0)| ≤
      (2:ℚ)^(i+k)*2^k := by
    rw [coeff_den_mul, aux, series_zero, one_mul, series_cf, abs_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul,
      show (↑(d+3*k):ℚ) - ↑(i+(d+3*k+1)) = -↑(i+1) by push_cast; ring]
    exact mul_le_mul (negative_bound k i) (ch_abs _ _) (abs_nonneg _) (by positivity)
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx _), ← Rat.cast_abs]
  refine (mul_le_mul_of_nonneg_right (Rat.cast_mono ht) (pow_nonneg hx _)).trans ?_
  push_cast
  have h₂ : (2*(x:ℝ))^i ≤ (1/2:ℝ)^i := pow_le_pow_left₀ (by positivity) (by linarith) i
  convert mul_le_mul_of_nonneg_left h₂
    (show (0:ℝ) ≤ 2^(2*k)*(x:ℝ)^(d+3*k+1) by positivity) using 1
  ring

lemma num_natDegree (a : ℚ) (d k : ℕ) : (num a d k).natDegree < d+3*k+1 := by
  apply Nat.lt_succ_of_le
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [cf_num, if_neg (by omega)]

lemma remainder {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) (d k : ℕ) :
    |(↑((num 0 d k).eval x):ℝ) - (↑((den 0 d k).eval x):ℝ) * value x (root 0)| ≤
    2^(2*k+1)*(x:ℝ)^(d+3*k+1) := by
  have hr := conv_root h₀ (show x < 1 by linarith)
  let f := (den 0 d k:S) * root 0
  have hf : Conv x f := conv_mul (conv_poly _ _) hr
  rw [← value_poly x (den 0 d k), ← value_mul (conv_poly _ _) hr, value,
    ← (Summable.of_norm hf).sum_add_tsum_nat_add (d+3*k+1)]
  have he : ∑ i ∈ range (d+3*k+1), term x f i = (↑((num 0 d k).eval x):ℝ) := by
    rw [Polynomial.eval_eq_sum_range' (num_natDegree _ _ _), Rat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [term, show coeff i f = _ from match_low _ _ _ _ (by
      have := mem_range.mp hi; omega), Rat.cast_mul, Rat.cast_pow]
  rw [he, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  have hs : Summable fun i ↦ ‖term x f (i+(d+3*k+1))‖ :=
    (summable_nat_add_iff _).mpr hf
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  have ht := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (2^(2*k)*(x:ℝ)^(d+3*k+1))
  refine (Summable.tsum_le_tsum (tail_term h₀ h₁ d k) hs ht).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  norm_num
  exact le_of_eq (by ring)

end BinaryRepunit
end

/-! ## The real estimate for the even exponent m -/

noncomputable section
namespace BinaryRepunit
open Finset PowerSeries

lemma den_zero_bound (d k : ℕ) (x : ℚ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    |(den 0 d k).eval x| ≤ 2^(d+3*k) := by
  have hc : (↑((d+3*k).choose k):ℚ) ≤ 2^(d+3*k) := by exact_mod_cast Nat.choose_le_two_pow _ _
  apply le_trans _ hc
  rw [← triple_nat, den_eval, triple, triple]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b hb
  have hb' := mem_range.mp hb
  have hc₁ := (ch_nonneg (k+1) b (by omega)).1
  have hc₂ := (ch_nonneg k (k-j-b) (by omega)).1
  have hc₃ := mul_nonneg (Nat.cast_nonneg (α := ℚ) ((d+k).choose j)) (mul_nonneg hc₁ hc₂)
  rw [ch_left, zero_mul, sub_zero, one_pow, one_mul, abs_mul, abs_of_nonneg hc₃, abs_pow,
    abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact mul_le_of_le_one_right hc₃ (pow_le_one₀ (sub_nonneg.mpr h₁) (by linarith))

lemma root_gap {x u f : ℝ} (d : ℕ) (hx : 0 ≤ x) (hx₁ : x ≤ 1/4)
    (hu : 0 ≤ u) (hf : 0 ≤ f) (he : (1-x)*u^2 = 1+(1-2*x)*x^(2*d))
    (he' : (1-x)*f^2=1) : |u-f| ≤ 2*x^(2*d) := by
  have h₁ : 1 ≤ f := by nlinarith [mul_nonneg hx (sq_nonneg f)]
  have h₂ : 1/2 ≤ (1-x)*(u+f) := by
    nlinarith [mul_le_mul (show 1/2 ≤ 1-x by linarith) (show 1 ≤ u+f by linarith)
      (by norm_num) (by linarith)]
  have h₃ : (1-x)*(u+f)*(u-f) = (1-2*x)*x^(2*d) := by
    linear_combination he - he'
  have h₄ : 0 ≤ u-f := nonneg_of_mul_nonneg_right
    (h₃.symm ▸ (mul_nonneg (show 0 ≤ 1-2*x by linarith) (pow_nonneg hx (2*d)))) (by linarith)
  rw [abs_of_nonneg h₄]
  nlinarith [mul_le_mul_of_nonneg_right h₂ h₄, mul_nonneg hx (pow_nonneg hx (2*d))]

lemma real_error {x : ℚ} (d k : ℕ) (hx : 0 ≤ x) (hx₁ : x ≤ 1/4) {u : ℝ} (hu : 0 ≤ u)
    (he : (1-(x:ℝ))*u^2 = 1+(1-2*(x:ℝ))*(x:ℝ)^(2*d)) :
    |(↑((num 0 d k).eval x):ℝ) - u*(↑((den 0 d k).eval x):ℝ)| ≤
      2^(2*k+1)*(x:ℝ)^(d+3*k+1) + 2^(d+3*k+1)*(x:ℝ)^(2*d) := by
  obtain ⟨hf,hf'⟩ := value_root hx (show x < 1 by linarith)
  have hgap := root_gap d (Rat.cast_nonneg.mpr hx) (by
    simpa using (Rat.cast_mono (K := ℝ) hx₁)) hu hf he hf'
  have hq := Rat.cast_mono (K := ℝ) (den_zero_bound d k x hx (by linarith))
  rw [Rat.cast_abs, Rat.cast_pow, Rat.cast_ofNat] at hq
  refine (abs_sub_le _ (↑((den 0 d k).eval x) * value x (root 0)) _).trans
    (add_le_add (remainder hx hx₁ _ _) ?_)
  rw [mul_comm u, ← mul_sub, abs_mul, abs_sub_comm, pow_succ (2:ℝ) (d+3*k), mul_assoc]
  exact mul_le_mul hq hgap (abs_nonneg _) (by positivity)

lemma cost {p : ℝ} (hp : 2^19 ≤ p) (r n a : ℕ) (h : a + 2 + 19*r ≤ 19*n) :
    2^a * p^r * (1/p)^n ≤ 1/4 := by
  have hp0 : 0 < p := by linarith
  have hr : r ≤ n := by omega
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = p^r * 2^(a+2) := by rw [pow_add]; ring
    _ ≤ p^r * (2^19)^(n-r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      rw [one_mul]
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity : (0:ℝ) ≤ 2^19) hp (n-r)) (pow_nonneg hp0.le r)
      rwa [← pow_add, Nat.add_sub_of_le hr] at ht

lemma even_bound {p : ℕ} (hp : 2^19 ≤ p) (d k : ℕ) (hk : 3*k ≤ d)
    (hk' : d ≤ 3*k+2) (hk₀ : 0 < k) {y : ℚ} (hy : 0 ≤ y)
    (he : ((p:ℚ)-1)*y^2=(p:ℚ)^(2*d+1)+p-2) :
    |2^sc 1 (d+2*k)*((p:ℚ)^(d+2*k)*(num 0 d k).eval (1/(p:ℚ)) -
      y*((p:ℚ)^(2*k)*(den 0 d k).eval (1/(p:ℚ))))| < 1 := by
  have hp' : (2:ℝ)^19 ≤ p := by exact_mod_cast hp
  have hp₁ : (4:ℚ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hp₀ : (0:ℝ) < p := by linarith
  have hy' : (0:ℝ) ≤ y := Rat.cast_nonneg.mpr hy
  have ht : ((p:ℝ)-1)*(y:ℝ)^2=(p:ℝ)^(2*d+1)+p-2 := by
    simpa using congrArg (Rat.cast : ℚ → ℝ) he
  have h₀ : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  have h₁ : (1:ℚ)/(p:ℚ) ≤ 1/4 := by gcongr
  have hr := real_error d k h₀ h₁
    (show 0 ≤ (y:ℝ)/(p:ℝ)^d by positivity) (by
      push_cast
      rw [div_pow (y:ℝ), ← pow_mul, mul_comm d 2, div_pow 1, one_pow]
      field_simp
      rw [pow_succ (p:ℝ) (2*d)] at ht
      linarith)
  push_cast at hr
  have hs : sc 1 (d+2*k) ≤ 2*(d+2*k) := by
    have := v_le (d+2*k)
    unfold sc; omega
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [show (p:ℝ)^(d+2*k) * (↑((num 0 d k).eval (1 / (p:ℚ))) : ℝ)
      - (y:ℝ)*((p:ℝ)^(2*k) * (↑((den 0 d k).eval (1 / (p:ℚ))) : ℝ)) =
      (p:ℝ)^(d+2*k)*((↑((num 0 d k).eval (1 / (p:ℚ))) : ℝ)
      - (y:ℝ)/(p:ℝ)^d * (↑((den 0 d k).eval (1 / (p:ℚ))) : ℝ)) by
        rw [pow_add]; field_simp, abs_mul, abs_mul, abs_of_pos (by positivity :
      (0:ℝ) < 2^sc 1 (d+2*k)), abs_of_pos (by positivity : (0:ℝ) < (p:ℝ)^(d+2*k))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
    (by positivity)) (by positivity)) ?_
  have ha := cost hp' (d+2*k) (d+3*k+1) (sc 1 (d+2*k)+(2*k+1)) (by omega)
  have hb := cost hp' (d+2*k) (2*d) (sc 1 (d+2*k)+(d+3*k+1)) (by omega)
  rw [pow_add (2:ℝ)] at ha hb
  linarith

lemma even_exclude {p d k h : ℕ} (hp : 2^19 ≤ p) (hh : 0 < h) (hk₀ : 0 < k)
    (hk : 3*k ≤ d) (hd : d ≤ 3*k+2)
    (he : ((p:ℚ)-1)*(2^h)^2=(p:ℚ)^(2*d+1)+p-2) : False := by
  have hn : (p:ℚ) ≠ 0 := by
    have : 0 < p := by omega
    positivity
  have h₁ := num_odd d k (Or.inl ⟨rfl,rfl⟩) (a := 0) (u := 1) Oq.one (Whole.nat p) hn
  have h₂ := den_whole d k (Or.inl ⟨rfl,rfl⟩) (a := 0) (u := 1) Whole.one (Whole.nat p) hn
  have h₃ : Eqv ((2:ℚ)^h) := ⟨(2:ℤ)^h, by simp, Even.pow_of_ne_zero even_two hh.ne'⟩
  have hz := h₁.sub (h₃.mul h₂)
  rw [mul_left_comm (2^h:ℚ), ← mul_sub] at hz
  obtain ⟨z,hz,ho⟩ := hz
  have hb := even_bound hp d k hk hd hk₀ (by positivity) he
  rw [hz] at hb
  have ha : |z| < (1:ℤ) := by exact_mod_cast hb
  rw [Int.odd_iff] at ho
  rw [abs_lt] at ha
  omega

end BinaryRepunit
end

/-! ## Finite tests and the packed table of residues -/

namespace FermatSieve

/-- Low byte of the repunit length, indexed by the base modulo 256.
This packed table is checked by `low_valid`. -/
def low (i : ℕ) := (13357767011069147465258727611569019919801462884188251696837987104434279816122265287225582786318044831488711048490453324232704042138442362459320774228137891 >>> (8*(i%64))) % 256

def tree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | n+1, i => tree f n i && tree f n (i + 2^n)

def modPow (p e m : ℕ) := (p^(e%256)%m * (p^256%m)^(e/256)) % m

def hit (p e m : ℕ) := (modPow p e (m*(p-1)) + p - 2) % (m*(p-1)) == 0

def liftOne (p e s : ℕ) := if hit p e (2*s) then e else e+s

def high (p e : ℕ) :=
  let u := liftOne p e 256
  let u := liftOne p u 512
  let u := liftOne p u 1024
  let u := liftOne p u 2048
  let u := liftOne p u 4096
  let u := liftOne p u 8192
  let u := liftOne p u 16384
  liftOne p u 32768

def check8 (p e : ℕ) : Bool :=
  let rhs := (p^e + p - 2) % 65535
  tree (fun j ↦ rhs != (p-1)*2^j % 65535) 4 0

def check16 (p e : ℕ) : Bool :=
  let rhs := (modPow p e 4294967295 + p - 2) % 4294967295
  tree (fun j ↦ rhs != (p-1)*2^j % 4294967295) 5 0

def cert (i : ℕ) : Bool :=
  let p := 5+4*i
  let e := low i
  if check8 p e then true else
    let a := high p e
    (a != 0) && hit p a 65536 && check16 p a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem low_valid : tree (fun i ↦ (low i != 0) && hit (5+4*i) (low i) 256) 6 0 = true := by
  decide +kernel

def baseCheck (i : ℕ) : Bool :=
  let p := 5+4*i
  let a := (p^(low i) + p - 2) % 257
  if a^16 % 257 == (p-1)^16 % 257 then
    tree (fun j ↦ cert (i+16448*j)) 3 0
  else true


end FermatSieve

/-! ## Uniqueness of the lifted length and the Fermat periods -/

namespace FermatSieve
open Finset

lemma tree_true {f : ℕ → Bool} {n i j : ℕ} (h : tree f n i = true)
    (hij : i ≤ j) (hji : j < i + 2^n) : f j = true := by
  induction n generalizing i with
  | zero =>
    have : j=i := by simp at hji; omega
    simpa [this, tree] using h
  | succ n ih =>
    rw [tree, Bool.and_eq_true] at h
    rw [pow_succ] at hji
    by_cases hs : j < i + 2^n
    · exact ih h.1 hij hs
    · exact ih h.2 (by omega) (by omega)

def R (p n : ℕ) := ∑ j ∈ range n, p^j

lemma R_add (p i j : ℕ) : R p (i+j) = R p i + p^i * R p j := by
  simp only [R, sum_range_add, pow_add, mul_sum]

lemma R_modeq {p q t : ℕ} (h : p ≡ q [MOD t]) (n : ℕ) :
    R p n ≡ R q n [MOD t] := by
  exact Nat.ModEq.sum (fun i _ ↦ h.pow i)

lemma R_one (n : ℕ) : R 1 n = n := by simp [R]

lemma R_cross {p : ℕ} (h : 1 < p) (n : ℕ) : (R p n+1)*(p-1) = p^n+p-2 := by
  have hs := geom_sum_mul_add (p-1) n
  rw [Nat.sub_add_cancel h.le] at hs
  rw [add_mul, one_mul, R]
  omega

lemma R_val {p : ℕ} (hp : p % 4 = 1) (k n : ℕ) (h : 2^k ∣ R p n) : 2^k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hd : 2 ∣ R p n := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) h
    have h₁ := R_modeq (show p ≡ 1 [MOD 2] by unfold Nat.ModEq; omega) n
    rw [R_one] at h₁
    have hn : 2 ∣ n := Nat.modEq_zero_iff_dvd.mp
      (h₁.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    obtain ⟨u,rfl⟩ := hn
    rw [two_mul, R_add, ← one_add_mul, pow_succ'] at h
    have hu : p^u % 4 = 1 := by
      have he := (show p ≡ 1 [MOD 4] by exact hp).pow u
      simpa [Nat.ModEq] using he
    have hw : ∃ w, 1+p^u=2*(2*w+1) := ⟨p^u/4,by omega⟩
    obtain ⟨w,hw⟩ := hw
    rw [hw, mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
    have hc : Nat.Coprime (2^k) (2*w+1) :=
      (Nat.coprime_two_left.mpr ⟨w,rfl⟩).pow_left _
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih _ (hc.dvd_of_dvd_mul_left h))

lemma R_mod_inj {p i j k : ℕ} (hp : p % 4 = 1)
    (h : R p i+1 ≡ R p j+1 [MOD 2^k]) : i ≡ j [MOD 2^k] := by
  wlog hle : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hs := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h
  rw [R_add] at hs
  have hd : 2^k ∣ p^i*R p u := by
    simpa only [Nat.add_sub_cancel_left] using
      ((Nat.modEq_iff_dvd' (show R p i ≤ R p i + p^i * R p u by omega)).mp hs)
  have hc : Nat.Coprime (2^k) (p^i) :=
    ((Nat.coprime_two_left.mpr (show Odd p by rw [Nat.odd_iff]; omega)).pow_left k).pow_right i
  apply (Nat.modEq_iff_dvd' (Nat.le_add_right i u)).mpr
  rw [Nat.add_sub_cancel_left]
  exact R_val hp k u (hc.dvd_of_dvd_mul_left hd)

lemma modPow_ok (p e t : ℕ) : modPow p e t ≡ p^e [MOD t] := by
  have h : p^(e%256)%t * (p^256%t)^(e/256) ≡ p^(e%256) * (p^256)^(e/256) [MOD t] :=
    Nat.ModEq.mul (Nat.mod_mod _ _) (Nat.ModEq.pow _ (Nat.mod_mod _ _))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div] at h
  exact (show modPow p e t ≡ p^(e%256)%t * (p^256%t)^(e/256) [MOD t] from
    Nat.mod_mod _ _).trans h

lemma hit_R {p e t : ℕ} (hp : 2 ≤ p) (h : hit p e t = true) : R p e+1 ≡ 0 [MOD t] := by
  rw [hit, beq_iff_eq] at h
  have h₁ : modPow p e (t*(p-1)) + p - 2 ≡ 0 [MOD t*(p-1)] := by
    rw [Nat.ModEq, Nat.zero_mod]
    exact h
  have h₂ := ((modPow_ok p e (t*(p-1))).add (Nat.ModEq.refl p)).sub
    (by omega : 2 ≤ _) (by omega) (Nat.ModEq.refl 2)
  apply Nat.ModEq.mul_right_cancel' (show p-1 ≠ 0 by omega)
  rw [R_cross hp e, zero_mul]
  exact h₂.symm.trans h₁

lemma low_ok {i n m : ℕ} (hm : 16 ≤ m)
    (he : R (5+4*i) n+1 = 2^m) : low i ≠ 0 ∧ n ≡ low i [MOD 256] := by
  have hn := tree_true low_valid (j := i%64) (by omega) (by omega)
  simp only [Bool.and_eq_true, bne_iff_ne] at hn
  have hc : low (i%64) = low i := by simp [low]
  rw [hc] at hn
  refine ⟨hn.1, R_mod_inj (k := 8) (p := 5+4*i) (by omega) ?_⟩
  rw [he]
  have hw : (5+4*(i%64)) ≡ 5+4*i [MOD 2^8] := by unfold Nat.ModEq; omega
  have hx := (R_modeq hw (low i)).add (Nat.ModEq.refl 1)
  exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 8 ≤ m))).trans
    ((hit_R (by omega) hn.2).symm.trans hx)

lemma pow_reduce {p q n e t : ℕ} (hq : q.Prime) (ht : q-1 ∣ t)
    (hn : 0 < n) (he : 0 < e) (h : n ≡ e [MOD t]) : p^n ≡ p^e [MOD q] := by
  by_cases hq' : q ∣ p
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow hq' hn.ne')).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow hq' he.ne')).symm
  have hw := Nat.ModEq.pow_card_sub_one_eq_one hq
    (Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr hq'))
  have h₁ (i : ℕ) : p^i ≡ p^(i%(q-1)) [MOD q] := by
    have hs := (hw.pow (i/(q-1))).mul_left (p^(i%(q-1)))
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hs
    exact hs
  have hh : n%(q-1)=e%(q-1) := h.of_dvd ht
  exact (h₁ n).trans (hh.symm ▸ (h₁ e).symm)

lemma period8 {p n e : ℕ} (hn : 0 < n) (he : 0 < e) (h : n ≡ e [MOD 256]) :
    p^n ≡ p^e [MOD 65535] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 255 257)).mp
  refine ⟨?_,pow_reduce (by norm_num) (by decide) hn he h⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 17)).mp
  refine ⟨?_,pow_reduce (by norm_num) (by decide) hn he h⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 5)).mp
  exact ⟨pow_reduce (by decide) (by decide) hn he h, pow_reduce (by decide) (by decide) hn he h⟩

set_option maxRecDepth 4096 in
lemma period16 {p n e : ℕ} (hn : 0 < n) (he : 0 < e) (h : n ≡ e [MOD 65536]) :
    p^n ≡ p^e [MOD 4294967295] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 65535 65537)).mp
  exact ⟨period8 hn he (h.of_dvd (by decide)),pow_reduce (by norm_num) (by decide) hn he h⟩

end FermatSieve

/-! ## Verification of the finite tests -/

namespace FermatSieve

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block0 : tree baseCheck 11 0 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block1 : tree baseCheck 11 2048 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block2 : tree baseCheck 11 4096 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block3 : tree baseCheck 11 6144 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block4 : tree baseCheck 11 8192 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block5 : tree baseCheck 11 10240 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block6 : tree baseCheck 11 12288 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block7 : tree baseCheck 11 14336 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block8 : tree baseCheck 6 16384 = true := by decide +kernel

lemma base_true (i : ℕ) (hi : i < 16448) : baseCheck i = true := by
  by_cases h0 : i < 2048
  · exact tree_true block0 (by omega) (by omega)
  by_cases h1 : i < 4096
  · exact tree_true block1 (by omega) (by omega)
  by_cases h2 : i < 6144
  · exact tree_true block2 (by omega) (by omega)
  by_cases h3 : i < 8192
  · exact tree_true block3 (by omega) (by omega)
  by_cases h4 : i < 10240
  · exact tree_true block4 (by omega) (by omega)
  by_cases h5 : i < 12288
  · exact tree_true block5 (by omega) (by omega)
  by_cases h6 : i < 14336
  · exact tree_true block6 (by omega) (by omega)
  by_cases h7 : i < 16384
  · exact tree_true block7 (by omega) (by omega)
  exact tree_true block8 (by omega) (by omega)

end FermatSieve

/-! ## Soundness of the finite sieve -/

namespace FermatSieve

lemma two_reduce {q t : ℕ} (hw : 2^t ≡ 1 [MOD q]) (m : ℕ) :
    2^m ≡ 2^(m%t) [MOD q] := by
  have hs := (hw.pow (m/t)).mul_left (2^(m%t))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hs
  exact hs

lemma cross_mod {p n m q u : ℕ} (hp : 2 ≤ p)
    (he : R p n+1 = 2^m) (h : u ≡ p^n [MOD q]) : u+p-2 ≡ (p-1)*2^m [MOD q] := by
  have hc := (h.add (Nat.ModEq.refl p)).sub (by omega : 2 ≤ _) (by omega) (Nat.ModEq.refl 2)
  rw [← R_cross hp n, he, mul_comm (2^m)] at hc
  exact hc

lemma reject {p n m i : ℕ} (hp : 2 ≤ p) (hn : 0 < n)
    (hm : 16 ≤ m) (h₄ : p % 4 = 1) (he : R p n+1 = 2^m)
    (hl : low i ≠ 0 ∧ n ≡ low i [MOD 256])
    (hc : (if check8 p (low i) then true else
      let a := high p (low i)
      (a != 0) && hit p a 65536 && check16 p a) = true) : False := by
  split at hc
  · rename_i h
    unfold check8 at h
    have hh := tree_true h (j := m%16) (by omega) (by omega)
    rw [bne_iff_ne] at hh
    exact hh ((cross_mod hp he (period8 hn (Nat.pos_of_ne_zero hl.1) hl.2).symm).trans
      ((two_reduce (by decide : 2^16 ≡ 1 [MOD 65535]) m).mul_left _))
  · let a := high p (low i)
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    have ha : a ≠ 0 := hc.1.1
    have hb : n ≡ a [MOD 65536] := by
      apply R_mod_inj (k:=16) h₄
      rw [he]
      exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hm)).trans (hit_R hp hc.1.2).symm
    have h := hc.2
    unfold check16 at h
    have hh := tree_true h (j := m%32) (by omega) (by omega)
    rw [bne_iff_ne] at hh
    have hu := (modPow_ok p a 4294967295).trans (period16 hn (Nat.pos_of_ne_zero ha) hb).symm
    exact hh ((cross_mod hp he hu).trans
      ((two_reduce (by decide : 2^32 ≡ 1 [MOD 4294967295]) m).mul_left _))

lemma prefilter {p q n m u : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : 0 < n)
    (he : R p n+1 = 2^m) (hu : u ≠ 0 ∧ n ≡ u [MOD 256]) (h : p ≡ q [MOD 257]) :
    ((q^u + q - 2) % 257)^16 % 257 = (q-1)^16 % 257 := by
  have ht := (h.symm.pow u).add h.symm
  have hx := ht.sub (by omega : 2 ≤ _) (by omega) (Nat.ModEq.refl 2)
  have hy : p^n ≡ p^u [MOD 257] := (period8 hn (Nat.pos_of_ne_zero hu.1) hu.2).of_dvd (by decide)
  have hz := (hx.trans (cross_mod hp he hy.symm)).pow 16
  rw [mul_pow] at hz
  have hw := (show 2^16 ≡ 1 [MOD 257] by decide).pow m
  rw [← pow_mul, mul_comm 16, pow_mul, one_pow] at hw
  have hm₁ := (h.sub (by omega : 1 ≤ _) (by omega) (Nat.ModEq.refl 1)).pow 16
  have hs := hz.trans (hm₁.mul hw)
  rw [mul_one] at hs
  rw [← Nat.pow_mod]
  exact hs

lemma check_all {i j n m : ℕ} (hi : i < 16448) (hj : j < 8) (hn : 0 < n) (hm : 16 ≤ m)
    (he : R (5+4*(i+16448*j)) n+1 = 2^m) : False := by
  have hl := low_ok hm he
  have heq : low (i+16448*j) = low i := by
    unfold low
    rw [show (i+16448*j)%64 = i%64 by omega]
  have hu := hl
  rw [heq] at hu
  have hc := prefilter (q:=5+4*i) (by omega) (by omega) hn he hu
    (by unfold Nat.ModEq; omega)
  have hb := base_true i hi
  simp only [baseCheck, hc, beq_self_eq_true, if_true] at hb
  exact reject (by omega) hn hm (by omega) he hl (tree_true hb (j:=j) (by omega) (by omega))

lemma sieve {p m n : ℕ} (hp : 5 ≤ p) (h₄ : p % 4 = 1) (hs : p < 2^19)
    (hn : 0 < n) (hm : 16 ≤ m) (he : R p n+1 = 2^m) : False := by
  let t := (p-5)/4
  have ht : p = 5+4*(t%16448 + 16448*(t/16448)) := by
    rw [Nat.mod_add_div]
    unfold t
    omega
  rw [ht] at he
  exact check_all (by omega) (by unfold t; omega) hn hm he

end FermatSieve

/-! ## Elementary reductions and conclusion -/

namespace FermatSieve
open Finset

lemma leading (p e : ℕ) : p^e ≤ R p (e+1) := by
  rw [R, sum_range_succ]
  omega

lemma R_three {p : ℕ} (hp : p%4=3) (d : ℕ) : R p (2*d+1) % 4 = 1 := by
  induction d with
  | zero => simp [R]
  | succ d ih =>
    rw [show 2*(d+1)+1 = (2*d+1)+2 by omega, R_add]
    have h : 4 ∣ R p 2 := by
      simp only [R, sum_range_succ, sum_range_zero, pow_zero, pow_one]
      omega
    have : 4 ∣ p^(2*d+1)*R p 2 := dvd_mul_of_dvd_right h _
    omega

lemma small_m {p d m : ℕ} (hp : 5 ≤ p) (h₄ : p%4=1) (hd : 3 ≤ d)
    (he : R p (2*d+1)+1=2^m) : 16 ≤ m := by
  by_contra! hs
  have hm : 2^m ≤ (2:ℕ)^15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : p^(2*d) < (2:ℕ)^15 := by
    have := leading p (2*d)
    omega
  have hp₁ : p = 5 := by
    by_contra h
    have hh : (7:ℕ)^6 ≤ p^(2*d) := by
      exact (Nat.pow_le_pow_left (by omega) 6).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  subst p
  have hd₁ : d = 3 := by
    by_contra h
    have hh : (5:ℕ)^8 ≤ 5^(2*d) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  subst d
  have hv : R 5 (2*3+1) + 1 = 19532 := by
    norm_num [R, sum_range_succ]
  by_cases ht : m ≤ 14
  · have := Nat.pow_le_pow_right (n:=2) (by decide) ht
    omega
  · have hm' : m = 15 := by omega
    subst m
    omega

lemma large_p {p d m : ℕ} (hp : p.Prime) (hx : 2^19 ≤ p) (hd : 3 ≤ d)
    (hm : 16 ≤ m) (he : R p (2*d+1)+1 = 2^m) : False := by
  have hb := R_cross hp.one_lt (2*d+1)
  rw [he, mul_comm (2^m)] at hb
  have hc : ((p:ℚ)-1)*2^m = (p:ℚ)^(2*d+1)+p-2 := by
    have h := congrArg (fun x : ℕ ↦ (x:ℚ)) hb
    rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub (by omega)] at h
    push_cast at h
    exact h
  let k := d/3
  have hk : 0 < k := by unfold k; omega
  have hk₁ : 3*k ≤ d := by unfold k; omega
  have hk₂ : d ≤ 3*k+2 := by unfold k; omega
  let h := m/2
  have hh : 0 < h := by unfold h; omega
  by_cases hv : m = h*2
  · rw [hv, pow_mul] at hc
    exact BinaryRepunit.even_exclude hx hh hk hk₁ hk₂ hc
  · have ho : m = h*2+1 := by unfold h at *; omega
    rw [ho, pow_succ, pow_mul] at hc
    apply BinaryRepunit.odd_exclude hp hx hh hk₁ hk₂
    linarith

lemma finish {p e m : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hs : ArithmeticFunction.sigma 1 (p ^ e) = 2 ^ m - 1) : p^e = 25 := by
  by_cases he₂ : e=2
  · subst e
    rw [OMArn202274H1.solve p m hp ho hs]
    decide
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
  change R p (e+1) = 2^m-1 at hs
  have h₁ := hp.two_le
  have h₂ := Nat.odd_iff.mp ho
  have hR : p ≤ R p (e+1) := (Nat.le_self_pow he.ne' p).trans (leading p e)
  have h : R p (e+1)+1 = 2^m := by omega
  have hm : 2 ≤ m := by
    by_contra! hh
    interval_cases m <;> norm_num at h <;> omega
  have hm₄ : 4 ∣ 2^m := pow_dvd_pow 2 hm
  have hw := R_modeq (show p ≡ 1 [MOD 2] by exact h₂) (e+1)
  rw [R_one, Nat.ModEq] at hw
  obtain ⟨d,hd⟩ : ∃ d, e=2*d := ⟨e/2, by omega⟩
  subst e
  have hp₄ : p%4=1 := by
    by_contra hbad
    have := R_three (p:=p) (by omega) d
    omega
  have h₄ := R_modeq (show p ≡ 1 [MOD 4] by exact hp₄) (2*d+1)
  rw [R_one, Nat.ModEq] at h₄
  have hd : 3 ≤ d := by omega
  have hp₅ : 5 ≤ p := by omega
  have hm₁ := small_m hp₅ hp₄ hd h
  exfalso
  rcases lt_or_ge p (2^19) with hx|hx
  · exact sieve hp₅ hp₄ hx (by omega) hm₁ h
  · exact large_p hp hx hd hm₁ h

end FermatSieve

theorem OMA.solution : type_of% @OMA.S_oeis_a202274.main := by
  intro p e m hp ho he hs
  exact FermatSieve.finish hp ho he hs
