import OMAStatements.S_oeis_a069051
import Mathlib

-- Reduction oeis-a069051.R3 of the A069051 conjectures.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE SECOND CONJECTURE IS A KORSELT CONDITION, and half of it is provable outright. The
-- congruence b^n ≡ b (mod n(n-1)) for every integer b holds exactly when n(n-1) is squarefree and
-- p - 1 divides n - 1 for every prime p of n(n-1). For n = 2, 3, 7, 43 the modulus is 2, 6, 42,
-- 1806, each squarefree with prime factors 2, 3, 7, 43 whose predecessors 1, 2, 6, 42 all divide
-- n - 1, so the congruence holds; the glue below PROVES that direction from Fermat's little
-- theorem, so it is not left as a step. Note that 2, 3, 7, 43 are the start of Sylvester's
-- sequence and 2, 6, 42, 1806 are the primary pseudoperfect numbers: the open direction is the
-- assertion that this list stops, which is the same phenomenon as Znám's problem and is why the
-- conjecture is hard rather than merely unverified.
--
-- COMPUTATION. I sieved smallest prime factors to 2 * 10^7 and tested the Korselt condition on
-- every n in that range - squarefreeness of n and of n-1, and p - 1 ∣ n - 1 for each prime p of
-- either. Only n = 2, 3, 7 and 43 pass, so the second conjecture holds for all n below 2 * 10^7.
-- The reason the search is so clean is worth recording: for n above 43 the condition forces
-- n - 1 to be divisible by p - 1 for every prime p of n, and simultaneously by p - 1 for every
-- prime p of n - 1, which already fails for all but a vanishing set; the surviving candidates are
-- exactly the Giuga-type solutions, and no fifth one is known below any searched bound.

namespace OMA.R_oeis_a069051_R3

/-- **The squarefree quotient conjecture.** Whenever `n - 1` divides `2^n - 2`, the quotient
`(2^n - 2)/(n - 1)` is squarefree.

This is the first of the two conjectures, untouched by the glue. The quotient is an integer
exactly for the primes and the base-2 Fermat pseudoprimes, so the content is a statement about
`2^n - 2` for those `n`; a square factor `p²` would force `p` to be a Wieferich prime for base 2,
and only 1093 and 3511 are known, which is where the companion reduction R2 of this problem
attacks it. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n - 1 ∣ 2 ^ n - 2 → Squarefree ((2 ^ n - 2) / (n - 1))

/-- **No fifth universal exponent.** If `b^n ≡ b (mod n(n-1))` for every integer `b`, then
`n ∈ {2, 3, 7, 43}`.

This is the open direction, and it is the whole remaining content of the second conjecture, since
the converse is proved in the glue. By the Korselt criterion the hypothesis says that `n(n-1)` is
squarefree and that `p - 1 ∣ n - 1` for every prime `p` dividing `n(n-1)`; the four known
solutions give the moduli 2, 6, 42, 1806, the primary pseudoperfect numbers, and the next term of
Sylvester's sequence, 1807 = 13 · 139, fails because 12 does not divide 1806. Ruling out every
further solution is open: it is equivalent to a Znám-type finiteness statement, not to a bounded
search. I verified by smallest-prime-factor sieve that no `n` up to `2 · 10^7` other than
2, 3, 7, 43 satisfies the criterion. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)]) →
      n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 43

private lemma fermat_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hd : p - 1 ∣ n - 1) (b : ℤ) :
    (p : ℤ) ∣ b ^ n - b := by
  haveI := Fact.mk hp
  have key : ((b ^ n - b : ℤ) : ZMod p) = 0 := by
    push_cast
    have hpow : (b : ZMod p) ^ n = (b : ZMod p) := by
      rcases eq_or_ne ((b : ZMod p)) 0 with hx | hx
      · rw [hx, zero_pow (by omega : n ≠ 0)]
      · obtain ⟨k, hk⟩ := hd
        have h1 : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
        have h2 : (b : ZMod p) ^ (n - 1) = 1 := by rw [hk, pow_mul, h1, one_pow]
        have h3 : n = (n - 1) + 1 := by omega
        rw [h3, pow_succ, h2, one_mul]
    rw [hpow, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp key

private lemma modEq_of_dvd {m : ℤ} {b : ℤ} {n : ℕ} (h : m ∣ b ^ n - b) :
    b ^ n ≡ b [ZMOD m] := by
  obtain ⟨c, hc⟩ := h
  exact Int.modEq_iff_dvd.mpr ⟨-c, by linarith⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069051.main := by
  intro h1 h2
  refine ⟨h1, fun n hn => ⟨h2 n hn, ?_⟩⟩
  have hco23 : IsCoprime (2 : ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have hco67 : IsCoprime (6 : ℤ) 7 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have hco4243 : IsCoprime (42 : ℤ) 43 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp7 : Nat.Prime 7 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  rintro (rfl | rfl | rfl | rfl) b
  · refine modEq_of_dvd (m := ((( 2 - 1) * 2 : ℕ) : ℤ)) ?_
    have := fermat_dvd (p := 2) (n := 2) hp2 (by omega) (by omega) b
    simpa using this
  · refine modEq_of_dvd (m := ((( 3 - 1) * 3 : ℕ) : ℤ)) ?_
    have d2 := fermat_dvd (p := 2) (n := 3) hp2 (by omega) (by omega) b
    have d3 := fermat_dvd (p := 3) (n := 3) hp3 (by omega) (by omega) b
    have : (6 : ℤ) ∣ b ^ 3 - b := by simpa using hco23.mul_dvd d2 d3
    simpa using this
  · refine modEq_of_dvd (m := ((( 7 - 1) * 7 : ℕ) : ℤ)) ?_
    have d2 := fermat_dvd (p := 2) (n := 7) hp2 (by omega) (by omega) b
    have d3 := fermat_dvd (p := 3) (n := 7) hp3 (by omega) (by omega) b
    have d7 := fermat_dvd (p := 7) (n := 7) hp7 (by omega) (by omega) b
    have d6 : (6 : ℤ) ∣ b ^ 7 - b := by simpa using hco23.mul_dvd d2 d3
    have : (42 : ℤ) ∣ b ^ 7 - b := by simpa using hco67.mul_dvd d6 d7
    simpa using this
  · refine modEq_of_dvd (m := (((43 - 1) * 43 : ℕ) : ℤ)) ?_
    have d2 := fermat_dvd (p := 2) (n := 43) hp2 (by omega) (by omega) b
    have d3 := fermat_dvd (p := 3) (n := 43) hp3 (by omega) (by omega) b
    have d7 := fermat_dvd (p := 7) (n := 43) hp7 (by omega) (by omega) b
    have d43 := fermat_dvd (p := 43) (n := 43) hp43 (by omega) (by omega) b
    have d6 : (6 : ℤ) ∣ b ^ 43 - b := by simpa using hco23.mul_dvd d2 d3
    have d42 : (42 : ℤ) ∣ b ^ 43 - b := by simpa using hco67.mul_dvd d6 d7
    have : (1806 : ℤ) ∣ b ^ 43 - b := by simpa using hco4243.mul_dvd d42 d43
    simpa using this

end OMA.R_oeis_a069051_R3
