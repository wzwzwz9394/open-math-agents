import OMAStatements.S_oeis_a174162

-- Reduction oeis-a174162.R1 of A174162
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a174162_R1

open OMA.S_oeis_a174162

/-- **The greedy step never fails, and the terms are distinct primes.** Every
term `a n` with `n ≥ 1` is prime, and distinct indices give distinct terms.

This is the routine half, and it is provable without any open input. The point is
that the defining sets are nonempty, after which `Nat.sInf_mem` delivers all the
required properties at once. Nonemptiness of the `k`-set for a history `l` with
head `h`: pick any prime `p` larger than `h` and than every entry of `l`. Then
`p` is odd and `p ∤ h`, so `2h` is invertible mod `p`, and any `k ≥ 1` with
`k ≡ -(2h)⁻¹ (mod p)` makes `p ∣ 2kh + 1` while `p ∉ l`. Hence `kmin l` is a
genuine minimum, the set defining `next l` contains that same `p`, so `next l`
is a prime not in `l` - which gives primality and, by an induction showing
`terms m = [a (m+1), …, a 1]`, the `Nodup` property behind injectivity. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n).Prime) ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- **Every prime appears.** Surjectivity of `a` onto the primes: the greedy
process never skips a prime forever.

This is open. A prime `q` is used only when it divides some `2 k a(n-1) + 1` and
no smaller `k` offers an unused prime, so missing `q` forever means that at every
stage some competitor prime divides a smaller `2 k a(n-1) + 1`. Ruling that out
needs control of the least prime factor of the arithmetic progression
`2 k a(n-1) + 1` in `k`, uniformly over the (rapidly growing, essentially
uncontrolled) terms `a(n-1)` - a Linnik-type problem with a moving modulus. -/
def H2 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime}

/-- **Every multiplier occurs.** Each `j ≥ 1` is the minimal `k` at some stage.

Also open, and independent of `H2`: it asks that the greedy multiplier takes every
value, i.e. that for each `j` there is a stage where all of `k = 1, …, j-1` fail
to produce an unused prime but `k = j` succeeds. Failure at `k` means every prime
factor of `2 k a(n-1) + 1` has already been used, which is a statement about the
factorisations of `j - 1` specific integers simultaneously; no technique controls
such a conjunction. -/
def H3 : Prop := ∀ j : ℕ, 1 ≤ j → ∃ n : ℕ, 2 ≤ n ∧ k n = j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a174162.main := by
  intro h1 h2 h3
  exact ⟨⟨fun n hn => h1.1 n hn, h1.2, h2⟩, h3⟩

end OMA.R_oeis_a174162_R1
