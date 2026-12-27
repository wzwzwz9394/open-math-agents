import OMAStatements.S_oeis_a334543

-- Reduction oeis-a334543.R1 of A334543: First occurrences of gaps between primes 6k - 1: gap sizes.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a334543_R1

open OMA.S_oeis_a334543

/-- **The covering construction.** For each `k ≥ 1` there is an arithmetic
progression `r mod M` that is admissible for the pair `(n, n + 6k)` - it meets
`5 mod 6`, and both `r` and `r + 6k` are coprime to `M` - and along which every
intermediate term `n + 6j`, `1 ≤ j < k`, is composite.

This step needs no unproved input: take distinct primes `q₁, …, q_{k-1}`, all
larger than `6k`, put `M = 6 q₁ ⋯ q_{k-1}` and solve `r ≡ 5 (mod 6)`,
`r ≡ -6j (mod qⱼ)` by the Chinese remainder theorem. Then `qⱼ ∣ n + 6j` for every
`n ≡ r (mod M)`, and `n + 6j > M > qⱼ` makes it composite. The two coprimality
conditions hold because `qᵢ ∤ 6i` and `qᵢ ∤ 6(k - i)` for `0 < i < k`, the sizes
being below `qᵢ`. So this hypothesis is elementary, finite work. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ M r : ℕ, 0 < M ∧ 6 ∣ M ∧ r % 6 = 5 ∧ Nat.Coprime r M ∧ Nat.Coprime (r + 6 * k) M ∧
      ∀ n : ℕ, M ≤ n → n % M = r % M →
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (n + 6 * j).Prime

/-- **Primes in the admissible pattern.** Along any progression `r mod M` that is
admissible in the sense of `H1`, the pair `(n, n + 6k)` is prime for some
arbitrarily large `n`.

This is the unproved input, a Dickson / Hardy-Littlewood statement for the
2-tuple `{0, 6k}` restricted to a progression: the tuple is admissible for every
prime `q` (for `q = 2` and `q = 3` because `r ≡ 5 mod 6`, for `q ∣ M` by the two
coprimality hypotheses, and for every other `q` because two residues cannot cover
`q ≥ 5` classes), so the conjectured asymptotic predicts infinitely many such
`n`. Even the single case `k = 1`, where it asks for infinitely many pairs of
primes differing by `6` inside a progression, is open - it contains the sexy
prime conjecture - so this is where the whole difficulty of A334543 is
concentrated. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ M r : ℕ, 0 < M → 6 ∣ M → r % 6 = 5 →
    Nat.Coprime r M → Nat.Coprime (r + 6 * k) M →
    ∃ n : ℕ, M ≤ n ∧ n % M = r % M ∧ n.Prime ∧ (n + 6 * k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334543.main := by
  intro h1 h2
  ext g
  constructor
  · -- every gap between consecutive primes ≡ 5 mod 6 is a positive multiple of 6
    rintro ⟨p, q, ⟨hp, hq, hp6, hq6, hpq, -⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  · -- every positive multiple of 6 is such a gap
    rintro ⟨hg0, k, rfl⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨M, r, hM, hM6, hr6, hcop, hcop', hcomp⟩ := h1 k hk
    obtain ⟨n, hnM, hnr, hn, hn'⟩ := h2 k hk M r hM hM6 hr6 hcop hcop'
    have hn6 : n % 6 = 5 := by
      have h1' : n % M % 6 = n % 6 := Nat.mod_mod_of_dvd n hM6
      have h2' : r % M % 6 = r % 6 := Nat.mod_mod_of_dvd r hM6
      rw [← h1', hnr, h2', hr6]
    refine ⟨n, n + 6 * k, ⟨hn, hn', hn6, by omega, by omega, ?_⟩, by omega⟩
    intro m hm1 hm2 hmp hm6
    obtain ⟨j, hj⟩ : ∃ j : ℕ, m = n + 6 * j := ⟨(m - n) / 6, by omega⟩
    exact hcomp n hnM hnr j (by omega) (by omega) (hj ▸ hmp)

end OMA.R_oeis_a334543_R1
