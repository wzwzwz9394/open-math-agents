import OMAStatements.S_oeis_a272817

-- Reduction oeis-a272817.R1 of OEIS A272817: distance from the n-th highly composite number to the nearest prime or square.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a272817_R1

open OMA.S_oeis_a272817

/-- **Structure and indexing of highly composite numbers beyond 36.**
There are infinitely many highly composite numbers, the first seven are `1, 2, 4, 6, 12, 24, 36`,
and every highly composite number `h ≥ 12` is divisible by `12`. Consequently, for every `n > 7`,
`Nat.nth IsHighlyComposite (n - 1)` is a highly composite number at least `48` and divisible by `12`.

This half is elementary and provable without any open input:
1. Infinitude follows by taking, for each `N`, the minimal `h` whose divisor count strictly
   exceeds the maximum over `1 ≤ k ≤ N` (which exists since `2^r` has `r + 1` divisors).
2. Direct divisor-count verification up to `48` pins down the first seven terms
   `1, 2, 4, 6, 12, 24, 36`, giving `48 ≤ Nat.nth IsHighlyComposite (n - 1)` for `n > 7`.
3. Ramanujan's elementary prime-replacement argument shows every highly composite `h ≥ 12`
   satisfies `2 ∣ h`, `3 ∣ h`, and `4 ∣ h`, hence `12 ∣ h`. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n →
    IsHighlyComposite (Nat.nth IsHighlyComposite (n - 1)) ∧
    48 ≤ Nat.nth IsHighlyComposite (n - 1) ∧
    12 ∣ Nat.nth IsHighlyComposite (n - 1)

/-- **Non-squareness and primality of the nearest prime-or-square distance for `h ≥ 48`.**
For every highly composite number `h ≥ 48` with `12 ∣ h`:
1. `h` is not a perfect square (ruling out distance `0`, since `12 ∣ h` and `48 ≤ h` already
   exclude primality), and
2. No composite `k ≥ 4` can be the minimal distance from `h` to a prime or square: whenever
   `h + k` or `h - k` is a prime or square, some strictly smaller `j < k` already witnesses a
   prime or square at `h + j` or `h - j`.

Given `H1`, this hypothesis is equivalent to the conjecture while completely eliminating both
`Nat.nth` and `sInf`, isolating the open prime-and-square gap content cleanly. -/
def H2 : Prop :=
  ∀ h : ℕ, IsHighlyComposite h → 48 ≤ h → 12 ∣ h →
    ¬ IsSquare h ∧
    ∀ k : ℕ, 4 ≤ k → ¬ k.Prime →
      (PrimeOrSquare (h + k) ∨ (k ≤ h ∧ PrimeOrSquare (h - k))) →
      ∃ j : ℕ, j < k ∧ (PrimeOrSquare (h + j) ∨ (j ≤ h ∧ PrimeOrSquare (h - j)))

lemma dist_mem (h : ℕ) :
    PrimeOrSquare (h + S_oeis_a272817.dist h) ∨
      (S_oeis_a272817.dist h ≤ h ∧ PrimeOrSquare (h - S_oeis_a272817.dist h)) := by
  have hne : {k : ℕ | PrimeOrSquare (h + k) ∨ (k ≤ h ∧ PrimeOrSquare (h - k))}.Nonempty := by
    refine ⟨h, Or.inr ⟨le_rfl, Or.inr ⟨0, ?_⟩⟩⟩
    rw [Nat.sub_self]
  exact Nat.sInf_mem hne

lemma not_prime_of_twelve_dvd {h : ℕ} (h48 : 48 ≤ h) (h12 : 12 ∣ h) : ¬ h.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 12 h12 with h1 | h2
  · omega
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272817.main := by
  intro h1 h2 n hn
  obtain ⟨hhc, h48, h12⟩ := h1 n hn
  set h := Nat.nth IsHighlyComposite (n - 1)
  obtain ⟨hnsq, hcomp⟩ := h2 h hhc h48 h12
  change S_oeis_a272817.dist h = 1 ∨ (S_oeis_a272817.dist h).Prime
  have hmem : PrimeOrSquare (h + S_oeis_a272817.dist h) ∨
      (S_oeis_a272817.dist h ≤ h ∧ PrimeOrSquare (h - S_oeis_a272817.dist h)) :=
    dist_mem h
  by_cases hk0 : S_oeis_a272817.dist h = 0
  · rw [hk0] at hmem
    have hps : PrimeOrSquare h := by
      rcases hmem with hpos | ⟨_, hneg⟩
      · rw [Nat.add_zero] at hpos
        exact hpos
      · rw [Nat.sub_zero] at hneg
        exact hneg
    rcases hps with hp | hsq
    · exact False.elim (not_prime_of_twelve_dvd h48 h12 hp)
    · exact False.elim (hnsq hsq)
  by_cases hk1 : S_oeis_a272817.dist h = 1
  · exact Or.inl hk1
  by_cases hk2 : S_oeis_a272817.dist h = 2
  · rw [hk2]
    exact Or.inr Nat.prime_two
  by_cases hk3 : S_oeis_a272817.dist h = 3
  · rw [hk3]
    exact Or.inr Nat.prime_three
  right
  by_contra hnp
  have hk4 : 4 ≤ S_oeis_a272817.dist h := by omega
  obtain ⟨j, hjlt, hjmem⟩ := hcomp (S_oeis_a272817.dist h) hk4 hnp hmem
  have hle : S_oeis_a272817.dist h ≤ j :=
    Nat.sInf_le (s := {k : ℕ | PrimeOrSquare (h + k) ∨ (k ≤ h ∧ PrimeOrSquare (h - k))}) hjmem
  omega

end OMA.R_oeis_a272817_R1
