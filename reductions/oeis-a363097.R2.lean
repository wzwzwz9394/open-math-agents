import OMAStatements.S_oeis_a363097

-- Reduction oeis-a363097.R2 of A363097: a(0) = 1, a(n) = n + phi(a(n-1)).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a363097_R2

open OMA.S_oeis_a363097

private lemma a_pos : ∀ n : ℕ, 0 < a n
  | 0 => by simp [a]
  | n + 1 => by simp [a]

private lemma succ_le_a : ∀ n : ℕ, 0 < n → n + 1 ≤ a n
  | 0, h => absurd h (lt_irrefl 0)
  | n + 1, _ => by
    have := Nat.totient_pos.mpr (a_pos n)
    simp only [a]
    omega

/-- For even `m`, `2 φ(m) ≤ m`. -/
private lemma two_totient_le {m : ℕ} (hm : Even m) : 2 * Nat.totient m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    obtain ⟨k, hk⟩ := hm
    have hk0 : 0 < k := by omega
    have hm2 : m = 2 * k := by omega
    rcases Nat.even_or_odd k with hke | hko
    · have hdvd : (2 : ℕ) ∣ k := hke.two_dvd
      have hmul : Nat.totient (2 * k) = 2 * Nat.totient k :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two hdvd
      have ihk := ih k (by omega) hke
      rw [hm2, hmul]
      omega
    · have hodd2 : k % 2 = 1 := Nat.odd_iff.mp hko
      have hco : Nat.Coprime 2 k :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul : Nat.totient (2 * k) = Nat.totient 2 * Nat.totient k := Nat.totient_mul hco
      have hle : Nat.totient k ≤ k := Nat.totient_le k
      rw [hm2, hmul]
      simp only [Nat.totient_two]
      omega

/-- From index 3 on, `a n` has the parity of `n`. -/
private lemma a_parity : ∀ n : ℕ, 3 ≤ n → a n % 2 = n % 2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k
      · omega
      · omega
      · decide
    · have hk1 : 0 < k := by omega
      have hak : 2 < a k := by have := succ_le_a k hk1; omega
      obtain ⟨t, ht⟩ := Nat.totient_even hak
      simp only [a]
      omega

/-- The two-sided induction giving the upper bound. -/
private lemma upper_aux : ∀ n : ℕ, 6 ≤ n →
    (n % 2 = 0 → a n + 12 ≤ 4 * n) ∧ (n % 2 = 1 → a n + 8 ≤ 3 * n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 6 with hk | hk
    · interval_cases k <;> simp_all <;> decide
    · obtain ⟨he, ho⟩ := ih hk
      have hk1 : 0 < k := by omega
      have hak : 2 < a k := by have := succ_le_a k hk1; omega
      have hpar := a_parity k (by omega)
      constructor
      · intro hev
        have hkodd : k % 2 = 1 := by omega
        have hb := ho hkodd
        have hlt : Nat.totient (a k) < a k := Nat.totient_lt _ (by omega)
        simp only [a]
        omega
      · intro hodd
        have hkev : k % 2 = 0 := by omega
        have hb := he hkev
        have haeven : Even (a k) := by
          rw [Nat.even_iff]; omega
        have hhalf := two_totient_le haeven
        simp only [a]
        omega

private lemma upper : ∀ n : ℕ, 0 < n → a n + 1 ≤ 4 * n := by
  intro n hn
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> decide
  · obtain ⟨he, ho⟩ := upper_aux n h
    rcases Nat.even_or_odd n with hev | hod
    · have := he (Nat.even_iff.mp hev)
      omega
    · have := ho (Nat.odd_iff.mp hod)
      omega

/-- **The lower bound on a finite prefix.** `1.25 n < a n` for `1 ≤ n ≤ 100`; a
decidable check. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → (5 / 4 : ℝ) * n < a n

/-- **The lower bound for large `n`** - the open half. The upper bound `a n < 4n`
is PROVED in this file, so this is all that is left.

It cannot follow from general totient bounds: Landau's `φ(m) ≥ m / (e^γ log log m
+ 3 / log log m)` only gives `a n ≳ (1 + o(1)) n`, with the gain decaying like
`1 / log log n`. Nor is there a step-by-step argument: iterating the recursion,
`φ(a n) / a n` falls to `0.171` at `n = 3371226`, far below the `1/4` a single
step would need, so the bound must be amortised over several steps. Numerically
it holds with room - to `n = 15483997` the minimum of `a n / n` is `1.33537`, at
`n = 12641011` - but the minimum keeps being attained later, so the infimum may
approach `1.25`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (5 / 4 : ℝ) * n < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363097.main := by
  intro h1 h2 n hn
  constructor
  · rcases Nat.lt_or_ge n 101 with h | h
    · exact h1 n hn (by omega)
    · exact h2 n (by omega)
  · have hup := upper n hn
    have hcast : (a n : ℝ) + 1 ≤ 4 * (n : ℝ) := by exact_mod_cast hup
    linarith

end OMA.R_oeis_a363097_R2
