import OMAReductions.R_oeis_a097587_R1

namespace OMA.R_oeis_a097587_R1_H2_R1

/-- Fortunate-number prime-offset sieve: for `n > 50` and any prime `m` in `(p_n, 8 p_n)`, `primorial p_n + m` has no prime divisor `≤ p_n` and is prime whenever no prime `q > p_n` with `q^2 ≤ primorial p_n + m` divides it. -/
def H1 : Prop :=
  ∀ n m : ℕ, 50 < n → m.Prime →
    Nat.nth Nat.Prime (n - 1) < m → m < 8 * Nat.nth Nat.Prime (n - 1) →
    (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (n - 1) < q →
      q ^ 2 ≤ primorial (Nat.nth Nat.Prime (n - 1)) + m →
      ¬ q ∣ primorial (Nat.nth Nat.Prime (n - 1)) + m) →
    (primorial (Nat.nth Nat.Prime (n - 1)) + m).Prime

/-- Existence of a prime offset `p_n < m < 8 p_n` for `n > 50` surviving prime trial division above `p_n` up to `√(p_n# + m)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n →
    ∃ m : ℕ, m.Prime ∧
      Nat.nth Nat.Prime (n - 1) < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (n - 1) < q →
        q ^ 2 ≤ primorial (Nat.nth Nat.Prime (n - 1)) + m →
        ¬ q ∣ primorial (Nat.nth Nat.Prime (n - 1)) + m)

theorem main : H1 → H2 → OMA.R_oeis_a097587_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m, hm_prime, hgt, hlt, hsieve⟩ := h2 n hn
  exact ⟨m, hm_prime.one_lt, hlt, h1 n m hn hm_prime hgt hlt hsieve⟩

end OMA.R_oeis_a097587_R1_H2_R1
