import OMAReductions.R_oeis_a096659_R1

namespace OMA.R_oeis_a096659_R1_H2_R1

/-- Two-stage primality sieve for `P(x) = x^2 + (2n - 1)x + C` (`n > 20`, `C > n`, `x ≤ n`): local residue admissibility across primes `p ≤ n` combined with trial-division survival for primes `p > n` with `p^2 ≤ P(x)` guarantees primality of `P(x)`. -/
def H1 : Prop :=
  ∀ n C x : ℕ, 20 < n → n < C → x ≤ n →
    (∀ p : ℕ, p.Prime → p ≤ n → ∀ r < p, ¬ p ∣ r ^ 2 + (2 * n - 1) * r + C) →
    (∀ p : ℕ, p.Prime → n < p → p ^ 2 ≤ x ^ 2 + (2 * n - 1) * x + C →
      ¬ p ∣ x ^ 2 + (2 * n - 1) * x + C) →
    (x ^ 2 + (2 * n - 1) * x + C).Prime

/-- Existence of a shift `C > n` locally admissible at all primes `p ≤ n` and surviving large-prime division up to `√(x^2 + (2n - 1)x + C)` for `0 ≤ x ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 < n →
    ∃ C : ℕ, n < C ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ∀ r < p, ¬ p ∣ r ^ 2 + (2 * n - 1) * r + C) ∧
      (∀ x ≤ n, ∀ p : ℕ, p.Prime → n < p → p ^ 2 ≤ x ^ 2 + (2 * n - 1) * x + C →
        ¬ p ∣ x ^ 2 + (2 * n - 1) * x + C)

theorem main : H1 → H2 → OMA.R_oeis_a096659_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨C, hC, hloc, hbig⟩ := h2 n hn
  exact ⟨C, fun x hx => h1 n C x hn hC hx hloc (hbig x hx)⟩

end OMA.R_oeis_a096659_R1_H2_R1
