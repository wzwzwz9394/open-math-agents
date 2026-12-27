import OMAReductions.R_oeis_a187762_R1

namespace OMA.R_oeis_a187762_R1_H2_R1

/-- Proves `n = 0` of `OMA.R_oeis_a187762_R1.H2` unconditionally via Dirichlet's theorem on primes in arithmetic progressions (`F = {(1, 24)}`). -/
def H1 : Prop :=
  let W := ((2 * 0 + 1) * (0 + 1) + 3).factorial
  let slot (i : ℕ) := W * (i + 1) + 2 * (i % 2)
  let F : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * 0 + 1)) ×ˢ (Finset.range (0 + 1))).image fun ij =>
      (2 * ij.2 + 1, ∑ k ∈ Finset.range (2 * ij.2 + 1), slot (ij.1 + k))
  ∀ A B : ℕ, 0 < A →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬ p ∣ f.1 * (A * t + B) + f.2) →
    ∃ t : ℕ, ∀ f ∈ F, (f.1 * (A * t + B) + f.2).Prime

/-- Remaining multi-form Dickson instances `1 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let W := ((2 * n + 1) * (n + 1) + 3).factorial
    let slot (i : ℕ) := W * (i + 1) + 2 * (i % 2)
    let F : Finset (ℕ × ℕ) :=
      ((Finset.range (2 * n + 1)) ×ˢ (Finset.range (n + 1))).image fun ij =>
        (2 * ij.2 + 1, ∑ k ∈ Finset.range (2 * ij.2 + 1), slot (ij.1 + k))
    ∀ A B : ℕ, 0 < A →
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬ p ∣ f.1 * (A * t + B) + f.2) →
      ∃ t : ℕ, ∀ f ∈ F, (f.1 * (A * t + B) + f.2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187762_R1.H2 := by
  intro h1 h2 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h1
  · exact h2 n hn

end OMA.R_oeis_a187762_R1_H2_R1
