import OMAReductions.R_oeis_a124588_R1

namespace OMA.R_oeis_a124588_R1_H2_R1

/-- Modulo-30 twin-prime wheel criterion: every `p > 30` with `p % 30 ∈ {11, 17, 29}` and no prime divisor `7 ≤ q ≤ √(p + 2)` of `p` or `p + 2` satisfies `p.Prime ∧ (p + 2).Prime`. -/
def H1 : Prop :=
  ∀ p : ℕ, 30 < p → p % 30 ∈ ({11, 17, 29} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ p + 2 → ¬ q ∣ p ∧ ¬ q ∣ p + 2) →
    Nat.Prime p ∧ Nat.Prime (p + 2)

/-- Existence of `p > M` (`1000 ≤ M`) in the modulo-30 wheel `{11, 17, 29}` avoiding prime divisors `7 ≤ q ≤ √(p + 2)` on `p` and `p + 2`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M →
    ∃ p : ℕ, M < p ∧ p % 30 ∈ ({11, 17, 29} : Finset ℕ) ∧
      (∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ p + 2 → ¬ q ∣ p ∧ ¬ q ∣ p + 2)

theorem main : H1 → H2 → OMA.R_oeis_a124588_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨p, hgt, hmod, hsieve⟩ := h2 M hM
  exact ⟨p, hgt, h1 p (by omega) hmod hsieve⟩

end OMA.R_oeis_a124588_R1_H2_R1
