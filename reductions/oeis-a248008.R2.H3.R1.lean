import OMAReductions.R_oeis_a248008_R2

namespace OMA.R_oeis_a248008_R2_H3_R1

open ArithmeticFunction

/-- Initial range `1 ≤ n ≤ 30`, certified unconditionally by explicit witnesses `m > 0` with `m + n ∣ σ(m * n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

/-- Remaining range `30 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n →
    (∀ D : ℕ, n < D → Nat.Coprime D n → ¬ D ∣ sigma 1 n) →
    (∀ l a c u V R : ℕ, l.Prime → ¬ l ∣ V → ¬ l ∣ R → Nat.Coprime V R →
      Nat.Coprime V (sigma 1 V) → ¬ l ∣ u → n = l ^ a * V * R →
      sigma 1 V + (l - 1) * n = l ^ c * u →
      Nat.Coprime (sigma 1 (l ^ (a + c))) V → ¬ n < sigma 1 (l ^ (a + c)) * sigma 1 V) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

theorem main : H1 → H2 → OMA.R_oeis_a248008_R2.H3 := by
  intro h1 h2 n hn1 hD hl
  by_cases hle : n ≤ 30
  · exact h1 n hn1 hle
  · exact h2 n (by omega) hD hl

end OMA.R_oeis_a248008_R2_H3_R1
