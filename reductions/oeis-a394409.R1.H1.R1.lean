import OMAReductions.R_oeis_a394409_R1

namespace OMA.R_oeis_a394409_R1_H1_R1

open OMA.S_oeis_a394409

/-- Base prime `p = 2` across initial thresholds `N ≤ 1`: `a 0 0 = 2` and `a 1 1 = 6` are both even. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 2 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) →
      ∀ p : ℕ, p.Prime → p ≤ 2 → ∀ N : ℕ, N ≤ 1 →
        ∃ r : ℕ, N ≤ r ∧ p ∣ a r (if r % 2 = 1 then r else 0)

/-- Remaining prime/threshold pairs `2 < p ∨ 1 < N`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 2 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) →
      ∀ p : ℕ, p.Prime → ∀ N : ℕ, (2 < p ∨ 1 < N) →
        ∃ r : ℕ, N ≤ r ∧ p ∣ a r (if r % 2 = 1 then r else 0)

theorem main : H1 → H2 → OMA.R_oeis_a394409_R1.H1 := by
  intro h1 h2 a ha0 hleast p hp N
  by_cases hcase : p ≤ 2 ∧ N ≤ 1
  · exact h1 a ha0 hleast p hp hcase.1 N hcase.2
  · exact h2 a ha0 hleast p hp N (by omega)

end OMA.R_oeis_a394409_R1_H1_R1
