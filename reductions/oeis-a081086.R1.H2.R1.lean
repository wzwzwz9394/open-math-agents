import OMAReductions.R_oeis_a081086_R1

/-!
# Reduction of oeis-a081086.R1.H2 by pinning the unique greedy prefix `a 0 = 2, a 1 = 2, a 2 = 9`

Every sequence `a : ℕ → ℕ` satisfying the greedy continued-fraction inequalities up to index
`n ≥ 2` is forced to start with `a 0 = 2`, `a 1 = 2`, and `a 2 = 9` (`2857 / 2856 > 1` vs
`7949 / 8037 < 1`, governed on `(0, 1/9]` by `2 * t^3 + 8 * t^2 + 7 * t < 1`).
-/

namespace OMA.R_oeis_a081086_R1_H2_R1

/-- Every valid greedy prefix of length at least `3` (`n ≥ 2`) uniquely begins with `(2, 2, 9)`. -/
def H1 : Prop :=
  let P (a : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℚ → ℚ) id
    (fun j H t => t + H (1 / ((a j : ℚ) + t))) n
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℕ → ℕ,
    (∀ j ≤ n, 2 ≤ a j ∧ P a (j + 1) 0 < 1 ∧ 1 ≤ P a j (1 / ((a j : ℚ) - 1))) →
    a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 9

/-- Rational deficit lower bound restricted to sequences anchored at `a 0 = 2, a 1 = 2, a 2 = 9`. -/
def H2 : Prop :=
  let P (a : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℚ → ℚ) id
    (fun j H t => t + H (1 / ((a j : ℚ) + t))) n
  ∀ q : ℕ, 0 < q → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ a : ℕ → ℕ,
    a 0 = 2 → a 1 = 2 → a 2 = 9 →
    (∀ j ≤ n, 2 ≤ a j ∧ P a (j + 1) 0 < 1 ∧ 1 ≤ P a j (1 / ((a j : ℚ) - 1))) →
    (1 : ℚ) ≤ (1 - P a (n + 1) 0) ^ q * (a n : ℚ) ^ (2 * q + 1)

theorem main : H1 → H2 → OMA.R_oeis_a081086_R1.H2 := by
  intro hinit htail q hq
  obtain ⟨N, hN2, hN⟩ := htail q hq
  refine ⟨N, fun n hn a ha => ?_⟩
  obtain ⟨ha0, ha1, ha2⟩ := hinit n (hN2.trans hn) a ha
  exact hN n hn a ha0 ha1 ha2 ha

end OMA.R_oeis_a081086_R1_H2_R1
