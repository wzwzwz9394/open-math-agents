import OMAReductions.R_mo_338963_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_338963_R1_H2_R1

open OMA.S_mo_338963 Finset

def H1 : Prop :=
  ∀ n k j : ℕ, n ≤ 300 → 8 ≤ n → (¬ IsPrimePow n ∨ 2 ∣ n) →
    3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2 * j ≤ n - 1 →
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

def H2 : Prop :=
  ∀ n k j : ℕ, 300 < n → 8 ≤ n → (¬ IsPrimePow n ∨ 2 ∣ n) →
    3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2 * j ≤ n - 1 →
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

theorem main : H1 → H2 → OMA.R_mo_338963_R1.H2 := by
  intro h1 h2 n k j
  by_cases h : n ≤ 300
  · exact h1 n k j h
  · exact h2 n k j (Nat.lt_of_not_ge h)

end OMA.R_mo_338963_R1_H2_R1
