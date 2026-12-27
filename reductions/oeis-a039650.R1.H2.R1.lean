import OMAReductions.R_oeis_a039650_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a039650_R1_H2_R1

open OMA.S_oeis_a039650
open Function Finset

def H1 : Prop :=
  ∀ p q e : ℕ, p ≤ 300 → p.Prime → p % 4 = 3 → q.Prime → Odd q → 2 ≤ e → phiPlusOne (q^e) = p →
    ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = q^e →
      (∀ j < k, (phiPlusOne^[j]) n ≠ q^e) → k ≤ B

def H2 : Prop :=
  ∀ p q e : ℕ, 300 < p → p.Prime → p % 4 = 3 → q.Prime → Odd q → 2 ≤ e → phiPlusOne (q^e) = p →
    ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = q^e →
      (∀ j < k, (phiPlusOne^[j]) n ≠ q^e) → k ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a039650_R1.H2 := by
  intro h1 h2 p q e
  by_cases h : p ≤ 300
  · exact h1 p q e h
  · exact h2 p q e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a039650_R1_H2_R1
