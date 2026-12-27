import OMAReductions.R_OeisA80101_conjecture_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_OeisA80101_conjecture_R2_H3_R1

open OeisA80101

def H1 : Prop :=
  ∀ p q d e : ℕ, p ≤ 300 → p.Prime → q.Prime → 3 ≤ d → 3 ≤ e →
    d % 2 = 1 → e % 2 = 1 → d.Coprime e →
    10^18 ≤ p^d → p^d < q^e → (q^e-p^d)^2 ≤ 4*p^d →
    ∃ r : ℕ, r.Prime ∧ p^d < r ∧ r < q^e

def H2 : Prop :=
  ∀ p q d e : ℕ, 300 < p → p.Prime → q.Prime → 3 ≤ d → 3 ≤ e →
    d % 2 = 1 → e % 2 = 1 → d.Coprime e →
    10^18 ≤ p^d → p^d < q^e → (q^e-p^d)^2 ≤ 4*p^d →
    ∃ r : ℕ, r.Prime ∧ p^d < r ∧ r < q^e

theorem main : H1 → H2 → OMA.R_OeisA80101_conjecture_R2.H3 := by
  intro h1 h2 p q d e
  by_cases h : p ≤ 300
  · exact h1 p q d e h
  · exact h2 p q d e (Nat.lt_of_not_ge h)

end OMA.R_OeisA80101_conjecture_R2_H3_R1
