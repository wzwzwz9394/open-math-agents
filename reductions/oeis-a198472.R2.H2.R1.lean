import OMAReductions.R_oeis_a198472_R2

/-!
Split H2 at p = 933.
-/

namespace OMA.R_oeis_a198472_R2_H2_R1

open OMA.S_oeis_a198472 (IsPractical q a)

def H1 : Prop :=
  ∀ p : ℕ, 633 ≤ p → p ≤ 933 → IsPractical p → p % 12 = 6 →
    ∃ b : ℕ, p ≤ b ∧ 2 * b ≤ 3 * p ∧
      ∀ x : ℕ, p ≤ x → x ≤ b → b < x + 4 * Nat.sqrt x →
        IsPractical x → x % 12 = 6 →
        ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

def H2 : Prop :=
  ∀ p : ℕ, 933 < p → IsPractical p → p % 12 = 6 →
    ∃ b : ℕ, p ≤ b ∧ 2 * b ≤ 3 * p ∧
      ∀ x : ℕ, p ≤ x → x ≤ b → b < x + 4 * Nat.sqrt x →
        IsPractical x → x % 12 = 6 →
        ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

theorem main : H1 → H2 → OMA.R_oeis_a198472_R2.H2 := by
  intro h1 h2 p hn
  by_cases h : p ≤ 933
  · exact h1 p hn h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a198472_R2_H2_R1
