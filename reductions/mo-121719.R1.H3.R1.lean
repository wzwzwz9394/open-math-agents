import OMAReductions.R_mo_121719_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_mo_121719_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → ∀ f : ℕ → ℕ, (∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n)) →
      ∀ b : ℝ, 1 < b → b < p → ∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) < b ^ n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → ∀ f : ℕ → ℕ, (∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n)) →
      ∀ b : ℝ, 1 < b → b < p → ∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) < b ^ n

theorem main : H1 → H2 → OMA.R_mo_121719_R1.H3 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_mo_121719_R1_H3_R1
