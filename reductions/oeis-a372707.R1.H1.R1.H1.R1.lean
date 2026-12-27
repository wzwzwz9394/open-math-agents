import OMAReductions.R_oeis_a372707_R1_H1_R1

namespace OMA.R_oeis_a372707_R1_H1_R1_H1_R1

private def newFamily (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 16 < p ∧ p % 20 = 7 ∧ m = 3 * p + 32

private def earlierFive (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 20 = 11 ∧ m = p + 32

private def earlierSeven (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 42 = 23 ∧ m = p + 128

private def earlierGeneral (m : ℕ) : Prop :=
  ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ Nat.Coprime q p ∧
    2 ^ p ≡ p + 2 [MOD q] ∧ p + 2 ^ q < q * p ∧ m = p + 2 ^ q

/-- The extra odd family supplies arbitrarily large witnesses outside all earlier families. -/
def H1 : Prop :=
  (∀ m : ℕ, newFamily m →
    (∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m) ∧
    ¬ earlierFive m ∧ ¬ earlierSeven m ∧ ¬ earlierGeneral m) ∧
  (∀ N : ℕ, ∃ m : ℕ, N < m ∧ newFamily m)

/-- Remaining odd values outside the old families and the new family. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 3 ≤ m → m ≠ 3 →
    ¬ earlierFive m → ¬ earlierSeven m → ¬ earlierGeneral m → ¬ newFamily m →
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m

theorem main : H1 → H2 → OMA.R_oeis_a372707_R1_H1_R1.H1 := by
  intro verified tail m ho hm hthree hf hs hg
  by_cases h : newFamily m
  · exact (verified.1 m h).1
  · exact tail m ho hm hthree hf hs hg h

end OMA.R_oeis_a372707_R1_H1_R1_H1_R1
