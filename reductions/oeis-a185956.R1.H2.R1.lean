import OMAReductions.R_oeis_a185956_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_oeis_a185956_R1_H2_R1

open OMA.S_oeis_a185956

def H1 : Prop :=
  ∀ r : ℕ, r.Prime → r ≤ 300 → 3 < r →
    ∃ x : ℕ, 7 < x ∧ x.Prime ∧ ¬ (x + 2).Prime ∧ (x + 2).minFac = r ∧
      ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y + 2).Prime →
        (y + 2).minFac ∣ x + 2 → (y + 2).minFac = r

def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 300 < r → 3 < r →
    ∃ x : ℕ, 7 < x ∧ x.Prime ∧ ¬ (x + 2).Prime ∧ (x + 2).minFac = r ∧
      ∀ y : ℕ, 7 ≤ y → y < x → y.Prime → ¬ (y + 2).Prime →
        (y + 2).minFac ∣ x + 2 → (y + 2).minFac = r

theorem main : H1 → H2 → OMA.R_oeis_a185956_R1.H2 := by
  intro h1 h2 r hg
  by_cases h : r ≤ 300
  · exact h1 r hg h
  · exact h2 r hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a185956_R1_H2_R1
