import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1

/-!
Split H1 at T = 300.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1_H1_R1

open StableMarriage

def H1 : Prop :=
  ∀ (T : ℕ), T ≤ 300 → ∀ (start duration : Fin 8 → Fin 8 → ℕ), T ≤ 64 →
    (∀ m w, start m w + duration m w ≤ T) →
    (∀ t < T,
      (∀ m, ∃! w, start m w ≤ t ∧ t < start m w + duration m w) ∧
      (∀ w, ∃! m, start m w ≤ t ∧ t < start m w + duration m w)) →
    {a : Matching 8 | (∀ m, 0 < duration m (a m)) ∧
      ∀ m w, 0 < duration m w → start m w < start m (a m) →
        start m w ≤ start (a.symm w) w}.ncard ≤ 268

def H2 : Prop :=
  ∀ (T : ℕ), 300 < T → ∀ (start duration : Fin 8 → Fin 8 → ℕ), T ≤ 64 →
    (∀ m w, start m w + duration m w ≤ T) →
    (∀ t < T,
      (∀ m, ∃! w, start m w ≤ t ∧ t < start m w + duration m w) ∧
      (∀ w, ∃! m, start m w ≤ t ∧ t < start m w + duration m w)) →
    {a : Matching 8 | (∀ m, 0 < duration m (a m)) ∧
      ∀ m w, 0 < duration m w → start m w < start m (a m) →
        start m w ≤ start (a.symm w) w}.ncard ≤ 268

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1.H1 := by
  intro h1 h2 T
  by_cases h : T ≤ 300
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1_H1_R1
