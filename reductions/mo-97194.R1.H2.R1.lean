import OMAReductions.R_mo_97194_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mo_97194_R1_H2_R1

open OMA.S_mo_97194

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 3 ≤ k →
    ∀ (T : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop),
      (∀ x, ¬ T x x) → (∀ x y, T x y → ¬ T y x) → (∀ x y, x ≠ y → T x y ∨ T y x) →
      (∀ x, {y | T x y}.ncard = k) → (∀ y, {x | T x y}.ncard = k) →
      (¬ ∃ (e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1)) (S : Set (ZMod (2 * k + 1))),
        ∀ x y, T x y ↔ e y - e x ∈ S) →
      ∃ π : Fin k → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
        ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 3 ≤ k →
    ∀ (T : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop),
      (∀ x, ¬ T x x) → (∀ x y, T x y → ¬ T y x) → (∀ x y, x ≠ y → T x y ∨ T y x) →
      (∀ x, {y | T x y}.ncard = k) → (∀ y, {x | T x y}.ncard = k) →
      (¬ ∃ (e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1)) (S : Set (ZMod (2 * k + 1))),
        ∀ x y, T x y ↔ e y - e x ∈ S) →
      ∃ π : Fin k → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
        ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ

theorem main : H1 → H2 → OMA.R_mo_97194_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_97194_R1_H2_R1
