import OMAReductions.R_mo_105613_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_105613_R2_H2_R1

open OMA.S_mo_105613
open Classical
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ x y z, (¬ A x y ∧ ¬ A y x) ∧ (¬ A y z ∧ ¬ A z y) ∧ (A x z ∨ A z x)) →
    HaveSameDeck A B → Isomorphic A B

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ x y z, (¬ A x y ∧ ¬ A y x) ∧ (¬ A y z ∧ ¬ A z y) ∧ (A x z ∨ A z x)) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_105613_R2_H2_R1
