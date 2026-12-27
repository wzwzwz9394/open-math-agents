import OMAReductions.R_opg_adams_conjecture_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_opg_adams_conjecture_R2_H2_R1

open OMA.S_opg_adams_conjecture (cycles reverse)
open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ x y, Relation.ReflTransGen adj x y) →
    (∀ a, 4 ≤ (Finset.univ.filter (adj a)).card) →
    (∀ a, (∀ b, (Finset.univ.filter (adj a)).card ≤ (Finset.univ.filter (adj b)).card) →
      ¬ ∃ b, adj a b ∧ ∀ x, adj a x → x ≠ b → adj b x) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ x y, Relation.ReflTransGen adj x y) →
    (∀ a, 4 ≤ (Finset.univ.filter (adj a)).card) →
    (∀ a, (∀ b, (Finset.univ.filter (adj a)).card ≤ (Finset.univ.filter (adj b)).card) →
      ¬ ∃ b, adj a b ∧ ∀ x, adj a x → x ≠ b → adj b x) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_opg_adams_conjecture_R2_H2_R1
