import OMAReductions.R_opg_adams_conjecture_R3_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R2_H1_R1

open OMA.S_opg_adams_conjecture (cycles reverse)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ¬ (∀ x y z, G x y → G y z → G x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b) →
    (∀ S : Finset (Fin n), S.card * (n - S.card) ≤
      4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    ∃ a b, G a b ∧ (cycles (reverse G a b)).ncard < (cycles G).ncard

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ¬ (∀ x y z, G x y → G y z → G x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b) →
    (∀ S : Finset (Fin n), S.card * (n - S.card) ≤
      4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    ∃ a b, G a b ∧ (cycles (reverse G a b)).ncard < (cycles G).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R2.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_opg_adams_conjecture_R3_H2_R2_H1_R1
