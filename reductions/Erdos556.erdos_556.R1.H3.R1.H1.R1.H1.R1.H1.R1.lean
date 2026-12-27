import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ m a b : ℕ, m ≤ 300 → 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))

def H2 : Prop :=
  ∀ m a b : ℕ, 300 < m → 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m a b
  by_cases h : m ≤ 300
  · exact h1 m a b h
  · exact h2 m a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1_H1_R1
