import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 4 ≤ m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    (¬ ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ¬ (m = 4 ∧ ∃ e : Fin 4 ≃ Fin m, ∀ i j : Fin 4,
      H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    H.Connected →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → 4 ≤ m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    (¬ ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ¬ (m = 4 ∧ ∃ e : Fin 4 ≃ Fin m, ∀ i j : Fin 4,
      H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    H.Connected →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1_H2_R1
