import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset Function
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    (8 * n = 11 * (univ.filter (fun x => G.degree x = 3)).card → 22 ≤ n) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    18 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    (8 * n = 11 * (univ.filter (fun x => G.degree x = 3)).card → 22 ≤ n) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    18 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H2_R1
