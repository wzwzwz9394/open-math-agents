import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    17 ≤ n →
    3 ∣ n →
    2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ x, G.degree x = 3 ∨ G.degree x = 4) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1) →
    (∀ a, G.degree a = 3 →
      ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ v, G.degree v = 4 → ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ c d, G.Adj v c → G.Adj v d → G.Adj c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    17 ≤ n →
    3 ∣ n →
    2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ x, G.degree x = 3 ∨ G.degree x = 4) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1) →
    (∀ a, G.degree a = 3 →
      ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ v, G.degree v = 4 → ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ c d, G.Adj v c → G.Adj v d → G.Adj c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1
