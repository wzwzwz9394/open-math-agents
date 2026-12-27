import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Splitting the missed-pentagon elimination at k = 7 (AllPentagonsDom) into four
iterative round invariants:
  H1: Initial 10-tree exclusion + rounds 0..13 reduce all missed seeds to 12 live seeds.
  H2: Rounds 14..16 reduce those 12 live seeds to 4 live seeds.
  H3: Round 17 reduces those 4 live seeds to the single seed [1,1,4,4,5,5,5].
  H4: Round 18 eliminates [1,1,4,4,5,5,5], ruling out all missed-pentagon 7-neighbor tuples.
Main closes AllPentagonsDom via connectivity from a boundary vertex missing C.

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

/-- Rounds 0..13: every missed-pentagon 7-neighbor tuple matches one of the 12 surviving seeds. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,5,5,5,5,9,20],[1,1,4,4,5,5,5],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]] : List (List ℕ)),
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true

/-- Rounds 14..16: from the 12 live seeds down to 4 live seeds. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,5,5,5,5,9,20],[1,1,4,4,5,5,5],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]] : List (List ℕ)),
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true) →
    ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[1,1,4,4,5,5,5]] : List (List ℕ)),
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true

/-- Round 17: from the 4 live seeds down to the single seed [1,1,4,4,5,5,5]. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[1,1,4,4,5,5,5]] : List (List ℕ)),
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true) →
    ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[1,1,4,4,5,5,5]] : List (List ℕ)),
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true

/-- Round 18: eliminating the single seed [1,1,4,4,5,5,5] rules out all missed-pentagon 7-neighbor tuples. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[1,1,4,4,5,5,5]] : List (List ℕ)),
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true) →
    ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 V _ _ G _ hg hdeg ht htri v hv ha x0
  by_contra hmiss
  push Not at hmiss
  have hbound : ∃ x y : V, (∀ i, ¬ G.Adj x (v i)) ∧ G.Adj x y ∧ ∃ i, G.Adj y (v i) := by
    have hwalk := (hg x0 (v 0)).some
    suffices ∀ (a b : V) (p : G.Walk a b), b = v 0 → (∀ i, ¬ G.Adj a (v i)) →
        ∃ x y : V, (∀ i, ¬ G.Adj x (v i)) ∧ G.Adj x y ∧ ∃ i, G.Adj y (v i) by
      exact this x0 (v 0) hwalk rfl hmiss
    intro a b p
    induction p with
    | nil => intro hb h; rw [hb] at h; exact (h 1 ((ha 0 1).mpr (Or.inl rfl))).elim
    | @cons a b' _ hab _ ih =>
      intro hc ha'
      by_cases hb : ∃ i, G.Adj b' (v i)
      · exact ⟨a, b', ha', hab, hb⟩
      · push Not at hb; exact ih hc hb
  obtain ⟨x, y, hx, hxy, i0, hyi⟩ := hbound
  have hrem : 6 ≤ (G.neighborFinset x \ {y}).card := by
    rw [card_sdiff, singleton_inter_of_mem ((G.mem_neighborFinset _ _).mpr hxy), card_singleton]
    have := hdeg x; omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hrem
  let L := y :: E.toList
  have hL_len : L.length = 7 := by simp [L, hEcard]
  have hL_nd : L.Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hyE => (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hyE))).2 (mem_singleton_self y), E.nodup_toList⟩
  let w : Fin 7 → V := fun a => L[a.val]'(by omega)
  have hw_inj : Function.Injective w := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hab)
  have hw_adj : ∀ a : Fin 7, G.Adj x (w a) := by
    intro a
    have hm : w a ∈ L := List.getElem_mem _
    rcases List.mem_cons.mp hm with h1' | h2'
    · rw [h1']; exact hxy
    · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hEsub (Finset.mem_toList.mp h2'))).1
  have hw_near : ∃ a i, G.Adj (w a) (v i) := ⟨0, i0, hyi⟩
  exact h4 G hdeg ht htri
    (h3 G hdeg ht htri (h2 G hdeg ht htri (h1 G hdeg ht htri)))
    v x w hv ha hx hw_inj hw_adj hw_near

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
