import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Splitting H1.R1.H1 (missed-pentagon InitCert + Rounds 0..13 -> 12 live seeds) at live7
into two smaller sub-steps so each leaf compiles comfortably within GitHub Actions' 7 GB RAM cap:
  H1: Initial 10-tree exclusion + Rounds 0..6 reduce all missed-pentagon 7-tuples to live7.
  H2: Rounds 7..13 reduce live7 to the 12 live14 seeds.

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

/-- Initial 10-tree exclusion + Rounds 0..6: every missed-pentagon 7-tuple matches a seed in live7. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ x : V, 7 ≤ (G.neighborFinset x).card) → largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 → ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V), Function.Injective v → (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) → (∀ i : Fin 5, ¬ G.Adj x (v i)) → Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) → ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,0,5,9,10,18,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,20,20],[0,1,5,9,10,18,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,10,18,18],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,2,5,9,10,18,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20],[1,5,9,10,18,18,20],[5,5,9,10,10,18,20]] : List (List ℕ)), ∀ (p : Fin 7) (i : Fin 5), G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true

/-- Rounds 7..13: from live7 down to the 12 live14 seeds. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ x : V, 7 ≤ (G.neighborFinset x).card) → largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 → (∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V), Function.Injective v → (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) → (∀ i : Fin 5, ¬ G.Adj x (v i)) → Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) → ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,0,5,9,10,18,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,20,20],[0,1,5,9,10,18,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,10,18,18],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,2,5,9,10,18,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20],[1,5,9,10,18,18,20],[5,5,9,10,10,18,20]] : List (List ℕ)), ∀ (p : Fin 7) (i : Fin 5), G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true) → ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V), Function.Injective v → (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) → (∀ i : Fin 5, ¬ G.Adj x (v i)) → Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) → ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ ([[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,5,5,5,5,9,20],[1,1,4,4,5,5,5],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]] : List (List ℕ)), ∀ (p : Fin 7) (i : Fin 5), G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ G _ hdeg ht htf
  exact h2 G hdeg ht htf (h1 G hdeg ht htf)

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
