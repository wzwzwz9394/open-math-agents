import Mathlib

/-!
Partial formalization (Campbell's lower bound λ(7) ≥ 8) of:
  campbell-hex-seven-shortest-winning-path
  "Campbell’s shortest guaranteed winning path on 7 by 7 Hex"

We formalize the 7×7 Hex board, its hexagonal adjacency relation, Blue crossings
of length at most ℓ, and the alternating length-limited game where Blue moves first
and tries to complete a crossing of length at most ℓ while Red tries to prevent it.
`main` states that Red has a winning strategy preventing any Blue crossing of length
at most 7, establishing Campbell's lower bound λ(7) ≥ 8.
-/

namespace OMA.S_campbell_hex_seven_shortest_winning_path

/-- A cell on the 7×7 Hex board (0-indexed rows and columns). -/
abbrev Cell := Fin 7 × Fin 7

/-- Hexagonal adjacency: difference in {(±1,0), (0,±1), (1,-1), (-1,1)}. -/
def adj (a b : Cell) : Prop :=
  let dr : Int := (a.1.val : Int) - (b.1.val : Int)
  let dc : Int := (a.2.val : Int) - (b.2.val : Int)
  (dr = 1 ∧ dc = 0) ∨ (dr = -1 ∧ dc = 0) ∨
  (dr = 0 ∧ dc = 1) ∨ (dr = 0 ∧ dc = -1) ∨
  (dr = 1 ∧ dc = -1) ∨ (dr = -1 ∧ dc = 1)

/-- A valid Blue crossing is a path of distinct adjacent cells from row 0 to row 6. -/
def IsCrossing (p : List Cell) : Prop :=
  p.Nodup ∧ p.IsChain adj ∧
  ∃ h : p ≠ [], (p.head h).1 = 0 ∧ (p.getLast h).1 = 6

/-- Blue has a crossing of length at most `ℓ` contained in `blue`. -/
def HasBlueCrossingAtMost (blue : Finset Cell) (ℓ : Nat) : Prop :=
  ∃ p : List Cell, IsCrossing p ∧ p.length ≤ ℓ ∧ ∀ c ∈ p, c ∈ blue

/-- `RedPrevents ℓ blue red turn` means Red has a strategy from position `(blue, red)`
    with side to move `turn` (`true` = Blue, `false` = Red) ensuring Blue never forms
    a crossing of length at most `ℓ` before the board fills up. -/
inductive RedPrevents (ℓ : Nat) : Finset Cell → Finset Cell → Bool → Prop where
  | draw (blue red : Finset Cell) (turn : Bool)
      (hdisj : Disjoint blue red)
      (hfull : ∀ c : Cell, c ∈ blue ∨ c ∈ red)
      (hno : ¬ HasBlueCrossingAtMost blue ℓ) :
      RedPrevents ℓ blue red turn
  | blueTurn (blue red : Finset Cell)
      (hno : ¬ HasBlueCrossingAtMost blue ℓ)
      (hnotfull : ∃ c : Cell, c ∉ blue ∧ c ∉ red)
      (hstep : ∀ c : Cell, c ∉ blue → c ∉ red →
        RedPrevents ℓ (insert c blue) red false) :
      RedPrevents ℓ blue red true
  | redTurn (blue red : Finset Cell)
      (hno : ¬ HasBlueCrossingAtMost blue ℓ)
      (c : Cell) (hb : c ∉ blue) (hr : c ∉ red)
      (hnext : RedPrevents ℓ blue (insert c red) true) :
      RedPrevents ℓ blue red false

/-- Campbell's lower bound λ(7) ≥ 8: Red has a strategy on 7×7 Hex preventing Blue
    from completing any crossing of length at most 7. -/
theorem main : RedPrevents 7 ∅ ∅ true := by
  sorry

end OMA.S_campbell_hex_seven_shortest_winning_path
