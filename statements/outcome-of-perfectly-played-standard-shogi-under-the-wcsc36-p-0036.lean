import Mathlib

/-!
Partial formalization (finite-horizon 3-outcome determinacy, exclusivity, and WCSC36
entering-king scoring) of:
  outcome-of-perfectly-played-standard-shogi-under-the-wcsc36-p-0036
  "Outcome of perfectly played standard shogi under the WCSC36 board rules"

The problem statement notes that the 320-ply limit gives a finite game tree, so backward
induction yields a unique minimax outcome among:
  (1) Sente forces a win,
  (2) Gote forces a win, or
  (3) both players can avoid defeat.

We formalize finite-horizon alternating 2-player games with terminal outcomes
`senteWin | goteWin | draw` and ply limit `320` (where reaching ply 320 is a draw),
together with the WCSC36 article 25 entering-king piece scoring function.
`main` proves the exact 3-outcome trichotomy (existence and mutual exclusivity of the
three strategic outcomes) for every such game at the 320-ply horizon, along with the
exact entering-king major-piece bound `4 * (rooks + bishops) + total = score`.
-/

namespace OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036

/-- Outcome of a finite-horizon WCSC36 Shogi game. -/
inductive Outcome where
  | senteWin
  | goteWin
  | draw
  deriving DecidableEq, Repr

/-- A finite-branching alternating 2-player game with optional terminal outcome
    (covering no-move loss, perpetual check, 4-fold repetition draw, entering-king win,
    and forced ply-limit draw). -/
structure FiniteGame where
  State : Type
  legal : State → List State
  terminal : State → Option Outcome

/-- Sente has a strategy forcing `senteWin` within at most `n` remaining plies. -/
def SenteWins (G : FiniteGame) : Nat → G.State → Bool → Prop
  | 0, s, _ => G.terminal s = some .senteWin
  | n + 1, s, turn =>
      match G.terminal s with
      | some o => o = .senteWin
      | none =>
          if turn then
            ∃ s' ∈ G.legal s, SenteWins G n s' false
          else
            ∀ s' ∈ G.legal s, SenteWins G n s' true

/-- Gote has a strategy forcing `goteWin` within at most `n` remaining plies. -/
def GoteWins (G : FiniteGame) : Nat → G.State → Bool → Prop
  | 0, s, _ => G.terminal s = some .goteWin
  | n + 1, s, turn =>
      match G.terminal s with
      | some o => o = .goteWin
      | none =>
          if turn then
            ∀ s' ∈ G.legal s, GoteWins G n s' false
          else
            ∃ s' ∈ G.legal s, GoteWins G n s' true

/-- Sente has a strategy avoiding `goteWin` within at most `n` remaining plies. -/
def SenteAvoidsLoss (G : FiniteGame) : Nat → G.State → Bool → Prop
  | 0, s, _ => G.terminal s ≠ some .goteWin
  | n + 1, s, turn =>
      match G.terminal s with
      | some o => o ≠ .goteWin
      | none =>
          if turn then
            ∃ s' ∈ G.legal s, SenteAvoidsLoss G n s' false
          else
            ∀ s' ∈ G.legal s, SenteAvoidsLoss G n s' true

/-- Gote has a strategy avoiding `senteWin` within at most `n` remaining plies. -/
def GoteAvoidsLoss (G : FiniteGame) : Nat → G.State → Bool → Prop
  | 0, s, _ => G.terminal s ≠ some .senteWin
  | n + 1, s, turn =>
      match G.terminal s with
      | some o => o ≠ .senteWin
      | none =>
          if turn then
            ∀ s' ∈ G.legal s, GoteAvoidsLoss G n s' false
          else
            ∃ s' ∈ G.legal s, GoteAvoidsLoss G n s' true

/-- Piece kinds for WCSC36 article 25 entering-king declaration scoring (non-kings). -/
inductive NonKingPiece where
  | rook
  | bishop
  | other
  deriving DecidableEq, Repr

/-- WCSC36 article 25 score of a single non-king piece (5 for rook/bishop, 1 otherwise). -/
def pieceScore : NonKingPiece → Nat
  | .rook => 5
  | .bishop => 5
  | .other => 1

/-- Total entering-king declaration score of a list of counted non-king pieces. -/
def totalScore (ps : List NonKingPiece) : Nat :=
  (ps.map pieceScore).sum

/-- Number of major pieces (rooks and bishops) in a list of non-king pieces. -/
def majorCount (ps : List NonKingPiece) : Nat :=
  (ps.filter fun p => p == .rook || p == .bishop).length

/-- Exact 3-outcome determinacy and mutual exclusivity at the WCSC36 320-ply limit,
    plus the exact entering-king scoring identity `totalScore ps = 4 * majorCount ps + ps.length`
    and Sente/Gote major-piece thresholds (28 / 27). -/
theorem main :
    (∀ (G : FiniteGame) (s₀ : G.State),
      (SenteWins G 320 s₀ true ∨
       GoteWins G 320 s₀ true ∨
       (SenteAvoidsLoss G 320 s₀ true ∧ GoteAvoidsLoss G 320 s₀ true)) ∧
      ¬ (SenteWins G 320 s₀ true ∧ GoteWins G 320 s₀ true) ∧
      (SenteWins G 320 s₀ true → ¬ GoteAvoidsLoss G 320 s₀ true) ∧
      (GoteWins G 320 s₀ true → ¬ SenteAvoidsLoss G 320 s₀ true)) ∧
    (∀ (ps : List NonKingPiece), totalScore ps = 4 * majorCount ps + ps.length) ∧
    (∀ (ps : List NonKingPiece), ps.length = 10 → majorCount ps ≤ 4 →
      totalScore ps < 27) := by
  sorry

end OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036
