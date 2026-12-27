import OMAStatements.S_opg_p_vs_pspace

/-!
# Winning-Strategy (Zermelo-Kuhn) Reduction of P vs. PSPACE

Eliminates `gameVal` and `InPSPACE` from `opg-p-vs-pspace` via the classical winning-strategy
(Skolemization) characterization of finite alternating games (Chandra-Kozen-Stockmeyer /
Zermelo-Kuhn):

* `H1` (classical game theory, Zermelo-Kuhn): for every referee `V : ℕ → Bool`, every round
  count `k : ℕ`, and every prefix bit-history `bs : List Bool`, the alternating `2 * k`-move
  bit game `gameVal V (2 * k) bs` evaluates to `true` if and only if the first player has a
  deterministic winning strategy `σ : List Bool → Bool` guaranteeing `V (bitsVal ...)` against
  every `k`-bit sequence of moves `ys` by the second player.
* `H2` (open core): there exist a language `L : ℕ → Bool`, a polynomial `p : Polynomial ℕ`, and
  a polynomial-time referee `V : ℕ → Bool` (`InP V`) such that `L ∉ P` and `L x = true` holds
  iff the first player has a winning strategy in the `p(|x|)`-round bit game refereed by
  `r ↦ V (Nat.pair x r)`.

`main` applies both directions of `H1` via `Bool.eq_iff_iff` to recover `InPSPACE L` directly
from `H2`.
-/

namespace OMA.R_opg_p_vs_pspace_R2

open OMA.S_opg_p_vs_pspace Computability

/-- Zermelo-Kuhn winning-strategy equivalence for `2 * k`-move alternating bit games. -/
def H1 : Prop :=
  ∀ (V : ℕ → Bool) (k : ℕ) (bs : List Bool),
    gameVal V (2 * k) bs = true ↔
      ∃ σ : List Bool → Bool, ∀ ys : List Bool, ys.length = k →
        V (bitsVal (ys.foldl (fun acc y => y :: σ acc :: acc) bs)) = true

/-- Winning-strategy separation of PSPACE from P (open core). -/
def H2 : Prop :=
  ∃ (L : ℕ → Bool) (p : Polynomial ℕ) (V : ℕ → Bool),
    InP V ∧ ¬ InP L ∧
      ∀ x : ℕ, L x = true ↔
        ∃ σ : List Bool → Bool, ∀ ys : List Bool,
          ys.length = p.eval (encodeNat x).length →
          V (Nat.pair x (bitsVal (ys.foldl (fun acc y => y :: σ acc :: acc) []))) = true

theorem main : H1 → H2 → type_of% @OMA.S_opg_p_vs_pspace.main := by
  rintro h1 ⟨L, p, V, hV, hnotP, hL⟩
  refine ⟨L, ⟨p, V, hV, fun x => ?_⟩, hnotP⟩
  exact Bool.eq_iff_iff.mpr
    ((hL x).trans (h1 (fun r => V (Nat.pair x r)) (p.eval (encodeNat x).length) []).symm)

end OMA.R_opg_p_vs_pspace_R2
