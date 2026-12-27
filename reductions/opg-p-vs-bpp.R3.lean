import OMAStatements.S_opg_p_vs_bpp

/-!
# Chernoff Exponential Error-Amplification Reduction of P vs. BPP

Reduces `BPP ⊆ P` from the constant error bound `1/3` to the exponentially small Adleman
threshold `2 ^ (-(|x| + 2))` via independent majority voting:

* `H1` (Chernoff majority-vote amplification): if a Boolean verifier `f` agrees with `b` on at
  least `2/3` of the `2^m` random strings `r < 2^m`, then the majority vote of
  `2 * (6 * n + 9) + 1` independent random strings disagrees with `b` on strictly fewer than
  `(2^m) ^ (2 * (6 * n + 9) + 1) / 2 ^ (n + 2)` tuples.
* `H2` (open core): every language `L` decided by the `(12 * |x| + 19)`-fold majority vote of
  a polynomial-time verifier with error probability strictly below `2 ^ (-(|x| + 2))` lies in
  `P`. (Since `2 ^ (-(|x| + 2)) ≤ 1/4 < 1/3`, `H2` is equivalent to `BPP ⊆ P`.)
-/

namespace OMA.R_opg_p_vs_bpp_R3

open Computability

/-- Chernoff exponential error amplification for `BPP` verifiers via `(12 * n + 19)`-fold
majority voting: error probability drops from `≤ 1/3` to strictly below `2 ^ (-(n + 2))`. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (f : ℕ → Bool) (b : Bool),
    2 * 2 ^ m ≤ 3 * ((Finset.range (2 ^ m)).filter fun r => f r = b).card →
    2 ^ (n + 2) *
      ((Finset.univ : Finset (Fin (2 * (6 * n + 9) + 1) → Fin (2 ^ m))).filter fun r =>
        decide (6 * n + 9 < (Finset.univ.filter fun i => f (r i).val = true).card) ≠ b).card
      < (2 ^ m) ^ (2 * (6 * n + 9) + 1)

/-- Exponentially amplified `BPP ⊆ P` at error threshold `< 2 ^ (-(|x| + 2))` (open core). -/
def H2 : Prop :=
  ∀ L : ℕ → Bool,
    (∃ (p : Polynomial ℕ) (V : ℕ → Bool),
        Nonempty (Turing.TM2ComputableInPolyTime finEncodingNatBool.encode finEncodingBoolBool.encode V) ∧
        ∀ x : ℕ,
          2 ^ ((encodeNat x).length + 2) *
            ((Finset.univ : Finset (Fin (2 * (6 * (encodeNat x).length + 9) + 1) →
                Fin (2 ^ p.eval (encodeNat x).length))).filter fun r =>
              decide (6 * (encodeNat x).length + 9 <
                (Finset.univ.filter fun i => V (Nat.pair x (r i).val) = true).card) ≠ L x).card
            < (2 ^ p.eval (encodeNat x).length) ^ (2 * (6 * (encodeNat x).length + 9) + 1)) →
    Nonempty (Turing.TM2ComputableInPolyTime finEncodingNatBool.encode finEncodingBoolBool.encode L)

theorem main : H1 → H2 → type_of% @OMA.S_opg_p_vs_bpp.main := by
  rintro h1 h2 L ⟨p, V, hV, hcov⟩
  exact h2 L ⟨p, V, hV, fun x =>
    h1 (p.eval (encodeNat x).length) (encodeNat x).length
      (fun r => V (Nat.pair x r)) (L x) (hcov x)⟩

end OMA.R_opg_p_vs_bpp_R3
