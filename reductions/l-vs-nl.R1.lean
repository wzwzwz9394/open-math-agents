import OMAStatements.S_l_vs_nl

/-
Reduction of `l-vs-nl` via the Binary-Branching Normal Form for nondeterministic logspace:
- `H1`: Every language in `InNL` is accepted by an `NMachine` whose transition list at every
  `(state, inputSymbol, workBit)` has length at most `2`, while maintaining the exact same
  `O(log n)` work-head space bound.
- `H2`: The equivalent open problem `NL ⊆ L` restricted to binary-branching `NMachine`s.
-/

namespace OMA.R_l_vs_nl_R1

open OMA.S_l_vs_nl

def H1 : Prop :=
  ∀ L : List Bool → Prop, InNL L →
    ∃ (q : ℕ) (M : NMachine q) (c : ℕ),
      (∀ s a b, (M.δ s a b).length ≤ 2) ∧
      ∀ x : List Bool,
        (∀ cfg, M.Reachable x cfg → cfg.workHead ≤ c * (Nat.clog 2 (x.length + 2) + 1)) ∧
        (L x ↔ M.Accepts x)

def H2 : Prop :=
  ∀ L : List Bool → Prop,
    (∃ (q : ℕ) (M : NMachine q) (c : ℕ),
      (∀ s a b, (M.δ s a b).length ≤ 2) ∧
      ∀ x : List Bool,
        (∀ cfg, M.Reachable x cfg → cfg.workHead ≤ c * (Nat.clog 2 (x.length + 2) + 1)) ∧
        (L x ↔ M.Accepts x)) →
    InL L

theorem main : H1 → H2 → type_of% @OMA.S_l_vs_nl.main := by
  intro h1 h2 L hL
  exact h2 L (h1 L hL)

end OMA.R_l_vs_nl_R1
