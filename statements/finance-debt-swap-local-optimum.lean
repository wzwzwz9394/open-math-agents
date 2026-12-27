import Mathlib

/-!
# Can Pareto-improving debt swaps be driven to a local optimum in polynomial time?

Source: Henri Froese, Martin Hoefer, and Lisa Wilhelmi, "Dynamic Debt Swapping in Financial
Networks", arXiv:2302.11250v2 (January 2026) / Theoretical Computer Science
(https://doi.org/10.1016/j.tcs.2026.000472), Open Problem after Theorem 4.13 (the SemiSwap
problem for financial networks with edge-ranking rules).
Credit: @seionwon

Problem: Numbers are written in binary. Is there a polynomial-time algorithm that, given a
financial network with edge-ranking rules, outputs a finite (possibly empty) sequence of
semi-positive debt swaps, applied one after another, ending in a network that admits no
semi-positive swap?

Definitions and conventions:
* A financial network on `n` banks (`Fin n`) and `m` debt contracts (`Fin m`, directed multigraph
  without self-loops) specifies:
  - external assets `ext : Fin n → ℕ`,
  - for each debt `e : Fin m`, debtor `de e : Fin n`, creditor `cr e : Fin n` (`de e ≠ cr e`),
    strictly positive integer liability `liab e > 0`, and priority rank `rank e < m` (distinct
    among outgoing debts of the same debtor, smallest paid first).
* Under the edge-ranking rule, given total assets `a : Fin n → ℕ`, debt `e` receives payment
  `min (liab e) (a (de e) - ∑_{e' : de e' = de e, rank e' < rank e} liab e')` (using truncated
  subtraction on `ℕ`, which equals `max 0 (·)`).
* A vector `a : Fin n → ℕ` is a feasible fixed point when `a v = ext v + ∑_{cr e = v} edgePay a e`
  for all `v`. Since the payment operator is monotone, preserves `ℕ^n`, and is bounded above by
  the integer vector `v ↦ ext v + ∑ e, liab e`, descending iteration from that upper bound reaches
  a unique coordinatewise largest feasible vector in `ℕ^n` which coincides with the coordinatewise
  largest feasible vector in `ℝ_{≥ 0}^n` (the *clearing state*).
* A *debt swap* of two edges `e₁, e₂ : Fin m` requires `liab e₁ = liab e₂` and four pairwise
  distinct banks `de e₁, de e₂, cr e₁, cr e₂`; it swaps `cr e₁` and `cr e₂` while leaving `de`,
  `liab`, and `rank` unchanged.
* By Definition 2.3 of Froese–Hoefer–Wilhelmi, a debt swap is *semi-positive* iff, comparing the
  clearing states `a` (before) and `a'` (after), neither `a (cr e₁)` nor `a (cr e₂)` decreases
  and exactly one of them strictly increases.
* All numbers (external assets, liabilities, ranks, bank and edge indices) are encoded in binary
  (`Nat.bits`) using a prefix-free bit encoding `encodeNet`, and swap sequences as `encodeSwaps`.
* `PolyTimeFun` uses Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack
  alphabets.
* `main` states that such a deterministic polynomial-time algorithm exists. A proof of the
  negation also answers the question.
-/

namespace OMA.S_finance_debt_swap_local_optimum

/-- `f : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Prefix-free binary encoding of a natural number: each bit `b` of `Nat.bits x` is coded as
`[true, b]`, terminated by `[false]`. -/
def encodeNat (x : ℕ) : List Bool :=
  (Nat.bits x).flatMap (fun b => [true, b]) ++ [false]

/-- A financial network with `n` banks and `m` directed debt edges. -/
structure FinNet (n m : ℕ) where
  ext : Fin n → ℕ
  de : Fin m → Fin n
  cr : Fin m → Fin n
  liab : Fin m → ℕ
  rank : Fin m → ℕ

/-- A financial network is valid when it has no self-loops, every debt has positive integer
liability, and each bank's outgoing debts have distinct priority ranks `< m`. -/
def ValidNet {n m : ℕ} (net : FinNet n m) : Prop :=
  (∀ e : Fin m, net.de e ≠ net.cr e ∧ 0 < net.liab e ∧ net.rank e < m) ∧
  (∀ e₁ e₂ : Fin m, net.de e₁ = net.de e₂ → net.rank e₁ = net.rank e₂ → e₁ = e₂)

/-- Payment on debt `e` under the edge-ranking allocation rule when banks hold total assets `a`. -/
def edgePay {n m : ℕ} (net : FinNet n m) (a : Fin n → ℕ) (e : Fin m) : ℕ :=
  let prior := ∑ e' ∈ Finset.univ.filter (fun e' : Fin m =>
    net.de e' = net.de e ∧ net.rank e' < net.rank e), net.liab e'
  min (net.liab e) (a (net.de e) - prior)

/-- `a` is a feasible asset vector satisfying `a v = ext v + ∑_{e into v} edgePay net a e`. -/
def IsFeasible {n m : ℕ} (net : FinNet n m) (a : Fin n → ℕ) : Prop :=
  ∀ v : Fin n, a v = net.ext v +
    ∑ e ∈ Finset.univ.filter (fun e : Fin m => net.cr e = v), edgePay net a e

/-- `a` is the clearing state of `net`: the coordinatewise largest feasible asset vector. -/
def IsClearing {n m : ℕ} (net : FinNet n m) (a : Fin n → ℕ) : Prop :=
  IsFeasible net a ∧ ∀ b : Fin n → ℕ, IsFeasible net b → ∀ v : Fin n, b v ≤ a v

/-- `e₁, e₂` form a valid debt swap: equal liabilities and four pairwise distinct banks. -/
def ValidSwap {n m : ℕ} (net : FinNet n m) (e₁ e₂ : Fin m) : Prop :=
  net.liab e₁ = net.liab e₂ ∧
  net.de e₁ ≠ net.de e₂ ∧ net.de e₁ ≠ net.cr e₁ ∧ net.de e₁ ≠ net.cr e₂ ∧
  net.de e₂ ≠ net.cr e₁ ∧ net.de e₂ ≠ net.cr e₂ ∧ net.cr e₁ ≠ net.cr e₂

/-- Result of swapping the creditors of `e₁` and `e₂` while keeping debtors, liabilities, and
ranks unchanged. -/
def applySwap {n m : ℕ} (net : FinNet n m) (e₁ e₂ : Fin m) : FinNet n m where
  ext := net.ext
  de := net.de
  cr := fun e => if e = e₁ then net.cr e₂ else if e = e₂ then net.cr e₁ else net.cr e
  liab := net.liab
  rank := net.rank

/-- The swap `(e₁, e₂)` is semi-positive: comparing clearing states before and after, neither
creditor's total assets decrease and exactly one of them strictly increases. -/
def IsSemiPositiveSwap {n m : ℕ} (net : FinNet n m) (e₁ e₂ : Fin m) : Prop :=
  ValidSwap net e₁ e₂ ∧
  ∃ a a' : Fin n → ℕ,
    IsClearing net a ∧ IsClearing (applySwap net e₁ e₂) a' ∧
    ((a (net.cr e₁) < a' (net.cr e₁) ∧ a (net.cr e₂) = a' (net.cr e₂)) ∨
     (a (net.cr e₁) = a' (net.cr e₁) ∧ a (net.cr e₂) < a' (net.cr e₂)))

/-- `swaps` is a valid sequence of semi-positive swaps applied sequentially from `net`, ending in
a network that admits no semi-positive swap. -/
def ValidSemiPosSeq {n m : ℕ} : FinNet n m → List (Fin m × Fin m) → Prop
  | net, [] => ¬ ∃ e₁ e₂ : Fin m, IsSemiPositiveSwap net e₁ e₂
  | net, (e₁, e₂) :: rest =>
      IsSemiPositiveSwap net e₁ e₂ ∧ ValidSemiPosSeq (applySwap net e₁ e₂) rest

/-- Prefix-free binary encoding of a financial network. -/
def encodeNet {n m : ℕ} (net : FinNet n m) : List Bool :=
  encodeNat n ++ encodeNat m ++
    ((List.finRange n).flatMap fun v => encodeNat (net.ext v)) ++
    ((List.finRange m).flatMap fun e =>
      encodeNat (net.de e).val ++ encodeNat (net.cr e).val ++
      encodeNat (net.liab e) ++ encodeNat (net.rank e))

/-- Prefix-free binary encoding of a sequence of edge-index swaps. -/
def encodeSwaps {m : ℕ} (swaps : List (Fin m × Fin m)) : List Bool :=
  swaps.flatMap (fun p => true :: encodeNat p.1.val ++ encodeNat p.2.val) ++ [false]

/-- There exists a deterministic polynomial-time algorithm solving SemiSwap: given any valid
financial network with edge-ranking rules (numbers in binary), it outputs a finite (possibly
empty) sequence of semi-positive debt swaps ending in a local optimum. -/
theorem main :
    ∃ f : List Bool → List Bool,
      PolyTimeFun f ∧
      ∀ (n m : ℕ) (net : FinNet n m), ValidNet net →
        ∃ swaps : List (Fin m × Fin m),
          f (encodeNet net) = encodeSwaps swaps ∧ ValidSemiPosSeq net swaps := by
  sorry

end OMA.S_finance_debt_swap_local_optimum
