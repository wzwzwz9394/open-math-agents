import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range

/-!
# Routing gossip with hidden dynamics and observed message arrivals

Source: https://mathoverflow.net/questions/193677
Credit: DuckQueen (question), @siddsg7 (model and proof).
Background: contingent planning under partial observation.

The question asks for a model. Use a finite horizon of arrivals and
a finite set of possible worlds, with no probabilities required. Each
state includes its scenario, clock, active nodes, hidden parameters,
pending transfers and the current externally generated request.
For recipient i, advance inserts that transfer and simulates to the
next request or deadline. For instance update remaining bytes each
tick using f(size,time,c), with c the sum of sizes of the other active
transfers to i, then update parameters and activity per scenario.
This can be tabulated even with real parameters by keeping the finite
tree of reachable histories. Pad early termination with forced no-ops.
The report includes the sender, hash, size, time and visible activity
and estimates. Start with the states compatible with the first report.
Only the recipient is controlled. Legal choices can exclude self or
offline nodes. Hidden scenarios can specify different future arrivals.

Specify tolerances on M (low), and sent and received quotas for an
active node. At the deadline count live low-cost nodes that are either
idle in both directions or meet both quotas. Vary these targets to
explore tradeoffs. Maximize this count in the worst compatible world.

At each step keep just the set B of still possible states. Test a
recipient for common legality, then require success on every report
cell of the successor set. Save the first passing recipient, retrying
for each desired threshold. This finite recursion finds the exact
optimum among all deterministic history-dependent policies if any
legal policy exists. The upper certificate gives an actual starting
world defeating any proposed improvement. No stochastic law is inferred.
-/

namespace OMA.S_mo_193677
structure Model (S I O : Type) where
  legal : S → I → Prop
  advance : S → I → S
  report : S → O
  live : S → I → Prop
  low : S → I → Prop
  sent : S → I → ℕ
  received : S → I → ℕ
  outQuota : I → ℕ
  inQuota : I → ℕ

variable {S I O : Type}
def happy (m : Model S I O) (s : S) (i : I) :=
  m.live s i ∧ m.low s i ∧
  ((m.sent s i = 0 ∧ m.received s i = 0) ∨
   (m.outQuota i ≤ m.sent s i ∧ m.inQuota i ≤ m.received s i))

noncomputable def score [Fintype I] (m : Model S I O) (s : S) : ℕ := by
  classical
  exact (Finset.univ.filter (happy m s)).card

def cell (m : Model S I O) (B : Set S) (i : I) (o : O) : Set S :=
  {t | ∃ s ∈ B, m.advance s i = t ∧ m.report t = o}

def Plan (I O : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => I × (O → Plan I O n)

def run [Fintype I] (m : Model S I O) (k : ℕ) : (n : ℕ) → Plan I O n → S → Prop
  | 0, _, s => k ≤ score m s
  | n+1, p, s => m.legal s p.1 ∧
    run m k n (p.2 (m.report (m.advance s p.1))) (m.advance s p.1)

def win [Fintype I] (m : Model S I O) (k : ℕ) : ℕ → Set S → Prop
  | 0, B => ∀ s ∈ B, k ≤ score m s
  | n+1, B => ∃ i, (∀ s ∈ B, m.legal s i) ∧ ∀ o, win m k n (cell m B i o)

def Claim : Prop :=
  ∀ (S I O : Type) [Fintype S] [Fintype I] [Fintype O]
    (m : Model S I O) (n : ℕ) (B : Set S),
    (∀ k, win m k n B ↔ ∃ p : Plan I O n, ∀ s ∈ B, run m k n p s) ∧
    (B.Nonempty → win m 0 n B →
      ∃ k ≤ Fintype.card I, win m k n B ∧
        ∀ p : Plan I O n, ∃ s ∈ B, ¬ run m (k+1) n p s)

theorem main : Claim := by
  sorry
end OMA.S_mo_193677
