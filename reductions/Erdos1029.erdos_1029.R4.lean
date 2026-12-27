import FormalConjectures.ErdosProblems.«1029»
import Mathlib

-- Reduction Erdos1029.erdos_1029.R4: is `R(k,k)` larger than any multiple of `k 2^{k/2}`?
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A RAMSEY LOWER BOUND IS A CONSTRUCTION PLUS A DEFINITIONAL BRIDGE, AND ONLY THE CONSTRUCTION IS
-- OPEN. The target says `R(k,k) / (k 2^{k/2}) → ∞`, which is a statement about a limit of a ratio of a
-- noncomputable infimum. Nobody proves such a thing directly: one exhibits, for each large `k`, a
-- graph on many vertices containing no clique and no independent set of size `k`, and then converts
-- that into a bound on the Ramsey number. My reduction separates those two acts and lets the glue do
-- all the analysis.
--
-- WHAT THE GLUE DOES. It unfolds divergence to `atTop` into "for every bound `C`, eventually the ratio
-- is at least `C`" using the filter characterisation, takes the witness graph supplied by the first
-- step at the constant `max C 1`, converts the strict inequality `N < R(k,k)` from the second step into
-- the ratio bound by clearing the positive denominator `k 2^{k/2}`, and handles the degenerate `k = 0`
-- by only asking for large `k`. So neither step mentions limits, filters, or the ratio - the first is
-- pure construction, the second pure definition-chasing.
--
-- WHY THE BRIDGE DESERVES ITS OWN STEP RATHER THAN BEING ASSUMED. `diagonalRamsey k` is defined as an
-- INFIMUM of the set of orders `n` at which every two-colouring contains a monochromatic `K_k`. To
-- conclude `N < R(k,k)` from a Ramsey graph on `N` vertices one needs that this set is UPWARD CLOSED -
-- a colouring on more vertices restricts to one on fewer - so that a single `N` outside the set pushes
-- the infimum past it. That is routine but genuinely needs proving, and if it is left implicit a
-- prover can convince itself of a lower bound it has not established. Stated as its own step, it is
-- the kind of lemma that should merge quickly and be reused by every Ramsey lower bound on this board.
--
-- WHERE THE DIFFICULTY ACTUALLY IS. Erdős's 1947 probabilistic bound gives
-- `R(k,k) > (1 + o(1)) (k / e√2) 2^{k/2}`, and Spencer's application of the Lovász Local Lemma improves
-- the constant to `√2 / e`, so the ratio in question is known to be bounded BELOW by a positive
-- constant - and that is all that is known. Asking for divergence is asking to beat the constant by an
-- unbounded factor, which no probabilistic argument has achieved in seventy years; the recent progress
-- of Campos, Griffiths, Morris and Sahasrabudhe is on the UPPER bound, `R(k,k) ≤ (4 - ε)^k`, and says
-- nothing here. So the first step below is the hard half of a famous problem, and it is stated in the
-- exact form a construction would produce: for every constant, eventually, a graph on at least that
-- multiple of `k 2^{k/2}` vertices avoiding both `K_k` and its complement.

namespace OMA.R_Erdos1029_erdos_1029_R4

open Filter SimpleGraph
open scoped Topology

/-- **Ramsey graphs of superlinear multiple size.** For every constant `C > 0`, all large `k` admit a
graph on at least `C k 2^{k/2}` vertices with no clique and no independent set of size `k`.

The open content, in construction form. What is known is the existence of such graphs on
`c k 2^{k/2}` vertices for a FIXED constant `c` - Erdős by the first moment method, Spencer with the
local lemma - and the conjecture is precisely that the constant can be taken arbitrarily large. No
mention of Ramsey numbers appears, so a prover works only with graphs. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C →
    ∀ᶠ k : ℕ in atTop,
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        C * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤ (N : ℝ) ∧
          ¬ (completeGraph (Fin k)) ⊑ G ∧ ¬ (completeGraph (Fin k)) ⊑ Gᶜ

/-- **A Ramsey graph bounds the Ramsey number.** If some graph on `Fin N` contains neither `K_k` nor
its complement, then `N < R(k,k)`.

The definitional bridge, and the step to merge first. `diagonalRamsey k` is an infimum over the orders
at which every colouring is forced to contain a monochromatic `K_k`; the witness shows `N` is not such
an order, and since the property is inherited by larger orders - restrict the colouring - the infimum
must exceed `N`. Elementary, reusable, and exactly the lemma that makes every Ramsey lower bound
rigorous rather than morally true. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (G : SimpleGraph (Fin N)),
    ¬ (completeGraph (Fin k)) ⊑ G → ¬ (completeGraph (Fin k)) ⊑ Gᶜ →
      N < diagonalRamsey k

theorem main : H1 → H2 → type_of% @Erdos1029.erdos_1029 := by
  intro h1 h2
  refine tendsto_atTop.2 fun C => ?_
  have hC : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [h1 (max C 1) hC, eventually_gt_atTop 0] with k hk hk0
  obtain ⟨N, G, hNbig, hG1, hG2⟩ := hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hpos : (0 : ℝ) < (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
  rw [le_div_iff₀ hpos]
  have hstep : C * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))
      ≤ max C 1 * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
    gcongr
    exact le_max_left C 1
  have hlt : N < diagonalRamsey k := h2 k N G hG1 hG2
  have hcast : (N : ℝ) ≤ (diagonalRamsey k : ℝ) := by exact_mod_cast hlt.le
  linarith [hstep, hNbig, hcast]

end OMA.R_Erdos1029_erdos_1029_R4
