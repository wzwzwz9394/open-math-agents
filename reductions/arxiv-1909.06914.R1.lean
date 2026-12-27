import OMAStatements.S_arxiv_1909_06914

-- Reduction arxiv-1909.06914.R1 of Conjecture 6.2 of arXiv:1909.06914
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_1909_06914_R1

open Filter MeasureTheory
open scoped Topology

private abbrev Rule (r n : ℕ) := (Fin r → Fin n) → Fin n

private def evolve {r n σ : ℕ} (rule : Rule r n) (word : ZMod σ → Fin n) :
    ZMod σ → Fin n :=
  fun i => rule (fun j => word (i + (j.val : ZMod σ) - ((r - 1 : ℕ) : ZMod σ)))

private def hasSpatialPeriodExactly {σ n : ℕ} (word : ZMod σ → Fin n) : Prop :=
  ∀ shift : ZMod σ, shift ≠ 0 → ∃ i : ZMod σ, word (i + shift) ≠ word i

private def realizesPeriod {r n : ℕ} (σ : ℕ) (rule : Rule r n) (t : ℕ) : Prop :=
  0 < t ∧ ∃ word : ZMod σ → Fin n,
    hasSpatialPeriodExactly word ∧ (evolve rule)^[t] word = word ∧
      ∀ u : ℕ, 0 < u → u < t → (evolve rule)^[u] word ≠ word

private noncomputable def longestPeriod {r n : ℕ} (σ : ℕ) (rule : Rule r n) : ℕ :=
  sSup {t : ℕ | realizesPeriod σ rule t}

private noncomputable def uniformCDF (r σ n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Rule r n)).filter (fun rule =>
      (longestPeriod σ rule : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x)).card : ℝ) /
    (Fintype.card (Rule r n) : ℝ)

/-- **A limit law exists.** The rescaled longest minimal temporal period converges in
distribution to *some* probability law on the line, at every continuity point.

This is the analytic half: tightness of the family together with convergence of the
distribution functions. The scaling `n ^ (σ / 2)` is forced by random-mapping
heuristics, and the case `r = 1` shows why. For `r = 1` the local rule is a single
uniform function `f` on `n` states applied independently at each site, so a word has
temporal period `t` exactly when `f ^ t` fixes each of its letters; the minimal period
is therefore the least common multiple of the lengths of the `f`-cycles carrying the
`σ` letters, and the longest one is obtained by choosing `σ` letters on cycles of
coprime lengths. Cycle lengths of a uniform random map on `n` points are of order
`√n`, with the normalised lengths following a Poisson-Dirichlet-type law, so a product
of `σ` of them is of order `n ^ (σ / 2)` - exactly the normalisation here - and the
limit law is the law of that product. For `r ≥ 2` the induced map on the `n ^ σ`
words of spatial period `σ` is no longer a uniform random map: it commutes with the
cyclic shift and its values at overlapping windows are coupled through the shared
letters, so the classical random-mapping limit theorems do not apply, and proving even
tightness requires new input. -/
def H1 : Prop :=
  ∀ r σ : ℕ, 1 ≤ r → 1 ≤ σ →
    ∃ law : Measure ℝ, IsProbabilityMeasure law ∧
      ∀ x : ℝ, law {x} = 0 →
        Tendsto (fun n : ℕ => uniformCDF r σ n x) atTop (𝓝 (law (Set.Iic x)).toReal)

/-- **Any limit law is nondegenerate.** No limit law of the rescaled longest period
puts all its mass at a single point.

This is the probabilistic half, and it is what makes the conjecture a statement about
fluctuations rather than a law of large numbers: the longest period is NOT
concentrated, it has genuine spread at the scale `n ^ (σ / 2)`. Degeneracy would mean
the largest cycle length of the induced dynamics concentrates, whereas for the random
mapping comparison the largest cycle is spread out over its whole scale - its
normalised length has a continuous nondegenerate law, with no atom. Separating this
from `H1` is the right split because the two halves need different tools: `H1` needs
tightness and convergence of distribution functions, while `H2` needs an anti-
concentration estimate showing the longest period is not asymptotically deterministic,
for instance a lower bound on the probability that it exceeds `C n ^ (σ / 2)` together
with an upper bound on the probability that it exceeds `C' n ^ (σ / 2)`, with
`C < C'` both of positive probability. Stated for every law satisfying the conclusion
of `H1`, so that the two steps compose without fixing a particular limit in advance. -/
def H2 : Prop :=
  ∀ r σ : ℕ, 1 ≤ r → 1 ≤ σ →
    ∀ law : Measure ℝ, IsProbabilityMeasure law →
      (∀ x : ℝ, law {x} = 0 →
        Tendsto (fun n : ℕ => uniformCDF r σ n x) atTop (𝓝 (law (Set.Iic x)).toReal)) →
      ∀ x : ℝ, law {x} ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_06914.main := by
  intro h1 h2 r σ hr hσ
  obtain ⟨law, hprob, hconv⟩ := h1 r σ hr hσ
  exact ⟨law, hprob, h2 r σ hr hσ law hprob hconv, hconv⟩

end OMA.R_arxiv_1909_06914_R1
