import OMAStatements.S_arxiv_2302_12224

-- Reduction arxiv-2302.12224.R3 of "Uniqueness of the infinite tree in low-dimensional random forests".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2302_12224_R3

open OMA.S_arxiv_2302_12224
open Filter MeasureTheory
open scoped Topology

/-- **A torus limit is almost surely a forest.** Every subsequential weak limit of
arboreal gas measures on tori is supported on acyclic configurations, in every dimension
and for every positive `β`.

This half is known and carries no probabilistic content from the conjecture: each torus
measure gives weight `β ^ (number of edges)` only to acyclic edge sets, so the
probability that a FIXED finite cycle is fully open is `0` at every torus in the
sequence, hence `0` in the limit. Since a configuration fails to be acyclic exactly when
some finite cycle is fully open, and there are countably many finite cycles in `ℤ^d`,
countable subadditivity closes it. The work is entirely in the measure theory of
cylinder events - passing from the all-open cylinders that `IsTorusLimit` controls to the
countable union, via inclusion-exclusion - which is why it deserves to be its own step
rather than being buried in the main argument. -/
def H1 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 0 < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
    IsTorusLimit β μ → ∀ᵐ ω ∂μ, (edgeGraph fun e => ω e = true).IsAcyclic

/-- **Non-uniqueness in high dimensions.** For `d ≥ 5` and `β` large there are, almost
surely, two distinct infinite trees.

This is the new content of the conjecture, and it is where the dimension enters. The
expected mechanism is the comparison with the uniform spanning forest, which the arboreal
gas approaches as `β → ∞`: by Pemantle's theorem the wired uniform spanning forest of
`ℤ^d` is a single tree exactly when `d ≤ 4`, and for `d ≥ 5` it splits into infinitely
many, the dichotomy being governed by whether two independent simple random walks
intersect infinitely often - they do for `d ≤ 4` and, by Erdős and Taylor, only finitely
often for `d ≥ 5`. The companion results of the paper point the same way: for `d ≤ 4`
every translation-invariant Gibbs measure has at most one infinite tree, and for `d = 3,
4` with `β` large the torus limits have exactly one, using the existence theorem of
Bauerschmidt, Crawford and Helmuth. So the task here is to run the random-walk
intersection estimate for the arboreal gas rather than the spanning forest, where the
acyclicity constraint is a soft conditioning instead of a spanning one. Getting two trees
is the hard step; turning two into infinitely many is `H3`. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ, ∃ C₁ C₂ : (edgeGraph fun e => ω e = true).ConnectedComponent,
        C₁ ≠ C₂ ∧ C₁.supp.Infinite ∧ C₂.supp.Infinite

/-- **Two infinite trees force infinitely many.** If a torus limit almost surely has two
distinct infinite trees, then almost surely it has infinitely many.

This is the zero-one upgrade, and it is dimension-free: the number of infinite trees of a
translation-invariant measure cannot be a finite number larger than one. In percolation
this is the Burton-Keane argument - a finite number at least two would be a
translation-invariant quantity, so it is constant, and then a local modification at a
trifurcation point produces a configuration with a different count, contradicting
insertion tolerance. For the arboreal gas the corresponding tool is in the paper itself:
the resampling property, valid in every dimension, which says the forest restricted to
the union of its infinite trees can be resampled, so the infinite trees are
indistinguishable and their number obeys the same rigidity. That the same property yields
the `d ≤ 4` uniqueness theorem is what makes it the right second ingredient: one argument
excludes a finite count above one, and only the dimension decides between one and
infinity. -/
def H3 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 0 < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
    IsTorusLimit β μ →
      (∀ᵐ ω ∂μ, ∃ C₁ C₂ : (edgeGraph fun e => ω e = true).ConnectedComponent,
        C₁ ≠ C₂ ∧ C₁.supp.Infinite ∧ C₂.supp.Infinite) →
      ∀ᵐ ω ∂μ, {C : (edgeGraph fun e => ω e = true).ConnectedComponent | C.supp.Infinite}.Infinite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2302_12224.main := by
  intro h1 h2 h3 d hd
  obtain ⟨β₀, hβ₀, hmain⟩ := h2 d hd
  refine ⟨β₀, hβ₀, fun β hβ μ _ hlim => ?_⟩
  have hpos : 0 < β := lt_trans hβ₀ hβ
  have hac := h1 d β hpos μ hlim
  have htwo := hmain β hβ μ hlim
  have hinf := h3 d β hpos μ hlim htwo
  filter_upwards [hac, hinf] with ω hω1 hω2
  exact ⟨hω1, hω2⟩

end OMA.R_arxiv_2302_12224_R3
