import OMAStatements.S_arxiv_2303_16475

-- Reduction arxiv-2303.16475.R2 of Spectral pseudorandomness and the road to improved clique number bounds for Paley graphs
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2303_16475_R2

/-- For primes `p ≡ 1 (mod 4)`, squareness of a difference is symmetric. -/
private def paley (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun x y => IsSquare (x - y)

private def localVertices {p : ℕ} (I : Finset (ZMod p)) : Set (ZMod p) :=
  {x | x ∉ I ∧ ∀ y ∈ I, ¬ (paley p).Adj x y}

private noncomputable def adjacencySpectrum {V : Type*} [Finite V] (G : SimpleGraph V) :
    Set ℝ := by
  classical
  letI := Fintype.ofFinite V
  let h : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  exact Set.range h.eigenvalues

private lemma adjacencySpectrum_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    (adjacencySpectrum G).Finite := by
  classical
  letI := Fintype.ofFinite V
  exact Set.finite_range _

/-- **The edge is reached.** Some eigenvalue of the localized graph lies, after
rescaling, at or below the left edge `-2√(2^a - 1)` of the Kesten-McKay law, up
to `ε`. This is the half that follows from bulk information: weak convergence of
the empirical spectral distribution to the Kesten-McKay law with parameter `2^a`
puts positive mass arbitrarily close to the left edge, so some eigenvalue must
appear there. The character sum estimates giving that weak convergence are proved
for `a = 1` in the source. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p ≥ P, ∀ hp : p.Prime, p % 4 = 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ I : Finset (ZMod p), I.card = a → (paley p).IsIndepSet (I : Set (ZMod p)) →
        ∃ μ ∈ adjacencySpectrum ((paley p).induce (localVertices I)),
          (2 : ℝ) ^ (a + 1) / Real.sqrt p * μ ≤ -(2 * Real.sqrt ((2 : ℝ) ^ a - 1)) + ε

/-- **No eigenvalue falls below the edge.** Every eigenvalue of the localized
graph is, after rescaling, at least `-2√(2^a - 1) - ε`: there is no outlier below
the left edge of the Kesten-McKay law. This is the hard half - it is exactly what
weak convergence of the spectral distribution does *not* give, since a vanishing
proportion of eigenvalues can escape the support, and it is the statement that
would improve the clique number bounds for Paley graphs when `a ≥ 3`. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p ≥ P, ∀ hp : p.Prime, p % 4 = 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ I : Finset (ZMod p), I.card = a → (paley p).IsIndepSet (I : Set (ZMod p)) →
        ∀ μ ∈ adjacencySpectrum ((paley p).induce (localVertices I)),
          -(2 * Real.sqrt ((2 : ℝ) ^ a - 1)) - ε ≤ (2 : ℝ) ^ (a + 1) / Real.sqrt p * μ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_16475.main := by
  intro h1 h2 a ha ε hε
  obtain ⟨P1, hP1⟩ := h1 a ha (ε / 2) (by linarith)
  obtain ⟨P2, hP2⟩ := h2 a ha (ε / 2) (by linarith)
  refine ⟨max P1 P2, fun p hp hprime hmod I hcard hindep => ?_⟩
  letI : NeZero p := ⟨hprime.ne_zero⟩
  have hp1 := hP1 p (le_trans (le_max_left _ _) hp) hprime hmod I hcard hindep
  have hp2 := hP2 p (le_trans (le_max_right _ _) hp) hprime hmod I hcard hindep
  obtain ⟨μ, hμmem, hμle⟩ := hp1
  have hne : (adjacencySpectrum ((paley p).induce (localVertices I))).Nonempty := ⟨μ, hμmem⟩
  have hfin : (adjacencySpectrum ((paley p).induce (localVertices I))).Finite :=
    adjacencySpectrum_finite _
  have hleast : IsLeast (adjacencySpectrum ((paley p).induce (localVertices I)))
      (sInf (adjacencySpectrum ((paley p).induce (localVertices I)))) :=
    ⟨hne.csInf_mem hfin, fun b hb => csInf_le hfin.bddBelow hb⟩
  refine ⟨_, hleast, ?_⟩
  have hc : (0 : ℝ) < (2 : ℝ) ^ (a + 1) / Real.sqrt p := by
    have : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hprime.pos)
    positivity
  have h_le : (2 : ℝ) ^ (a + 1) / Real.sqrt p *
      sInf (adjacencySpectrum ((paley p).induce (localVertices I)))
      ≤ -(2 * Real.sqrt ((2 : ℝ) ^ a - 1)) + ε / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (hleast.2 hμmem) hc.le) hμle
  have h_ge := hp2 _ hleast.1
  rw [abs_lt]
  constructor <;> linarith

end OMA.R_arxiv_2303_16475_R2
