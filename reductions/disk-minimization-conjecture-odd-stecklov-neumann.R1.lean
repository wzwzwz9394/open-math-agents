import OMAStatements.S_disk_minimization_conjecture_odd_stecklov_neumann

/-!
# A Fourier criterion for odd eigenvalues on the disk

Use the frequency k+1. A cosine superlevel set at height cos(πα) is
a rotation of the prescribed arcs up to endpoints. Its cosine integral
is 2 sin(πα), because each of the k+1 arcs contributes that number
divided by k+1. The first child asks for the sharp moment bound and
its equality geometry, independently of all eigenvalues.

The last child is a spectral separation estimate for a trial space:
at positive moment deficit, the gain must be uniform over all admissible
tuples. A strict inequality depending on the tuple could disappear
when taking the infimum. Nonemptiness and boundedness are kept separate
to account for the totalized real extrema.
Credit: @TheBeems
-/

namespace OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann MeasureTheory

/-- A common deficit over all phases, positive unless the set is extremal. -/
def H1 : Prop := ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
    ∀ Γ : Set ℝ, Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →
    volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
    ∃ ε : ℝ, 0 ≤ ε ∧ (∀ ϕ : ℝ, (∫ θ in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (θ - ϕ))) ≤
      2 * Real.sin (Real.pi * α) - ε) ∧
    (ε = 0 → ∃ ϕ : ℝ,
      volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
      volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0)

/-- Well-posedness of the two extrema for the competitor. -/
def H2 : Prop := ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
    ∀ Γ : Set ℝ, Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →
    volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
    (∃ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j))) ∧
    ∀ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j)) →
      BddAbove {r : ℝ | ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧
        r = dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /
        bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)}

/-- One witness direction in each tuple with a gain independent of the tuple. -/
def H3 : Prop := ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
    ∀ ε : ℝ, 0 ≤ ε → ∃ δ : ℝ, 0 ≤ δ ∧ (0 < ε → 0 < δ) ∧
    ∀ Γ : Set ℝ, Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →
    volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
    (∀ ϕ : ℝ, (∫ θ in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (θ - ϕ))) ≤
      2 * Real.sin (Real.pi * α) - ε) →
    ∀ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j)) →
      ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧
        steklovEig k (symArcs α (k + 1)) + δ ≤
        dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /
        bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.main := by
  intro moment regular spectral k hk odd α ha hb Γ hsub hmeas hvol
  obtain ⟨ε, he, hcos, rigid⟩ := moment k hk odd α ha hb Γ hsub hmeas hvol
  obtain ⟨nonempty, bounded⟩ := regular k hk odd α ha hb Γ hsub hmeas hvol
  obtain ⟨δ, hd, strict, improve⟩ := spectral k hk odd α ha hb ε he
  have gap : steklovEig k (symArcs α (k + 1)) + δ ≤ steklovEig k Γ := by
    unfold steklovEig
    refine le_csInf ?_ ?_
    · obtain ⟨u, hu⟩ := nonempty
      exact ⟨rayleighMax k Γ u, u, hu, rfl⟩
    · intro m hm
      obtain ⟨u, hu, rfl⟩ := hm
      obtain ⟨c, hc, hl⟩ := improve Γ hsub hmeas hvol hcos u hu
      refine hl.trans ?_
      unfold rayleighMax
      exact le_csSup (bounded u hu) ⟨c, hc, rfl⟩
  refine ⟨by linarith only [gap, hd], ?_⟩
  intro eq
  apply rigid
  by_contra h
  have hpos := strict (lt_of_le_of_ne he (Ne.symm h))
  linarith only [gap, eq, hpos]

end OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1
