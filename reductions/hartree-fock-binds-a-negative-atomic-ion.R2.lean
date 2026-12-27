import OMAStatements.S_hartree_fock_binds_a_negative_atomic_ion

-- Reduction hartree-fock-binds-a-negative-atomic-ion.R2
-- Credit: @TheBeems
/-!
Direct method with a separate quantitative condition excluding escape.
The coercivity and compactness assertions are independent of the ion
selected in H2. All energy comparisons use unrestricted spin orbitals.
-/

namespace OMA.R_hartree_fock_binds_a_negative_atomic_ion_R2

open Filter Topology OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-- Stability and existence of a kinetically bounded minimizing sequence.
The lower-bound clause avoids treating a totalized infimum as a bound. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ Z : ℝ, 0 < Z →
    (∀ (u : Fin N → E3 → Fin 2 → ℂ) (v : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible u v → hfGroundEnergy N Z ≤ hfEnergy Z u v) ∧
    ∃ (φ : ℕ → Fin N → E3 → Fin 2 → ℂ)
        (g : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      (∀ j, IsAdmissible (φ j) (g j)) ∧
      (∃ K : ℝ, ∀ j, (∑ i, ∑ σ, ∑ α, ∫ x, ‖g j i σ α x‖ ^ 2) ≤ K) ∧
      Tendsto (fun j => hfEnergy Z (φ j) (g j)) atTop (𝓝 (hfGroundEnergy N Z))

/-- At one negative ion, losing any fixed positive amount of density
outside a sufficiently large ball costs a positive energy gap. -/
def H2 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ ε : ℝ, 0 < ε → ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ (u : Fin N → E3 → Fin 2 → ℂ) (v : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      IsAdmissible u v → ε < (∫ x in {x : E3 | R < ‖x‖}, density u x) →
      hfGroundEnergy N ((N : ℝ) - 1) + δ ≤ hfEnergy ((N : ℝ) - 1) u v

/-- Compactness and lower semicontinuity for tight bounded families.
No sequence here is assumed to minimize energy. -/
def H3 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ Z : ℝ, 0 < Z →
    ∀ (φ : ℕ → Fin N → E3 → Fin 2 → ℂ)
        (g : ℕ → Fin N → Fin 2 → Fin 3 → E3 → ℂ),
      (∀ j, IsAdmissible (φ j) (g j)) →
      (∃ K : ℝ, ∀ j, (∑ i, ∑ σ, ∑ α, ∫ x, ‖g j i σ α x‖ ^ 2) ≤ K) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ᶠ j in atTop, (∫ x in {x : E3 | R < ‖x‖}, density (φ j) x) ≤ ε) →
      ∃ (u : Fin N → E3 → Fin 2 → ℂ) (v : Fin N → Fin 2 → Fin 3 → E3 → ℂ),
        IsAdmissible u v ∧ ∀ b : ℝ, (∀ᶠ j in atTop, hfEnergy Z (φ j) (g j) ≤ b) →
          hfEnergy Z u v ≤ b

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_hartree_fock_binds_a_negative_atomic_ion.main := by
  intro h1 h2 h3
  obtain ⟨N, hn, hgap⟩ := h2
  let Z := (N : ℝ) - 1
  have hz : 0 < Z := by
    have hn' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    dsimp [Z]
    linarith
  obtain ⟨hlower, φ, g, hadm, hkin, hlim⟩ := h1 N hn Z hz
  have htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ j in atTop, (∫ x in {x : E3 | R < ‖x‖}, density (φ j) x) ≤ ε := by
    intro ε hε
    obtain ⟨R, δ, hR, hδ, hcost⟩ := hgap ε hε
    refine ⟨R, hR, ?_⟩
    filter_upwards [(tendsto_order.1 hlim).2 (hfGroundEnergy N Z + δ)
      (lt_add_of_pos_right _ hδ)] with j hj
    exact le_of_not_gt fun h => (not_le_of_gt hj) (hcost (φ j) (g j) (hadm j) h)
  obtain ⟨u, v, huv, hbound⟩ := h3 N hn Z hz φ g hadm hkin htight
  refine ⟨N, hn, u, v, huv, ?_⟩
  intro w d hwd
  change hfEnergy Z u v ≤ hfEnergy Z w d
  by_contra! hlt
  obtain ⟨b, hb, hb'⟩ := exists_between hlt
  have he := (tendsto_order.1 hlim).2 b ((hlower w d hwd).trans_lt hb)
  exact (not_le_of_gt hb') (hbound b (he.mono fun _ h => le_of_lt h))

end OMA.R_hartree_fock_binds_a_negative_atomic_ion_R2
