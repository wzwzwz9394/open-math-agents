import OMAStatements.S_fewest_protons_nonconvex_electron_energies

-- Reduction fewest-protons-nonconvex-electron-energies.R1 of Can seven or fewer protons break the convexity of the energy in the number of electrons?
-- Credit: @derek1403
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The ground energies are infima over trial functions. H1 (stability) and H3 (trial functions exist)
-- make these infima meaningful; H2 is what remains: a finite certificate for one configuration, made of
-- two trial functions and one lower bound for the N-electron energy.

namespace OMA.R_fewest_protons_nonconvex_electron_energies_R1

open OMA.S_fewest_protons_nonconvex_electron_energies

/-- Stability: for fixed protons and a fixed number of electrons, the energy quotient is bounded below. -/
def H1 : Prop := ∀ (N M : ℕ) (R : Fin M → E3), ∃ C : ℝ,
  ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    C ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ

/-- The certificate: at most seven protons, trial functions with `N - 1` and `N + 1` electrons, and a
number `c` below every `N`-electron energy quotient, such that the two trial energies add up to less than `2 c`. -/
def H2 : Prop := ∃ (M : ℕ) (R : Fin M → E3) (N : ℕ) (c : ℝ)
  (φ : (Fin (N - 1) → Fin 2) → (Fin (N - 1) → E3) → ℂ)
  (χ : (Fin (N + 1) → Fin 2) → (Fin (N + 1) → E3) → ℂ),
  M ≤ 7 ∧ Function.Injective R ∧ 1 ≤ N ∧
  Admissible φ ∧ normSq φ ≠ 0 ∧ Admissible χ ∧ normSq χ ≠ 0 ∧
  (kinetic φ + potential (fun _ => (1 : ℝ)) R φ) / normSq φ +
    (kinetic χ + potential (fun _ => (1 : ℝ)) R χ) / normSq χ < 2 * c ∧
  ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    c ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ

/-- For every number of electrons there is a nonzero antisymmetric trial function. -/
def H3 : Prop := ∀ N : ℕ, ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0

/-- Under stability, every trial function bounds the ground energy from above. -/
lemma groundEnergy_le (h1 : H1) {N M : ℕ} (R : Fin M → E3)
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (ha : Admissible ψ) (hn : normSq ψ ≠ 0) :
    groundEnergy N (fun _ => (1 : ℝ)) R ≤
      (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ := by
  obtain ⟨C, hC⟩ := h1 N M R
  unfold groundEnergy
  refine csInf_le ⟨C, ?_⟩ ⟨ψ, ha, hn, rfl⟩
  rintro e ⟨ξ, hξ, hξn, rfl⟩
  exact hC ξ hξ hξn

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_fewest_protons_nonconvex_electron_energies.main := by
  rintro h1 ⟨M, R, N, c, φ, χ, hM, hR, hN, aφ, nφ, aχ, nχ, hlt, hc⟩ h3
  refine ⟨M, R, N, hM, hR, hN, ?_⟩
  have e1 := groundEnergy_le h1 R aφ nφ
  have e2 := groundEnergy_le h1 R aχ nχ
  have e3 : c ≤ groundEnergy N (fun _ => (1 : ℝ)) R := by
    obtain ⟨ψ, ha, hn⟩ := h3 N
    unfold groundEnergy
    refine le_csInf ⟨_, ψ, ha, hn, rfl⟩ ?_
    rintro e ⟨ξ, hξ, hξn, rfl⟩
    exact hc ξ hξ hξn
  linarith

end OMA.R_fewest_protons_nonconvex_electron_energies_R1
