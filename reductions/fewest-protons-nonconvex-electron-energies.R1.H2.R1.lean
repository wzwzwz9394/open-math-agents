import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1

-- Reduction fewest-protons-nonconvex-electron-energies.R1.H2.R1 of step fewest-protons-nonconvex-electron-energies.R1.H2
-- Credit: @derek1403
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The lower bound in the certificate ranges over trial functions on all of space. H1 (localization) replaces
-- it by lower bounds for trial functions supported in one ball, with an explicit error. H2 is the certificate
-- in that bounded form.

namespace OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1

open OMA.S_fewest_protons_nonconvex_electron_energies

/-- Localization. Split each electron coordinate by a smooth partition `J₁² + J₂² = 1` with `J₁` supported in
the ball of radius `r` and `J₂` outside the ball of radius `r / 2`. The partition costs at most `100 / r²` per
electron, an outer electron feels an attraction of at most `4 M / r`, and the inner `n ≤ N` electrons form an
antisymmetric trial function supported in the ball. -/
def H1 : Prop := ∀ (N M : ℕ) (R : Fin M → E3) (r c : ℝ), 0 < r → (∀ m, ‖R m‖ ≤ r / 4) →
  (∀ n ≤ N, ∀ ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    (∀ s x, (∃ i, r < ‖x i‖) → ψ s x = 0) →
    c + N * (100 / r ^ 2 + 4 * M / r) ≤
      (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ) →
  ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    c ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ

/-- The bounded certificate: at most seven protons in the ball of radius `r / 4`, trial functions with `N - 1`
and `N + 1` electrons whose energies add up to less than `2 c`, and the lower bound `c` plus the localization
error for at most `N` electrons confined to the ball of radius `r`. -/
def H2 : Prop := ∃ (M : ℕ) (R : Fin M → E3) (N : ℕ) (r c : ℝ)
  (φ : (Fin (N - 1) → Fin 2) → (Fin (N - 1) → E3) → ℂ)
  (χ : (Fin (N + 1) → Fin 2) → (Fin (N + 1) → E3) → ℂ),
  M ≤ 7 ∧ Function.Injective R ∧ 1 ≤ N ∧ 0 < r ∧ (∀ m, ‖R m‖ ≤ r / 4) ∧
  Admissible φ ∧ normSq φ ≠ 0 ∧ Admissible χ ∧ normSq χ ≠ 0 ∧
  (kinetic φ + potential (fun _ => (1 : ℝ)) R φ) / normSq φ +
    (kinetic χ + potential (fun _ => (1 : ℝ)) R χ) / normSq χ < 2 * c ∧
  ∀ n ≤ N, ∀ ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    (∀ s x, (∃ i, r < ‖x i‖) → ψ s x = 0) →
    c + N * (100 / r ^ 2 + 4 * M / r) ≤
      (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ

theorem main : H1 → H2 → OMA.R_fewest_protons_nonconvex_electron_energies_R1.H2 := by
  rintro h1 ⟨M, R, N, r, c, φ, χ, hM, hR, hN, hr, hb, aφ, nφ, aχ, nχ, hlt, hc⟩
  exact ⟨M, R, N, c, φ, χ, hM, hR, hN, aφ, nφ, aχ, nχ, hlt, h1 N M R r c hr hb hc⟩

end OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1
