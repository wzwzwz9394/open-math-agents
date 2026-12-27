import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1

-- Reduction fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1 of step fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2
-- Credit: @derek1403
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The lower bounds for confined electrons are reduced to one inequality on a finite lattice. H1 pads n < N
-- electrons to exactly N, H2 removes the Coulomb singularities, H3 passes from functions to cell averages.
-- H4 is the certificate, whose lower bound now concerns a finite-dimensional quadratic form.

namespace OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1

open OMA.S_fewest_protons_nonconvex_electron_energies MeasureTheory

/-- Padding. Put the missing `N - n` electrons in smooth bumps of radius `r`, centred at distances
`3 r, 6 r, …, 3 N r` from the origin, and antisymmetrize. Each bump has kinetic energy at most `100 / r²`,
each new pair repels by at most `1 / r`, and the attraction only lowers the energy. -/
def H1 : Prop := ∀ (N M : ℕ) (R : Fin M → E3) (r k : ℝ), 0 < r →
  (∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    (∀ s x, (∃ i, (3 * N + 4) * r < ‖x i‖) → ψ s x = 0) →
    k ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ) →
  ∀ n ≤ N, ∀ ψ : (Fin n → Fin 2) → (Fin n → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
    (∀ s x, (∃ i, r < ‖x i‖) → ψ s x = 0) →
    k - N * (100 / r ^ 2 + N / r) ≤
      (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ

/-- Capping. By Hardy's inequality the part of `1 / |x|` above `1 / η` costs at most the fraction `4 η` of the
kinetic energy, for each nucleus. The capped potential is then bounded below by a function `v` of the cell of
side `h` that contains the electrons. -/
def H2 : Prop := ∀ (N M : ℕ) (R : Fin M → E3) (η h : ℝ) (v : (Fin N → Fin 3 → ℤ) → ℝ), 0 < η → 0 < h →
  (∀ x : Fin N → E3, v (fun i a => ⌊x i a / h⌋) ≤
    (∑ i, ∑ m, -(1 / max (dist (x i) (R m)) η)) +
      ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) →
  ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ →
    (1 - 4 * M * η) * kinetic ψ + ∑ s, ∫ x, v (fun i a => ⌊x i a / h⌋) * ‖ψ s x‖ ^ 2 ≤
      kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ

/-- Discretization. Replace a function by its averages over the cells of side `h`. The part `t` of the kinetic
energy bounds the lattice kinetic energy of the averages, and by the Poincaré inequality the part `δ` controls
the deviation from the averages. -/
def H3 : Prop := ∀ (N K : ℕ) (h t δ B κ : ℝ) (v : (Fin N → Fin 3 → ℤ) → ℝ),
  0 < h → 0 ≤ t → 0 ≤ δ → (∀ k, -B ≤ v k) → κ + B ≤ δ / (2 * h ^ 2) →
  (∀ u : (Fin N → Fin 2) → (Fin N → Fin 3 → ℤ) → ℂ,
    (∀ (σ : Equiv.Perm (Fin N)) s k, u (s ∘ σ) (k ∘ σ) = (Equiv.Perm.sign σ : ℤ) * u s k) →
    (∀ s k, (∃ i a, (K : ℤ) < |k i a|) → u s k = 0) →
    κ * ∑ s, ∑ k ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ) - 1) (K + 1),
        ‖u s k‖ ^ 2 ≤
      ∑ s, ∑ k ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ) - 1) (K + 1),
        (t / (2 * h ^ 2) * ∑ i, ∑ a, ‖u s (k + Pi.single i (Pi.single a 1)) - u s k‖ ^ 2 +
          v k * ‖u s k‖ ^ 2)) →
  ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ →
    (∀ s x, (∃ i, K * h < ‖x i‖) → ψ s x = 0) →
    κ * normSq ψ ≤ (t + δ) * kinetic ψ + ∑ s, ∫ x, v (fun i a => ⌊x i a / h⌋) * ‖ψ s x‖ ^ 2

/-- The lattice certificate: at most seven protons, trial functions with `N - 1` and `N + 1` electrons whose
energies add up to less than `2 c`, and a lower bound for antisymmetric functions on a finite lattice that
exceeds `c` by the errors of all the steps. -/
def H4 : Prop := ∃ (M : ℕ) (R : Fin M → E3) (N K : ℕ) (r c η h t δ B κ : ℝ) (v : (Fin N → Fin 3 → ℤ) → ℝ)
  (φ : (Fin (N - 1) → Fin 2) → (Fin (N - 1) → E3) → ℂ)
  (χ : (Fin (N + 1) → Fin 2) → (Fin (N + 1) → E3) → ℂ),
  M ≤ 7 ∧ Function.Injective R ∧ 1 ≤ N ∧ 0 < r ∧ (∀ m, ‖R m‖ ≤ r / 4) ∧
  Admissible φ ∧ normSq φ ≠ 0 ∧ Admissible χ ∧ normSq χ ≠ 0 ∧
  (kinetic φ + potential (fun _ => (1 : ℝ)) R φ) / normSq φ +
    (kinetic χ + potential (fun _ => (1 : ℝ)) R χ) / normSq χ < 2 * c ∧
  0 < η ∧ 0 < h ∧ 0 ≤ t ∧ 0 ≤ δ ∧ t + δ ≤ 1 - 4 * M * η ∧ (3 * N + 4) * r ≤ K * h ∧
  (∀ k, -B ≤ v k) ∧ κ + B ≤ δ / (2 * h ^ 2) ∧
  c + N * (100 / r ^ 2 + 4 * M / r) + N * (100 / r ^ 2 + N / r) ≤ κ ∧
  (∀ x : Fin N → E3, v (fun i a => ⌊x i a / h⌋) ≤
    (∑ i, ∑ m, -(1 / max (dist (x i) (R m)) η)) +
      ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) ∧
  ∀ u : (Fin N → Fin 2) → (Fin N → Fin 3 → ℤ) → ℂ,
    (∀ (σ : Equiv.Perm (Fin N)) s k, u (s ∘ σ) (k ∘ σ) = (Equiv.Perm.sign σ : ℤ) * u s k) →
    (∀ s k, (∃ i a, (K : ℤ) < |k i a|) → u s k = 0) →
    κ * ∑ s, ∑ k ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ) - 1) (K + 1),
        ‖u s k‖ ^ 2 ≤
      ∑ s, ∑ k ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ) - 1) (K + 1),
        (t / (2 * h ^ 2) * ∑ i, ∑ a, ‖u s (k + Pi.single i (Pi.single a 1)) - u s k‖ ^ 2 +
          v k * ‖u s k‖ ^ 2)

lemma kinetic_nonneg {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : 0 ≤ kinetic ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma normSq_nonneg {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem main : H1 → H2 → H3 → H4 → OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1.H2 := by
  rintro h1 h2 h3 ⟨M, R, N, K, r, c, η, h, t, δ, B, κ, v, φ, χ, hM, hR, hN, hr, hb, aφ, nφ, aχ, nχ, hlt,
    hη, hh, ht, hδ, htδ, hK, hB, hκ, hc, hv, hu⟩
  refine ⟨M, R, N, r, c, φ, χ, hM, hR, hN, hr, hb, aφ, nφ, aχ, nχ, hlt, ?_⟩
  have exact_N : ∀ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
      (∀ s x, (∃ i, (3 * N + 4) * r < ‖x i‖) → ψ s x = 0) →
      κ ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ := by
    intro ψ ha hn hs
    rw [le_div_iff₀ (lt_of_le_of_ne (normSq_nonneg ψ) hn.symm)]
    have e1 := h3 N K h t δ B κ v hh ht hδ hB hκ hu ψ ha
      fun s x ⟨i, hi⟩ => hs s x ⟨i, hK.trans_lt hi⟩
    have e2 := h2 N M R η h v hη hh hv ψ ha
    have e3 := mul_le_mul_of_nonneg_right htδ (kinetic_nonneg ψ)
    linarith
  intro n hn ψ ha h0 hs
  have := h1 N M R r κ hr exact_N n hn ψ ha h0 hs
  linarith

end OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1
