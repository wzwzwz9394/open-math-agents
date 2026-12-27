import OMAStatements.S_low_dimensional_grunewald_ohalloran_conjecture

/- Credit: @bigdegenenergy -/

namespace OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1

open OMA.S_low_dimensional_grunewald_ohalloran_conjecture

/-- The quadratic-conjugation case. The functional `ℓ` splits off `x`; the
codimension-one ideal is `ker ℓ`. The endomorphisms `D` and `B` extend the
ideal derivations by zero on `x`. The specified source replaces the action
`ad x` on the ideal by `D`.

Indeed, the semidirect-product brackets with action `A + t • D`, where
`A = ad x` on the ideal, form an affine line through `c`. For `t ≠ 0`, put
`E = 1 - B / t + B^2 / (2*t^2)` on the ideal. It preserves the ideal bracket:
expanding the two sides reduces this to the iterated Leibniz formula for `B`
and `B^3 = 0`. Its inverse is obtained by replacing `B` by `-B`. The two
commutator identities give `E (t • D) E⁻¹ = A + t • D`. Thus the map with
restriction `E` on the ideal and `x ↦ x/t` is an isomorphism from the specified
source to the fiber at `t`. A polynomial vanishing on the source orbit
restricts to a univariate polynomial vanishing at every nonzero `t`, so
it vanishes at zero as well. Finally `D` is a nonnilpotent derivation of
 the source, whereas any conjugate law of `c` is characteristically nilpotent. -/
def H1 : Prop :=
  ∀ (n : ℕ) (c : Law n), IsLieLaw c → IsCharNilpotent c →
    ∀ (x : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ)
      (D B : Module.End ℂ (Fin n → ℂ)),
      (ℓ x = 1 ∧ (∀ u v, ℓ (br c u v) = 0) ∧
        (∀ F ∈ ({D, B} : Set (Module.End ℂ (Fin n → ℂ))),
          F x = 0 ∧ (∀ u, ℓ (F u) = 0) ∧
          (∀ u v, ℓ u = 0 → ℓ v = 0 →
            F (br c u v) = br c (F u) v + br c u (F v))) ∧
        ¬ IsNilpotent D ∧ B ^ 3 = 0 ∧
        (∀ u, D (B u) - B (D u) = br c x u ∧
          B (br c x u) = br c x (B u))) →
      let d : Law n := fun i j k =>
        let u : Fin n → ℂ := Pi.single i 1
        let v : Fin n → ℂ := Pi.single j 1
        (br c (u - ℓ u • x) (v - ℓ v • x) + ℓ u • D v - ℓ v • D u) k
      IsLieLaw d ∧ c ∈ zariskiClosure (orbit d) ∧ c ∉ orbit d

/-- The complementary open case: no splitting admits the two specified
ideal derivations. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 8 ∨ n = 9) → ∀ c : Law n, IsLieLaw c → IsCharNilpotent c →
    ¬ IsFiliform c → IsNilpotentLaw c →
    (¬ ∃ (x : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (D B : Module.End ℂ (Fin n → ℂ)),
      ℓ x = 1 ∧ (∀ u v, ℓ (br c u v) = 0) ∧
      (∀ F ∈ ({D, B} : Set (Module.End ℂ (Fin n → ℂ))),
        F x = 0 ∧ (∀ u, ℓ (F u) = 0) ∧
        (∀ u v, ℓ u = 0 → ℓ v = 0 →
          F (br c u v) = br c (F u) v + br c u (F v))) ∧
      ¬ IsNilpotent D ∧ B ^ 3 = 0 ∧
      (∀ u, D (B u) - B (D u) = br c x u ∧
        B (br c x u) = br c x (B u))) →
    ∃ d : Law n, IsLieLaw d ∧ c ∈ zariskiClosure (orbit d) ∧ c ∉ orbit d

theorem main : H1 → H2 → type_of% @OMA.S_low_dimensional_grunewald_ohalloran_conjecture.main := by
  classical
  intro h1 h2 n hn c hc hcn hnf hnil
  by_cases h : ∃ (x : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ)
      (D B : Module.End ℂ (Fin n → ℂ)),
    ℓ x = 1 ∧ (∀ u v, ℓ (br c u v) = 0) ∧
    (∀ F ∈ ({D, B} : Set (Module.End ℂ (Fin n → ℂ))),
      F x = 0 ∧ (∀ u, ℓ (F u) = 0) ∧
      (∀ u v, ℓ u = 0 → ℓ v = 0 →
        F (br c u v) = br c (F u) v + br c u (F v))) ∧
    ¬ IsNilpotent D ∧ B ^ 3 = 0 ∧
    (∀ u, D (B u) - B (D u) = br c x u ∧
      B (br c x u) = br c x (B u))
  · obtain ⟨x, ℓ, D, B, hsplit⟩ := h
    exact ⟨_, h1 n c hc hcn x ℓ D B hsplit⟩
  · exact h2 n hn c hc hcn hnf hnil h

end OMA.R_low_dimensional_grunewald_ohalloran_conjecture_R1
