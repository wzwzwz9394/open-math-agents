import Mathlib

/-!
# The groupoid von Neumann algebra of the transversal to a uniquely ergodic action

Source: https://mathoverflow.net/questions/144456 (mkreisel, 10 October 2013)

Consider a uniquely ergodic continuous free action of `ℝ^d` (`d ≥ 1`) on a second-countable
Hausdorff space `Ω`, preserving a Borel probability measure `μ` (such as an aperiodic tiling
space). Let `Ξ ⊆ Ω` be a closed complete transversal admitting an open flow-box embedding
`Φ : Ξ × B(0, r) → Ω`, `(ξ, u) ↦ u +ᵥ ξ`, and let `G|_Ξ = {(t, ξ) ∈ ℝ^d × Ξ | t +ᵥ ξ ∈ Ξ}`
be the restricted transversal groupoid with induced transverse measure `ν` and Haar-system
measure `ν̃`.

The question asks whether:
1. the transversal groupoid von Neumann algebra `M = L(G|_Ξ, ν)` is a Type `II₁` factor (even
   when the `ℝ^d` action does not reduce to a `ℤ^d` action on `Ξ`), and
2. `M` is isomorphic to a full corner `q N q` of the transformation group von Neumann algebra
   `N = L^∞(Ω, μ) ⋊ ℝ^d`.

## Formalization choices

* `ℝ^d` is modeled as `Fin d → ℝ` (`0 < d`) with Lebesgue product measure `volume` and the
  standard `ℓ^∞` metric (`Metric.ball 0 r = (-r, r)^d`).
* The transformation group von Neumann algebra `N = crossedProductVNAlgebra d μ` acts on
  `L²(ℝ^d × Ω, volume.prod μ)` as the bicommutant of the range-multiplication operators
  `(L_f ψ)(t, ω) = f(t +ᵥ ω) ψ(t, ω)` (bounded measurable `f : Ω → ℂ`) and translation
  unitaries `(U_a ψ)(t, ω) = ψ(t - a, ω)` (`a ∈ ℝ^d`).
* The restricted transversal groupoid `TransversalGroupoid d Ξ` carries the Haar-system measure
  `groupoidMeasure d μ Ξ r` obtained by pushing forward `λ(B(0, r))⁻² · (volume.prod μ)|_{G|_V}`
  along the flow-box retraction `G|_V → G|_Ξ`, which equals `∫⁻ ξ, #{t | (t, ξ) ∈ ·} ∂ν`.
* The groupoid von Neumann algebra `M = groupoidVNAlgebra d μ Ξ r` acts on
  `L²(G|_Ξ, groupoidMeasure d μ Ξ r)` as the bicommutant of the left convolution operators by
  bounded measurable bisection kernels `k : G|_Ξ → ℂ`.
* `IsTypeII1Factor M` requires `M` to be a nontrivial factor whose every projection is finite,
  admitting a faithful normal tracial state, and having no nonzero minimal projections.
* `IsFullCorner M N` asserts a projection `q ∈ N` with spatial central support `⊤` (and zero
  central annihilator) together with a normal injective `*-algebra` homomorphism
  `M →⋆ₙₐ[ℂ] N` with `φ(1) = q` and range `q N q`.
-/

namespace OMA.S_mo_144456

open MeasureTheory Topology

/-- The flow-box map `Φ : Ξ × B(0, r) → Ω`, `(ξ, u) ↦ u +ᵥ ξ`. -/
def flowBox (d : ℕ) {Ω : Type} [AddAction (Fin d → ℝ) Ω]
    (Ξ : Set Ω) (r : ℝ) : Ξ × Metric.ball (0 : Fin d → ℝ) r → Ω :=
  fun p => p.2.1 +ᵥ p.1.1

/-- The transverse measure `ν` on `Ξ` induced by `μ` via the flow box `Φ(Ξ × B(0, r))`. -/
noncomputable def transverseMeasure (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) (Ξ : Set Ω) (r : ℝ) : Measure Ξ :=
  (volume (Metric.ball (0 : Fin d → ℝ) r))⁻¹ •
    ((μ.comap (flowBox d Ξ r)).map Prod.fst)

/-- The restricted transformation groupoid `G|_Ξ = {(t, ξ) ∈ ℝ^d × Ξ | t +ᵥ ξ ∈ Ξ}`,
with source `s(t, ξ) = ξ` and range `r(t, ξ) = t +ᵥ ξ`. -/
abbrev TransversalGroupoid (d : ℕ) {Ω : Type} [AddAction (Fin d → ℝ) Ω] (Ξ : Set Ω) : Type :=
  {p : (Fin d → ℝ) × Ξ // p.1 +ᵥ p.2.1 ∈ Ξ}

/-- The flow-box reduction `G|_V = {(t, ω) ∈ ℝ^d × Ω | ω ∈ V ∧ t +ᵥ ω ∈ V}` where
`V = range (flowBox d Ξ r)`. -/
abbrev FlowBoxGroupoid (d : ℕ) {Ω : Type} [AddAction (Fin d → ℝ) Ω]
    (Ξ : Set Ω) (r : ℝ) : Type :=
  {p : (Fin d → ℝ) × Ω //
    p.2 ∈ Set.range (flowBox d Ξ r) ∧ p.1 +ᵥ p.2 ∈ Set.range (flowBox d Ξ r)}

/-- The canonical retraction `G|_V → G|_Ξ` sending `(t, u₁ +ᵥ ξ)` (with `t +ᵥ (u₁ +ᵥ ξ) = u₂ +ᵥ η`)
to `(t + u₁ - u₂, ξ)`. -/
noncomputable def flowBoxRetract (d : ℕ) {Ω : Type} [AddAction (Fin d → ℝ) Ω]
    (Ξ : Set Ω) (r : ℝ) (p : FlowBoxGroupoid d Ξ r) : TransversalGroupoid d Ξ :=
  let p₁ := Classical.choose p.2.1
  let p₂ := Classical.choose p.2.2
  ⟨(p.1.1 + p₁.2.1 - p₂.2.1, p₁.1), by
    have h₁ : p₁.2.1 +ᵥ p₁.1.1 = p.1.2 := Classical.choose_spec p.2.1
    have h₂ : p₂.2.1 +ᵥ p₂.1.1 = p.1.1 +ᵥ p.1.2 := Classical.choose_spec p.2.2
    have h₃ : (p.1.1 + p₁.2.1 - p₂.2.1) +ᵥ p₁.1.1 = p₂.1.1 := by
      rw [sub_eq_add_neg, add_comm (p.1.1 + p₁.2.1), add_vadd, add_vadd, h₁, ← h₂,
        neg_vadd_vadd]
    rw [h₃]
    exact p₂.1.2⟩

/-- The Haar-system measure `ν̃` on `G|_Ξ`, equal to `∫⁻ ξ, #{t | (t, ξ) ∈ ·} ∂ν`. -/
noncomputable def groupoidMeasure (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) (Ξ : Set Ω) (r : ℝ) :
    Measure (TransversalGroupoid d Ξ) :=
  ((volume (Metric.ball (0 : Fin d → ℝ) r)) ^ 2)⁻¹ •
    (((volume.prod μ).comap (Subtype.val : FlowBoxGroupoid d Ξ r → (Fin d → ℝ) × Ω)).map
      (flowBoxRetract d Ξ r))

/-- The Hilbert space `L²(ℝ^d × Ω, λ ⊗ μ)` of the transformation group von Neumann algebra. -/
abbrev CrossedProductHilbert (d : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : Type :=
  MeasureTheory.Lp ℂ 2 (volume.prod μ : Measure ((Fin d → ℝ) × Ω))

/-- The Hilbert space `L²(G|_Ξ, ν̃)` of the transversal groupoid von Neumann algebra. -/
abbrev GroupoidHilbert (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) (Ξ : Set Ω) (r : ℝ) : Type :=
  MeasureTheory.Lp ℂ 2 (groupoidMeasure d μ Ξ r)

/-- The von Neumann algebra generated by a set `S ⊆ B(H)` via its double star-commutant. -/
noncomputable def generatedVNAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Set (H →L[ℂ] H)) :
    VonNeumannAlgebra H where
  toStarSubalgebra :=
    StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      (StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))) =
      (StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer_centralizer]
    exact Set.centralizer_centralizer_centralizer (Set.centralizer (S ∪ star S))

/-- The standard generators of the transformation group von Neumann algebra
`L^∞(Ω, μ) ⋊ ℝ^d` on `L²(ℝ^d × Ω, λ ⊗ μ)`: multiplication by bounded measurable functions
`f(t +ᵥ ω)` and translations `(t, ω) ↦ (t - a, ω)`. -/
def crossedProductGens (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) :
    Set (CrossedProductHilbert d μ →L[ℂ] CrossedProductHilbert d μ) :=
  {T |
    (∃ (f : Ω → ℂ), Measurable f ∧ (∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) ∧
      ∀ ψ : CrossedProductHilbert d μ,
        (T ψ : (Fin d → ℝ) × Ω → ℂ) =ᵐ[volume.prod μ] fun p => f (p.1 +ᵥ p.2) * ψ p) ∨
    (∃ a : Fin d → ℝ,
      ∀ ψ : CrossedProductHilbert d μ,
        (T ψ : (Fin d → ℝ) × Ω → ℂ) =ᵐ[volume.prod μ] fun p => ψ (p.1 - a, p.2))}

/-- The transformation group von Neumann algebra `N = L^∞(Ω, μ) ⋊ ℝ^d`. -/
noncomputable def crossedProductVNAlgebra (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) :
    VonNeumannAlgebra (CrossedProductHilbert d μ) :=
  generatedVNAlgebra (crossedProductGens d μ)

/-- The left convolution generators of the transversal groupoid von Neumann algebra `L(G|_Ξ, ν)`
on `L²(G|_Ξ, ν̃)`: bounded operators acting by groupoid convolution against a bounded measurable
bisection kernel `k : G|_Ξ → ℂ`. -/
def groupoidGens (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) (Ξ : Set Ω) (r : ℝ) :
    Set (GroupoidHilbert d μ Ξ r →L[ℂ] GroupoidHilbert d μ Ξ r) :=
  {T | ∃ k : TransversalGroupoid d Ξ → ℂ,
    Measurable k ∧
    (∃ C : ℝ, ∀ γ, ‖k γ‖ ≤ C) ∧
    (∀ γ₁ γ₂ : TransversalGroupoid d Ξ, k γ₁ ≠ 0 → k γ₂ ≠ 0 → γ₁.1.2 = γ₂.1.2 → γ₁ = γ₂) ∧
    (∀ γ₁ γ₂ : TransversalGroupoid d Ξ, k γ₁ ≠ 0 → k γ₂ ≠ 0 →
      γ₁.1.1 +ᵥ γ₁.1.2.1 = γ₂.1.1 +ᵥ γ₂.1.2.1 → γ₁ = γ₂) ∧
    ∀ ψ : GroupoidHilbert d μ Ξ r,
      (T ψ : TransversalGroupoid d Ξ → ℂ) =ᵐ[groupoidMeasure d μ Ξ r] fun γ =>
        ∑' s : {s : Fin d → ℝ // s +ᵥ γ.1.2.1 ∈ Ξ},
          k ⟨(γ.1.1 - s.1, ⟨s.1 +ᵥ γ.1.2.1, s.2⟩), by
            rw [vadd_vadd, sub_add_cancel]; exact γ.2⟩ *
          ψ ⟨(s.1, γ.1.2), s.2⟩}

/-- The transversal groupoid von Neumann algebra `M = L(G|_Ξ, ν)`. -/
noncomputable def groupoidVNAlgebra (d : ℕ) {Ω : Type} [MeasurableSpace Ω]
    [AddAction (Fin d → ℝ) Ω] (μ : Measure Ω) (Ξ : Set Ω) (r : ℝ) :
    VonNeumannAlgebra (GroupoidHilbert d μ Ξ r) :=
  generatedVNAlgebra (groupoidGens d μ Ξ r)

/-- A von Neumann algebra `M` is a factor if its center consists only of scalar multiples of `1`. -/
def IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

/-- A projection `p ∈ M` is finite if every partial isometry `v ∈ M` with `v* v = p` and
`v v* ≤ p` satisfies `v v* = p`. -/
def IsFiniteProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧
    ∀ v ∈ M, star v * v = p → v * star v * p = v * star v → v * star v = p

/-- A von Neumann algebra `M` admits a faithful normal tracial state. -/
def HasFaithfulNormalTracialState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ,
    τ 1 = 1 ∧
    (∀ x : M.toStarSubalgebra, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0) ∧
    (∀ x : M.toStarSubalgebra, τ (star x * x) = 0 → x = 0) ∧
    (∀ x y : M.toStarSubalgebra, τ (x * y) = τ (y * x)) ∧
    (∀ (ι : Type) (p : ι → M.toStarSubalgebra) (s : M.toStarSubalgebra),
      (∀ i, IsStarProjection (p i : H →L[ℂ] H)) →
      (∀ i j, i ≠ j → p i * p j = 0) →
      (∀ v : H, HasSum (fun i => (p i : H →L[ℂ] H) v) ((s : H →L[ℂ] H) v)) →
      HasSum (fun i => τ (p i)) (τ s))

/-- A von Neumann algebra `M` is a Type `II₁` factor if it is a nontrivial finite factor
admitting a faithful normal tracial state and containing no nonzero minimal projections. -/
def IsTypeII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧
  Nontrivial M.toStarSubalgebra ∧
  (∀ p ∈ M, IsStarProjection p → IsFiniteProjection M p) ∧
  HasFaithfulNormalTracialState M ∧
  (∀ p ∈ M, IsStarProjection p → p ≠ 0 →
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ q * p = q)

/-- `M` is isomorphic to a full corner `q N q` of `N`: there is a full projection `q ∈ N`
(spatial central support `⊤` and trivial central annihilator) and a normal injective
`*-algebra` homomorphism `M →⋆ₙₐ[ℂ] N` mapping `1` to `q` with range `q N q`. -/
def IsFullCorner {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M : VonNeumannAlgebra H₁) (N : VonNeumannAlgebra H₂) : Prop :=
  ∃ (q : H₂ →L[ℂ] H₂) (hq : q ∈ N),
    IsStarProjection q ∧
    (Submodule.topologicalClosure
      (Submodule.span ℂ {v : H₂ | ∃ T ∈ N, ∃ w : H₂, v = T (q w)}) = ⊤) ∧
    (∀ z ∈ N, (∀ y ∈ N, z * y = y * z) → z * q = 0 → z = 0) ∧
    ∃ φ : M.toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra,
      φ 1 = ⟨q, hq⟩ ∧
      Function.Injective φ ∧
      Set.range φ = {T : N.toStarSubalgebra | q * (T : H₂ →L[ℂ] H₂) * q = T} ∧
      (∀ (ι : Type) (p : ι → M.toStarSubalgebra) (s : M.toStarSubalgebra),
        (∀ i, IsStarProjection (p i : H₁ →L[ℂ] H₁)) →
        (∀ i j, i ≠ j → p i * p j = 0) →
        (∀ v : H₁, HasSum (fun i => (p i : H₁ →L[ℂ] H₁) v) ((s : H₁ →L[ℂ] H₁) v)) →
        ∀ w : H₂, HasSum (fun i => ((φ (p i) : N.toStarSubalgebra) : H₂ →L[ℂ] H₂) w)
          (((φ s : N.toStarSubalgebra) : H₂ →L[ℂ] H₂) w))

/--
MathOverflow 144456: The groupoid von Neumann algebra of a transversal to a uniquely ergodic
free `ℝ^d`-action preserving a Borel probability measure is a Type `II₁` factor and is
isomorphic to a full corner of the transformation group von Neumann algebra `L^∞(Ω, μ) ⋊ ℝ^d`.
-/
theorem main :
    ∀ (d : ℕ) (_ : 0 < d) (Ω : Type)
      [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
      [MeasurableSpace Ω] [BorelSpace Ω]
      [AddAction (Fin d → ℝ) Ω] [ContinuousVAdd (Fin d → ℝ) Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Ξ : Set Ω) (r : ℝ),
      0 < r →
      (∀ (t : Fin d → ℝ) (ω : Ω), t +ᵥ ω = ω → t = 0) →
      (∀ t : Fin d → ℝ, MeasurePreserving (t +ᵥ ·) μ μ) →
      (∀ (μ' : Measure Ω), IsProbabilityMeasure μ' →
        (∀ t : Fin d → ℝ, MeasurePreserving (t +ᵥ ·) μ' μ') → μ' = μ) →
      IsClosed Ξ →
      (∀ ω : Ω, ∃ t : Fin d → ℝ, t +ᵥ ω ∈ Ξ) →
      IsOpenEmbedding (flowBox d Ξ r) →
      IsTypeII1Factor (groupoidVNAlgebra d μ Ξ r) ∧
      IsFullCorner (groupoidVNAlgebra d μ Ξ r) (crossedProductVNAlgebra d μ) := by
  sorry

end OMA.S_mo_144456
