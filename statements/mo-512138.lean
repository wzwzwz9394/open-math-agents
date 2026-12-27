import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Teichmüller embeddings of `T(S_{1,1})` preserving parabolic fixed-point sets

Source: https://mathoverflow.net/questions/512138

For a Fuchsian group `Γ ⊂ PSL(2, ℝ)`, let `Fx_p(Γ)` denote the set of boundary points
fixed by some parabolic element of `Γ`, and let `Fx_p[Γ]` denote its `PSL(2, ℝ)`-orbit.
For a punctured orientable surface `S_{g,n}` (`n ≥ 1`) of negative Euler characteristic
`2 - 2g - n < 0` and positive Teichmüller dimension (`3 < 3g + n`, excluding the rigid
thrice-punctured sphere `S_{0,3}` whose Teichmüller space is a single point), does there
always exist a Teichmüller embedding `i : T(S_{1,1}) → T(S_{g,n})` such that
`Fx_p[Γ_{1,1}] = Fx_p[Γ_{g,n}]` for every point `[Γ_{1,1}] ∈ T(S_{1,1})` and its image
`[Γ_{g,n}] = i([Γ_{1,1}]) ∈ T(S_{g,n})`?

We work in the conformally equivalent upper half-plane model `ℍ` with ideal boundary
`∂ℍ = ℝ ∪ {∞}` represented by `Option ℝ` (`some x` for `x ∈ ℝ` and `none` for `∞`),
realizing `PSL(2, ℝ)` as `SL(2, ℝ) ⧸ center(SL(2, ℝ))`, marked hyperbolic surfaces of
type `(g, n)` as faithful discrete torsion-free type-preserving representations
`π₁(S_{g,n}) →* PSL(2, ℝ)` of hyperbolic covolume `2π(2g - 2 + n)`, `T(S_{g,n})` as a
quasiconformal-conjugacy component modulo `PSL(2, ℝ)`-conjugation equipped with the
Teichmüller metric `d_T([ρ₁], [ρ₂]) = (1/2) inf log K`, and a Teichmüller embedding as a
distance-preserving map with respect to `d_T`.
-/

namespace OMA.S_mo_512138

/-- The real special linear group `SL(2, ℝ)`. -/
abbrev SL2R : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The projective special linear group `PSL(2, ℝ) = SL(2, ℝ) / {±I}`, realized as the
quotient of `SL(2, ℝ)` by its center `{±I}`. -/
abbrev PSL2R : Type := SL2R ⧸ Subgroup.center SL2R

/-- The canonical projection `SL(2, ℝ) →* PSL(2, ℝ)`. -/
def mkPSL : SL2R →* PSL2R := QuotientGroup.mk' (Subgroup.center SL2R)

/-- Möbius action of `A ∈ SL(2, ℝ)` on the ideal boundary `∂ℍ = ℝ ∪ {∞}` (`Option ℝ`),
invariant under `A ↦ -A` and therefore descending to `PSL(2, ℝ)`. -/
noncomputable def sl2ActBoundary (A : SL2R) : Option ℝ → Option ℝ
  | some x =>
      if (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 then
        none
      else
        some (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1))
  | none =>
      if (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 then
        none
      else
        some ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)

/-- An element `g ∈ PSL(2, ℝ)` is parabolic if `g ≠ 1` and its lifts `A ∈ SL(2, ℝ)`
satisfy `|tr(A)| = 2`. -/
def IsParabolic (g : PSL2R) : Prop :=
  g ≠ 1 ∧ ∃ A : SL2R, mkPSL A = g ∧ |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| = 2

/-- The set `Fx_p(Γ) ⊆ ∂ℍ` of fixed points of parabolic elements of `Γ ≤ PSL(2, ℝ)`. -/
def parabolicFixedPoints (Γ : Subgroup PSL2R) : Set (Option ℝ) :=
  {x | ∃ g ∈ Γ, IsParabolic g ∧ ∃ A : SL2R, mkPSL A = g ∧ sl2ActBoundary A x = x}

/-- Equality `Fx_p[Γ₁] = Fx_p[Γ₂]` of the `PSL(2, ℝ)`-orbits of the parabolic fixed-point
sets of `Γ₁` and `Γ₂`. -/
def SameParabolicFixedPointClass (Γ₁ Γ₂ : Subgroup PSL2R) : Prop :=
  ∃ A : SL2R, sl2ActBoundary A '' parabolicFixedPoints Γ₁ = parabolicFixedPoints Γ₂

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is Fuchsian if it is discrete in the quotient topology on
`PSL(2, ℝ)`, equivalently if its preimage in `SL(2, ℝ) ⊆ M₂(ℝ)` is discrete. -/
def IsFuchsian (Γ : Subgroup PSL2R) : Prop :=
  DiscreteTopology {M : Matrix (Fin 2) (Fin 2) ℝ |
    ∃ A : SL2R, (A : Matrix (Fin 2) (Fin 2) ℝ) = M ∧ mkPSL A ∈ Γ}

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is torsion-free if it has no nontrivial finite-order element. -/
def IsTorsionFree (Γ : Subgroup PSL2R) : Prop :=
  ∀ γ ∈ Γ, ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1

/-- Image of a subset `D ⊆ ℍ` under `g ∈ PSL(2, ℝ)` acting by Möbius transformations. -/
def pslImageH (g : PSL2R) (D : Set UpperHalfPlane) : Set UpperHalfPlane :=
  {w | ∃ A : SL2R, mkPSL A = g ∧ ∃ z ∈ D, A • z = w}

/-- Underlying subset of `ℂ` of a subset `D ⊆ ℍ`. -/
def toComplexSet (D : Set UpperHalfPlane) : Set ℂ :=
  (fun z : UpperHalfPlane => (z : ℂ)) '' D

/-- A subgroup `Γ ≤ PSL(2, ℝ)` has hyperbolic covolume `area` if it admits an open
fundamental domain `D ⊆ ℍ` with null Euclidean frontier and Poincaré area
`∫_D y⁻² dx dy = area`. -/
def HasHyperbolicCovolume (Γ : Subgroup PSL2R) (area : ℝ) : Prop :=
  ∃ D : Set UpperHalfPlane,
    IsOpen D ∧
    MeasureTheory.volume (frontier (toComplexSet D)) = 0 ∧
    (∀ γ ∈ Γ, γ ≠ 1 → Disjoint (pslImageH γ D) D) ∧
    (∀ z : UpperHalfPlane, ∃ γ ∈ Γ, z ∈ closure (pslImageH γ D)) ∧
    (∫⁻ z in toComplexSet D, ENNReal.ofReal ((z.im ^ 2)⁻¹)) = ENNReal.ofReal area

/-- Standard generators of `π₁(S_{g,n})`: `2g` handle generators and `n` puncture loops. -/
abbrev SurfaceGen (g n : ℕ) : Type := (Fin g × Bool) ⊕ Fin n

/-- The single surface relation `[a₁, b₁] ⋯ [a_g, b_g] c₁ ⋯ c_n` of `π₁(S_{g,n})`. -/
def surfaceRelator (g n : ℕ) : FreeGroup (SurfaceGen g n) :=
  (((List.finRange g).map fun i =>
      FreeGroup.of (Sum.inl (i, false)) * FreeGroup.of (Sum.inl (i, true)) *
        (FreeGroup.of (Sum.inl (i, false)))⁻¹ * (FreeGroup.of (Sum.inl (i, true)))⁻¹).prod) *
    (((List.finRange n).map fun j => FreeGroup.of (Sum.inr j)).prod)

/-- Fundamental group `π₁(S_{g,n})` of the genus-`g`, `n`-punctured orientable surface. -/
abbrev SurfaceGroup (g n : ℕ) : Type :=
  PresentedGroup ({surfaceRelator g n} : Set (FreeGroup (SurfaceGen g n)))

/-- The `j`-th peripheral (puncture) generator of `π₁(S_{g,n})`. -/
def cuspGen (g n : ℕ) (j : Fin n) : SurfaceGroup g n :=
  PresentedGroup.of (Sum.inr j)

/-- A representation `ρ : π₁(S_{g,n}) →* PSL(2, ℝ)` is a marked Fuchsian uniformization of
`S_{g,n}` if it is faithful with discrete torsion-free image of hyperbolic covolume
`2π(2g - 2 + n)` whose parabolic elements are precisely the conjugates of nonzero powers of
the peripheral generators. -/
def IsMarkedFuchsian (g n : ℕ) (ρ : SurfaceGroup g n →* PSL2R) : Prop :=
  Function.Injective ρ ∧
  IsFuchsian ρ.range ∧
  IsTorsionFree ρ.range ∧
  (∀ j : Fin n, IsParabolic (ρ (cuspGen g n j))) ∧
  (∀ γ ∈ ρ.range, IsParabolic γ →
    ∃ j : Fin n, ∃ m : ℤ, m ≠ 0 ∧ ∃ h ∈ ρ.range, h * γ * h⁻¹ = ρ (cuspGen g n j) ^ m) ∧
  HasHyperbolicCovolume ρ.range (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)))

/-- Type of marked Fuchsian groups of signature `(g; ∞ⁿ)`. -/
abbrev MarkedFuchsian (g n : ℕ) : Type :=
  {ρ : SurfaceGroup g n →* PSL2R // IsMarkedFuchsian g n ρ}

/-- Absolute continuity of a map `γ : ℝ → ℂ` on a closed interval `[u, v]`. -/
def IsAbsContOn (γ : ℝ → ℂ) (u v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (m : ℕ) (a b : Fin m → ℝ),
      (∀ k, u ≤ a k ∧ a k ≤ b k ∧ b k ≤ v) →
      Pairwise (fun k l => Disjoint (Set.Ioo (a k) (b k)) (Set.Ioo (a l) (b l))) →
      (∑ k, (b k - a k)) < δ →
      (∑ k, ‖γ (b k) - γ (a k)‖) < ε

/-- Absolute continuity on lines (ACL) on the upper half-plane `{z ∈ ℂ | 0 < Im z}`. -/
def IsACLOnH (f : ℂ → ℂ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → 0 < y₁ → y₁ ≤ y₂ →
    (∀ᵐ (y : ℝ) ∂(MeasureTheory.volume.restrict (Set.Icc y₁ y₂)),
      IsAbsContOn (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) x₁ x₂) ∧
    (∀ᵐ (x : ℝ) ∂(MeasureTheory.volume.restrict (Set.Icc x₁ x₂)),
      IsAbsContOn (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) y₁ y₂)

/-- An orientation-preserving homeomorphism `φ : ℍ ≃ₜ ℍ` is `K`-quasiconformal (`K ≥ 1`)
if it is ACL on `ℍ` and a.e. real-differentiable with positive Jacobian determinant and
`‖Dφ(z)‖² ≤ K · det Dφ(z)`. -/
def IsKQuasiconformalH (K : ℝ) (φ : UpperHalfPlane ≃ₜ UpperHalfPlane) : Prop :=
  1 ≤ K ∧ ∃ f : ℂ → ℂ,
    (∀ z : UpperHalfPlane, f (z : ℂ) = (φ z : ℂ)) ∧
    IsACLOnH f ∧
    ∀ᵐ (z : ℂ) ∂(MeasureTheory.volume.restrict {z : ℂ | 0 < z.im}),
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L z ∧
        0 < LinearMap.det L.toLinearMap ∧
        ‖L‖ ^ 2 ≤ K * LinearMap.det L.toLinearMap

/-- Two representations `ρ₁, ρ₂ : π₁(S_{g,n}) →* PSL(2, ℝ)` are `K`-quasiconformally
conjugate if some orientation-preserving `K`-quasiconformal homeomorphism `φ : ℍ ≃ₜ ℍ`
intertwines their actions on `ℍ`. -/
def IsQCConjugate (K : ℝ) {g n : ℕ} (ρ₁ ρ₂ : SurfaceGroup g n →* PSL2R) : Prop :=
  ∃ φ : UpperHalfPlane ≃ₜ UpperHalfPlane, IsKQuasiconformalH K φ ∧
    ∀ s : SurfaceGroup g n, ∃ A₁ A₂ : SL2R,
      mkPSL A₁ = ρ₁ s ∧ mkPSL A₂ = ρ₂ s ∧
      ∀ z : UpperHalfPlane, φ (A₁ • z) = A₂ • φ z

/-- Conjugacy of two representations `π₁(S_{g,n}) →* PSL(2, ℝ)` in `PSL(2, ℝ)`. -/
def PSLConjugate {g n : ℕ} (ρ₁ ρ₂ : SurfaceGroup g n →* PSL2R) : Prop :=
  ∃ h : PSL2R, ∀ s : SurfaceGroup g n, ρ₂ s = h * ρ₁ s * h⁻¹

/-- Marked Fuchsian representations in the quasiconformal component of `ρ₀`. -/
abbrev TeichmullerRep {g n : ℕ} (ρ₀ : MarkedFuchsian g n) : Type :=
  {ρ : MarkedFuchsian g n // ∃ K : ℝ, IsQCConjugate K ρ₀.1 ρ.1}

/-- The Teichmüller space `T(S_{g,n})` with basepoint marking `ρ₀`, formed as the quotient
of `TeichmullerRep ρ₀` by `PSL(2, ℝ)`-conjugation. -/
abbrev TeichmullerSpace {g n : ℕ} (ρ₀ : MarkedFuchsian g n) : Type :=
  Quot (fun a b : TeichmullerRep ρ₀ => PSLConjugate a.1.1 b.1.1)

/-- Canonical projection from `TeichmullerRep ρ₀` to `TeichmullerSpace ρ₀`. -/
def mkTeich {g n : ℕ} {ρ₀ : MarkedFuchsian g n} (a : TeichmullerRep ρ₀) :
    TeichmullerSpace ρ₀ :=
  Quot.mk _ a

/-- The Teichmüller distance `d_T(x, y) = (1/2) inf {log K | x, y are K-qc conjugate}` on
`T(S_{g,n})`. -/
noncomputable def teichmullerDist {g n : ℕ} {ρ₀ : MarkedFuchsian g n}
    (x y : TeichmullerSpace ρ₀) : ℝ :=
  (1 / 2 : ℝ) * sInf {t : ℝ | ∃ K : ℝ, t = Real.log K ∧
    ∃ a b : TeichmullerRep ρ₀, mkTeich a = x ∧ mkTeich b = y ∧ IsQCConjugate K a.1.1 b.1.1}

/-- A map `i : T(S_{1,1}) → T(S_{g,n})` is a Teichmüller embedding if it is an isometric
embedding for the Teichmüller metrics. -/
def IsTeichmullerEmbedding {g n : ℕ} {ρ₁ : MarkedFuchsian 1 1} {ρ₂ : MarkedFuchsian g n}
    (i : TeichmullerSpace ρ₁ → TeichmullerSpace ρ₂) : Prop :=
  ∀ x y : TeichmullerSpace ρ₁, teichmullerDist (i x) (i y) = teichmullerDist x y

/-- A map `i : T(S_{1,1}) → T(S_{g,n})` preserves `PSL(2, ℝ)`-conjugacy classes of parabolic
fixed-point sets if `Fx_p[Γ_{1,1}] = Fx_p[Γ_{g,n}]` for every `x = [Γ_{1,1}] ∈ T(S_{1,1})`
and `i(x) = [Γ_{g,n}] ∈ T(S_{g,n})`. -/
def PreservesParabolicFixedPointClasses {g n : ℕ} {ρ₁ : MarkedFuchsian 1 1}
    {ρ₂ : MarkedFuchsian g n} (i : TeichmullerSpace ρ₁ → TeichmullerSpace ρ₂) : Prop :=
  ∀ (a : TeichmullerRep ρ₁) (b : TeichmullerRep ρ₂),
    i (mkTeich a) = mkTeich b → SameParabolicFixedPointClass a.1.1.range b.1.1.range

/-- For every punctured orientable hyperbolic surface `S_{g,n}` (`n ≥ 1`, `2 - 2g - n < 0`,
and `3 < 3g + n`), does there exist a Teichmüller embedding `i : T(S_{1,1}) → T(S_{g,n})`
preserving `PSL(2, ℝ)`-conjugacy classes of parabolic fixed-point sets? -/
theorem main :
    ∀ (g n : ℕ), 1 ≤ n → (2 : ℤ) - 2 * (g : ℤ) - (n : ℤ) < 0 → 3 < 3 * g + n →
      ∀ (ρ₁ : MarkedFuchsian 1 1) (ρ₂ : MarkedFuchsian g n),
        ∃ i : TeichmullerSpace ρ₁ → TeichmullerSpace ρ₂,
          IsTeichmullerEmbedding i ∧ PreservesParabolicFixedPointClasses i := by
  sorry

end OMA.S_mo_512138
