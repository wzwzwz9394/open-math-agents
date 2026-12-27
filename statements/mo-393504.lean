import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Hypersurfaces in projective bundles over `ℙ¹`

Source: https://mathoverflow.net/questions/393504

Let `E → ℙ¹` be a non-trivial vector bundle of rank `r` with `deg E = 0` and `ℙ(E) → ℙ¹` be its
projectivization. Is there a hypersurface of `ℙ(E)` that is linearly equivalent to `𝒪_{ℙ(E)}(r)`
and admits a crepant resolution for some `E`?
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_393504

/-- Inclusion `k[t] →+* k[t, t⁻¹]` from the first affine chart `U₀ = Spec k[t]` of `ℙ¹_k` to the
overlap `U₀₁ = Spec k[t, t⁻¹]`. -/
noncomputable def polyToLaur (k : Type) [Field k] : Polynomial k →+* LaurentPolynomial k :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)

/-- Inclusion `k[s] →+* k[t, t⁻¹]` (`s ↦ t⁻¹`) from the second affine chart `U₁ = Spec k[s]` of
`ℙ¹_k` to the overlap `U₀₁ = Spec k[t, t⁻¹]`. -/
noncomputable def invPolyToLaur (k : Type) [Field k] : Polynomial k →+* LaurentPolynomial k :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

/-- A rank-`r` algebraic vector bundle on `ℙ¹_k`, given by its transition matrix
`E ∈ GL_r(k[t, t⁻¹])` over the standard affine cover `ℙ¹_k = U₀ ∪ U₁`, is trivial if it reduces
to the identity under basis changes on `U₀` and `U₁`. -/
def IsTrivialVectorBundle {k : Type} [Field k] {r : ℕ}
    (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ) : Prop :=
  ∃ P Q : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ,
    Q.val.map (invPolyToLaur k) * E.val * P.val.map (polyToLaur k) = 1

/-- A rank-`r` vector bundle `E` on `ℙ¹_k` has degree `0` (`det E ≅ 𝒪_{ℙ¹_k}`) if `det E` is a
nonzero constant in `k[t, t⁻¹]`. -/
def HasDegreeZero {k : Type} [Field k] {r : ℕ}
    (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ) : Prop :=
  ∃ c : k, c ≠ 0 ∧ E.val.det = LaurentPolynomial.C c

/-- Fiberwise linear substitution `Y_i ↦ ∑_j M_{i,j}(t) X_j` on homogeneous polynomials over
`U₀₁ = Spec k[t, t⁻¹]`. -/
noncomputable def fiberTransition {k : Type} [Field k] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (LaurentPolynomial k)) :
    MvPolynomial (Fin r) (LaurentPolynomial k) →+* MvPolynomial (Fin r) (LaurentPolynomial k) :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => ∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j)

/-- A nonzero global section `s ∈ H⁰(ℙ(E), 𝒪_{ℙ(E)}(r))`, represented by fiberwise homogeneous
degree-`r` polynomials `F₀ ∈ k[t][X₀, …, X_{r-1}]` on `p⁻¹(U₀)` and `F₁ ∈ k[s][Y₀, …, Y_{r-1}]`
on `p⁻¹(U₁)` matching under the transition `E` on `p⁻¹(U₀₁)`. -/
def IsGlobalSectionOfOr {k : Type} [Field k] {r : ℕ}
    (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ)
    (F₀ F₁ : MvPolynomial (Fin r) (Polynomial k)) : Prop :=
  F₀ ≠ 0 ∧ F₁ ≠ 0 ∧ F₀.IsHomogeneous r ∧ F₁.IsHomogeneous r ∧
    MvPolynomial.map (polyToLaur k) F₀ =
      fiberTransition E.val (MvPolynomial.map (invPolyToLaur k) F₁)

/-- Dehomogenization of `F ∈ k[u][Z₀, …, Z_{r-1}]` on the affine chart `D_+(Z_i) ≅ 𝔸ʳ_k`, storing
the base coordinate `u` in variable `i` and `Z_j / Z_i` in variable `j` for `j ≠ i`. -/
noncomputable def chartPoly {k : Type} [Field k] {r : ℕ} (i : Fin r)
    (F : MvPolynomial (Fin r) (Polynomial k)) : MvPolynomial (Fin r) k :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (fun j => if j = i then 1 else MvPolynomial.X j) F

/-- Coordinate ring `k[X₀, …, X_{r-1}] / (chartPoly i F)` of the affine chart `H ∩ (U_ε × D_+(Z_i))`
of the hypersurface `H = V(F₀, F₁) ⊆ ℙ(E)`. -/
abbrev ChartRing {k : Type} [Field k] {r : ℕ} (i : Fin r)
    (F : MvPolynomial (Fin r) (Polynomial k)) : Type :=
  MvPolynomial (Fin r) k ⧸ Ideal.span {chartPoly i F}

/-- Residue class in `ChartRing i F` of a polynomial `p ∈ k[X₀, …, X_{r-1}]`. -/
noncomputable def chartMk {k : Type} [Field k] {r : ℕ} (i : Fin r)
    (F : MvPolynomial (Fin r) (Polynomial k)) :
    MvPolynomial (Fin r) k →+* ChartRing i F :=
  Ideal.Quotient.mk (Ideal.span {chartPoly i F})

/-- Evaluation of a Laurent polynomial `q ∈ k[t, t⁻¹]` at the invertible base coordinate `u` of
`Localization.Away (chartMk i F (X i))`. -/
noncomputable def evalLaurOnChart {k : Type} [Field k] {r : ℕ} (i : Fin r)
    (F : MvPolynomial (Fin r) (Polynomial k)) :
    LaurentPolynomial k →+* Localization.Away (chartMk i F (MvPolynomial.X i)) :=
  AddMonoidAlgebra.liftNCRingHom
    (algebraMap k (Localization.Away (chartMk i F (MvPolynomial.X i))))
    { toFun := fun d =>
        ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (chartMk i F (MvPolynomial.X i)))
          (chartMk i F (MvPolynomial.X i))).unit ^ Multiplicative.toAdd d :
          (Localization.Away (chartMk i F (MvPolynomial.X i)))ˣ).val
      map_one' := rfl
      map_mul' := fun (x y : Multiplicative ℤ) =>
        (congrArg Units.val (zpow_add _ (Multiplicative.toAdd x)
          (Multiplicative.toAdd y))).trans (Units.val_mul _ _) }
    (fun _ _ => Commute.all _ _)

/-- Denominator `Y_j / X_i = ∑_b M_{j,b}(t) (X_b / X_i)` on the overlap between `U_ε × D_+(X_i)`
and `U_{¬ε} × D_+(Y_j)`. -/
noncomputable def crossDenom {k : Type} [Field k] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (LaurentPolynomial k)) (i j : Fin r)
    (F : MvPolynomial (Fin r) (Polynomial k)) :
    Localization.Away (chartMk i F (MvPolynomial.X i)) :=
  ∑ b : Fin r, evalLaurOnChart i F (M j b) *
    algebraMap (ChartRing i F) (Localization.Away (chartMk i F (MvPolynomial.X i)))
      (chartMk i F (if b = i then 1 else MvPolynomial.X b))

/-- An open-chart presentation realizing a `k`-scheme `(H, sH)` as the hypersurface
`V(F₀, F₁) ⊆ ℙ(E)` cut out by a global section `(F₀, F₁) ∈ H⁰(ℙ(E), 𝒪_{ℙ(E)}(r))`. -/
structure HypersurfaceAtlas {k : Type} [Field k] {r : ℕ}
    (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ)
    (F₀ F₁ : MvPolynomial (Fin r) (Polynomial k))
    (H : Scheme.{0}) (sH : H ⟶ Spec (.of k)) where
  ι : (ε : Bool) → (i : Fin r) →
    Spec (.of (ChartRing i (if ε then F₁ else F₀))) ⟶ H
  U : (ε : Bool) → (i : Fin r) → H.Opens
  openImm : ∀ ε i, IsOpenImmersion (ι ε i)
  range_eq : ∀ ε i, (U ε i : Set H) = Set.range (ι ε i)
  over : ∀ ε i, ι ε i ≫ sH =
    Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing i (if ε then F₁ else F₀))))
  cover : (⨆ (ε : Bool) (i : Fin r), U ε i) = ⊤
  sameOverlap : ∀ (ε : Bool) (i j : Fin r), i ≠ j →
    (ι ε i) ⁻¹ᵁ U ε j =
      PrimeSpectrum.basicOpen (chartMk i (if ε then F₁ else F₀) (MvPolynomial.X j)) ∧
    ∃ φ : ChartRing j (if ε then F₁ else F₀) →+*
        Localization.Away (chartMk i (if ε then F₁ else F₀) (MvPolynomial.X j)),
      (∀ l : Fin r, φ (chartMk j (if ε then F₁ else F₀) (MvPolynomial.X l)) =
        if l = j then algebraMap _ _ (chartMk i (if ε then F₁ else F₀) (MvPolynomial.X i))
        else if l = i then
          IsLocalization.Away.invSelf (chartMk i (if ε then F₁ else F₀) (MvPolynomial.X j))
        else algebraMap _ _ (chartMk i (if ε then F₁ else F₀) (MvPolynomial.X l)) *
          IsLocalization.Away.invSelf (chartMk i (if ε then F₁ else F₀) (MvPolynomial.X j))) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ ι ε j =
        Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ ι ε i
  crossOverlap : ∀ (i j : Fin r),
    (Spec.map (CommRingCat.ofHom (algebraMap (ChartRing i F₀)
        (Localization.Away (chartMk i F₀ (MvPolynomial.X i))))) ≫ ι false i) ⁻¹ᵁ U true j =
      PrimeSpectrum.basicOpen (crossDenom E.val i j F₀) ∧
    (∃ ψ : ChartRing j F₁ →+* Localization.Away (crossDenom E.val i j F₀),
      (∀ l : Fin r, ψ (chartMk j F₁ (MvPolynomial.X l)) =
        if l = j then
          algebraMap (Localization.Away (chartMk i F₀ (MvPolynomial.X i))) _
            (IsLocalization.Away.invSelf (chartMk i F₀ (MvPolynomial.X i)))
        else algebraMap _ _ (crossDenom E.val i l F₀) *
          IsLocalization.Away.invSelf (crossDenom E.val i j F₀)) ∧
      Spec.map (CommRingCat.ofHom ψ) ≫ ι true j =
        Spec.map (CommRingCat.ofHom (algebraMap
            (Localization.Away (chartMk i F₀ (MvPolynomial.X i)))
            (Localization.Away (crossDenom E.val i j F₀)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (ChartRing i F₀)
            (Localization.Away (chartMk i F₀ (MvPolynomial.X i))))) ≫ ι false i)

/-- A morphism `μ : Y ⟶ H` of integral schemes is birational if it restricts to an isomorphism
between nonempty open subschemes of `Y` and `H`. -/
def IsBirationalMorphism {Y H : Scheme.{0}} (μ : Y ⟶ H) : Prop :=
  ∃ (V : Y.Opens) (U : H.Opens) (h : V ≤ μ ⁻¹ᵁ U),
    (V : Set Y).Nonempty ∧ (U : Set H).Nonempty ∧ IsIso (μ.resLE U V h)

/-- Pushforward of an exterior form in `ExteriorAlgebra B Ω[B⁄k]` along a `k`-algebra map
`B →ₐ[k] K`. -/
noncomputable def pushExteriorForm {k B K : Type} [Field k] [CommRing B] [Field K]
    [Algebra k B] [Algebra k K] (ρ : B →ₐ[k] K)
    (ω : ExteriorAlgebra B Ω[B⁄k]) : ExteriorAlgebra K Ω[K⁄k] :=
  let _ : Algebra B K := ρ.toRingHom.toAlgebra
  let _ : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
  ExteriorAlgebra.liftAlternating
    (fun m =>
      { ((ExteriorAlgebra.ιMulti K m).toMultilinearMap.restrictScalars B).compLinearMap
          (fun _ => KaehlerDifferential.map k k B K) with
        map_eq_zero_of_eq' := fun _ _ _ hv hij =>
          (ExteriorAlgebra.ιMulti K m).map_eq_zero_of_eq _ (congrArg _ hv) hij }) ω

/-- A hypersurface `(H, sH)` in `ℙ(E)` presented by `A` admits a crepant resolution if there is a
proper birational `k`-morphism `μ : Y ⟶ H` from an integral scheme `Y` smooth of relative
dimension `r - 1` over `k` such that the pullback of the local Poincaré-residue generator of `ω_H`
on every chart extends to a local free generator of `ω_Y = ⋀^{r-1} Ω¹_{Y/k}`. -/
def AdmitsCrepantResolution {k : Type} [Field k] {r : ℕ}
    {E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ}
    {F₀ F₁ : MvPolynomial (Fin r) (Polynomial k)}
    {H : Scheme.{0}} (sH : H ⟶ Spec (.of k))
    (A : HypersurfaceAtlas E F₀ F₁ H sH) : Prop :=
  ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of k)) (μ : Y ⟶ H),
    μ ≫ sH = sY ∧
    IsIntegral Y ∧
    SmoothOfRelativeDimension (r - 1) sY ∧
    IsProper μ ∧
    IsBirationalMorphism μ ∧
    ∀ (ε : Bool) (i : Fin r) (y : Y), μ y ∈ A.U ε i →
      ∃ (V : Y.Opens) (φ : ChartRing i (if ε then F₁ else F₀) →+* Γ(Y, V))
        (hV : IsAffineOpen V),
        y ∈ V ∧
        V.ι ≫ μ = hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ A.ι ε i ∧
        let _ : Algebra k Γ(Y, V) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
            Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.toAlgebra
        ∃ ω : ExteriorAlgebra Γ(Y, V) Ω[Γ(Y, V)⁄k],
          ω ∈ ExteriorAlgebra.exteriorPower Γ(Y, V) (r - 1) Ω[Γ(Y, V)⁄k] ∧
          (∀ α ∈ ExteriorAlgebra.exteriorPower Γ(Y, V) (r - 1) Ω[Γ(Y, V)⁄k],
            ∃! b : Γ(Y, V), α = b • ω) ∧
          ∀ (K : Type) [Field K] [Algebra k K] (ρ : Γ(Y, V) →ₐ[k] K),
            Function.Injective ρ →
            ∀ (m : ℕ) (hm : r = m + 1) (a : Fin (m + 1)),
              ρ (φ (chartMk i (if ε then F₁ else F₀)
                  (MvPolynomial.pderiv (a.cast hm.symm)
                    (chartPoly i (if ε then F₁ else F₀))))) •
                pushExteriorForm ρ ω =
              ((-1 : K) ^ a.val) •
                ExteriorAlgebra.ιMulti K m (fun l : Fin m =>
                  KaehlerDifferential.D k K
                    (ρ (φ (chartMk i (if ε then F₁ else F₀)
                      (MvPolynomial.X ((a.succAbove l).cast hm.symm))))))

/-- Does there exist a non-trivial algebraic vector bundle `E → ℙ¹` of rank `r ≥ 1` with
`deg E = 0` whose projectivization `ℙ(E)` contains an integral hypersurface in `|𝒪_{ℙ(E)}(r)|`
admitting a crepant resolution? -/
theorem main :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
      (r : ℕ) (_ : 1 ≤ r)
      (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ)
      (F₀ F₁ : MvPolynomial (Fin r) (Polynomial k))
      (H : Scheme.{0}) (sH : H ⟶ Spec (.of k))
      (A : HypersurfaceAtlas E F₀ F₁ H sH),
      ¬ IsTrivialVectorBundle E ∧
      HasDegreeZero E ∧
      IsGlobalSectionOfOr E F₀ F₁ ∧
      IsIntegral H ∧
      IsProper sH ∧
      AdmitsCrepantResolution sH A := by
  sorry

end OMA.S_mo_393504
