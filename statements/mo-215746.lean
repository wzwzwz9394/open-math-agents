import Mathlib

/-!
# Elementary examples on sheaf extension

Source: https://mathoverflow.net/questions/215746

Let `V ⊆ ℙⁿ_ℂ` be a projective variety and `C_V ⊆ T*ℙⁿ_ℂ` its conormal subvariety.
Denote by `𝒪_{C_V}` its structure sheaf on `T*ℙⁿ_ℂ`. This file formalizes the
ambient sheaf extension vanishing condition `Ext¹_{T*ℙⁿ}(𝒪_{C_V}, 𝒪_{C_V}) = 0`,
which holds if and only if `V = ℙⁿ` (i.e. the homogeneous prime ideal `I` of `V`
is `⊥`).
-/

namespace OMA.S_mo_215746

/-- Homogeneous coordinate polynomial ring `ℂ[Z₀, …, Zₙ]` of `ℙⁿ_ℂ`. -/
abbrev HomogPoly (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

/-- An ideal of `ℂ[Z₀, …, Zₙ]` is homogeneous if it contains all homogeneous
components of each of its elements. -/
def IsHomogeneousIdeal {n : ℕ} (I : Ideal (HomogPoly n)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I

/-- A nonempty irreducible projective variety `V ⊆ ℙⁿ_ℂ`, represented by its
homogeneous prime ideal `I ⊂ ℂ[Z₀, …, Zₙ]` not containing the irrelevant ideal. -/
def IsProjectiveVariety {n : ℕ} (I : Ideal (HomogPoly n)) : Prop :=
  IsHomogeneousIdeal I ∧ I.IsPrime ∧ ∃ i : Fin (n + 1), MvPolynomial.X i ∉ I

/-- Variables on the standard affine chart `π⁻¹(Uᵣ) = T*Uᵣ ≅ 𝔸²ⁿ_ℂ` of `T*ℙⁿ_ℂ`:
`Sum.inl ⟨i, h⟩` is the base coordinate `xᵢ = Zᵢ / Zᵣ` (`i ≠ r`), and
`Sum.inr ⟨i, h⟩` is the cotangent fiber coordinate `ξᵢ = Zᵣ Wᵢ` (`i ≠ r`). -/
abbrev ChartVar (n : ℕ) (r : Fin (n + 1)) :=
  {i : Fin (n + 1) // i ≠ r} ⊕ {i : Fin (n + 1) // i ≠ r}

/-- Coordinate ring `ℂ[xᵢ, ξᵢ : i ≠ r]` of the affine chart `T*Uᵣ ⊆ T*ℙⁿ_ℂ`. -/
abbrev ChartRing (n : ℕ) (r : Fin (n + 1)) := MvPolynomial (ChartVar n r) ℂ

/-- Base coordinate `xᵢ = Zᵢ / Zᵣ` on chart `r` (equal to `1` when `i = r`). -/
noncomputable def xCoord (n : ℕ) (r i : Fin (n + 1)) : ChartRing n r :=
  if h : i = r then 1 else MvPolynomial.X (Sum.inl ⟨i, h⟩)

/-- Cotangent fiber coordinate `ξᵢ = Zᵣ Wᵢ` on chart `r` (satisfying the Euler
relation `∑ᵢ xᵢ ξᵢ = 0`, so `ξᵣ = - ∑_{j ≠ r} xⱼ ξⱼ`). -/
noncomputable def xiCoord (n : ℕ) (r i : Fin (n + 1)) : ChartRing n r :=
  if h : i = r then
    -∑ j : {j : Fin (n + 1) // j ≠ r},
      MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)
  else
    MvPolynomial.X (Sum.inr ⟨i, h⟩)

/-- Coordinate ring of the double overlap `T*(Uᵣ ∩ Uₛ) ⊆ T*Uᵣ`. -/
abbrev OverlapRing (n : ℕ) (r s : Fin (n + 1)) :=
  Localization.Away (xCoord n r s)

/-- Localization of a chart-`r` module to the double overlap `T*(Uᵣ ∩ Uₛ)`. -/
abbrev OverlapMod (n : ℕ) (r s : Fin (n + 1)) (M : Type)
    [AddCommGroup M] [Module (ChartRing n r) M] :=
  LocalizedModule (Submonoid.powers (xCoord n r s)) M

/-- Variable assignment for the transition map from chart `s` to `T*(Uᵣ ∩ Uₛ)`:
`yᵢ = xᵢ / xₛ` and `ηᵢ = xₛ ξᵢ`. -/
noncomputable def chartToOverlapVar (n : ℕ) (r s : Fin (n + 1)) :
    ChartVar n s → OverlapRing n r s
  | Sum.inl i =>
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r i.1) *
        IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)
  | Sum.inr i =>
      algebraMap (ChartRing n r) (OverlapRing n r s)
        (xCoord n r s * xiCoord n r i.1)

/-- Evaluation of chart-`s` coordinates inside `OverlapRing n r s`. -/
noncomputable def chartToOverlap (n : ℕ) (r s : Fin (n + 1)) :
    ChartRing n s →+* OverlapRing n r s :=
  MvPolynomial.eval₂Hom
    ((algebraMap (ChartRing n r) (OverlapRing n r s)).comp MvPolynomial.C)
    (chartToOverlapVar n r s)

/-- Transition ring isomorphism `OverlapRing n s r →+* OverlapRing n r s` on `T*(Uᵣ ∩ Uₛ)`. -/
noncomputable def overlapHom (n : ℕ) (r s : Fin (n + 1)) :
    OverlapRing n s r →+* OverlapRing n r s :=
  let hUnit : IsUnit (chartToOverlap n r s (xCoord n s r)) :=
    dite (r = s)
      (fun h =>
        let h1 : xCoord n s r = 1 := dif_pos h
        Eq.mpr
          (congrArg IsUnit (Eq.trans (congrArg (chartToOverlap n r s) h1) (map_one _)))
          isUnit_one)
      (fun h =>
        let h1 : xCoord n s r = MvPolynomial.X (Sum.inl ⟨r, h⟩) := dif_neg h
        let h2 : xCoord n r r = 1 := dif_pos rfl
        let h3 : chartToOverlap n r s (MvPolynomial.X (Sum.inl ⟨r, h⟩)) =
            chartToOverlapVar n r s (Sum.inl ⟨r, h⟩) :=
          MvPolynomial.eval₂Hom_X'
            ((algebraMap (ChartRing n r) (OverlapRing n r s)).comp MvPolynomial.C)
            (chartToOverlapVar n r s) (Sum.inl ⟨r, h⟩)
        let h4 : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r r) = 1 :=
          Eq.trans (congrArg (algebraMap (ChartRing n r) (OverlapRing n r s)) h2) (map_one _)
        let heq : chartToOverlap n r s (xCoord n s r) =
            IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) :=
          Eq.trans (congrArg (chartToOverlap n r s) h1)
            (Eq.trans h3
              (Eq.trans
                (congrArg
                  (· * IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) h4)
                (one_mul _)))
        let hInv : IsUnit (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) :=
          isUnit_iff_exists_inv.mpr
            ⟨algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s),
              Eq.trans (mul_comm _ _)
                (IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s))⟩
        Eq.mpr (congrArg IsUnit heq) hInv)
  IsLocalization.lift (M := Submonoid.powers (xCoord n s r))
    (g := chartToOverlap n r s)
    (fun y =>
      Exists.elim y.2 fun k hk =>
        Eq.mpr
          (congrArg IsUnit
            (Eq.trans
              (congrArg (chartToOverlap n r s) hk.symm)
              (map_pow (chartToOverlap n r s) (xCoord n s r) k)))
          (hUnit.pow k))

/-- Quasi-coherent sheaf on `T*ℙⁿ_ℂ`, given by its modules on the standard affine
open cover `{T*Uᵣ}` together with compatible overlap gluing isomorphisms. -/
structure QCohSheaf (n : ℕ) where
  sec : Fin (n + 1) → Type
  addCommGroup : ∀ r, AddCommGroup (sec r)
  module : ∀ r, Module (ChartRing n r) (sec r)
  glue : ∀ r s,
    @LinearMap (OverlapRing n s r) (OverlapRing n r s) _ _ (overlapHom n r s)
      (@OverlapMod n s r (sec s) (addCommGroup s) (module s))
      (@OverlapMod n r s (sec r) (addCommGroup r) (module r))
      _ _ _ _
  glue_self : ∀ (r : Fin (n + 1)) (m : @OverlapMod n r r (sec r) (addCommGroup r) (module r)),
    glue r r m = m
  glue_comp_inv : ∀ (r s : Fin (n + 1))
      (m : @OverlapMod n r s (sec r) (addCommGroup r) (module r)),
    glue r s (glue s r m) = m
  glue_cocycle : ∀ (r s t : Fin (n + 1)) (m : sec t) (m' : sec s) (m₁ m₂ : sec r)
      (a b c : ℕ),
    glue s t (@LocalizedModule.mk _ _ (Submonoid.powers (xCoord n t s)) _
        (addCommGroup t).toAddCommMonoid (module t) m 1) =
      @LocalizedModule.mk _ _ (Submonoid.powers (xCoord n s t)) _
        (addCommGroup s).toAddCommMonoid (module s) m'
        ⟨xCoord n s t ^ a, ⟨a, rfl⟩⟩ →
    glue r s (@LocalizedModule.mk _ _ (Submonoid.powers (xCoord n s r)) _
        (addCommGroup s).toAddCommMonoid (module s) m' 1) =
      @LocalizedModule.mk _ _ (Submonoid.powers (xCoord n r s)) _
        (addCommGroup r).toAddCommMonoid (module r) m₁
        ⟨xCoord n r s ^ b, ⟨b, rfl⟩⟩ →
    glue r t (@LocalizedModule.mk _ _ (Submonoid.powers (xCoord n t r)) _
        (addCommGroup t).toAddCommMonoid (module t) m 1) =
      @LocalizedModule.mk _ _ (Submonoid.powers (xCoord n r t)) _
        (addCommGroup r).toAddCommMonoid (module r) m₂
        ⟨xCoord n r t ^ c, ⟨c, rfl⟩⟩ →
    ∃ N : ℕ,
      let _ := addCommGroup r
      let _ := module r
      (xCoord n r s * xCoord n r t) ^ N • xCoord n r t ^ c • xCoord n r s ^ a • m₁ =
        (xCoord n r s * xCoord n r t) ^ N • xCoord n r s ^ b • xCoord n r t ^ a • m₂

instance (n : ℕ) (ℱ : QCohSheaf n) (r : Fin (n + 1)) : AddCommGroup (ℱ.sec r) :=
  ℱ.addCommGroup r

instance (n : ℕ) (ℱ : QCohSheaf n) (r : Fin (n + 1)) : Module (ChartRing n r) (ℱ.sec r) :=
  ℱ.module r

/-- Morphism of quasi-coherent sheaves on `T*ℙⁿ_ℂ`. -/
structure QCohHom {n : ℕ} (ℱ 𝒢 : QCohSheaf n) where
  app : ∀ r : Fin (n + 1), ℱ.sec r →ₗ[ChartRing n r] 𝒢.sec r
  comm : ∀ (r s : Fin (n + 1)) (m : OverlapMod n s r (ℱ.sec s)),
    𝒢.glue r s (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (app s) m) =
      LocalizedModule.map (Submonoid.powers (xCoord n r s)) (app r) (ℱ.glue r s m)

/-- A sequence `0 → ℱ → ℰ → 𝒢 → 0` of quasi-coherent sheaves on `T*ℙⁿ_ℂ` is
short exact if it is exact on every standard affine open chart `T*Uᵣ`. -/
def IsShortExact {n : ℕ} {ℱ ℰ 𝒢 : QCohSheaf n}
    (α : QCohHom ℱ ℰ) (β : QCohHom ℰ 𝒢) : Prop :=
  ∀ r : Fin (n + 1),
    Function.Injective (α.app r) ∧
    Function.Surjective (β.app r) ∧
    LinearMap.ker (β.app r) = LinearMap.range (α.app r)

/-- A morphism `β : ℰ → 𝒢` splits if it admits a global right inverse `σ : 𝒢 → ℰ`. -/
def Splits {n : ℕ} {ℰ 𝒢 : QCohSheaf n} (β : QCohHom ℰ 𝒢) : Prop :=
  ∃ σ : QCohHom 𝒢 ℰ, ∀ (r : Fin (n + 1)) (x : 𝒢.sec r), β.app r (σ.app r x) = x

/-- Yoneda vanishing `Ext¹_{T*ℙⁿ}(ℱ, ℱ) = 0`: every self-extension of `ℱ` in
`QCoh(T*ℙⁿ_ℂ)` splits. -/
def Ext1Vanishes {n : ℕ} (ℱ : QCohSheaf n) : Prop :=
  ∀ (ℰ : QCohSheaf n) (α : QCohHom ℱ ℰ) (β : QCohHom ℰ ℱ),
    IsShortExact α β → Splits β

/-- Punctured affine cone `Z(I) \ {0} ⊆ ℂⁿ⁺¹ \ {0}` of `V = V(I) ⊆ ℙⁿ_ℂ`. -/
def coneZeroLocus {n : ℕ} (I : Ideal (HomogPoly n)) : Set (Fin (n + 1) → ℂ) :=
  {z | z ≠ 0 ∧ ∀ F ∈ I, MvPolynomial.eval z F = 0}

/-- Conormal fiber at `z ∈ Z(I) \ {0}`: the `ℂ`-span of the gradients
`∇F(z) = (∂F/∂Z₀(z), …, ∂F/∂Zₙ(z))` for `F ∈ I`. -/
def conormalFiber {n : ℕ} (I : Ideal (HomogPoly n)) (z : Fin (n + 1) → ℂ) :
    Submodule ℂ (Fin (n + 1) → ℂ) :=
  Submodule.span ℂ {v | ∃ F ∈ I, v = fun j => MvPolynomial.eval z (MvPolynomial.pderiv j F)}

/-- Jacobian rank of `I` at `z`. -/
noncomputable def jacRank {n : ℕ} (I : Ideal (HomogPoly n)) (z : Fin (n + 1) → ℂ) : ℕ :=
  Module.finrank ℂ (conormalFiber I z)

/-- Maximum Jacobian rank of `I` on `Z(I) \ {0}` (equal to `codim_{ℙⁿ}(V)` over `ℂ`). -/
noncomputable def maxJacRank {n : ℕ} (I : Ideal (HomogPoly n)) : ℕ :=
  sSup {k | ∃ z ∈ coneZeroLocus I, jacRank I z = k}

/-- Smooth locus of the affine cone of `V` (points achieving maximum Jacobian rank). -/
def smoothLocus {n : ℕ} (I : Ideal (HomogPoly n)) : Set (Fin (n + 1) → ℂ) :=
  {z | z ∈ coneZeroLocus I ∧ jacRank I z = maxJacRank I}

/-- Conormal bundle `N*_{V_sm / ℙⁿ}` in Euler coordinates `(z, w)`. -/
def conormalSet {n : ℕ} (I : Ideal (HomogPoly n)) :
    Set ((Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) :=
  {p | p.1 ∈ smoothLocus I ∧ p.2 ∈ conormalFiber I p.1}

/-- Evaluation of chart-`r` polynomials at an Euler coordinate pair `(z, w)` with `zᵣ ≠ 0`. -/
noncomputable def evalChart (n : ℕ) (r : Fin (n + 1)) (z w : Fin (n + 1) → ℂ) :
    ChartRing n r →+* ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) fun v =>
    match v with
    | Sum.inl i => z i.1 / z r
    | Sum.inr i => z r * w i.1

/-- Defining ideal of the conormal subvariety `C_V = closure(N*_{V_sm / ℙⁿ})` on chart `T*Uᵣ`. -/
noncomputable def conormalIdeal {n : ℕ} (I : Ideal (HomogPoly n)) (r : Fin (n + 1)) :
    Ideal (ChartRing n r) :=
  ⨅ (p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))
    (_ : p ∈ conormalSet I) (_ : p.1 r ≠ 0),
    RingHom.ker (evalChart n r p.1 p.2)

/-- Predicate characterizing the structure sheaf `𝒪_{C_V}` of the conormal subvariety
`C_V ⊆ T*ℙⁿ_ℂ` in `QCoh(T*ℙⁿ_ℂ)`. -/
def IsConormalStructureSheaf {n : ℕ} (I : Ideal (HomogPoly n)) (ℱ : QCohSheaf n) : Prop :=
  ∃ e : ∀ r : Fin (n + 1),
      (ChartRing n r ⧸ conormalIdeal I r) ≃ₗ[ChartRing n r] ℱ.sec r,
    ∀ (r s : Fin (n + 1)) (p : ChartRing n s) (m : ChartRing n r) (k : ℕ),
      overlapHom n r s (algebraMap (ChartRing n s) (OverlapRing n s r) p) =
        IsLocalization.mk' (OverlapRing n r s) m
          ⟨xCoord n r s ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers (xCoord n r s)) k⟩ →
      ℱ.glue r s (LocalizedModule.mk (e s (Ideal.Quotient.mk (conormalIdeal I s) p)) 1) =
        LocalizedModule.mk (e r (Ideal.Quotient.mk (conormalIdeal I r) m))
          ⟨xCoord n r s ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers (xCoord n r s)) k⟩

/-- Complete characterization for MO 215746: for every projective variety `V ⊆ ℙⁿ_ℂ`,
the conormal structure sheaf `𝒪_{C_V}` exists in `QCoh(T*ℙⁿ_ℂ)` and satisfies
`Ext¹_{T*ℙⁿ}(𝒪_{C_V}, 𝒪_{C_V}) = 0` if and only if `V = ℙⁿ` (`I = ⊥`). -/
theorem main :
    ∀ (n : ℕ) (I : Ideal (HomogPoly n)),
      IsProjectiveVariety I →
      (∃ ℱ : QCohSheaf n, IsConormalStructureSheaf I ℱ) ∧
      (∀ ℱ : QCohSheaf n, IsConormalStructureSheaf I ℱ →
        (Ext1Vanishes ℱ ↔ I = ⊥)) := by
  sorry

end OMA.S_mo_215746
