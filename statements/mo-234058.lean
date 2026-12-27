import Mathlib

/-!
# MO 234058: Categorical quotients of separated schemes and flat extension of scalars

Source: https://mathoverflow.net/questions/234058

Formalizes Question 2 of MO 234058 (Question 1 is an open-ended survey question over `ℂ`): let `R`
be a finitely generated `ℤ`-algebra with a flat inclusion `φ : R ↪ ℂ`, let `𝒢` be an algebraic
reductive group over `R` acting on a separated `R`-scheme `𝒳`, and suppose the categorical quotient
`𝒳 // 𝒢` exists. Does extension of scalars along `φ` always satisfy `(𝒳 // 𝒢)_φ = 𝒳_φ // 𝒢_φ`?

We state the universal claim for the 1-dimensional split torus `𝒢 = 𝔾_{m, R} = Spec R[T, T⁻¹]`
(an algebraic reductive group over every base `R`) and for reduced, quasi-affine, finite-type,
separated `R`-schemes `𝒳`. A refutation of this statement immediately refutes the general claim
of Question 2.
-/

namespace OMA.S_mo_234058

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

/-- The coordinate ring `R[T, T⁻¹]` of the multiplicative group scheme `𝔾_{m, R}`. -/
noncomputable abbrev GmRing (R : CommRingCat.{0}) : CommRingCat.{0} :=
  CommRingCat.of (LaurentPolynomial R)

/-- The multiplicative group scheme `𝔾_{m, R} = Spec R[T, T⁻¹]`. -/
noncomputable abbrev Gm (R : CommRingCat.{0}) : Scheme.{0} :=
  Spec (GmRing R)

/-- The structure morphism `𝔾_{m, R} ⟶ Spec R`. -/
noncomputable abbrev gmStruct (R : CommRingCat.{0}) : Gm R ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)))

/-- The identity section `Spec R ⟶ 𝔾_{m, R}`. -/
noncomputable def gmUnit (R : CommRingCat.{0}) : Spec R ⟶ Gm R :=
  Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (LaurentPolynomial R)).toRingHom)

/-- The group multiplication `𝔾_{m, R} ×_{Spec R} 𝔾_{m, R} ⟶ 𝔾_{m, R}`. -/
noncomputable def gmMul (R : CommRingCat.{0}) : pullback (gmStruct R) (gmStruct R) ⟶ Gm R :=
  (pullbackSpecIso R (LaurentPolynomial R) (LaurentPolynomial R)).hom ≫
    Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R (LaurentPolynomial R)).toRingHom)

/-- The base-change morphism `𝔾_{m, S} ⟶ 𝔾_{m, R}` induced by `φ : R ⟶ S`. -/
noncomputable def gmMap {R S : CommRingCat.{0}} (φ : R ⟶ S) : Gm S ⟶ Gm R :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom))

/-- A scheme-theoretic action of `𝔾_{m, R}` on an `R`-scheme `(X, pX)`. -/
structure GmAction (R : CommRingCat.{0}) (X : Scheme.{0}) (pX : X ⟶ Spec R) where
  /-- The action morphism `𝔾_{m, R} ×_{Spec R} X ⟶ X`. -/
  act : pullback (gmStruct R) pX ⟶ X
  /-- The action is a morphism of `R`-schemes. -/
  over_base : act ≫ pX = pullback.snd (gmStruct R) pX ≫ pX
  /-- The identity section acts trivially. -/
  act_one : ∀ (u : X ⟶ pullback (gmStruct R) pX),
    u ≫ pullback.fst (gmStruct R) pX = pX ≫ gmUnit R →
    u ≫ pullback.snd (gmStruct R) pX = 𝟙 X →
    u ≫ act = 𝟙 X
  /-- Associativity of the action on all `T`-valued points. -/
  act_mul : ∀ (T : Scheme.{0})
    (g12 : T ⟶ pullback (gmStruct R) (gmStruct R))
    (u1 u2 u3 : T ⟶ pullback (gmStruct R) pX),
    u2 ≫ pullback.fst (gmStruct R) pX = g12 ≫ pullback.snd (gmStruct R) (gmStruct R) →
    u1 ≫ pullback.fst (gmStruct R) pX = g12 ≫ pullback.fst (gmStruct R) (gmStruct R) →
    u1 ≫ pullback.snd (gmStruct R) pX = u2 ≫ act →
    u3 ≫ pullback.fst (gmStruct R) pX = g12 ≫ gmMul R →
    u3 ≫ pullback.snd (gmStruct R) pX = u2 ≫ pullback.snd (gmStruct R) pX →
    u1 ≫ act = u3 ≫ act

/-- `actS` is the base change of the `𝔾_{m, R}`-action `act` along `φ : R ⟶ S`. -/
def IsBaseChangeAction {R S : CommRingCat.{0}} (φ : R ⟶ S)
    {X : Scheme.{0}} {pX : X ⟶ Spec R}
    (act : GmAction R X pX)
    (actS : GmAction S (pullback pX (Spec.map φ)) (pullback.snd pX (Spec.map φ))) : Prop :=
  ∀ (T : Scheme.{0})
    (uS : T ⟶ pullback (gmStruct S) (pullback.snd pX (Spec.map φ)))
    (uR : T ⟶ pullback (gmStruct R) pX),
    uR ≫ pullback.fst (gmStruct R) pX =
      uS ≫ pullback.fst (gmStruct S) (pullback.snd pX (Spec.map φ)) ≫ gmMap φ →
    uR ≫ pullback.snd (gmStruct R) pX =
      uS ≫ pullback.snd (gmStruct S) (pullback.snd pX (Spec.map φ)) ≫
        pullback.fst pX (Spec.map φ) →
    uS ≫ actS.act ≫ pullback.fst pX (Spec.map φ) = uR ≫ act.act

/-- `π : X ⟶ Y` is a categorical quotient of `(X, act)` by `𝔾_{m, R}` in `R`-schemes. -/
structure IsCategoricalQuotient (R : CommRingCat.{0}) (X : Scheme.{0}) (pX : X ⟶ Spec R)
    (act : GmAction R X pX) (Y : Scheme.{0}) (pY : Y ⟶ Spec R) (π : X ⟶ Y) : Prop where
  /-- `π` is a morphism over `Spec R`. -/
  over_base : π ≫ pY = pX
  /-- `π` is `𝔾_{m, R}`-invariant. -/
  invariant : act.act ≫ π = pullback.snd (gmStruct R) pX ≫ π
  /-- Universal property among all `𝔾_{m, R}`-invariant morphisms of `R`-schemes. -/
  universal : ∀ (Z : Scheme.{0}) (pZ : Z ⟶ Spec R) (f : X ⟶ Z),
    f ≫ pZ = pX →
    act.act ≫ f = pullback.snd (gmStruct R) pX ≫ f →
    ∃! g : Y ⟶ Z, g ≫ pZ = pY ∧ π ≫ g = f

/-- Question 2 of MO 234058: does every categorical quotient of a separated `R`-scheme by an
algebraic reductive group commute with flat extension of scalars `φ : R ↪ ℂ`? -/
theorem main :
    ∀ (R : CommRingCat.{0}) [Algebra.FiniteType ℤ R]
      (φ : R ⟶ CommRingCat.of ℂ)
      (_hφ_inj : Function.Injective φ)
      (_hφ_flat : RingHom.Flat φ.hom)
      (X : Scheme.{0}) (pX : X ⟶ Spec R)
      [IsSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
      [X.IsQuasiAffine] [IsReduced X]
      (act : GmAction R X pX)
      (actC : GmAction (CommRingCat.of ℂ)
        (pullback pX (Spec.map φ)) (pullback.snd pX (Spec.map φ)))
      (_hactC : IsBaseChangeAction φ act actC)
      (Y : Scheme.{0}) (pY : Y ⟶ Spec R) (π : X ⟶ Y),
      IsCategoricalQuotient R X pX act Y pY π →
      ∃ π' : pullback pX (Spec.map φ) ⟶ pullback pY (Spec.map φ),
        IsCategoricalQuotient (CommRingCat.of ℂ)
          (pullback pX (Spec.map φ)) (pullback.snd pX (Spec.map φ))
          actC
          (pullback pY (Spec.map φ)) (pullback.snd pY (Spec.map φ)) π' := by
  sorry

end OMA.S_mo_234058
