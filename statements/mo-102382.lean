import Mathlib

/-!
# MathOverflow 102382: Henselization and completion of a smooth affine scheme
along a smooth closed subscheme vs. its normal bundle

Source: https://mathoverflow.net/questions/102382

Let `Z ↪ X` be a closed embedding of smooth affine schemes over a base ring `R`, given
algebraically by a smooth `R`-algebra `A` and an ideal `I` of `A` such that `A ⧸ I` is
smooth over `R`. The normal bundle `N_{X/Z}` is the spectrum of the symmetric algebra
`SymmetricAlgebra (A ⧸ I) I.Cotangent` with zero section given by the augmentation ideal
`normalZeroIdeal A I`.

We formalize both questions of MathOverflow 102382 (plus the stronger existence of a common
affine étale neighborhood):
1. Existence of a common affine étale neighborhood of `(A, I)` and `(N_{X/Z}, Z)`.
2. Existence and isomorphism of the Henselizations `X^h_Z ≅ (N_{X/Z})^h_Z` over `R`
   respecting the closed embedding of `Z`.
3. Isomorphism of the adic completions `X̂_Z ≅ (N_{X/Z})̂_Z` over `R` respecting the closed
   embedding of `Z`.
-/

namespace OMA.S_mo_102382

universe u

/-- Coordinate ring of the normal bundle `N_{X/Z}` of `Z = Spec(A ⧸ I)` in `X = Spec(A)`. -/
abbrev NormalBundleAlg (A : Type u) [CommRing A] (I : Ideal A) : Type u :=
  SymmetricAlgebra (A ⧸ I) I.Cotangent

/-- Augmentation map `Sym_{A/I}(I/I^2) → A/I` corresponding to the zero section `Z ↪ N_{X/Z}`. -/
def normalZeroProj (A : Type u) [CommRing A] (I : Ideal A) :
    NormalBundleAlg A I →ₐ[A ⧸ I] A ⧸ I :=
  SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)

/-- Ideal of the zero section `Z ↪ N_{X/Z}` inside `NormalBundleAlg A I`. -/
def normalZeroIdeal (A : Type u) [CommRing A] (I : Ideal A) : Ideal (NormalBundleAlg A I) :=
  RingHom.ker (normalZeroProj A I).toRingHom

/-- Canonical `R`-algebra structure map on `NormalBundleAlg A I` induced by `R → A → A ⧸ I`. -/
def normalBundleStructureMap (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (I : Ideal A) : R →+* NormalBundleAlg A I :=
  (algebraMap (A ⧸ I) (NormalBundleAlg A I)).comp (algebraMap R (A ⧸ I))

/-- Induced quotient map `A ⧸ I → H ⧸ I H` for a ring homomorphism `η : A →+* H`. -/
def quotientMapInduced {A H : Type u} [CommRing A] [CommRing H] (I : Ideal A)
    (η : A →+* H) : A ⧸ I →+* H ⧸ I.map η :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map η)).comp η)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem η ha))

/-- A pair `(H, K)` is Henselian if every étale `H`-algebra lifts sections uniquely across
`H → H ⧸ K` (Stacks Project Tag 09XI). -/
def IsHenselianPair (H : Type u) [CommRing H] (K : Ideal H) : Prop :=
  ∀ (E : Type u) [CommRing E] [Algebra H E], Algebra.Etale H E →
    ∀ σ : E →ₐ[H] H ⧸ K,
      ∃! τ : E →ₐ[H] H, (Ideal.Quotient.mkₐ H K).comp τ = σ

/-- `(H, η)` is the Henselization of the pair `(A, I)` (Stacks Project Tag 0A02 / 0DYD):
`(H, I H)` is a Henselian pair, `A ⧸ I → H ⧸ I H` is bijective, and `(H, η)` is initial
among ring homomorphisms from `(A, I)` to Henselian pairs `(T, L)`. -/
def IsHenselization (A : Type u) [CommRing A] (I : Ideal A)
    (H : Type u) [CommRing H] (η : A →+* H) : Prop :=
  IsHenselianPair H (I.map η) ∧
  Function.Bijective (quotientMapInduced I η) ∧
  ∀ (T : Type u) [CommRing T] (L : Ideal T), IsHenselianPair T L →
    ∀ φ : A →+* T, I.map φ ≤ L →
      ∃! ψ : H →+* T, ψ.comp η = φ

/-- Quotient identification `A ⧸ (I^1 • ⊤) →+* A ⧸ I`. -/
def quotPowOneToIdeal (A : Type u) [CommRing A] (I : Ideal A) :
    A ⧸ (I ^ 1 • (⊤ : Ideal A)) →+* A ⧸ I :=
  Ideal.Quotient.lift (I ^ 1 • (⊤ : Ideal A)) (Ideal.Quotient.mk I)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.smul_le.mpr (fun _ hr _ _ => I.mul_mem_right _ (pow_one I ▸ hr)) ha))

/-- Canonical reduction map `AdicCompletion I A →+* A ⧸ I` modulo `I`. -/
noncomputable def adicCompletionModIdeal (A : Type u) [CommRing A] (I : Ideal A) :
    AdicCompletion I A →+* A ⧸ I where
  toFun x := quotPowOneToIdeal A I (x.val 1)
  map_one' :=
    Eq.trans (congrArg (quotPowOneToIdeal A I) (AdicCompletion.val_one I 1))
      (quotPowOneToIdeal A I).map_one
  map_mul' x y :=
    Eq.trans (congrArg (quotPowOneToIdeal A I) (AdicCompletion.val_mul I 1 x y))
      ((quotPowOneToIdeal A I).map_mul (x.val 1) (y.val 1))
  map_zero' :=
    Eq.trans (congrArg (quotPowOneToIdeal A I) ((AdicCompletion.eval I A 1).map_zero))
      (quotPowOneToIdeal A I).map_zero
  map_add' x y :=
    Eq.trans (congrArg (quotPowOneToIdeal A I) (congrFun (AdicCompletion.val_add x y) 1))
      ((quotPowOneToIdeal A I).map_add (x.val 1) (y.val 1))

/-- Reduction of `AdicCompletion (normalZeroIdeal A I) (NormalBundleAlg A I)` to `A ⧸ I`. -/
noncomputable def normalCompletionToBase (A : Type u) [CommRing A] (I : Ideal A) :
    AdicCompletion (normalZeroIdeal A I) (NormalBundleAlg A I) →+* A ⧸ I :=
  (Ideal.Quotient.lift (normalZeroIdeal A I) (normalZeroProj A I).toRingHom (fun _ h => h)).comp
    (adicCompletionModIdeal (NormalBundleAlg A I) (normalZeroIdeal A I))

/-- For any closed embedding `Z = Spec(A ⧸ I) ↪ X = Spec(A)` of smooth affine `R`-schemes:
(1) `(A, I)` and `(N_{X/Z}, Z)` possess a common affine étale neighborhood over `R` and `Z`;
(2) Henselizations of both pairs exist, and any two Henselizations are isomorphic over `R`
    respecting the closed embedding of `Z`;
(3) The adic completions of `A` along `I` and of `NormalBundleAlg A I` along
    `normalZeroIdeal A I` are isomorphic over `R` respecting the closed embedding of `Z`. -/
theorem main :
    ∀ (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
      [Algebra.Smooth R A] (I : Ideal A) [Algebra.Smooth R (A ⧸ I)],
    (∃ (C : Type u) (_ : CommRing C) (α : A →+* C) (β : NormalBundleAlg A I →+* C),
      RingHom.Etale α ∧
      RingHom.Etale β ∧
      α.comp (algebraMap R A) = β.comp (normalBundleStructureMap R A I) ∧
      I.map α = (normalZeroIdeal A I).map β ∧
      Function.Bijective (quotientMapInduced I α) ∧
      Function.Bijective (quotientMapInduced (normalZeroIdeal A I) β) ∧
      ∀ x : A,
        Ideal.Quotient.mk (I.map α) (α x) =
          Ideal.Quotient.mk (I.map α)
            (β (algebraMap (A ⧸ I) (NormalBundleAlg A I) (Ideal.Quotient.mk I x)))) ∧
    ((∃ (H₁ : Type u) (_ : CommRing H₁) (η₁ : A →+* H₁), IsHenselization A I H₁ η₁) ∧
     (∃ (H₂ : Type u) (_ : CommRing H₂) (η₂ : NormalBundleAlg A I →+* H₂),
       IsHenselization (NormalBundleAlg A I) (normalZeroIdeal A I) H₂ η₂) ∧
     ∀ (H₁ : Type u) [CommRing H₁] (η₁ : A →+* H₁)
       (H₂ : Type u) [CommRing H₂] (η₂ : NormalBundleAlg A I →+* H₂),
       IsHenselization A I H₁ η₁ →
       IsHenselization (NormalBundleAlg A I) (normalZeroIdeal A I) H₂ η₂ →
       ∃ e : H₁ ≃+* H₂,
         (∀ r : R, e (η₁ (algebraMap R A r)) = η₂ (normalBundleStructureMap R A I r)) ∧
         (I.map η₁).map e.toRingHom = (normalZeroIdeal A I).map η₂ ∧
         ∀ x : A,
           Ideal.Quotient.mk ((normalZeroIdeal A I).map η₂) (e (η₁ x)) =
             Ideal.Quotient.mk ((normalZeroIdeal A I).map η₂)
               (η₂ (algebraMap (A ⧸ I) (NormalBundleAlg A I) (Ideal.Quotient.mk I x)))) ∧
    (∃ e : AdicCompletion I A ≃+* AdicCompletion (normalZeroIdeal A I) (NormalBundleAlg A I),
      (∀ r : R,
        e (AdicCompletion.of I A (algebraMap R A r)) =
          AdicCompletion.of (normalZeroIdeal A I) (NormalBundleAlg A I)
            (normalBundleStructureMap R A I r)) ∧
      ∀ x : AdicCompletion I A,
        normalCompletionToBase A I (e x) = adicCompletionModIdeal A I x) := by
  sorry

end OMA.S_mo_102382
