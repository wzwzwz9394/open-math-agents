import Mathlib

/-!
# MathOverflow 338027: Atlas property of Ext¹(O_x, L(-x)) on Coh_{1,d,L}(X)

Formalizes the question of whether, for every algebraically closed field `k` and integer `d`,
the one-dimensional extension space `Ext¹(O_0, O(d - 1)) ≅ 𝔸¹_k = Spec k[a]` forms a smooth
atlas for a neighborhood of the coherent sheaf `E_0 = O(d - 1) ⊕ O_0` in the stack
`Coh_{1,d,L}(ℙ¹_k)` of rank-1, degree-`d`, determinant-`L = O(d)` coherent sheaves on `ℙ¹_k`.

Any smooth morphism `Spec k[a] → Coh_{1,d,L}(ℙ¹_k)` hitting `E_0` at a closed point `a₀ : k`
satisfies the infinitesimal lifting criterion over the dual numbers `k[ε] = DualNumber k`:
every `k[ε]`-flat coherent sheaf `F` on `ℙ¹_{k[ε]}` with a global locally free resolution
`0 → O(d - 2) → O(d - 1) ⊕ O(d - 1) → F → 0` (hence of rank 1, degree `d`, and determinant
`O(d)`) and special fiber `E_0` must arise as the base change along `a ↦ a₀ + c ε` for some
`c : k`.
-/

open scoped Polynomial LaurentPolynomial TensorProduct DualNumber

namespace OMA.S_mo_338027

/-- The coordinate-inversion automorphism `T ↦ T⁻¹` on Laurent polynomials `B[T;T⁻¹]`,
identifying the affine coordinate `t = X₁/X₀` on `U₀` with `s⁻¹ = (X₀/X₁)⁻¹` on `U_∞`. -/
noncomputable def laurentInv (B : Type) [CommRing B] : B[T;T⁻¹] ≃+* B[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingEquiv B
    { toEquiv := Equiv.neg ℤ
      map_add' := neg_add }

instance laurentInv_invPair (B : Type) [CommRing B] :
    RingHomInvPair (laurentInv B : B[T;T⁻¹] →+* B[T;T⁻¹])
      ((laurentInv B).symm : B[T;T⁻¹] →+* B[T;T⁻¹]) :=
  RingHomInvPair.of_ringEquiv (laurentInv B)

instance laurentInv_invPair_symm (B : Type) [CommRing B] :
    RingHomInvPair ((laurentInv B).symm : B[T;T⁻¹] →+* B[T;T⁻¹])
      (laurentInv B : B[T;T⁻¹] →+* B[T;T⁻¹]) :=
  RingHomInvPair.of_ringEquiv_symm (laurentInv B)

/-- Functoriality of Laurent polynomials along a ring homomorphism `B →+* B'`. -/
noncomputable def laurentMap {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') :
    B[T;T⁻¹] →+* B'[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ f

/-- A `B`-flat family of coherent sheaves on `ℙ¹_B = U₀ ∪ U_∞` over a commutative `k`-algebra `B`,
presented by finitely generated `B[X]`-modules `M0` on `U₀` and `MInf` on `U_∞` (both flat over
`B`) together with a `laurentInv B`-semilinear gluing isomorphism on the overlap `U₀ ∩ U_∞`. -/
structure CohP1 (k B : Type) [Field k] [CommRing B] [Algebra k B] where
  M0 : Type
  MInf : Type
  add0 : AddCommGroup M0
  mod0 : Module B[X] M0
  addInf : AddCommGroup MInf
  modInf : Module B[X] MInf
  fin0 : Module.Finite B[X] M0
  finInf : Module.Finite B[X] MInf
  modB0 : Module B M0
  modBInf : Module B MInf
  scalar0 : IsScalarTower B B[X] M0
  scalarInf : IsScalarTower B B[X] MInf
  flat0 : Module.Flat B M0
  flatInf : Module.Flat B MInf
  gluing :
    (B[T;T⁻¹] ⊗[B[X]] M0) ≃ₛₗ[(laurentInv B : B[T;T⁻¹] →+* B[T;T⁻¹])] (B[T;T⁻¹] ⊗[B[X]] MInf)

section CohP1Instances
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] (E : CohP1 k B)

instance : AddCommGroup E.M0 := E.add0
instance : Module B[X] E.M0 := E.mod0
instance : AddCommGroup E.MInf := E.addInf
instance : Module B[X] E.MInf := E.modInf
instance : Module.Finite B[X] E.M0 := E.fin0
instance : Module.Finite B[X] E.MInf := E.finInf
instance : Module B E.M0 := E.modB0
instance : Module B E.MInf := E.modBInf
instance : IsScalarTower B B[X] E.M0 := E.scalar0
instance : IsScalarTower B B[X] E.MInf := E.scalarInf
instance : Module.Flat B E.M0 := E.flat0
instance : Module.Flat B E.MInf := E.flatInf

end CohP1Instances

/-- `F : CohP1 k B'` is isomorphic to the base change (pullback) of `E : CohP1 k B` along
`f : B →ₐ[k] B'` if `F.M0` and `F.MInf` are `B'[X]`-linearly equivalent to the base-changed
chart modules `B'[X] ⊗[B[X]] E.M0` and `B'[X] ⊗[B[X]] E.MInf` compatibly with the gluing
isomorphisms on `U₀ ∩ U_∞`. -/
def CohP1.IsPullback {k B B' : Type} [Field k] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') (E : CohP1 k B) (F : CohP1 k B') : Prop :=
  letI : Algebra B[X] B'[X] := (Polynomial.mapRingHom f.toRingHom).toAlgebra
  ∃ (e0 : (B'[X] ⊗[B[X]] E.M0) ≃ₗ[B'[X]] F.M0)
    (eInf : (B'[X] ⊗[B[X]] E.MInf) ≃ₗ[B'[X]] F.MInf)
    (g0 : (B[T;T⁻¹] ⊗[B[X]] E.M0) →ₛₗ[laurentMap f.toRingHom] (B'[T;T⁻¹] ⊗[B'[X]] F.M0))
    (gInf : (B[T;T⁻¹] ⊗[B[X]] E.MInf) →ₛₗ[laurentMap f.toRingHom] (B'[T;T⁻¹] ⊗[B'[X]] F.MInf)),
    (∀ (a : B[T;T⁻¹]) (m : E.M0),
      g0 (a ⊗ₜ[B[X]] m) = laurentMap f.toRingHom a ⊗ₜ[B'[X]] e0 (1 ⊗ₜ[B[X]] m)) ∧
    (∀ (a : B[T;T⁻¹]) (m : E.MInf),
      gInf (a ⊗ₜ[B[X]] m) = laurentMap f.toRingHom a ⊗ₜ[B'[X]] eInf (1 ⊗ₜ[B[X]] m)) ∧
    (∀ x : B[T;T⁻¹] ⊗[B[X]] E.M0, F.gluing (g0 x) = gInf (E.gluing x))

/-- `E : CohP1 k k` is isomorphic to the coherent sheaf `E_0 = O_{ℙ¹}(d - 1) ⊕ O_0` of rank 1,
degree `d`, and determinant `O_{ℙ¹}(d)` on `ℙ¹_k`. -/
def IsBaseSheaf (k : Type) [Field k] (d : ℤ) (E : CohP1 k k) : Prop :=
  ∃ (e0 : (k[X] × (k[X] ⧸ Ideal.span ({Polynomial.X} : Set k[X]))) ≃ₗ[k[X]] E.M0)
    (eInf : k[X] ≃ₗ[k[X]] E.MInf),
    E.gluing ((1 : k[T;T⁻¹]) ⊗ₜ[k[X]] e0 (1, 0)) =
      (LaurentPolynomial.T (d - 1) : k[T;T⁻¹]) ⊗ₜ[k[X]] eInf 1

/-- The fiber of `E : CohP1 k B` at the `k`-point `p : B →ₐ[k] k` is isomorphic to
`O_{ℙ¹}(d - 1) ⊕ O_0`. -/
def HasBaseFiber (k : Type) [Field k] (d : ℤ) {B : Type} [CommRing B] [Algebra k B]
    (p : B →ₐ[k] k) (E : CohP1 k B) : Prop :=
  ∃ E0 : CohP1 k k, IsBaseSheaf k d E0 ∧ CohP1.IsPullback p E E0

/-- `F : CohP1 k B` has a global locally free resolution
`0 → O_{ℙ¹_B}(d - 2) → O_{ℙ¹_B}(d - 1) ⊕ O_{ℙ¹_B}(d - 1) → F → 0` on `ℙ¹_B`, certifying that `F`
is a `B`-flat family of coherent sheaves of rank `1`, degree `d`, and determinant `O_{ℙ¹_B}(d)`. -/
def HasRankOneDetResolution (k : Type) [Field k] (d : ℤ) {B : Type} [CommRing B] [Algebra k B]
    (F : CohP1 k B) : Prop :=
  ∃ (i0 : B[X] →ₗ[B[X]] B[X] × B[X])
    (p0 : B[X] × B[X] →ₗ[B[X]] F.M0)
    (iInf : B[X] →ₗ[B[X]] B[X] × B[X])
    (pInf : B[X] × B[X] →ₗ[B[X]] F.MInf),
    Function.Injective i0 ∧
    Function.Surjective p0 ∧
    LinearMap.ker p0 = LinearMap.range i0 ∧
    Function.Injective iInf ∧
    Function.Surjective pInf ∧
    LinearMap.ker pInf = LinearMap.range iInf ∧
    laurentInv B (Polynomial.toLaurent (i0 1).1) * LaurentPolynomial.T (d - 1) =
      LaurentPolynomial.T (d - 2) * Polynomial.toLaurent (iInf 1).1 ∧
    laurentInv B (Polynomial.toLaurent (i0 1).2) * LaurentPolynomial.T (d - 1) =
      LaurentPolynomial.T (d - 2) * Polynomial.toLaurent (iInf 1).2 ∧
    F.gluing ((1 : B[T;T⁻¹]) ⊗ₜ[B[X]] p0 (1, 0)) =
      (LaurentPolynomial.T (d - 1) : B[T;T⁻¹]) ⊗ₜ[B[X]] pInf (1, 0) ∧
    F.gluing ((1 : B[T;T⁻¹]) ⊗ₜ[B[X]] p0 (0, 1)) =
      (LaurentPolynomial.T (d - 1) : B[T;T⁻¹]) ⊗ₜ[B[X]] pInf (0, 1)

/-- Does `Ext¹(O_0, O(d - 1)) ≅ 𝔸¹_k = Spec k[a]` form a smooth atlas for a neighborhood of
`O(d - 1) ⊕ O_0` in the stack `Coh_{1,d,O(d)}(ℙ¹_k)`? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (d : ℤ),
      ∃ (E : CohP1 k k[X]) (a₀ : k),
        HasBaseFiber k d (Polynomial.aeval a₀) E ∧
        ∀ (F : CohP1 k (DualNumber k)),
          HasRankOneDetResolution k d F →
          HasBaseFiber k d (TrivSqZeroExt.fstHom k k k) F →
          ∃ (c : k),
            CohP1.IsPullback
              (Polynomial.aeval (algebraMap k (DualNumber k) a₀ + c • DualNumber.eps))
              E F := by
  sorry

end OMA.S_mo_338027
