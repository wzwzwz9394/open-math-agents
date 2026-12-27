import OMAStatements.S_mo_338027

/-!
# Disproof of MathOverflow 338027

Disproves the claim that `Ext¹(O_x, L(-x)) ≅ 𝔸¹_k` forms a smooth atlas for a neighborhood of
`E_0 = L(-x) ⊕ O_x` in the stack `Coh_{1,d,L}(X)` of rank-1, degree-`d`, determinant-`L` coherent
sheaves on a curve `X`.

On `X = ℙ¹_ℂ` with `d = 0` and `L = O_{ℙ¹}`, we construct two explicit `D`-flat coherent sheaf
deformations of `E_0 = O(-1) ⊕ O_0` over `D = DualNumber ℂ`, each equipped with a global locally
free resolution `0 → O(-2) → O(-1) ⊕ O(-1) → F → 0`:
1. The extension deformation `extDef` (`M₀ = D[X]² / D[X](X, ε)`), where neither `X` nor
   `X - b ε` (`b ≠ 0`) annihilates any `D`-nontrivial section.
2. The moving-point deformation `moveDef` (`M₀ = D[X] × D[X]/(X - ε)`), where `X` annihilates no
   `D`-nontrivial section, while `X - ε` annihilates the `D`-nontrivial section `(0, 1)`.

For any `ℂ[a]`-flat family `E` on `ℙ¹_{ℂ[a]}` with fiber `E_0` at `a₀`, pulling back along
`a ↦ a₀ + 0 • ε` produces a `D`-nontrivial `X`-torsion section, ruling out `c = 0` for both
`extDef` and `moveDef`. Pulling back along `a ↦ a₀ + c ε` for any `c ≠ 0` is intertwined with
`c = 1` by the scaling automorphism `ε ↦ c • ε`, which preserves moving-point torsion — forcing
`extDef` and `moveDef` to agree on moving-point torsion, a contradiction.
-/

open scoped Polynomial LaurentPolynomial TensorProduct DualNumber

namespace MO338027Disproof

open OMA.S_mo_338027

/-! ### Section 1: Basic Laurent and Polynomial helpers -/

lemma laurentInv_T (B : Type) [CommRing B] (n : ℤ) :
    laurentInv B (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  exact AddMonoidAlgebra.mapDomainRingEquiv_single (R := B)
    { toEquiv := Equiv.neg ℤ, map_add' := neg_add } 1 n

lemma laurentInv_C (B : Type) [CommRing B] (b : B) :
    laurentInv B (LaurentPolynomial.C b) = LaurentPolynomial.C b := by
  change (AddMonoidAlgebra.mapDomainRingEquiv B
      { toEquiv := Equiv.neg ℤ, map_add' := neg_add })
      (AddMonoidAlgebra.single 0 b) = AddMonoidAlgebra.single 0 b
  rw [AddMonoidAlgebra.mapDomainRingEquiv_single]
  change AddMonoidAlgebra.single (-(0 : ℤ)) b = AddMonoidAlgebra.single 0 b
  rw [neg_zero]

lemma laurentInv_laurentInv (B : Type) [CommRing B] (g : B[T;T⁻¹]) :
    laurentInv B (laurentInv B g) = g := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, laurentInv_C, laurentInv_T, map_mul, laurentInv_C, laurentInv_T, neg_neg]

lemma laurentMap_T {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') (n : ℤ) :
    laurentMap f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

lemma laurentMap_C {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') (b : B) :
    laurentMap f (LaurentPolynomial.C b) = LaurentPolynomial.C (f b) := by
  change AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.single 0 b) =
    AddMonoidAlgebra.single 0 (f b)
  rw [AddMonoidAlgebra.mapRingHom_single]

lemma laurentMap_toLaurent {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') (p : B[X]) :
    laurentMap f (Polynomial.toLaurent p) = Polynomial.toLaurent (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      laurentMap_C, laurentMap_T]

lemma laurentMap_laurentInv {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B')
    (g : B[T;T⁻¹]) :
    laurentMap f (laurentInv B g) = laurentInv B' (laurentMap f g) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, laurentInv_C, laurentInv_T, map_mul, laurentMap_C, laurentMap_T,
      map_mul, laurentMap_C, laurentMap_T, map_mul, laurentInv_C, laurentInv_T]

lemma mul_X_eq_zero_iff {B : Type} [CommRing B] (p : B[X]) :
    p * Polynomial.X = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext n
    have hn := congr_arg (fun q : B[X] => q.coeff (n + 1)) h
    simpa [Polynomial.coeff_mul_X] using hn
  · intro h
    rw [h, zero_mul]

lemma X_mul_eq_zero_iff {B : Type} [CommRing B] (p : B[X]) :
    Polynomial.X * p = 0 ↔ p = 0 := by
  rw [mul_comm, mul_X_eq_zero_iff]

lemma divX_mul_X {B : Type} [CommRing B] (p : B[X]) :
    (p * Polynomial.X).divX = p := by
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_mul_X]

lemma divX_X_mul {B : Type} [CommRing B] (p : B[X]) :
    (Polynomial.X * p).divX = p := by
  rw [mul_comm, divX_mul_X]

lemma divX_sub {B : Type} [CommRing B] (p q : B[X]) :
    (p - q).divX = p.divX - q.divX := by
  ext n
  simp [Polynomial.coeff_divX]

/-- Ring equivalence on `B[X]` induced by a ring equivalence `B ≃+* B`. -/
noncomputable def polyRingEquiv {B : Type} [CommRing B] (σ : B ≃+* B) : B[X] ≃+* B[X] :=
  RingEquiv.ofRingHom
    (Polynomial.mapRingHom σ.toRingHom)
    (Polynomial.mapRingHom σ.symm.toRingHom)
    (by
      rw [Polynomial.mapRingHom_comp]
      have h : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id B := σ.comp_symm
      rw [h, Polynomial.mapRingHom_id])
    (by
      rw [Polynomial.mapRingHom_comp]
      have h : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id B := σ.symm_comp
      rw [h, Polynomial.mapRingHom_id])

/-- Semilinear overlap map induced by a base-change equivalence `e` on a chart. -/
noncomputable def overlapMap {k B B' : Type} [Field k] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    {M N : Type} [AddCommGroup M] [Module B[X] M] [AddCommGroup N] [Module B'[X] N]
    (e : letI : Algebra B[X] B'[X] := (Polynomial.mapRingHom f.toRingHom).toAlgebra
         (B'[X] ⊗[B[X]] M) ≃ₗ[B'[X]] N) :
    (B[T;T⁻¹] ⊗[B[X]] M) →ₛₗ[laurentMap f.toRingHom] (B'[T;T⁻¹] ⊗[B'[X]] N) := by
  letI : Algebra B[X] B'[X] := (Polynomial.mapRingHom f.toRingHom).toAlgebra
  let fX : B[X] →+* B'[X] := Polynomial.mapRingHom f.toRingHom
  let fT : B[T;T⁻¹] →+* B'[T;T⁻¹] := laurentMap f.toRingHom
  let lT : B[T;T⁻¹] →ₛₗ[fX] B'[T;T⁻¹] :=
    { toFun := fT
      map_add' := map_add fT
      map_smul' := fun p g => by
        change fT (Polynomial.toLaurent p * g) = Polynomial.toLaurent (p.map f.toRingHom) * fT g
        rw [map_mul, laurentMap_toLaurent] }
  let ι : M →ₛₗ[fX] N :=
    { toFun := fun m => e ((1 : B'[X]) ⊗ₜ[B[X]] m)
      map_add' := fun m₁ m₂ => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun p m => by
        change e ((1 : B'[X]) ⊗ₜ[B[X]] (p • m)) = fX p • e ((1 : B'[X]) ⊗ₜ[B[X]] m)
        rw [← TensorProduct.smul_tmul, ← e.map_smul]
        congr 1 }
  let φ := TensorProduct.map lT ι
  exact
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a m =>
          change φ ((r * a) ⊗ₜ[B[X]] m) = fT r • φ (a ⊗ₜ[B[X]] m)
          simp [φ, lT, ι, map_mul, TensorProduct.smul_tmul']
        | add x y hx hy => simp [smul_add, map_add, hx, hy] }

lemma overlapMap_tmul {k B B' : Type} [Field k] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    {M N : Type} [AddCommGroup M] [Module B[X] M] [AddCommGroup N] [Module B'[X] N]
    (e : letI : Algebra B[X] B'[X] := (Polynomial.mapRingHom f.toRingHom).toAlgebra
         (B'[X] ⊗[B[X]] M) ≃ₗ[B'[X]] N)
    (a : B[T;T⁻¹]) (m : M) :
    overlapMap f e (a ⊗ₜ[B[X]] m) =
      laurentMap f.toRingHom a ⊗ₜ[B'[X]]
        (letI : Algebra B[X] B'[X] := (Polynomial.mapRingHom f.toRingHom).toAlgebra
         e (1 ⊗ₜ[B[X]] m)) := rfl

/-- Semilinear twist `g ↦ laurentInv B g * T m` on `B[T;T⁻¹]`. -/
noncomputable def twistSelf (B : Type) [CommRing B] (m : ℤ) :
    B[T;T⁻¹] ≃ₛₗ[(laurentInv B : B[T;T⁻¹] →+* B[T;T⁻¹])] B[T;T⁻¹] where
  toFun g := laurentInv B g * LaurentPolynomial.T m
  invFun h := laurentInv B (h * LaurentPolynomial.T (-m))
  left_inv g := by
    dsimp only
    rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one,
      laurentInv_laurentInv]
  right_inv h := by
    dsimp only
    rw [laurentInv_laurentInv, mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, mul_one]
  map_add' g₁ g₂ := by rw [map_add, add_mul]
  map_smul' r g := by
    change laurentInv B (r * g) * LaurentPolynomial.T m =
      laurentInv B r * (laurentInv B g * LaurentPolynomial.T m)
    rw [map_mul, mul_assoc]

/-- Canonical `B[T;T⁻¹]`-linear equivalence `B[T;T⁻¹] ≃ₗ[B[T;T⁻¹]] (B[T;T⁻¹] ⊗[B[X]] B[X])`. -/
noncomputable def ridLaurent (B : Type) [CommRing B] :
    B[T;T⁻¹] ≃ₗ[B[T;T⁻¹]] (B[T;T⁻¹] ⊗[B[X]] B[X]) :=
  { toFun := fun h => h ⊗ₜ[B[X]] (1 : B[X])
    invFun := fun x => TensorProduct.rid B[X] B[T;T⁻¹] x
    left_inv := fun h => by
      dsimp only
      rw [TensorProduct.rid_tmul, one_smul]
    right_inv := fun x => by
      dsimp only
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul h u =>
        rw [TensorProduct.rid_tmul, TensorProduct.smul_tmul]
        simp
      | add x y hx hy =>
        rw [map_add, TensorProduct.add_tmul, hx, hy]
    map_add' := fun h₁ h₂ => TensorProduct.add_tmul h₁ h₂ 1
    map_smul' := fun r h => by
      change (r * h) ⊗ₜ[B[X]] (1 : B[X]) = r • (h ⊗ₜ[B[X]] (1 : B[X]))
      rw [TensorProduct.smul_tmul']
      rfl }

/-- Twist gluing `B[T;T⁻¹] ≃ₛₗ[laurentInv B] (B[T;T⁻¹] ⊗[B[X]] B[X])`. -/
noncomputable def twistGluing (B : Type) [CommRing B] (m : ℤ) :
    B[T;T⁻¹] ≃ₛₗ[(laurentInv B : B[T;T⁻¹] →+* B[T;T⁻¹])] (B[T;T⁻¹] ⊗[B[X]] B[X]) :=
  (twistSelf B m).trans (ridLaurent B)

/-! ### Section 2: The base sheaf `baseSheaf k = O(-1) ⊕ O_0` over any field `k` -/

section BaseSheaf
variable (k : Type) [Field k]

noncomputable abbrev I0 : Ideal k[X] := Ideal.span ({Polynomial.X} : Set k[X])
abbrev BaseM0 : Type := k[X] × (k[X] ⧸ I0 k)

noncomputable def baseOverlapEquiv :
    (k[T;T⁻¹] ⊗[k[X]] BaseM0 k) ≃ₗ[k[T;T⁻¹]] k[T;T⁻¹] := by
  let fwd : (k[T;T⁻¹] ⊗[k[X]] BaseM0 k) →ₗ[k[X]] k[T;T⁻¹] :=
    TensorProduct.lift <| LinearMap.mk₂ k[X]
      (fun (g : k[T;T⁻¹]) (m : BaseM0 k) => g * Polynomial.toLaurent m.1)
      (fun g₁ g₂ m => by rw [add_mul])
      (fun p g m => by
        change (Polynomial.toLaurent p * g) * Polynomial.toLaurent m.1 =
          Polynomial.toLaurent p * (g * Polynomial.toLaurent m.1)
        ring)
      (fun g m₁ m₂ => by simp [map_add, mul_add])
      (fun p g m => by
        change g * Polynomial.toLaurent (p * m.1) =
          Polynomial.toLaurent p * (g * Polynomial.toLaurent m.1)
        rw [map_mul]
        ring)
  refine
    { toFun := fwd
      invFun := fun g => g ⊗ₜ[k[X]] ((1 : k[X]), (0 : k[X] ⧸ I0 k))
      left_inv := fun x => by
        dsimp only
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g m =>
          rcases m with ⟨u, q⟩
          change (g * Polynomial.toLaurent u) ⊗ₜ[k[X]] ((1 : k[X]), (0 : k[X] ⧸ I0 k)) =
            g ⊗ₜ[k[X]] (u, q)
          have hq : g ⊗ₜ[k[X]] ((0 : k[X]), q) = 0 := by
            have hX : (Polynomial.X : k[X]) • ((0 : k[X]), q) = 0 := by
              refine Prod.ext (by simp) ?_
              induction q using Submodule.Quotient.induction_on with
              | H p =>
                change Ideal.Quotient.mk (I0 k) (Polynomial.X * p) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem]
                exact Ideal.mul_mem_right p (I0 k) (Ideal.subset_span (Set.mem_singleton _))
            have hT : g = Polynomial.toLaurent (Polynomial.X : k[X]) *
                (g * LaurentPolynomial.T (-1)) := by
              rw [Polynomial.toLaurent_X]
              calc
                g = g * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
                      rw [← LaurentPolynomial.T_add, add_neg_cancel,
                        LaurentPolynomial.T_zero, mul_one]
                _ = LaurentPolynomial.T 1 * (g * LaurentPolynomial.T (-1)) := by ring
            calc
              g ⊗ₜ[k[X]] ((0 : k[X]), q)
                  = ((Polynomial.X : k[X]) • (g * LaurentPolynomial.T (-1))) ⊗ₜ[k[X]]
                      ((0 : k[X]), q) := by
                    congr 1
              _ = (g * LaurentPolynomial.T (-1)) ⊗ₜ[k[X]]
                    ((Polynomial.X : k[X]) • ((0 : k[X]), q)) := TensorProduct.smul_tmul _ _ _
              _ = 0 := by rw [hX, TensorProduct.tmul_zero]
          have hsplit : ((u, q) : BaseM0 k) = u • ((1 : k[X]), (0 : k[X] ⧸ I0 k)) + (0, q) := by
            ext <;> simp
          rw [hsplit, TensorProduct.tmul_add, hq, add_zero, ← TensorProduct.smul_tmul]
          congr 1
          change g * Polynomial.toLaurent u = Polynomial.toLaurent u * g
          ring
        | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
      right_inv := fun g => by
        change g * Polynomial.toLaurent (1 : k[X]) = g
        simp
      map_add' := map_add fwd
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g m =>
          change (r * g) * Polynomial.toLaurent m.1 = r * (g * Polynomial.toLaurent m.1)
          ring
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy]
          change r * fwd x + r * fwd y = r * (fwd x + fwd y)
          ring }

noncomputable abbrev baseSheaf : CohP1 k k where
  M0 := BaseM0 k
  MInf := k[X]
  add0 := inferInstance
  mod0 := inferInstance
  addInf := inferInstance
  modInf := inferInstance
  fin0 := inferInstance
  finInf := inferInstance
  modB0 := inferInstance
  modBInf := inferInstance
  scalar0 := inferInstance
  scalarInf := inferInstance
  flat0 := inferInstance
  flatInf := inferInstance
  gluing := (baseOverlapEquiv k).trans (twistGluing k (-1))

lemma baseSheaf_gluing_tmul (g : k[T;T⁻¹]) (u : k[X]) (q : k[X] ⧸ I0 k) :
    (baseSheaf k).gluing (g ⊗ₜ[k[X]] (u, q)) =
      (laurentInv k (g * Polynomial.toLaurent u) * LaurentPolynomial.T (-1)) ⊗ₜ[k[X]]
        (1 : k[X]) := rfl

lemma isBaseSheaf_baseSheaf : IsBaseSheaf k 0 (baseSheaf k) := by
  refine ⟨LinearEquiv.refl k[X] (BaseM0 k), LinearEquiv.refl k[X] k[X], ?_⟩
  change (baseSheaf k).gluing ((1 : k[T;T⁻¹]) ⊗ₜ[k[X]] ((1 : k[X]), (0 : k[X] ⧸ I0 k))) =
    (LaurentPolynomial.T (0 - 1) : k[T;T⁻¹]) ⊗ₜ[k[X]] (1 : k[X])
  rw [baseSheaf_gluing_tmul]
  simp

end BaseSheaf

/-! ### Section 3–5: Abstract dual-number `B ≃ₐ[k] DualNumber k` disproof -/

section AbstractDual

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] (eD : B ≃ₐ[k] DualNumber k)

noncomputable abbrev epsB : B := eD.symm (ε : DualNumber k)
noncomputable abbrev fstB : B →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp eD.toAlgHom
noncomputable abbrev inlB : k →ₐ[k] B := Algebra.ofId k B
noncomputable abbrev fstBX : B[X] →+* k[X] := Polynomial.mapRingHom (fstB eD).toRingHom
noncomputable abbrev inlBX : k[X] →+* B[X] :=
  Polynomial.mapRingHom (inlB (k := k) (B := B)).toRingHom

lemma epsB_mul_epsB : epsB eD * epsB eD = 0 := by
  apply eD.injective
  simp [epsB]

lemma fstB_epsB : fstB eD (epsB eD) = 0 := by
  simp [fstB, epsB]

lemma fstB_inlB (x : k) : fstB eD (inlB x) = x := by
  change (eD (algebraMap k B x)).fst = x
  rw [eD.commutes]
  rfl

lemma fstBX_C_epsB : fstBX eD (Polynomial.C (epsB eD)) = 0 := by
  change (Polynomial.C (epsB eD)).map (fstB eD).toRingHom = 0
  rw [Polynomial.map_C]
  change Polynomial.C (fstB eD (epsB eD)) = 0
  rw [fstB_epsB, map_zero]

lemma fstBX_X : fstBX eD (Polynomial.X : B[X]) = Polynomial.X := by
  change (Polynomial.X : B[X]).map (fstB eD).toRingHom = Polynomial.X
  rw [Polynomial.map_X]

lemma inlBX_X : inlBX (k := k) (B := B) (Polynomial.X : k[X]) = Polynomial.X := by
  change (Polynomial.X : k[X]).map (inlB (k := k) (B := B)).toRingHom = Polynomial.X
  rw [Polynomial.map_X]

lemma epsB_mul_of_fst_zero {b : B} (hb : fstB eD b = 0) : epsB eD * b = 0 := by
  apply eD.injective
  rw [map_mul, map_zero, show eD (epsB eD) = (ε : DualNumber k) from eD.apply_symm_apply _]
  ext
  · simp
  · simpa [fstB] using hb

lemma epsB_ne_zero : epsB eD ≠ 0 := by
  intro h
  have h1 : (ε : DualNumber k) = 0 := by
    have := congr_arg eD h
    simpa [epsB] using this
  have h2 : ((ε : DualNumber k)).snd = (0 : k) := congr_arg TrivSqZeroExt.snd h1
  simp at h2

/-- Base change of `B[X]` along `fstB eD : B →ₐ[k] k` is canonically `k[X]`. -/
noncomputable def fstBaseChangeBX :
    letI : Algebra B[X] k[X] := (fstBX eD).toAlgebra
    (k[X] ⊗[B[X]] B[X]) ≃ₗ[k[X]] k[X] := by
  letI : Algebra B[X] k[X] := (fstBX eD).toAlgebra
  let fwd : (k[X] ⊗[B[X]] B[X]) →ₗ[B[X]] k[X] :=
    TensorProduct.lift <| LinearMap.mk₂ B[X]
      (fun (q : k[X]) (u : B[X]) => q * fstBX eD u)
      (fun q₁ q₂ u => by ring)
      (fun p q u => by
        change (fstBX eD p * q) * fstBX eD u = fstBX eD p * (q * fstBX eD u)
        ring)
      (fun q u₁ u₂ => by rw [map_add, mul_add])
      (fun p q u => by
        change q * fstBX eD (p * u) = fstBX eD p * (q * fstBX eD u)
        rw [map_mul]
        ring)
  refine
    { toFun := fwd
      invFun := fun q => q ⊗ₜ[B[X]] (1 : B[X])
      left_inv := fun x => by
        dsimp only
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q u =>
          change (q * fstBX eD u) ⊗ₜ[B[X]] (1 : B[X]) = q ⊗ₜ[B[X]] u
          rw [show q ⊗ₜ[B[X]] u = q ⊗ₜ[B[X]] (u • (1 : B[X])) by simp, ← TensorProduct.smul_tmul]
          congr 1
          change q * fstBX eD u = fstBX eD u * q
          ring
        | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
      right_inv := fun q => by
        change q * fstBX eD 1 = q
        simp
      map_add' := map_add fwd
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q u =>
          change (s * q) * fstBX eD u = s * (q * fstBX eD u)
          ring
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy]
          change s * fwd x + s * fwd y = s * (fwd x + fwd y)
          ring }

/-! #### Section 3: Moving-point deformation `moveDef eD = O(-1) ⊕ O_ε` over `B` -/

noncomputable abbrev IMove : Ideal B[X] :=
  Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X])

abbrev MoveM0 : Type := B[X] × (B[X] ⧸ IMove eD)

noncomputable def evalEpsEquiv : (B[X] ⧸ IMove eD) ≃ₗ[B] B := by
  let ev : B[X] →ₗ[B] B := (Polynomial.aeval (epsB eD)).toLinearMap
  have hker : (IMove eD).restrictScalars B ≤ LinearMap.ker ev := by
    intro p hp
    have hp' : p ∈ Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X]) := hp
    rw [Ideal.mem_span_singleton] at hp'
    rcases hp' with ⟨q, rfl⟩
    change Polynomial.eval (epsB eD) ((Polynomial.X - Polynomial.C (epsB eD)) * q) = 0
    simp
  let fwd : (B[X] ⧸ IMove eD) →ₗ[B] B := Submodule.liftQ ((IMove eD).restrictScalars B) ev hker
  refine
    { toFun := fwd
      invFun := fun b => Ideal.Quotient.mk (IMove eD) (Polynomial.C b)
      left_inv := fun q => by
        dsimp only
        induction q using Submodule.Quotient.induction_on with
        | H p =>
          change Ideal.Quotient.mk (IMove eD) (Polynomial.C (Polynomial.eval (epsB eD) p)) =
            Ideal.Quotient.mk (IMove eD) p
          symm
          rw [Ideal.Quotient.eq]
          change p - Polynomial.C (Polynomial.eval (epsB eD) p) ∈
            Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X])
          rw [Ideal.mem_span_singleton]
          exact Polynomial.X_sub_C_dvd_sub_C_eval
      right_inv := fun b => by
        change Polynomial.eval (epsB eD) (Polynomial.C b) = b
        simp
      map_add' := map_add fwd
      map_smul' := map_smul fwd }

lemma flat_moveM0 : Module.Flat B (MoveM0 eD) := by
  have eqv : MoveM0 eD ≃ₗ[B] B[X] × B := (LinearEquiv.refl B B[X]).prodCongr (evalEpsEquiv eD)
  exact Module.Flat.of_linearEquiv eqv

lemma laurent_X_sub_eps_inv :
    ((LaurentPolynomial.T (-1) + LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-2)) :
      B[T;T⁻¹]) * Polynomial.toLaurent (Polynomial.X - Polynomial.C (epsB eD)) = 1 := by
  rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
  calc
    (LaurentPolynomial.T (-1) + LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-2)) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.C (epsB eD))
        = LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 -
          LaurentPolynomial.T (-1) * LaurentPolynomial.C (epsB eD) +
          LaurentPolynomial.C (epsB eD) * (LaurentPolynomial.T (-2) * LaurentPolynomial.T 1) -
          (LaurentPolynomial.C (epsB eD) * LaurentPolynomial.C (epsB eD)) *
            LaurentPolynomial.T (-2) := by ring
    _ = 1 - LaurentPolynomial.T (-1) * LaurentPolynomial.C (epsB eD) +
          LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) -
          LaurentPolynomial.C (epsB eD * epsB eD) * LaurentPolynomial.T (-2) := by
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← map_mul]
            norm_num
    _ = 1 := by
      rw [epsB_mul_epsB eD, map_zero, zero_mul, sub_zero]
      ring

noncomputable def moveOverlapEquiv :
    (B[T;T⁻¹] ⊗[B[X]] MoveM0 eD) ≃ₗ[B[T;T⁻¹]] B[T;T⁻¹] := by
  let fwd : (B[T;T⁻¹] ⊗[B[X]] MoveM0 eD) →ₗ[B[X]] B[T;T⁻¹] :=
    TensorProduct.lift <| LinearMap.mk₂ B[X]
      (fun (g : B[T;T⁻¹]) (m : MoveM0 eD) => g * Polynomial.toLaurent m.1)
      (fun g₁ g₂ m => by rw [add_mul])
      (fun p g m => by
        change (Polynomial.toLaurent p * g) * Polynomial.toLaurent m.1 =
          Polynomial.toLaurent p * (g * Polynomial.toLaurent m.1)
        ring)
      (fun g m₁ m₂ => by simp [map_add, mul_add])
      (fun p g m => by
        change g * Polynomial.toLaurent (p * m.1) =
          Polynomial.toLaurent p * (g * Polynomial.toLaurent m.1)
        rw [map_mul]
        ring)
  refine
    { toFun := fwd
      invFun := fun g => g ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD))
      left_inv := fun x => by
        dsimp only
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g m =>
          rcases m with ⟨u, q⟩
          change (g * Polynomial.toLaurent u) ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) =
            g ⊗ₜ[B[X]] (u, q)
          have hq : g ⊗ₜ[B[X]] ((0 : B[X]), q) = 0 := by
            have hkill : (Polynomial.X - Polynomial.C (epsB eD)) • ((0 : B[X]), q) = 0 := by
              refine Prod.ext (by simp) ?_
              induction q using Submodule.Quotient.induction_on with
              | H p =>
                change Ideal.Quotient.mk (IMove eD)
                  ((Polynomial.X - Polynomial.C (epsB eD)) * p) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem]
                exact Ideal.mul_mem_right p (IMove eD) (Ideal.subset_span (Set.mem_singleton _))
            let inv : B[T;T⁻¹] :=
              LaurentPolynomial.T (-1) +
                LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-2)
            calc
              g ⊗ₜ[B[X]] ((0 : B[X]), q)
                  = ((Polynomial.X - Polynomial.C (epsB eD)) • (g * inv)) ⊗ₜ[B[X]]
                      ((0 : B[X]), q) := by
                    congr 1
                    change g = Polynomial.toLaurent (Polynomial.X - Polynomial.C (epsB eD)) *
                      (g * inv)
                    rw [show Polynomial.toLaurent (Polynomial.X - Polynomial.C (epsB eD)) *
                        (g * inv) = g * (inv * Polynomial.toLaurent
                          (Polynomial.X - Polynomial.C (epsB eD))) by ring,
                      laurent_X_sub_eps_inv eD, mul_one]
              _ = (g * inv) ⊗ₜ[B[X]]
                    ((Polynomial.X - Polynomial.C (epsB eD)) • ((0 : B[X]), q)) :=
                    TensorProduct.smul_tmul _ _ _
              _ = 0 := by rw [hkill, TensorProduct.tmul_zero]
          have hsplit : ((u, q) : MoveM0 eD) =
              u • ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) + (0, q) := by
            ext <;> simp
          rw [hsplit, TensorProduct.tmul_add, hq, add_zero, ← TensorProduct.smul_tmul]
          congr 1
          change g * Polynomial.toLaurent u = Polynomial.toLaurent u * g
          ring
        | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
      right_inv := fun g => by
        change g * Polynomial.toLaurent (1 : B[X]) = g
        simp
      map_add' := map_add fwd
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g m =>
          change (r * g) * Polynomial.toLaurent m.1 = r * (g * Polynomial.toLaurent m.1)
          ring
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy]
          change r * fwd x + r * fwd y = r * (fwd x + fwd y)
          ring }

noncomputable abbrev moveDef : CohP1 k B where
  M0 := MoveM0 eD
  MInf := B[X]
  add0 := inferInstance
  mod0 := inferInstance
  addInf := inferInstance
  modInf := inferInstance
  fin0 := inferInstance
  finInf := inferInstance
  modB0 := inferInstance
  modBInf := inferInstance
  scalar0 := inferInstance
  scalarInf := inferInstance
  flat0 := flat_moveM0 eD
  flatInf := inferInstance
  gluing := (moveOverlapEquiv eD).trans (twistGluing B (-1))

lemma moveDef_gluing_tmul (g : B[T;T⁻¹]) (u : B[X]) (q : B[X] ⧸ IMove eD) :
    (moveDef eD).gluing (g ⊗ₜ[B[X]] (u, q)) =
      (laurentInv B (g * Polynomial.toLaurent u) * LaurentPolynomial.T (-1)) ⊗ₜ[B[X]]
        (1 : B[X]) := rfl

lemma moveDef_resolution : HasRankOneDetResolution k 0 (moveDef eD) := by
  let i0 : B[X] →ₗ[B[X]] B[X] × B[X] :=
    { toFun := fun p => (p * (Polynomial.X - Polynomial.C (epsB eD)), 0)
      map_add' := fun p q => by ext <;> simp [add_mul]
      map_smul' := fun r p => by ext <;> simp [mul_assoc] }
  let p0 : B[X] × B[X] →ₗ[B[X]] MoveM0 eD :=
    { toFun := fun x => (x.2, Ideal.Quotient.mk (IMove eD) x.1)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by
        refine Prod.ext rfl ?_
        change Ideal.Quotient.mk (IMove eD) (r * x.1) = r • Ideal.Quotient.mk (IMove eD) x.1
        exact (Submodule.Quotient.mk_smul (IMove eD) r x.1).symm }
  let uInf : B[X] := 1 - Polynomial.C (epsB eD) * Polynomial.X
  let uInfInv : B[X] := 1 + Polynomial.C (epsB eD) * Polynomial.X
  have huInf : uInf * uInfInv = 1 := by
    calc
      (1 - Polynomial.C (epsB eD) * Polynomial.X) *
          (1 + Polynomial.C (epsB eD) * Polynomial.X)
          = 1 - (Polynomial.C (epsB eD) * Polynomial.C (epsB eD)) *
              (Polynomial.X * Polynomial.X) := by ring
      _ = 1 - Polynomial.C (epsB eD * epsB eD) * (Polynomial.X * Polynomial.X) := by
            rw [← map_mul]
      _ = 1 := by simp [epsB_mul_epsB eD]
  let iInf : B[X] →ₗ[B[X]] B[X] × B[X] :=
    { toFun := fun p => (p * uInf, 0)
      map_add' := fun p q => by ext <;> simp [add_mul]
      map_smul' := fun r p => by ext <;> simp [mul_assoc] }
  let pInf : B[X] × B[X] →ₗ[B[X]] B[X] := LinearMap.snd B[X] B[X] B[X]
  refine ⟨i0, p0, iInf, pInf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ h
    have h1 : (p₁ - p₂) * (Polynomial.X - Polynomial.C (epsB eD)) = 0 := by
      have := congr_arg Prod.fst h
      simpa [i0, sub_mul] using sub_eq_zero.mpr this
    have hsub : p₁ - p₂ = 0 := by
      have hL : Polynomial.toLaurent (p₁ - p₂) = 0 := by
        have h0 : Polynomial.toLaurent
            ((p₁ - p₂) * (Polynomial.X - Polynomial.C (epsB eD))) = 0 := by
          rw [h1, map_zero]
        rw [map_mul] at h0
        calc
          Polynomial.toLaurent (p₁ - p₂)
              = Polynomial.toLaurent (p₁ - p₂) *
                  ((LaurentPolynomial.T (-1) +
                    LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-2)) *
                    Polynomial.toLaurent (Polynomial.X - Polynomial.C (epsB eD))) := by
                      rw [laurent_X_sub_eps_inv eD, mul_one]
          _ = (Polynomial.toLaurent (p₁ - p₂) *
                  Polynomial.toLaurent (Polynomial.X - Polynomial.C (epsB eD))) *
                  (LaurentPolynomial.T (-1) +
                    LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-2)) := by ring
          _ = 0 := by rw [h0, zero_mul]
      exact Polynomial.toLaurent_injective hL
    exact sub_eq_zero.mp hsub
  · rintro ⟨v, q⟩
    induction q using Submodule.Quotient.induction_on with
    | H u => exact ⟨(u, v), rfl⟩
  · ext ⟨u, v⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, p0, i0, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨hv, hu⟩
      have hu' : u ∈ Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X]) := hu
      rw [Ideal.mem_span_singleton] at hu'
      rcases hu' with ⟨q, hq⟩
      exact ⟨q, Prod.ext (by rw [hq, mul_comm]) hv.symm⟩
    · rintro ⟨q, h⟩
      have h1 : q * (Polynomial.X - Polynomial.C (epsB eD)) = u := congr_arg Prod.fst h
      have h2 : (0 : B[X]) = v := congr_arg Prod.snd h
      refine ⟨h2.symm, ?_⟩
      change u ∈ Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X])
      rw [Ideal.mem_span_singleton]
      exact ⟨q, by rw [← h1, mul_comm]⟩
  · intro p₁ p₂ h
    have h1 : p₁ * uInf = p₂ * uInf := congr_arg Prod.fst h
    calc
      p₁ = p₁ * (uInf * uInfInv) := by rw [huInf, mul_one]
      _ = (p₁ * uInf) * uInfInv := by rw [mul_assoc]
      _ = (p₂ * uInf) * uInfInv := by rw [h1]
      _ = p₂ * (uInf * uInfInv) := by rw [mul_assoc]
      _ = p₂ := by rw [huInf, mul_one]
  · intro v
    exact ⟨(0, v), rfl⟩
  · ext ⟨u, v⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, pInf, iInf, LinearMap.snd_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hv
      refine ⟨u * uInfInv, Prod.ext ?_ hv.symm⟩
      calc
        u * uInfInv * uInf = u * (uInf * uInfInv) := by ring
        _ = u := by rw [huInf, mul_one]
    · rintro ⟨q, h⟩
      exact (congr_arg Prod.snd h).symm
  · change laurentInv B (Polynomial.toLaurent (1 * (Polynomial.X - Polynomial.C (epsB eD)))) *
        LaurentPolynomial.T (0 - 1) =
      LaurentPolynomial.T (0 - 2) * Polynomial.toLaurent (1 * uInf)
    simp only [one_mul, zero_sub, uInf, map_sub, map_mul, map_one, Polynomial.toLaurent_X,
      Polynomial.toLaurent_C, laurentInv_T, laurentInv_C]
    rw [sub_mul, mul_sub, mul_one, ← LaurentPolynomial.T_add]
    have h1 : (-1 : ℤ) + -1 = -2 := by norm_num
    have h2 : (-2 : ℤ) + 1 = -1 := by norm_num
    rw [h1, show LaurentPolynomial.T (-2) * (LaurentPolynomial.C (epsB eD) *
        LaurentPolynomial.T 1) =
        LaurentPolynomial.C (epsB eD) * (LaurentPolynomial.T (-2) * LaurentPolynomial.T 1) by ring,
      ← LaurentPolynomial.T_add, h2]
  · change laurentInv B (Polynomial.toLaurent (0 : B[X])) * LaurentPolynomial.T (0 - 1) =
      LaurentPolynomial.T (0 - 2) * Polynomial.toLaurent (0 : B[X])
    simp
  · change (moveDef eD).gluing
        ((1 : B[T;T⁻¹]) ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1)) =
      (LaurentPolynomial.T (0 - 1) : B[T;T⁻¹]) ⊗ₜ[B[X]] (0 : B[X])
    rw [moveDef_gluing_tmul]
    simp
  · change (moveDef eD).gluing
        ((1 : B[T;T⁻¹]) ⊗ₜ[B[X]] ((1 : B[X]), Ideal.Quotient.mk (IMove eD) 0)) =
      (LaurentPolynomial.T (0 - 1) : B[T;T⁻¹]) ⊗ₜ[B[X]] (1 : B[X])
    rw [moveDef_gluing_tmul]
    simp

lemma moveDef_baseFiber : HasBaseFiber k 0 (fstB eD) (moveDef eD) := by
  refine ⟨baseSheaf k, isBaseSheaf_baseSheaf k, ?_⟩
  let _ : Algebra B[X] k[X] := (fstBX eD).toAlgebra
  have hmk : ∀ v ∈ IMove eD, Ideal.Quotient.mk (I0 k) (fstBX eD v) = 0 := by
    intro v hv
    have hv' : v ∈ Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X]) := hv
    rw [Ideal.mem_span_singleton] at hv'
    rcases hv' with ⟨w, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, fstBX_X, fstBX_C_epsB, sub_zero]
    exact Ideal.mul_mem_right _ (I0 k) (Ideal.subset_span (Set.mem_singleton _))
  let quotMap : (B[X] ⧸ IMove eD) →ₛₗ[fstBX eD] (k[X] ⧸ I0 k) :=
    let _ : Module B[X] (k[X] ⧸ I0 k) := Module.compHom (k[X] ⧸ I0 k) (fstBX eD)
    let rawQ : B[X] →ₗ[B[X]] (k[X] ⧸ I0 k) :=
      { toFun := fun v => Ideal.Quotient.mk (I0 k) (fstBX eD v)
        map_add' := fun v₁ v₂ => by simp [map_add]
        map_smul' := fun p v => by
          change Ideal.Quotient.mk (I0 k) (fstBX eD (p * v)) =
            fstBX eD p • Ideal.Quotient.mk (I0 k) (fstBX eD v)
          rw [map_mul]
          exact (Submodule.Quotient.mk_smul (I0 k) (fstBX eD p) (fstBX eD v)).symm }
    let lift := Submodule.liftQ (IMove eD) rawQ hmk
    { toFun := lift
      map_add' := map_add lift
      map_smul' := fun p q => lift.map_smul p q }
  let fwd0 : (k[X] ⊗[B[X]] MoveM0 eD) →ₗ[B[X]] BaseM0 k :=
    TensorProduct.lift <| LinearMap.mk₂ B[X]
      (fun (q : k[X]) (m : MoveM0 eD) => (q * fstBX eD m.1, q • quotMap m.2))
      (fun q₁ q₂ m => by
        refine Prod.ext ?_ (add_smul q₁ q₂ (quotMap m.2))
        change (q₁ + q₂) * fstBX eD m.1 = q₁ * fstBX eD m.1 + q₂ * fstBX eD m.1
        ring)
      (fun p q m => by
        refine Prod.ext ?_ ?_
        · change (fstBX eD p * q) * fstBX eD m.1 = fstBX eD p * (q * fstBX eD m.1)
          ring
        · change (fstBX eD p * q) • quotMap m.2 = fstBX eD p • (q • quotMap m.2)
          rw [mul_smul])
      (fun q m₁ m₂ => by
        refine Prod.ext (by simp [map_add, mul_add]) ?_
        change q • quotMap (m₁.2 + m₂.2) = q • quotMap m₁.2 + q • quotMap m₂.2
        rw [map_add, smul_add])
      (fun p q m => by
        refine Prod.ext ?_ ?_
        · change q * fstBX eD (p * m.1) = fstBX eD p * (q * fstBX eD m.1)
          rw [map_mul]
          ring
        · change q • quotMap (p • m.2) = fstBX eD p • (q • quotMap m.2)
          rw [quotMap.map_smulₛₗ, smul_comm])
  let inv0Quot : (k[X] ⧸ I0 k) →ₗ[k[X]] (k[X] ⊗[B[X]] MoveM0 eD) :=
    Submodule.liftQ (I0 k)
      { toFun := fun v => v ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1)
        map_add' := fun v₁ v₂ => TensorProduct.add_tmul v₁ v₂ _
        map_smul' := fun s v => by
          change (s * v) ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) =
            s • (v ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1))
          rw [TensorProduct.smul_tmul']
          rfl }
      (by
        intro v hv
        have hv' : v ∈ Ideal.span ({Polynomial.X} : Set k[X]) := hv
        rw [Ideal.mem_span_singleton] at hv'
        rcases hv' with ⟨w, rfl⟩
        change (Polynomial.X * w) ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) = 0
        have hXeq : (Polynomial.X : k[X]) * w =
            fstBX eD (Polynomial.X - Polynomial.C (epsB eD)) * w := by
          rw [map_sub, fstBX_X, fstBX_C_epsB, sub_zero]
        rw [hXeq]
        change ((Polynomial.X - Polynomial.C (epsB eD)) • w) ⊗ₜ[B[X]]
            ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) = 0
        rw [TensorProduct.smul_tmul]
        have hkill : (Polynomial.X - Polynomial.C (epsB eD)) •
            ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) = 0 := by
          refine Prod.ext (by simp) ?_
          change Ideal.Quotient.mk (IMove eD)
            ((Polynomial.X - Polynomial.C (epsB eD)) * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton _)
        rw [hkill, TensorProduct.tmul_zero])
  let e0 : (k[X] ⊗[B[X]] MoveM0 eD) ≃ₗ[k[X]] BaseM0 k :=
    { toFun := fwd0
      invFun := fun m => m.1 ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) + inv0Quot m.2
      left_inv := fun x => by
        dsimp only
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q m =>
          rcases m with ⟨u, r⟩
          induction r using Submodule.Quotient.induction_on with
          | H v =>
            change (q * fstBX eD u) ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) +
                inv0Quot (q • Ideal.Quotient.mk (I0 k) (fstBX eD v)) =
              q ⊗ₜ[B[X]] (u, Ideal.Quotient.mk (IMove eD) v)
            have hinv : inv0Quot (q • Ideal.Quotient.mk (I0 k) (fstBX eD v)) =
                (q * fstBX eD v) ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) := by
              change inv0Quot (Ideal.Quotient.mk (I0 k) (q * fstBX eD v)) = _
              rfl
            rw [hinv]
            have h1 : (q * fstBX eD u) ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) =
                q ⊗ₜ[B[X]] (u, (0 : B[X] ⧸ IMove eD)) := by
              rw [mul_comm]
              change (u • q) ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) = _
              rw [TensorProduct.smul_tmul]
              simp
            have h2 : (q * fstBX eD v) ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) =
                q ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) v) := by
              rw [mul_comm]
              change (v • q) ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1) = _
              rw [TensorProduct.smul_tmul]
              congr 1
              refine Prod.ext (by simp) ?_
              change Ideal.Quotient.mk (IMove eD) (v * 1) = Ideal.Quotient.mk (IMove eD) v
              rw [mul_one]
            rw [h1, h2, ← TensorProduct.tmul_add]
            congr 1
            ext <;> simp
        | add x y hx hy =>
          simp only [map_add, Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul]
          have hrearr :
              (fwd0 x).1 ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) +
              (fwd0 y).1 ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) +
              (inv0Quot (fwd0 x).2 + inv0Quot (fwd0 y).2) =
              ((fwd0 x).1 ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) + inv0Quot (fwd0 x).2) +
              ((fwd0 y).1 ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) +
                inv0Quot (fwd0 y).2) := by abel
          rw [hrearr, hx, hy]
      right_inv := fun m => by
        dsimp only
        rcases m with ⟨u, q⟩
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change fwd0 (u ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)) +
            v ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1)) =
            (u, Ideal.Quotient.mk (I0 k) v)
          rw [map_add]
          refine Prod.ext ?_ ?_
          · change u * fstBX eD 1 + v * fstBX eD 0 = u
            simp
          · change (fwd0 (u ⊗ₜ[B[X]] ((1 : B[X]), (0 : B[X] ⧸ IMove eD)))).2 +
                (fwd0 (v ⊗ₜ[B[X]] ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1))).2 =
              Ideal.Quotient.mk (I0 k) v
            simp only [fwd0, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_zero, smul_zero,
              zero_add]
            change v • Ideal.Quotient.mk (I0 k) (fstBX eD 1) = Ideal.Quotient.mk (I0 k) v
            rw [map_one]
            exact (Submodule.Quotient.mk_smul (I0 k) v (1 : k[X])).symm.trans
              (by rw [smul_eq_mul, mul_one]; rfl)
      map_add' := map_add fwd0
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q m =>
          refine Prod.ext ?_ ?_
          · change (s * q) * fstBX eD m.1 = s * (q * fstBX eD m.1)
            ring
          · change (s * q) • quotMap m.2 = s • (q • quotMap m.2)
            rw [mul_smul]
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  let g0 := overlapMap (fstB eD) e0
  let gInf := overlapMap (fstB eD) (fstBaseChangeBX eD)
  refine ⟨e0, fstBaseChangeBX eD, g0, gInf,
    fun a m => overlapMap_tmul (fstB eD) e0 a m,
    fun a m => overlapMap_tmul (fstB eD) (fstBaseChangeBX eD) a m, ?_⟩
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a m =>
    rcases m with ⟨u, q⟩
    rw [overlapMap_tmul, moveDef_gluing_tmul, overlapMap_tmul]
    have he0 : e0 (1 ⊗ₜ[B[X]] (u, q)) = (fstBX eD u, quotMap q) := by
      change (1 * fstBX eD u, (1 : k[X]) • quotMap q) = (fstBX eD u, quotMap q)
      simp
    have heInf : fstBaseChangeBX eD (1 ⊗ₜ[B[X]] (1 : B[X])) = (1 : k[X]) := by
      change (1 : k[X]) * fstBX eD 1 = 1
      simp
    rw [he0, heInf, baseSheaf_gluing_tmul]
    congr 1
    symm
    rw [map_mul, laurentMap_laurentInv, map_mul, laurentMap_toLaurent, laurentMap_T]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-! #### Section 4: Extension deformation `extDef eD = U_{0, ε}` over `B` -/

noncomputable abbrev JExt : Submodule B[X] (B[X] × B[X]) :=
  Submodule.span B[X] ({((Polynomial.X : B[X]), Polynomial.C (epsB eD))} : Set (B[X] × B[X]))

abbrev ExtM0 : Type := (B[X] × B[X]) ⧸ JExt eD

noncomputable def extPhi : ExtM0 eD ≃ₗ[B] B × B[X] := by
  let raw : (B[X] × B[X]) →ₗ[B] B × B[X] :=
    { toFun := fun x => (x.1.coeff 0, x.2 - Polynomial.C (epsB eD) * x.1.divX)
      map_add' := fun x y => by
        refine Prod.ext (by simp) ?_
        change x.2 + y.2 - Polynomial.C (epsB eD) * (x.1 + y.1).divX =
          (x.2 - Polynomial.C (epsB eD) * x.1.divX) + (y.2 - Polynomial.C (epsB eD) * y.1.divX)
        rw [Polynomial.divX_add]
        ring
      map_smul' := fun d x => by
        refine Prod.ext (by simp) ?_
        change d • x.2 - Polynomial.C (epsB eD) * (d • x.1).divX =
          d • (x.2 - Polynomial.C (epsB eD) * x.1.divX)
        rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
          Polynomial.divX_C_mul]
        ring }
  have hker : (JExt eD).restrictScalars B ≤ LinearMap.ker raw := by
    intro x hx
    have hx' : x ∈ Submodule.span B[X]
        ({((Polynomial.X : B[X]), Polynomial.C (epsB eD))} : Set (B[X] × B[X])) := hx
    rw [Submodule.mem_span_singleton] at hx'
    rcases hx' with ⟨w, rfl⟩
    refine Prod.ext ?_ ?_
    · dsimp only [raw, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      simp
    · dsimp only [raw, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.snd_zero]
      rw [divX_mul_X]
      ring
  let fwd : ExtM0 eD →ₗ[B] B × B[X] := Submodule.liftQ ((JExt eD).restrictScalars B) raw hker
  refine
    { toFun := fwd
      invFun := fun y => Submodule.Quotient.mk (Polynomial.C y.1, y.2)
      left_inv := fun m => by
        dsimp only
        induction m using Submodule.Quotient.induction_on with
        | H x =>
          rcases x with ⟨p, q⟩
          change Submodule.Quotient.mk (Polynomial.C (p.coeff 0),
              q - Polynomial.C (epsB eD) * p.divX) =
            Submodule.Quotient.mk (p, q)
          symm
          rw [Submodule.Quotient.eq]
          change (p, q) - (Polynomial.C (p.coeff 0), q - Polynomial.C (epsB eD) * p.divX) ∈
            Submodule.span B[X]
              ({((Polynomial.X : B[X]), Polynomial.C (epsB eD))} : Set (B[X] × B[X]))
          rw [Submodule.mem_span_singleton]
          refine ⟨p.divX, Prod.ext ?_ ?_⟩
          · change p.divX * Polynomial.X = p - Polynomial.C (p.coeff 0)
            exact eq_sub_of_add_eq (Polynomial.divX_mul_X_add p)
          · change p.divX * Polynomial.C (epsB eD) =
              q - (q - Polynomial.C (epsB eD) * p.divX)
            ring
      right_inv := fun y => by
        dsimp only
        rcases y with ⟨c, q⟩
        refine Prod.ext ?_ ?_
        · change (Polynomial.C c).coeff 0 = c
          simp
        · change q - Polynomial.C (epsB eD) * (Polynomial.C c).divX = q
          simp
      map_add' := map_add fwd
      map_smul' := map_smul fwd }

lemma flat_extM0 : Module.Flat B (ExtM0 eD) :=
  Module.Flat.of_linearEquiv (extPhi eD)

noncomputable def extOverlapEquiv :
    (B[T;T⁻¹] ⊗[B[X]] ExtM0 eD) ≃ₗ[B[T;T⁻¹]] B[T;T⁻¹] := by
  let raw : (B[X] × B[X]) →ₗ[B[X]] B[T;T⁻¹] :=
    { toFun := fun x =>
        Polynomial.toLaurent x.2 -
          LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) * Polynomial.toLaurent x.1
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      map_smul' := fun p x => by
        change Polynomial.toLaurent (p * x.2) -
            LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
              Polynomial.toLaurent (p * x.1) =
          Polynomial.toLaurent p *
            (Polynomial.toLaurent x.2 -
              LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
                Polynomial.toLaurent x.1)
        rw [map_mul, map_mul]
        ring }
  have hker : JExt eD ≤ LinearMap.ker raw := by
    intro x hx
    have hx' : x ∈ Submodule.span B[X]
        ({((Polynomial.X : B[X]), Polynomial.C (epsB eD))} : Set (B[X] × B[X])) := hx
    rw [Submodule.mem_span_singleton] at hx'
    rcases hx' with ⟨w, rfl⟩
    change Polynomial.toLaurent (w * Polynomial.C (epsB eD)) -
        LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
          Polynomial.toLaurent (w * Polynomial.X) = 0
    rw [map_mul, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
    calc
      Polynomial.toLaurent w * LaurentPolynomial.C (epsB eD) -
          LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
            (Polynomial.toLaurent w * LaurentPolynomial.T 1)
          = Polynomial.toLaurent w * LaurentPolynomial.C (epsB eD) -
              Polynomial.toLaurent w * LaurentPolynomial.C (epsB eD) *
                (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by ring
      _ = 0 := by
        rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one, sub_self]
  let qMap : ExtM0 eD →ₗ[B[X]] B[T;T⁻¹] := Submodule.liftQ (JExt eD) raw hker
  let fwd : (B[T;T⁻¹] ⊗[B[X]] ExtM0 eD) →ₗ[B[X]] B[T;T⁻¹] :=
    TensorProduct.lift <| LinearMap.mk₂ B[X]
      (fun (g : B[T;T⁻¹]) (m : ExtM0 eD) => g * qMap m)
      (fun g₁ g₂ m => by rw [add_mul])
      (fun p g m => by
        change (Polynomial.toLaurent p * g) * qMap m = Polynomial.toLaurent p * (g * qMap m)
        ring)
      (fun g m₁ m₂ => by rw [map_add, mul_add])
      (fun p g m => by
        change g * qMap (p • m) = Polynomial.toLaurent p * (g * qMap m)
        rw [qMap.map_smul]
        change g * (Polynomial.toLaurent p * qMap m) = Polynomial.toLaurent p * (g * qMap m)
        ring)
  refine
    { toFun := fwd
      invFun := fun g => g ⊗ₜ[B[X]] Submodule.Quotient.mk ((0 : B[X]), (1 : B[X]))
      left_inv := fun x => by
        dsimp only
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g m =>
          induction m using Submodule.Quotient.induction_on with
          | H uv =>
            rcases uv with ⟨u, v⟩
            change (g * (Polynomial.toLaurent v -
                LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
                  Polynomial.toLaurent u)) ⊗ₜ[B[X]] Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) =
              g ⊗ₜ[B[X]] Submodule.Quotient.mk (u, v)
            have hrel : (Polynomial.X : B[X]) •
                (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) =
                -(Polynomial.C (epsB eD) •
                  (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD)) := by
              rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_smul,
                ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
                Submodule.Quotient.mk_eq_zero]
              have hval : (Polynomial.X : B[X]) • ((1 : B[X]), (0 : B[X])) +
                  Polynomial.C (epsB eD) • ((0 : B[X]), (1 : B[X])) =
                  ((Polynomial.X : B[X]), Polynomial.C (epsB eD)) := by
                ext <;> simp
              rw [hval]
              exact Submodule.subset_span (Set.mem_singleton _)
            have h10 : g ⊗ₜ[B[X]] (Submodule.Quotient.mk (u, (0 : B[X])) : ExtM0 eD) =
                (-(g * LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
                  Polynomial.toLaurent u)) ⊗ₜ[B[X]]
                    (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) := by
              have hT : g * Polynomial.toLaurent u =
                  Polynomial.toLaurent (Polynomial.X : B[X]) *
                    (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1)) := by
                rw [Polynomial.toLaurent_X]
                calc
                  g * Polynomial.toLaurent u
                      = g * Polynomial.toLaurent u *
                          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
                            rw [← LaurentPolynomial.T_add, add_neg_cancel,
                              LaurentPolynomial.T_zero, mul_one]
                  _ = LaurentPolynomial.T 1 *
                        (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1)) := by ring
              calc
                g ⊗ₜ[B[X]] (Submodule.Quotient.mk (u, (0 : B[X])) : ExtM0 eD)
                    = g ⊗ₜ[B[X]] (u • (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) :
                        ExtM0 eD)) := by
                      congr 1
                      change (Submodule.Quotient.mk (u, (0 : B[X])) : ExtM0 eD) =
                        Submodule.Quotient.mk (u * 1, u * 0)
                      simp
                _ = (g * Polynomial.toLaurent u) ⊗ₜ[B[X]]
                      (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) := by
                      rw [← TensorProduct.smul_tmul]
                      congr 1
                      change Polynomial.toLaurent u * g = g * Polynomial.toLaurent u
                      ring
                _ = ((Polynomial.X : B[X]) •
                      (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1))) ⊗ₜ[B[X]]
                      (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) := by
                      congr 1
                _ = (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1)) ⊗ₜ[B[X]]
                      ((Polynomial.X : B[X]) •
                        (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD)) :=
                      TensorProduct.smul_tmul _ _ _
                _ = (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1)) ⊗ₜ[B[X]]
                      (-(Polynomial.C (epsB eD) •
                        (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD))) := by
                      rw [hrel]
                _ = (-(Polynomial.C (epsB eD) •
                      (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1)))) ⊗ₜ[B[X]]
                      (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) := by
                      rw [TensorProduct.tmul_neg, ← TensorProduct.smul_tmul,
                        ← TensorProduct.neg_tmul]
                _ = (-(g * LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
                      Polynomial.toLaurent u)) ⊗ₜ[B[X]]
                      (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) := by
                      congr 1
                      change -(Polynomial.toLaurent (Polynomial.C (epsB eD)) *
                        (g * Polynomial.toLaurent u * LaurentPolynomial.T (-1))) = _
                      rw [Polynomial.toLaurent_C]
                      ring
            have h01 : g ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), v) : ExtM0 eD) =
                (g * Polynomial.toLaurent v) ⊗ₜ[B[X]]
                  (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) := by
              have hv : (Submodule.Quotient.mk ((0 : B[X]), v) : ExtM0 eD) =
                  v • (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) := by
                change (Submodule.Quotient.mk ((0 : B[X]), v) : ExtM0 eD) =
                  Submodule.Quotient.mk (v * 0, v * 1)
                simp
              rw [hv, ← TensorProduct.smul_tmul]
              congr 1
              change Polynomial.toLaurent v * g = g * Polynomial.toLaurent v
              ring
            have hsplit : (Submodule.Quotient.mk (u, v) : ExtM0 eD) =
                Submodule.Quotient.mk (u, (0 : B[X])) +
                  Submodule.Quotient.mk ((0 : B[X]), v) := by
              change (Submodule.Quotient.mk (u, v) : ExtM0 eD) =
                Submodule.Quotient.mk ((u, 0) + (0, v))
              simp
            rw [hsplit, TensorProduct.tmul_add, h10, h01, ← TensorProduct.add_tmul]
            congr 1
            ring
        | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
      right_inv := fun g => by
        change g * (Polynomial.toLaurent (1 : B[X]) -
          LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) *
            Polynomial.toLaurent (0 : B[X])) = g
        simp
      map_add' := map_add fwd
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul g m =>
          change (r * g) * qMap m = r * (g * qMap m)
          ring
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy]
          change r * fwd x + r * fwd y = r * (fwd x + fwd y)
          ring }

noncomputable abbrev extDef : CohP1 k B where
  M0 := ExtM0 eD
  MInf := B[X]
  add0 := inferInstance
  mod0 := inferInstance
  addInf := inferInstance
  modInf := inferInstance
  fin0 := inferInstance
  finInf := inferInstance
  modB0 := inferInstance
  modBInf := inferInstance
  scalar0 := inferInstance
  scalarInf := inferInstance
  flat0 := flat_extM0 eD
  flatInf := inferInstance
  gluing := (extOverlapEquiv eD).trans (twistGluing B (-1))

lemma extDef_gluing_tmul (g : B[T;T⁻¹]) (u v : B[X]) :
    (extDef eD).gluing (g ⊗ₜ[B[X]] Submodule.Quotient.mk (u, v)) =
      (laurentInv B (g * (Polynomial.toLaurent v -
          LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T (-1) * Polynomial.toLaurent u)) *
        LaurentPolynomial.T (-1)) ⊗ₜ[B[X]] (1 : B[X]) := rfl

lemma extDef_resolution : HasRankOneDetResolution k 0 (extDef eD) := by
  let i0 : B[X] →ₗ[B[X]] B[X] × B[X] :=
    { toFun := fun p => (p * Polynomial.X, p * Polynomial.C (epsB eD))
      map_add' := fun p q => by ext <;> simp [add_mul]
      map_smul' := fun r p => by ext <;> simp [mul_assoc] }
  let p0 : B[X] × B[X] →ₗ[B[X]] ExtM0 eD := (JExt eD).mkQ
  let iInf : B[X] →ₗ[B[X]] B[X] × B[X] :=
    { toFun := fun p => (p, p * (Polynomial.C (epsB eD) * Polynomial.X))
      map_add' := fun p q => by ext <;> simp [add_mul]
      map_smul' := fun r p => by ext <;> simp [mul_assoc] }
  let pInf : B[X] × B[X] →ₗ[B[X]] B[X] :=
    { toFun := fun x => x.2 - Polynomial.C (epsB eD) * Polynomial.X * x.1
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring }
  refine ⟨i0, p0, iInf, pInf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ h
    have h1 : (p₁ - p₂) * Polynomial.X = 0 := by
      have := congr_arg Prod.fst h
      simpa [i0, sub_mul] using sub_eq_zero.mpr this
    exact sub_eq_zero.mp ((mul_X_eq_zero_iff (p₁ - p₂)).mp h1)
  · exact Submodule.mkQ_surjective (JExt eD)
  · ext ⟨u, v⟩
    rw [show p0 = (JExt eD).mkQ from rfl, Submodule.ker_mkQ]
    change (u, v) ∈ Submodule.span B[X]
        ({((Polynomial.X : B[X]), Polynomial.C (epsB eD))} : Set (B[X] × B[X])) ↔
      (u, v) ∈ LinearMap.range i0
    rw [Submodule.mem_span_singleton]
    rfl
  · intro p₁ p₂ h
    exact congr_arg Prod.fst h
  · intro v
    exact ⟨(0, v), by change v - Polynomial.C (epsB eD) * Polynomial.X * 0 = v; simp⟩
  · ext ⟨u, v⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change v - Polynomial.C (epsB eD) * Polynomial.X * u = 0 ↔
      ∃ q : B[X], (q, q * (Polynomial.C (epsB eD) * Polynomial.X)) = (u, v)
    constructor
    · intro hv
      refine ⟨u, Prod.ext rfl ?_⟩
      have hv' : v = Polynomial.C (epsB eD) * Polynomial.X * u := sub_eq_zero.mp hv
      rw [hv']
      ring
    · rintro ⟨q, h⟩
      have h1 : q = u := congr_arg Prod.fst h
      have h2 : q * (Polynomial.C (epsB eD) * Polynomial.X) = v := congr_arg Prod.snd h
      rw [← h1, ← h2]
      ring
  · change laurentInv B (Polynomial.toLaurent (1 * Polynomial.X)) * LaurentPolynomial.T (0 - 1) =
      LaurentPolynomial.T (0 - 2) * Polynomial.toLaurent (1 : B[X])
    simp only [one_mul, zero_sub, map_one, mul_one, Polynomial.toLaurent_X, laurentInv_T]
    rw [← LaurentPolynomial.T_add]
    norm_num
  · change laurentInv B (Polynomial.toLaurent (1 * Polynomial.C (epsB eD))) *
        LaurentPolynomial.T (0 - 1) =
      LaurentPolynomial.T (0 - 2) *
        Polynomial.toLaurent (1 * (Polynomial.C (epsB eD) * Polynomial.X))
    simp only [one_mul, zero_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      laurentInv_C]
    rw [show LaurentPolynomial.T (-2) * (LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T 1) =
        LaurentPolynomial.C (epsB eD) * (LaurentPolynomial.T (-2) * LaurentPolynomial.T 1) by ring,
      ← LaurentPolynomial.T_add]
    norm_num
  · change (extDef eD).gluing
        ((1 : B[T;T⁻¹]) ⊗ₜ[B[X]] Submodule.Quotient.mk ((1 : B[X]), (0 : B[X]))) =
      (LaurentPolynomial.T (0 - 1) : B[T;T⁻¹]) ⊗ₜ[B[X]]
        ((0 : B[X]) - Polynomial.C (epsB eD) * Polynomial.X * 1)
    rw [extDef_gluing_tmul]
    simp only [zero_sub, one_mul, map_zero, map_one, mul_one, map_neg, map_mul,
      laurentInv_C, laurentInv_T, neg_neg]
    have hRHS : (LaurentPolynomial.T (-1) : B[T;T⁻¹]) ⊗ₜ[B[X]]
        (-(Polynomial.C (epsB eD) * Polynomial.X)) =
        (LaurentPolynomial.T (-1) *
          (-(LaurentPolynomial.C (epsB eD) * LaurentPolynomial.T 1))) ⊗ₜ[B[X]] (1 : B[X]) := by
      have : -(Polynomial.C (epsB eD) * Polynomial.X) =
          (-(Polynomial.C (epsB eD) * Polynomial.X)) • (1 : B[X]) := by simp
      rw [this, ← TensorProduct.smul_tmul]
      congr 1
      change Polynomial.toLaurent (-(Polynomial.C (epsB eD) * Polynomial.X)) *
          LaurentPolynomial.T (-1) = _
      rw [map_neg, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      ring
    rw [hRHS]
    congr 1
    ring
  · change (extDef eD).gluing
        ((1 : B[T;T⁻¹]) ⊗ₜ[B[X]] Submodule.Quotient.mk ((0 : B[X]), (1 : B[X]))) =
      (LaurentPolynomial.T (0 - 1) : B[T;T⁻¹]) ⊗ₜ[B[X]]
        ((1 : B[X]) - Polynomial.C (epsB eD) * Polynomial.X * 0)
    rw [extDef_gluing_tmul]
    simp

lemma extDef_baseFiber : HasBaseFiber k 0 (fstB eD) (extDef eD) := by
  refine ⟨baseSheaf k, isBaseSheaf_baseSheaf k, ?_⟩
  let _ : Algebra B[X] k[X] := (fstBX eD).toAlgebra
  let quotBase : ExtM0 eD →ₛₗ[fstBX eD] BaseM0 k :=
    let _ : Module B[X] (BaseM0 k) := Module.compHom (BaseM0 k) (fstBX eD)
    let rawBase : (B[X] × B[X]) →ₗ[B[X]] BaseM0 k :=
      { toFun := fun uv => (fstBX eD uv.2, Ideal.Quotient.mk (I0 k) (fstBX eD uv.1))
        map_add' := fun x y => by
          refine Prod.ext (map_add (fstBX eD) x.2 y.2) ?_
          change Ideal.Quotient.mk (I0 k) (fstBX eD (x.1 + y.1)) =
            Ideal.Quotient.mk (I0 k) (fstBX eD x.1) + Ideal.Quotient.mk (I0 k) (fstBX eD y.1)
          simp [map_add]
        map_smul' := fun p x => by
          refine Prod.ext ?_ ?_
          · change fstBX eD (p * x.2) = fstBX eD p * fstBX eD x.2
            exact map_mul (fstBX eD) p x.2
          · change Ideal.Quotient.mk (I0 k) (fstBX eD (p * x.1)) =
              fstBX eD p • Ideal.Quotient.mk (I0 k) (fstBX eD x.1)
            rw [map_mul]
            exact (Submodule.Quotient.mk_smul (I0 k) (fstBX eD p) (fstBX eD x.1)).symm }
    have hker : JExt eD ≤ LinearMap.ker rawBase := by
      intro x hx
      have hx' : x ∈ Submodule.span B[X]
          ({((Polynomial.X : B[X]), Polynomial.C (epsB eD))} : Set (B[X] × B[X])) := hx
      rw [Submodule.mem_span_singleton] at hx'
      rcases hx' with ⟨w, rfl⟩
      refine Prod.ext ?_ ?_
      · change fstBX eD (w * Polynomial.C (epsB eD)) = 0
        rw [map_mul, fstBX_C_epsB, mul_zero]
      · change Ideal.Quotient.mk (I0 k) (fstBX eD (w * Polynomial.X)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, fstBX_X]
        exact Ideal.mul_mem_left (I0 k) _ (Ideal.subset_span (Set.mem_singleton _))
    let lift := Submodule.liftQ (JExt eD) rawBase hker
    { toFun := lift
      map_add' := map_add lift
      map_smul' := fun p m => lift.map_smul p m }
  let fwd0 : (k[X] ⊗[B[X]] ExtM0 eD) →ₗ[B[X]] BaseM0 k :=
    TensorProduct.lift <| LinearMap.mk₂ B[X]
      (fun (q : k[X]) (m : ExtM0 eD) => q • quotBase m)
      (fun q₁ q₂ m => add_smul q₁ q₂ (quotBase m))
      (fun p q m => by
        change (fstBX eD p * q) • quotBase m = fstBX eD p • (q • quotBase m)
        rw [mul_smul])
      (fun q m₁ m₂ => by rw [map_add, smul_add])
      (fun p q m => by
        change q • quotBase (p • m) = fstBX eD p • (q • quotBase m)
        rw [quotBase.map_smulₛₗ, smul_comm])
  let inv0Quot : (k[X] ⧸ I0 k) →ₗ[k[X]] (k[X] ⊗[B[X]] ExtM0 eD) :=
    Submodule.liftQ (I0 k)
      { toFun := fun u => u ⊗ₜ[B[X]] (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD)
        map_add' := fun u₁ u₂ => TensorProduct.add_tmul u₁ u₂ _
        map_smul' := fun s u => by
          change (s * u) ⊗ₜ[B[X]] (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) =
            s • (u ⊗ₜ[B[X]] (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD))
          rw [TensorProduct.smul_tmul']
          rfl }
      (by
        intro u hu
        have hu' : u ∈ Ideal.span ({Polynomial.X} : Set k[X]) := hu
        rw [Ideal.mem_span_singleton] at hu'
        rcases hu' with ⟨w, rfl⟩
        change (Polynomial.X * w) ⊗ₜ[B[X]]
            (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) = 0
        have hXeq : (Polynomial.X : k[X]) * w = fstBX eD (Polynomial.X : B[X]) * w := by
          rw [fstBX_X]
        rw [hXeq]
        change ((Polynomial.X : B[X]) • w) ⊗ₜ[B[X]]
            (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) = 0
        rw [TensorProduct.smul_tmul]
        have hrel : (Polynomial.X : B[X]) •
            (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) =
            -(Polynomial.C (epsB eD) •
              (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD)) := by
          rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
            Submodule.Quotient.mk_eq_zero]
          have hval : (Polynomial.X : B[X]) • ((1 : B[X]), (0 : B[X])) +
              Polynomial.C (epsB eD) • ((0 : B[X]), (1 : B[X])) =
              ((Polynomial.X : B[X]), Polynomial.C (epsB eD)) := by
            ext <;> simp
          rw [hval]
          exact Submodule.subset_span (Set.mem_singleton _)
        rw [hrel, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul]
        have hzero : (Polynomial.C (epsB eD) : B[X]) • w = 0 := by
          change fstBX eD (Polynomial.C (epsB eD)) * w = 0
          rw [fstBX_C_epsB, zero_mul]
        rw [hzero, TensorProduct.zero_tmul, neg_zero])
  let e0 : (k[X] ⊗[B[X]] ExtM0 eD) ≃ₗ[k[X]] BaseM0 k :=
    { toFun := fwd0
      invFun := fun m =>
        m.1 ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) + inv0Quot m.2
      left_inv := fun x => by
        dsimp only
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q m =>
          induction m using Submodule.Quotient.induction_on with
          | H uv =>
            rcases uv with ⟨u, v⟩
            change (q * fstBX eD v) ⊗ₜ[B[X]]
                (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) +
                inv0Quot (q • Ideal.Quotient.mk (I0 k) (fstBX eD u)) =
              q ⊗ₜ[B[X]] Submodule.Quotient.mk (u, v)
            have hinv : inv0Quot (q • Ideal.Quotient.mk (I0 k) (fstBX eD u)) =
                (q * fstBX eD u) ⊗ₜ[B[X]]
                  (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) := by
              change inv0Quot (Ideal.Quotient.mk (I0 k) (q * fstBX eD u)) = _
              rfl
            rw [hinv]
            have h1 : (q * fstBX eD v) ⊗ₜ[B[X]]
                (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) =
                q ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), v) : ExtM0 eD) := by
              rw [mul_comm]
              change (v • q) ⊗ₜ[B[X]]
                (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) = _
              rw [TensorProduct.smul_tmul]
              congr 1
              change (Submodule.Quotient.mk (v * 0, v * 1) : ExtM0 eD) =
                Submodule.Quotient.mk ((0 : B[X]), v)
              simp
            have h2 : (q * fstBX eD u) ⊗ₜ[B[X]]
                (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) =
                q ⊗ₜ[B[X]] (Submodule.Quotient.mk (u, (0 : B[X])) : ExtM0 eD) := by
              rw [mul_comm]
              change (u • q) ⊗ₜ[B[X]]
                (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD) = _
              rw [TensorProduct.smul_tmul]
              congr 1
              change (Submodule.Quotient.mk (u * 1, u * 0) : ExtM0 eD) =
                Submodule.Quotient.mk (u, (0 : B[X]))
              simp
            rw [h1, h2, ← TensorProduct.tmul_add]
            congr 1
            change (Submodule.Quotient.mk (((0 : B[X]), v) + (u, (0 : B[X]))) : ExtM0 eD) =
              Submodule.Quotient.mk (u, v)
            simp
        | add x y hx hy =>
          simp only [map_add, Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul]
          have hrearr :
              (fwd0 x).1 ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) +
              (fwd0 y).1 ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) +
              (inv0Quot (fwd0 x).2 + inv0Quot (fwd0 y).2) =
              ((fwd0 x).1 ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) +
                inv0Quot (fwd0 x).2) +
              ((fwd0 y).1 ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) +
                inv0Quot (fwd0 y).2) := by abel
          rw [hrearr, hx, hy]
      right_inv := fun m => by
        dsimp only
        rcases m with ⟨v, q⟩
        induction q using Submodule.Quotient.induction_on with
        | H u =>
          change fwd0 (v ⊗ₜ[B[X]] (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD) +
            u ⊗ₜ[B[X]] (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD)) =
            (v, Ideal.Quotient.mk (I0 k) u)
          rw [map_add]
          refine Prod.ext ?_ ?_
          · change v * fstBX eD 1 + u * fstBX eD 0 = v
            simp
          · change (fwd0 (v ⊗ₜ[B[X]]
                (Submodule.Quotient.mk ((0 : B[X]), (1 : B[X])) : ExtM0 eD))).2 +
                (fwd0 (u ⊗ₜ[B[X]]
                  (Submodule.Quotient.mk ((1 : B[X]), (0 : B[X])) : ExtM0 eD))).2 =
              Ideal.Quotient.mk (I0 k) u
            simp only [fwd0, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
            change v • Ideal.Quotient.mk (I0 k) (fstBX eD 0) +
              u • Ideal.Quotient.mk (I0 k) (fstBX eD 1) = Ideal.Quotient.mk (I0 k) u
            rw [map_zero, map_one, map_zero, smul_zero, zero_add]
            exact (Submodule.Quotient.mk_smul (I0 k) u (1 : k[X])).symm.trans
              (by rw [smul_eq_mul, mul_one]; rfl)
      map_add' := map_add fwd0
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q m =>
          change (s * q) • quotBase m = s • (q • quotBase m)
          rw [mul_smul]
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  let g0 := overlapMap (fstB eD) e0
  let gInf := overlapMap (fstB eD) (fstBaseChangeBX eD)
  refine ⟨e0, fstBaseChangeBX eD, g0, gInf,
    fun a m => overlapMap_tmul (fstB eD) e0 a m,
    fun a m => overlapMap_tmul (fstB eD) (fstBaseChangeBX eD) a m, ?_⟩
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a m =>
    induction m using Submodule.Quotient.induction_on with
    | H uv =>
      rcases uv with ⟨u, v⟩
      rw [overlapMap_tmul, extDef_gluing_tmul, overlapMap_tmul]
      have he0 : e0 (1 ⊗ₜ[B[X]] Submodule.Quotient.mk (u, v)) =
          (fstBX eD v, Ideal.Quotient.mk (I0 k) (fstBX eD u)) := by
        change (1 : k[X]) • (fstBX eD v, Ideal.Quotient.mk (I0 k) (fstBX eD u)) = _
        simp
      have heInf : fstBaseChangeBX eD (1 ⊗ₜ[B[X]] (1 : B[X])) = (1 : k[X]) := by
        change (1 : k[X]) * fstBX eD 1 = 1
        simp
      rw [he0, heInf, baseSheaf_gluing_tmul]
      congr 1
      symm
      have hfstEps : (fstB eD).toRingHom (epsB eD) = 0 := fstB_epsB eD
      simp only [map_mul, laurentMap_laurentInv, map_sub, laurentMap_C, laurentMap_T,
        laurentMap_toLaurent, hfstEps, map_zero, zero_mul, sub_zero]
      rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-! #### Section 5: Torsion invariants, scaling, and contradiction -/

def HasFlat0Torsion (M : Type) [AddCommGroup M] [Module B[X] M] : Prop :=
  ∃ m : M, (Polynomial.X : B[X]) • m = 0 ∧ (Polynomial.C (epsB eD) : B[X]) • m ≠ 0

def HasFlatMovingTorsion (M : Type) [AddCommGroup M] [Module B[X] M] : Prop :=
  ∃ b : k, b ≠ 0 ∧ ∃ m : M,
    (Polynomial.X - Polynomial.C (b • epsB eD) : B[X]) • m = 0 ∧
    (Polynomial.C (epsB eD) : B[X]) • m ≠ 0

lemma hasFlat0Torsion_of_equiv {M N : Type} [AddCommGroup M] [Module B[X] M]
    [AddCommGroup N] [Module B[X] N] (eqv : M ≃ₗ[B[X]] N) (h : HasFlat0Torsion eD M) :
    HasFlat0Torsion eD N := by
  rcases h with ⟨m, hX, hε⟩
  refine ⟨eqv m, by rw [← eqv.map_smul, hX, map_zero], ?_⟩
  intro h0
  apply hε
  apply eqv.injective
  rw [eqv.map_smul, h0, map_zero]

lemma not_hasFlat0Torsion_moveDef : ¬ HasFlat0Torsion eD (moveDef eD).M0 := by
  rintro ⟨⟨u, q⟩, hX, hε⟩
  have hu : Polynomial.X * u = 0 := congr_arg Prod.fst hX
  have hu0 : u = 0 := (X_mul_eq_zero_iff u).mp hu
  have hq : (Polynomial.X : B[X]) • q = 0 := congr_arg Prod.snd hX
  apply hε
  refine Prod.ext (by simp [hu0]) ?_
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    have hv : Polynomial.X * v ∈ IMove eD := Ideal.Quotient.eq_zero_iff_mem.mp hq
    have hv' : Polynomial.X * v ∈
        Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X]) := hv
    rw [Ideal.mem_span_singleton] at hv'
    rcases hv' with ⟨w, hw⟩
    have hev : epsB eD * Polynomial.eval (epsB eD) v = 0 := by
      have := congr_arg (Polynomial.eval (epsB eD)) hw
      simpa using this
    change Ideal.Quotient.mk (IMove eD) (Polynomial.C (epsB eD) * v) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change Polynomial.C (epsB eD) * v ∈
      Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X])
    rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simpa using hev

lemma hasFlatMovingTorsion_moveDef : HasFlatMovingTorsion eD (moveDef eD).M0 := by
  refine ⟨1, one_ne_zero, ((0 : B[X]), Ideal.Quotient.mk (IMove eD) 1), ?_, ?_⟩
  · refine Prod.ext (by simp) ?_
    change Ideal.Quotient.mk (IMove eD)
      ((Polynomial.X - Polynomial.C ((1 : k) • epsB eD)) * 1) = 0
    rw [one_smul, mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro h0
    have hq : Ideal.Quotient.mk (IMove eD) (Polynomial.C (epsB eD) * 1) = 0 :=
      congr_arg Prod.snd h0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at hq
    have hq' : Polynomial.C (epsB eD) ∈
        Ideal.span ({Polynomial.X - Polynomial.C (epsB eD)} : Set B[X]) := hq
    rw [Ideal.mem_span_singleton] at hq'
    rcases hq' with ⟨w, hw⟩
    have hev : epsB eD = 0 := by
      have := congr_arg (Polynomial.eval (epsB eD)) hw
      simpa using this
    exact epsB_ne_zero eD hev

lemma extDef_torsion_vanish (b : k) (m : (extDef eD).M0)
    (h : (Polynomial.X - Polynomial.C (b • epsB eD) : B[X]) • m = 0) :
    (Polynomial.C (epsB eD) : B[X]) • m = 0 := by
  let c : B := (extPhi eD m).1
  let q : B[X] := (extPhi eD m).2
  have hm : m = Submodule.Quotient.mk (Polynomial.C c, q) := by
    exact ((extPhi eD).symm_apply_apply m).symm
  rw [hm] at h ⊢
  have hPhi : extPhi eD ((Polynomial.X - Polynomial.C (b • epsB eD) : B[X]) •
      Submodule.Quotient.mk (Polynomial.C c, q)) = 0 := by
    rw [h, map_zero]
  have h2 : (Polynomial.X - Polynomial.C (b • epsB eD)) * q -
      Polynomial.C (epsB eD) *
        ((Polynomial.X - Polynomial.C (b • epsB eD)) * Polynomial.C c).divX = 0 :=
    congr_arg Prod.snd hPhi
  have hdiv : ((Polynomial.X - Polynomial.C (b • epsB eD)) * Polynomial.C c).divX =
      Polynomial.C c := by
    rw [sub_mul, divX_sub, divX_X_mul, ← map_mul, Polynomial.divX_C, sub_zero]
  rw [hdiv] at h2
  have hfst : fstBX eD q = 0 := by
    have hmap := congr_arg (fstBX eD) h2
    have hbeps : fstBX eD (Polynomial.C (b • epsB eD)) = 0 := by
      change (Polynomial.C (b • epsB eD)).map (fstB eD).toRingHom = 0
      rw [Polynomial.map_C]
      change Polynomial.C (fstB eD (b • epsB eD)) = 0
      rw [map_smul, fstB_epsB, smul_zero, map_zero]
    simp only [map_sub, map_mul, fstBX_X, hbeps, fstBX_C_epsB, sub_zero, zero_mul, map_zero] at hmap
    exact (X_mul_eq_zero_iff (fstBX eD q)).mp hmap
  have hEpsQ : Polynomial.C (epsB eD) * q = 0 := by
    ext n
    have hn : fstB eD (q.coeff n) = 0 := by
      have := congr_arg (fun p : k[X] => p.coeff n) hfst
      simpa [fstBX, Polynomial.coeff_map] using this
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    exact epsB_mul_of_fst_zero eD hn
  have hEpsC : epsB eD * c = 0 := by
    have h0 := congr_arg (fun p : B[X] => p.coeff 0) h2
    have hq0 : fstB eD (q.coeff 0) = 0 := by
      have := congr_arg (fun p : k[X] => p.coeff 0) hfst
      simpa [fstBX, Polynomial.coeff_map] using this
    have hbq0 : (b • epsB eD) * q.coeff 0 = 0 := by
      rw [smul_mul_assoc, epsB_mul_of_fst_zero eD hq0, smul_zero]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, sub_mul, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_zero, Polynomial.coeff_zero, zero_sub] at h0
    rw [hbq0, neg_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  change (Submodule.Quotient.mk (Polynomial.C (epsB eD) * Polynomial.C c,
    Polynomial.C (epsB eD) * q) : ExtM0 eD) = 0
  rw [← map_mul, hEpsC, hEpsQ, map_zero]
  rfl

lemma not_hasFlat0Torsion_extDef : ¬ HasFlat0Torsion eD (extDef eD).M0 := by
  rintro ⟨m, hX, hε⟩
  apply hε
  apply extDef_torsion_vanish eD 0 m
  simpa using hX

lemma not_hasFlatMovingTorsion_extDef : ¬ HasFlatMovingTorsion eD (extDef eD).M0 := by
  rintro ⟨b, _, m, hX, hε⟩
  exact hε (extDef_torsion_vanish eD b m hX)

/-- `k`-algebra automorphism `ε ↦ c • ε` of `DualNumber k`, conjugated to `B` via `eD`. -/
noncomputable def scaleEpsDual (c : k) (hc : c ≠ 0) : DualNumber k ≃ₐ[k] DualNumber k :=
  AlgEquiv.ofAlgHom
    (DualNumber.lift ⟨(Algebra.ofId k (DualNumber k), c • (ε : DualNumber k)),
      by
        refine ⟨?_, fun a => ?_⟩
        · rw [smul_mul_assoc, mul_smul_comm, DualNumber.eps_mul_eps, smul_zero, smul_zero]
        · exact (DualNumber.commute_eps_left _).smul_left c⟩)
    (DualNumber.lift ⟨(Algebra.ofId k (DualNumber k), c⁻¹ • (ε : DualNumber k)),
      by
        refine ⟨?_, fun a => ?_⟩
        · rw [smul_mul_assoc, mul_smul_comm, DualNumber.eps_mul_eps, smul_zero, smul_zero]
        · exact (DualNumber.commute_eps_left _).smul_left c⁻¹⟩)
    (by
      apply DualNumber.algHom_ext
      simp [hc])
    (by
      apply DualNumber.algHom_ext
      simp [hc])

noncomputable def scaleEpsB (c : k) (hc : c ≠ 0) : B ≃ₐ[k] B :=
  (eD.trans (scaleEpsDual (k := k) c hc)).trans eD.symm

lemma scaleEpsB_epsB (c : k) (hc : c ≠ 0) : scaleEpsB eD c hc (epsB eD) = c • epsB eD := by
  change eD.symm (scaleEpsDual (k := k) c hc (eD (eD.symm (ε : DualNumber k)))) =
    c • eD.symm (ε : DualNumber k)
  rw [eD.apply_symm_apply]
  have h : scaleEpsDual (k := k) c hc (ε : DualNumber k) = c • (ε : DualNumber k) := by
    simp [scaleEpsDual]
  rw [h, map_smul]

lemma hasFlatMovingTorsion_of_scaleSemilin {M N : Type} [AddCommGroup M] [Module B[X] M]
    [AddCommGroup N] [Module B[X] N] (c : k) (hc : c ≠ 0)
    (φ : M →ₛₗ[(polyRingEquiv (scaleEpsB eD c hc).toRingEquiv : B[X] →+* B[X])] N)
    (hφ : Function.Injective φ) (h : HasFlatMovingTorsion eD M) :
    HasFlatMovingTorsion eD N := by
  rcases h with ⟨b, hb, m, hX, hε⟩
  refine ⟨c * b, mul_ne_zero hc hb, φ m, ?_, ?_⟩
  · have hmap : (polyRingEquiv (scaleEpsB eD c hc).toRingEquiv : B[X] →+* B[X])
        (Polynomial.X - Polynomial.C (b • epsB eD)) =
        Polynomial.X - Polynomial.C ((c * b) • epsB eD) := by
      change (Polynomial.X - Polynomial.C (b • epsB eD)).map (scaleEpsB eD c hc).toRingHom = _
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      change scaleEpsB eD c hc (b • epsB eD) = (c * b) • epsB eD
      rw [map_smul, scaleEpsB_epsB, smul_smul, mul_comm]
    have h0 := φ.map_smulₛₗ (Polynomial.X - Polynomial.C (b • epsB eD)) m
    rw [hX, map_zero, hmap] at h0
    exact h0.symm
  · intro h0
    apply hε
    apply hφ
    rw [map_zero]
    have hmap : (polyRingEquiv (scaleEpsB eD c hc).toRingEquiv : B[X] →+* B[X])
        (Polynomial.C (epsB eD)) = Polynomial.C (c • epsB eD) := by
      change (Polynomial.C (epsB eD)).map (scaleEpsB eD c hc).toRingHom = _
      rw [Polynomial.map_C]
      congr 1
      exact scaleEpsB_epsB eD c hc
    rw [φ.map_smulₛₗ, hmap]
    have hsmul : (Polynomial.C (c • epsB eD) : B[X]) =
        Polynomial.C (algebraMap k B c) * Polynomial.C (epsB eD) := by
      rw [← map_mul, Algebra.smul_def]
    rw [hsmul, mul_smul, h0, smul_zero]

lemma hasFlat0Torsion_of_pullback_zero (E : CohP1 k k[X]) (a₀ : k)
    (F : CohP1 k B)
    (hBase : HasBaseFiber k 0 (Polynomial.aeval a₀) E)
    (hPull : CohP1.IsPullback
      (Polynomial.aeval (algebraMap k B a₀ + (0 : k) • epsB eD)) E F) :
    HasFlat0Torsion eD F.M0 := by
  rcases hBase with ⟨E0, ⟨eBase0, _, _⟩, hPull0⟩
  let f0 : k[X] →ₐ[k] k := Polynomial.aeval a₀
  let fB0 : k[X] →ₐ[k] B := Polynomial.aeval (algebraMap k B a₀ + (0 : k) • epsB eD)
  have hfB0 : fB0 = (inlB (k := k) (B := B)).comp f0 := by
    apply Polynomial.algHom_ext
    simp [fB0, f0, inlB]
  let f0X : (k[X])[X] →+* k[X] := Polynomial.mapRingHom f0.toRingHom
  let fB0X : (k[X])[X] →+* B[X] := Polynomial.mapRingHom fB0.toRingHom
  have hfB0X : fB0X = (inlBX (k := k) (B := B)).comp f0X := by
    change Polynomial.mapRingHom fB0.toRingHom =
      (Polynomial.mapRingHom (inlB (k := k) (B := B)).toRingHom).comp
        (Polynomial.mapRingHom f0.toRingHom)
    rw [Polynomial.mapRingHom_comp]
    congr 1
    exact congr_arg AlgHom.toRingHom hfB0
  let _ : Algebra (k[X])[X] k[X] := f0X.toAlgebra
  rcases hPull0 with ⟨eE0, _, _, _, _, _, _⟩
  let _ : Algebra (k[X])[X] B[X] := fB0X.toAlgebra
  rcases hPull with ⟨eF0, _, _, _, _, _, _⟩
  let lift0 : (k[X] ⊗[(k[X])[X]] E.M0) →ₗ[(k[X])[X]] (B[X] ⊗[(k[X])[X]] E.M0) :=
    TensorProduct.lift <| LinearMap.mk₂ (k[X])[X]
      (fun (q : k[X]) (m : E.M0) => inlBX (k := k) (B := B) q ⊗ₜ[(k[X])[X]] m)
      (fun q₁ q₂ m => by rw [map_add, TensorProduct.add_tmul])
      (fun r q m => by
        change inlBX (k := k) (B := B) (f0X r * q) ⊗ₜ[(k[X])[X]] m =
          (fB0X r * inlBX (k := k) (B := B) q) ⊗ₜ[(k[X])[X]] m
        rw [map_mul, hfB0X]
        rfl)
      (fun q m₁ m₂ => TensorProduct.tmul_add _ m₁ m₂)
      (fun r q m => by
        change inlBX (k := k) (B := B) q ⊗ₜ[(k[X])[X]] (r • m) =
          r • (inlBX (k := k) (B := B) q ⊗ₜ[(k[X])[X]] m)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'])
  let sndPoly (p : B[X]) : k[X] :=
    ∑ i ∈ p.support, Polynomial.monomial i (eD (p.coeff i)).snd
  have hsndPoly_coeff : ∀ (p : B[X]) (n : ℕ), (sndPoly p).coeff n = (eD (p.coeff n)).snd := by
    intro p n
    simp only [sndPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hne
        simp [hne]
      · intro h
        exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [h0]
      · intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        simp [hne]
  have hsndPoly_add : ∀ p q : B[X], sndPoly (p + q) = sndPoly p + sndPoly q := by
    intro p q
    ext n
    simp [hsndPoly_coeff]
  have hsndPoly_inl_mul : ∀ (s : k[X]) (p : B[X]),
      sndPoly (inlBX (k := k) (B := B) s * p) = s * sndPoly p := by
    intro s p
    ext n
    rw [hsndPoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, DualNumber.snd_mul, hsndPoly_coeff]
    have hcoeff : eD ((inlBX (k := k) (B := B) s).coeff x.1) =
        TrivSqZeroExt.inl (s.coeff x.1) := by
      rw [show (inlBX (k := k) (B := B) s).coeff x.1 = algebraMap k B (s.coeff x.1) by
        exact Polynomial.coeff_map (inlB (k := k) (B := B)).toRingHom x.1]
      rw [eD.commutes]
      rfl
    rw [hcoeff]
    simp
  have hsndPoly_eps_mul_inl : ∀ s : k[X],
      sndPoly (Polynomial.C (epsB eD) * inlBX (k := k) (B := B) s) = s := by
    intro s
    ext n
    rw [hsndPoly_coeff, Polynomial.coeff_C_mul, map_mul]
    have hcoeff : eD ((inlBX (k := k) (B := B) s).coeff n) =
        TrivSqZeroExt.inl (s.coeff n) := by
      rw [show (inlBX (k := k) (B := B) s).coeff n = algebraMap k B (s.coeff n) by
        exact Polynomial.coeff_map (inlB (k := k) (B := B)).toRingHom n]
      rw [eD.commutes]
      rfl
    rw [hcoeff, show eD (epsB eD) = (ε : DualNumber k) from eD.apply_symm_apply _]
    simp
  let projEps : (B[X] ⊗[(k[X])[X]] E.M0) →ₗ[(k[X])[X]] (k[X] ⊗[(k[X])[X]] E.M0) :=
    TensorProduct.lift <| LinearMap.mk₂ (k[X])[X]
      (fun (p : B[X]) (m : E.M0) => sndPoly p ⊗ₜ[(k[X])[X]] m)
      (fun p₁ p₂ m => by rw [hsndPoly_add, TensorProduct.add_tmul])
      (fun r p m => by
        change sndPoly (fB0X r * p) ⊗ₜ[(k[X])[X]] m = (f0X r * sndPoly p) ⊗ₜ[(k[X])[X]] m
        rw [hfB0X]
        change sndPoly (inlBX (k := k) (B := B) (f0X r) * p) ⊗ₜ[(k[X])[X]] m = _
        rw [hsndPoly_inl_mul])
      (fun p m₁ m₂ => TensorProduct.tmul_add _ m₁ m₂)
      (fun r p m => by
        change sndPoly p ⊗ₜ[(k[X])[X]] (r • m) = r • (sndPoly p ⊗ₜ[(k[X])[X]] m)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'])
  have hlift_X : ∀ x : k[X] ⊗[(k[X])[X]] E.M0,
      (Polynomial.X : B[X]) • lift0 x = lift0 ((Polynomial.X : k[X]) • x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q m =>
      change (Polynomial.X * inlBX (k := k) (B := B) q) ⊗ₜ[(k[X])[X]] m =
        inlBX (k := k) (B := B) (Polynomial.X * q) ⊗ₜ[(k[X])[X]] m
      rw [map_mul, inlBX_X]
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  have hproj_eps_lift : ∀ x : k[X] ⊗[(k[X])[X]] E.M0,
      projEps ((Polynomial.C (epsB eD) : B[X]) • lift0 x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q m =>
      change sndPoly (Polynomial.C (epsB eD) * inlBX (k := k) (B := B) q) ⊗ₜ[(k[X])[X]] m =
        q ⊗ₜ[(k[X])[X]] m
      rw [hsndPoly_eps_mul_inl]
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  let x0 : k[X] ⊗[(k[X])[X]] E.M0 :=
    eE0.symm (eBase0 ((0 : k[X]), Ideal.Quotient.mk (I0 k) 1))
  have hx0_X : (Polynomial.X : k[X]) • x0 = 0 := by
    apply eE0.injective
    rw [eE0.map_smul, map_zero]
    simp only [x0, LinearEquiv.apply_symm_apply]
    rw [← eBase0.map_smul]
    have hkill : (Polynomial.X : k[X]) • ((0 : k[X]), Ideal.Quotient.mk (I0 k) 1) = 0 := by
      refine Prod.ext (by simp) ?_
      change Ideal.Quotient.mk (I0 k) (Polynomial.X * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hkill, map_zero]
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have h1 : eBase0 ((0 : k[X]), Ideal.Quotient.mk (I0 k) 1) = 0 := by
      have := congr_arg eE0 h0
      simpa [x0] using this
    have h2 : ((0 : k[X]), Ideal.Quotient.mk (I0 k) 1) = (0 : BaseM0 k) :=
      eBase0.injective (by simpa using h1)
    have h3 : Ideal.Quotient.mk (I0 k) (1 : k[X]) = 0 := congr_arg Prod.snd h2
    rw [Ideal.Quotient.eq_zero_iff_mem] at h3
    have h3' : (1 : k[X]) ∈ Ideal.span ({Polynomial.X} : Set k[X]) := h3
    rw [Ideal.mem_span_singleton] at h3'
    rcases h3' with ⟨w, hw⟩
    have := congr_arg (Polynomial.eval (0 : k)) hw
    simp at this
  apply hasFlat0Torsion_of_equiv eD eF0
  refine ⟨lift0 x0, ?_, ?_⟩
  · rw [hlift_X, hx0_X, map_zero]
  · intro h0
    apply hx0_ne
    rw [← hproj_eps_lift x0, h0, map_zero]

noncomputable def tensorRingEquivMap {A M R₁ R₂ : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [CommRing R₁] [CommRing R₂] [Algebra A R₁] [Algebra A R₂]
    (Ψ : R₁ ≃+* R₂) (hΨ : ∀ a : A, Ψ (algebraMap A R₁ a) = algebraMap A R₂ a) :
    (R₁ ⊗[A] M) →ₛₗ[(Ψ : R₁ →+* R₂)] (R₂ ⊗[A] M) := by
  let l : R₁ →ₗ[A] R₂ :=
    { toFun := Ψ
      map_add' := map_add Ψ
      map_smul' := fun a p => by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, map_mul, hΨ] }
  let φ : (R₁ ⊗[A] M) →ₗ[A] (R₂ ⊗[A] M) := TensorProduct.map l LinearMap.id
  exact
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul p m =>
          change φ ((r * p) ⊗ₜ[A] m) = (Ψ r) • φ (p ⊗ₜ[A] m)
          simp [φ, l, map_mul, TensorProduct.smul_tmul']
        | add x y hx hy => simp [smul_add, map_add, hx, hy] }

lemma tensorRingEquivMap_injective {A M R₁ R₂ : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [CommRing R₁] [CommRing R₂] [Algebra A R₁] [Algebra A R₂]
    (Ψ : R₁ ≃+* R₂) (hΨ : ∀ a : A, Ψ (algebraMap A R₁ a) = algebraMap A R₂ a) :
    Function.Injective (tensorRingEquivMap (M := M) Ψ hΨ) := by
  have hΨ' : ∀ a : A, Ψ.symm (algebraMap A R₂ a) = algebraMap A R₁ a := by
    intro a
    rw [← hΨ a, Ψ.symm_apply_apply]
  have hleft : ∀ x : R₁ ⊗[A] M,
      tensorRingEquivMap (M := M) Ψ.symm hΨ' (tensorRingEquivMap (M := M) Ψ hΨ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p m =>
      change Ψ.symm (Ψ p) ⊗ₜ[A] m = p ⊗ₜ[A] m
      rw [Ψ.symm_apply_apply]
    | add x y hx hy => simp [map_add, hx, hy]
  exact Function.LeftInverse.injective hleft

lemma hasFlatMovingTorsion_iff_pullback_one (E : CohP1 k k[X]) (a₀ c : k) (hc : c ≠ 0)
    (F : CohP1 k B)
    (hPull : CohP1.IsPullback
      (Polynomial.aeval (algebraMap k B a₀ + c • epsB eD)) E F) :
    HasFlatMovingTorsion eD F.M0 ↔
      letI : Algebra (k[X])[X] B[X] :=
        (Polynomial.mapRingHom
          (Polynomial.aeval
            (algebraMap k B a₀ + (1 : k) • epsB eD) : k[X] →ₐ[k] B).toRingHom).toAlgebra
      HasFlatMovingTorsion eD (B[X] ⊗[(k[X])[X]] E.M0) := by
  let f1 : k[X] →ₐ[k] B := Polynomial.aeval (algebraMap k B a₀ + (1 : k) • epsB eD)
  let fc : k[X] →ₐ[k] B := Polynomial.aeval (algebraMap k B a₀ + c • epsB eD)
  let f1X : (k[X])[X] →+* B[X] := Polynomial.mapRingHom f1.toRingHom
  let fcX : (k[X])[X] →+* B[X] := Polynomial.mapRingHom fc.toRingHom
  let ψ : B ≃ₐ[k] B := scaleEpsB eD c hc
  let Ψ : B[X] ≃+* B[X] := polyRingEquiv ψ.toRingEquiv
  let ψInv : B ≃ₐ[k] B := scaleEpsB eD c⁻¹ (inv_ne_zero hc)
  let ΨInv : B[X] ≃+* B[X] := polyRingEquiv ψInv.toRingEquiv
  have hcomp : ψ.toAlgHom.comp f1 = fc := by
    apply Polynomial.algHom_ext
    simp [f1, fc, ψ, scaleEpsB_epsB]
  have hcompInv : ψInv.toAlgHom.comp fc = f1 := by
    apply Polynomial.algHom_ext
    simp [f1, fc, ψInv, scaleEpsB_epsB, smul_smul, mul_inv_cancel₀ hc]
  have hΨ : ∀ r : (k[X])[X], Ψ (f1X r) = fcX r := by
    intro r
    have hEq : (Ψ : B[X] →+* B[X]).comp f1X = fcX := by
      change (Polynomial.mapRingHom ψ.toRingHom).comp (Polynomial.mapRingHom f1.toRingHom) =
        Polynomial.mapRingHom fc.toRingHom
      rw [Polynomial.mapRingHom_comp]
      congr 1
      exact congr_arg AlgHom.toRingHom hcomp
    exact RingHom.congr_fun hEq r
  have hΨInv : ∀ r : (k[X])[X], ΨInv (fcX r) = f1X r := by
    intro r
    have hEq : (ΨInv : B[X] →+* B[X]).comp fcX = f1X := by
      change (Polynomial.mapRingHom ψInv.toRingHom).comp (Polynomial.mapRingHom fc.toRingHom) =
        Polynomial.mapRingHom f1.toRingHom
      rw [Polynomial.mapRingHom_comp]
      congr 1
      exact congr_arg AlgHom.toRingHom hcompInv
    exact RingHom.congr_fun hEq r
  rcases hPull with ⟨eF, _, _, _, _, _, _⟩
  constructor
  · intro hF
    let mapBack := @tensorRingEquivMap (k[X])[X] E.M0 B[X] B[X] _ _ _ _ _
      fcX.toAlgebra f1X.toAlgebra ΨInv hΨInv
    have hinj := @tensorRingEquivMap_injective (k[X])[X] E.M0 B[X] B[X] _ _ _ _ _
      fcX.toAlgebra f1X.toAlgebra ΨInv hΨInv
    let compMap := mapBack.comp eF.symm.toLinearMap
    have hcompInj : Function.Injective compMap := hinj.comp eF.symm.injective
    exact hasFlatMovingTorsion_of_scaleSemilin eD c⁻¹ (inv_ne_zero hc) compMap hcompInj hF
  · intro h1
    let mapFwd := @tensorRingEquivMap (k[X])[X] E.M0 B[X] B[X] _ _ _ _ _
      f1X.toAlgebra fcX.toAlgebra Ψ hΨ
    have hinj := @tensorRingEquivMap_injective (k[X])[X] E.M0 B[X] B[X] _ _ _ _ _
      f1X.toAlgebra fcX.toAlgebra Ψ hΨ
    let compMap := eF.toLinearMap.comp mapFwd
    have hcompInj : Function.Injective compMap := eF.injective.comp hinj
    exact hasFlatMovingTorsion_of_scaleSemilin eD c hc compMap hcompInj h1

theorem disproof_for_dual
    (h : ∃ (E : CohP1 k k[X]) (a₀ : k),
      HasBaseFiber k 0 (Polynomial.aeval a₀) E ∧
      ∀ (F : CohP1 k B),
        HasRankOneDetResolution k 0 F →
        HasBaseFiber k 0 (fstB eD) F →
        ∃ (c : k),
          CohP1.IsPullback (Polynomial.aeval (algebraMap k B a₀ + c • epsB eD)) E F) :
    False := by
  rcases h with ⟨E, a₀, hBase, hSmooth⟩
  rcases hSmooth (extDef eD) (extDef_resolution eD) (extDef_baseFiber eD) with ⟨c₁, hPull₁⟩
  rcases hSmooth (moveDef eD) (moveDef_resolution eD) (moveDef_baseFiber eD) with ⟨c₂, hPull₂⟩
  have hc₁ : c₁ ≠ 0 := by
    intro h0
    subst h0
    exact not_hasFlat0Torsion_extDef eD
      (hasFlat0Torsion_of_pullback_zero eD E a₀ (extDef eD) hBase hPull₁)
  have hc₂ : c₂ ≠ 0 := by
    intro h0
    subst h0
    exact not_hasFlat0Torsion_moveDef eD
      (hasFlat0Torsion_of_pullback_zero eD E a₀ (moveDef eD) hBase hPull₂)
  have hiff₁ := hasFlatMovingTorsion_iff_pullback_one eD E a₀ c₁ hc₁ (extDef eD) hPull₁
  have hiff₂ := hasFlatMovingTorsion_iff_pullback_one eD E a₀ c₂ hc₂ (moveDef eD) hPull₂
  exact not_hasFlatMovingTorsion_extDef eD
    (hiff₁.mpr (hiff₂.mp (hasFlatMovingTorsion_moveDef eD)))

end AbstractDual

end MO338027Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338027.main) := by
  intro hMain
  exact MO338027Disproof.disproof_for_dual
    (k := ℂ) (B := DualNumber ℂ) (AlgEquiv.refl : DualNumber ℂ ≃ₐ[ℂ] _)
    (hMain ℂ 0)
