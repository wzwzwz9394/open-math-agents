import OMAStatements.S_mo_234058

/-!
# Disproof of MO 234058 (Question 2)

Constructs the reduced, quasi-affine, finite-type, separated `ℤ`-scheme
`𝒳 = D(x) ∪ D(y) ∪ D(w) ⊂ Spec (ℤ[w]/(2w))[x, y]` with the weight-`(1, 1, 0)` action of
`𝔾_{m, ℤ}` and proves `π : 𝒳 ⟶ Y = Spec (ℤ[w]/(2w))` is a categorical quotient in
`ℤ`-schemes, whereas along the flat inclusion `φ : ℤ ↪ ℂ` we have `Y_φ ≅ Spec ℂ` while
`𝒳_φ ≅ 𝔸²_ℂ \ {0}` admits a non-constant `𝔾_{m, ℂ}`-invariant morphism to `ℙ¹_ℂ`.
-/

namespace MO234058Disproof

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_234058
open scoped TensorProduct

/-! ### Section 1: General `Gm` base-change identities -/

private lemma laurent_ringHom_ext {R S : Type*} [CommRing R] [CommRing S]
    {f g : LaurentPolynomial R →+* S}
    (hC : ∀ r : R, f (LaurentPolynomial.C r) = g (LaurentPolynomial.C r))
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply Polynomial.ringHom_ext
  · intro r
    change f (Polynomial.toLaurent (Polynomial.C r)) = g (Polynomial.toLaurent (Polynomial.C r))
    simpa [Polynomial.toLaurent_C] using hC r
  · change f (Polynomial.toLaurent Polynomial.X) = g (Polynomial.toLaurent Polynomial.X)
    simpa [Polynomial.toLaurent_X] using hT

private lemma mapRingHom_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    AddMonoidAlgebra.mapRingHom (M := ℤ) f (LaurentPolynomial.C r) =
      LaurentPolynomial.C (f r) := by
  rw [LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_eq_algebraMap]
  exact congr_fun (congr_arg DFunLike.coe
    (AddMonoidAlgebra.mapRingHom_comp_algebraMap (M := ℤ) f)) r

private lemma mapRingHom_T {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom (M := ℤ) f (LaurentPolynomial.T n) =
      LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom (M := ℤ) f (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

private lemma counit_C {R : Type*} [CommRing R] (r : R) :
    (Bialgebra.counitAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.C r) = r := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
  rfl

private lemma counit_T {R : Type*} [CommRing R] (n : ℤ) :
    (Bialgebra.counitAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.T n) = 1 := by
  change Coalgebra.counit (R := R) (AddMonoidAlgebra.single n (1 : R)) = 1
  simp

private lemma comul_T {R : Type*} [CommRing R] (n : ℤ) :
    (Bialgebra.comulAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.T n) =
      LaurentPolynomial.T n ⊗ₜ[R] LaurentPolynomial.T n := by
  change Coalgebra.comul (R := R) (AddMonoidAlgebra.single n (1 : R)) =
    AddMonoidAlgebra.single n (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)
  simp

private lemma gmMap_comp_struct {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    gmStruct S ≫ Spec.map φ = gmMap φ ≫ gmStruct R := by
  dsimp [gmMap]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  simp [AddMonoidAlgebra.mapRingHom_comp_algebraMap]

private lemma gmUnit_comp_struct (R : CommRingCat.{0}) :
    gmUnit R ≫ gmStruct R = 𝟙 (Spec R) := by
  dsimp [gmUnit]
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)) ≫
      CommRingCat.ofHom (↑(Bialgebra.counitAlgHom R (LaurentPolynomial R)) :
        LaurentPolynomial R →+* R) = 𝟙 R := by
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro r
    change (Bialgebra.counitAlgHom R (LaurentPolynomial R)) (algebraMap R _ r) = r
    rw [AlgHom.commutes]; rfl
  rw [h, Spec.map_id]

private lemma gmUnit_comp_map {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    gmUnit S ≫ gmMap φ = Spec.map φ ≫ gmUnit R := by
  dsimp [gmUnit, gmMap]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply laurent_ringHom_ext
  · intro r
    change (Bialgebra.counitAlgHom S (LaurentPolynomial S))
        (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom (LaurentPolynomial.C r)) =
      φ.hom ((Bialgebra.counitAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.C r))
    rw [mapRingHom_C, counit_C, counit_C]
  · change (Bialgebra.counitAlgHom S (LaurentPolynomial S))
        (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom (LaurentPolynomial.T 1)) =
      φ.hom ((Bialgebra.counitAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.T 1))
    rw [mapRingHom_T, counit_T, counit_T, map_one]

private noncomputable def laurentTensorMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentPolynomial R ⊗[R] LaurentPolynomial R →+*
      LaurentPolynomial S ⊗[S] LaurentPolynomial S :=
  letI : Algebra R (LaurentPolynomial S ⊗[S] LaurentPolynomial S) :=
    ((algebraMap S (LaurentPolynomial S ⊗[S] LaurentPolynomial S)).comp f).toAlgebra
  have hmapC : ∀ r : R,
      AddMonoidAlgebra.mapRingHom (M := ℤ) f (algebraMap R (LaurentPolynomial R) r) =
        algebraMap S (LaurentPolynomial S) (f r) := fun r =>
    congr_fun (congr_arg DFunLike.coe
      (AddMonoidAlgebra.mapRingHom_comp_algebraMap (M := ℤ) f)) r
  let mapL : LaurentPolynomial R →ₐ[R] LaurentPolynomial S ⊗[S] LaurentPolynomial S :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := S)
        (A := LaurentPolynomial S) (B := LaurentPolynomial S)).comp
        (AddMonoidAlgebra.mapRingHom (M := ℤ) f)
      commutes' := fun r => by
        change (AddMonoidAlgebra.mapRingHom (M := ℤ) f
          (algebraMap R (LaurentPolynomial R) r)) ⊗ₜ[S] (1 : LaurentPolynomial S) =
          algebraMap S (LaurentPolynomial S ⊗[S] LaurentPolynomial S) (f r)
        rw [hmapC r]; rfl }
  let mapR : LaurentPolynomial R →ₐ[R] LaurentPolynomial S ⊗[S] LaurentPolynomial S :=
    { toRingHom := (↑(Algebra.TensorProduct.includeRight (R := S)
        (A := LaurentPolynomial S) (B := LaurentPolynomial S)) :
          LaurentPolynomial S →+* LaurentPolynomial S ⊗[S] LaurentPolynomial S).comp
        (AddMonoidAlgebra.mapRingHom (M := ℤ) f)
      commutes' := fun r => by
        change (1 : LaurentPolynomial S) ⊗ₜ[S]
          (AddMonoidAlgebra.mapRingHom (M := ℤ) f
            (algebraMap R (LaurentPolynomial R) r)) =
          algebraMap S (LaurentPolynomial S ⊗[S] LaurentPolynomial S) (f r)
        rw [hmapC r, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
        exact (Algebra.algebraMap_eq_smul_one (f r)).symm }
  (Algebra.TensorProduct.lift mapL mapR (fun _ _ => Commute.all _ _)).toRingHom

private lemma laurentTensorMap_tmul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : LaurentPolynomial R) :
    laurentTensorMap f (a ⊗ₜ[R] b) =
      AddMonoidAlgebra.mapRingHom (M := ℤ) f a ⊗ₜ[S] AddMonoidAlgebra.mapRingHom (M := ℤ) f b := by
  let _ : Algebra R (LaurentPolynomial S ⊗[S] LaurentPolynomial S) :=
    ((algebraMap S (LaurentPolynomial S ⊗[S] LaurentPolynomial S)).comp f).toAlgebra
  dsimp only [laurentTensorMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [Algebra.TensorProduct.lift_tmul]
  change (AddMonoidAlgebra.mapRingHom (M := ℤ) f a ⊗ₜ[S] (1 : LaurentPolynomial S)) *
    ((1 : LaurentPolynomial S) ⊗ₜ[S] AddMonoidAlgebra.mapRingHom (M := ℤ) f b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma gmMul_comp_map {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    gmMul S ≫ gmMap φ =
      pullback.map (gmStruct S) (gmStruct S) (gmStruct R) (gmStruct R)
        (gmMap φ) (gmMap φ) (Spec.map φ) (gmMap_comp_struct φ) (gmMap_comp_struct φ) ≫
        gmMul R := by
  have hmapC : ∀ r : R,
      AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom (algebraMap R (LaurentPolynomial R) r) =
        algebraMap S (LaurentPolynomial S) (φ.hom r) := fun r =>
    congr_fun (congr_arg DFunLike.coe
      (AddMonoidAlgebra.mapRingHom_comp_algebraMap (M := ℤ) φ.hom)) r
  let liftHom := laurentTensorMap φ.hom
  dsimp [gmMul]
  have hmap :
      pullback.map (gmStruct S) (gmStruct S) (gmStruct R) (gmStruct R)
          (gmMap φ) (gmMap φ) (Spec.map φ) (gmMap_comp_struct φ) (gmMap_comp_struct φ) ≫
        (pullbackSpecIso R (LaurentPolynomial R) (LaurentPolynomial R)).hom =
      (pullbackSpecIso S (LaurentPolynomial S) (LaurentPolynomial S)).hom ≫
        Spec.map (CommRingCat.ofHom liftHom) := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      have h : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
          CommRingCat.ofHom liftHom =
          CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom) ≫
            CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        change laurentTensorMap φ.hom (x ⊗ₜ[R] 1) =
          AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom x ⊗ₜ[S] 1
        rw [laurentTensorMap_tmul, map_one]
      rw [h, Spec.map_comp, pullbackSpecIso_hom_fst_assoc]; rfl
    · rw [Category.assoc, Category.assoc, pullback.lift_snd,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      have h : CommRingCat.ofHom (↑(Algebra.TensorProduct.includeRight (R := R)
            (A := LaurentPolynomial R) (B := LaurentPolynomial R)) : _ →+* _) ≫
          CommRingCat.ofHom liftHom =
          CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom) ≫
            CommRingCat.ofHom (↑(Algebra.TensorProduct.includeRight (R := S)
              (A := LaurentPolynomial S) (B := LaurentPolynomial S)) : _ →+* _) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        change laurentTensorMap φ.hom (1 ⊗ₜ[R] x) =
          1 ⊗ₜ[S] AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom x
        rw [laurentTensorMap_tmul, map_one]
      rw [h, Spec.map_comp, pullbackSpecIso_hom_snd_assoc]; rfl
  rw [reassoc_of% hmap]
  dsimp [gmMap]
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply laurent_ringHom_ext
  · intro r
    change (Bialgebra.comulAlgHom S (LaurentPolynomial S))
        (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom (LaurentPolynomial.C r)) =
      liftHom ((Bialgebra.comulAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.C r))
    rw [LaurentPolynomial.C_eq_algebraMap, hmapC r, AlgHom.commutes, AlgHom.commutes]
    change algebraMap S _ (φ.hom r) =
      laurentTensorMap φ.hom (algebraMap R (LaurentPolynomial R) r ⊗ₜ[R] 1)
    rw [laurentTensorMap_tmul, hmapC r, map_one]; rfl
  · change (Bialgebra.comulAlgHom S (LaurentPolynomial S))
        (AddMonoidAlgebra.mapRingHom (M := ℤ) φ.hom (LaurentPolynomial.T 1)) =
      liftHom ((Bialgebra.comulAlgHom R (LaurentPolynomial R)) (LaurentPolynomial.T 1))
    rw [mapRingHom_T, comul_T, comul_T]
    change LaurentPolynomial.T 1 ⊗ₜ[S] LaurentPolynomial.T 1 =
      laurentTensorMap φ.hom (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1)
    rw [laurentTensorMap_tmul, mapRingHom_T]

private noncomputable def baseChangeGmAction {R S : CommRingCat.{0}} (φ : R ⟶ S)
    {X : Scheme.{0}} {pX : X ⟶ Spec R} (act : GmAction R X pX) :
    GmAction S (pullback pX (Spec.map φ)) (pullback.snd pX (Spec.map φ)) where
  act :=
    pullback.lift
      (pullback.map (gmStruct S) (pullback.snd pX (Spec.map φ)) (gmStruct R) pX
        (gmMap φ) (pullback.fst pX (Spec.map φ)) (Spec.map φ)
        (gmMap_comp_struct φ) pullback.condition.symm ≫ act.act)
      (pullback.snd (gmStruct S) (pullback.snd pX (Spec.map φ)) ≫
        pullback.snd pX (Spec.map φ))
      (by
        rw [Category.assoc, act.over_base, pullback.lift_snd_assoc,
          Category.assoc, pullback.condition, Category.assoc])
  over_base := pullback.lift_snd _ _ _
  act_one u hu1 hu2 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      let uR : pullback pX (Spec.map φ) ⟶ pullback (gmStruct R) pX :=
        u ≫ pullback.map (gmStruct S) (pullback.snd pX (Spec.map φ)) (gmStruct R) pX
          (gmMap φ) (pullback.fst pX (Spec.map φ)) (Spec.map φ)
          (gmMap_comp_struct φ) pullback.condition.symm
      have h1 : uR ≫ pullback.fst (gmStruct R) pX =
          pullback.fst pX (Spec.map φ) ≫ pX ≫ gmUnit R := by
        dsimp [uR]
        rw [Category.assoc, pullback.lift_fst, reassoc_of% hu1, gmUnit_comp_map,
          pullback.condition_assoc]
      have h2 : uR ≫ pullback.snd (gmStruct R) pX = pullback.fst pX (Spec.map φ) := by
        dsimp [uR]
        rw [Category.assoc, pullback.lift_snd, reassoc_of% hu2]
      let v : X ⟶ pullback (gmStruct R) pX :=
        pullback.lift (pX ≫ gmUnit R) (𝟙 X)
          (by rw [Category.assoc, gmUnit_comp_struct, Category.comp_id, Category.id_comp])
      have hv : uR = pullback.fst pX (Spec.map φ) ≫ v := by
        apply pullback.hom_ext
        · rw [h1, Category.assoc, pullback.lift_fst]
        · rw [h2, Category.assoc, pullback.lift_snd, Category.comp_id]
      have hv_act : v ≫ act.act = 𝟙 X :=
        act.act_one v (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      change uR ≫ act.act = pullback.fst pX (Spec.map φ)
      rw [hv, Category.assoc, hv_act, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hu2, Category.id_comp]
  act_mul T g12 u1 u2 u3 h2f h1f h1s h3f h3s := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      let m := pullback.map (gmStruct S) (pullback.snd pX (Spec.map φ)) (gmStruct R) pX
        (gmMap φ) (pullback.fst pX (Spec.map φ)) (Spec.map φ)
        (gmMap_comp_struct φ) pullback.condition.symm
      let mg := pullback.map (gmStruct S) (gmStruct S) (gmStruct R) (gmStruct R)
        (gmMap φ) (gmMap φ) (Spec.map φ) (gmMap_comp_struct φ) (gmMap_comp_struct φ)
      have hres := act.act_mul T (g12 ≫ mg) (u1 ≫ m) (u2 ≫ m) (u3 ≫ m)
        (by dsimp [m, mg]; rw [Category.assoc, pullback.lift_fst, Category.assoc,
          pullback.lift_snd, reassoc_of% h2f])
        (by dsimp [m, mg]; rw [Category.assoc, pullback.lift_fst, Category.assoc,
          pullback.lift_fst, reassoc_of% h1f])
        (by dsimp [m]; rw [Category.assoc, pullback.lift_snd, reassoc_of% h1s,
          pullback.lift_fst, ← Category.assoc])
        (by dsimp [m, mg]; rw [Category.assoc, pullback.lift_fst, reassoc_of% h3f,
          gmMul_comp_map, Category.assoc])
        (by dsimp [m]; rw [Category.assoc, pullback.lift_snd, Category.assoc,
          pullback.lift_snd, reassoc_of% h3s])
      simpa [m, Category.assoc] using hres
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        reassoc_of% h1s, pullback.lift_snd, reassoc_of% h3s]

private lemma isBaseChange_baseChangeGmAction {R S : CommRingCat.{0}} (φ : R ⟶ S)
    {X : Scheme.{0}} {pX : X ⟶ Spec R} (act : GmAction R X pX) :
    IsBaseChangeAction φ act (baseChangeGmAction φ act) := by
  intro T uS uR h1 h2
  dsimp [baseChangeGmAction]
  rw [pullback.lift_fst]
  have hu : uS ≫ pullback.map (gmStruct S) (pullback.snd pX (Spec.map φ)) (gmStruct R) pX
      (gmMap φ) (pullback.fst pX (Spec.map φ)) (Spec.map φ)
      (gmMap_comp_struct φ) pullback.condition.symm = uR := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h1]
    · rw [Category.assoc, pullback.lift_snd, h2]
  rw [← Category.assoc, hu]

/-! ### Section 2: Counterexample rings `A0 = ℤ[w]/(2w)` and `A = A0[x, y]` -/

private def A0 : Type := Polynomial ℤ ⧸ Ideal.span {(2 : Polynomial ℤ) * Polynomial.X}

private noncomputable instance : CommRing A0 :=
  Ideal.Quotient.commRing (Ideal.span {(2 : Polynomial ℤ) * Polynomial.X})

private noncomputable def mkA0 : Polynomial ℤ →+* A0 :=
  Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ) * Polynomial.X})

private lemma mkA0_surjective : Function.Surjective mkA0 :=
  Ideal.Quotient.mk_surjective

private noncomputable def w0 : A0 := mkA0 Polynomial.X

private lemma two_mul_w0 : (2 : A0) * w0 = 0 := by
  change mkA0 (2 * Polynomial.X) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private noncomputable def ev0 : A0 →+* ℤ :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp)

private noncomputable def mod2 : A0 →+* Polynomial (ZMod 2) :=
  Ideal.Quotient.lift _ (Polynomial.mapRingHom (Int.castRingHom (ZMod 2))) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp only [map_mul, map_ofNat]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_ofNat]; simp; rfl
    rw [h2, zero_mul, zero_mul])

@[simp] private lemma ev0_w0 : ev0 w0 = 0 := by
  change Polynomial.eval 0 Polynomial.X = 0
  simp

@[simp] private lemma mod2_w0 : mod2 w0 = Polynomial.X := by
  change Polynomial.map (Int.castRingHom (ZMod 2)) Polynomial.X = Polynomial.X
  simp

private lemma eq_zero_of_ev0_of_mod2 {a : A0} (h0 : ev0 a = 0) (h2 : mod2 a = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := mkA0_surjective a
  change Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ) * Polynomial.X}) p =
    (0 : Polynomial ℤ ⧸ Ideal.span {(2 : Polynomial ℤ) * Polynomial.X})
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hp0 : p.coeff 0 = 0 := by
    have : p.eval 0 = 0 := h0
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at this
  have hp2 : ∀ n : ℕ, (2 : ℤ) ∣ p.coeff n := by
    intro n
    have hn : (Polynomial.map (Int.castRingHom (ZMod 2)) p).coeff n = 0 := by
      rw [show Polynomial.map (Int.castRingHom (ZMod 2)) p = 0 from h2]
      simp
    rw [Polynomial.coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
    exact hn
  let q : Polynomial ℤ :=
    ∑ i ∈ Finset.range p.natDegree, Polynomial.monomial i (p.coeff (i + 1) / 2)
  refine ⟨q, ?_⟩
  ext n
  cases n with
  | zero => simp [hp0]
  | succ k =>
    rw [mul_assoc, ← Polynomial.C_ofNat 2, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < p.natDegree
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        exact (Int.mul_ediv_cancel' (hp2 (k + 1))).symm
      · intro b _ hbk; simp [hbk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb
        have hbk : b ≠ k := by rw [Finset.mem_range] at hb; omega
        simp [hbk]

private instance : _root_.IsReduced A0 where
  eq_zero a ha := by
    rcases ha with ⟨n, hn⟩
    apply eq_zero_of_ev0_of_mod2
    · have : (ev0 a) ^ n = 0 := by rw [← map_pow, hn, map_zero]
      exact eq_zero_of_pow_eq_zero this
    · have : (mod2 a) ^ n = 0 := by rw [← map_pow, hn, map_zero]
      exact eq_zero_of_pow_eq_zero this

private instance : Algebra.FiniteType ℤ A0 :=
  Algebra.FiniteType.of_surjective
    ({ toRingHom := mkA0
       commutes' := fun n => by
         change mkA0 (algebraMap ℤ (Polynomial ℤ) n) = algebraMap ℤ A0 n
         rw [eq_intCast, eq_intCast, map_intCast] } : Polynomial ℤ →ₐ[ℤ] A0)
    mkA0_surjective

private abbrev A : Type := MvPolynomial (Fin 2) A0

private noncomputable def xA : A := MvPolynomial.X 0
private noncomputable def yA : A := MvPolynomial.X 1
private noncomputable def wA : A := MvPolynomial.C w0

private instance : Algebra.FiniteType ℤ A :=
  Algebra.FiniteType.trans (R := ℤ) (S := A0) (A := A) inferInstance inferInstance

private noncomputable abbrev ZCat : CommRingCat.{0} := CommRingCat.of ℤ
private noncomputable abbrev CCat : CommRingCat.{0} := CommRingCat.of ℂ
private noncomputable abbrev A0Cat : CommRingCat.{0} := CommRingCat.of A0
private noncomputable abbrev ACat : CommRingCat.{0} := CommRingCat.of A

private noncomputable abbrev phiZC : ZCat ⟶ CCat :=
  CommRingCat.ofHom (algebraMap ℤ ℂ)

private lemma phiZC_inj : Function.Injective phiZC := by
  intro a b h
  exact Int.cast_injective h

private lemma phiZC_flat : RingHom.Flat phiZC.hom := by
  change RingHom.Flat (algebraMap ℤ ℂ)
  rw [RingHom.flat_algebraMap_iff]
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-! ### Section 3: Schemes `Y = Spec A0`, `W = Spec A`, `X = D(x) ∪ D(y) ∪ D(w)` -/

private noncomputable abbrev YSch : Scheme.{0} := Spec A0Cat
private noncomputable abbrev WSch : Scheme.{0} := Spec ACat

private noncomputable abbrev pY : YSch ⟶ Spec ZCat :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ A0))

private noncomputable abbrev pW : WSch ⟶ Spec ZCat :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ A))

private noncomputable def piW : WSch ⟶ YSch :=
  Spec.map (CommRingCat.ofHom (R := A0Cat) (S := ACat) MvPolynomial.C)

private noncomputable def UX : WSch.Opens :=
  PrimeSpectrum.basicOpen xA ⊔ PrimeSpectrum.basicOpen yA ⊔ PrimeSpectrum.basicOpen wA

private noncomputable abbrev XSch : Scheme.{0} := UX.toScheme

private noncomputable abbrev pX : XSch ⟶ Spec ZCat := UX.ι ≫ pW

private noncomputable def piX : XSch ⟶ YSch := UX.ι ≫ piW

private noncomputable def secW : YSch ⟶ WSch :=
  Spec.map (CommRingCat.ofHom (R := ACat) (S := A0Cat) (MvPolynomial.eval ![1, 0]))

private lemma secW_range : Set.range secW.base ⊆ Set.range UX.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨q, rfl⟩
  left; left
  change xA ∉ Ideal.comap (MvPolynomial.eval ![1, 0]) q.asIdeal
  intro hx
  have h1 : (1 : A0) ∈ q.asIdeal := by simpa [xA] using hx
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private noncomputable def secX : YSch ⟶ XSch :=
  IsOpenImmersion.lift UX.ι secW secW_range

private lemma secX_comp_piX : secX ≫ piX = 𝟙 YSch := by
  dsimp [secX, piX]
  rw [IsOpenImmersion.lift_fac_assoc, secW, piW, ← Spec.map_comp]
  have h : CommRingCat.ofHom (R := A0Cat) (S := ACat) MvPolynomial.C ≫
      CommRingCat.ofHom (R := ACat) (S := A0Cat) (MvPolynomial.eval ![1, 0]) = 𝟙 A0Cat := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp
  rw [h, Spec.map_id]

private lemma piX_over_base : piX ≫ pY = pX := by
  dsimp [piX, piW]
  rw [Category.assoc, ← Spec.map_comp]
  rfl

private instance : CompactSpace XSch := by
  rw [← isCompact_univ_iff]
  have hcomp : IsCompact (UX : Set WSch) := by
    change IsCompact (((PrimeSpectrum.basicOpen xA : Set (PrimeSpectrum A)) ∪
      (PrimeSpectrum.basicOpen yA : Set (PrimeSpectrum A))) ∪
      (PrimeSpectrum.basicOpen wA : Set (PrimeSpectrum A)))
    exact ((PrimeSpectrum.isCompact_basicOpen xA).union
      (PrimeSpectrum.isCompact_basicOpen yA)).union
      (PrimeSpectrum.isCompact_basicOpen wA)
  rw [UX.ι.isOpenEmbedding.isInducing.isCompact_iff, Set.image_univ, Scheme.Opens.range_ι]
  exact hcomp

private instance : XSch.IsQuasiAffine :=
  Scheme.IsQuasiAffine.of_isImmersion UX.ι

private instance : IsSeparated pX := inferInstance

private instance : LocallyOfFiniteType pW := by
  dsimp only [pW]
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (algebraMap ℤ A)
  rw [RingHom.finiteType_algebraMap]
  infer_instance

private instance : LocallyOfFiniteType pX := inferInstance

private instance : QuasiCompact pX := by
  have : QuasiCompact (terminal.from XSch) := (compactSpace_iff_quasiCompact XSch).mp inferInstance
  let e : ⊤_ Scheme.{0} ≅ Spec ZCat := terminalIsTerminal.uniqueUpToIso specZIsTerminal
  have hpX : pX = terminal.from XSch ≫ e.hom := specZIsTerminal.hom_ext _ _
  rw [hpX]
  infer_instance

/-! ### Section 4: `𝔾_m` action on `W = Spec A` and `X = UX.toScheme` -/

private noncomputable def coactA : A →+* (LaurentPolynomial ℤ) ⊗[ℤ] A :=
  MvPolynomial.eval₂Hom
    ((Algebra.TensorProduct.includeRight.toRingHom).comp (MvPolynomial.C : A0 →+* A))
    ![LaurentPolynomial.T 1 ⊗ₜ[ℤ] xA, LaurentPolynomial.T 1 ⊗ₜ[ℤ] yA]

@[simp] private lemma coactA_C (a : A0) : coactA (MvPolynomial.C a) = 1 ⊗ₜ[ℤ] MvPolynomial.C a := by
  simp [coactA]

@[simp] private lemma coactA_xA : coactA xA = LaurentPolynomial.T 1 ⊗ₜ[ℤ] xA := by
  simp [coactA, xA]

@[simp] private lemma coactA_yA : coactA yA = LaurentPolynomial.T 1 ⊗ₜ[ℤ] yA := by
  simp [coactA, yA]

private noncomputable def actW_hom : pullback (gmStruct ZCat) pW ⟶ WSch :=
  (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom ≫
    Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
      coactA)

private lemma actW_over_base :
    actW_hom ≫ pW = pullback.snd (gmStruct ZCat) pW ≫ pW := by
  dsimp [actW_hom]
  rw [Category.assoc, ← Spec.map_comp]
  have h1 : CommRingCat.ofHom (R := ZCat) (S := ACat) (algebraMap ℤ A) ≫
      CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) coactA =
      CommRingCat.ofHom (R := ZCat) (S := ACat) (algebraMap ℤ A) ≫
        CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
            A →+* LaurentPolynomial ℤ ⊗[ℤ] A) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro n; simp
  rw [h1, Spec.map_comp, ← Category.assoc, pullbackSpecIso_hom_snd]

private lemma actW_comp_piW :
    actW_hom ≫ piW = pullback.snd (gmStruct ZCat) pW ≫ piW := by
  dsimp [actW_hom, piW]
  rw [Category.assoc, ← Spec.map_comp]
  have h1 : CommRingCat.ofHom (R := A0Cat) (S := ACat) MvPolynomial.C ≫
      CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) coactA =
      CommRingCat.ofHom (R := A0Cat) (S := ACat) MvPolynomial.C ≫
        CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
            A →+* LaurentPolynomial ℤ ⊗[ℤ] A) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp
  rw [h1, Spec.map_comp, ← Category.assoc, pullbackSpecIso_hom_snd]

private lemma spec_hom_ext_inv {T : Scheme.{0}} {R : CommRingCat.{0}} {f1 f2 : T ⟶ Spec R}
    (h : ((Scheme.ΓSpecIso R).inv ≫ f1.appTop).hom =
      ((Scheme.ΓSpecIso R).inv ≫ f2.appTop).hom) : f1 = f2 := by
  apply ext_of_isAffine
  exact (cancel_epi (Scheme.ΓSpecIso R).inv).mp (CommRingCat.hom_ext h)

private lemma spec_map_comp_inv {T : Scheme.{0}} {R S : CommRingCat.{0}}
    (v : T ⟶ Spec S) (φ : R ⟶ S) (r : R) :
    ((Scheme.ΓSpecIso R).inv ≫ (v ≫ Spec.map φ).appTop).hom r =
      ((Scheme.ΓSpecIso S).inv ≫ v.appTop).hom (φ.hom r) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (v ≫ Spec.map φ).appTop =
      φ ≫ (Scheme.ΓSpecIso S).inv ≫ v.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  exact congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom h)) r

private noncomputable def actW : GmAction ZCat WSch pW where
  act := actW_hom
  over_base := actW_over_base
  act_one u hu1 hu2 := by
    let counitAlg : LaurentPolynomial ℤ ⊗[ℤ] A →ₐ[ℤ] A :=
      Algebra.TensorProduct.lift
        { toRingHom := (algebraMap ℤ A).comp
            (↑(Bialgebra.counitAlgHom ℤ (LaurentPolynomial ℤ)) : LaurentPolynomial ℤ →+* ℤ)
          commutes' := fun (n : ℤ) => by
            change (algebraMap ℤ A) ((Bialgebra.counitAlgHom ℤ _) (algebraMap ℤ _ n)) =
              algebraMap ℤ A n
            rw [AlgHom.commutes]; rfl }
        (AlgHom.id ℤ A) (fun _ _ => Commute.all _ _)
    let counitLift : LaurentPolynomial ℤ ⊗[ℤ] A →+* A := counitAlg.toRingHom
    have hcounit_tmul : ∀ (t : LaurentPolynomial ℤ) (a : A),
        counitLift (t ⊗ₜ[ℤ] a) = (algebraMap ℤ A) ((Bialgebra.counitAlgHom ℤ _) t) * a := by
      intro t a
      change counitAlg (t ⊗ₜ[ℤ] a) = _
      rw [Algebra.TensorProduct.lift_tmul]; rfl
    have hcomp : u ≫ (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom =
        Spec.map (CommRingCat.ofHom (R := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) (S := ACat)
          counitLift) := by
      rw [← Iso.eq_comp_inv]
      apply pullback.hom_ext
      · rw [Category.assoc, pullbackSpecIso_inv_fst, hu1, gmUnit, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro t
        change (algebraMap ℤ A) ((Bialgebra.counitAlgHom ℤ _) t) = counitLift (t ⊗ₜ[ℤ] 1)
        rw [hcounit_tmul, mul_one]
      · rw [Category.assoc, pullbackSpecIso_inv_snd, hu2, ← Spec.map_comp]
        have h : CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
            (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
              A →+* LaurentPolynomial ℤ ⊗[ℤ] A) ≫
            CommRingCat.ofHom (R := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) (S := ACat)
              counitLift = 𝟙 ACat := by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro a
          change counitLift (1 ⊗ₜ[ℤ] a) = a
          rw [hcounit_tmul, map_one, map_one, one_mul]
        rw [h, Spec.map_id]
    dsimp [actW_hom]
    rw [reassoc_of% hcomp, ← Spec.map_comp]
    have h : CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
        coactA ≫
        CommRingCat.ofHom (R := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) (S := ACat)
          counitLift = 𝟙 ACat := by
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change counitLift (coactA (MvPolynomial.C a)) = MvPolynomial.C a
        rw [coactA_C, hcounit_tmul, map_one, map_one, one_mul]
      · intro i; fin_cases i
        · change counitLift (coactA xA) = xA
          rw [coactA_xA, hcounit_tmul, counit_T, map_one, one_mul]
        · change counitLift (coactA yA) = yA
          rw [coactA_yA, hcounit_tmul, counit_T, map_one, one_mul]
    rw [h, Spec.map_id]
  act_mul T g12 u1 u2 u3 h2f h1f h1s h3f h3s := by
    apply spec_hom_ext_inv
    let gApp (g : T ⟶ Gm ZCat) : LaurentPolynomial ℤ →+* Γ(T, ⊤) :=
      ((Scheme.ΓSpecIso (GmRing ZCat)).inv ≫ g.appTop).hom
    let xApp (x : T ⟶ WSch) : A →+* Γ(T, ⊤) :=
      ((Scheme.ΓSpecIso ACat).inv ≫ x.appTop).hom
    have hact_app : ∀ (u : T ⟶ pullback (gmStruct ZCat) pW),
        xApp (u ≫ actW_hom) =
          MvPolynomial.eval₂Hom
            ((xApp (u ≫ pullback.snd _ _)).comp MvPolynomial.C)
            ![gApp (u ≫ pullback.fst _ _) (LaurentPolynomial.T 1) *
                xApp (u ≫ pullback.snd _ _) xA,
              gApp (u ≫ pullback.fst _ _) (LaurentPolynomial.T 1) *
                xApp (u ≫ pullback.snd _ _) yA] := by
      intro u
      let v : T ⟶ Spec (CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) :=
        u ≫ (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom
      let vApp : LaurentPolynomial ℤ ⊗[ℤ] A →+* Γ(T, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))).inv ≫ v.appTop).hom
      have hvL : ∀ t : LaurentPolynomial ℤ, vApp (t ⊗ₜ[ℤ] 1) = gApp (u ≫ pullback.fst _ _) t := by
        intro t
        have h1 : u ≫ pullback.fst _ _ =
            v ≫ Spec.map (CommRingCat.ofHom (R := GmRing ZCat)
              (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
              Algebra.TensorProduct.includeLeftRingHom) := by
          dsimp [v]; rw [Category.assoc, pullbackSpecIso_hom_fst]
        rw [h1]
        exact (spec_map_comp_inv v (CommRingCat.ofHom (R := GmRing ZCat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          Algebra.TensorProduct.includeLeftRingHom) t).symm
      have hvR : ∀ a : A, vApp (1 ⊗ₜ[ℤ] a) = xApp (u ≫ pullback.snd _ _) a := by
        intro a
        have h1 : u ≫ pullback.snd _ _ =
            v ≫ Spec.map (CommRingCat.ofHom (R := ACat)
              (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
              (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
                A →+* LaurentPolynomial ℤ ⊗[ℤ] A)) := by
          dsimp [v]; rw [Category.assoc, pullbackSpecIso_hom_snd]
        rw [h1]
        exact (spec_map_comp_inv v (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
            A →+* LaurentPolynomial ℤ ⊗[ℤ] A)) a).symm
      have hv_act : ∀ a : A, xApp (u ≫ actW_hom) a = vApp (coactA a) := by
        intro a
        have h1 : u ≫ actW_hom =
            v ≫ Spec.map (CommRingCat.ofHom (R := ACat)
              (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) coactA) := by
          dsimp [actW_hom, v]; rw [Category.assoc]
        rw [h1]
        exact spec_map_comp_inv v (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) coactA) a
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [hv_act, coactA_C, hvR]; simp
      · intro i; fin_cases i
        · change xApp (u ≫ actW_hom) xA = _
          rw [hv_act, coactA_xA, ← mul_one (LaurentPolynomial.T 1),
            ← one_mul xA, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hvL, hvR]
          simp
        · change xApp (u ≫ actW_hom) yA = _
          rw [hv_act, coactA_yA, ← mul_one (LaurentPolynomial.T 1),
            ← one_mul yA, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hvL, hvR]
          simp
    have hmul_T : gApp (g12 ≫ gmMul ZCat) (LaurentPolynomial.T 1) =
        gApp (g12 ≫ pullback.fst _ _) (LaurentPolynomial.T 1) *
          gApp (g12 ≫ pullback.snd _ _) (LaurentPolynomial.T 1) := by
      let vg : T ⟶ Spec (CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ)) :=
        g12 ≫ (pullbackSpecIso ℤ (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)).hom
      let vgApp : LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ →+* Γ(T, ⊤) :=
        ((Scheme.ΓSpecIso _).inv ≫ vg.appTop).hom
      have hL : ∀ t, vgApp (t ⊗ₜ[ℤ] 1) = gApp (g12 ≫ pullback.fst _ _) t := by
        intro t
        have h1 : g12 ≫ pullback.fst _ _ =
            vg ≫ Spec.map (CommRingCat.ofHom (R := GmRing ZCat)
              (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ))
              Algebra.TensorProduct.includeLeftRingHom) := by
          dsimp [vg]; rw [Category.assoc, pullbackSpecIso_hom_fst]
        rw [h1]; exact (spec_map_comp_inv vg (CommRingCat.ofHom (R := GmRing ZCat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ))
          Algebra.TensorProduct.includeLeftRingHom) t).symm
      have hR : ∀ t, vgApp (1 ⊗ₜ[ℤ] t) = gApp (g12 ≫ pullback.snd _ _) t := by
        intro t
        have h1 : g12 ≫ pullback.snd _ _ =
            vg ≫ Spec.map (CommRingCat.ofHom (R := GmRing ZCat)
              (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ))
              (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ)
                (B := LaurentPolynomial ℤ)) :
                LaurentPolynomial ℤ →+* LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ)) := by
          dsimp [vg]; rw [Category.assoc, pullbackSpecIso_hom_snd]
        rw [h1]; exact (spec_map_comp_inv vg (CommRingCat.ofHom (R := GmRing ZCat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ)
            (B := LaurentPolynomial ℤ)) :
            LaurentPolynomial ℤ →+* LaurentPolynomial ℤ ⊗[ℤ] LaurentPolynomial ℤ)) t).symm
      have hM : gApp (g12 ≫ gmMul ZCat) (LaurentPolynomial.T 1) =
          vgApp ((Bialgebra.comulAlgHom ℤ (LaurentPolynomial ℤ)) (LaurentPolynomial.T 1)) := by
        have h1 : g12 ≫ gmMul ZCat =
            vg ≫ Spec.map (CommRingCat.ofHom
              (Bialgebra.comulAlgHom ℤ (LaurentPolynomial ℤ)).toRingHom) := by
          dsimp [gmMul, vg]; rw [Category.assoc]
        rw [h1]; exact spec_map_comp_inv vg _ _
      rw [hM, comul_T,
        show (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] LaurentPolynomial.T 1 =
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ)) *
          ((1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)) from by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
        map_mul, hL, hR]
    change xApp (u1 ≫ actW_hom) = xApp (u3 ≫ actW_hom)
    rw [hact_app u1, hact_app u3]
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, h1s, h3s]
      rw [hact_app u2]; simp
    · intro i; fin_cases i
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) =
          MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)
        simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, h1f, h1s, h3f, h3s, hmul_T]
        rw [hact_app u2]
        simp only [xA, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, h2f, mul_assoc]
      · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) =
          MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)
        simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
          h1f, h1s, h3f, h3s, hmul_T]
        rw [hact_app u2]
        simp only [yA, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
          h2f, mul_assoc]

private lemma actW_maps_UX :
    Set.range ((pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
        (by simp) (by simp) ≫ actW_hom).base) ⊆ Set.range UX.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨q, rfl⟩
  let m := pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
    (by simp) (by simp)
  let v := (m ≫ (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom).base q
  have hmem_snd : ((pullback.snd (gmStruct ZCat) pX ≫ UX.ι).base q) ∈ (UX : Set WSch) :=
    ((pullback.snd (gmStruct ZCat) pX).base q).2
  have hv_snd : (Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
      (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
        A →+* LaurentPolynomial ℤ ⊗[ℤ] A))).base v =
      (pullback.snd (gmStruct ZCat) pX ≫ UX.ι).base q := by
    have h1 : m ≫ (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom ≫
        Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
            A →+* LaurentPolynomial ℤ ⊗[ℤ] A)) =
        pullback.snd (gmStruct ZCat) pX ≫ UX.ι := by
      rw [pullbackSpecIso_hom_snd]; exact pullback.lift_snd _ _ _
    exact congr_arg (fun f => f.base q) h1
  have hv_act : (m ≫ actW_hom).base q =
      (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) coactA)).base v := rfl
  rw [hv_act]
  rw [← hv_snd] at hmem_snd
  have hT_unit : IsUnit ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (1 : A)) := by
    refine ⟨⟨(LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) ⊗ₜ[ℤ] 1,
      (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) ⊗ₜ[ℤ] 1, ?_, ?_⟩, rfl⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add]
      simp [Algebra.TensorProduct.one_def]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add]
      simp [Algebra.TensorProduct.one_def]
  rcases hmem_snd with (hx | hy) | hw
  · left; left
    change coactA xA ∉ v.asIdeal
    rw [coactA_xA, ← mul_one (LaurentPolynomial.T 1), ← one_mul xA,
      ← Algebra.TensorProduct.tmul_mul_tmul]
    intro hmem
    rcases v.isPrime.mem_or_mem hmem with hT | hx'
    · exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hT hT_unit)
    · exact hx hx'
  · left; right
    change coactA yA ∉ v.asIdeal
    rw [coactA_yA, ← mul_one (LaurentPolynomial.T 1), ← one_mul yA,
      ← Algebra.TensorProduct.tmul_mul_tmul]
    intro hmem
    rcases v.isPrime.mem_or_mem hmem with hT | hy'
    · exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hT hT_unit)
    · exact hy hy'
  · right
    change coactA wA ∉ v.asIdeal
    rw [wA, coactA_C]
    exact hw

private noncomputable def actX_hom : pullback (gmStruct ZCat) pX ⟶ XSch :=
  IsOpenImmersion.lift UX.ι
    (pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
      (by simp) (by simp) ≫ actW_hom)
    actW_maps_UX

private lemma actX_hom_comp_ι :
    actX_hom ≫ UX.ι =
      pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
        (by simp) (by simp) ≫ actW_hom :=
  IsOpenImmersion.lift_fac _ _ _

private noncomputable def actX : GmAction ZCat XSch pX where
  act := actX_hom
  over_base := by
    rw [← Category.assoc, actX_hom_comp_ι, Category.assoc, actW_over_base,
      pullback.lift_snd_assoc, Category.assoc]
  act_one u hu1 hu2 := by
    apply (cancel_mono UX.ι).mp
    rw [Category.assoc, actX_hom_comp_ι]
    let m := pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
      (by simp) (by simp)
    let v : WSch ⟶ pullback (gmStruct ZCat) pW :=
      pullback.lift (pW ≫ gmUnit ZCat) (𝟙 WSch)
        (by rw [Category.assoc, gmUnit_comp_struct, Category.comp_id, Category.id_comp])
    have hu : u ≫ m = UX.ι ≫ v := by
      apply pullback.hom_ext
      · dsimp [m, v]
        rw [Category.assoc, pullback.lift_fst, Category.comp_id, hu1, Category.assoc,
          Category.assoc, pullback.lift_fst]
      · dsimp [m, v]
        rw [Category.assoc, pullback.lift_snd, reassoc_of% hu2, Category.assoc,
          pullback.lift_snd, Category.comp_id]
    have hv : v ≫ actW_hom = 𝟙 WSch :=
      actW.act_one v (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [show 𝟙 XSch ≫ UX.ι = UX.ι from Category.id_comp UX.ι]
    change (u ≫ m) ≫ actW_hom = UX.ι
    rw [hu, Category.assoc, hv, Category.comp_id]
  act_mul T g12 u1 u2 u3 h2f h1f h1s h3f h3s := by
    rw [← cancel_mono UX.ι, Category.assoc, Category.assoc, actX_hom_comp_ι]
    let m := pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
      (by simp) (by simp)
    have hres : (u1 ≫ m) ≫ actW_hom = (u3 ≫ m) ≫ actW_hom :=
      actW.act_mul T g12 (u1 ≫ m) (u2 ≫ m) (u3 ≫ m)
        (by dsimp [m]; rw [Category.assoc, pullback.lift_fst, Category.comp_id, h2f])
        (by dsimp [m]; rw [Category.assoc, pullback.lift_fst, Category.comp_id, h1f])
        (by
          change (u1 ≫ m) ≫ pullback.snd _ _ = (u2 ≫ m) ≫ actW_hom
          dsimp [m]
          rw [Category.assoc, pullback.lift_snd, reassoc_of% h1s, actX_hom_comp_ι,
            ← Category.assoc])
        (by dsimp [m]; rw [Category.assoc, pullback.lift_fst, Category.comp_id, h3f])
        (by dsimp [m]; rw [Category.assoc, pullback.lift_snd, Category.assoc,
          pullback.lift_snd, reassoc_of% h3s])
    simpa [m, Category.assoc] using hres

private lemma piX_invariant :
    actX.act ≫ piX = pullback.snd (gmStruct ZCat) pX ≫ piX := by
  dsimp [actX, piX]
  rw [← Category.assoc, actX_hom_comp_ι, Category.assoc, actW_comp_piW,
    pullback.lift_snd_assoc, Category.assoc]

/-! ### Section 5: Base change to `ℂ` — `Y_φ ≅ Spec ℂ` -/

private noncomputable def evalA0C : A0 ⊗[ℤ] ℂ →+* ℂ :=
  (Algebra.TensorProduct.lift
    { toRingHom := (Int.castRingHom ℂ).comp ev0
      commutes' := fun (n : ℤ) => by
        change ((ev0 (algebraMap ℤ A0 n) : ℂ)) = (n : ℂ)
        rw [eq_intCast, map_intCast, Int.cast_id] }
    (AlgHom.id ℤ ℂ) (fun _ _ => Commute.all _ _)).toRingHom

private lemma evalA0C_comp_includeRight :
    evalA0C.comp (Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom =
      RingHom.id ℂ := by
  ext z; simp [evalA0C]

private lemma includeRight_comp_evalA0C :
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom.comp evalA0C =
      RingHom.id (A0 ⊗[ℤ] ℂ) := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, RingHom.id_apply] at ha hb ⊢
    rw [ha, hb]
  | tmul a z =>
    obtain ⟨p, rfl⟩ := mkA0_surjective a
    have hlhs : ((Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom.comp
        evalA0C) (mkA0 p ⊗ₜ[ℤ] z) = (1 : A0) ⊗ₜ[ℤ] ((ev0 (mkA0 p) : ℂ) * z) := by
      simp [evalA0C]
    change ((Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom.comp
        evalA0C) (mkA0 p ⊗ₜ[ℤ] z) = mkA0 p ⊗ₜ[ℤ] z
    rw [hlhs]
    have hp : mkA0 p ⊗ₜ[ℤ] z = (ev0 (mkA0 p) : A0) ⊗ₜ[ℤ] z := by
      have hp_decomp : mkA0 p = (ev0 (mkA0 p) : A0) +
          w0 * mkA0 (∑ i ∈ Finset.range p.natDegree, Polynomial.monomial i (p.coeff (i + 1))) := by
        have hev : ev0 (mkA0 p) = p.coeff 0 := by
          change p.eval 0 = p.coeff 0
          exact (Polynomial.coeff_zero_eq_eval_zero p).symm
        rw [hev]
        change mkA0 p = mkA0 (Polynomial.C (p.coeff 0)) +
          mkA0 Polynomial.X * mkA0 (∑ i ∈ Finset.range p.natDegree,
            Polynomial.monomial i (p.coeff (i + 1)))
        rw [← map_mul, ← map_add]
        congr 1
        ext n
        cases n with
        | zero => simp
        | succ k =>
          rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hk : k < p.natDegree
          · rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [hbk]
            · intro h; exact absurd (Finset.mem_range.mpr hk) h
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · intro b hb
              have hbk : b ≠ k := by rw [Finset.mem_range] at hb; omega
              simp [hbk]
      conv_lhs => rw [hp_decomp]
      rw [TensorProduct.add_tmul]
      have hmul : (w0 * mkA0 (∑ i ∈ Finset.range p.natDegree,
          Polynomial.monomial i (p.coeff (i + 1)))) ⊗ₜ[ℤ] z = 0 := by
        have h2 : z = (2 : ℤ) • (z / 2) := by rw [zsmul_eq_mul, Int.cast_ofNat]; ring
        rw [h2, ← TensorProduct.smul_tmul]
        have hz2 : (2 : ℤ) • (w0 * mkA0 (∑ i ∈ Finset.range p.natDegree,
            Polynomial.monomial i (p.coeff (i + 1)))) = 0 := by
          rw [zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc, two_mul_w0, zero_mul]
        rw [hz2, TensorProduct.zero_tmul]
      rw [hmul, add_zero]
    rw [hp]
    have hsmul : (ev0 (mkA0 p) : A0) ⊗ₜ[ℤ] z = (1 : A0) ⊗ₜ[ℤ] ((ev0 (mkA0 p) : ℂ) * z) := by
      rw [show (ev0 (mkA0 p) : A0) = (ev0 (mkA0 p)) • (1 : A0) from by simp,
        TensorProduct.smul_tmul, zsmul_eq_mul]
    exact hsmul.symm

private lemma isIso_pY_baseChange : IsIso (pullback.snd pY (Spec.map phiZC)) := by
  have h1 : pullback.snd pY (Spec.map phiZC) =
      (pullbackSpecIso ℤ A0 ℂ).hom ≫
        Spec.map (CommRingCat.ofHom (R := CCat) (S := CommRingCat.of (A0 ⊗[ℤ] ℂ))
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom) :=
    (pullbackSpecIso_hom_snd ℤ A0 ℂ).symm
  rw [h1]
  have hiso : IsIso (CommRingCat.ofHom (R := CCat) (S := CommRingCat.of (A0 ⊗[ℤ] ℂ))
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom) := by
    refine ⟨⟨CommRingCat.ofHom (R := CommRingCat.of (A0 ⊗[ℤ] ℂ)) (S := CCat) evalA0C, ?_, ?_⟩⟩
    · apply CommRingCat.hom_ext; exact evalA0C_comp_includeRight
    · apply CommRingCat.hom_ext; exact includeRight_comp_evalA0C
  infer_instance

/-! ### Section 6: Projective line `ℙ¹_ℂ` via 2-chart gluing -/

private noncomputable abbrev CPolyCat : CommRingCat.{0} := CommRingCat.of (Polynomial ℂ)
private noncomputable abbrev CLaurCat : CommRingCat.{0} := CommRingCat.of (LaurentPolynomial ℂ)

private noncomputable def toLaurSpec : Spec CLaurCat ⟶ Spec CPolyCat :=
  Spec.map (CommRingCat.ofHom (R := CPolyCat) (S := CLaurCat) Polynomial.toLaurent)

private instance : IsOpenImmersion toLaurSpec := by
  dsimp [toLaurSpec]
  exact IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial ℂ)

private noncomputable def invLaurHom : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ :=
  LaurentPolynomial.eval₂ (algebraMap ℂ (LaurentPolynomial ℂ))
    ((LaurentPolynomial.isUnit_T (-1 : ℤ)).unit)

private lemma invLaurHom_comp : invLaurHom.comp invLaurHom = RingHom.id _ := by
  apply laurent_ringHom_ext
  · intro c
    change invLaurHom (invLaurHom (LaurentPolynomial.C c)) = LaurentPolynomial.C c
    have hC : invLaurHom (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
      dsimp [invLaurHom]
      rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.C_eq_algebraMap]
    rw [hC, hC]
  · simp only [RingHom.comp_apply, RingHom.id_apply, invLaurHom,
      LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec, zpow_neg]
    apply (LaurentPolynomial.isUnit_T (-1 : ℤ)).mul_left_cancel
    have hu : LaurentPolynomial.T (-1 : ℤ) *
        (((LaurentPolynomial.isUnit_T (-1 : ℤ)).unit⁻¹ : (LaurentPolynomial ℂ)ˣ) :
          LaurentPolynomial ℂ) = 1 :=
      (LaurentPolynomial.isUnit_T (-1 : ℤ)).unit.mul_inv
    rw [hu, ← LaurentPolynomial.T_add]; simp

private noncomputable def invSpec : Spec CLaurCat ⟶ Spec CLaurCat :=
  Spec.map (CommRingCat.ofHom (R := CLaurCat) (S := CLaurCat) invLaurHom)

private lemma invSpec_comp : invSpec ≫ invSpec = 𝟙 (Spec CLaurCat) := by
  dsimp [invSpec]
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (R := CLaurCat) (S := CLaurCat) invLaurHom ≫
      CommRingCat.ofHom (R := CLaurCat) (S := CLaurCat) invLaurHom = 𝟙 CLaurCat := by
    apply CommRingCat.hom_ext; exact invLaurHom_comp
  rw [h, Spec.map_id]

private lemma invSpec_comp_assoc {Z : Scheme.{0}} (h : Spec CLaurCat ⟶ Z) :
    invSpec ≫ invSpec ≫ h = h := by
  rw [← Category.assoc, invSpec_comp, Category.id_comp]

private noncomputable abbrev P1V : Bool → Bool → Scheme.{0}
  | false, false => Spec CPolyCat
  | true, true => Spec CPolyCat
  | false, true => Spec CLaurCat
  | true, false => Spec CLaurCat

private noncomputable abbrev P1f : (i j : Bool) → P1V i j ⟶ Spec CPolyCat
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => toLaurSpec
  | true, false => toLaurSpec

private noncomputable abbrev P1t : (i j : Bool) → P1V i j ⟶ P1V j i
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => invSpec
  | true, false => invSpec

private noncomputable def P1t' :
    (i j k : Bool) → pullback (P1f i j) (P1f i k) ⟶ pullback (P1f j k) (P1f j i)
  | false, false, false => 𝟙 _
  | true, true, true => 𝟙 _
  | false, false, true =>
      pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  | true, true, false =>
      pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  | false, true, false =>
      pullback.lift (pullback.fst _ _ ≫ invSpec) (pullback.fst _ _ ≫ invSpec) rfl
  | true, false, true =>
      pullback.lift (pullback.fst _ _ ≫ invSpec) (pullback.fst _ _ ≫ invSpec) rfl
  | false, true, true =>
      pullback.lift (pullback.fst _ _ ≫ invSpec ≫ toLaurSpec)
        (pullback.fst _ _ ≫ invSpec) (by rw [Category.comp_id, Category.assoc])
  | true, false, false =>
      pullback.lift (pullback.fst _ _ ≫ invSpec ≫ toLaurSpec)
        (pullback.fst _ _ ≫ invSpec) (by rw [Category.comp_id, Category.assoc])

private noncomputable def P1GlueData : Scheme.GlueData.{0} where
  J := Bool
  U _ := Spec CPolyCat
  V p := P1V p.1 p.2
  f i j := P1f i j
  f_id i := by cases i <;> infer_instance
  f_open i j := by cases i <;> cases j <;> infer_instance
  f_mono i j := by cases i <;> cases j <;> infer_instance
  t i j := P1t i j
  t_id i := by cases i <;> rfl
  t' i j k := P1t' i j k
  t_fac i j k := by
    cases i <;> cases j <;> cases k
    · dsimp [P1t', P1t, P1f]
      rw [Category.id_comp, Category.comp_id]
      simpa using (pullback.condition (f := 𝟙 (Spec CPolyCat)) (g := 𝟙 (Spec CPolyCat))).symm
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · exact pullback.lift_snd _ _ _
    · dsimp [P1t', P1t, P1f]
      rw [Category.id_comp, Category.comp_id]
      simpa using (pullback.condition (f := 𝟙 (Spec CPolyCat)) (g := 𝟙 (Spec CPolyCat))).symm
  cocycle i j k := by
    cases i <;> cases j <;> cases k
    · simp [P1t']
    · apply pullback.hom_ext
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
        simpa using (pullback.condition (f := 𝟙 (Spec CPolyCat)) (g := toLaurSpec)).symm
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
    · apply pullback.hom_ext
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
        simpa using pullback.condition (f := toLaurSpec) (g := 𝟙 (Spec CPolyCat))
    · apply pullback.hom_ext
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
        rw [← cancel_mono toLaurSpec]
        exact pullback.condition
    · apply pullback.hom_ext
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
        rw [← cancel_mono toLaurSpec]
        exact pullback.condition
    · apply pullback.hom_ext
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
        simpa using pullback.condition (f := toLaurSpec) (g := 𝟙 (Spec CPolyCat))
    · apply pullback.hom_ext
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
        simpa using (pullback.condition (f := 𝟙 (Spec CPolyCat)) (g := toLaurSpec)).symm
      · simp only [P1t', Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp,
          invSpec_comp, invSpec_comp_assoc, Category.comp_id]
    · simp [P1t']

private noncomputable abbrev P1C : Scheme.{0} := P1GlueData.glued

private noncomputable def P1ι (i : Bool) : Spec CPolyCat ⟶ P1C :=
  P1GlueData.ι i

private instance P1ι_isOpenImmersion (i : Bool) : IsOpenImmersion (P1ι i) :=
  P1GlueData.ι_isOpenImmersion i

private lemma P1ι_glue_false_true :
    toLaurSpec ≫ P1ι false = invSpec ≫ toLaurSpec ≫ P1ι true :=
  (P1GlueData.glue_condition false true).symm

private noncomputable def pP1C : P1C ⟶ Spec CCat :=
  Multicoequalizer.desc P1GlueData.diagram _
    (fun _ => Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat)
      (algebraMap ℂ (Polynomial ℂ)))) (by
      rintro ⟨i, j⟩
      cases i <;> cases j
      · rfl
      · change toLaurSpec ≫
            Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ))) =
          (invSpec ≫ toLaurSpec) ≫
            Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ)))
        dsimp only [toLaurSpec, invSpec]
        rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
        change Polynomial.toLaurent (algebraMap ℂ _ c) =
          invLaurHom (Polynomial.toLaurent (algebraMap ℂ _ c))
        rw [← Polynomial.C_eq_algebraMap, Polynomial.toLaurent_C]
        dsimp [invLaurHom]
        rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.C_eq_algebraMap]
      · change toLaurSpec ≫
            Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ))) =
          (invSpec ≫ toLaurSpec) ≫
            Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ)))
        dsimp only [toLaurSpec, invSpec]
        rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
        change Polynomial.toLaurent (algebraMap ℂ _ c) =
          invLaurHom (Polynomial.toLaurent (algebraMap ℂ _ c))
        rw [← Polynomial.C_eq_algebraMap, Polynomial.toLaurent_C]
        dsimp [invLaurHom]
        rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.C_eq_algebraMap]
      · rfl)

private lemma P1ι_comp_pP1C (i : Bool) :
    P1ι i ≫ pP1C =
      Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ))) :=
  Multicoequalizer.π_desc P1GlueData.diagram _ _ _ i

/-! ### Section 7: `ℂ`-fiber `X_φ ⟶ ℙ¹_ℂ` and refutation of base change -/

private noncomputable abbrev AC : Type := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev ACCat : CommRingCat.{0} := CommRingCat.of AC

private noncomputable def xAC : AC := MvPolynomial.X 0
private noncomputable def yAC : AC := MvPolynomial.X 1

private noncomputable def mapAtoAC : A →+* AC :=
  MvPolynomial.map ((Int.castRingHom ℂ).comp ev0)

private noncomputable def evalAC : A ⊗[ℤ] ℂ →+* AC :=
  (Algebra.TensorProduct.lift
    { toRingHom := mapAtoAC
      commutes' := fun (n : ℤ) => by simp [mapAtoAC] }
    { toRingHom := (MvPolynomial.C : ℂ →+* AC)
      commutes' := fun (n : ℤ) => by simp }
    (fun _ _ => Commute.all _ _)).toRingHom

private noncomputable def mapACtoTensor : AC →+* A ⊗[ℤ] ℂ :=
  MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := ℂ)).toRingHom
    ![xA ⊗ₜ[ℤ] 1, yA ⊗ₜ[ℤ] 1]

private lemma mapACtoTensor_comp_evalAC :
    mapACtoTensor.comp evalAC = RingHom.id (A ⊗[ℤ] ℂ) := by
  apply RingHom.ext; intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, RingHom.id_apply] at ha hb ⊢
    rw [ha, hb]
  | tmul a z =>
    simp only [RingHom.comp_apply, RingHom.id_apply]
    have hev : evalAC (a ⊗ₜ[ℤ] z) = mapAtoAC a * MvPolynomial.C z := by
      simp [evalAC]
    rw [hev, map_mul]
    clear hev
    have hz : mapACtoTensor (MvPolynomial.C z) = (1 : A) ⊗ₜ[ℤ] z := by
      simp [mapACtoTensor]
    rw [hz]
    induction a using MvPolynomial.induction_on with
    | C a0 =>
      have h1 : mapAtoAC (MvPolynomial.C a0) = MvPolynomial.C ((ev0 a0 : ℂ)) := by
        simp [mapAtoAC]
      rw [h1]
      simp only [mapACtoTensor, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hA0 := congr_fun (congr_arg DFunLike.coe includeRight_comp_evalA0C) (a0 ⊗ₜ[ℤ] z)
      let fC : A0 ⊗[ℤ] ℂ →+* A ⊗[ℤ] ℂ :=
        (Algebra.TensorProduct.map
          { toRingHom := (MvPolynomial.C : A0 →+* A)
            commutes' := fun (n : ℤ) => by
              change MvPolynomial.C (algebraMap ℤ A0 n) = algebraMap ℤ A n
              rw [eq_intCast, eq_intCast, map_intCast] }
          (AlgHom.id ℤ ℂ)).toRingHom
      have hf := congr_arg fC hA0
      have hfl : fC
          (((Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom.comp
          evalA0C) (a0 ⊗ₜ[ℤ] z)) = (1 : A) ⊗ₜ[ℤ] ((ev0 a0 : ℂ) * z) := by
        simp [fC, evalA0C]
      have hfr : fC (RingHom.id (A0 ⊗[ℤ] ℂ) (a0 ⊗ₜ[ℤ] z)) = MvPolynomial.C a0 ⊗ₜ[ℤ] z := by
        simp [fC]
      rw [hfl, hfr] at hf
      exact hf
    | add p q hp hq =>
      rw [map_add, map_add, add_mul, hp, hq, TensorProduct.add_tmul]
    | mul_X p i hp =>
      fin_cases i
      · change mapACtoTensor (mapAtoAC (p * MvPolynomial.X 0)) * (1 ⊗ₜ[ℤ] z) =
          (p * MvPolynomial.X 0) ⊗ₜ[ℤ] z
        have hX : mapACtoTensor (mapAtoAC (MvPolynomial.X 0)) = xA ⊗ₜ[ℤ] 1 := by
          simp [mapAtoAC, mapACtoTensor, xA]
        rw [map_mul, map_mul, hX]
        calc mapACtoTensor (mapAtoAC p) * (xA ⊗ₜ[ℤ] 1) * ((1 : A) ⊗ₜ[ℤ] z)
            = (mapACtoTensor (mapAtoAC p) * ((1 : A) ⊗ₜ[ℤ] z)) * (xA ⊗ₜ[ℤ] 1) := by ring
          _ = (p ⊗ₜ[ℤ] z) * (xA ⊗ₜ[ℤ] 1) := congrArg (· * (xA ⊗ₜ[ℤ] 1)) hp
          _ = (p * MvPolynomial.X 0) ⊗ₜ[ℤ] z := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl
      · change mapACtoTensor (mapAtoAC (p * MvPolynomial.X 1)) * (1 ⊗ₜ[ℤ] z) =
          (p * MvPolynomial.X 1) ⊗ₜ[ℤ] z
        have hX : mapACtoTensor (mapAtoAC (MvPolynomial.X 1)) = yA ⊗ₜ[ℤ] 1 := by
          simp [mapAtoAC, mapACtoTensor, yA]
        rw [map_mul, map_mul, hX]
        calc mapACtoTensor (mapAtoAC p) * (yA ⊗ₜ[ℤ] 1) * ((1 : A) ⊗ₜ[ℤ] z)
            = (mapACtoTensor (mapAtoAC p) * ((1 : A) ⊗ₜ[ℤ] z)) * (yA ⊗ₜ[ℤ] 1) := by ring
          _ = (p ⊗ₜ[ℤ] z) * (yA ⊗ₜ[ℤ] 1) := congrArg (· * (yA ⊗ₜ[ℤ] 1)) hp
          _ = (p * MvPolynomial.X 1) ⊗ₜ[ℤ] z := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl

private lemma evalAC_comp_mapACtoTensor :
    evalAC.comp mapACtoTensor = RingHom.id AC := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [evalAC, mapACtoTensor]
  · intro i; fin_cases i <;> simp [evalAC, mapACtoTensor, mapAtoAC, xA, yA]

private noncomputable def isoATensorC : CommRingCat.of (A ⊗[ℤ] ℂ) ≅ ACCat where
  hom := CommRingCat.ofHom (R := CommRingCat.of (A ⊗[ℤ] ℂ)) (S := ACCat) evalAC
  inv := CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (A ⊗[ℤ] ℂ)) mapACtoTensor
  hom_inv_id := by apply CommRingCat.hom_ext; exact mapACtoTensor_comp_evalAC
  inv_hom_id := by apply CommRingCat.hom_ext; exact evalAC_comp_mapACtoTensor

private noncomputable def WphiToSpecAC :
    pullback pW (Spec.map phiZC) ≅ Spec ACCat :=
  pullbackSpecIso ℤ A ℂ ≪≫ Scheme.Spec.mapIso isoATensorC.symm.op

private lemma WphiToSpecAC_hom :
    WphiToSpecAC.hom = (pullbackSpecIso ℤ A ℂ).hom ≫
      Spec.map (CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (A ⊗[ℤ] ℂ)) mapACtoTensor) :=
  rfl

private lemma WphiToSpecAC_inv :
    WphiToSpecAC.inv =
      Spec.map (CommRingCat.ofHom (R := CommRingCat.of (A ⊗[ℤ] ℂ)) (S := ACCat) evalAC) ≫
        (pullbackSpecIso ℤ A ℂ).inv :=
  rfl

private noncomputable abbrev Xphi : Scheme.{0} := pullback pX (Spec.map phiZC)

private noncomputable def XphiToSpecAC : Xphi ⟶ Spec ACCat :=
  pullback.map pX (Spec.map phiZC) pW (Spec.map phiZC) UX.ι (𝟙 _) (𝟙 _)
    (by simp) (by simp) ≫ WphiToSpecAC.hom

private lemma XphiToSpecAC_comp_mapAtoAC :
    XphiToSpecAC ≫ Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) =
      pullback.fst pX (Spec.map phiZC) ≫ UX.ι := by
  dsimp [XphiToSpecAC]
  rw [WphiToSpecAC_hom, Category.assoc, Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC ≫
      CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (A ⊗[ℤ] ℂ)) mapACtoTensor =
      CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (A ⊗[ℤ] ℂ))
        Algebra.TensorProduct.includeLeftRingHom := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a0
      have hA0 := congr_fun (congr_arg DFunLike.coe includeRight_comp_evalA0C) (a0 ⊗ₜ[ℤ] (1 : ℂ))
      let fC : A0 ⊗[ℤ] ℂ →+* A ⊗[ℤ] ℂ :=
        (Algebra.TensorProduct.map
          { toRingHom := (MvPolynomial.C : A0 →+* A)
            commutes' := fun (n : ℤ) => by
              change MvPolynomial.C (algebraMap ℤ A0 n) = algebraMap ℤ A n
              rw [eq_intCast, eq_intCast, map_intCast] }
          (AlgHom.id ℤ ℂ)).toRingHom
      have hf := congr_arg fC hA0
      have hfl : fC
          (((Algebra.TensorProduct.includeRight (R := ℤ) (A := A0) (B := ℂ)).toRingHom.comp
          evalA0C) (a0 ⊗ₜ[ℤ] (1 : ℂ))) = (1 : A) ⊗ₜ[ℤ] (ev0 a0 : ℂ) := by
        have h1 : evalA0C (a0 ⊗ₜ[ℤ] (1 : ℂ)) = (ev0 a0 : ℂ) := by simp [evalA0C]
        change fC ((1 : A0) ⊗ₜ[ℤ] evalA0C (a0 ⊗ₜ[ℤ] (1 : ℂ))) = _
        rw [h1]
        simp [fC]
      have hfr : fC (RingHom.id (A0 ⊗[ℤ] ℂ) (a0 ⊗ₜ[ℤ] (1 : ℂ))) = MvPolynomial.C a0 ⊗ₜ[ℤ] 1 := by
        simp [fC]
      rw [hfl, hfr] at hf
      change mapACtoTensor (mapAtoAC (MvPolynomial.C a0)) = MvPolynomial.C a0 ⊗ₜ[ℤ] 1
      have hm : mapACtoTensor (mapAtoAC (MvPolynomial.C a0)) = (1 : A) ⊗ₜ[ℤ] (ev0 a0 : ℂ) := by
        have h1 : mapAtoAC (MvPolynomial.C a0) = MvPolynomial.C (ev0 a0 : ℂ) := by
          simp [mapAtoAC]
        rw [h1, mapACtoTensor, MvPolynomial.eval₂Hom_C]
        rfl
      rw [hm]
      exact hf
    · intro i; fin_cases i <;> simp [mapAtoAC, mapACtoTensor, xA, yA]
  rw [h, pullbackSpecIso_hom_fst, pullback.lift_fst]

private noncomputable abbrev pAC : Spec ACCat ⟶ Spec CCat :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ AC))

private lemma XphiToSpecAC_comp_pAC :
    XphiToSpecAC ≫ pAC = pullback.snd pX (Spec.map phiZC) := by
  dsimp [XphiToSpecAC]
  rw [WphiToSpecAC_hom, Category.assoc, Category.assoc, ← Spec.map_comp]
  have h1 : CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC) ≫
      CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (A ⊗[ℤ] ℂ)) mapACtoTensor =
      CommRingCat.ofHom (R := CCat) (S := CommRingCat.of (A ⊗[ℤ] ℂ))
        (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := ℂ)) : ℂ →+* A ⊗[ℤ] ℂ) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro c; simp [mapACtoTensor]
  rw [h1, pullbackSpecIso_hom_snd, pullback.lift_snd, Category.comp_id]

private noncomputable abbrev D_xAC : (Spec ACCat).Opens := PrimeSpectrum.basicOpen xAC
private noncomputable abbrev D_yAC : (Spec ACCat).Opens := PrimeSpectrum.basicOpen yAC
private noncomputable abbrev D_xyAC : (Spec ACCat).Opens := PrimeSpectrum.basicOpen (xAC * yAC)

private lemma XphiToSpecAC_range :
    ∀ x : Xphi, XphiToSpecAC.base x ∈ (D_xAC ⊔ D_yAC : (Spec ACCat).Opens) := by
  intro x
  have hx : ((pullback.fst pX (Spec.map phiZC) ≫ UX.ι).base x) ∈ (UX : Set WSch) :=
    ((pullback.fst pX (Spec.map phiZC)).base x).2
  have hx' : (Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC)).base
      (XphiToSpecAC.base x) ∈ (UX : Set WSch) := by
    have h2 := congr_arg (fun f => f.base x) XphiToSpecAC_comp_mapAtoAC
    exact h2.symm ▸ hx
  rcases hx' with (h1 | h2) | h3
  · left
    change xAC ∉ (XphiToSpecAC.base x).asIdeal
    have h1' : mapAtoAC xA ∉ (XphiToSpecAC.base x).asIdeal := h1
    simpa [mapAtoAC, xA, xAC] using h1'
  · right
    change yAC ∉ (XphiToSpecAC.base x).asIdeal
    have h2' : mapAtoAC yA ∉ (XphiToSpecAC.base x).asIdeal := h2
    simpa [mapAtoAC, yA, yAC] using h2'
  · exfalso
    have h0 : mapAtoAC wA = 0 := by simp [mapAtoAC, wA]
    have h3' : mapAtoAC wA ∉ (XphiToSpecAC.base x).asIdeal := h3
    rw [h0] at h3'
    exact h3' (Ideal.zero_mem _)

private noncomputable def ratioX : Polynomial ℂ →+* Localization.Away xAC :=
  Polynomial.eval₂RingHom ((algebraMap AC _).comp MvPolynomial.C)
    (algebraMap AC _ yAC * IsLocalization.Away.invSelf xAC)

private noncomputable def ratioY : Polynomial ℂ →+* Localization.Away yAC :=
  Polynomial.eval₂RingHom ((algebraMap AC _).comp MvPolynomial.C)
    (algebraMap AC _ xAC * IsLocalization.Away.invSelf yAC)

private noncomputable def XphiOpen (i : Bool) : Xphi.Opens :=
  XphiToSpecAC ⁻¹ᵁ (if i then D_yAC else D_xAC)

private noncomputable abbrev XphiCover : Xphi.OpenCover where
  I₀ := Bool
  X i := (XphiOpen i).toScheme
  f i := (XphiOpen i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    rcases XphiToSpecAC_range x with hx | hy
    · exact ⟨false, ⟨x, hx⟩, rfl⟩
    · exact ⟨true, ⟨x, hy⟩, rfl⟩

private noncomputable def XphiToChart : (i : Bool) → (XphiOpen i).toScheme ⟶ Spec CPolyCat
  | false =>
      IsOpenImmersion.lift D_xAC.ι ((XphiOpen false).ι ≫ XphiToSpecAC)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
        (basicOpenIsoSpecAway (R := ACCat) xAC).hom ≫
        Spec.map (CommRingCat.ofHom (R := CPolyCat)
          (S := CommRingCat.of (Localization.Away xAC)) ratioX)
  | true =>
      IsOpenImmersion.lift D_yAC.ι ((XphiOpen true).ι ≫ XphiToSpecAC)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
        (basicOpenIsoSpecAway (R := ACCat) yAC).hom ≫
        Spec.map (CommRingCat.ofHom (R := CPolyCat)
          (S := CommRingCat.of (Localization.Away yAC)) ratioY)

private lemma XphiToChart_glue (i j : Bool) :
    pullback.fst (XphiCover.f i) (XphiCover.f j) ≫ (XphiToChart i ≫ P1ι i) =
    pullback.snd (XphiCover.f i) (XphiCover.f j) ≫ (XphiToChart j ≫ P1ι j) := by
  have hsame : ∀ b : Bool,
      pullback.fst (XphiCover.f b) (XphiCover.f b) ≫ (XphiToChart b ≫ P1ι b) =
      pullback.snd (XphiCover.f b) (XphiCover.f b) ≫ (XphiToChart b ≫ P1ι b) := by
    intro b
    have : IsOpenImmersion (XphiCover.f b) := by dsimp [XphiCover]; infer_instance
    have heq : pullback.fst (XphiCover.f b) (XphiCover.f b) =
        pullback.snd (XphiCover.f b) (XphiCover.f b) := by
      rw [← cancel_mono (XphiCover.f b)]; exact pullback.condition
    rw [heq]
  have hcross :
      pullback.fst (XphiCover.f false) (XphiCover.f true) ≫
          (XphiToChart false ≫ P1ι false) =
      pullback.snd (XphiCover.f false) (XphiCover.f true) ≫
          (XphiToChart true ≫ P1ι true) := by
    let P := pullback (XphiCover.f false) (XphiCover.f true)
    let pToAC : P ⟶ Spec ACCat :=
      pullback.fst (XphiCover.f false) (XphiCover.f true) ≫ (XphiOpen false).ι ≫ XphiToSpecAC
    have hcond : pToAC = pullback.snd (XphiCover.f false) (XphiCover.f true) ≫
        (XphiOpen true).ι ≫ XphiToSpecAC := by
      dsimp [pToAC]
      have hpc : pullback.fst (XphiCover.f false) (XphiCover.f true) ≫ (XphiOpen false).ι =
          pullback.snd (XphiCover.f false) (XphiCover.f true) ≫ (XphiOpen true).ι :=
        pullback.condition
      rw [← Category.assoc, hpc, Category.assoc]
    have hrangeXY : Set.range pToAC.base ⊆ Set.range D_xyAC.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      have h1 : pToAC.base z ∈ (D_xAC : Set (Spec ACCat)) :=
        ((pullback.fst (XphiCover.f false) (XphiCover.f true)).base z).2
      have h2 : pToAC.base z ∈ (D_yAC : Set (Spec ACCat)) := by
        have h2' := ((pullback.snd (XphiCover.f false) (XphiCover.f true)).base z).2
        have h2'' := congr_arg (fun f => f.base z) hcond
        exact h2''.symm ▸ h2'
      change pToAC.base z ∈ (PrimeSpectrum.basicOpen (xAC * yAC) : Set (PrimeSpectrum AC))
      rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨h1, h2⟩
    let pXY : P ⟶ Spec (CommRingCat.of (Localization.Away (xAC * yAC))) :=
      IsOpenImmersion.lift D_xyAC.ι pToAC hrangeXY ≫
        (basicOpenIsoSpecAway (R := ACCat) (xAC * yAC)).hom
    have hxy_unit : IsUnit (algebraMap AC (Localization.Away (xAC * yAC)) (xAC * yAC)) :=
      IsLocalization.Away.algebraMap_isUnit (xAC * yAC)
    have hx_unit : IsUnit (algebraMap AC (Localization.Away (xAC * yAC)) xAC) :=
      isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hxy_unit)
    have hy_unit : IsUnit (algebraMap AC (Localization.Away (xAC * yAC)) yAC) :=
      isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hxy_unit)
    let ratioXY : LaurentPolynomial ℂ →+* Localization.Away (xAC * yAC) :=
      LaurentPolynomial.eval₂ ((algebraMap AC _).comp MvPolynomial.C)
        (hy_unit.unit * hx_unit.unit⁻¹)
    have hL : pullback.fst (XphiCover.f false) (XphiCover.f true) ≫ XphiToChart false =
        pXY ≫ Spec.map (CommRingCat.ofHom (R := CLaurCat)
          (S := CommRingCat.of (Localization.Away (xAC * yAC))) ratioXY) ≫ toLaurSpec := by
      dsimp [XphiToChart, pXY, toLaurSpec]
      rw [Category.assoc, ← Spec.map_comp]
      have hloc : pullback.fst (XphiCover.f false) (XphiCover.f true) ≫
          IsOpenImmersion.lift D_xAC.ι ((XphiOpen false).ι ≫ XphiToSpecAC)
            (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
          (basicOpenIsoSpecAway (R := ACCat) xAC).hom =
          IsOpenImmersion.lift D_xyAC.ι pToAC hrangeXY ≫
            (basicOpenIsoSpecAway (R := ACCat) (xAC * yAC)).hom ≫
            Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away xAC))
              (S := CommRingCat.of (Localization.Away (xAC * yAC)))
              (IsLocalization.Away.lift xAC hx_unit)) := by
        have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _))) :=
          IsOpenImmersion.of_isLocalization xAC
        rw [← cancel_mono (Spec.map (CommRingCat.ofHom (R := ACCat)
          (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _)))]
        rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap (R := ACCat) xAC,
          IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, ← Spec.map_comp]
        have hcomp : CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _) ≫
            CommRingCat.ofHom (R := CommRingCat.of (Localization.Away xAC))
              (S := CommRingCat.of (Localization.Away (xAC * yAC)))
              (IsLocalization.Away.lift xAC hx_unit) =
            CommRingCat.ofHom (R := ACCat)
              (algebraMap (↑ACCat) (Localization.Away (xAC * yAC))) := by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp
        rw [hcomp, basicOpenIsoSpecAway_hom_SpecMap (R := ACCat) (xAC * yAC),
          IsOpenImmersion.lift_fac]
      rw [reassoc_of% hloc, ← Spec.map_comp]
      congr 3; apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro c
        change (IsLocalization.Away.lift xAC hx_unit) (ratioX (Polynomial.C c)) =
          ratioXY (Polynomial.toLaurent (Polynomial.C c))
        rw [Polynomial.toLaurent_C]
        simp [ratioX, ratioXY]
      · change (IsLocalization.Away.lift xAC hx_unit) (ratioX Polynomial.X) =
          ratioXY (Polynomial.toLaurent Polynomial.X)
        rw [Polynomial.toLaurent_X]
        have hrX : ratioX Polynomial.X =
            algebraMap AC (Localization.Away xAC) yAC * IsLocalization.Away.invSelf xAC := by
          dsimp [ratioX]; exact Polynomial.eval₂_X _ _
        rw [hrX, map_mul, IsLocalization.Away.lift_eq]
        have hinv : (IsLocalization.Away.lift xAC hx_unit :
            Localization.Away xAC →+* Localization.Away (xAC * yAC))
            (IsLocalization.Away.invSelf xAC) =
            ((hx_unit.unit⁻¹ : (Localization.Away (xAC * yAC))ˣ) :
              Localization.Away (xAC * yAC)) := by
          have hmul := congr_arg (IsLocalization.Away.lift xAC hx_unit)
            (IsLocalization.Away.mul_invSelf (S := Localization.Away xAC) xAC)
          rw [map_mul, IsLocalization.Away.lift_eq, map_one] at hmul
          exact hx_unit.mul_left_cancel (hmul.trans (Units.mul_inv hx_unit.unit).symm)
        rw [hinv]
        dsimp [ratioXY]; simp
    have hR : pullback.snd (XphiCover.f false) (XphiCover.f true) ≫ XphiToChart true =
        pXY ≫ Spec.map (CommRingCat.ofHom (R := CLaurCat)
          (S := CommRingCat.of (Localization.Away (xAC * yAC))) ratioXY) ≫
          invSpec ≫ toLaurSpec := by
      dsimp [XphiToChart, pXY, toLaurSpec, invSpec]
      rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      have hloc : pullback.snd (XphiCover.f false) (XphiCover.f true) ≫
          IsOpenImmersion.lift D_yAC.ι ((XphiOpen true).ι ≫ XphiToSpecAC)
            (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
          (basicOpenIsoSpecAway (R := ACCat) yAC).hom =
          IsOpenImmersion.lift D_xyAC.ι pToAC hrangeXY ≫
            (basicOpenIsoSpecAway (R := ACCat) (xAC * yAC)).hom ≫
            Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away yAC))
              (S := CommRingCat.of (Localization.Away (xAC * yAC)))
              (IsLocalization.Away.lift yAC hy_unit)) := by
        have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (Localization.Away yAC)) (algebraMap AC _))) :=
          IsOpenImmersion.of_isLocalization yAC
        rw [← cancel_mono (Spec.map (CommRingCat.ofHom (R := ACCat)
          (S := CommRingCat.of (Localization.Away yAC)) (algebraMap AC _)))]
        rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap (R := ACCat) yAC,
          IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, ← Spec.map_comp]
        have hcomp : CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (Localization.Away yAC)) (algebraMap AC _) ≫
            CommRingCat.ofHom (R := CommRingCat.of (Localization.Away yAC))
              (S := CommRingCat.of (Localization.Away (xAC * yAC)))
              (IsLocalization.Away.lift yAC hy_unit) =
            CommRingCat.ofHom (R := ACCat)
              (algebraMap (↑ACCat) (Localization.Away (xAC * yAC))) := by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp
        rw [hcomp, basicOpenIsoSpecAway_hom_SpecMap (R := ACCat) (xAC * yAC),
          IsOpenImmersion.lift_fac]
        exact hcond.symm
      rw [reassoc_of% hloc, ← Spec.map_comp]
      congr 3; apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro c
        change (IsLocalization.Away.lift yAC hy_unit) (ratioY (Polynomial.C c)) =
          ratioXY (invLaurHom (Polynomial.toLaurent (Polynomial.C c)))
        rw [Polynomial.toLaurent_C]
        have hinvC : invLaurHom (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
          dsimp [invLaurHom]; rw [LaurentPolynomial.eval₂_C, LaurentPolynomial.C_eq_algebraMap]
        rw [hinvC]
        simp [ratioY, ratioXY]
      · change (IsLocalization.Away.lift yAC hy_unit) (ratioY Polynomial.X) =
          ratioXY (invLaurHom (Polynomial.toLaurent Polynomial.X))
        rw [Polynomial.toLaurent_X]
        have hinvT : invLaurHom (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1) := by
          dsimp [invLaurHom]; simp
        rw [hinvT]
        have hrY : ratioY Polynomial.X =
            algebraMap AC (Localization.Away yAC) xAC * IsLocalization.Away.invSelf yAC := by
          dsimp [ratioY]; exact Polynomial.eval₂_X _ _
        rw [hrY, map_mul, IsLocalization.Away.lift_eq]
        have hinv : (IsLocalization.Away.lift yAC hy_unit :
            Localization.Away yAC →+* Localization.Away (xAC * yAC))
            (IsLocalization.Away.invSelf yAC) =
            ((hy_unit.unit⁻¹ : (Localization.Away (xAC * yAC))ˣ) :
              Localization.Away (xAC * yAC)) := by
          have hmul := congr_arg (IsLocalization.Away.lift yAC hy_unit)
            (IsLocalization.Away.mul_invSelf (S := Localization.Away yAC) yAC)
          rw [map_mul, IsLocalization.Away.lift_eq, map_one] at hmul
          exact hy_unit.mul_left_cancel (hmul.trans (Units.mul_inv hy_unit.unit).symm)
        rw [hinv]
        dsimp [ratioXY]
        simp only [LaurentPolynomial.eval₂_T, zpow_neg, zpow_one, mul_inv_rev, inv_inv,
          Units.val_mul, IsUnit.unit_spec]
    dsimp only [XphiCover] at hL hR ⊢
    rw [reassoc_of% hL, reassoc_of% hR, Category.assoc, Category.assoc]
    congr 3
    exact P1ι_glue_false_true
  cases i <;> cases j
  · exact hsame false
  · exact hcross
  · have hsym := congr_arg (fun m => (pullbackSymmetry _ _).hom ≫ m) hcross.symm
    simpa [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] using hsym
  · exact hsame true

private noncomputable def XphiToP1C : Xphi ⟶ P1C :=
  XphiCover.glueMorphisms (fun i => XphiToChart i ≫ P1ι i) XphiToChart_glue

private lemma XphiToP1C_over_base :
    XphiToP1C ≫ pP1C = pullback.snd pX (Spec.map phiZC) := by
  apply XphiCover.hom_ext
  intro (i : Bool)
  dsimp [XphiToP1C]
  rw [show (XphiOpen i).ι = XphiCover.f i from rfl, Scheme.Cover.ι_glueMorphisms_assoc,
    Category.assoc, P1ι_comp_pP1C]
  cases i
  · dsimp [XphiCover, XphiToChart]
    rw [Category.assoc, Category.assoc, ← Spec.map_comp]
    have h1 : CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ)) ≫
        CommRingCat.ofHom (R := CPolyCat) (S := CommRingCat.of (Localization.Away xAC)) ratioX =
        CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC) ≫
          CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (Localization.Away xAC))
            (algebraMap AC _) := by
      apply CommRingCat.hom_ext; ext c; simp [ratioX]
    rw [h1, Spec.map_comp, basicOpenIsoSpecAway_hom_SpecMap_assoc, IsOpenImmersion.lift_fac_assoc,
      Category.assoc, XphiToSpecAC_comp_pAC]
  · dsimp [XphiCover, XphiToChart]
    rw [Category.assoc, Category.assoc, ← Spec.map_comp]
    have h1 : CommRingCat.ofHom (R := CCat) (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ)) ≫
        CommRingCat.ofHom (R := CPolyCat) (S := CommRingCat.of (Localization.Away yAC)) ratioY =
        CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC) ≫
          CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (Localization.Away yAC))
            (algebraMap AC _) := by
      apply CommRingCat.hom_ext; ext c; simp [ratioY]
    rw [h1, Spec.map_comp, basicOpenIsoSpecAway_hom_SpecMap_assoc, IsOpenImmersion.lift_fac_assoc,
      Category.assoc, XphiToSpecAC_comp_pAC]

private lemma XphiToP1C_invariant (actC : GmAction CCat Xphi (pullback.snd pX (Spec.map phiZC)))
    (hactC : IsBaseChangeAction phiZC actX actC) :
    actC.act ≫ XphiToP1C = pullback.snd (gmStruct CCat) (pullback.snd pX (Spec.map phiZC)) ≫
      XphiToP1C := by
  let pXphi := pullback.snd pX (Spec.map phiZC)
  let coactAC : AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeRight.toRingHom.comp (MvPolynomial.C : ℂ →+* AC))
      ![LaurentPolynomial.T 1 ⊗ₜ[ℂ] xAC, LaurentPolynomial.T 1 ⊗ₜ[ℂ] yAC]
  let mAC : pullback (gmStruct CCat) pXphi ⟶ pullback (gmStruct CCat) pAC :=
    pullback.map (gmStruct CCat) pXphi (gmStruct CCat) pAC (𝟙 _) XphiToSpecAC (𝟙 _)
      (by simp) (by rw [Category.comp_id]; exact XphiToSpecAC_comp_pAC.symm)
  have hact_AC : actC.act ≫ XphiToSpecAC =
      mAC ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) AC).hom ≫
        Spec.map (CommRingCat.ofHom (R := ACCat)
          (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) coactAC) := by
    apply spec_hom_ext_inv
    have hfst : actC.act ≫ pullback.fst pX (Spec.map phiZC) =
        pullback.map (gmStruct CCat) pXphi (gmStruct ZCat) pX
          (gmMap phiZC) (pullback.fst pX (Spec.map phiZC)) (Spec.map phiZC)
          (gmMap_comp_struct phiZC) pullback.condition.symm ≫ actX.act := by
      have h := hactC (pullback (gmStruct CCat) pXphi) (𝟙 _)
        (pullback.map (gmStruct CCat) pXphi (gmStruct ZCat) pX
          (gmMap phiZC) (pullback.fst pX (Spec.map phiZC)) (Spec.map phiZC)
          (gmMap_comp_struct phiZC) pullback.condition.symm)
        (by rw [Category.id_comp, pullback.lift_fst])
        (by rw [Category.id_comp, pullback.lift_snd])
      simpa using h
    let rhs := mAC ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) AC).hom ≫
      Spec.map (CommRingCat.ofHom (R := ACCat)
        (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) coactAC)
    have hC_lhs : actC.act ≫ XphiToSpecAC ≫ pAC = pullback.snd _ _ ≫ pXphi := by
      rw [XphiToSpecAC_comp_pAC, actC.over_base]
    have hC_rhs : rhs ≫ pAC = pullback.snd _ _ ≫ pXphi := by
      dsimp [rhs]
      rw [Category.assoc, Category.assoc, ← Spec.map_comp]
      have h : CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC) ≫
          CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
            coactAC =
          CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC) ≫
            CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
              (↑(Algebra.TensorProduct.includeRight (R := ℂ) (A := LaurentPolynomial ℂ) (B := AC)) :
                AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro c; simp [coactAC]
      rw [h, Spec.map_comp, pullbackSpecIso_hom_snd_assoc, ← Category.assoc,
        show mAC ≫ pullback.snd _ _ = pullback.snd _ _ ≫ XphiToSpecAC from pullback.lift_snd _ _ _,
        Category.assoc, XphiToSpecAC_comp_pAC]
    have hcond_W : (pullback.fst pX (Spec.map phiZC) ≫ UX.ι) ≫ pW = pXphi ≫ Spec.map phiZC := by
      dsimp [pXphi]; rw [Category.assoc]; exact pullback.condition
    have hA_lhs : actC.act ≫ XphiToSpecAC ≫
        Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) =
        pullback.map (gmStruct CCat) pXphi (gmStruct ZCat) pW
          (gmMap phiZC) (pullback.fst pX (Spec.map phiZC) ≫ UX.ι) (Spec.map phiZC)
          (gmMap_comp_struct phiZC) hcond_W.symm ≫ actW_hom := by
      rw [XphiToSpecAC_comp_mapAtoAC, reassoc_of% hfst,
        show actX.act ≫ UX.ι = _ from actX_hom_comp_ι, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, pullback.lift_fst,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
          Category.assoc]
    have hA_rhs : rhs ≫ Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) =
        pullback.map (gmStruct CCat) pXphi (gmStruct ZCat) pW
          (gmMap phiZC) (pullback.fst pX (Spec.map phiZC) ≫ UX.ι) (Spec.map phiZC)
          (gmMap_comp_struct phiZC) hcond_W.symm ≫ actW_hom := by
      let liftTenAlg : LaurentPolynomial ℤ ⊗[ℤ] A →ₐ[ℤ] LaurentPolynomial ℂ ⊗[ℂ] AC :=
        Algebra.TensorProduct.lift
          { toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := ℂ)
              (A := LaurentPolynomial ℂ) (B := AC)).comp
              (AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom)
            commutes' := fun (n : ℤ) => by
              change ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ)
                (A := LaurentPolynomial ℂ) (B := AC)).comp
                (AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom)) (algebraMap ℤ _ n) =
                algebraMap ℤ _ n
              rw [eq_intCast, eq_intCast, map_intCast] }
          { toRingHom := (↑(Algebra.TensorProduct.includeRight (R := ℂ)
              (A := LaurentPolynomial ℂ) (B := AC)) : AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC).comp
              mapAtoAC
            commutes' := fun (n : ℤ) => by
              change ((↑(Algebra.TensorProduct.includeRight (R := ℂ)
                (A := LaurentPolynomial ℂ) (B := AC)) : AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC).comp
                mapAtoAC) (algebraMap ℤ _ n) = algebraMap ℤ _ n
              rw [eq_intCast, eq_intCast, map_intCast] }
          (fun _ _ => Commute.all _ _)
      let liftTen : LaurentPolynomial ℤ ⊗[ℤ] A →+* LaurentPolynomial ℂ ⊗[ℂ] AC :=
        liftTenAlg.toRingHom
      have hlift_tmul : ∀ (t : LaurentPolynomial ℤ) (a : A),
          liftTen (t ⊗ₜ[ℤ] a) =
            AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom t ⊗ₜ[ℂ] mapAtoAC a := by
        intro t a
        change liftTenAlg (t ⊗ₜ[ℤ] a) = _
        rw [Algebra.TensorProduct.lift_tmul]
        change (AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom t ⊗ₜ[ℂ] (1 : AC)) *
          ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] mapAtoAC a) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hten : mAC ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) AC).hom ≫
          Spec.map (CommRingCat.ofHom (R := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
            (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) liftTen) =
          pullback.map (gmStruct CCat) pXphi (gmStruct ZCat) pW
            (gmMap phiZC) (pullback.fst pX (Spec.map phiZC) ≫ UX.ι) (Spec.map phiZC)
            (gmMap_comp_struct phiZC) hcond_W.symm ≫
          (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom := by
        symm
        rw [← Iso.eq_comp_inv]
        apply pullback.hom_ext
        · simp only [Category.assoc, pullbackSpecIso_inv_fst, pullback.lift_fst]
          rw [← Spec.map_comp]
          have h : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
              CommRingCat.ofHom (R := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
                (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) liftTen =
              CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom) ≫
                CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
            apply CommRingCat.hom_ext; apply RingHom.ext; intro t
            change liftTen (t ⊗ₜ[ℤ] 1) =
              AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom t ⊗ₜ[ℂ] 1
            rw [hlift_tmul, map_one]
          rw [h, Spec.map_comp, pullbackSpecIso_hom_fst_assoc,
            show mAC ≫ pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom
                (AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom)) =
              pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom
                (AddMonoidAlgebra.mapRingHom (M := ℤ) phiZC.hom)) from by
              rw [pullback.lift_fst_assoc, Category.comp_id]]
          rfl
        · simp only [Category.assoc, pullbackSpecIso_inv_snd, pullback.lift_snd]
          rw [← Spec.map_comp]
          have h : CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
              (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
                A →+* LaurentPolynomial ℤ ⊗[ℤ] A) ≫
              CommRingCat.ofHom (R := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
                (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) liftTen =
              CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC ≫
                CommRingCat.ofHom (R := ACCat) (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
                  (↑(Algebra.TensorProduct.includeRight (R := ℂ) (A := LaurentPolynomial ℂ)
                    (B := AC)) : AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC) := by
            apply CommRingCat.hom_ext; apply RingHom.ext; intro a
            change liftTen (1 ⊗ₜ[ℤ] a) = 1 ⊗ₜ[ℂ] mapAtoAC a
            rw [hlift_tmul, map_one]
          rw [h, Spec.map_comp, pullbackSpecIso_hom_snd_assoc]
          have hm : mAC ≫ pullback.snd (gmStruct CCat) pAC ≫
                Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) =
              pullback.snd (gmStruct CCat) pXphi ≫ XphiToSpecAC ≫
                Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) :=
            pullback.lift_snd_assoc _ _ _ _
          rw [hm, XphiToSpecAC_comp_mapAtoAC]
      dsimp [rhs, actW_hom]
      rw [← reassoc_of% hten, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 3; apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a0
        change coactAC (mapAtoAC (MvPolynomial.C a0)) = liftTen (coactA (MvPolynomial.C a0))
        rw [coactA_C, hlift_tmul, map_one]
        have h1 : mapAtoAC (MvPolynomial.C a0) = MvPolynomial.C (ev0 a0 : ℂ) := by simp [mapAtoAC]
        rw [h1, show coactAC (MvPolynomial.C (ev0 a0 : ℂ)) = (1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
            MvPolynomial.C (ev0 a0 : ℂ) from by dsimp [coactAC]; rw [MvPolynomial.eval₂_C]; rfl]
      · intro i; fin_cases i
        · change coactAC (mapAtoAC xA) = liftTen (coactA xA)
          rw [coactA_xA, hlift_tmul, mapRingHom_T]
          simp [coactAC, mapAtoAC, xA, xAC]
        · change coactAC (mapAtoAC yA) = liftTen (coactA yA)
          rw [coactA_yA, hlift_tmul, mapRingHom_T]
          simp [coactAC, mapAtoAC, yA, yAC]
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : (actC.act ≫ XphiToSpecAC) ≫ pAC = rhs ≫ pAC := by
        rw [Category.assoc, hC_lhs, hC_rhs]
      have hL := spec_map_comp_inv (actC.act ≫ XphiToSpecAC)
        (CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC)) c
      have hR := spec_map_comp_inv rhs
        (CommRingCat.ofHom (R := CCat) (S := ACCat) (algebraMap ℂ AC)) c
      have hEq : ((Scheme.ΓSpecIso CCat).inv ≫
          ((actC.act ≫ XphiToSpecAC) ≫ pAC).appTop).hom c =
          ((Scheme.ΓSpecIso CCat).inv ≫ (rhs ≫ pAC).appTop).hom c := by rw [h1]
      dsimp only [pAC] at hEq
      rw [hL, hR] at hEq
      exact hEq
    · intro i
      have h1 : (actC.act ≫ XphiToSpecAC) ≫
            Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) =
          rhs ≫ Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) := by
        rw [Category.assoc, hA_lhs, hA_rhs]
      have hL := spec_map_comp_inv (actC.act ≫ XphiToSpecAC)
        (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) (MvPolynomial.X i)
      have hR := spec_map_comp_inv rhs
        (CommRingCat.ofHom (R := ACat) (S := ACCat) mapAtoAC) (MvPolynomial.X i)
      have hEq : ((Scheme.ΓSpecIso ACat).inv ≫
          ((actC.act ≫ XphiToSpecAC) ≫ Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat)
            mapAtoAC)).appTop).hom (MvPolynomial.X i) =
          ((Scheme.ΓSpecIso ACat).inv ≫
          (rhs ≫ Spec.map (CommRingCat.ofHom (R := ACat) (S := ACCat)
            mapAtoAC)).appTop).hom (MvPolynomial.X i) := by rw [h1]
      rw [hL, hR] at hEq
      simpa [rhs, mapAtoAC] using hEq
  let covG : (pullback (gmStruct CCat) pXphi).OpenCover :=
    XphiCover.pullback₂ (pullback.snd (gmStruct CCat) pXphi)
  apply covG.hom_ext
  intro (i : Bool)
  let pOpen : covG.X i ⟶ (XphiOpen i).toScheme :=
    pullback.fst (XphiCover.f i) (pullback.snd (gmStruct CCat) pXphi)
  have hsnd_lift : covG.f i ≫ pullback.snd (gmStruct CCat) pXphi =
      pOpen ≫ (XphiOpen i).ι := pullback.condition.symm
  have hact_mem : ∀ z : covG.X i, (covG.f i ≫ actC.act).base z ∈ (XphiOpen i : Set Xphi) := by
    intro z
    have hz : ((covG.f i ≫ pullback.snd (gmStruct CCat) pXphi).base z) ∈
        (XphiOpen i : Set Xphi) := by
      have h2 := congr_arg (fun f => f.base z) hsnd_lift
      exact h2.symm ▸ (pOpen.base z).2
    have hT_unit : IsUnit ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) ⊗ₜ[ℂ] (1 : AC)) := by
      refine ⟨⟨(LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) ⊗ₜ[ℂ] 1,
        (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℂ) ⊗ₜ[ℂ] 1, ?_, ?_⟩, rfl⟩
      · rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add]
        simp [Algebra.TensorProduct.one_def]
      · rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add]
        simp [Algebra.TensorProduct.one_def]
    let q := (covG.f i ≫ mAC ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) AC).hom).base z
    have hq_act : (covG.f i ≫ actC.act ≫ XphiToSpecAC).base z =
        (Spec.map (CommRingCat.ofHom (R := ACCat)
          (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) coactAC)).base q := by
      rw [hact_AC]; rfl
    have hq_snd : (covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC).base z =
        (Spec.map (CommRingCat.ofHom (R := ACCat)
          (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
          (↑(Algebra.TensorProduct.includeRight (R := ℂ) (A := LaurentPolynomial ℂ) (B := AC)) :
            AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC))).base q := by
      have h1 : covG.f i ≫ mAC ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) AC).hom ≫
          Spec.map (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
            (↑(Algebra.TensorProduct.includeRight (R := ℂ) (A := LaurentPolynomial ℂ) (B := AC)) :
              AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC)) =
          covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC := by
        rw [pullbackSpecIso_hom_snd, show mAC ≫ pullback.snd _ _ = pullback.snd _ _ ≫ XphiToSpecAC
          from pullback.lift_snd _ _ _]
      exact (congr_arg (fun f => f.base z) h1).symm
    change (covG.f i ≫ actC.act ≫ XphiToSpecAC).base z ∈
      (if i then D_yAC else D_xAC : (Spec ACCat).Opens)
    rw [hq_act]
    change (covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC).base z ∈
      (if i then D_yAC else D_xAC : (Spec ACCat).Opens) at hz
    rw [hq_snd] at hz
    cases i
    · change coactAC xAC ∉ q.asIdeal
      simp only [coactAC, xAC, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      rw [← mul_one (LaurentPolynomial.T 1), ← one_mul (MvPolynomial.X 0),
        ← Algebra.TensorProduct.tmul_mul_tmul]
      intro hmem
      rcases q.isPrime.mem_or_mem hmem with hT | hx
      · exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hT hT_unit)
      · exact hz hx
    · change coactAC yAC ∉ q.asIdeal
      simp only [coactAC, yAC, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.head_cons]
      rw [← mul_one (LaurentPolynomial.T 1), ← one_mul (MvPolynomial.X 1),
        ← Algebra.TensorProduct.tmul_mul_tmul]
      intro hmem
      rcases q.isPrime.mem_or_mem hmem with hT | hy
      · exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hT hT_unit)
      · exact hz hy
  let l : covG.X i ⟶ (XphiOpen i).toScheme :=
    IsOpenImmersion.lift (XphiOpen i).ι (covG.f i ≫ actC.act)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact hact_mem z)
  have hl : l ≫ (XphiOpen i).ι = covG.f i ≫ actC.act := IsOpenImmersion.lift_fac _ _ _
  change covG.f i ≫ actC.act ≫ XphiToP1C = covG.f i ≫ pullback.snd (gmStruct CCat) pXphi ≫ XphiToP1C
  rw [← reassoc_of% hl, reassoc_of% hsnd_lift]
  have hglue : (XphiOpen i).ι ≫ XphiToP1C = XphiToChart i ≫ P1ι i :=
    Scheme.Cover.ι_glueMorphisms XphiCover (fun j => XphiToChart j ≫ P1ι j) XphiToChart_glue i
  rw [hglue, ← Category.assoc, ← Category.assoc]
  congr 1
  apply spec_hom_ext_inv
  let h1 := l ≫ XphiToChart i
  let h2 := pOpen ≫ XphiToChart i
  let appG (m : covG.X i ⟶ Spec ACCat) : AC →+* Γ(covG.X i, ⊤) :=
    ((Scheme.ΓSpecIso ACCat).inv ≫ m.appTop).hom
  let appP (m : covG.X i ⟶ Spec CPolyCat) : Polynomial ℂ →+* Γ(covG.X i, ⊤) :=
    ((Scheme.ΓSpecIso CPolyCat).inv ≫ m.appTop).hom
  have h_on_C : ∀ c : ℂ, appP h1 (Polynomial.C c) = appP h2 (Polynomial.C c) := by
    intro c
    have hc1 : h1 ≫ Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat)
        (algebraMap ℂ (Polynomial ℂ))) = covG.f i ≫ pullback.snd _ _ ≫ pXphi := by
      rw [← P1ι_comp_pP1C i, ← Category.assoc,
        show h1 ≫ P1ι i = l ≫ (XphiOpen i).ι ≫ XphiToP1C from by
          dsimp [h1]; rw [Category.assoc, hglue],
        Category.assoc, Category.assoc, XphiToP1C_over_base, ← Category.assoc, hl,
        Category.assoc, actC.over_base]
    have hc2 : h2 ≫ Spec.map (CommRingCat.ofHom (R := CCat) (S := CPolyCat)
        (algebraMap ℂ (Polynomial ℂ))) = covG.f i ≫ pullback.snd _ _ ≫ pXphi := by
      rw [← P1ι_comp_pP1C i, ← Category.assoc,
        show h2 ≫ P1ι i = pOpen ≫ (XphiOpen i).ι ≫ XphiToP1C from by
          dsimp [h2]; rw [Category.assoc, hglue],
        Category.assoc, Category.assoc, XphiToP1C_over_base, ← Category.assoc, ← hsnd_lift,
        Category.assoc]
    have hcomp := hc1.trans hc2.symm
    have hL := spec_map_comp_inv h1 (CommRingCat.ofHom (R := CCat) (S := CPolyCat)
      (algebraMap ℂ (Polynomial ℂ))) c
    have hR := spec_map_comp_inv h2 (CommRingCat.ofHom (R := CCat) (S := CPolyCat)
      (algebraMap ℂ (Polynomial ℂ))) c
    have hEq : ((Scheme.ΓSpecIso CCat).inv ≫ (h1 ≫ Spec.map (CommRingCat.ofHom (R := CCat)
        (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ)))).appTop).hom c =
        ((Scheme.ΓSpecIso CCat).inv ≫ (h2 ≫ Spec.map (CommRingCat.ofHom (R := CCat)
        (S := CPolyCat) (algebraMap ℂ (Polynomial ℂ)))).appTop).hom c := by rw [hcomp]
    rw [hL, hR] at hEq
    exact hEq
  let tUnit : Γ(covG.X i, ⊤) :=
    ((Scheme.ΓSpecIso (GmRing CCat)).inv ≫
      (covG.f i ≫ pullback.fst (gmStruct CCat) pXphi).appTop).hom (LaurentPolynomial.T 1)
  have ht_unit : IsUnit tUnit := (LaurentPolynomial.isUnit_T (1 : ℤ)).map _
  have hact_xy : appG (covG.f i ≫ actC.act ≫ XphiToSpecAC) xAC =
      tUnit * appG (covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC) xAC ∧
      appG (covG.f i ≫ actC.act ≫ XphiToSpecAC) yAC =
      tUnit * appG (covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC) yAC := by
    let v := covG.f i ≫ mAC ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) AC).hom
    let vApp : LaurentPolynomial ℂ ⊗[ℂ] AC →+* Γ(covG.X i, ⊤) :=
      ((Scheme.ΓSpecIso _).inv ≫ v.appTop).hom
    have hvL : vApp (LaurentPolynomial.T 1 ⊗ₜ[ℂ] 1) = tUnit := by
      have hv1 : covG.f i ≫ pullback.fst (gmStruct CCat) pXphi =
          v ≫ Spec.map (CommRingCat.ofHom (R := GmRing CCat)
            (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
            Algebra.TensorProduct.includeLeftRingHom) := by
        dsimp [v]; rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_fst,
          show mAC ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 _ from pullback.lift_fst _ _ _,
          Category.comp_id]
      change vApp (LaurentPolynomial.T 1 ⊗ₜ[ℂ] 1) =
        ((Scheme.ΓSpecIso (GmRing CCat)).inv ≫
          (covG.f i ≫ pullback.fst (gmStruct CCat) pXphi).appTop).hom (LaurentPolynomial.T 1)
      rw [hv1]
      exact (spec_map_comp_inv v (CommRingCat.ofHom (R := GmRing CCat)
        (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
        Algebra.TensorProduct.includeLeftRingHom) _).symm
    have hvR : ∀ a : AC,
        vApp (1 ⊗ₜ[ℂ] a) = appG (covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC) a := by
      intro a
      have hv1 : covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC =
          v ≫ Spec.map (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
            (↑(Algebra.TensorProduct.includeRight (R := ℂ) (A := LaurentPolynomial ℂ) (B := AC)) :
              AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC)) := by
        dsimp [v]; rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_snd,
          show mAC ≫ pullback.snd _ _ = pullback.snd _ _ ≫ XphiToSpecAC from
            pullback.lift_snd _ _ _]
      change vApp (1 ⊗ₜ[ℂ] a) =
        ((Scheme.ΓSpecIso ACCat).inv ≫
          (covG.f i ≫ pullback.snd _ _ ≫ XphiToSpecAC).appTop).hom a
      rw [hv1]
      exact (spec_map_comp_inv v (CommRingCat.ofHom (R := ACCat)
        (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC))
        (↑(Algebra.TensorProduct.includeRight (R := ℂ) (A := LaurentPolynomial ℂ) (B := AC)) :
          AC →+* LaurentPolynomial ℂ ⊗[ℂ] AC)) a).symm
    have hvA : ∀ a : AC, appG (covG.f i ≫ actC.act ≫ XphiToSpecAC) a = vApp (coactAC a) := by
      intro a
      have hv1 : covG.f i ≫ actC.act ≫ XphiToSpecAC =
          v ≫ Spec.map (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) coactAC) := by
        rw [hact_AC]; simp [v, Category.assoc]
      change ((Scheme.ΓSpecIso ACCat).inv ≫ (covG.f i ≫ actC.act ≫ XphiToSpecAC).appTop).hom a = _
      rw [hv1]
      exact spec_map_comp_inv v (CommRingCat.ofHom (R := ACCat)
        (S := CommRingCat.of (LaurentPolynomial ℂ ⊗[ℂ] AC)) coactAC) a
    constructor
    · rw [hvA xAC]
      simp only [coactAC, xAC, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      rw [← mul_one (LaurentPolynomial.T 1), ← one_mul (MvPolynomial.X 0),
        ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hvL, hvR]
      simp
    · rw [hvA yAC]
      simp only [coactAC, yAC, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← mul_one (LaurentPolynomial.T 1), ← one_mul (MvPolynomial.X 1),
        ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, hvL, hvR]
      simp
  apply Polynomial.ringHom_ext
  · exact h_on_C
  · cases i
    · have hrel : ∀ (k : covG.X false ⟶ (XphiOpen false).toScheme),
          appP (k ≫ XphiToChart false) Polynomial.X *
            appG (k ≫ (XphiOpen false).ι ≫ XphiToSpecAC) xAC =
          appG (k ≫ (XphiOpen false).ι ≫ XphiToSpecAC) yAC ∧
          IsUnit (appG (k ≫ (XphiOpen false).ι ≫ XphiToSpecAC) xAC) := by
        intro k
        let kLoc : covG.X false ⟶ Spec (CommRingCat.of (Localization.Away xAC)) :=
          k ≫ IsOpenImmersion.lift D_xAC.ι ((XphiOpen false).ι ≫ XphiToSpecAC)
            (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
            (basicOpenIsoSpecAway (R := ACCat) xAC).hom
        let kApp : Localization.Away xAC →+* Γ(covG.X false, ⊤) :=
          ((Scheme.ΓSpecIso _).inv ≫ kLoc.appTop).hom
        have hkP : appP (k ≫ XphiToChart false) Polynomial.X = kApp (ratioX Polynomial.X) := by
          have h1 : k ≫ XphiToChart false = kLoc ≫ Spec.map (CommRingCat.ofHom (R := CPolyCat)
              (S := CommRingCat.of (Localization.Away xAC)) ratioX) := by
            dsimp [XphiToChart, kLoc]; simp [Category.assoc]
          dsimp only [appP]; rw [h1]
          exact spec_map_comp_inv kLoc (CommRingCat.ofHom (R := CPolyCat)
            (S := CommRingCat.of (Localization.Away xAC)) ratioX) Polynomial.X
        have hkG : ∀ a : AC,
            appG (k ≫ (XphiOpen false).ι ≫ XphiToSpecAC) a = kApp (algebraMap AC _ a) := by
          intro a
          have h1 : k ≫ (XphiOpen false).ι ≫ XphiToSpecAC =
              kLoc ≫ Spec.map (CommRingCat.ofHom (R := ACCat)
                (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _)) := by
            dsimp [kLoc]
            rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap,
              IsOpenImmersion.lift_fac]
          dsimp only [appG]; rw [h1]
          exact spec_map_comp_inv kLoc (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _)) a
        constructor
        · rw [hkP, hkG xAC, hkG yAC, ← map_mul]
          congr 1
          rw [show ratioX Polynomial.X =
              algebraMap AC (Localization.Away xAC) yAC * IsLocalization.Away.invSelf xAC from
            Polynomial.eval₂_X _ _, mul_assoc, mul_comm (IsLocalization.Away.invSelf xAC),
            IsLocalization.Away.mul_invSelf (S := Localization.Away xAC) xAC, mul_one]
        · rw [hkG xAC]
          exact (IsLocalization.Away.algebraMap_isUnit xAC).map kApp
      obtain ⟨hr1, _⟩ := hrel l
      obtain ⟨hr2, hu2⟩ := hrel pOpen
      rw [← Category.assoc, hl, Category.assoc] at hr1
      rw [← Category.assoc, ← hsnd_lift, Category.assoc] at hr2 hu2
      rw [hact_xy.1, hact_xy.2] at hr1
      have htu : IsUnit (tUnit * appG (covG.f false ≫ pullback.snd _ _ ≫ XphiToSpecAC) xAC) :=
        ht_unit.mul hu2
      apply htu.mul_right_cancel
      calc appP h1 Polynomial.X *
            (tUnit * appG (covG.f false ≫ pullback.snd _ _ ≫ XphiToSpecAC) xAC)
          = tUnit * appG (covG.f false ≫ pullback.snd _ _ ≫ XphiToSpecAC) yAC := hr1
        _ = tUnit * (appP h2 Polynomial.X *
            appG (covG.f false ≫ pullback.snd _ _ ≫ XphiToSpecAC) xAC) := by rw [hr2]
        _ = appP h2 Polynomial.X *
            (tUnit * appG (covG.f false ≫ pullback.snd _ _ ≫ XphiToSpecAC) xAC) := by ring
    · have hrel : ∀ (k : covG.X true ⟶ (XphiOpen true).toScheme),
          appP (k ≫ XphiToChart true) Polynomial.X *
            appG (k ≫ (XphiOpen true).ι ≫ XphiToSpecAC) yAC =
          appG (k ≫ (XphiOpen true).ι ≫ XphiToSpecAC) xAC ∧
          IsUnit (appG (k ≫ (XphiOpen true).ι ≫ XphiToSpecAC) yAC) := by
        intro k
        let kLoc : covG.X true ⟶ Spec (CommRingCat.of (Localization.Away yAC)) :=
          k ≫ IsOpenImmersion.lift D_yAC.ι ((XphiOpen true).ι ≫ XphiToSpecAC)
            (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
            (basicOpenIsoSpecAway (R := ACCat) yAC).hom
        let kApp : Localization.Away yAC →+* Γ(covG.X true, ⊤) :=
          ((Scheme.ΓSpecIso _).inv ≫ kLoc.appTop).hom
        have hkP : appP (k ≫ XphiToChart true) Polynomial.X = kApp (ratioY Polynomial.X) := by
          have h1 : k ≫ XphiToChart true = kLoc ≫ Spec.map (CommRingCat.ofHom (R := CPolyCat)
              (S := CommRingCat.of (Localization.Away yAC)) ratioY) := by
            dsimp [XphiToChart, kLoc]; simp [Category.assoc]
          dsimp only [appP]; rw [h1]
          exact spec_map_comp_inv kLoc (CommRingCat.ofHom (R := CPolyCat)
            (S := CommRingCat.of (Localization.Away yAC)) ratioY) Polynomial.X
        have hkG : ∀ a : AC,
            appG (k ≫ (XphiOpen true).ι ≫ XphiToSpecAC) a = kApp (algebraMap AC _ a) := by
          intro a
          have h1 : k ≫ (XphiOpen true).ι ≫ XphiToSpecAC =
              kLoc ≫ Spec.map (CommRingCat.ofHom (R := ACCat)
                (S := CommRingCat.of (Localization.Away yAC)) (algebraMap AC _)) := by
            dsimp [kLoc]
            rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap,
              IsOpenImmersion.lift_fac]
          dsimp only [appG]; rw [h1]
          exact spec_map_comp_inv kLoc (CommRingCat.ofHom (R := ACCat)
            (S := CommRingCat.of (Localization.Away yAC)) (algebraMap AC _)) a
        constructor
        · rw [hkP, hkG yAC, hkG xAC, ← map_mul]
          congr 1
          rw [show ratioY Polynomial.X =
              algebraMap AC (Localization.Away yAC) xAC * IsLocalization.Away.invSelf yAC from
            Polynomial.eval₂_X _ _, mul_assoc, mul_comm (IsLocalization.Away.invSelf yAC),
            IsLocalization.Away.mul_invSelf (S := Localization.Away yAC) yAC, mul_one]
        · rw [hkG yAC]
          exact (IsLocalization.Away.algebraMap_isUnit yAC).map kApp
      obtain ⟨hr1, _⟩ := hrel l
      obtain ⟨hr2, hu2⟩ := hrel pOpen
      rw [← Category.assoc, hl, Category.assoc] at hr1
      rw [← Category.assoc, ← hsnd_lift, Category.assoc] at hr2 hu2
      rw [hact_xy.1, hact_xy.2] at hr1
      have htu : IsUnit (tUnit * appG (covG.f true ≫ pullback.snd _ _ ≫ XphiToSpecAC) yAC) :=
        ht_unit.mul hu2
      apply htu.mul_right_cancel
      calc appP h1 Polynomial.X *
            (tUnit * appG (covG.f true ≫ pullback.snd _ _ ≫ XphiToSpecAC) yAC)
          = tUnit * appG (covG.f true ≫ pullback.snd _ _ ≫ XphiToSpecAC) xAC := hr1
        _ = tUnit * (appP h2 Polynomial.X *
            appG (covG.f true ≫ pullback.snd _ _ ≫ XphiToSpecAC) yAC) := by rw [hr2]
        _ = appP h2 Polynomial.X *
            (tUnit * appG (covG.f true ≫ pullback.snd _ _ ≫ XphiToSpecAC) yAC) := by ring

private noncomputable def ptAC (c : ℂ) : Spec CCat ⟶ Xphi :=
  let ptW : Spec CCat ⟶ WSch :=
    Spec.map (CommRingCat.ofHom (R := ACat) (S := CCat)
      (MvPolynomial.eval₂Hom ((Int.castRingHom ℂ).comp ev0) ![1, c]))
  let ptX : Spec CCat ⟶ XSch :=
    IsOpenImmersion.lift UX.ι ptW (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      left; left
      change xA ∉ Ideal.comap _ q.asIdeal
      intro hx
      have h1 : (1 : ℂ) ∈ q.asIdeal := by simpa [xA] using hx
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one))
  pullback.lift ptX (𝟙 (Spec CCat)) (by
    dsimp [ptX]
    rw [IsOpenImmersion.lift_fac_assoc, ← Spec.map_comp, Category.id_comp]
    congr 1; apply CommRingCat.hom_ext; ext n; simp)

private lemma ptAC_comp_XphiToP1C (c : ℂ) :
    ptAC c ≫ XphiToP1C =
      Spec.map (CommRingCat.ofHom (R := CPolyCat) (S := CCat) (Polynomial.evalRingHom c)) ≫
        P1ι false := by
  have hAC : ptAC c ≫ XphiToSpecAC =
      Spec.map (CommRingCat.ofHom (R := ACCat) (S := CCat) (MvPolynomial.eval ![1, c])) := by
    dsimp [ptAC, XphiToSpecAC]
    rw [← Category.assoc, ← Iso.eq_comp_inv, WphiToSpecAC_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst,
        pullback.lift_fst,
        pullback.lift_fst_assoc, IsOpenImmersion.lift_fac, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a0; simp [evalAC, mapAtoAC]
      · intro i; fin_cases i <;> simp [evalAC, mapAtoAC, xA, yA]
    · rw [Category.assoc, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd,
        pullback.lift_snd,
        Category.comp_id, pullback.lift_snd, ← Spec.map_comp, ← Spec.map_comp]
      have h : CommRingCat.ofHom (R := CCat) (S := CommRingCat.of (A ⊗[ℤ] ℂ))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := ℂ)) : ℂ →+* A ⊗[ℤ] ℂ) ≫
          CommRingCat.ofHom (R := CommRingCat.of (A ⊗[ℤ] ℂ)) (S := ACCat) evalAC ≫
          CommRingCat.ofHom (R := ACCat) (S := CCat) (MvPolynomial.eval ![1, c]) = 𝟙 CCat := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro z; simp [evalAC]
      rw [Category.assoc, h, Spec.map_id]
  have hmem : Set.range (ptAC c).base ⊆ Set.range (XphiOpen false).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q, rfl⟩
    change (ptAC c ≫ XphiToSpecAC).base q ∈ (D_xAC : Set (Spec ACCat))
    rw [hAC]
    change xAC ∉ Ideal.comap _ q.asIdeal
    intro hx
    have h1 : (1 : ℂ) ∈ q.asIdeal := by simpa [xAC] using hx
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let l : Spec CCat ⟶ (XphiOpen false).toScheme :=
    IsOpenImmersion.lift (XphiOpen false).ι (ptAC c) hmem
  have hl : l ≫ (XphiOpen false).ι = ptAC c := IsOpenImmersion.lift_fac _ _ _
  rw [← hl, Category.assoc]
  have hglue : (XphiOpen false).ι ≫ XphiToP1C = XphiToChart false ≫ P1ι false :=
    Scheme.Cover.ι_glueMorphisms XphiCover (fun j => XphiToChart j ≫ P1ι j) XphiToChart_glue false
  rw [hglue, ← Category.assoc]
  congr 1
  dsimp [XphiToChart]
  let liftPt : Localization.Away xAC →+* ℂ :=
    IsLocalization.Away.lift xAC (g := (MvPolynomial.eval ![1, c] : AC →+* ℂ))
      (by simpa [xAC] using (isUnit_one : IsUnit (1 : ℂ)))
  have hloc : l ≫ IsOpenImmersion.lift D_xAC.ι ((XphiOpen false).ι ≫ XphiToSpecAC)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hz) ≫
        (basicOpenIsoSpecAway (R := ACCat) xAC).hom =
      Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away xAC)) (S := CCat)
        liftPt) := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := ACCat)
        (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _))) :=
      IsOpenImmersion.of_isLocalization xAC
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (R := ACCat)
      (S := CommRingCat.of (Localization.Away xAC)) (algebraMap AC _)))]
    rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap (R := ACCat) xAC,
      IsOpenImmersion.lift_fac, ← Category.assoc, hl, hAC, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp [liftPt]
  rw [reassoc_of% hloc, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro z; simp [ratioX, liftPt]
  · change liftPt (ratioX Polynomial.X) = Polynomial.evalRingHom c Polynomial.X
    have hrX : ratioX Polynomial.X =
        algebraMap AC (Localization.Away xAC) yAC * IsLocalization.Away.invSelf xAC := by
      dsimp [ratioX]; exact Polynomial.eval₂_X _ _
    have hinv : liftPt (IsLocalization.Away.invSelf xAC) = 1 := by
      have h1 := congr_arg liftPt (IsLocalization.Away.mul_invSelf xAC)
      rw [map_mul, map_one] at h1
      have hx1 : liftPt (algebraMap AC (Localization.Away xAC) xAC) = 1 := by
        dsimp [liftPt]; rw [IsLocalization.Away.lift_eq]; simp [xAC]
      rw [hx1, one_mul] at h1
      exact h1
    have hyc : liftPt (algebraMap AC (Localization.Away xAC) yAC) = c := by
      dsimp [liftPt]; rw [IsLocalization.Away.lift_eq]; simp [yAC]
    rw [hrX, map_mul, hyc, hinv, mul_one]
    exact (Polynomial.eval_X (x := c)).symm

private lemma not_isCategoricalQuotient_baseChange
    (actC : GmAction CCat Xphi (pullback.snd pX (Spec.map phiZC)))
    (hactC : IsBaseChangeAction phiZC actX actC) :
    ¬ ∃ π' : Xphi ⟶ pullback pY (Spec.map phiZC),
      IsCategoricalQuotient CCat Xphi (pullback.snd pX (Spec.map phiZC))
        actC (pullback pY (Spec.map phiZC)) (pullback.snd pY (Spec.map phiZC)) π' := by
  rintro ⟨π', hπ'⟩
  have : IsIso (pullback.snd pY (Spec.map phiZC)) := isIso_pY_baseChange
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hπ'.universal P1C pP1C XphiToP1C
    XphiToP1C_over_base (XphiToP1C_invariant actC hactC)
  have hpt_eq : ptAC 0 ≫ π' = ptAC 1 ≫ π' := by
    rw [← cancel_mono (pullback.snd pY (Spec.map phiZC)),
      Category.assoc, Category.assoc, hπ'.over_base]
    dsimp [ptAC]
    rw [pullback.lift_snd, pullback.lift_snd]
  have hP1_eq : ptAC 0 ≫ XphiToP1C = ptAC 1 ≫ XphiToP1C := by
    rw [← hg, ← Category.assoc, ← Category.assoc, hpt_eq]
  rw [ptAC_comp_XphiToP1C 0, ptAC_comp_XphiToP1C 1] at hP1_eq
  have hSpec_eq := (cancel_mono (P1ι false)).mp hP1_eq
  have hRing_eq := Spec.map_injective hSpec_eq
  have h01 := congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom hRing_eq))
    Polynomial.X
  simp at h01

/-! ### Section 8: Categorical quotient proof for `piX : XSch ⟶ YSch` -/

/-! #### Section 8.1: Universal Laurent-point invariance & algebraic `𝔾_m`-invariance (`Lemma A`) -/

private lemma comp_base_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).base x = g.base (f.base x) := rfl

private lemma finsupp_degree_fin2 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  change ∑ i ∈ m.support, m i = m 0 + m 1
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_two]

private lemma gm_inv_laurent_point {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    {S : Type} [CommRing S] (θ : A →+* S)
    (m : Spec (CommRingCat.of S) ⟶ XSch)
    (hm : m ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of S) θ))
    (m' : Spec (CommRingCat.of (LaurentPolynomial S)) ⟶ XSch)
    (hm' : m' ≫ UX.ι =
      Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial S))
        (MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (θ.comp MvPolynomial.C))
          ![LaurentPolynomial.T 1 * LaurentPolynomial.C (θ xA),
            LaurentPolynomial.T 1 * LaurentPolynomial.C (θ yA)]))) :
    m' ≫ f =
      Spec.map (CommRingCat.ofHom (R := CommRingCat.of S)
        (S := CommRingCat.of (LaurentPolynomial S)) LaurentPolynomial.C) ≫ m ≫ f := by
  let LS := CommRingCat.of (LaurentPolynomial S)
  let u_g : Spec LS ⟶ Gm ZCat :=
    Spec.map (CommRingCat.ofHom (R := GmRing ZCat) (S := LS)
      (AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom S)))
  let u_x : Spec LS ⟶ XSch :=
    Spec.map (CommRingCat.ofHom (R := CommRingCat.of S) (S := LS) LaurentPolynomial.C) ≫ m
  have hcond : u_g ≫ gmStruct ZCat = u_x ≫ pX := by
    dsimp [u_g, u_x]
    rw [Category.assoc, reassoc_of% hm, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro n
    change (AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom S))
        (algebraMap ℤ (LaurentPolynomial ℤ) n) =
      LaurentPolynomial.C (θ (algebraMap ℤ A n))
    rw [eq_intCast, eq_intCast, map_intCast, map_intCast, map_intCast]
  let u : Spec LS ⟶ pullback (gmStruct ZCat) pX := pullback.lift u_g u_x hcond
  have hu_act : u ≫ actX.act = m' := by
    apply (cancel_mono UX.ι).mp
    dsimp only [actX]
    rw [Category.assoc, actX_hom_comp_ι, hm']
    let mXW := pullback.map (gmStruct ZCat) pX (gmStruct ZCat) pW (𝟙 _) UX.ι (𝟙 _)
      (by simp) (by simp)
    let v : Spec LS ⟶ Spec (CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) :=
      u ≫ mXW ≫ (pullbackSpecIso ℤ (LaurentPolynomial ℤ) A).hom
    let coHom : ACat ⟶ CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A) :=
      CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A)) coactA
    let targetHom : ACat ⟶ LS :=
      CommRingCat.ofHom (R := ACat) (S := LS)
        (MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (θ.comp MvPolynomial.C))
          ![LaurentPolynomial.T 1 * LaurentPolynomial.C (θ xA),
            LaurentPolynomial.T 1 * LaurentPolynomial.C (θ yA)])
    have hact_eq : u ≫ mXW ≫ actW_hom = v ≫ Spec.map coHom := by
      dsimp [actW_hom, v, coHom]; simp only [Category.assoc]
    change u ≫ mXW ≫ actW_hom = Spec.map targetHom
    rw [hact_eq]
    apply spec_hom_ext_inv
    let vApp : LaurentPolynomial ℤ ⊗[ℤ] A →+* Γ(Spec LS, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))).inv ≫ v.appTop).hom
    let gApp : LaurentPolynomial ℤ →+* Γ(Spec LS, ⊤) :=
      ((Scheme.ΓSpecIso (GmRing ZCat)).inv ≫ u_g.appTop).hom
    let xApp : A →+* Γ(Spec LS, ⊤) :=
      ((Scheme.ΓSpecIso ACat).inv ≫ (u_x ≫ UX.ι).appTop).hom
    have hvL : ∀ t, vApp (t ⊗ₜ[ℤ] 1) = gApp t := by
      intro t
      have h1 : u_g = v ≫ Spec.map (CommRingCat.ofHom (R := GmRing ZCat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          Algebra.TensorProduct.includeLeftRingHom) := by
        dsimp only [v]
        rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_fst]
        dsimp only [mXW, u]
        rw [pullback.lift_fst, Category.comp_id, pullback.lift_fst]
      change vApp (t ⊗ₜ[ℤ] 1) = ((Scheme.ΓSpecIso (GmRing ZCat)).inv ≫ u_g.appTop).hom t
      rw [h1]
      exact (spec_map_comp_inv v (CommRingCat.ofHom (R := GmRing ZCat)
        (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
        Algebra.TensorProduct.includeLeftRingHom) t).symm
    have hvR : ∀ a, vApp (1 ⊗ₜ[ℤ] a) = xApp a := by
      intro a
      have h1 : u_x ≫ UX.ι = v ≫ Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
          (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
            A →+* LaurentPolynomial ℤ ⊗[ℤ] A)) := by
        dsimp only [v]
        rw [Category.assoc u, Category.assoc mXW, pullbackSpecIso_hom_snd]
        dsimp only [mXW, u]
        rw [pullback.lift_snd, pullback.lift_snd_assoc]
      change vApp (1 ⊗ₜ[ℤ] a) = ((Scheme.ΓSpecIso ACat).inv ≫ (u_x ≫ UX.ι).appTop).hom a
      rw [h1]
      exact (spec_map_comp_inv v (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (LaurentPolynomial ℤ ⊗[ℤ] A))
        (↑(Algebra.TensorProduct.includeRight (R := ℤ) (A := LaurentPolynomial ℤ) (B := A)) :
          A →+* LaurentPolynomial ℤ ⊗[ℤ] A)) a).symm
    have hg_eval : ∀ t, gApp t = (Scheme.ΓSpecIso LS).inv.hom
        (AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom S) t) := by
      intro t
      have h1 := spec_map_comp_inv (𝟙 (Spec LS))
        (CommRingCat.ofHom (R := GmRing ZCat) (S := LS)
          (AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom S))) t
      rw [Category.id_comp] at h1
      simpa [gApp, u_g] using h1
    have hx_eval : ∀ a, xApp a = (Scheme.ΓSpecIso LS).inv.hom (LaurentPolynomial.C (θ a)) := by
      intro a
      have hux : u_x ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat) (S := LS)
          (LaurentPolynomial.C.comp θ)) := by
        dsimp only [u_x]; rw [Category.assoc, hm, ← Spec.map_comp]; rfl
      have h1 := spec_map_comp_inv (𝟙 (Spec LS))
        (CommRingCat.ofHom (R := ACat) (S := LS) (LaurentPolynomial.C.comp θ)) a
      rw [Category.id_comp] at h1
      change ((Scheme.ΓSpecIso ACat).inv ≫ (u_x ≫ UX.ι).appTop).hom a = _
      rw [hux]
      simpa using h1
    have ht_eval : ∀ a, ((Scheme.ΓSpecIso ACat).inv ≫ (Spec.map targetHom).appTop).hom a =
        (Scheme.ΓSpecIso LS).inv.hom (targetHom.hom a) := by
      intro a
      have h1 := spec_map_comp_inv (𝟙 (Spec LS)) targetHom a
      rw [Category.id_comp] at h1
      simpa using h1
    apply MvPolynomial.ringHom_ext
    · intro a0
      rw [spec_map_comp_inv v coHom (MvPolynomial.C a0), ht_eval (MvPolynomial.C a0)]
      change vApp (coactA (MvPolynomial.C a0)) = _
      rw [coactA_C, hvR, hx_eval]
      simp [targetHom]
    · intro i; fin_cases i
      · change ((Scheme.ΓSpecIso ACat).inv ≫ (v ≫ Spec.map coHom).appTop).hom xA =
          ((Scheme.ΓSpecIso ACat).inv ≫ (Spec.map targetHom).appTop).hom xA
        rw [spec_map_comp_inv v coHom xA, ht_eval xA]
        change vApp (coactA xA) = _
        rw [coactA_xA,
          show (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] xA =
            ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (1 : A)) *
            ((1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] xA) from by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
          map_mul, hvL, hvR, hg_eval, hx_eval, mapRingHom_T, ← map_mul]
        simp [targetHom, xA]
      · change ((Scheme.ΓSpecIso ACat).inv ≫ (v ≫ Spec.map coHom).appTop).hom yA =
          ((Scheme.ΓSpecIso ACat).inv ≫ (Spec.map targetHom).appTop).hom yA
        rw [spec_map_comp_inv v coHom yA, ht_eval yA]
        change vApp (coactA yA) = _
        rw [coactA_yA,
          show (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] yA =
            ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] (1 : A)) *
            ((1 : LaurentPolynomial ℤ) ⊗ₜ[ℤ] yA) from by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
          map_mul, hvL, hvR, hg_eval, hx_eval, mapRingHom_T, ← map_mul]
        simp [targetHom, yA]
  calc m' ≫ f = (u ≫ actX.act) ≫ f := by rw [hu_act]
    _ = u ≫ (actX.act ≫ f) := Category.assoc _ _ _
    _ = u ≫ (pullback.snd (gmStruct ZCat) pX ≫ f) := by rw [hf_inv]
    _ = (u ≫ pullback.snd (gmStruct ZCat) pX) ≫ f := (Category.assoc _ _ _).symm
    _ = u_x ≫ f := by rw [pullback.lift_snd]
    _ = Spec.map (CommRingCat.ofHom (R := CommRingCat.of S) (S := LS) LaurentPolynomial.C) ≫
          m ≫ f := Category.assoc _ _ _

private lemma laurent_T_mul_C {B : Type*} [CommRing B] (n : ℤ) (b : B) :
    (LaurentPolynomial.T n : LaurentPolynomial B) * LaurentPolynomial.C b =
      AddMonoidAlgebra.single n b := by
  change AddMonoidAlgebra.single n (1 : B) * AddMonoidAlgebra.single (0 : ℤ) b =
    AddMonoidAlgebra.single n b
  rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

private lemma laurent_coeff_T_mul_C {B : Type*} [CommRing B] (n d : ℤ) (b : B) :
    ((LaurentPolynomial.T n : LaurentPolynomial B) * LaurentPolynomial.C b).coeff d =
      if n = d then b else 0 := by
  rw [laurent_T_mul_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma laurent_coeff_mul_T_mul_C {B : Type*} [CommRing B]
    (L : LaurentPolynomial B) (n d : ℤ) (b : B) :
    (L * ((LaurentPolynomial.T n : LaurentPolynomial B) * LaurentPolynomial.C b)).coeff d =
      L.coeff (d - n) * b := by
  rw [laurent_T_mul_C]
  exact AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (d - n) (fun m' _ => by omega)

private noncomputable def laurCoact (R0 : Type*) [CommRing R0] :
    MvPolynomial (Fin 2) R0 →+* LaurentPolynomial (MvPolynomial (Fin 2) R0) :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C)
    ![LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 0),
      LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 1)]

private lemma coeff_coeff_laurCoact {R0 : Type*} [CommRing R0]
    (P : MvPolynomial (Fin 2) R0) (d : ℤ) (m : Fin 2 →₀ ℕ) :
    ((laurCoact R0 P).coeff d).coeff m =
      if ((m 0 + m 1 : ℕ) : ℤ) = d then P.coeff m else 0 := by
  induction P using MvPolynomial.induction_on generalizing d m with
  | C a =>
    have hC : laurCoact R0 (MvPolynomial.C a) = LaurentPolynomial.C (MvPolynomial.C a) := by
      dsimp [laurCoact]; rw [MvPolynomial.eval₂_C]; rfl
    rw [hC, LaurentPolynomial.C_apply]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : m 0 + m 1 ≠ 0 := by
          intro h0; apply hm; ext j; fin_cases j <;> simp <;> omega
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm), if_neg (by omega)]
    · rw [if_neg hd, MvPolynomial.coeff_zero]
      by_cases hm : m = 0
      · subst hm; simp [eq_comm, hd]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]; simp
  | add p q hp hq =>
    rw [map_add,
      show (laurCoact R0 p + laurCoact R0 q).coeff d =
        (laurCoact R0 p).coeff d + (laurCoact R0 q).coeff d from rfl,
      MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    by_cases h : ((m 0 + m 1 : ℕ) : ℤ) = d <;> simp only [h, ↓reduceIte, add_zero]
  | mul_X p i hp =>
    have hX : laurCoact R0 (MvPolynomial.X i) =
        LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X i) := by
      fin_cases i <;> dsimp [laurCoact] <;> simp
    rw [map_mul, hX, laurent_coeff_mul_T_mul_C, MvPolynomial.coeff_mul_X',
      MvPolynomial.coeff_mul_X']
    by_cases hmem : i ∈ m.support
    · rw [if_pos hmem, if_pos hmem, hp]
      have hmi : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
      have hdeg : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 +
          (m - Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 : ℕ) : ℤ) = d - 1 ↔
          ((m 0 + m 1 : ℕ) : ℤ) = d := by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          have h01 : ((0 : Fin 2) = 1) = False := by decide
          simp only [↓reduceIte, h01]
          omega
        · simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          have h10 : ((1 : Fin 2) = 0) = False := by decide
          simp only [↓reduceIte, h10]
          omega
      by_cases hd : ((m 0 + m 1 : ℕ) : ℤ) = d
      · rw [if_pos (hdeg.mpr hd), if_pos hd]
      · rw [if_neg (fun h => hd (hdeg.mp h)), if_neg hd]
    · rw [if_neg hmem, if_neg hmem]; simp

private lemma mv_X_mul_eq_zero {R0 : Type*} [CommRing R0] (i : Fin 2)
    (P : MvPolynomial (Fin 2) R0) (h : P * MvPolynomial.X i = 0) : P = 0 := by
  ext m
  rw [← MvPolynomial.coeff_mul_X m i P, h, MvPolynomial.coeff_zero, MvPolynomial.coeff_zero]

private lemma mv_X_pow_le_nzd {R0 : Type*} [CommRing R0] (i : Fin 2) :
    Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin 2) R0) ≤
      nonZeroDivisors (MvPolynomial (Fin 2) R0) := by
  rintro _ ⟨k, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro P hP
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    apply ih
    apply mv_X_mul_eq_zero i
    dsimp only at hP
    rwa [pow_succ, ← mul_assoc] at hP

private lemma mv_X01_pow_le_nzd {R0 : Type*} [CommRing R0] :
    Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R0) ≤
      nonZeroDivisors (MvPolynomial (Fin 2) R0) := by
  rintro _ ⟨k, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro P hP
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    apply ih
    apply mv_X_mul_eq_zero 0
    apply mv_X_mul_eq_zero 1
    dsimp only at hP
    rwa [pow_succ, ← mul_assoc, ← mul_assoc] at hP

private lemma coeff_mul_X_pow_add {R0 : Type*} [CommRing R0] (i : Fin 2) (r : ℕ)
    (P : MvPolynomial (Fin 2) R0) (m : Fin 2 →₀ ℕ) :
    (P * (MvPolynomial.X i) ^ r).coeff (m + r • Finsupp.single i 1) = P.coeff m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, succ_nsmul, ← add_assoc, MvPolynomial.coeff_mul_X, ih]

private lemma coeff_mul_X_pow_lt {R0 : Type*} [CommRing R0] (i : Fin 2) (r : ℕ)
    (P : MvPolynomial (Fin 2) R0) (m : Fin 2 →₀ ℕ) (h : m i < r) :
    (P * (MvPolynomial.X i) ^ r).coeff m = 0 := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, MvPolynomial.coeff_mul_X']
    split_ifs with hmem
    · have hmi : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
      apply ih
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · rfl

private noncomputable def laurCoactAwayX (R0 : Type*) [CommRing R0] (i : Fin 2) :
    Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) R0) →+*
      LaurentPolynomial (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) R0)) :=
  IsLocalization.Away.lift (MvPolynomial.X i)
    (g := (AddMonoidAlgebra.mapRingHom (M := ℤ)
      (algebraMap (MvPolynomial (Fin 2) R0)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) R0)))).comp (laurCoact R0))
    (by
      have hXi : laurCoact R0 (MvPolynomial.X i) =
          LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X i) := by
        fin_cases i <;> dsimp [laurCoact] <;> simp
      rw [RingHom.comp_apply, hXi, map_mul, mapRingHom_T, mapRingHom_C]
      exact (LaurentPolynomial.isUnit_T (1 : ℤ)).mul
        ((IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i)).map LaurentPolynomial.C))

private lemma laurCoact_inv_eq_C {R0 : Type*} [CommRing R0]
    (s_x : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0))
    (s_y : Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) R0))
    (hsx : laurCoactAwayX R0 0 s_x = LaurentPolynomial.C s_x)
    (hsy : laurCoactAwayX R0 1 s_y = LaurentPolynomial.C s_y)
    (hx_u : IsUnit (algebraMap (MvPolynomial (Fin 2) R0)
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R0))
      (MvPolynomial.X 0)))
    (hy_u : IsUnit (algebraMap (MvPolynomial (Fin 2) R0)
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R0))
      (MvPolynomial.X 1)))
    (hxy : IsLocalization.Away.lift (MvPolynomial.X 0) hx_u s_x =
      IsLocalization.Away.lift (MvPolynomial.X 1) hy_u s_y) :
    ∃ c0 : R0,
      s_x = algebraMap (MvPolynomial (Fin 2) R0) _ (MvPolynomial.C c0) ∧
      s_y = algebraMap (MvPolynomial (Fin 2) R0) _ (MvPolynomial.C c0) := by
  let B := MvPolynomial (Fin 2) R0
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj (MvPolynomial.X 0 : B) s_x
  obtain ⟨k, Q, hQ⟩ := IsLocalization.Away.surj (MvPolynomial.X 1 : B) s_y
  have hP_homog : ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 ≠ n → P.coeff m = 0 := by
    intro m hm
    have h1 := congr_arg (laurCoactAwayX R0 0) hP
    rw [map_mul, map_pow, hsx] at h1
    have hX0 : laurCoactAwayX R0 0 (algebraMap B _ (MvPolynomial.X 0)) =
        LaurentPolynomial.T 1 * LaurentPolynomial.C (algebraMap B _ (MvPolynomial.X 0)) := by
      dsimp [laurCoactAwayX]
      rw [IsLocalization.Away.lift_eq, RingHom.comp_apply]
      have : laurCoact R0 (MvPolynomial.X 0) =
          LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 0) := by
        dsimp [laurCoact]; simp
      rw [this, map_mul, mapRingHom_T, mapRingHom_C]
    have hTpow : ∀ k : ℕ, (LaurentPolynomial.T (1 : ℤ) :
        LaurentPolynomial (Localization.Away (MvPolynomial.X 0 : B))) ^ k =
        LaurentPolynomial.T (k : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        congr 1
    rw [hX0, mul_pow, hTpow n, ← map_pow] at h1
    have hL : LaurentPolynomial.C s_x *
        (LaurentPolynomial.T (n : ℤ) *
          LaurentPolynomial.C (algebraMap B _ (MvPolynomial.X 0) ^ n)) =
        LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.C (algebraMap B _ P) := by
      rw [← hP, map_mul]; ring
    rw [hL] at h1
    have hR : laurCoactAwayX R0 0 (algebraMap B _ P) =
        AddMonoidAlgebra.mapRingHom (M := ℤ) (algebraMap B _) (laurCoact R0 P) := by
      dsimp [laurCoactAwayX]; rw [IsLocalization.Away.lift_eq]; rfl
    rw [hR] at h1
    have hcoeff := congr_arg (fun L : LaurentPolynomial _ => L.coeff ((m 0 + m 1 : ℕ) : ℤ)) h1
    rw [laurent_coeff_T_mul_C, AddMonoidAlgebra.coeff_mapRingHom] at hcoeff
    have hne : (n : ℤ) ≠ ((m 0 + m 1 : ℕ) : ℤ) := by omega
    rw [if_neg hne] at hcoeff
    have hinj := IsLocalization.injective (Localization.Away (MvPolynomial.X 0 : B))
      (mv_X_pow_le_nzd (R0 := R0) 0)
    have h0 : (laurCoact R0 P).coeff ((m 0 + m 1 : ℕ) : ℤ) = 0 := hinj (by simpa using hcoeff.symm)
    have hcm := congr_arg (MvPolynomial.coeff m) h0
    rw [coeff_coeff_laurCoact, if_pos rfl, MvPolynomial.coeff_zero] at hcm
    exact hcm
  have hPQ : P * (MvPolynomial.X 1) ^ k = Q * (MvPolynomial.X 0) ^ n := by
    have hinj := IsLocalization.injective
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : B))
      (mv_X01_pow_le_nzd (R0 := R0))
    apply hinj
    have h1 := congr_arg (IsLocalization.Away.lift (MvPolynomial.X 0) hx_u) hP
    have h2 := congr_arg (IsLocalization.Away.lift (MvPolynomial.X 1) hy_u) hQ
    simp only [map_mul, map_pow, IsLocalization.Away.lift_eq] at h1 h2 ⊢
    rw [← h1, ← h2, hxy]; ring
  let c0 : R0 := P.coeff (n • Finsupp.single 0 1)
  have hP_eq : P = MvPolynomial.C c0 * (MvPolynomial.X 0 : B) ^ n := by
    ext m
    by_cases hm : m = n • Finsupp.single 0 1
    · subst hm
      have := coeff_mul_X_pow_add 0 n (MvPolynomial.C c0) 0
      rw [zero_add] at this
      rw [this, MvPolynomial.coeff_C, if_pos rfl]
    · have hR0 : (MvPolynomial.C c0 * (MvPolynomial.X 0 : B) ^ n).coeff m = 0 := by
        rw [show MvPolynomial.C c0 * (MvPolynomial.X 0 : B) ^ n =
            MvPolynomial.monomial (n • Finsupp.single 0 1) c0 from by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one, MvPolynomial.monomial_eq,
            Finsupp.prod_single_index (by simp)]]
        rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hm)]
      rw [hR0]
      by_cases hdeg : m 0 + m 1 = n
      · have hlt : m 0 < n := by
          by_contra hge
          apply hm; ext j; fin_cases j <;> simp <;> omega
        have hc := coeff_mul_X_pow_add 1 k P m
        rw [← hc, hPQ]
        apply coeff_mul_X_pow_lt 0 n Q
        simp [hlt]
      · exact hP_homog m hdeg
  have hQ_eq : Q = MvPolynomial.C c0 * (MvPolynomial.X 1 : B) ^ k := by
    have hmul : (Q - MvPolynomial.C c0 * (MvPolynomial.X 1 : B) ^ k) *
        (MvPolynomial.X 0 : B) ^ n = 0 := by
      rw [sub_mul, ← hPQ, hP_eq]; ring
    have hmem_pow : (MvPolynomial.X 0 : B) ^ n ∈ Submonoid.powers (MvPolynomial.X 0 : B) :=
      ⟨n, rfl⟩
    have hnzd := mv_X_pow_le_nzd (R0 := R0) 0 hmem_pow
    rw [mem_nonZeroDivisors_iff_right] at hnzd
    exact sub_eq_zero.mp (hnzd _ hmul)
  refine ⟨c0, ?_, ?_⟩
  · have hu : IsUnit ((algebraMap B (Localization.Away (MvPolynomial.X 0 : B))
        (MvPolynomial.X 0)) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0)).pow n
    apply hu.mul_right_cancel
    rw [hP, hP_eq, map_mul, map_pow]
  · have hu : IsUnit ((algebraMap B (Localization.Away (MvPolynomial.X 1 : B))
        (MvPolynomial.X 1)) ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 1)).pow k
    apply hu.mul_right_cancel
    rw [hQ, hQ_eq, map_mul, map_pow]

private lemma laurCoact_inv_poly_eq_C {R0 : Type*} [CommRing R0]
    (s : MvPolynomial (Fin 2) R0) (hs : laurCoact R0 s = LaurentPolynomial.C s) :
    s = MvPolynomial.C (s.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : ((m 0 + m 1 : ℕ) : ℤ) ≠ 0 := by
      intro h0
      apply hm; ext j; fin_cases j <;> simp <;> omega
    have hcoeff := congr_arg (fun L : LaurentPolynomial _ => L.coeff ((m 0 + m 1 : ℕ) : ℤ)) hs
    rw [LaurentPolynomial.C_apply, if_neg hne] at hcoeff
    have hcm := congr_arg (MvPolynomial.coeff m) hcoeff
    rw [coeff_coeff_laurCoact, if_pos rfl, MvPolynomial.coeff_zero] at hcm
    rw [hcm, MvPolynomial.coeff_C, if_neg (Ne.symm hm)]

private noncomputable def awayCEquiv {D : Type*} [CommRing D] (u : D) :
    Localization.Away (MvPolynomial.C u : MvPolynomial (Fin 2) D) ≃+*
      MvPolynomial (Fin 2) (Localization.Away u) :=
  let BD := MvPolynomial (Fin 2) D
  have hfwd_u : IsUnit (MvPolynomial.map (algebraMap D (Localization.Away u))
      (MvPolynomial.C u : BD)) := by
    rw [MvPolynomial.map_C]
    exact (IsLocalization.Away.algebraMap_isUnit u).map MvPolynomial.C
  let fwd : Localization.Away (MvPolynomial.C u : BD) →+*
      MvPolynomial (Fin 2) (Localization.Away u) :=
    IsLocalization.Away.lift (MvPolynomial.C u : BD)
      (g := MvPolynomial.map (algebraMap D (Localization.Away u))) hfwd_u
  let bwd : MvPolynomial (Fin 2) (Localization.Away u) →+*
      Localization.Away (MvPolynomial.C u : BD) :=
    MvPolynomial.eval₂Hom
      (IsLocalization.Away.lift u
        (g := (algebraMap BD (Localization.Away (MvPolynomial.C u : BD))).comp MvPolynomial.C)
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (MvPolynomial.C u : BD))
          (MvPolynomial.C u : BD)))
      ![algebraMap BD _ (MvPolynomial.X 0), algebraMap BD _ (MvPolynomial.X 1)]
  have hfwd : ∀ p : BD, fwd (algebraMap BD _ p) =
      MvPolynomial.map (algebraMap D (Localization.Away u)) p :=
    fun p => IsLocalization.Away.lift_eq (MvPolynomial.C u) hfwd_u p
  RingEquiv.ofRingHom fwd bwd
    (by
      apply MvPolynomial.ringHom_ext'
      · apply IsLocalization.ringHom_ext (Submonoid.powers u)
        apply RingHom.ext; intro a
        change fwd (bwd (MvPolynomial.C (algebraMap D _ a))) = MvPolynomial.C (algebraMap D _ a)
        dsimp only [bwd]
        rw [MvPolynomial.eval₂Hom_C, IsLocalization.Away.lift_eq]
        dsimp only [RingHom.comp_apply]
        rw [hfwd, MvPolynomial.map_C]
      · intro i
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · change fwd (bwd (MvPolynomial.X 0)) = MvPolynomial.X 0
          dsimp only [bwd]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, hfwd, MvPolynomial.map_X]
        · change fwd (bwd (MvPolynomial.X 1)) = MvPolynomial.X 1
          dsimp only [bwd]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
            hfwd, MvPolynomial.map_X])
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.C u : BD))
      apply MvPolynomial.ringHom_ext
      · intro a
        change bwd (fwd (algebraMap BD _ (MvPolynomial.C a))) = algebraMap BD _ (MvPolynomial.C a)
        rw [hfwd, MvPolynomial.map_C]
        dsimp only [bwd]
        rw [MvPolynomial.eval₂Hom_C, IsLocalization.Away.lift_eq]; rfl
      · intro i
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · change bwd (fwd (algebraMap BD _ (MvPolynomial.X 0))) = algebraMap BD _ (MvPolynomial.X 0)
          rw [hfwd, MvPolynomial.map_X]
          dsimp only [bwd]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
        · change bwd (fwd (algebraMap BD _ (MvPolynomial.X 1))) = algebraMap BD _ (MvPolynomial.X 1)
          rw [hfwd, MvPolynomial.map_X]
          dsimp only [bwd]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero])

private lemma awayCEquiv_algebraMap {D : Type*} [CommRing D] (u : D) (p : MvPolynomial (Fin 2) D) :
    awayCEquiv u (algebraMap _ _ p) = MvPolynomial.map (algebraMap D (Localization.Away u)) p :=
  IsLocalization.Away.lift_eq (MvPolynomial.C u)
    (by
      rw [MvPolynomial.map_C]
      exact (IsLocalization.Away.algebraMap_isUnit u).map MvPolynomial.C) p

private noncomputable def awayXiCEquiv {D : Type*} [CommRing D] (h : D) (i : Fin 2) :
    Localization.Away (MvPolynomial.X i * MvPolynomial.C h : MvPolynomial (Fin 2) D) ≃+*
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) (Localization.Away h)) :=
  let BD := MvPolynomial (Fin 2) D
  let B := MvPolynomial (Fin 2) (Localization.Away h)
  have hfwd_u : IsUnit (((algebraMap B (Localization.Away (MvPolynomial.X i : B))).comp
      (MvPolynomial.map (algebraMap D (Localization.Away h))))
      (MvPolynomial.X i * MvPolynomial.C h : BD)) := by
    rw [RingHom.comp_apply, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i : B)).mul
      (((IsLocalization.Away.algebraMap_isUnit h).map MvPolynomial.C).map (algebraMap B _))
  let fwd : Localization.Away (MvPolynomial.X i * MvPolynomial.C h : BD) →+*
      Localization.Away (MvPolynomial.X i : B) :=
    IsLocalization.Away.lift (MvPolynomial.X i * MvPolynomial.C h : BD)
      (g := (algebraMap B _).comp (MvPolynomial.map (algebraMap D (Localization.Away h)))) hfwd_u
  have hxh_u : IsUnit (algebraMap BD (Localization.Away (MvPolynomial.X i * MvPolynomial.C h : BD))
      (MvPolynomial.X i * MvPolynomial.C h)) :=
    IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i * MvPolynomial.C h : BD)
  have hx_u : IsUnit (algebraMap BD (Localization.Away (MvPolynomial.X i * MvPolynomial.C h : BD))
      (MvPolynomial.X i)) :=
    isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hxh_u)
  have hh_u : IsUnit (algebraMap BD (Localization.Away (MvPolynomial.X i * MvPolynomial.C h : BD))
      (MvPolynomial.C h)) :=
    isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hxh_u)
  let bwdB : B →+* Localization.Away (MvPolynomial.X i * MvPolynomial.C h : BD) :=
    MvPolynomial.eval₂Hom
      (IsLocalization.Away.lift h (g := (algebraMap BD _).comp MvPolynomial.C) hh_u)
      ![algebraMap BD _ (MvPolynomial.X 0), algebraMap BD _ (MvPolynomial.X 1)]
  have hbwd_u : IsUnit (bwdB (MvPolynomial.X i)) := by
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]) with
      rfl | rfl
    · dsimp only [bwdB]; rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]; exact hx_u
    · dsimp only [bwdB]
      rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hx_u
  let bwd : Localization.Away (MvPolynomial.X i : B) →+*
      Localization.Away (MvPolynomial.X i * MvPolynomial.C h : BD) :=
    IsLocalization.Away.lift (MvPolynomial.X i : B) (g := bwdB) hbwd_u
  have hfwd : ∀ p : BD, fwd (algebraMap BD _ p) =
      algebraMap B _ (MvPolynomial.map (algebraMap D (Localization.Away h)) p) :=
    fun p => IsLocalization.Away.lift_eq (MvPolynomial.X i * MvPolynomial.C h) hfwd_u p
  have hbwd : ∀ q : B, bwd (algebraMap B _ q) = bwdB q :=
    fun q => IsLocalization.Away.lift_eq (MvPolynomial.X i) hbwd_u q
  RingEquiv.ofRingHom fwd bwd
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X i : B))
      apply MvPolynomial.ringHom_ext'
      · apply IsLocalization.ringHom_ext (Submonoid.powers h)
        apply RingHom.ext; intro a
        change fwd (bwd (algebraMap B _ (MvPolynomial.C (algebraMap D _ a)))) =
          algebraMap B _ (MvPolynomial.C (algebraMap D _ a))
        rw [hbwd]
        dsimp only [bwdB]
        rw [MvPolynomial.eval₂Hom_C, IsLocalization.Away.lift_eq]
        dsimp only [RingHom.comp_apply]
        rw [hfwd, MvPolynomial.map_C]
      · intro j
        rcases (show j = 0 ∨ j = 1 by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · change fwd (bwd (algebraMap B _ (MvPolynomial.X 0))) = algebraMap B _ (MvPolynomial.X 0)
          rw [hbwd]
          dsimp only [bwdB]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, hfwd, MvPolynomial.map_X]
        · change fwd (bwd (algebraMap B _ (MvPolynomial.X 1))) = algebraMap B _ (MvPolynomial.X 1)
          rw [hbwd]
          dsimp only [bwdB]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero,
            hfwd, MvPolynomial.map_X])
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X i * MvPolynomial.C h : BD))
      apply MvPolynomial.ringHom_ext
      · intro a
        change bwd (fwd (algebraMap BD _ (MvPolynomial.C a))) = algebraMap BD _ (MvPolynomial.C a)
        rw [hfwd, MvPolynomial.map_C, hbwd]
        dsimp only [bwdB]
        rw [MvPolynomial.eval₂Hom_C, IsLocalization.Away.lift_eq]; rfl
      · intro j
        rcases (show j = 0 ∨ j = 1 by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · change bwd (fwd (algebraMap BD _ (MvPolynomial.X 0))) = algebraMap BD _ (MvPolynomial.X 0)
          rw [hfwd, MvPolynomial.map_X, hbwd]
          dsimp only [bwdB]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
        · change bwd (fwd (algebraMap BD _ (MvPolynomial.X 1))) = algebraMap BD _ (MvPolynomial.X 1)
          rw [hfwd, MvPolynomial.map_X, hbwd]
          dsimp only [bwdB]
          rw [MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero])

private lemma awayXiCEquiv_algebraMap {D : Type*} [CommRing D] (h : D) (i : Fin 2)
    (p : MvPolynomial (Fin 2) D) :
    awayXiCEquiv h i (algebraMap (MvPolynomial (Fin 2) D)
      (Localization.Away (MvPolynomial.X i * MvPolynomial.C h : MvPolynomial (Fin 2) D)) p) =
      algebraMap (MvPolynomial (Fin 2) (Localization.Away h)) _
        (MvPolynomial.map (algebraMap D (Localization.Away h)) p) :=
  IsLocalization.Away.lift_eq (MvPolynomial.X i * MvPolynomial.C h)
    (g := (algebraMap (MvPolynomial (Fin 2) (Localization.Away h)) _).comp
      (MvPolynomial.map (algebraMap D (Localization.Away h))))
    (by
      rw [RingHom.comp_apply, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, map_mul]
      exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i)).mul
        (((IsLocalization.Away.algebraMap_isUnit h).map MvPolynomial.C).map (algebraMap _ _))) p

private lemma awayXiCEquiv_symm_algebraMap {D : Type*} [CommRing D] (h : D) (i : Fin 2)
    (p : MvPolynomial (Fin 2) D) :
    (awayXiCEquiv h i).symm
        (algebraMap (MvPolynomial (Fin 2) (Localization.Away h)) _
          (MvPolynomial.map (algebraMap D (Localization.Away h)) p)) =
      algebraMap _ _ p := by
  rw [← awayXiCEquiv_algebraMap h i p, RingEquiv.symm_apply_apply]

private lemma laurCoact_of_gm_inv {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    {U_Z : Z.Opens} (hU_Z : IsAffineOpen U_Z)
    {S : Type} [CommRing S] (θ : A →+* S) (coactS : S →+* LaurentPolynomial S)
    (hco_C : ∀ a0 : A0,
      coactS (θ (MvPolynomial.C a0)) = LaurentPolynomial.C (θ (MvPolynomial.C a0)))
    (hco_X0 : coactS (θ xA) = LaurentPolynomial.T 1 * LaurentPolynomial.C (θ xA))
    (hco_X1 : coactS (θ yA) = LaurentPolynomial.T 1 * LaurentPolynomial.C (θ yA))
    (m : Spec (CommRingCat.of S) ⟶ XSch)
    (hm : m ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of S) θ))
    (mU : Spec (CommRingCat.of S) ⟶ U_Z.toScheme)
    (hmU : mU ≫ U_Z.ι = m ≫ f)
    (φ : Γ(Z, U_Z) →+* S)
    (hφ : mU ≫ hU_Z.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (R := Γ(Z, U_Z)) (S := CommRingCat.of S) φ))
    (σ : Γ(Z, U_Z)) :
    coactS (φ σ) = LaurentPolynomial.C (φ σ) := by
  have hm' : (Spec.map (CommRingCat.ofHom (R := CommRingCat.of S)
        (S := CommRingCat.of (LaurentPolynomial S)) coactS) ≫ m) ≫ UX.ι =
      Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial S))
        (MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (θ.comp MvPolynomial.C))
          ![LaurentPolynomial.T 1 * LaurentPolynomial.C (θ xA),
            LaurentPolynomial.T 1 * LaurentPolynomial.C (θ yA)])) := by
    rw [Category.assoc, hm, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
    · intro a0
      change coactS (θ (MvPolynomial.C a0)) =
        (MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (θ.comp MvPolynomial.C))
          ![LaurentPolynomial.T 1 * LaurentPolynomial.C (θ xA),
            LaurentPolynomial.T 1 * LaurentPolynomial.C (θ yA)]) (MvPolynomial.C a0)
      rw [hco_C a0, MvPolynomial.eval₂Hom_C]; rfl
    · intro j; fin_cases j
      · change coactS (θ xA) = _
        rw [hco_X0]; simp [xA]
      · change coactS (θ yA) = _
        rw [hco_X1]; simp [yA]
  have hgm := gm_inv_laurent_point hf_inv θ m hm
    (Spec.map (CommRingCat.ofHom (R := CommRingCat.of S)
      (S := CommRingCat.of (LaurentPolynomial S)) coactS) ≫ m) hm'
  have hUeq : Spec.map (CommRingCat.ofHom (R := CommRingCat.of S)
        (S := CommRingCat.of (LaurentPolynomial S)) coactS) ≫ mU =
      Spec.map (CommRingCat.ofHom (R := CommRingCat.of S)
        (S := CommRingCat.of (LaurentPolynomial S)) LaurentPolynomial.C) ≫ mU := by
    apply (cancel_mono U_Z.ι).mp
    rw [Category.assoc, Category.assoc, hmU, ← Category.assoc, hgm]
  have hSpec := congr_arg (· ≫ hU_Z.isoSpec.hom) hUeq
  simp only [Category.assoc, hφ, ← Spec.map_comp] at hSpec
  have hRing := Spec.map_injective hSpec
  exact congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom hRing)) σ

private lemma lemmaA_eq_on_basicOpen {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    (h : A0) (U_Z : Z.Opens) (hU_Z : IsAffineOpen U_Z)
    (hsub : piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ≤ f ⁻¹ᵁ U_Z) :
    (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens)).ι ≫ (piX ≫ secX ≫ f) =
      (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens)).ι ≫ f := by
  let DhY : YSch.Opens := PrimeSpectrum.basicOpen (h : A0Cat)
  let V : XSch.Opens := piX ⁻¹ᵁ DhY
  let hA : A := MvPolynomial.C h
  let B0 := Localization.Away h
  let B := MvPolynomial (Fin 2) B0
  let B0w := Localization.Away (w0 * h)
  let Bw := MvPolynomial (Fin 2) B0w
  let fV : V.toScheme ⟶ U_Z.toScheme :=
    IsOpenImmersion.lift U_Z.ι (V.ι ≫ f)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨z, hz⟩, rfl⟩; exact hsub hz)
  have hfV : fV ≫ U_Z.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hsub_sec : ∀ z : V.toScheme, (V.ι ≫ piX ≫ secX ≫ f).base z ∈ (U_Z : Set Z) := by
    intro z
    have hpi : piX.base ((V.ι ≫ piX ≫ secX).base z) ∈ (DhY : Set YSch) := by
      have hc : (V.ι ≫ piX ≫ secX) ≫ piX = V.ι ≫ piX := by
        rw [Category.assoc, Category.assoc, secX_comp_piX, Category.comp_id]
      have hpt := congr_arg (fun m => m.base z) hc
      exact hpt.symm ▸ z.2
    exact hsub hpi
  let gV : V.toScheme ⟶ U_Z.toScheme :=
    IsOpenImmersion.lift U_Z.ι (V.ι ≫ piX ≫ secX ≫ f)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact hsub_sec z)
  have hgV : gV ≫ U_Z.ι = V.ι ≫ piX ≫ secX ≫ f := IsOpenImmersion.lift_fac _ _ _
  suffices hfg : gV = fV by
    rw [← hgV, ← hfV, hfg]
  let Vx : V.toScheme.Opens :=
    (V.ι ≫ UX.ι) ⁻¹ᵁ (PrimeSpectrum.basicOpen (xA * hA : ACat) : WSch.Opens)
  let Vy : V.toScheme.Opens :=
    (V.ι ≫ UX.ι) ⁻¹ᵁ (PrimeSpectrum.basicOpen (yA * hA : ACat) : WSch.Opens)
  let Vw : V.toScheme.Opens :=
    (V.ι ≫ UX.ι) ⁻¹ᵁ (PrimeSpectrum.basicOpen (wA * hA : ACat) : WSch.Opens)
  let covV : V.toScheme.OpenCover :=
    { I₀ := Fin 3
      X := fun i => match i with | 0 => Vx.toScheme | 1 => Vy.toScheme | 2 => Vw.toScheme
      f := fun i => match i with | 0 => Vx.ι | 1 => Vy.ι | 2 => Vw.ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun z => ?_, fun i => by fin_cases i <;> infer_instance⟩
        have hzUX : (UX.ι.base (V.ι.base z)) ∈ (UX : Set WSch) := (V.ι.base z).2
        have hzh : hA ∉ (UX.ι.base (V.ι.base z)).asIdeal := z.2
        rcases hzUX with (hx | hy) | hw
        · refine ⟨0, ⟨z, ?_⟩, rfl⟩
          change xA * hA ∉ (UX.ι.base (V.ι.base z)).asIdeal
          exact fun hmem => (UX.ι.base (V.ι.base z)).isPrime.mem_or_mem hmem |>.elim hx hzh
        · refine ⟨1, ⟨z, ?_⟩, rfl⟩
          change yA * hA ∉ (UX.ι.base (V.ι.base z)).asIdeal
          exact fun hmem => (UX.ι.base (V.ι.base z)).isPrime.mem_or_mem hmem |>.elim hy hzh
        · refine ⟨2, ⟨z, ?_⟩, rfl⟩
          change wA * hA ∉ (UX.ι.base (V.ι.base z)).asIdeal
          exact fun hmem => (UX.ι.base (V.ι.base z)).isPrime.mem_or_mem hmem |>.elim hw hzh }
  have hliftW : ∀ (r : A) (hr : ∀ q : PrimeSpectrum A, r ∉ q.asIdeal →
      q ∈ (UX : Set WSch) ∧ hA ∉ q.asIdeal),
      ∃ m : Spec (CommRingCat.of (Localization.Away r)) ⟶ V.toScheme,
        m ≫ V.ι ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (Localization.Away r)) (algebraMap A _)) := by
    intro r hr
    let Dr : WSch.Opens := PrimeSpectrum.basicOpen (r : ACat)
    let isoR := (basicOpenIsoSpecAway (R := ACat) r).inv
    have hmemUX : Set.range Dr.ι.base ⊆ Set.range UX.ι.base := by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      intro q hq; exact (hr q hq).1
    let toX : Dr.toScheme ⟶ XSch := IsOpenImmersion.lift UX.ι Dr.ι hmemUX
    have hmemV : Set.range toX.base ⊆ Set.range V.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨⟨q, hq⟩, rfl⟩
      have hUX : UX.ι.base (toX.base ⟨q, hq⟩) = q :=
        congr_arg (fun t => t.base ⟨q, hq⟩) (IsOpenImmersion.lift_fac UX.ι _ hmemUX)
      change hA ∉ (UX.ι.base (toX.base ⟨q, hq⟩)).asIdeal
      rw [hUX]; exact (hr q hq).2
    let toV : Dr.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι toX hmemV
    refine ⟨isoR ≫ toV, ?_⟩
    rw [Category.assoc, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]
    exact (Iso.inv_comp_eq _).mpr (basicOpenIsoSpecAway_hom_SpecMap (R := ACat) r).symm
  obtain ⟨mx, hmx⟩ := hliftW (xA * hA) (fun q hq =>
    ⟨Or.inl (Or.inl (fun hx => hq (q.asIdeal.mul_mem_right hA hx))),
     fun hh => hq (q.asIdeal.mul_mem_left xA hh)⟩)
  obtain ⟨my, hmy⟩ := hliftW (yA * hA) (fun q hq =>
    ⟨Or.inl (Or.inr (fun hy => hq (q.asIdeal.mul_mem_right hA hy))),
     fun hh => hq (q.asIdeal.mul_mem_left yA hh)⟩)
  obtain ⟨mw, hmw⟩ := hliftW (wA * hA) (fun q hq =>
    ⟨Or.inr (fun hw => hq (q.asIdeal.mul_mem_right hA hw)),
     fun hh => hq (q.asIdeal.mul_mem_left wA hh)⟩)
  let eX := awayXiCEquiv h 0
  let eY := awayXiCEquiv h 1
  let eW := awayCEquiv (w0 * h)
  have hWA : wA * hA = MvPolynomial.C (w0 * h) := by simp [wA, hA]
  let mBx : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : B))) ⟶ V.toScheme :=
    Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away (xA * hA)))
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : B))) eX.toRingHom) ≫ mx
  let mBy : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : B))) ⟶ V.toScheme :=
    Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away (yA * hA)))
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 1 : B))) eY.toRingHom) ≫ my
  let mBw : Spec (CommRingCat.of Bw) ⟶ V.toScheme :=
    Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away (wA * hA)))
      (S := CommRingCat.of Bw)
      (eW.toRingHom.comp (IsLocalization.Away.lift (wA * hA)
        (g := algebraMap A (Localization.Away (MvPolynomial.C (w0 * h) : A)))
        (by rw [hWA]; exact IsLocalization.Away.algebraMap_isUnit _)))) ≫ mw
  let θx : A →+* Localization.Away (MvPolynomial.X 0 : B) :=
    (algebraMap B _).comp (MvPolynomial.map (algebraMap A0 B0))
  let θy : A →+* Localization.Away (MvPolynomial.X 1 : B) :=
    (algebraMap B _).comp (MvPolynomial.map (algebraMap A0 B0))
  let θw : A →+* Bw := MvPolynomial.map (algebraMap A0 B0w)
  have hmBx : mBx ≫ V.ι ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : B))) θx) := by
    dsimp only [mBx]; rw [Category.assoc, hmx, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change eX (algebraMap A _ a) = θx a
    exact awayXiCEquiv_algebraMap h 0 a
  have hmBy : mBy ≫ V.ι ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 1 : B))) θy) := by
    dsimp only [mBy]; rw [Category.assoc, hmy, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change eY (algebraMap A _ a) = θy a
    exact awayXiCEquiv_algebraMap h 1 a
  have hmBw : mBw ≫ V.ι ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of Bw) θw) := by
    dsimp only [mBw]; rw [Category.assoc, hmw, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change eW (IsLocalization.Away.lift (wA * hA) _ (algebraMap A _ a)) = θw a
    rw [IsLocalization.Away.lift_eq]
    exact awayCEquiv_algebraMap (w0 * h) a
  let RZ : CommRingCat.{0} := Γ(Z, U_Z)
  let φx : RZ →+* Localization.Away (MvPolynomial.X 0 : B) :=
    (Scheme.Spec.preimage (mBx ≫ fV ≫ hU_Z.isoSpec.hom)).unop.hom
  let φy : RZ →+* Localization.Away (MvPolynomial.X 1 : B) :=
    (Scheme.Spec.preimage (mBy ≫ fV ≫ hU_Z.isoSpec.hom)).unop.hom
  let φw : RZ →+* Bw :=
    (Scheme.Spec.preimage (mBw ≫ fV ≫ hU_Z.isoSpec.hom)).unop.hom
  have hφx : mBx ≫ fV ≫ hU_Z.isoSpec.hom = Spec.map (CommRingCat.ofHom (R := RZ)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : B))) φx) :=
    (Scheme.Spec.map_preimage _).symm
  have hφy : mBy ≫ fV ≫ hU_Z.isoSpec.hom = Spec.map (CommRingCat.ofHom (R := RZ)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 1 : B))) φy) :=
    (Scheme.Spec.map_preimage _).symm
  have hφw : mBw ≫ fV ≫ hU_Z.isoSpec.hom = Spec.map (CommRingCat.ofHom (R := RZ)
      (S := CommRingCat.of Bw) φw) :=
    (Scheme.Spec.map_preimage _).symm
  have hinv_x : ∀ σ : RZ, laurCoactAwayX B0 0 (φx σ) = LaurentPolynomial.C (φx σ) :=
    laurCoact_of_gm_inv hf_inv hU_Z θx (laurCoactAwayX B0 0)
      (fun a0 => by
        dsimp [laurCoactAwayX, θx]
        rw [MvPolynomial.map_C, IsLocalization.Away.lift_eq, RingHom.comp_apply,
          show laurCoact B0 (MvPolynomial.C (algebraMap A0 B0 a0)) =
            LaurentPolynomial.C (MvPolynomial.C (algebraMap A0 B0 a0)) from by
              dsimp [laurCoact]; rw [MvPolynomial.eval₂_C]; rfl,
          mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θx, xA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact B0 (MvPolynomial.X 0) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 0) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θx, yA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact B0 (MvPolynomial.X 1) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 1) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      (mBx ≫ V.ι) (by rw [Category.assoc mBx]; exact hmBx)
      (mBx ≫ fV) (by rw [Category.assoc mBx fV U_Z.ι, hfV, ← Category.assoc mBx V.ι f])
      φx (by rw [Category.assoc mBx]; exact hφx)
  have hinv_y : ∀ σ : RZ, laurCoactAwayX B0 1 (φy σ) = LaurentPolynomial.C (φy σ) :=
    laurCoact_of_gm_inv hf_inv hU_Z θy (laurCoactAwayX B0 1)
      (fun a0 => by
        dsimp [laurCoactAwayX, θy]
        rw [MvPolynomial.map_C, IsLocalization.Away.lift_eq, RingHom.comp_apply,
          show laurCoact B0 (MvPolynomial.C (algebraMap A0 B0 a0)) =
            LaurentPolynomial.C (MvPolynomial.C (algebraMap A0 B0 a0)) from by
              dsimp [laurCoact]; rw [MvPolynomial.eval₂_C]; rfl,
          mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θy, xA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact B0 (MvPolynomial.X 0) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 0) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θy, yA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact B0 (MvPolynomial.X 1) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 1) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      (mBy ≫ V.ι) (by rw [Category.assoc mBy]; exact hmBy)
      (mBy ≫ fV) (by rw [Category.assoc mBy fV U_Z.ι, hfV, ← Category.assoc mBy V.ι f])
      φy (by rw [Category.assoc mBy]; exact hφy)
  have hinv_w : ∀ σ : RZ, laurCoact B0w (φw σ) = LaurentPolynomial.C (φw σ) :=
    laurCoact_of_gm_inv hf_inv hU_Z θw (laurCoact B0w)
      (fun a0 => by
        dsimp [θw]; rw [MvPolynomial.map_C, laurCoact, MvPolynomial.eval₂Hom_C]; rfl)
      (by dsimp [θw, xA]; rw [MvPolynomial.map_X, laurCoact, MvPolynomial.eval₂Hom_X']; rfl)
      (by dsimp [θw, yA]; rw [MvPolynomial.map_X, laurCoact, MvPolynomial.eval₂Hom_X']; rfl)
      (mBw ≫ V.ι) (by rw [Category.assoc mBw]; exact hmBw)
      (mBw ≫ fV) (by rw [Category.assoc mBw fV U_Z.ι, hfV, ← Category.assoc mBw V.ι f])
      φw (by rw [Category.assoc mBw]; exact hφw)
  have hxy_u : IsUnit (algebraMap B (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : B))
      (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hx_u : IsUnit (algebraMap B (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : B))
      (MvPolynomial.X 0)) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hxy_u)
  have hy_u : IsUnit (algebraMap B (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : B))
      (MvPolynomial.X 1)) := isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hxy_u)
  have hxy_agree : ∀ σ : RZ,
      IsLocalization.Away.lift (MvPolynomial.X 0) hx_u (φx σ) =
        IsLocalization.Away.lift (MvPolynomial.X 1) hy_u (φy σ) := by
    intro σ
    have hm_eq : Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (MvPolynomial.X 0) hx_u)) ≫
          mBx =
        Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (MvPolynomial.X 1) hy_u)) ≫ mBy := by
      apply (cancel_mono (V.ι ≫ UX.ι)).mp
      rw [Category.assoc _ mBx, Category.assoc _ mBy, hmBx, hmBy, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      simp [θx, θy]
    have hSpec := congr_arg (· ≫ fV ≫ hU_Z.isoSpec.hom) hm_eq
    simp only [Category.assoc, hφx, hφy, ← Spec.map_comp] at hSpec
    have hRing := Spec.map_injective hSpec
    exact congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom hRing)) σ
  have h_const : ∀ σ : RZ, ∃ c0 : B0,
      φx σ = algebraMap B _ (MvPolynomial.C c0) ∧
      φy σ = algebraMap B _ (MvPolynomial.C c0) ∧
      φw σ = MvPolynomial.C (IsLocalization.Away.lift h (g := algebraMap A0 B0w)
        (isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact
          IsLocalization.Away.algebraMap_isUnit (w0 * h))) c0) := by
    intro σ
    obtain ⟨c0, hcx, hcy⟩ := laurCoact_inv_eq_C (φx σ) (φy σ) (hinv_x σ) (hinv_y σ)
      hx_u hy_u (hxy_agree σ)
    have hcw0 := laurCoact_inv_poly_eq_C (φw σ) (hinv_w σ)
    let hh_w : IsUnit (algebraMap A0 B0w h) :=
      isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact
        IsLocalization.Away.algebraMap_isUnit (w0 * h))
    let liftB0 : B0 →+* B0w := IsLocalization.Away.lift h hh_w
    let Bwx := Localization.Away (MvPolynomial.X 0 : Bw)
    let liftX_to_Bwx : Localization.Away (MvPolynomial.X 0 : B) →+* Bwx :=
      IsLocalization.Away.lift (MvPolynomial.X 0 : B)
        (g := (algebraMap Bw Bwx).comp (MvPolynomial.map liftB0))
        (by
          rw [RingHom.comp_apply, MvPolynomial.map_X]
          exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0 : Bw))
    have hmxw : Spec.map (CommRingCat.ofHom liftX_to_Bwx) ≫ mBx =
        Spec.map (CommRingCat.ofHom (algebraMap Bw Bwx)) ≫ mBw := by
      apply (cancel_mono (V.ι ≫ UX.ι)).mp
      rw [Category.assoc _ mBx, Category.assoc _ mBw, hmBx, hmBw, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
      · intro a0
        change liftX_to_Bwx (θx (MvPolynomial.C a0)) = algebraMap Bw Bwx (θw (MvPolynomial.C a0))
        dsimp only [θx, θw, liftX_to_Bwx, liftB0, RingHom.comp_apply]
        rw [MvPolynomial.map_C, IsLocalization.Away.lift_eq]
        dsimp only [RingHom.comp_apply]
        rw [MvPolynomial.map_C, MvPolynomial.map_C, IsLocalization.Away.lift_eq]
      · intro j
        change liftX_to_Bwx (θx (MvPolynomial.X j)) = algebraMap Bw Bwx (θw (MvPolynomial.X j))
        dsimp only [θx, θw, liftX_to_Bwx, RingHom.comp_apply]
        rw [IsLocalization.Away.lift_eq]
        dsimp only [RingHom.comp_apply]
        rw [MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X]
    have hSpec := congr_arg (· ≫ fV ≫ hU_Z.isoSpec.hom) hmxw
    simp only [Category.assoc, hφx, hφw, ← Spec.map_comp] at hSpec
    have hRing := Spec.map_injective hSpec
    have hEq := congr_fun (congr_arg DFunLike.coe (congr_arg CommRingCat.Hom.hom hRing)) σ
    change liftX_to_Bwx (φx σ) = algebraMap Bw Bwx (φw σ) at hEq
    rw [hcx, hcw0] at hEq
    have hL : liftX_to_Bwx (algebraMap B _ (MvPolynomial.C c0)) =
        algebraMap Bw Bwx (MvPolynomial.C (liftB0 c0)) := by
      dsimp only [liftX_to_Bwx]
      rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, MvPolynomial.map_C]
    rw [hL] at hEq
    have hinj := IsLocalization.injective Bwx (mv_X_pow_le_nzd (R0 := B0w) 0)
    have hCeq : MvPolynomial.C (liftB0 c0) = MvPolynomial.C ((φw σ).coeff 0) := hinj hEq
    have hc0w : (φw σ).coeff 0 = liftB0 c0 := by
      have := congr_arg (MvPolynomial.coeff 0) hCeq
      simpa using this.symm
    exact ⟨c0, hcx, hcy, by rw [hcw0, hc0w]⟩
  let eval10 : Localization.Away (MvPolynomial.X 0 : B) →+* B0 :=
    IsLocalization.Away.lift (MvPolynomial.X 0 : B) (g := MvPolynomial.eval ![1, 0])
      (by simpa using (isUnit_one : IsUnit (1 : B0)))
  let inclBx : B0 →+* Localization.Away (MvPolynomial.X 0 : B) :=
    (algebraMap B _).comp MvPolynomial.C
  let inclBy : B0 →+* Localization.Away (MvPolynomial.X 1 : B) :=
    (algebraMap B _).comp MvPolynomial.C
  let hh_w : IsUnit (algebraMap A0 B0w h) :=
    isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact
      IsLocalization.Away.algebraMap_isUnit (w0 * h))
  let inclBw : B0 →+* Bw := MvPolynomial.C.comp (IsLocalization.Away.lift h hh_w)
  have hsec_eq : ∀ {S : Type} [CommRing S] (m : Spec (CommRingCat.of S) ⟶ V.toScheme)
      (θ : A →+* S) (incl : B0 →+* S)
      (hm : m ≫ V.ι ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of S) θ))
      (hincl : ∀ a0 : A0, incl (algebraMap A0 B0 a0) = θ (MvPolynomial.C a0)),
      m ≫ gV = Spec.map (CommRingCat.ofHom
        (R := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : B)))
        (S := CommRingCat.of S) (incl.comp eval10)) ≫ mBx ≫ fV := by
    intro S _ m θ incl hm hincl
    have hpath : m ≫ V.ι ≫ piX ≫ secX =
        Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : B)))
          (S := CommRingCat.of S) (incl.comp eval10)) ≫ mBx ≫ V.ι := by
      apply (cancel_mono UX.ι).mp
      rw [Category.assoc, Category.assoc, Category.assoc,
        show secX ≫ UX.ι = secW from IsOpenImmersion.lift_fac _ _ _,
        show piX ≫ secW = UX.ι ≫ piW ≫ secW from Category.assoc _ _ _,
        ← Category.assoc V.ι, ← Category.assoc m, hm,
        Category.assoc, Category.assoc mBx V.ι UX.ι, hmBx]
      dsimp only [piW, secW]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
      · intro a0
        change θ (MvPolynomial.C (MvPolynomial.eval ![1, 0] (MvPolynomial.C a0))) =
          incl (eval10 (θx (MvPolynomial.C a0)))
        dsimp only [eval10, θx, RingHom.comp_apply]
        rw [MvPolynomial.map_C, IsLocalization.Away.lift_eq,
          MvPolynomial.eval_C, MvPolynomial.eval_C, hincl]
      · intro j
        rcases (show j = 0 ∨ j = 1 by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]) with
          rfl | rfl
        · change θ (MvPolynomial.C (MvPolynomial.eval ![1, 0] xA)) = incl (eval10 (θx xA))
          dsimp only [eval10, θx, xA, RingHom.comp_apply]
          rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq,
            MvPolynomial.eval_X, MvPolynomial.eval_X]
          simp
        · change θ (MvPolynomial.C (MvPolynomial.eval ![1, 0] yA)) = incl (eval10 (θx yA))
          dsimp only [eval10, θx, yA, RingHom.comp_apply]
          rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq,
            MvPolynomial.eval_X, MvPolynomial.eval_X]
          simp
    apply (cancel_mono U_Z.ι).mp
    rw [Category.assoc, hgV, Category.assoc, Category.assoc, hfV,
      show m ≫ V.ι ≫ piX ≫ secX ≫ f = (m ≫ V.ι ≫ piX ≫ secX) ≫ f by simp only [Category.assoc],
      hpath]
    simp only [Category.assoc]
  have hmBx_eq : mBx ≫ gV = mBx ≫ fV := by
    rw [hsec_eq mBx θx inclBx hmBx (fun a0 => by
      dsimp only [inclBx, θx]; rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C])]
    apply (cancel_mono hU_Z.isoSpec.hom).mp
    rw [Category.assoc, Category.assoc mBx, hφx, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro σ
    obtain ⟨c0, hcx, _, _⟩ := h_const σ
    change inclBx (eval10 (φx σ)) = φx σ
    rw [hcx]; dsimp only [eval10, inclBx]
    rw [RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval_C]
  have hmBy_eq : mBy ≫ gV = mBy ≫ fV := by
    rw [hsec_eq mBy θy inclBy hmBy (fun a0 => by
      dsimp only [inclBy, θy]; rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C])]
    apply (cancel_mono hU_Z.isoSpec.hom).mp
    rw [Category.assoc, Category.assoc mBx, hφx, Category.assoc mBy, hφy, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro σ
    obtain ⟨c0, hcx, hcy, _⟩ := h_const σ
    change inclBy (eval10 (φx σ)) = φy σ
    rw [hcx, hcy]; dsimp only [eval10, inclBy]
    rw [RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval_C]
  have hmBw_eq : mBw ≫ gV = mBw ≫ fV := by
    rw [hsec_eq mBw θw inclBw hmBw (fun a0 => by
      dsimp only [inclBw, θw]; rw [RingHom.comp_apply, MvPolynomial.map_C,
        IsLocalization.Away.lift_eq])]
    apply (cancel_mono hU_Z.isoSpec.hom).mp
    rw [Category.assoc, Category.assoc mBx, hφx, Category.assoc mBw, hφw, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro σ
    obtain ⟨c0, hcx, _, hcw⟩ := h_const σ
    change inclBw (eval10 (φx σ)) = φw σ
    rw [hcx, hcw]; dsimp only [eval10, inclBw]
    rw [RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval_C]
  have hfactor : ∀ (U : V.toScheme.Opens) (r : A) {S : Type} [CommRing S]
      (m : Spec (CommRingCat.of S) ⟶ V.toScheme) (e : Localization.Away r ≃+* S)
      (hU_eq : U = (V.ι ≫ UX.ι) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r : ACat) : WSch.Opens))
      (hm : m ≫ V.ι ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of S)
        (e.toRingHom.comp (algebraMap A _)))),
      ∃ k : U.toScheme ⟶ Spec (CommRingCat.of S), k ≫ m = U.ι := by
    intro U r S _ m e hU_eq hm
    let Dr : WSch.Opens := PrimeSpectrum.basicOpen (r : ACat)
    have hrange : Set.range (U.ι ≫ V.ι ≫ UX.ι).base ⊆ Set.range Dr.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨⟨z, hz⟩, rfl⟩
      rw [hU_eq] at hz; exact hz
    let k0 : U.toScheme ⟶ Dr.toScheme := IsOpenImmersion.lift Dr.ι (U.ι ≫ V.ι ≫ UX.ι) hrange
    let k : U.toScheme ⟶ Spec (CommRingCat.of S) :=
      k0 ≫ (basicOpenIsoSpecAway (R := ACat) r).hom ≫
        Spec.map (CommRingCat.ofHom (R := CommRingCat.of S)
          (S := CommRingCat.of (Localization.Away r)) e.symm.toRingHom)
    refine ⟨k, ?_⟩
    apply (cancel_mono (V.ι ≫ UX.ι)).mp
    rw [Category.assoc, hm, Category.assoc, Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (R := ACat) (S := CommRingCat.of S)
          (e.toRingHom.comp (algebraMap A _)) ≫
        CommRingCat.ofHom (R := CommRingCat.of S) (S := CommRingCat.of (Localization.Away r))
          e.symm.toRingHom =
        CommRingCat.ofHom (R := ACat) (algebraMap (↑ACat) (Localization.Away r)) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp
    rw [hcomp, basicOpenIsoSpecAway_hom_SpecMap (R := ACat) r, IsOpenImmersion.lift_fac]
  apply covV.hom_ext
  intro i
  fin_cases i
  · obtain ⟨kx, hkx⟩ := hfactor Vx (xA * hA) mBx eX rfl (by
      rw [hmBx]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      change θx a = eX (algebraMap A _ a)
      exact (awayXiCEquiv_algebraMap h 0 a).symm)
    change Vx.ι ≫ gV = Vx.ι ≫ fV
    rw [← hkx, Category.assoc kx mBx, Category.assoc kx mBx, hmBx_eq]
  · obtain ⟨ky, hky⟩ := hfactor Vy (yA * hA) mBy eY rfl (by
      rw [hmBy]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      change θy a = eY (algebraMap A _ a)
      exact (awayXiCEquiv_algebraMap h 1 a).symm)
    change Vy.ι ≫ gV = Vy.ι ≫ fV
    rw [← hky, Category.assoc ky mBy, Category.assoc ky mBy, hmBy_eq]
  · obtain ⟨kw, hkw⟩ := hfactor Vw (MvPolynomial.C (w0 * h)) mBw eW
      (by dsimp only [Vw]; rw [hWA]) (by
        rw [hmBw]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
        change θw a = eW (algebraMap A _ a)
        exact (awayCEquiv_algebraMap (w0 * h) a).symm)
    change Vw.ι ≫ gV = Vw.ι ≫ fV
    rw [← hkw, Category.assoc kw mBw, Category.assoc kw mBw, hmBw_eq]

/-! #### Section 8.2: Case 1 — `y ∈ D_Y(w0)` via `𝔸¹_κ` specialization -/

private lemma case1_open_on_Dw {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    (y : YSch) (hy : y ∈ (PrimeSpectrum.basicOpen (w0 : A0Cat) : YSch.Opens)) :
    ∃ h : A0, y ∈ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ∧
      ∃ U_Z : Z.Opens, IsAffineOpen U_Z ∧
        piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ≤ f ⁻¹ᵁ U_Z := by
  let DwY : YSch.Opens := PrimeSpectrum.basicOpen (w0 : A0Cat)
  let sec0W : DwY.toScheme ⟶ WSch :=
    DwY.ι ≫ Spec.map (CommRingCat.ofHom (R := ACat) (S := A0Cat) (MvPolynomial.eval ![0, 0]))
  have hsec0_range : Set.range sec0W.base ⊆ Set.range UX.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    right
    change wA ∉ Ideal.comap (MvPolynomial.eval ![0, 0]) q.asIdeal
    have hqw : w0 ∉ q.asIdeal := hq
    simpa [wA] using hqw
  let sec0X : DwY.toScheme ⟶ XSch := IsOpenImmersion.lift UX.ι sec0W hsec0_range
  have hsec0X : sec0X ≫ UX.ι = sec0W := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨_, ⟨U_Z, hU_Z, rfl⟩, hz0, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f.base (sec0X.base ⟨y, hy⟩))) isOpen_univ
  let V' : Set YSch := DwY.ι.base '' (((sec0X ≫ f) ⁻¹ᵁ U_Z : DwY.toScheme.Opens) : Set DwY.toScheme)
  have hV'_open : IsOpen V' := DwY.ι.isOpenEmbedding.isOpenMap _ ((sec0X ≫ f) ⁻¹ᵁ U_Z).isOpen
  have hyV' : y ∈ V' := ⟨⟨y, hy⟩, hz0, rfl⟩
  obtain ⟨_, ⟨h1, rfl⟩, hyh1, hh1sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hV'_open y hyV'
  refine ⟨w0 * h1, ?_, U_Z, hU_Z, ?_⟩
  · change w0 * h1 ∉ y.asIdeal
    exact fun hmem => y.isPrime.mem_or_mem hmem |>.elim hy hyh1
  · intro x hx
    change f.base x ∈ (U_Z : Set Z)
    have hx_w : w0 ∉ (piX.base x).asIdeal :=
      fun hw => hx ((piX.base x).asIdeal.mul_mem_right h1 hw)
    have hx_h1 : h1 ∉ (piX.base x).asIdeal :=
      fun hh => hx ((piX.base x).asIdeal.mul_mem_left w0 hh)
    have hsec_mem : f.base (sec0X.base ⟨piX.base x, hx_w⟩) ∈ (U_Z : Set Z) := by
      rcases hh1sub hx_h1 with ⟨⟨y', hy'⟩, hy'U, hy'eq⟩
      have hyeq : (⟨y', hy'⟩ : DwY.toScheme) = ⟨piX.base x, hx_w⟩ := by
        apply DwY.ι.isOpenEmbedding.injective; exact hy'eq
      exact hyeq ▸ hy'U
    let q : PrimeSpectrum A := UX.ι.base x
    have hq_w : wA ∉ q.asIdeal := hx_w
    haveI : q.asIdeal.IsPrime := q.isPrime
    let K := FractionRing (A ⧸ q.asIdeal)
    let ρ : A →+* K := (algebraMap (A ⧸ q.asIdeal) K).comp (Ideal.Quotient.mk q.asIdeal)
    have hρ_ker : ∀ a : A, ρ a = 0 ↔ a ∈ q.asIdeal := by
      intro a
      change algebraMap (A ⧸ q.asIdeal) K (Ideal.Quotient.mk q.asIdeal a) = 0 ↔ a ∈ q.asIdeal
      rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ q.asIdeal) K),
        Ideal.Quotient.eq_zero_iff_mem]
    have hρ_w : ρ wA ≠ 0 := fun h0 => hq_w ((hρ_ker wA).mp h0)
    let γ_ring : A →+* Polynomial K :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (ρ.comp MvPolynomial.C))
        ![Polynomial.X * Polynomial.C (ρ xA), Polynomial.X * Polynomial.C (ρ yA)]
    have hγ_range : Set.range (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (Polynomial K)) γ_ring)).base ⊆ Set.range UX.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨r, rfl⟩
      right
      change γ_ring wA ∉ r.asIdeal
      have hw_unit : IsUnit (γ_ring wA) := by
        have : γ_ring wA = Polynomial.C (ρ wA) := by
          dsimp [γ_ring, wA]; rw [MvPolynomial.eval₂_C]; rfl
        rw [this]
        exact (IsUnit.mk0 (ρ wA) hρ_w).map Polynomial.C
      exact fun hm => r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hw_unit)
    let γX : Spec (CommRingCat.of (Polynomial K)) ⟶ XSch :=
      IsOpenImmersion.lift UX.ι (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (Polynomial K)) γ_ring)) hγ_range
    have hγX : γX ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (Polynomial K)) γ_ring) := IsOpenImmersion.lift_fac _ _ _
    let p0 : PrimeSpectrum (Polynomial K) :=
      PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K)) ⟨⊥, Ideal.isPrime_bot⟩
    have hγ_p0 : γX.base p0 = sec0X.base ⟨piX.base x, hx_w⟩ := by
      apply UX.ι.isOpenEmbedding.injective
      have hL : UX.ι.base (γX.base p0) =
          (Spec.map (CommRingCat.ofHom (R := ACat)
            (S := CommRingCat.of (Polynomial K)) γ_ring)).base p0 :=
        congr_arg (fun t => t.base p0) hγX
      have hR : UX.ι.base (sec0X.base ⟨piX.base x, hx_w⟩) = sec0W.base ⟨piX.base x, hx_w⟩ :=
        congr_arg (fun t => t.base ⟨piX.base x, hx_w⟩) hsec0X
      rw [hL, hR]
      apply PrimeSpectrum.ext
      ext a
      change (Polynomial.evalRingHom (0 : K)) (γ_ring a) = 0 ↔
        MvPolynomial.C (MvPolynomial.eval ![0, 0] a) ∈ q.asIdeal
      rw [← hρ_ker]
      have hev : (Polynomial.evalRingHom (0 : K)).comp γ_ring =
          ρ.comp (MvPolynomial.C.comp (MvPolynomial.eval ![0, 0])) := by
        apply MvPolynomial.ringHom_ext
        · intro a0; simp [γ_ring]
        · intro j; fin_cases j <;> simp [γ_ring]
      exact iff_of_eq (congr_arg (· = 0) (congr_fun (congr_arg DFunLike.coe hev) a))
    let ηK : PrimeSpectrum (Polynomial K) := ⟨⊥, Ideal.isPrime_bot⟩
    have hp0_mem : p0 ∈ (((γX ≫ f) ⁻¹ᵁ U_Z : (Spec (CommRingCat.of (Polynomial K))).Opens) :
        Set (Spec (CommRingCat.of (Polynomial K)))) := by
      change f.base (γX.base p0) ∈ (U_Z : Set Z)
      rw [hγ_p0]; exact hsec_mem
    have hηK_mem : f.base (γX.base ηK) ∈ (U_Z : Set Z) := by
      have hopen : IsOpen (((γX ≫ f) ⁻¹ᵁ U_Z).carrier : Set (PrimeSpectrum (Polynomial K))) :=
        ((γX ≫ f) ⁻¹ᵁ U_Z).isOpen
      obtain ⟨_, ⟨r, rfl⟩, hr0, hrsub⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen p0 hp0_mem
      exact hrsub (fun h0 => hr0 (by rw [Ideal.mem_bot.mp h0]; exact p0.asIdeal.zero_mem))
    have hmx_range : Set.range (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of K) ρ)).base ⊆ Set.range UX.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨r, rfl⟩
      right
      exact fun hm => r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (IsUnit.mk0 (ρ wA) hρ_w))
    let m_x : Spec (CommRingCat.of K) ⟶ XSch :=
      IsOpenImmersion.lift UX.ι (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of K) ρ)) hmx_range
    have hm_x : m_x ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of K) ρ) := IsOpenImmersion.lift_fac _ _ _
    have hm' : (Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Polynomial K))
          (S := CommRingCat.of (LaurentPolynomial K)) Polynomial.toLaurent) ≫ γX) ≫ UX.ι =
        Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of (LaurentPolynomial K))
          (MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (ρ.comp MvPolynomial.C))
            ![LaurentPolynomial.T 1 * LaurentPolynomial.C (ρ xA),
              LaurentPolynomial.T 1 * LaurentPolynomial.C (ρ yA)])) := by
      rw [Category.assoc, hγX, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
      · intro a0
        change Polynomial.toLaurent (γ_ring (MvPolynomial.C a0)) = _
        simp [γ_ring, Polynomial.toLaurent_C]
      · intro j; fin_cases j
        · change Polynomial.toLaurent (γ_ring xA) = _
          simp [γ_ring, xA, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
        · change Polynomial.toLaurent (γ_ring yA) = _
          simp [γ_ring, yA, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    have hgm := gm_inv_laurent_point hf_inv ρ m_x hm_x
      (Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Polynomial K))
        (S := CommRingCat.of (LaurentPolynomial K)) Polynomial.toLaurent) ≫ γX) hm'
    let ηL : PrimeSpectrum (LaurentPolynomial K) := ⟨⊥, Ideal.isPrime_bot⟩
    have hpt := congr_arg (fun t => t.base ηL) hgm
    have hL_pt : (Spec.map (CommRingCat.ofHom (R := CommRingCat.of (Polynomial K))
        (S := CommRingCat.of (LaurentPolynomial K)) Polynomial.toLaurent)).base ηL = ηK := by
      apply PrimeSpectrum.ext
      ext r
      change Polynomial.toLaurent r = 0 ↔ r = 0
      exact ⟨fun h0 => Polynomial.toLaurent_injective (by simpa using h0),
        fun h0 => by rw [h0, map_zero]⟩
    have hR_pt : m_x.base ((Spec.map (CommRingCat.ofHom (R := CommRingCat.of K)
        (S := CommRingCat.of (LaurentPolynomial K)) LaurentPolynomial.C)).base ηL) = x := by
      apply UX.ι.isOpenEmbedding.injective
      let pK : Spec (CommRingCat.of K) :=
        (Spec.map (CommRingCat.ofHom (R := CommRingCat.of K)
          (S := CommRingCat.of (LaurentPolynomial K)) LaurentPolynomial.C)).base ηL
      change (m_x ≫ UX.ι).base pK = UX.ι.base x
      rw [hm_x]
      apply PrimeSpectrum.ext
      ext a
      change LaurentPolynomial.C (ρ a) = 0 ↔ a ∈ q.asIdeal
      rw [← hρ_ker]
      exact ⟨fun h0 => by
          simpa [LaurentPolynomial.C_apply] using
            congr_arg (fun L : LaurentPolynomial K => L.coeff 0) h0,
        fun h0 => by rw [h0, map_zero]⟩
    change f.base (γX.base ((Spec.map (CommRingCat.ofHom Polynomial.toLaurent)).base ηL)) =
      f.base (m_x.base ((Spec.map (CommRingCat.ofHom LaurentPolynomial.C)).base ηL)) at hpt
    rw [hL_pt, hR_pt] at hpt
    exact hpt ▸ hηK_mem

/-! #### Section 8.3: Lemma B — Prime-kernel Hartogs constancy along `V(ϖ)` -/

private lemma prime_kernel_hartogs {D K : Type} [CommRing D] [IsDomain D]
    [CommRing K] [IsDomain K] (ϖ : D) (hϖ : ϖ ≠ 0) (ψ : D →+* K)
    (hker : ∀ d : D, ψ d = 0 ↔ ϖ ∣ d)
    (a g : MvPolynomial (Fin 2) D) (hg : MvPolynomial.map ψ g ≠ 0) (n : ℕ) :
    ∀ (m : ℕ) (d : D),
      a * (MvPolynomial.C ϖ) ^ m = MvPolynomial.C d * g ^ n →
      ∃ d' : D, a = MvPolynomial.C d' * g ^ n := by
  intro m
  induction m with
  | zero => intro d h; exact ⟨d, by simpa using h⟩
  | succ k ih =>
    intro d h
    have hψ := congr_arg (MvPolynomial.map ψ) h
    have hψϖ : ψ ϖ = 0 := (hker ϖ).mpr dvd_rfl
    simp only [map_mul, map_pow, MvPolynomial.map_C, hψϖ, map_zero,
      zero_pow (Nat.succ_ne_zero k), mul_zero] at hψ
    have hgpow : (MvPolynomial.map ψ g) ^ n ≠ 0 := pow_ne_zero n hg
    have hC0 : MvPolynomial.C (ψ d) = (0 : MvPolynomial (Fin 2) K) :=
      (mul_eq_zero.mp hψ.symm).resolve_right hgpow
    have hψd : ψ d = 0 := by
      have := congr_arg (MvPolynomial.coeff 0) hC0
      simpa using this
    obtain ⟨d1, rfl⟩ := (hker d).mp hψd
    have hCϖ_ne : (MvPolynomial.C ϖ : MvPolynomial (Fin 2) D) ≠ 0 := by
      intro h0; exact hϖ (by simpa using congr_arg (MvPolynomial.coeff 0) h0)
    have hstep : a * (MvPolynomial.C ϖ) ^ k * MvPolynomial.C ϖ =
        (MvPolynomial.C d1 * g ^ n) * MvPolynomial.C ϖ := by
      rw [mul_assoc, ← pow_succ, h, map_mul]; ring
    exact ih d1 (mul_right_cancel₀ hCϖ_ne hstep)

private lemma lemmaB_hartogs {D K : Type} [CommRing D] [IsDomain D]
    [CommRing K] [IsDomain K] (ϖ : D) (hϖ : ϖ ≠ 0) (ψ : D →+* K)
    (hker : ∀ d : D, ψ d = 0 ↔ ϖ ∣ d) (θD : A0 →+* D)
    {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    (U_P : Z.Opens) (hU_P : IsAffineOpen U_P)
    (g : MvPolynomial (Fin 2) D) (hg : MvPolynomial.map ψ g ≠ 0)
    (hD_wxy : ∀ q : PrimeSpectrum (MvPolynomial (Fin 2) D),
      (MvPolynomial.X 0 * MvPolynomial.C ϖ ∉ q.asIdeal ∨
       MvPolynomial.X 1 * MvPolynomial.C ϖ ∉ q.asIdeal) →
      ∃ x : XSch, UX.ι.base x = (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (MvPolynomial (Fin 2) D)) (MvPolynomial.map θD))).base q ∧
        f.base x ∈ (U_P : Set Z))
    (hD_g : ∀ q : PrimeSpectrum (MvPolynomial (Fin 2) D), g ∉ q.asIdeal →
      ∃ x : XSch, UX.ι.base x = (Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (MvPolynomial (Fin 2) D)) (MvPolynomial.map θD))).base q ∧
        f.base x ∈ (U_P : Set Z))
    (P : PrimeSpectrum (MvPolynomial (Fin 2) D)) (hPg : g ∉ P.asIdeal)
    (hP_C : ∀ d : D, MvPolynomial.C d ∈ P.asIdeal ↔ ψ d = 0)
    (xP xη : XSch)
    (hxP : UX.ι.base xP = (Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (MvPolynomial (Fin 2) D)) (MvPolynomial.map θD))).base P)
    (hxη : UX.ι.base xη = (Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (MvPolynomial (Fin 2) D)) (MvPolynomial.map θD))).base
      (PrimeSpectrum.comap (MvPolynomial.map ψ) ⟨⊥, Ideal.isPrime_bot⟩)) :
    f.base xP = f.base xη := by
  let B := MvPolynomial (Fin 2) D
  let θB : A →+* B := MvPolynomial.map θD
  let η : PrimeSpectrum B := PrimeSpectrum.comap (MvPolynomial.map ψ) ⟨⊥, Ideal.isPrime_bot⟩
  have hηg : g ∉ η.asIdeal := by
    change MvPolynomial.map ψ g ≠ 0
    exact hg
  have hlift_loc : ∀ (r : B)
      (hr : ∀ q : PrimeSpectrum B, r ∉ q.asIdeal →
        ∃ x : XSch, UX.ι.base x =
          (Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of B) θB)).base q ∧
          f.base x ∈ (U_P : Set Z)),
      ∃ (m : Spec (CommRingCat.of (Localization.Away r)) ⟶ XSch)
        (mU : Spec (CommRingCat.of (Localization.Away r)) ⟶ U_P.toScheme),
        m ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (Localization.Away r)) ((algebraMap B _).comp θB)) ∧
        mU ≫ U_P.ι = m ≫ f := by
    intro r hr
    let toW : Spec (CommRingCat.of (Localization.Away r)) ⟶ WSch :=
      Spec.map (CommRingCat.ofHom (R := ACat)
        (S := CommRingCat.of (Localization.Away r)) ((algebraMap B _).comp θB))
    have hptB : ∀ q : PrimeSpectrum (Localization.Away r),
        r ∉ (PrimeSpectrum.comap (algebraMap B (Localization.Away r)) q).asIdeal := by
      intro q hmem
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.Away.algebraMap_isUnit r))
    have hrangeX : Set.range toW.base ⊆ Set.range UX.ι.base := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨x, hx, _⟩ := hr (PrimeSpectrum.comap (algebraMap B _) q) (hptB q)
      exact ⟨x, hx⟩
    let m : Spec (CommRingCat.of (Localization.Away r)) ⟶ XSch :=
      IsOpenImmersion.lift UX.ι toW hrangeX
    have hm : m ≫ UX.ι = toW := IsOpenImmersion.lift_fac _ _ _
    have hrangeU : Set.range (m ≫ f).base ⊆ Set.range U_P.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      obtain ⟨x, hx, hxf⟩ := hr (PrimeSpectrum.comap (algebraMap B _) q) (hptB q)
      have hmx : m.base q = x := by
        apply UX.ι.isOpenEmbedding.injective
        rw [← comp_base_apply, hm, hx]; rfl
      change f.base (m.base q) ∈ (U_P : Set Z)
      rw [hmx]; exact hxf
    let mU : Spec (CommRingCat.of (Localization.Away r)) ⟶ U_P.toScheme :=
      IsOpenImmersion.lift U_P.ι (m ≫ f) hrangeU
    exact ⟨m, mU, hm, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨mx0, mUx0, hmx0, hmUx0⟩ := hlift_loc (MvPolynomial.X 0 * MvPolynomial.C ϖ)
    (fun q hq => hD_wxy q (Or.inl hq))
  obtain ⟨my0, mUy0, hmy0, hmUy0⟩ := hlift_loc (MvPolynomial.X 1 * MvPolynomial.C ϖ)
    (fun q hq => hD_wxy q (Or.inr hq))
  obtain ⟨mg, mUg, hmg, hmUg⟩ := hlift_loc g hD_g
  let Dϖ := Localization.Away ϖ
  let Bϖ := MvPolynomial (Fin 2) Dϖ
  let eX := awayXiCEquiv ϖ 0
  let eY := awayXiCEquiv ϖ 1
  let mx : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : Bϖ))) ⟶ XSch :=
    Spec.map (CommRingCat.ofHom eX.toRingHom) ≫ mx0
  let my : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : Bϖ))) ⟶ XSch :=
    Spec.map (CommRingCat.ofHom eY.toRingHom) ≫ my0
  let mUx : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : Bϖ))) ⟶ U_P.toScheme :=
    Spec.map (CommRingCat.ofHom eX.toRingHom) ≫ mUx0
  let mUy : Spec (CommRingCat.of (Localization.Away (MvPolynomial.X 1 : Bϖ))) ⟶ U_P.toScheme :=
    Spec.map (CommRingCat.ofHom eY.toRingHom) ≫ mUy0
  let θx : A →+* Localization.Away (MvPolynomial.X 0 : Bϖ) :=
    (algebraMap Bϖ _).comp (MvPolynomial.map ((algebraMap D Dϖ).comp θD))
  let θy : A →+* Localization.Away (MvPolynomial.X 1 : Bϖ) :=
    (algebraMap Bϖ _).comp (MvPolynomial.map ((algebraMap D Dϖ).comp θD))
  have hmx : mx ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : Bϖ))) θx) := by
    dsimp only [mx]; rw [Category.assoc, hmx0, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change eX (algebraMap B _ (θB a)) = θx a
    dsimp only [eX, θx, θB]
    rw [awayXiCEquiv_algebraMap, RingHom.comp_apply, MvPolynomial.map_map]
  have hmy : my ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 1 : Bϖ))) θy) := by
    dsimp only [my]; rw [Category.assoc, hmy0, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change eY (algebraMap B _ (θB a)) = θy a
    dsimp only [eY, θy, θB]
    rw [awayXiCEquiv_algebraMap, RingHom.comp_apply, MvPolynomial.map_map]
  let SP : CommRingCat.{0} := Γ(Z, U_P)
  let φx : SP →+* Localization.Away (MvPolynomial.X 0 : Bϖ) :=
    (Scheme.Spec.preimage (mUx ≫ hU_P.isoSpec.hom)).unop.hom
  let φy : SP →+* Localization.Away (MvPolynomial.X 1 : Bϖ) :=
    (Scheme.Spec.preimage (mUy ≫ hU_P.isoSpec.hom)).unop.hom
  let φg : SP →+* Localization.Away g :=
    (Scheme.Spec.preimage (mUg ≫ hU_P.isoSpec.hom)).unop.hom
  have hφx : mUx ≫ hU_P.isoSpec.hom = Spec.map (CommRingCat.ofHom (R := SP)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 0 : Bϖ))) φx) :=
    (Scheme.Spec.map_preimage _).symm
  have hφy : mUy ≫ hU_P.isoSpec.hom = Spec.map (CommRingCat.ofHom (R := SP)
      (S := CommRingCat.of (Localization.Away (MvPolynomial.X 1 : Bϖ))) φy) :=
    (Scheme.Spec.map_preimage _).symm
  have hφg : mUg ≫ hU_P.isoSpec.hom = Spec.map (CommRingCat.ofHom (R := SP)
      (S := CommRingCat.of (Localization.Away g)) φg) :=
    (Scheme.Spec.map_preimage _).symm
  have hmUx : mUx ≫ U_P.ι = mx ≫ f := by
    dsimp only [mUx, mx]; rw [Category.assoc, hmUx0, Category.assoc]
  have hmUy : mUy ≫ U_P.ι = my ≫ f := by
    dsimp only [mUy, my]; rw [Category.assoc, hmUy0, Category.assoc]
  have hinv_x : ∀ σ : SP, laurCoactAwayX Dϖ 0 (φx σ) = LaurentPolynomial.C (φx σ) :=
    laurCoact_of_gm_inv hf_inv hU_P θx (laurCoactAwayX Dϖ 0)
      (fun a0 => by
        dsimp only [laurCoactAwayX, θx, RingHom.comp_apply]
        rw [MvPolynomial.map_C, IsLocalization.Away.lift_eq]
        dsimp only [RingHom.comp_apply]
        rw [show laurCoact Dϖ (MvPolynomial.C (algebraMap D Dϖ (θD a0))) =
            LaurentPolynomial.C (MvPolynomial.C (algebraMap D Dϖ (θD a0))) from by
              dsimp [laurCoact]; rw [MvPolynomial.eval₂_C]; rfl,
          mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θx, xA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact Dϖ (MvPolynomial.X 0) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 0) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θx, yA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact Dϖ (MvPolynomial.X 1) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 1) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      mx hmx mUx hmUx φx hφx
  have hinv_y : ∀ σ : SP, laurCoactAwayX Dϖ 1 (φy σ) = LaurentPolynomial.C (φy σ) :=
    laurCoact_of_gm_inv hf_inv hU_P θy (laurCoactAwayX Dϖ 1)
      (fun a0 => by
        dsimp only [laurCoactAwayX, θy, RingHom.comp_apply]
        rw [MvPolynomial.map_C, IsLocalization.Away.lift_eq]
        dsimp only [RingHom.comp_apply]
        rw [show laurCoact Dϖ (MvPolynomial.C (algebraMap D Dϖ (θD a0))) =
            LaurentPolynomial.C (MvPolynomial.C (algebraMap D Dϖ (θD a0))) from by
              dsimp [laurCoact]; rw [MvPolynomial.eval₂_C]; rfl,
          mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θy, xA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact Dϖ (MvPolynomial.X 0) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 0) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      (by
        dsimp [laurCoactAwayX, θy, yA]
        rw [MvPolynomial.map_X, IsLocalization.Away.lift_eq]
        have : laurCoact Dϖ (MvPolynomial.X 1) =
            LaurentPolynomial.T 1 * LaurentPolynomial.C (MvPolynomial.X 1) := by
          dsimp [laurCoact]; simp
        rw [RingHom.comp_apply, this, map_mul, mapRingHom_T, mapRingHom_C])
      my hmy mUy hmUy φy hφy
  have hxy_u : IsUnit (algebraMap Bϖ
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Bϖ))
      (MvPolynomial.X 0 * MvPolynomial.X 1)) := IsLocalization.Away.algebraMap_isUnit _
  have hx_u : IsUnit (algebraMap Bϖ
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Bϖ))
      (MvPolynomial.X 0)) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hxy_u)
  have hy_u : IsUnit (algebraMap Bϖ
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Bϖ))
      (MvPolynomial.X 1)) := isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hxy_u)
  have hφg_const : ∀ σ : SP,
      ∃ dσ : D, φg σ = algebraMap B (Localization.Away g) (MvPolynomial.C dσ) := by
    intro σ
    have hxy_ag : IsLocalization.Away.lift (MvPolynomial.X 0) hx_u (φx σ) =
        IsLocalization.Away.lift (MvPolynomial.X 1) hy_u (φy σ) := by
      have hm_eq : Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (MvPolynomial.X 0) hx_u)) ≫
            mx =
          Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (MvPolynomial.X 1) hy_u)) ≫ my := by
        apply (cancel_mono UX.ι).mp
        rw [Category.assoc _ mx, Category.assoc _ my, hmx, hmy, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a; simp [θx, θy]
      have hUeq : Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (MvPolynomial.X 0) hx_u)) ≫
            mUx =
          Spec.map (CommRingCat.ofHom
            (IsLocalization.Away.lift (MvPolynomial.X 1) hy_u)) ≫ mUy := by
        apply (cancel_mono U_P.ι).mp
        rw [Category.assoc _ mUx, Category.assoc _ mUy, hmUx, hmUy,
          ← Category.assoc _ mx, ← Category.assoc _ my, hm_eq]
      have hSpec := congr_arg (· ≫ hU_P.isoSpec.hom) hUeq
      simp only [Category.assoc, hφx, hφy, ← Spec.map_comp] at hSpec
      exact congr_fun (congr_arg DFunLike.coe
        (congr_arg CommRingCat.Hom.hom (Spec.map_injective hSpec))) σ
    obtain ⟨c0, hcx, _⟩ := laurCoact_inv_eq_C (φx σ) (φy σ) (hinv_x σ) (hinv_y σ)
      hx_u hy_u hxy_ag
    obtain ⟨m, d, hd⟩ := IsLocalization.Away.surj ϖ c0
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g (φg σ)
    let rAll : B := (MvPolynomial.X 0 * MvPolynomial.C ϖ) * g
    have hrAll_u : IsUnit (algebraMap B (Localization.Away rAll) rAll) :=
      IsLocalization.Away.algebraMap_isUnit rAll
    have hxϖ_u : IsUnit (algebraMap B (Localization.Away rAll)
        (MvPolynomial.X 0 * MvPolynomial.C ϖ)) :=
      isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hrAll_u)
    have hg_u : IsUnit (algebraMap B (Localization.Away rAll) g) :=
      isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hrAll_u)
    let lift_x_all : Localization.Away (MvPolynomial.X 0 : Bϖ) →+* Localization.Away rAll :=
      (IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.C ϖ) hxϖ_u).comp eX.symm.toRingHom
    let lift_g_all : Localization.Away g →+* Localization.Away rAll :=
      IsLocalization.Away.lift g hg_u
    have hmx_mg : Spec.map (CommRingCat.ofHom lift_x_all) ≫ mx =
        Spec.map (CommRingCat.ofHom lift_g_all) ≫ mg := by
      apply (cancel_mono UX.ι).mp
      rw [Category.assoc _ mx, Category.assoc _ mg, hmx, hmg, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      change lift_x_all (θx a) = lift_g_all (algebraMap B _ (θB a))
      dsimp only [lift_x_all, lift_g_all, θx, θB, eX, RingHom.comp_apply]
      rw [← MvPolynomial.map_map]
      change IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.C ϖ) hxϖ_u
        ((awayXiCEquiv ϖ 0).symm _) = _
      rw [awayXiCEquiv_symm_algebraMap, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    have hUeq : Spec.map (CommRingCat.ofHom lift_x_all) ≫ mUx =
        Spec.map (CommRingCat.ofHom lift_g_all) ≫ mUg := by
      apply (cancel_mono U_P.ι).mp
      rw [Category.assoc _ mUx, Category.assoc _ mUg, hmUx, hmUg,
        ← Category.assoc _ mx, ← Category.assoc _ mg, hmx_mg]
    have hSpec := congr_arg (· ≫ hU_P.isoSpec.hom) hUeq
    simp only [Category.assoc, hφx, hφg, ← Spec.map_comp] at hSpec
    have hEq := congr_fun (congr_arg DFunLike.coe
      (congr_arg CommRingCat.Hom.hom (Spec.map_injective hSpec))) σ
    change lift_x_all (φx σ) = lift_g_all (φg σ) at hEq
    have h_alg_eq : a * (MvPolynomial.C ϖ) ^ m = MvPolynomial.C d * g ^ n := by
      have hrAll_ne : rAll ≠ 0 := by
        have hCϖ : (MvPolynomial.C ϖ : B) ≠ 0 := fun h0 =>
          hϖ (by simpa using congr_arg (MvPolynomial.coeff 0) h0)
        have hX0 : (MvPolynomial.X 0 : B) ≠ 0 := MvPolynomial.X_ne_zero 0
        have hg0 : g ≠ 0 := fun h0 => hg (by rw [h0, map_zero])
        exact mul_ne_zero (mul_ne_zero hX0 hCϖ) hg0
      have hinj : Function.Injective (algebraMap B (Localization.Away rAll)) :=
        IsLocalization.injective (Localization.Away rAll) (by
          intro z hz
          rcases (Submonoid.mem_powers_iff z rAll).mp hz with ⟨t, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t hrAll_ne))
      apply hinj
      have h1 := congr_arg lift_g_all ha
      simp only [map_mul, map_pow, lift_g_all, IsLocalization.Away.lift_eq] at h1
      have h2 : lift_x_all (φx σ) * (algebraMap B (Localization.Away rAll) (MvPolynomial.C ϖ)) ^ m =
          algebraMap B (Localization.Away rAll) (MvPolynomial.C d) := by
        rw [hcx]
        have hc0_map : lift_x_all (algebraMap Bϖ _ (MvPolynomial.C c0)) *
            lift_x_all (algebraMap Bϖ _ (MvPolynomial.C (algebraMap D Dϖ ϖ))) ^ m =
            lift_x_all (algebraMap Bϖ _ (MvPolynomial.C (algebraMap D Dϖ d))) := by
          rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, ← map_pow, ← map_mul, hd]
        have hL1 : ∀ r : D, lift_x_all (algebraMap Bϖ _ (MvPolynomial.C (algebraMap D Dϖ r))) =
            algebraMap B (Localization.Away rAll) (MvPolynomial.C r) := fun r => by
          dsimp only [lift_x_all, eX, RingHom.comp_apply]
          rw [← MvPolynomial.map_C]
          change IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.C ϖ) hxϖ_u
            ((awayXiCEquiv ϖ 0).symm _) = _
          rw [awayXiCEquiv_symm_algebraMap, IsLocalization.Away.lift_eq]
        simpa only [hL1] using hc0_map
      rw [map_mul, map_pow, map_mul, map_pow, ← h1, ← hEq, ← h2]; ring
    obtain ⟨d', hd'⟩ := prime_kernel_hartogs ϖ hϖ ψ hker a g hg n m d h_alg_eq
    refine ⟨d', ?_⟩
    have hgu : IsUnit ((algebraMap B (Localization.Away g) g) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit g).pow n
    apply hgu.mul_right_cancel
    rw [ha, hd', map_mul, map_pow]
  have hP_loc_ex : ∃ P_loc : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap B (Localization.Away g)) P_loc = P := by
    have hdisj : Disjoint (Submonoid.powers g : Set B) (P.asIdeal : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ hmem
      exact hPg (P.isPrime.mem_of_pow_mem t hmem)
    exact ⟨⟨Ideal.map (algebraMap B _) P.asIdeal,
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ P.asIdeal P.isPrime hdisj⟩,
      PrimeSpectrum.ext (IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers g) _
        P.isPrime hdisj)⟩
  have hη_loc_ex : ∃ η_loc : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap B (Localization.Away g)) η_loc = η := by
    have hdisj : Disjoint (Submonoid.powers g : Set B) (η.asIdeal : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ hmem
      exact hηg (η.isPrime.mem_of_pow_mem t hmem)
    exact ⟨⟨Ideal.map (algebraMap B _) η.asIdeal,
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ η.asIdeal η.isPrime hdisj⟩,
      PrimeSpectrum.ext (IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers g) _
        η.isPrime hdisj)⟩
  obtain ⟨P_loc, hP_loc⟩ := hP_loc_ex
  obtain ⟨η_loc, hη_loc⟩ := hη_loc_ex
  have hmg_P : mg.base P_loc = xP := by
    apply UX.ι.isOpenEmbedding.injective
    change (mg ≫ UX.ι).base P_loc = UX.ι.base xP
    rw [hmg, hxP]
    change PrimeSpectrum.comap θB (PrimeSpectrum.comap (algebraMap B _) P_loc) =
      PrimeSpectrum.comap θB P
    rw [hP_loc]
  have hmg_η : mg.base η_loc = xη := by
    apply UX.ι.isOpenEmbedding.injective
    change (mg ≫ UX.ι).base η_loc = UX.ι.base xη
    rw [hmg, hxη]
    change PrimeSpectrum.comap θB (PrimeSpectrum.comap (algebraMap B _) η_loc) =
      PrimeSpectrum.comap θB η
    rw [hη_loc]
  have hSpec_eq : (mUg ≫ hU_P.isoSpec.hom).base P_loc = (mUg ≫ hU_P.isoSpec.hom).base η_loc := by
    rw [hφg]
    apply PrimeSpectrum.ext
    ext σ
    obtain ⟨dσ, hdσ⟩ := hφg_const σ
    change φg σ ∈ P_loc.asIdeal ↔ φg σ ∈ η_loc.asIdeal
    rw [hdσ]
    change MvPolynomial.C dσ ∈ (PrimeSpectrum.comap (algebraMap B _) P_loc).asIdeal ↔
      MvPolynomial.C dσ ∈ (PrimeSpectrum.comap (algebraMap B _) η_loc).asIdeal
    rw [hP_loc, hη_loc, hP_C dσ]
    change ψ dσ = 0 ↔ MvPolynomial.map ψ (MvPolynomial.C dσ) = 0
    rw [MvPolynomial.map_C]
    exact ⟨fun h0 => by rw [h0, map_zero],
      fun h0 => by simpa using congr_arg (MvPolynomial.coeff 0) h0⟩
  have hmUg_eq : mUg.base P_loc = mUg.base η_loc := by
    have hinv := congr_arg (fun t => hU_P.isoSpec.inv.base t) hSpec_eq
    have hL := congr_arg (fun t => t.base P_loc)
      (show (mUg ≫ hU_P.isoSpec.hom) ≫ hU_P.isoSpec.inv = mUg by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
    have hR := congr_arg (fun t => t.base η_loc)
      (show (mUg ≫ hU_P.isoSpec.hom) ≫ hU_P.isoSpec.inv = mUg by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
    exact hL.symm.trans (hinv.trans hR)
  have hf_eq : (mg ≫ f).base P_loc = (mg ≫ f).base η_loc := by
    rw [← hmUg]
    exact congr_arg U_P.ι.base hmUg_eq
  change f.base (mg.base P_loc) = f.base (mg.base η_loc) at hf_eq
  rwa [hmg_P, hmg_η] at hf_eq

/-! #### Section 8.4: Lemma C — Homogeneous radical ideal & Nakayama on `V(w) ≅ 𝔸²_ℤ` -/

private abbrev AZ : Type := MvPolynomial (Fin 2) ℤ
private noncomputable abbrev AZCat : CommRingCat.{0} := CommRingCat.of AZ
private noncomputable def θZ : A →+* AZ := MvPolynomial.map ev0

private lemma lemmaC_nakayama {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    (U_Z : Z.Opens) (p : ℕ) (hp : Nat.Prime p)
    (hVp : ∀ q : PrimeSpectrum AZ, (p : AZ) ∈ q.asIdeal →
      (MvPolynomial.X 0 ∉ q.asIdeal ∨ MvPolynomial.X 1 ∉ q.asIdeal) →
      ∃ x : XSch, UX.ι.base x = (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base q ∧
        f.base x ∈ (U_Z : Set Z)) :
    ∃ N : ℕ, ¬ (p ∣ N) ∧ ∀ q : PrimeSpectrum AZ, (N : AZ) ∉ q.asIdeal →
      (MvPolynomial.X 0 ∉ q.asIdeal ∨ MvPolynomial.X 1 ∉ q.asIdeal) →
      ∃ x : XSch, UX.ι.base x = (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base q ∧
        f.base x ∈ (U_Z : Set Z) := by
  let toW : Spec AZCat ⟶ WSch := Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)
  let UXZ : (Spec AZCat).Opens := toW ⁻¹ᵁ UX
  have hrange : Set.range (UXZ.ι ≫ toW).base ⊆ Set.range UX.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨⟨q, hq⟩, rfl⟩; exact hq
  let ιZ : UXZ.toScheme ⟶ XSch := IsOpenImmersion.lift UX.ι (UXZ.ι ≫ toW) hrange
  have hιZ : ιZ ≫ UX.ι = UXZ.ι ≫ toW := IsOpenImmersion.lift_fac _ _ _
  let Wset : Set (PrimeSpectrum AZ) :=
    UXZ.ι.base '' (((ιZ ≫ f) ⁻¹ᵁ U_Z : UXZ.toScheme.Opens) : Set UXZ.toScheme)
  have hW_open : IsOpen Wset := UXZ.ι.isOpenEmbedding.isOpenMap _ ((ιZ ≫ f) ⁻¹ᵁ U_Z).isOpen
  have hW_iff : ∀ q : PrimeSpectrum AZ, q ∈ Wset ↔
      ∃ x : XSch, UX.ι.base x = toW.base q ∧ f.base x ∈ (U_Z : Set Z) := by
    intro q
    constructor
    · rintro ⟨⟨q', hq'⟩, hmem, rfl⟩
      exact ⟨ιZ.base ⟨q', hq'⟩, congr_arg (fun t => t.base ⟨q', hq'⟩) hιZ, hmem⟩
    · rintro ⟨x, hx, hxf⟩
      have hqUX : q ∈ (UXZ : Set (Spec AZCat)) := by
        change toW.base q ∈ (UX : Set WSch)
        rw [← hx]; exact x.2
      refine ⟨⟨q, hqUX⟩, ?_, rfl⟩
      have hιx : ιZ.base ⟨q, hqUX⟩ = x := by
        apply UX.ι.isOpenEmbedding.injective
        change (ιZ ≫ UX.ι).base ⟨q, hqUX⟩ = UX.ι.base x
        rw [hιZ]; exact hx.symm
      change f.base (ιZ.base ⟨q, hqUX⟩) ∈ (U_Z : Set Z)
      rw [hιx]; exact hxf
  obtain ⟨I, hI_rad, hI_eq⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal Wsetᶜ).mp hW_open.isClosed_compl
  have hmem_I : ∀ q : PrimeSpectrum AZ, I ≤ q.asIdeal ↔ q ∉ Wset := by
    intro q
    have : q ∈ Wsetᶜ ↔ q ∈ PrimeSpectrum.zeroLocus (I : Set AZ) := by rw [hI_eq]
    simpa [PrimeSpectrum.mem_zeroLocus] using this.symm
  have hI_homog : ∀ r ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d r ∈ I := by
    intro r hr d
    rw [← hI_rad.radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (J : Ideal AZ) ⟨hIJ, hJprime⟩
    let q : PrimeSpectrum AZ := ⟨J, hJprime⟩
    by_cases hxy : MvPolynomial.X 0 ∈ J ∧ MvPolynomial.X 1 ∈ J
    · have h_deg_pos : ∀ k : ℕ, 0 < k → ∀ g : AZ, MvPolynomial.homogeneousComponent k g ∈ J := by
        intro k hk g
        rw [MvPolynomial.homogeneousComponent_apply]
        apply J.sum_mem
        intro m hm
        rw [Finset.mem_filter] at hm
        have hdeg : m 0 + m 1 = k := (finsupp_degree_fin2 m).symm.trans hm.2
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        by_cases h0 : 0 < m 0
        · rw [show (MvPolynomial.X 0 : AZ) ^ m 0 =
              (MvPolynomial.X 0 : AZ) * (MvPolynomial.X 0 : AZ) ^ (m 0 - 1) from by
            rw [← pow_succ', Nat.sub_add_cancel h0]]
          exact J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_right _ hxy.1))
        · have h1 : 0 < m 1 := by omega
          rw [show (MvPolynomial.X 1 : AZ) ^ m 1 =
              (MvPolynomial.X 1 : AZ) * (MvPolynomial.X 1 : AZ) ^ (m 1 - 1) from by
            rw [← pow_succ', Nat.sub_add_cancel h1]]
          exact J.mul_mem_left _ (J.mul_mem_left _ (J.mul_mem_right _ hxy.2))
      by_cases hd : d = 0
      · subst hd
        have hsum := MvPolynomial.sum_homogeneousComponent r
        have hsplit : MvPolynomial.homogeneousComponent 0 r =
            r - ∑ k ∈ Finset.Ico 1 (r.totalDegree + 1), MvPolynomial.homogeneousComponent k r := by
          have hrange : Finset.range (r.totalDegree + 1) =
              insert 0 (Finset.Ico 1 (r.totalDegree + 1)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrange, Finset.sum_insert (by simp)] at hsum
          exact eq_sub_of_add_eq hsum
        rw [hsplit]
        apply J.sub_mem (hIJ hr)
        apply J.sum_mem
        intro k hk
        exact h_deg_pos k (Finset.mem_Ico.mp hk).1 r
      · exact h_deg_pos d (Nat.pos_of_ne_zero hd) r
    · have hxy_or : MvPolynomial.X 0 ∉ J ∨ MvPolynomial.X 1 ∉ J := by tauto
      haveI : Ideal.IsPrime J := hJprime
      let S := AZ ⧸ J
      let πJ : AZ →+* S := Ideal.Quotient.mk J
      let θS : A →+* S := πJ.comp θZ
      let coS : AZ →+* LaurentPolynomial S :=
        MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (πJ.comp MvPolynomial.C))
          ![LaurentPolynomial.T 1 * LaurentPolynomial.C (πJ (MvPolynomial.X 0)),
            LaurentPolynomial.T 1 * LaurentPolynomial.C (πJ (MvPolynomial.X 1))]
      let K := FractionRing S
      let ιK : S →+* K := algebraMap S K
      let ρS : A →+* K := ιK.comp θS
      have hρx : ρS xA = ιK (πJ (MvPolynomial.X 0)) := by simp [ρS, θS, θZ, xA]
      have hρy : ρS yA = ιK (πJ (MvPolynomial.X 1)) := by simp [ρS, θS, θZ, yA]
      have hρ_range : Set.range (Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of K) ρS)).base ⊆ Set.range UX.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨r0, rfl⟩
        rcases hxy_or with hx0 | hx1
        · left; left
          have hne : ρS xA ≠ 0 := by
            rw [hρx, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective S K),
              Ideal.Quotient.eq_zero_iff_mem]
            exact hx0
          exact fun hm => r0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (IsUnit.mk0 _ hne))
        · left; right
          have hne : ρS yA ≠ 0 := by
            rw [hρy, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective S K),
              Ideal.Quotient.eq_zero_iff_mem]
            exact hx1
          exact fun hm => r0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (IsUnit.mk0 _ hne))
      let m_q : Spec (CommRingCat.of K) ⟶ XSch :=
        IsOpenImmersion.lift UX.ι (Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of K) ρS)) hρ_range
      have hm_q : m_q ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of K) ρS) := IsOpenImmersion.lift_fac _ _ _
      let coK : A →+* LaurentPolynomial K :=
        MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (ρS.comp MvPolynomial.C))
          ![LaurentPolynomial.T 1 * LaurentPolynomial.C (ρS xA),
            LaurentPolynomial.T 1 * LaurentPolynomial.C (ρS yA)]
      have hcoK_range : Set.range (Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial K)) coK)).base ⊆ Set.range UX.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨r0, rfl⟩
        rcases hxy_or with hx0 | hx1
        · left; left
          have hne : ρS xA ≠ 0 := by
            rw [hρx, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective S K),
              Ideal.Quotient.eq_zero_iff_mem]
            exact hx0
          have hu : IsUnit (coK xA) := by
            rw [show coK xA = LaurentPolynomial.T 1 * LaurentPolynomial.C (ρS xA) from by
              dsimp [coK, xA]; simp]
            exact (LaurentPolynomial.isUnit_T (1 : ℤ)).mul
              ((IsUnit.mk0 _ hne).map LaurentPolynomial.C)
          exact fun hm => r0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
        · left; right
          have hne : ρS yA ≠ 0 := by
            rw [hρy, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective S K),
              Ideal.Quotient.eq_zero_iff_mem]
            exact hx1
          have hu : IsUnit (coK yA) := by
            rw [show coK yA = LaurentPolynomial.T 1 * LaurentPolynomial.C (ρS yA) from by
              dsimp [coK, yA]; simp]
            exact (LaurentPolynomial.isUnit_T (1 : ℤ)).mul
              ((IsUnit.mk0 _ hne).map LaurentPolynomial.C)
          exact fun hm => r0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
      let m'_q : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ XSch :=
        IsOpenImmersion.lift UX.ι (Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial K)) coK)) hcoK_range
      have hm'_q : m'_q ≫ UX.ι = Spec.map (CommRingCat.ofHom (R := ACat)
          (S := CommRingCat.of (LaurentPolynomial K)) coK) := IsOpenImmersion.lift_fac _ _ _
      have hgm := gm_inv_laurent_point hf_inv ρS m_q hm_q m'_q hm'_q
      let ηL : PrimeSpectrum (LaurentPolynomial K) := ⟨⊥, Ideal.isPrime_bot⟩
      let q' : PrimeSpectrum AZ :=
        PrimeSpectrum.comap ((AddMonoidAlgebra.mapRingHom (M := ℤ) ιK).comp coS) ηL
      have hq'_not : q' ∉ Wset := by
        intro hmem
        rw [hW_iff] at hmem
        obtain ⟨x', hx', hx'f⟩ := hmem
        have hmq' : m'_q.base ηL = x' := by
          apply UX.ι.isOpenEmbedding.injective
          change (m'_q ≫ UX.ι).base ηL = UX.ι.base x'
          rw [hm'_q, hx']
          apply PrimeSpectrum.ext; ext a
          have hcomp : coK = ((AddMonoidAlgebra.mapRingHom (M := ℤ) ιK).comp coS).comp θZ := by
            apply MvPolynomial.ringHom_ext
            · intro a0
              simp only [RingHom.comp_apply, coK, coS, θZ, ρS, θS, MvPolynomial.eval₂Hom_C,
                MvPolynomial.map_C, mapRingHom_C]
            · intro j; fin_cases j <;>
                simp [coK, coS, θZ, ρS, θS, xA, yA, mapRingHom_T, mapRingHom_C]
          rw [hcomp]; rfl
        have hpt := congr_arg (fun t => t.base ηL) hgm
        change f.base (m'_q.base ηL) =
          f.base (m_q.base ((Spec.map (CommRingCat.ofHom LaurentPolynomial.C)).base ηL)) at hpt
        rw [hmq'] at hpt
        have hq_in : q ∈ Wset := by
          rw [hW_iff]
          let ptK := (Spec.map (CommRingCat.ofHom (R := CommRingCat.of K)
            (S := CommRingCat.of (LaurentPolynomial K)) LaurentPolynomial.C)).base ηL
          refine ⟨m_q.base ptK, ?_, hpt ▸ hx'f⟩
          rw [← comp_base_apply, hm_q]
          apply PrimeSpectrum.ext; ext a
          change LaurentPolynomial.C (ιK (πJ (θZ a))) = 0 ↔ θZ a ∈ J
          rw [← Ideal.Quotient.eq_zero_iff_mem (I := J),
            ← map_eq_zero_iff ιK (IsFractionRing.injective S K)]
          exact ⟨fun h0 => by
              simpa [LaurentPolynomial.C_apply] using
                congr_arg (fun L : LaurentPolynomial K => L.coeff 0) h0,
            fun h0 => by rw [h0, map_zero]⟩
        exact ((hmem_I q).mp hIJ) hq_in
      have hr_q' : r ∈ q'.asIdeal := ((hmem_I q').mpr hq'_not) hr
      have hcoS_zero : coS r = 0 := by
        have h0 : AddMonoidAlgebra.mapRingHom (M := ℤ) ιK (coS r) = 0 := hr_q'
        apply LaurentPolynomial.ext; intro n
        have hn := congr_arg (fun L : LaurentPolynomial K => L.coeff n) h0
        rw [AddMonoidAlgebra.coeff_mapRingHom] at hn
        change ιK ((coS r).coeff n) = 0 at hn
        change (coS r).coeff n = 0
        exact IsFractionRing.injective S K (by rw [map_zero]; exact hn)
      have hcoS_eq : ∀ g : AZ, coS g =
          AddMonoidAlgebra.mapRingHom (M := ℤ) πJ (laurCoact ℤ g) := by
        intro g
        have hhom : coS = (AddMonoidAlgebra.mapRingHom (M := ℤ) πJ).comp (laurCoact ℤ) := by
          apply MvPolynomial.ringHom_ext
          · intro n; simp [coS, laurCoact, mapRingHom_C]
          · intro j; fin_cases j <;> simp [coS, laurCoact, mapRingHom_T, mapRingHom_C]
        exact congr_fun (congr_arg DFunLike.coe hhom) g
      have hd_zero := congr_arg (fun L : LaurentPolynomial S => L.coeff (d : ℤ)) hcoS_zero
      rw [hcoS_eq r, AddMonoidAlgebra.coeff_mapRingHom] at hd_zero
      change πJ ((laurCoact ℤ r).coeff (d : ℤ)) = 0 at hd_zero
      have hcomp_eq : (laurCoact ℤ r).coeff (d : ℤ) = MvPolynomial.homogeneousComponent d r := by
        ext m
        rw [coeff_coeff_laurCoact, MvPolynomial.coeff_homogeneousComponent, finsupp_degree_fin2]
        by_cases h : m 0 + m 1 = d
        · rw [if_pos (by exact_mod_cast h), if_pos h]
        · rw [if_neg (by exact_mod_cast h), if_neg h]
      rw [hcomp_eq] at hd_zero
      exact Ideal.Quotient.eq_zero_iff_mem.mp hd_zero
  have hX_rad : ∀ i : Fin 2, MvPolynomial.X i ∈ (I ⊔ Ideal.span {(p : AZ)}).radical := by
    intro i
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (J : Ideal AZ) ⟨hsup, hJprime⟩
    have hIJ : I ≤ J := le_trans le_sup_left hsup
    have hpJ : (p : AZ) ∈ J := hsup (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    by_contra hXi
    have hmem : (⟨J, hJprime⟩ : PrimeSpectrum AZ) ∈ Wset := by
      rw [hW_iff]
      exact hVp ⟨J, hJprime⟩ hpJ (by fin_cases i <;> [exact Or.inl hXi; exact Or.inr hXi])
    exact ((hmem_I ⟨J, hJprime⟩).mp hIJ) hmem
  obtain ⟨m0, hm0⟩ := hX_rad 0
  obtain ⟨m1, hm1⟩ := hX_rad 1
  let m := max m0 m1
  have hX0m : (MvPolynomial.X 0 : AZ) ^ m ∈ I ⊔ Ideal.span {(p : AZ)} := by
    rw [show (MvPolynomial.X 0 : AZ) ^ m = (MvPolynomial.X 0) ^ m0 * (MvPolynomial.X 0) ^ (m - m0)
      from by rw [← pow_add, Nat.add_sub_cancel' (le_max_left m0 m1)]]
    exact Ideal.mul_mem_right _ _ hm0
  have hX1m : (MvPolynomial.X 1 : AZ) ^ m ∈ I ⊔ Ideal.span {(p : AZ)} := by
    rw [show (MvPolynomial.X 1 : AZ) ^ m = (MvPolynomial.X 1) ^ m1 * (MvPolynomial.X 1) ^ (m - m1)
      from by rw [← pow_add, Nat.add_sub_cancel' (le_max_right m0 m1)]]
    exact Ideal.mul_mem_right _ _ hm1
  let M : Submodule ℤ AZ := MvPolynomial.homogeneousSubmodule (Fin 2) ℤ (2 * m)
  let IM : Submodule ℤ M := (I.restrictScalars ℤ).comap M.subtype
  let Q := M ⧸ IM
  have hQ_fg : (⊤ : Submodule ℤ Q).FG := by
    have htop : (⊤ : Submodule ℤ M).FG :=
      M.fg_top.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 2) (R := ℤ) (2 * m))
    have hqtop : (⊤ : Submodule ℤ Q) = (⊤ : Submodule ℤ M).map (Submodule.mkQ IM) := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    rw [hqtop]
    exact htop.map _
  have hQ_le : (⊤ : Submodule ℤ Q) ≤ (Ideal.span {(p : ℤ)}) • (⊤ : Submodule ℤ Q) := by
    intro q _
    obtain ⟨⟨g, hgM⟩, rfl⟩ := Submodule.mkQ_surjective IM q
    have hg_sum : g = ∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d) := g.as_sum
    have hmon_mem : ∀ (d : Fin 2 →₀ ℕ) (hd : d ∈ g.support),
        (⟨MvPolynomial.monomial d (g.coeff d),
          MvPolynomial.isHomogeneous_monomial (g.coeff d)
            (by rw [Finsupp.degree_eq_weight_one]
                exact hgM (MvPolynomial.mem_support_iff.mp hd))⟩ : M) ∈
        ((Ideal.span {(p : ℤ)}) • (⊤ : Submodule ℤ Q)).comap (Submodule.mkQ IM) := by
      intro d hd
      have hdeg_d : d.degree = 2 * m := by
        rw [Finsupp.degree_eq_weight_one]
        exact hgM (MvPolynomial.mem_support_iff.mp hd)
      have hdeg : d 0 + d 1 = 2 * m := (finsupp_degree_fin2 d).symm.trans hdeg_d
      have hmon_eq : MvPolynomial.monomial d (g.coeff d) =
          MvPolynomial.C (g.coeff d) * (MvPolynomial.X 0) ^ d 0 * (MvPolynomial.X 1) ^ d 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, mul_assoc]
      have hdecomp : ∃ u ∈ I, ∃ v : AZ, MvPolynomial.monomial d (g.coeff d) = u + (p : ℤ) • v := by
        by_cases h0 : m ≤ d 0
        · obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Submodule.mem_sup.mp hX0m
          rw [Ideal.mem_span_singleton] at hv0
          rcases hv0 with ⟨w0', rfl⟩
          let rest : AZ := MvPolynomial.C (g.coeff d) *
            (MvPolynomial.X 0) ^ (d 0 - m) * (MvPolynomial.X 1) ^ d 1
          refine ⟨u0 * rest, I.mul_mem_right _ hu0, w0' * rest, ?_⟩
          rw [hmon_eq, show (MvPolynomial.X 0 : AZ) ^ d 0 =
              (MvPolynomial.X 0) ^ m * (MvPolynomial.X 0) ^ (d 0 - m) from by
            rw [← pow_add, Nat.add_sub_cancel' h0], ← huv0, zsmul_eq_mul, Int.cast_natCast]
          dsimp [rest]; ring
        · have h1 : m ≤ d 1 := by omega
          obtain ⟨u1, hu1, v1, hv1, huv1⟩ := Submodule.mem_sup.mp hX1m
          rw [Ideal.mem_span_singleton] at hv1
          rcases hv1 with ⟨w1', rfl⟩
          let rest : AZ := MvPolynomial.C (g.coeff d) *
            (MvPolynomial.X 0) ^ d 0 * (MvPolynomial.X 1) ^ (d 1 - m)
          refine ⟨u1 * rest, I.mul_mem_right _ hu1, w1' * rest, ?_⟩
          rw [hmon_eq, show (MvPolynomial.X 1 : AZ) ^ d 1 =
              (MvPolynomial.X 1) ^ m * (MvPolynomial.X 1) ^ (d 1 - m) from by
            rw [← pow_add, Nat.add_sub_cancel' h1], ← huv1, zsmul_eq_mul, Int.cast_natCast]
          dsimp [rest]; ring
      obtain ⟨u, huI, v, huv⟩ := hdecomp
      have hhom := congr_arg (MvPolynomial.homogeneousComponent (2 * m)) huv
      have hlhs : MvPolynomial.homogeneousComponent (2 * m) (MvPolynomial.monomial d (g.coeff d)) =
          MvPolynomial.monomial d (g.coeff d) :=
        MvPolynomial.homogeneousComponent_eq_self
          (MvPolynomial.isHomogeneous_monomial (g.coeff d) hdeg_d)
      rw [hlhs, map_add, LinearMap.map_smul] at hhom
      let uM : M := ⟨MvPolynomial.homogeneousComponent (2 * m) u,
        MvPolynomial.homogeneousComponent_mem (2 * m) u⟩
      let vM : M := ⟨MvPolynomial.homogeneousComponent (2 * m) v,
        MvPolynomial.homogeneousComponent_mem (2 * m) v⟩
      have hMeq : (⟨MvPolynomial.monomial d (g.coeff d),
          MvPolynomial.isHomogeneous_monomial (g.coeff d) hdeg_d⟩ : M) = uM + (p : ℤ) • vM :=
        Subtype.ext hhom
      rw [Submodule.mem_comap, hMeq, map_add, LinearMap.map_smul]
      have huQ : Submodule.mkQ IM uM = 0 :=
        (Submodule.Quotient.mk_eq_zero IM).mpr (hI_homog u huI (2 * m))
      rw [huQ, zero_add]
      exact Submodule.smul_mem_smul
        (Ideal.subset_span (Set.mem_singleton (p : ℤ))) Submodule.mem_top
    have hg_eq : (⟨g, hgM⟩ : M) =
        ∑ d ∈ g.support.attach,
          (⟨MvPolynomial.monomial d.1 (g.coeff d.1),
            MvPolynomial.isHomogeneous_monomial (g.coeff d.1)
              (by rw [Finsupp.degree_eq_weight_one]
                  exact hgM (MvPolynomial.mem_support_iff.mp d.2))⟩ : M) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      conv_lhs => rw [hg_sum]
      exact (Finset.sum_attach g.support (fun d => MvPolynomial.monomial d (g.coeff d))).symm
    have hsum_mem : (⟨g, hgM⟩ : M) ∈
        ((Ideal.span {(p : ℤ)}) • (⊤ : Submodule ℤ Q)).comap (Submodule.mkQ IM) := by
      rw [hg_eq]
      exact Submodule.sum_mem _ (fun d _ => hmon_mem d.1 d.2)
    exact hsum_mem
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(p : ℤ)}) (⊤ : Submodule ℤ Q) hQ_fg hQ_le
  have hp_not_dvd_r : ¬ ((p : ℤ) ∣ r) := by
    intro hpr
    rw [Ideal.mem_span_singleton] at hr_sub
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hpr hr_sub
      simpa using this
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  have hr_mul : ∀ g : AZ, g.IsHomogeneous (2 * m) → (r : AZ) * g ∈ I := by
    intro g hg
    have h0 := hr_ann (Submodule.mkQ IM ⟨g, hg⟩) Submodule.mem_top
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    change r • g ∈ I at h0
    rwa [zsmul_eq_mul] at h0
  have hX0_hom : ((MvPolynomial.X 0 : AZ) ^ (2 * m)).IsHomogeneous (2 * m) := by
    simpa using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).pow (2 * m)
  have hX1_hom : ((MvPolynomial.X 1 : AZ) ^ (2 * m)).IsHomogeneous (2 * m) := by
    simpa using (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)).pow (2 * m)
  let N : ℕ := r.natAbs
  refine ⟨N, fun hdiv => hp_not_dvd_r (Int.ofNat_dvd_left.mpr hdiv), ?_⟩
  intro q hNq hxy
  rw [← hW_iff]
  by_contra hnot
  have hIq : I ≤ q.asIdeal := (hmem_I q).mpr hnot
  have hN_eq : (N : AZ) = (r : AZ) ∨ (N : AZ) = -(r : AZ) := by
    rcases Int.natAbs_eq r with h | h
    · left; rw [← Int.cast_natCast (R := AZ) N]; exact congr_arg Int.cast h.symm
    · right; rw [← Int.cast_natCast (R := AZ) N, h, Int.cast_neg, neg_neg]
  have hNX0 : (N : AZ) * (MvPolynomial.X 0) ^ (2 * m) ∈ q.asIdeal := by
    rcases hN_eq with h | h
    · rw [h]; exact hIq (hr_mul _ hX0_hom)
    · rw [h, neg_mul]; exact q.asIdeal.neg_mem (hIq (hr_mul _ hX0_hom))
  have hNX1 : (N : AZ) * (MvPolynomial.X 1) ^ (2 * m) ∈ q.asIdeal := by
    rcases hN_eq with h | h
    · rw [h]; exact hIq (hr_mul _ hX1_hom)
    · rw [h, neg_mul]; exact q.asIdeal.neg_mem (hIq (hr_mul _ hX1_hom))
  rcases hxy with hx0 | hx1
  · rcases q.isPrime.mem_or_mem hNX0 with hN | hX
    · exact hNq hN
    · exact hx0 (q.isPrime.mem_of_pow_mem (2 * m) hX)
  · rcases q.isPrime.mem_or_mem hNX1 with hN | hX
    · exact hNq hN
    · exact hx1 (q.isPrime.mem_of_pow_mem (2 * m) hX)

/-! #### Section 8.5: Cases 2 & 3, `IsCategoricalQuotient`, and `OMA.disproof` -/

private lemma primeSpectrum_comap_surj_of_ker_le {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hsurj : Function.Surjective φ) (q : PrimeSpectrum R)
    (hker : ∀ r : R, φ r = 0 → r ∈ q.asIdeal) :
    ∃ qS : PrimeSpectrum S, PrimeSpectrum.comap φ qS = q := by
  let J : Ideal S :=
    { carrier := φ '' (q.asIdeal : Set R)
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, q.asIdeal.add_mem ha hb, map_add φ a b⟩
      zero_mem' := ⟨0, q.asIdeal.zero_mem, map_zero φ⟩
      smul_mem' := by
        rintro s _ ⟨a, ha, rfl⟩
        obtain ⟨r, rfl⟩ := hsurj s
        exact ⟨r * a, q.asIdeal.mul_mem_left r ha, map_mul φ r a⟩ }
  have hcomap : Ideal.comap φ J = q.asIdeal := by
    ext r
    constructor
    · rintro ⟨a, ha, hfa⟩
      have hsub : r - a ∈ q.asIdeal := hker (r - a) (by rw [map_sub, hfa, sub_self])
      have : r = (r - a) + a := by ring
      rw [this]; exact q.asIdeal.add_mem hsub ha
    · intro hr; exact ⟨r, hr, rfl⟩
  have hJprime : J.IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : R) ∈ Ideal.comap φ J := by
        change φ 1 ∈ J; rw [map_one, htop]; trivial
      rw [hcomap] at h1
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · intro s1 s2 hs
      obtain ⟨r1, rfl⟩ := hsurj s1
      obtain ⟨r2, rfl⟩ := hsurj s2
      have hr : r1 * r2 ∈ q.asIdeal := by rw [← hcomap]; change φ (r1 * r2) ∈ J; rwa [map_mul]
      rcases q.isPrime.mem_or_mem hr with h1 | h2
      · left; exact ⟨r1, h1, rfl⟩
      · right; exact ⟨r2, h2, rfl⟩
  exact ⟨⟨J, hJprime⟩, PrimeSpectrum.ext hcomap⟩

private lemma ker_ev0_eq_dvd_w0 (a : A0) : ev0 a = 0 ↔ w0 ∣ a := by
  constructor
  · intro h0
    obtain ⟨p, rfl⟩ := mkA0_surjective a
    have hp0 : p.coeff 0 = 0 := by
      have : p.eval 0 = 0 := h0
      rwa [← Polynomial.coeff_zero_eq_eval_zero] at this
    refine ⟨mkA0 (∑ i ∈ Finset.range p.natDegree, Polynomial.monomial i (p.coeff (i + 1))), ?_⟩
    change mkA0 p = mkA0 Polynomial.X * mkA0 _
    rw [← map_mul]; congr 1
    ext n
    cases n with
    | zero => simp [hp0]
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k < p.natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [hbk]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro b hb; have hbk : b ≠ k := by rw [Finset.mem_range] at hb; omega
          simp [hbk]
  · rintro ⟨b, rfl⟩; simp

private lemma ev0_surjective : Function.Surjective ev0 := fun n =>
  ⟨(n : A0), by change ev0 (Int.castRingHom A0 n) = n; exact map_intCast ev0 n⟩

private lemma mod2_surjective : Function.Surjective mod2 := by
  intro q
  let qZ : Polynomial ℤ :=
    ∑ i ∈ Finset.range (q.natDegree + 1),
      Polynomial.monomial i (if q.coeff i = 0 then (0 : ℤ) else 1)
  refine ⟨mkA0 qZ, ?_⟩
  change Polynomial.map (Int.castRingHom (ZMod 2)) qZ = q
  ext n
  rw [Polynomial.coeff_map]
  simp only [qZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n < q.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (q.coeff n) with hv | hv <;> simp [hv]
    · intro b _ hbn; simp [hbn]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · rw [Finset.sum_eq_zero]
    · rw [map_zero]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro b hb; have hbn : b ≠ n := by rw [Finset.mem_range] at hb; omega
      simp [hbn]

private lemma ker_mod2_eq_dvd_two (a : A0) : mod2 a = 0 ↔ (2 : A0) ∣ a := by
  constructor
  · intro h2
    have h0 : ∃ n : ℤ, ev0 a = 2 * n := by
      obtain ⟨p, rfl⟩ := mkA0_surjective a
      have hc : (Polynomial.map (Int.castRingHom (ZMod 2)) p).coeff 0 = 0 := by
        rw [show Polynomial.map (Int.castRingHom (ZMod 2)) p = 0 from h2]; simp
      rw [Polynomial.coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
      have hev : ev0 (mkA0 p) = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm
      rw [hev]; exact hc
    obtain ⟨n, hn⟩ := h0
    refine ⟨(n : A0), ?_⟩
    apply sub_eq_zero.mp
    apply eq_zero_of_ev0_of_mod2
    · rw [map_sub, map_mul, map_ofNat, hn, show ev0 (n : A0) = n from by
        change ev0 (Int.castRingHom A0 n) = n; exact map_intCast ev0 n, sub_self]
    · rw [map_sub, h2, map_mul, map_ofNat]
      have hz2 : (2 : Polynomial (ZMod 2)) = 0 := by
        rw [← Polynomial.C_ofNat]; simp; rfl
      rw [hz2, zero_mul, sub_self]
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_ofNat]
    have hz2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_ofNat]; simp; rfl
    rw [hz2, zero_mul]

private lemma factor_X_zmod2 : ∀ (d : ℕ) (r : Polynomial (ZMod 2)),
    r ≠ 0 → r.natDegree ≤ d →
    ∃ (k : ℕ) (q0 : Polynomial (ZMod 2)), r = Polynomial.X ^ k * q0 ∧ q0.eval 0 = 1 := by
  intro d
  induction d with
  | zero =>
    intro r hr hd
    refine ⟨0, r, by simp, ?_⟩
    have hr0 : r = Polynomial.C (r.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)
    have hc0 : r.coeff 0 ≠ 0 := fun h0 => hr (by rw [hr0, h0, map_zero])
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (r.coeff 0) with hv | hv
    · exact absurd hv hc0
    · exact hv
  | succ d ih =>
    intro r hr hd
    by_cases h0 : r.eval 0 = 0
    · have hdvd : Polynomial.X ∣ r :=
        Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0)
      rcases hdvd with ⟨r1, rfl⟩
      have hr1 : r1 ≠ 0 := fun h => hr (by rw [h, mul_zero])
      have hdeg1 : r1.natDegree ≤ d := by
        have hmul := Polynomial.natDegree_mul Polynomial.X_ne_zero hr1
        rw [Polynomial.natDegree_X] at hmul
        omega
      obtain ⟨k, q0, hq0, hev⟩ := ih r1 hr1 hdeg1
      exact ⟨k + 1, q0, by rw [pow_succ', mul_assoc, hq0], hev⟩
    · refine ⟨0, r, by simp, ?_⟩
      rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (r.eval 0) with hv | hv
      · exact absurd hv h0
      · exact hv

private lemma lift_q0_zmod2 (q0 : Polynomial (ZMod 2)) (hq0 : q0.eval 0 = 1) :
    ∃ a : A0, ev0 a = 1 ∧ mod2 a = q0 := by
  let qZ : Polynomial ℤ :=
    ∑ i ∈ Finset.range (q0.natDegree + 1),
      Polynomial.monomial i (if q0.coeff i = 0 then (0 : ℤ) else 1)
  refine ⟨mkA0 qZ, ?_, ?_⟩
  · change qZ.eval 0 = 1
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simp only [qZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte]
      rw [Polynomial.coeff_zero_eq_eval_zero, hq0]; simp
    · intro b _ hb0; simp [hb0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  · change Polynomial.map (Int.castRingHom (ZMod 2)) qZ = q0
    ext n
    rw [Polynomial.coeff_map]
    simp only [qZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n < q0.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte]
        rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (q0.coeff n) with hv | hv <;> simp [hv]
      · intro b _ hbn; simp [hbn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [Finset.sum_eq_zero]
      · rw [map_zero]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro b hb; have hbn : b ≠ n := by rw [Finset.mem_range] at hb; omega
        simp [hbn]

private lemma factor_prime_nat (p : ℕ) (hp : Nat.Prime p) :
    ∀ (b n : ℕ), n ≠ 0 → n ≤ b → ∃ (e M : ℕ), n = p ^ e * M ∧ ¬ (p ∣ M) ∧ M ≠ 0 := by
  intro b
  induction b with
  | zero => intro n hn hb; omega
  | succ b ih =>
    intro n hn hb
    by_cases hdiv : p ∣ n
    · rcases hdiv with ⟨n1, rfl⟩
      have hn1 : n1 ≠ 0 := fun h => hn (by rw [h, mul_zero])
      have hlt : n1 ≤ b := by
        have h2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨e, M, hM, hndiv, hM0⟩ := ih n1 hn1 hlt
      exact ⟨e + 1, M, by rw [pow_succ', mul_assoc, hM], hndiv, hM0⟩
    · exact ⟨0, n, by simp, hdiv, hn⟩

private lemma exists_int_mul_mem_of_mem_map_rat (I : Ideal AZ) (g : AZ)
    (hg : MvPolynomial.map (algebraMap ℤ ℚ) g ∈
      Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ)) I) :
    ∃ M : ℤ, M ≠ 0 ∧ (M : AZ) * g ∈ I := by
  have hclear_poly : ∀ c : MvPolynomial (Fin 2) ℚ,
      ∃ (D : ℤ) (cZ : AZ), D ≠ 0 ∧
        (D : MvPolynomial (Fin 2) ℚ) * c = MvPolynomial.map (algebraMap ℤ ℚ) cZ := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C q =>
      refine ⟨(q.den : ℤ), MvPolynomial.C q.num, Int.natCast_ne_zero.mpr q.den_nz, ?_⟩
      rw [MvPolynomial.map_C, ← map_intCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)) (q.den : ℤ),
        ← map_mul]
      congr 1
      change (q.den : ℚ) * q = (q.num : ℚ)
      rw [mul_comm]; exact Rat.mul_den_eq_num q
    | add p q hp hq =>
      obtain ⟨D1, c1, hD1, hc1⟩ := hp
      obtain ⟨D2, c2, hD2, hc2⟩ := hq
      refine ⟨D1 * D2, (D2 : AZ) * c1 + (D1 : AZ) * c2, mul_ne_zero hD1 hD2, ?_⟩
      simp only [map_add, map_mul, map_intCast, Int.cast_mul, ← hc1, ← hc2]
      ring
    | mul_X p i hp =>
      obtain ⟨D, cZ, hD, hc⟩ := hp
      refine ⟨D, cZ * MvPolynomial.X i, hD, ?_⟩
      rw [map_mul, MvPolynomial.map_X, ← hc, mul_assoc]
  have hspan : ∀ r ∈ Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ)) I,
      ∃ (M : ℤ) (g' : AZ), M ≠ 0 ∧ g' ∈ I ∧
        (M : MvPolynomial (Fin 2) ℚ) * r = MvPolynomial.map (algebraMap ℤ ℚ) g' := by
    intro r hr
    rw [Ideal.map] at hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨g0, hg0, rfl⟩
      exact ⟨1, g0, one_ne_zero, hg0, by simp⟩
    · exact ⟨1, 0, one_ne_zero, I.zero_mem, by simp⟩
    · rintro r1 r2 _ _ ⟨M1, g1, hM1, hg1, hr1⟩ ⟨M2, g2, hM2, hg2, hr2⟩
      refine ⟨M1 * M2, (M2 : AZ) * g1 + (M1 : AZ) * g2, mul_ne_zero hM1 hM2,
        I.add_mem (I.mul_mem_left _ hg1) (I.mul_mem_left _ hg2), ?_⟩
      simp only [map_add, map_mul, map_intCast, Int.cast_mul, ← hr1, ← hr2]
      ring
    · rintro c r0 _ ⟨M, g0, hM, hg0, hr0⟩
      obtain ⟨D, cZ, hD, hcZ⟩ := hclear_poly c
      refine ⟨D * M, cZ * g0, mul_ne_zero hD hM, I.mul_mem_left cZ hg0, ?_⟩
      change ((D * M : ℤ) : MvPolynomial (Fin 2) ℚ) * (c * r0) =
        MvPolynomial.map (algebraMap ℤ ℚ) (cZ * g0)
      rw [map_mul, ← hcZ, ← hr0, Int.cast_mul]; ring
  obtain ⟨M, g', hM, hg', heq⟩ := hspan _ hg
  refine ⟨M, hM, ?_⟩
  have hmap : MvPolynomial.map (algebraMap ℤ ℚ) ((M : AZ) * g) =
      MvPolynomial.map (algebraMap ℤ ℚ) g' := by
    rw [map_mul, map_intCast, heq]
  have hinj : Function.Injective (MvPolynomial.map (algebraMap ℤ ℚ) : AZ →+* _) :=
    MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [hinj hmap]; exact hg'

private noncomputable def p0Y : YSch :=
  PrimeSpectrum.comap ((Int.castRingHom (ZMod 2)).comp ev0) ⟨⊥, Ideal.isPrime_bot⟩

private lemma case2_open_at_p0 {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f) :
    ∃ h : A0, p0Y ∈ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ∧
      ∃ U_Z : Z.Opens, IsAffineOpen U_Z ∧
        piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ≤ f ⁻¹ᵁ U_Z := by
  let F2w := Polynomial (ZMod 2)
  let BF2 := MvPolynomial (Fin 2) F2w
  let θF2 : A →+* BF2 := MvPolynomial.map mod2
  let ψ0 : F2w →+* ZMod 2 := Polynomial.evalRingHom 0
  let η0_F2 : PrimeSpectrum BF2 := PrimeSpectrum.comap (MvPolynomial.map ψ0) ⟨⊥, Ideal.isPrime_bot⟩
  have hη0_UX :
      (Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of BF2) θF2)).base η0_F2 ∈
      (UX : Set WSch) := by
    left; left
    change MvPolynomial.map ψ0 (θF2 xA) ≠ 0
    dsimp only [θF2, xA]
    rw [MvPolynomial.map_X, MvPolynomial.map_X]
    exact MvPolynomial.X_ne_zero 0
  let xη0 : XSch :=
    ⟨(Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of BF2) θF2)).base η0_F2,
    hη0_UX⟩
  have hxη0_ι : UX.ι.base xη0 =
      (Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of BF2) θF2)).base η0_F2 := rfl
  have hf_eq_Dw : ∀ x : XSch, w0 ∉ (piX.base x).asIdeal →
      f.base x = f.base (secX.base (piX.base x)) := by
    intro x hxw
    obtain ⟨h1, hyh1, U1, hU1, hsub1⟩ := case1_open_on_Dw hf_inv (piX.base x) hxw
    have heq := lemmaA_eq_on_basicOpen hf_inv h1 U1 hU1 hsub1
    have hpt := congr_arg (fun t => t.base ⟨x, hyh1⟩) heq
    exact hpt.symm
  have hfind_q0 : ∀ (U : Z.Opens) (xP : XSch),
      (2 : A) ∈ (UX.ι.base xP).asIdeal → f.base xP ∈ (U : Set Z) →
      ∃ (q0 : F2w) (a_q0 : A0), q0.eval 0 = 1 ∧ ev0 a_q0 = 1 ∧ mod2 a_q0 = q0 ∧
        ∀ x : XSch, w0 * a_q0 ∉ (piX.base x).asIdeal → f.base x ∈ (U : Set Z) := by
    intro U xP h2P hxPU
    have hkerF2 : ∀ r : A, θF2 r = 0 → r ∈ (UX.ι.base xP).asIdeal := by
      intro r hr
      have hcoeff : ∀ m : Fin 2 →₀ ℕ, (2 : A0) ∣ r.coeff m := by
        intro m
        rw [← ker_mod2_eq_dvd_two]
        have := congr_arg (MvPolynomial.coeff m) hr
        rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      rw [r.as_sum]
      apply (UX.ι.base xP).asIdeal.sum_mem
      intro m _
      obtain ⟨c, hc⟩ := hcoeff m
      rw [hc, MvPolynomial.monomial_eq, map_mul, map_ofNat]
      exact (UX.ι.base xP).asIdeal.mul_mem_right _
        ((UX.ι.base xP).asIdeal.mul_mem_right _ h2P)
    obtain ⟨qP, hqP⟩ := primeSpectrum_comap_surj_of_ker_le θF2
      (MvPolynomial.map_surjective mod2 mod2_surjective) (UX.ι.base xP) hkerF2
    let toWF2 : Spec (CommRingCat.of BF2) ⟶ WSch :=
      Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of BF2) θF2)
    let UXF2 : (Spec (CommRingCat.of BF2)).Opens := toWF2 ⁻¹ᵁ UX
    let ιF2 : UXF2.toScheme ⟶ XSch :=
      IsOpenImmersion.lift UX.ι (UXF2.ι ≫ toWF2)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨q, hq⟩, rfl⟩; exact hq)
    have hιF2 : ιF2 ≫ UX.ι = UXF2.ι ≫ toWF2 := IsOpenImmersion.lift_fac _ _ _
    let OF2 : Set (PrimeSpectrum BF2) :=
      UXF2.ι.base '' (((ιF2 ≫ f) ⁻¹ᵁ U : UXF2.toScheme.Opens) : Set UXF2.toScheme)
    have hOF2_open : IsOpen OF2 := UXF2.ι.isOpenEmbedding.isOpenMap _ ((ιF2 ≫ f) ⁻¹ᵁ U).isOpen
    have hqP_UX : qP ∈ (UXF2 : Set (Spec (CommRingCat.of BF2))) := by
      change toWF2.base qP ∈ (UX : Set WSch)
      have : toWF2.base qP = UX.ι.base xP := hqP
      rw [this]; exact xP.2
    have hqP_mem : qP ∈ OF2 := by
      refine ⟨⟨qP, hqP_UX⟩, ?_, rfl⟩
      have hιx : ιF2.base ⟨qP, hqP_UX⟩ = xP := by
        apply UX.ι.isOpenEmbedding.injective
        change (ιF2 ≫ UX.ι).base ⟨qP, hqP_UX⟩ = UX.ι.base xP
        rw [hιF2]; exact hqP
      change f.base (ιF2.base ⟨qP, hqP_UX⟩) ∈ (U : Set Z)
      rw [hιx]; exact hxPU
    have hbot_mem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum BF2) ∈ OF2 := by
      obtain ⟨_, ⟨r, rfl⟩, hrP, hrsub⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hOF2_open qP hqP_mem
      exact hrsub (fun h0 => hrP (by rw [Ideal.mem_bot.mp h0]; exact qP.asIdeal.zero_mem))
    rcases hbot_mem with ⟨⟨botq, hbotUX⟩, hbotU, hboteq⟩
    have hbot_w : w0 ∉ (piX.base (ιF2.base ⟨botq, hbotUX⟩)).asIdeal := by
      have h1 : UX.ι.base (ιF2.base ⟨botq, hbotUX⟩) = toWF2.base ⟨⊥, Ideal.isPrime_bot⟩ := by
        change (ιF2 ≫ UX.ι).base ⟨botq, hbotUX⟩ = _
        rw [hιF2]
        have hb : botq = ⟨⊥, Ideal.isPrime_bot⟩ := hboteq
        change toWF2.base botq = _; rw [hb]
      change wA ∉ (UX.ι.base (ιF2.base ⟨botq, hbotUX⟩)).asIdeal
      rw [h1]
      change θF2 wA ≠ 0
      intro h0
      have := congr_arg (MvPolynomial.coeff 0) h0
      dsimp only [θF2, wA] at this
      rw [MvPolynomial.map_C, MvPolynomial.coeff_C, if_pos rfl, mod2_w0] at this
      exact Polynomial.X_ne_zero this
    have hsec_bot : (piX.base (ιF2.base ⟨botq, hbotUX⟩)) ∈
        (((secX ≫ f) ⁻¹ᵁ U : YSch.Opens) : Set YSch) := by
      change f.base (secX.base (piX.base (ιF2.base ⟨botq, hbotUX⟩))) ∈ (U : Set Z)
      rw [← hf_eq_Dw _ hbot_w]; exact hbotU
    obtain ⟨_, ⟨r0, rfl⟩, hr0_bot, hr0_sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ((secX ≫ f) ⁻¹ᵁ U).isOpen
        _ hsec_bot
    have hmod2_r0 : mod2 r0 ≠ 0 := by
      intro h0
      apply hr0_bot
      have h1 : UX.ι.base (ιF2.base ⟨botq, hbotUX⟩) = toWF2.base ⟨⊥, Ideal.isPrime_bot⟩ := by
        change (ιF2 ≫ UX.ι).base ⟨botq, hbotUX⟩ = _
        rw [hιF2]
        have hb : botq = ⟨⊥, Ideal.isPrime_bot⟩ := hboteq
        change toWF2.base botq = _; rw [hb]
      change MvPolynomial.C r0 ∈ (UX.ι.base (ιF2.base ⟨botq, hbotUX⟩)).asIdeal
      rw [h1]
      change θF2 (MvPolynomial.C r0) = 0
      dsimp only [θF2]; rw [MvPolynomial.map_C, h0, map_zero]
    obtain ⟨k, q0, hq0_eq, hq0_ev⟩ := factor_X_zmod2 (mod2 r0).natDegree (mod2 r0) hmod2_r0 le_rfl
    obtain ⟨a_q0, ha_ev, ha_mod2⟩ := lift_q0_zmod2 q0 hq0_ev
    refine ⟨q0, a_q0, hq0_ev, ha_ev, ha_mod2, ?_⟩
    intro x hxw
    have hx_w : w0 ∉ (piX.base x).asIdeal :=
      fun hw => hxw ((piX.base x).asIdeal.mul_mem_right a_q0 hw)
    have hx_a : a_q0 ∉ (piX.base x).asIdeal :=
      fun ha => hxw ((piX.base x).asIdeal.mul_mem_left w0 ha)
    have hw_r0 : w0 * r0 = w0 * (w0 ^ k * a_q0) := by
      apply sub_eq_zero.mp
      apply eq_zero_of_ev0_of_mod2
      · simp
      · simp [hq0_eq, ha_mod2]
    have hx_r0 : r0 ∉ (piX.base x).asIdeal := by
      intro hr0
      have hmem : w0 * (w0 ^ k * a_q0) ∈ (piX.base x).asIdeal := by
        rw [← hw_r0]; exact (piX.base x).asIdeal.mul_mem_left w0 hr0
      rcases (piX.base x).isPrime.mem_or_mem hmem with hw | hwa
      · exact hx_w hw
      · rcases (piX.base x).isPrime.mem_or_mem hwa with hwk | ha
        · exact hx_w ((piX.base x).isPrime.mem_of_pow_mem k hwk)
        · exact hx_a ha
    rw [hf_eq_Dw x hx_w]
    exact hr0_sub hx_r0
  have hconst_p0 : ∀ qZ : PrimeSpectrum AZ, (2 : AZ) ∈ qZ.asIdeal →
      (MvPolynomial.X 0 ∉ qZ.asIdeal ∨ MvPolynomial.X 1 ∉ qZ.asIdeal) →
      ∃ xP : XSch,
        UX.ι.base xP = (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base qZ ∧
        f.base xP = f.base xη0 := by
    intro qZ h2Z hxyZ
    have hUX_qZ : (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base qZ ∈
        (UX : Set WSch) := by
      rcases hxyZ with hx0 | hx1
      · left; left; change θZ xA ∉ qZ.asIdeal; simpa [θZ, xA] using hx0
      · left; right; change θZ yA ∉ qZ.asIdeal; simpa [θZ, yA] using hx1
    let xP : XSch := ⟨(Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base qZ, hUX_qZ⟩
    refine ⟨xP, rfl, ?_⟩
    obtain ⟨_, ⟨U_P, hU_P, rfl⟩, hxPU, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base xP)) isOpen_univ
    have h2P : (2 : A) ∈ (UX.ι.base xP).asIdeal := by
      change θZ (2 : A) ∈ qZ.asIdeal; simpa [θZ] using h2Z
    obtain ⟨q0, a_q0, hq0_ev, ha_ev, ha_mod2, hDw_sub⟩ := hfind_q0 U_P xP h2P hxPU
    have hq0_ne : q0 ≠ 0 := fun h0 => by
      rw [h0, Polynomial.eval_zero] at hq0_ev; exact zero_ne_one hq0_ev
    let D := Localization.Away q0
    have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D (by
      intro z hz; rcases (Submonoid.mem_powers_iff z q0).mp hz with ⟨t, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t hq0_ne))
    let ϖ : D := algebraMap F2w D Polynomial.X
    have hϖ_ne : ϖ ≠ 0 := by
      intro h0
      have hinj := IsLocalization.injective D (by
        intro z hz; rcases (Submonoid.mem_powers_iff z q0).mp hz with ⟨t, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t hq0_ne))
      exact Polynomial.X_ne_zero (hinj (by rw [map_zero]; exact h0))
    let ψ : D →+* ZMod 2 :=
      IsLocalization.Away.lift q0 (g := ψ0) (by rw [show ψ0 q0 = 1 from hq0_ev]; exact isUnit_one)
    have hker_ψ : ∀ d : D, ψ d = 0 ↔ ϖ ∣ d := by
      intro d
      constructor
      · intro hd
        obtain ⟨t, r, hr⟩ := IsLocalization.Away.surj q0 d
        have hψr : ψ0 r = 0 := by
          have := congr_arg ψ hr
          rw [map_mul, map_pow, hd, zero_mul] at this
          dsimp [ψ] at this; rw [IsLocalization.Away.lift_eq] at this
          exact this.symm
        have hdvd : Polynomial.X ∣ r :=
          Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hψr)
        rcases hdvd with ⟨r1, rfl⟩
        refine ⟨algebraMap F2w D r1 * (IsLocalization.Away.invSelf q0) ^ t, ?_⟩
        have hu : IsUnit ((algebraMap F2w D q0) ^ t) :=
          (IsLocalization.Away.algebraMap_isUnit q0).pow t
        apply hu.mul_right_cancel
        rw [hr, map_mul]
        calc algebraMap F2w D Polynomial.X * algebraMap F2w D r1
            = ϖ * algebraMap F2w D r1 * 1 := by rw [mul_one]
          _ = ϖ * algebraMap F2w D r1 * ((IsLocalization.Away.invSelf q0) ^ t *
                (algebraMap F2w D q0) ^ t) := by
              rw [← mul_pow, mul_comm (IsLocalization.Away.invSelf q0),
                IsLocalization.Away.mul_invSelf (S := D) q0, one_pow]
          _ = ϖ * (algebraMap F2w D r1 * (IsLocalization.Away.invSelf q0) ^ t) *
                (algebraMap F2w D q0) ^ t := by ring
      · rintro ⟨c, rfl⟩
        rw [map_mul]
        have hψϖ : ψ ϖ = 0 := by
          dsimp only [ψ, ϖ, ψ0]; rw [IsLocalization.Away.lift_eq]; exact Polynomial.eval_X
        rw [hψϖ, zero_mul]
    let θD : A0 →+* D := (algebraMap F2w D).comp mod2
    let BD := MvPolynomial (Fin 2) D
    let θBD : A →+* BD := MvPolynomial.map θD
    let toWBD : Spec (CommRingCat.of BD) ⟶ WSch :=
      Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of BD) θBD)
    have hqP_D_ex : ∃ P : PrimeSpectrum BD, toWBD.base P = UX.ι.base xP ∧
        ∀ d : D, MvPolynomial.C d ∈ P.asIdeal ↔ ψ d = 0 := by
      let mapZ2 : AZ →+* MvPolynomial (Fin 2) (ZMod 2) :=
        MvPolynomial.map (Int.castRingHom (ZMod 2))
      have hkerZ2 : ∀ r : AZ, mapZ2 r = 0 → r ∈ qZ.asIdeal := by
        intro r hr
        rw [r.as_sum]
        apply qZ.asIdeal.sum_mem
        intro m _
        have hm := congr_arg (MvPolynomial.coeff m) hr
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Int.coe_castRingHom,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
        rcases hm with ⟨c, hc⟩
        rw [hc, MvPolynomial.monomial_eq, map_mul, map_natCast, Nat.cast_ofNat]
        exact qZ.asIdeal.mul_mem_right _ (qZ.asIdeal.mul_mem_right _ h2Z)
      obtain ⟨qZ2, hqZ2⟩ := primeSpectrum_comap_surj_of_ker_le mapZ2
        (MvPolynomial.map_surjective _ (ZMod.intCast_surjective)) qZ hkerZ2
      let P : PrimeSpectrum BD := PrimeSpectrum.comap (MvPolynomial.map ψ) qZ2
      refine ⟨P, ?_, ?_⟩
      · apply PrimeSpectrum.ext; ext a
        change MvPolynomial.map ψ (θBD a) ∈ qZ2.asIdeal ↔ θZ a ∈ qZ.asIdeal
        rw [← hqZ2]
        change MvPolynomial.map ψ (θBD a) ∈ qZ2.asIdeal ↔ mapZ2 (θZ a) ∈ qZ2.asIdeal
        have hhom : (MvPolynomial.map ψ).comp θBD = mapZ2.comp θZ := by
          apply MvPolynomial.ringHom_ext
          · intro a0
            simp only [RingHom.comp_apply, θBD, θD, θZ, mapZ2, MvPolynomial.map_C]
            congr 1
            dsimp only [ψ]; rw [IsLocalization.Away.lift_eq]
            obtain ⟨p, rfl⟩ := mkA0_surjective a0
            change (Polynomial.map (Int.castRingHom (ZMod 2)) p).eval (0 : ZMod 2) =
              ((p.eval (0 : ℤ) : ℤ) : ZMod 2)
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
              ← Polynomial.coeff_zero_eq_eval_zero]; rfl
          · intro j; fin_cases j <;> simp [θBD, θZ, mapZ2]
        rw [show MvPolynomial.map ψ (θBD a) = mapZ2 (θZ a) from
          congr_fun (congr_arg DFunLike.coe hhom) a]
      · intro d
        change MvPolynomial.map ψ (MvPolynomial.C d) ∈ qZ2.asIdeal ↔ ψ d = 0
        rw [MvPolynomial.map_C]
        constructor
        · intro hmem
          by_contra hne
          exact qZ2.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
            ((IsUnit.mk0 (ψ d) hne).map MvPolynomial.C))
        · intro h0; rw [h0, map_zero]; exact qZ2.asIdeal.zero_mem
    obtain ⟨P, hP_eq, hP_C⟩ := hqP_D_ex
    let UXBD : (Spec (CommRingCat.of BD)).Opens := toWBD ⁻¹ᵁ UX
    let ιBD : UXBD.toScheme ⟶ XSch :=
      IsOpenImmersion.lift UX.ι (UXBD.ι ≫ toWBD)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨q, hq⟩, rfl⟩; exact hq)
    have hιBD : ιBD ≫ UX.ι = UXBD.ι ≫ toWBD := IsOpenImmersion.lift_fac _ _ _
    let OBD : Set (PrimeSpectrum BD) :=
      UXBD.ι.base '' (((ιBD ≫ f) ⁻¹ᵁ U_P : UXBD.toScheme.Opens) : Set UXBD.toScheme)
    have hOBD_open : IsOpen OBD := UXBD.ι.isOpenEmbedding.isOpenMap _ ((ιBD ≫ f) ⁻¹ᵁ U_P).isOpen
    have hP_UX : P ∈ (UXBD : Set (Spec (CommRingCat.of BD))) := by
      change toWBD.base P ∈ (UX : Set WSch); rw [hP_eq]; exact xP.2
    have hP_OBD : P ∈ OBD := by
      refine ⟨⟨P, hP_UX⟩, ?_, rfl⟩
      have hιx : ιBD.base ⟨P, hP_UX⟩ = xP := by
        apply UX.ι.isOpenEmbedding.injective
        change (ιBD ≫ UX.ι).base ⟨P, hP_UX⟩ = UX.ι.base xP
        rw [hιBD]; exact hP_eq
      change f.base (ιBD.base ⟨P, hP_UX⟩) ∈ (U_P : Set Z)
      rw [hιx]; exact hxPU
    obtain ⟨_, ⟨g, rfl⟩, hPg, hg_sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hOBD_open P hP_OBD
    have hg_ne : MvPolynomial.map ψ g ≠ 0 := by
      intro h0
      apply hPg
      have hcoeff : ∀ m : Fin 2 →₀ ℕ, ϖ ∣ g.coeff m := by
        intro m
        rw [← hker_ψ]
        have := congr_arg (MvPolynomial.coeff m) h0
        rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      rw [g.as_sum]
      apply P.asIdeal.sum_mem
      intro m _
      obtain ⟨c, hc⟩ := hcoeff m
      rw [hc, MvPolynomial.monomial_eq, map_mul]
      exact P.asIdeal.mul_mem_right _
        (P.asIdeal.mul_mem_right _ ((hP_C ϖ).mpr ((hker_ψ ϖ).mpr dvd_rfl)))
    have hD_wxy : ∀ q : PrimeSpectrum BD,
        (MvPolynomial.X 0 * MvPolynomial.C ϖ ∉ q.asIdeal ∨
         MvPolynomial.X 1 * MvPolynomial.C ϖ ∉ q.asIdeal) →
        ∃ x : XSch, UX.ι.base x = toWBD.base q ∧ f.base x ∈ (U_P : Set Z) := by
      intro q hq
      have hϖq : MvPolynomial.C ϖ ∉ q.asIdeal := by
        rcases hq with h0 | h1
        · exact fun hm => h0 (q.asIdeal.mul_mem_left _ hm)
        · exact fun hm => h1 (q.asIdeal.mul_mem_left _ hm)
      have hqUX : toWBD.base q ∈ (UX : Set WSch) := by
        right
        change θBD wA ∉ q.asIdeal
        have : θBD wA = MvPolynomial.C ϖ := by
          dsimp only [θBD, wA, θD, ϖ]; rw [MvPolynomial.map_C, RingHom.comp_apply, mod2_w0]
        rwa [this]
      refine ⟨⟨toWBD.base q, hqUX⟩, rfl, ?_⟩
      apply hDw_sub
      change θBD (MvPolynomial.C (w0 * a_q0)) ∉ q.asIdeal
      dsimp only [θBD]; rw [MvPolynomial.map_C, map_mul, map_mul]
      have hw_eq : θD w0 = ϖ := by dsimp only [θD, ϖ]; rw [RingHom.comp_apply, mod2_w0]
      have ha_eq : θD a_q0 = algebraMap F2w D q0 := by
        dsimp only [θD]; rw [RingHom.comp_apply, ha_mod2]
      rw [hw_eq, ha_eq]
      intro hm
      rcases q.isPrime.mem_or_mem hm with hw | ha
      · exact hϖq hw
      · exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
          ((IsLocalization.Away.algebraMap_isUnit q0).map MvPolynomial.C))
    have hD_g : ∀ q : PrimeSpectrum BD, g ∉ q.asIdeal →
        ∃ x : XSch, UX.ι.base x = toWBD.base q ∧ f.base x ∈ (U_P : Set Z) := by
      intro q hqg
      rcases hg_sub hqg with ⟨⟨q', hq'UX⟩, hq'U, rfl⟩
      exact ⟨ιBD.base ⟨q', hq'UX⟩, by
        change (ιBD ≫ UX.ι).base ⟨q', hq'UX⟩ = _; rw [hιBD]; rfl, hq'U⟩
    have hxη0_D : UX.ι.base xη0 =
        toWBD.base (PrimeSpectrum.comap (MvPolynomial.map ψ) ⟨⊥, Ideal.isPrime_bot⟩) := by
      rw [hxη0_ι]
      apply PrimeSpectrum.ext; ext a
      change MvPolynomial.map ψ0 (θF2 a) = 0 ↔ MvPolynomial.map ψ (θBD a) = 0
      have hhom : (MvPolynomial.map ψ).comp θBD = (MvPolynomial.map ψ0).comp θF2 := by
        apply MvPolynomial.ringHom_ext
        · intro a0
          simp only [RingHom.comp_apply, θBD, θD, θF2, MvPolynomial.map_C]
          congr 1; dsimp only [ψ]; exact IsLocalization.Away.lift_eq _ _ _
        · intro j; fin_cases j <;> simp [θBD, θF2]
      rw [show MvPolynomial.map ψ (θBD a) = MvPolynomial.map ψ0 (θF2 a) from
        congr_fun (congr_arg DFunLike.coe hhom) a]
    exact lemmaB_hartogs ϖ hϖ_ne ψ hker_ψ θD hf_inv U_P hU_P g hg_ne hD_wxy hD_g P hPg hP_C
      xP xη0 hP_eq.symm hxη0_D
  obtain ⟨_, ⟨U_Z, hU_Z, rfl⟩, hxη0U, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base xη0)) isOpen_univ
  have h2_η0 : (2 : A) ∈ (UX.ι.base xη0).asIdeal := by
    rw [hxη0_ι]
    change MvPolynomial.map ψ0 (θF2 (2 : A)) = 0
    rw [map_ofNat, map_ofNat]
    have hz2 : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat MvPolynomial.C 2, hz2, map_zero]
  obtain ⟨q0, a_q0, _, ha_ev, _, hDw_sub⟩ := hfind_q0 U_Z xη0 h2_η0 hxη0U
  obtain ⟨N, hN_odd, hN_sub⟩ := lemmaC_nakayama hf_inv U_Z 2 Nat.prime_two (fun qZ h2Z hxyZ => by
    obtain ⟨xP, hxP, hfP⟩ := hconst_p0 qZ h2Z hxyZ
    exact ⟨xP, hxP, hfP ▸ hxη0U⟩)
  let h : A0 := (N : A0) * a_q0
  refine ⟨h, ?_, U_Z, hU_Z, ?_⟩
  · change ((ev0 ((N : A0) * a_q0) : ZMod 2)) ≠ 0
    rw [map_mul, ha_ev, mul_one, show ev0 (N : A0) = (N : ℤ) from by
      change ev0 (Nat.castRingHom A0 N) = N; exact map_natCast ev0 N]
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hN_odd
  · intro x hx
    change f.base x ∈ (U_Z : Set Z)
    have hxN : (N : A0) ∉ (piX.base x).asIdeal :=
      fun hN => hx ((piX.base x).asIdeal.mul_mem_right a_q0 hN)
    have hxa : a_q0 ∉ (piX.base x).asIdeal :=
      fun ha => hx ((piX.base x).asIdeal.mul_mem_left (N : A0) ha)
    by_cases hxw : w0 ∈ (piX.base x).asIdeal
    · have hkerZ : ∀ r : A, θZ r = 0 → r ∈ (UX.ι.base x).asIdeal := by
        intro r hr
        have hcoeff : ∀ m : Fin 2 →₀ ℕ, w0 ∣ r.coeff m := by
          intro m
          rw [← ker_ev0_eq_dvd_w0]
          have := congr_arg (MvPolynomial.coeff m) hr
          dsimp only [θZ] at this
          rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
        rw [r.as_sum]
        apply (UX.ι.base x).asIdeal.sum_mem
        intro m _
        obtain ⟨c, hc⟩ := hcoeff m
        rw [hc, MvPolynomial.monomial_eq, map_mul]
        exact (UX.ι.base x).asIdeal.mul_mem_right _
          ((UX.ι.base x).asIdeal.mul_mem_right _ hxw)
      obtain ⟨qZ, hqZ⟩ := primeSpectrum_comap_surj_of_ker_le θZ
        (MvPolynomial.map_surjective ev0 ev0_surjective) (UX.ι.base x) hkerZ
      have hNqZ : (N : AZ) ∉ qZ.asIdeal := by
        intro hmem; apply hxN
        change MvPolynomial.C (N : A0) ∈ (UX.ι.base x).asIdeal
        rw [← hqZ]; change θZ (MvPolynomial.C (N : A0)) ∈ qZ.asIdeal
        simpa [θZ] using hmem
      have hxyZ : MvPolynomial.X 0 ∉ qZ.asIdeal ∨ MvPolynomial.X 1 ∉ qZ.asIdeal := by
        rcases x.2 with (hx0 | hy0) | hw0
        · left; intro hm; apply hx0
          change xA ∈ (UX.ι.base x).asIdeal
          rw [← hqZ]; change θZ xA ∈ qZ.asIdeal; simpa [θZ, xA] using hm
        · right; intro hm; apply hy0
          change yA ∈ (UX.ι.base x).asIdeal
          rw [← hqZ]; change θZ yA ∈ qZ.asIdeal; simpa [θZ, yA] using hm
        · exact absurd hxw hw0
      obtain ⟨x', hx', hx'U⟩ := hN_sub qZ hNqZ hxyZ
      have hxx' : x' = x := UX.ι.isOpenEmbedding.injective (hx'.trans hqZ)
      exact hxx' ▸ hx'U
    · apply hDw_sub
      exact fun hm => (piX.base x).isPrime.mem_or_mem hm |>.elim hxw hxa

private lemma case3_open_at_odd_prime {Z : Scheme.{0}} {f : XSch ⟶ Z}
    (hf_inv : actX.act ≫ f = pullback.snd (gmStruct ZCat) pX ≫ f)
    (y : YSch) (hyw : w0 ∈ y.asIdeal) (hy2 : (2 : A0) ∉ y.asIdeal) :
    ∃ h : A0, y ∈ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ∧
      ∃ U_Z : Z.Opens, IsAffineOpen U_Z ∧
        piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ≤ f ⁻¹ᵁ U_Z := by
  obtain ⟨h0, hp0h0, U0, hU0, hsub0⟩ := case2_open_at_p0 hf_inv
  let ηZ_Y : YSch := PrimeSpectrum.comap ev0 ⟨⊥, Ideal.isPrime_bot⟩
  have hηZ_in_h0 : ηZ_Y ∈ (PrimeSpectrum.basicOpen (h0 : A0Cat) : YSch.Opens) := by
    intro hmem
    apply hp0h0
    change (ev0 h0 : ZMod 2) = 0
    have : ev0 h0 = 0 := hmem
    rw [this, Int.cast_zero]
  by_cases hy_gen : ∀ n : ℤ, (n : A0) ∈ y.asIdeal → n = 0
  · have hy_eq : y = ηZ_Y := by
      apply PrimeSpectrum.ext; ext a
      constructor
      · intro ha
        change ev0 a = 0
        apply hy_gen (ev0 a)
        have hdiff : a - (ev0 a : A0) ∈ y.asIdeal := by
          obtain ⟨b, hb⟩ := (ker_ev0_eq_dvd_w0 (a - (ev0 a : A0))).mp (by
            rw [map_sub, show ev0 (ev0 a : A0) = ev0 a from by
              change ev0 (Int.castRingHom A0 (ev0 a)) = ev0 a; exact map_intCast ev0 _, sub_self])
          rw [hb]; exact y.asIdeal.mul_mem_right b hyw
        have : (ev0 a : A0) = a - (a - (ev0 a : A0)) := by ring
        rw [this]; exact y.asIdeal.sub_mem ha hdiff
      · intro ha
        obtain ⟨b, hb⟩ := (ker_ev0_eq_dvd_w0 a).mp ha
        rw [hb]; exact y.asIdeal.mul_mem_right b hyw
    exact ⟨h0, hy_eq ▸ hηZ_in_h0, U0, hU0, hsub0⟩
  · push Not at hy_gen
    obtain ⟨n0, hn0_mem, hn0_ne⟩ := hy_gen
    let I_Z : Ideal ℤ := Ideal.comap (Int.castRingHom A0) y.asIdeal
    have : I_Z.IsPrime := y.isPrime.comap (Int.castRingHom A0)
    have hIZ_ne : I_Z ≠ ⊥ := fun hbot => hn0_ne (by
      have : n0 ∈ I_Z := hn0_mem
      rwa [hbot, Ideal.mem_bot] at this)
    let gZ : ℤ := Submodule.IsPrincipal.generator I_Z
    have hIZ_eq : I_Z = Ideal.span {gZ} := (Submodule.IsPrincipal.span_singleton_generator I_Z).symm
    have hgZ_ne : gZ ≠ 0 := fun h0 => hIZ_ne (by rw [hIZ_eq, h0, Ideal.span_singleton_zero])
    have hgZ_prime : Prime gZ :=
      (Ideal.span_singleton_prime hgZ_ne).mp (hIZ_eq ▸ inferInstance)
    let p : ℕ := gZ.natAbs
    have hp : Nat.Prime p := Int.prime_iff_natAbs_prime.mp hgZ_prime
    have hp_ne_two : p ≠ 2 := by
      intro h2
      apply hy2
      have hmem : (p : ℤ) ∈ I_Z := by
        rw [hIZ_eq, Ideal.mem_span_singleton]
        exact Int.dvd_natAbs.mpr dvd_rfl
      rw [h2] at hmem
      exact hmem
    have hy_iff : ∀ a : A0, a ∈ y.asIdeal ↔ (p : ℤ) ∣ ev0 a := by
      intro a
      have hdiff : a - (ev0 a : A0) ∈ y.asIdeal := by
        obtain ⟨b, hb⟩ := (ker_ev0_eq_dvd_w0 (a - (ev0 a : A0))).mp (by
          rw [map_sub, show ev0 (ev0 a : A0) = ev0 a from by
            change ev0 (Int.castRingHom A0 (ev0 a)) = ev0 a; exact map_intCast ev0 _, sub_self])
        rw [hb]; exact y.asIdeal.mul_mem_right b hyw
      have ha_ev : a ∈ y.asIdeal ↔ (ev0 a : A0) ∈ y.asIdeal := by
        constructor
        · intro ha
          have : (ev0 a : A0) = a - (a - (ev0 a : A0)) := by ring
          rw [this]; exact y.asIdeal.sub_mem ha hdiff
        · intro hev
          have : a = (a - (ev0 a : A0)) + (ev0 a : A0) := by ring
          rw [this]; exact y.asIdeal.add_mem hdiff hev
      rw [ha_ev]
      change ev0 a ∈ I_Z ↔ (p : ℤ) ∣ ev0 a
      rw [hIZ_eq, Ideal.mem_span_singleton]
      exact Int.natAbs_dvd.symm
    have hf_const_Q : ∀ x : XSch, piX.base x = ηZ_Y →
        f.base x = f.base (secX.base ηZ_Y) := by
      intro x hx
      have heq := lemmaA_eq_on_basicOpen hf_inv h0 U0 hU0 hsub0
      have hx_in : x ∈
          (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h0 : A0Cat) : YSch.Opens) : XSch.Opens) := by
        change piX.base x ∈ (PrimeSpectrum.basicOpen (h0 : A0Cat) : YSch.Opens)
        rw [hx]; exact hηZ_in_h0
      have hpt := congr_arg (fun t => t.base ⟨x, hx_in⟩) heq
      change f.base (secX.base (piX.base x)) = f.base x at hpt
      rw [hx] at hpt; exact hpt.symm
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    let ψp0 : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    let ηp_AZ : PrimeSpectrum AZ :=
      PrimeSpectrum.comap (MvPolynomial.map ψp0) ⟨⊥, Ideal.isPrime_bot⟩
    have hηp_UX : (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base ηp_AZ ∈
        (UX : Set WSch) := by
      left; left
      change MvPolynomial.map ψp0 (θZ xA) ≠ 0
      dsimp only [θZ, xA]
      rw [MvPolynomial.map_X, MvPolynomial.map_X]
      exact MvPolynomial.X_ne_zero 0
    let xηp : XSch :=
      ⟨(Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base ηp_AZ, hηp_UX⟩
    have hxηp_ι : UX.ι.base xηp =
        (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base ηp_AZ := rfl
    have hconst_p : ∀ qZ : PrimeSpectrum AZ, (p : AZ) ∈ qZ.asIdeal →
        (MvPolynomial.X 0 ∉ qZ.asIdeal ∨ MvPolynomial.X 1 ∉ qZ.asIdeal) →
        ∃ xP : XSch,
          UX.ι.base xP = (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base qZ ∧
          f.base xP = f.base xηp := by
      intro qZ hpZ hxyZ
      have hUX_qZ : (Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base qZ ∈
          (UX : Set WSch) := by
        rcases hxyZ with hx0 | hx1
        · left; left; change θZ xA ∉ qZ.asIdeal; simpa [θZ, xA] using hx0
        · left; right; change θZ yA ∉ qZ.asIdeal; simpa [θZ, yA] using hx1
      let xP : XSch := ⟨(Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)).base qZ, hUX_qZ⟩
      refine ⟨xP, rfl, ?_⟩
      obtain ⟨_, ⟨U_P, hU_P, rfl⟩, hxPU, -⟩ :=
        Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base xP)) isOpen_univ
      let toWZ : Spec AZCat ⟶ WSch := Spec.map (CommRingCat.ofHom (R := ACat) (S := AZCat) θZ)
      let UXZ : (Spec AZCat).Opens := toWZ ⁻¹ᵁ UX
      let ιZ : UXZ.toScheme ⟶ XSch :=
        IsOpenImmersion.lift UX.ι (UXZ.ι ≫ toWZ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨q, hq⟩, rfl⟩; exact hq)
      have hιZ : ιZ ≫ UX.ι = UXZ.ι ≫ toWZ := IsOpenImmersion.lift_fac _ _ _
      let OZ : Set (PrimeSpectrum AZ) :=
        UXZ.ι.base '' (((ιZ ≫ f) ⁻¹ᵁ U_P : UXZ.toScheme.Opens) : Set UXZ.toScheme)
      have hOZ_open : IsOpen OZ := UXZ.ι.isOpenEmbedding.isOpenMap _ ((ιZ ≫ f) ⁻¹ᵁ U_P).isOpen
      have hqZ_UX : qZ ∈ (UXZ : Set (Spec AZCat)) := hUX_qZ
      have hqZ_OZ : qZ ∈ OZ := by
        refine ⟨⟨qZ, hqZ_UX⟩, ?_, rfl⟩
        have hιx : ιZ.base ⟨qZ, hqZ_UX⟩ = xP := by
          apply UX.ι.isOpenEmbedding.injective
          change (ιZ ≫ UX.ι).base ⟨qZ, hqZ_UX⟩ = UX.ι.base xP
          rw [hιZ]; rfl
        change f.base (ιZ.base ⟨qZ, hqZ_UX⟩) ∈ (U_P : Set Z)
        rw [hιx]; exact hxPU
      have hbot_OZ : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum AZ) ∈ OZ := by
        obtain ⟨_, ⟨r, rfl⟩, hrP, hrsub⟩ :=
          PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hOZ_open qZ hqZ_OZ
        exact hrsub (fun h0 => hrP (by rw [Ideal.mem_bot.mp h0]; exact qZ.asIdeal.zero_mem))
      have hsec_ηZ_U : f.base (secX.base ηZ_Y) ∈ (U_P : Set Z) := by
        rcases hbot_OZ with ⟨⟨botq, hbotUX⟩, hbotU, hboteq⟩
        have hpi_bot : piX.base (ιZ.base ⟨botq, hbotUX⟩) = ηZ_Y := by
          apply PrimeSpectrum.ext; ext a
          change MvPolynomial.C a ∈ ((ιZ ≫ UX.ι).base ⟨botq, hbotUX⟩).asIdeal ↔ ev0 a = 0
          rw [hιZ]
          change θZ (MvPolynomial.C a) ∈ botq.asIdeal ↔ ev0 a = 0
          have hb : botq = ⟨⊥, Ideal.isPrime_bot⟩ := hboteq
          rw [hb]
          dsimp only [θZ]; rw [MvPolynomial.map_C]
          change MvPolynomial.C (ev0 a) = (0 : AZ) ↔ ev0 a = 0
          exact ⟨fun h0 => by
              have := congr_arg (MvPolynomial.coeff 0) h0
              rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.coeff_zero] at this
              exact this,
            fun h0 => by rw [h0, map_zero]⟩
        rw [← hf_const_Q _ hpi_bot]; exact hbotU
      have hQ_sub : ∀ qQ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ),
          (MvPolynomial.X 0 ∉ qQ.asIdeal ∨ MvPolynomial.X 1 ∉ qQ.asIdeal) →
          PrimeSpectrum.comap (MvPolynomial.map (algebraMap ℤ ℚ)) qQ ∈ OZ := by
        intro qQ hxyQ
        let q1 := PrimeSpectrum.comap (MvPolynomial.map (algebraMap ℤ ℚ)) qQ
        have hq1_UX : toWZ.base q1 ∈ (UX : Set WSch) := by
          rcases hxyQ with hx0 | hx1
          · left; left; change MvPolynomial.map (algebraMap ℤ ℚ) (θZ xA) ∉ qQ.asIdeal
            simpa [θZ, xA] using hx0
          · left; right; change MvPolynomial.map (algebraMap ℤ ℚ) (θZ yA) ∉ qQ.asIdeal
            simpa [θZ, yA] using hx1
        let x1 : XSch := ⟨toWZ.base q1, hq1_UX⟩
        have hpi1 : piX.base x1 = ηZ_Y := by
          apply PrimeSpectrum.ext; ext a
          change MvPolynomial.map (algebraMap ℤ ℚ) (θZ (MvPolynomial.C a)) ∈ qQ.asIdeal ↔ ev0 a = 0
          rw [show MvPolynomial.map (algebraMap ℤ ℚ) (θZ (MvPolynomial.C a)) =
              MvPolynomial.C ((ev0 a : ℚ)) from by simp [θZ]]
          constructor
          · intro hm
            by_contra hne
            have hqne : (ev0 a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne
            exact qQ.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm
              ((IsUnit.mk0 _ hqne).map MvPolynomial.C))
          · intro h0; rw [h0, Int.cast_zero, map_zero]; exact qQ.asIdeal.zero_mem
        refine ⟨⟨q1, hq1_UX⟩, ?_, rfl⟩
        have hιx : ιZ.base ⟨q1, hq1_UX⟩ = x1 := by
          apply UX.ι.isOpenEmbedding.injective
          change (ιZ ≫ UX.ι).base ⟨q1, hq1_UX⟩ = UX.ι.base x1
          rw [hιZ]; rfl
        change f.base (ιZ.base ⟨q1, hq1_UX⟩) ∈ (U_P : Set Z)
        rw [hιx, hf_const_Q x1 hpi1]; exact hsec_ηZ_U
      obtain ⟨I_P, hIP_eq⟩ :=
        (PrimeSpectrum.isClosed_iff_zeroLocus_ideal OZᶜ).mp hOZ_open.isClosed_compl
      have hmem_IP : ∀ q : PrimeSpectrum AZ, I_P ≤ q.asIdeal ↔ q ∉ OZ := by
        intro q
        have : q ∈ OZᶜ ↔ q ∈ PrimeSpectrum.zeroLocus (I_P : Set AZ) := by rw [hIP_eq]
        simpa [PrimeSpectrum.mem_zeroLocus] using this.symm
      have hX_radQ : ∀ i : Fin 2,
          (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ∈
            (Ideal.map (MvPolynomial.map (algebraMap ℤ ℚ)) I_P).radical := by
        intro i
        rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
        rintro (JQ : Ideal (MvPolynomial (Fin 2) ℚ)) ⟨hmap, hJQprime⟩
        by_contra hXi
        have hmem := hQ_sub ⟨JQ, hJQprime⟩ (by fin_cases i <;> [exact Or.inl hXi; exact Or.inr hXi])
        have hIP_le : I_P ≤ Ideal.comap (MvPolynomial.map (algebraMap ℤ ℚ)) JQ :=
          Ideal.map_le_iff_le_comap.mp hmap
        exact ((hmem_IP _).mp hIP_le) hmem
      obtain ⟨k0, hk0⟩ := hX_radQ 0
      obtain ⟨k1, hk1⟩ := hX_radQ 1
      obtain ⟨M0, hM0_ne, hM0_mem⟩ :=
        exists_int_mul_mem_of_mem_map_rat I_P ((MvPolynomial.X 0) ^ k0)
        (by simpa using hk0)
      obtain ⟨M1, hM1_ne, hM1_mem⟩ :=
        exists_int_mul_mem_of_mem_map_rat I_P ((MvPolynomial.X 1) ^ k1)
        (by simpa using hk1)
      let Mprod : ℕ := (M0 * M1).natAbs
      have hMprod_ne : Mprod ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hM0_ne hM1_ne)
      obtain ⟨e, M, hM_eq, hp_ndiv_M, hM_ne⟩ := factor_prime_nat p hp Mprod Mprod hMprod_ne le_rfl
      have h2M_ne : (2 * M : ℤ) ≠ 0 := by positivity
      let D := Localization.Away (2 * M : ℤ)
      have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D (by
        intro z hz; rcases (Submonoid.mem_powers_iff z (2 * M : ℤ)).mp hz with ⟨t, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t h2M_ne))
      let ϖ : D := algebraMap ℤ D (p : ℤ)
      have hϖ_ne : ϖ ≠ 0 := by
        intro h0
        have hinj := IsLocalization.injective D (by
          intro z hz; rcases (Submonoid.mem_powers_iff z (2 * M : ℤ)).mp hz with ⟨t, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero t h2M_ne))
        exact (Int.natCast_ne_zero.mpr hp.ne_zero) (hinj (by rw [map_zero]; exact h0))
      have hp_ndiv_2M : ¬ (p ∣ 2 * M) := by
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with h2 | hM'
        · exact hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact hp_ndiv_M hM'
      have h2M_unit : IsUnit (ψp0 (2 * M : ℤ)) := by
        have hne : (ψp0 (2 * M : ℤ)) ≠ 0 := by
          simp only [ψp0, map_mul, map_ofNat, map_natCast,
            show (2 : ZMod p) * (M : ZMod p) = ((2 * M : ℕ) : ZMod p) by push_cast; rfl,
            ne_eq, ZMod.natCast_eq_zero_iff]
          exact hp_ndiv_2M
        exact IsUnit.mk0 _ hne
      let ψ : D →+* ZMod p := IsLocalization.Away.lift (2 * M : ℤ) (g := ψp0) h2M_unit
      have hker_ψ : ∀ d : D, ψ d = 0 ↔ ϖ ∣ d := by
        intro d
        constructor
        · intro hd
          obtain ⟨t, r, hr⟩ := IsLocalization.Away.surj (2 * M : ℤ) d
          have hψr : ψp0 r = 0 := by
            have := congr_arg ψ hr
            rw [map_mul, map_pow, hd, zero_mul] at this
            dsimp [ψ] at this; rw [IsLocalization.Away.lift_eq] at this
            exact this.symm
          have hdvd : (p : ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hψr
          rcases hdvd with ⟨r1, rfl⟩
          refine ⟨algebraMap ℤ D r1 * (IsLocalization.Away.invSelf (2 * M : ℤ)) ^ t, ?_⟩
          have hu : IsUnit ((algebraMap ℤ D (2 * M : ℤ)) ^ t) :=
            (IsLocalization.Away.algebraMap_isUnit (2 * M : ℤ)).pow t
          apply hu.mul_right_cancel
          rw [hr, map_mul]
          calc algebraMap ℤ D (p : ℤ) * algebraMap ℤ D r1
              = ϖ * algebraMap ℤ D r1 * 1 := by rw [mul_one]
            _ = ϖ * algebraMap ℤ D r1 * ((IsLocalization.Away.invSelf (2 * M : ℤ)) ^ t *
                  (algebraMap ℤ D (2 * M : ℤ)) ^ t) := by
                rw [← mul_pow, mul_comm (IsLocalization.Away.invSelf (2 * M : ℤ)),
                  IsLocalization.Away.mul_invSelf (S := D) (2 * M : ℤ), one_pow]
            _ = ϖ * (algebraMap ℤ D r1 * (IsLocalization.Away.invSelf (2 * M : ℤ)) ^ t) *
                  (algebraMap ℤ D (2 * M : ℤ)) ^ t := by ring
        · rintro ⟨c, rfl⟩
          rw [map_mul]
          have hψϖ : ψ ϖ = 0 := by dsimp [ψ, ϖ, ψp0]; rw [IsLocalization.Away.lift_eq]; simp
          rw [hψϖ, zero_mul]
      let θD : A0 →+* D := (algebraMap ℤ D).comp ev0
      let BD := MvPolynomial (Fin 2) D
      let θBD : A →+* BD := MvPolynomial.map θD
      let toWBD : Spec (CommRingCat.of BD) ⟶ WSch :=
        Spec.map (CommRingCat.ofHom (R := ACat) (S := CommRingCat.of BD) θBD)
      have hqP_D_ex : ∃ P : PrimeSpectrum BD, toWBD.base P = UX.ι.base xP ∧
          ∀ d : D, MvPolynomial.C d ∈ P.asIdeal ↔ ψ d = 0 := by
        let mapZp : AZ →+* MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.map ψp0
        have hkerZp : ∀ r : AZ, mapZp r = 0 → r ∈ qZ.asIdeal := by
          intro r hr
          rw [r.as_sum]
          apply qZ.asIdeal.sum_mem
          intro m _
          have hm := congr_arg (MvPolynomial.coeff m) hr
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hm
          rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (r.coeff m) p).mp hm with ⟨c, hc⟩
          rw [hc, MvPolynomial.monomial_eq, map_mul, map_natCast]
          exact qZ.asIdeal.mul_mem_right _ (qZ.asIdeal.mul_mem_right _ hpZ)
        obtain ⟨qZp, hqZp⟩ := primeSpectrum_comap_surj_of_ker_le mapZp
          (MvPolynomial.map_surjective _ (ZMod.intCast_surjective)) qZ hkerZp
        let P : PrimeSpectrum BD := PrimeSpectrum.comap (MvPolynomial.map ψ) qZp
        refine ⟨P, ?_, ?_⟩
        · apply PrimeSpectrum.ext; ext a
          change MvPolynomial.map ψ (θBD a) ∈ qZp.asIdeal ↔ θZ a ∈ qZ.asIdeal
          rw [← hqZp]
          change MvPolynomial.map ψ (θBD a) ∈ qZp.asIdeal ↔ mapZp (θZ a) ∈ qZp.asIdeal
          have hhom : (MvPolynomial.map ψ).comp θBD = mapZp.comp θZ := by
            apply MvPolynomial.ringHom_ext
            · intro a0
              simp only [RingHom.comp_apply, θBD, θD, θZ, mapZp, MvPolynomial.map_C]
              congr 1; dsimp only [ψ]; exact IsLocalization.Away.lift_eq _ _ _
            · intro j; fin_cases j <;> simp [θBD, θZ, mapZp]
          rw [show MvPolynomial.map ψ (θBD a) = mapZp (θZ a) from
            congr_fun (congr_arg DFunLike.coe hhom) a]
        · intro d
          change MvPolynomial.map ψ (MvPolynomial.C d) ∈ qZp.asIdeal ↔ ψ d = 0
          rw [MvPolynomial.map_C]
          constructor
          · intro hmem
            by_contra hne
            exact qZp.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
              ((IsUnit.mk0 (ψ d) hne).map MvPolynomial.C))
          · intro h0; rw [h0, map_zero]; exact qZp.asIdeal.zero_mem
      obtain ⟨P, hP_eq, hP_C⟩ := hqP_D_ex
      let UXBD : (Spec (CommRingCat.of BD)).Opens := toWBD ⁻¹ᵁ UX
      let ιBD : UXBD.toScheme ⟶ XSch :=
        IsOpenImmersion.lift UX.ι (UXBD.ι ≫ toWBD)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨q, hq⟩, rfl⟩; exact hq)
      have hιBD : ιBD ≫ UX.ι = UXBD.ι ≫ toWBD := IsOpenImmersion.lift_fac _ _ _
      let OBD : Set (PrimeSpectrum BD) :=
        UXBD.ι.base '' (((ιBD ≫ f) ⁻¹ᵁ U_P : UXBD.toScheme.Opens) : Set UXBD.toScheme)
      have hOBD_open : IsOpen OBD := UXBD.ι.isOpenEmbedding.isOpenMap _ ((ιBD ≫ f) ⁻¹ᵁ U_P).isOpen
      have hP_UX : P ∈ (UXBD : Set (Spec (CommRingCat.of BD))) := by
        change toWBD.base P ∈ (UX : Set WSch); rw [hP_eq]; exact xP.2
      have hP_OBD : P ∈ OBD := by
        refine ⟨⟨P, hP_UX⟩, ?_, rfl⟩
        have hιx : ιBD.base ⟨P, hP_UX⟩ = xP := by
          apply UX.ι.isOpenEmbedding.injective
          change (ιBD ≫ UX.ι).base ⟨P, hP_UX⟩ = UX.ι.base xP
          rw [hιBD]; exact hP_eq
        change f.base (ιBD.base ⟨P, hP_UX⟩) ∈ (U_P : Set Z)
        rw [hιx]; exact hxPU
      obtain ⟨_, ⟨g, rfl⟩, hPg, hg_sub⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hOBD_open P hP_OBD
      have hg_ne : MvPolynomial.map ψ g ≠ 0 := by
        intro h0
        apply hPg
        have hcoeff : ∀ m : Fin 2 →₀ ℕ, ϖ ∣ g.coeff m := by
          intro m
          rw [← hker_ψ]
          have := congr_arg (MvPolynomial.coeff m) h0
          rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
        rw [g.as_sum]
        apply P.asIdeal.sum_mem
        intro m _
        obtain ⟨c, hc⟩ := hcoeff m
        rw [hc, MvPolynomial.monomial_eq, map_mul]
        exact P.asIdeal.mul_mem_right _
          (P.asIdeal.mul_mem_right _ ((hP_C ϖ).mpr ((hker_ψ ϖ).mpr dvd_rfl)))
      have hD_wxy : ∀ q : PrimeSpectrum BD,
          (MvPolynomial.X 0 * MvPolynomial.C ϖ ∉ q.asIdeal ∨
           MvPolynomial.X 1 * MvPolynomial.C ϖ ∉ q.asIdeal) →
          ∃ x : XSch, UX.ι.base x = toWBD.base q ∧ f.base x ∈ (U_P : Set Z) := by
        intro q hq
        let q1 : PrimeSpectrum AZ := PrimeSpectrum.comap (MvPolynomial.map (algebraMap ℤ D)) q
        have hq1_OZ : q1 ∈ OZ := by
          by_contra hnot
          have hIP : I_P ≤ q1.asIdeal := (hmem_IP q1).mpr hnot
          have hMprod_mem : ∀ (i : Fin 2) (ki : ℕ),
              (Mprod : AZ) * (MvPolynomial.X i) ^ ki ∈ I_P →
              (MvPolynomial.X i * MvPolynomial.C ϖ) ∉ q.asIdeal → False := by
            intro i ki hmem hni
            have h1 : MvPolynomial.map (algebraMap ℤ D) ((Mprod : AZ) * (MvPolynomial.X i) ^ ki) ∈
                q.asIdeal := hIP hmem
            rw [map_mul, map_natCast, map_pow, MvPolynomial.map_X, hM_eq, Nat.cast_mul,
              Nat.cast_pow] at h1
            have hMu : IsUnit ((M : BD)) := by
              have h2Mu : IsUnit ((algebraMap ℤ D (2 * M : ℤ) : D)) :=
                IsLocalization.Away.algebraMap_isUnit (2 * M : ℤ)
              have hMuD : IsUnit ((M : D)) := by
                have h1 : IsUnit (algebraMap ℤ D (M : ℤ)) :=
                  isUnit_of_mul_isUnit_right (x := algebraMap ℤ D (2 : ℤ))
                    (by rw [← map_mul]; exact h2Mu)
                simpa [map_natCast] using h1
              simpa only [map_natCast] using hMuD.map (MvPolynomial.C (σ := Fin 2))
            have hpe : ((p : BD) ^ e) * (MvPolynomial.X i) ^ ki ∈ q.asIdeal := by
              have h2 : ((p : BD) ^ e * (MvPolynomial.X i) ^ ki) * (M : BD) ∈ q.asIdeal := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using h1
              exact (q.isPrime.mem_or_mem h2).resolve_right (fun hm =>
                q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hMu))
            rcases q.isPrime.mem_or_mem hpe with hp_mem | hX_mem
            · have hp1 : MvPolynomial.C ϖ ∈ q.asIdeal := by
                have hCp : (MvPolynomial.C ϖ : BD) = (p : BD) := by
                  dsimp only [ϖ]; rw [map_natCast, map_natCast]
                rw [hCp]; exact q.isPrime.mem_of_pow_mem e hp_mem
              exact hni (q.asIdeal.mul_mem_left _ hp1)
            · exact hni (q.asIdeal.mul_mem_right _ (q.isPrime.mem_of_pow_mem ki hX_mem))
          have hMprod_eq : (Mprod : AZ) = (M0 * M1 : ℤ) ∨ (Mprod : AZ) = -(M0 * M1 : ℤ) := by
            rcases Int.natAbs_eq (M0 * M1) with h | h
            · left; rw [← Int.cast_natCast (R := AZ) Mprod]; exact congr_arg Int.cast h.symm
            · right; rw [← Int.cast_natCast (R := AZ) Mprod, h, Int.cast_neg, neg_neg]
          have h0_mem : (Mprod : AZ) * (MvPolynomial.X 0) ^ k0 ∈ I_P := by
            rcases hMprod_eq with h | h
            · rw [h, Int.cast_mul, show (M0 : AZ) * (M1 : AZ) * (MvPolynomial.X 0) ^ k0 =
                (M1 : AZ) * ((M0 : AZ) * (MvPolynomial.X 0) ^ k0) by ring]
              exact I_P.mul_mem_left _ hM0_mem
            · rw [h, Int.cast_mul, show -((M0 : AZ) * (M1 : AZ)) * (MvPolynomial.X 0) ^ k0 =
                -(M1 : AZ) * ((M0 : AZ) * (MvPolynomial.X 0) ^ k0) by ring]
              exact I_P.mul_mem_left _ hM0_mem
          have h1_mem : (Mprod : AZ) * (MvPolynomial.X 1) ^ k1 ∈ I_P := by
            rcases hMprod_eq with h | h
            · rw [h, Int.cast_mul, show (M0 : AZ) * (M1 : AZ) * (MvPolynomial.X 1) ^ k1 =
                (M0 : AZ) * ((M1 : AZ) * (MvPolynomial.X 1) ^ k1) by ring]
              exact I_P.mul_mem_left _ hM1_mem
            · rw [h, Int.cast_mul, show -((M0 : AZ) * (M1 : AZ)) * (MvPolynomial.X 1) ^ k1 =
                -(M0 : AZ) * ((M1 : AZ) * (MvPolynomial.X 1) ^ k1) by ring]
              exact I_P.mul_mem_left _ hM1_mem
          rcases hq with h0 | h1
          · exact hMprod_mem 0 k0 h0_mem h0
          · exact hMprod_mem 1 k1 h1_mem h1
        rcases hq1_OZ with ⟨⟨q1', hq1'UX⟩, hq1'U, hq1'eq⟩
        refine ⟨ιZ.base ⟨q1', hq1'UX⟩, ?_, hq1'U⟩
        change (ιZ ≫ UX.ι).base ⟨q1', hq1'UX⟩ = toWBD.base q
        rw [hιZ]
        change toWZ.base q1' = toWBD.base q
        have hq1' : q1' = q1 := hq1'eq
        rw [hq1']
        apply PrimeSpectrum.ext; ext a
        change MvPolynomial.map (algebraMap ℤ D) (θZ a) ∈ q.asIdeal ↔ θBD a ∈ q.asIdeal
        rw [show MvPolynomial.map (algebraMap ℤ D) (θZ a) = θBD a from by
          dsimp [θZ, θBD, θD]; rw [MvPolynomial.map_map]]
      have hD_g : ∀ q : PrimeSpectrum BD, g ∉ q.asIdeal →
          ∃ x : XSch, UX.ι.base x = toWBD.base q ∧ f.base x ∈ (U_P : Set Z) := by
        intro q hqg
        rcases hg_sub hqg with ⟨⟨q', hq'UX⟩, hq'U, rfl⟩
        exact ⟨ιBD.base ⟨q', hq'UX⟩, by
          change (ιBD ≫ UX.ι).base ⟨q', hq'UX⟩ = _; rw [hιBD]; rfl, hq'U⟩
      have hxηp_D : UX.ι.base xηp =
          toWBD.base (PrimeSpectrum.comap (MvPolynomial.map ψ) ⟨⊥, Ideal.isPrime_bot⟩) := by
        rw [hxηp_ι]
        apply PrimeSpectrum.ext; ext a
        change MvPolynomial.map ψp0 (θZ a) = 0 ↔ MvPolynomial.map ψ (θBD a) = 0
        have hhom : (MvPolynomial.map ψ).comp θBD = (MvPolynomial.map ψp0).comp θZ := by
          apply MvPolynomial.ringHom_ext
          · intro a0
            simp only [RingHom.comp_apply, θBD, θD, θZ, MvPolynomial.map_C]
            congr 1; dsimp only [ψ]; exact IsLocalization.Away.lift_eq _ _ _
          · intro j; fin_cases j <;> simp [θBD, θZ]
        rw [show MvPolynomial.map ψ (θBD a) = MvPolynomial.map ψp0 (θZ a) from
          congr_fun (congr_arg DFunLike.coe hhom) a]
      exact lemmaB_hartogs ϖ hϖ_ne ψ hker_ψ θD hf_inv U_P hU_P g hg_ne hD_wxy hD_g P hPg hP_C
        xP xηp hP_eq.symm hxηp_D
    obtain ⟨_, ⟨U_Z, hU_Z, rfl⟩, hxηpU, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base xηp)) isOpen_univ
    obtain ⟨N, hN_ndiv, hN_sub⟩ := lemmaC_nakayama hf_inv U_Z p hp (fun qZ hpZ hxyZ => by
      obtain ⟨xP, hxP, hfP⟩ := hconst_p qZ hpZ hxyZ
      exact ⟨xP, hxP, hfP ▸ hxηpU⟩)
    let h : A0 := (2 : A0) * (N : A0)
    refine ⟨h, ?_, U_Z, hU_Z, ?_⟩
    · change h ∉ y.asIdeal
      rw [hy_iff]
      have hev : ev0 h = (2 * N : ℕ) := by
        dsimp [h]; rw [map_mul, map_ofNat, show ev0 (N : A0) = (N : ℤ) from by
          change ev0 (Nat.castRingHom A0 N) = N; exact map_natCast ev0 N]
      rw [hev, Int.ofNat_dvd]
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with h2 | hN'
      · exact hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hN_ndiv hN'
    · intro x hx
      change f.base x ∈ (U_Z : Set Z)
      have hx2 : (2 : A0) ∉ (piX.base x).asIdeal :=
        fun h2 => hx ((piX.base x).asIdeal.mul_mem_right (N : A0) h2)
      have hxN : (N : A0) ∉ (piX.base x).asIdeal :=
        fun hN => hx ((piX.base x).asIdeal.mul_mem_left (2 : A0) hN)
      have hxw : w0 ∈ (piX.base x).asIdeal := by
        have h0 : (2 : A0) * w0 ∈ (piX.base x).asIdeal := by
          rw [two_mul_w0]; exact (piX.base x).asIdeal.zero_mem
        exact ((piX.base x).isPrime.mem_or_mem h0).resolve_left hx2
      have hkerZ : ∀ r : A, θZ r = 0 → r ∈ (UX.ι.base x).asIdeal := by
        intro r hr
        have hcoeff : ∀ m : Fin 2 →₀ ℕ, w0 ∣ r.coeff m := by
          intro m
          rw [← ker_ev0_eq_dvd_w0]
          have := congr_arg (MvPolynomial.coeff m) hr
          dsimp only [θZ] at this
          rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
        rw [r.as_sum]
        apply (UX.ι.base x).asIdeal.sum_mem
        intro m _
        obtain ⟨c, hc⟩ := hcoeff m
        rw [hc, MvPolynomial.monomial_eq, map_mul]
        exact (UX.ι.base x).asIdeal.mul_mem_right _
          ((UX.ι.base x).asIdeal.mul_mem_right _ hxw)
      obtain ⟨qZ, hqZ⟩ := primeSpectrum_comap_surj_of_ker_le θZ
        (MvPolynomial.map_surjective ev0 ev0_surjective) (UX.ι.base x) hkerZ
      have hNqZ : (N : AZ) ∉ qZ.asIdeal := by
        intro hmem; apply hxN
        change MvPolynomial.C (N : A0) ∈ (UX.ι.base x).asIdeal
        rw [← hqZ]; change θZ (MvPolynomial.C (N : A0)) ∈ qZ.asIdeal
        simpa [θZ] using hmem
      have hxyZ : MvPolynomial.X 0 ∉ qZ.asIdeal ∨ MvPolynomial.X 1 ∉ qZ.asIdeal := by
        rcases x.2 with (hx0 | hy0) | hw0
        · left; intro hm; apply hx0
          change xA ∈ (UX.ι.base x).asIdeal
          rw [← hqZ]; change θZ xA ∈ qZ.asIdeal; simpa [θZ, xA] using hm
        · right; intro hm; apply hy0
          change yA ∈ (UX.ι.base x).asIdeal
          rw [← hqZ]; change θZ yA ∈ qZ.asIdeal; simpa [θZ, yA] using hm
        · exact absurd hxw hw0
      obtain ⟨x', hx', hx'U⟩ := hN_sub qZ hNqZ hxyZ
      have hxx' : x' = x := UX.ι.isOpenEmbedding.injective (hx'.trans hqZ)
      exact hxx' ▸ hx'U

private lemma isCategoricalQuotient_piX :
    IsCategoricalQuotient ZCat XSch pX actX YSch pY piX where
  over_base := piX_over_base
  invariant := piX_invariant
  universal Z pZ f hf_base hf_inv := by
    refine ⟨secX ≫ f, ⟨?_, ?_⟩, ?_⟩
    · rw [Category.assoc, hf_base, ← piX_over_base, ← Category.assoc,
        secX_comp_piX, Category.id_comp]
    · have hex : ∀ y : YSch, ∃ h : A0, y ∈ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens) ∧
          (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens)).ι ≫ (piX ≫ secX ≫ f) =
          (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h : A0Cat) : YSch.Opens)).ι ≫ f := by
        intro y
        by_cases hyw : w0 ∉ y.asIdeal
        · obtain ⟨h, hyh, U_Z, hU_Z, hsub⟩ := case1_open_on_Dw hf_inv y hyw
          exact ⟨h, hyh, lemmaA_eq_on_basicOpen hf_inv h U_Z hU_Z hsub⟩
        · push Not at hyw
          by_cases hy2 : (2 : A0) ∈ y.asIdeal
          · have hy_eq : y = p0Y := by
              apply PrimeSpectrum.ext; ext a
              have hdiff : a - (ev0 a : A0) ∈ y.asIdeal := by
                obtain ⟨b, hb⟩ := (ker_ev0_eq_dvd_w0 (a - (ev0 a : A0))).mp (by
                  rw [map_sub, show ev0 (ev0 a : A0) = ev0 a from by
                    change ev0 (Int.castRingHom A0 (ev0 a)) = ev0 a; exact map_intCast ev0 _,
                    sub_self])
                rw [hb]; exact y.asIdeal.mul_mem_right b hyw
              have ha_ev : a ∈ y.asIdeal ↔ (ev0 a : A0) ∈ y.asIdeal := by
                constructor
                · intro ha
                  have : (ev0 a : A0) = a - (a - (ev0 a : A0)) := by ring
                  rw [this]; exact y.asIdeal.sub_mem ha hdiff
                · intro hev
                  have : a = (a - (ev0 a : A0)) + (ev0 a : A0) := by ring
                  rw [this]; exact y.asIdeal.add_mem hdiff hev
              rw [ha_ev]
              change (ev0 a : A0) ∈ y.asIdeal ↔ (ev0 a : ZMod 2) = 0
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
              constructor
              · intro hev
                by_contra hndvd
                have hodd : ev0 a % 2 = 1 := by omega
                have h1 : (1 : A0) ∈ y.asIdeal := by
                  have hdeq : (1 : A0) = (ev0 a : A0) - (2 : A0) * ((ev0 a / 2 : ℤ) : A0) := by
                    have hz : (1 : ℤ) = ev0 a - 2 * (ev0 a / 2) := by omega
                    simpa using congr_arg (Int.castRingHom A0) hz
                  rw [hdeq]
                  exact y.asIdeal.sub_mem hev (y.asIdeal.mul_mem_right _ hy2)
                exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
              · rintro ⟨k, hk⟩
                rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
                exact y.asIdeal.mul_mem_right _ hy2
            obtain ⟨h, hp0h, U_Z, hU_Z, hsub⟩ := case2_open_at_p0 hf_inv
            exact ⟨h, hy_eq ▸ hp0h, lemmaA_eq_on_basicOpen hf_inv h U_Z hU_Z hsub⟩
          · obtain ⟨h, hyh, U_Z, hU_Z, hsub⟩ := case3_open_at_odd_prime hf_inv y hyw hy2
            exact ⟨h, hyh, lemmaA_eq_on_basicOpen hf_inv h U_Z hU_Z hsub⟩
      choose h_of hy_mem heq_of using hex
      let covX : XSch.OpenCover :=
        { I₀ := YSch
          X := fun y => (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h_of y : A0Cat) : YSch.Opens)).toScheme
          f := fun y => (piX ⁻¹ᵁ (PrimeSpectrum.basicOpen (h_of y : A0Cat) : YSch.Opens)).ι
          mem₀ := by
            rw [Scheme.presieve₀_mem_precoverage_iff]
            refine ⟨fun x => ⟨piX.base x, ⟨x, hy_mem (piX.base x)⟩, rfl⟩, inferInstance⟩ }
      apply covX.hom_ext
      intro y
      exact heq_of y
    · rintro g' ⟨_, hpi⟩
      calc g' = 𝟙 YSch ≫ g' := (Category.id_comp g').symm
        _ = (secX ≫ piX) ≫ g' := by rw [secX_comp_piX]
        _ = secX ≫ (piX ≫ g') := Category.assoc _ _ _
        _ = secX ≫ f := by rw [hpi]

private instance : IsReduced XSch := by
  have : IsReduced WSch := inferInstance
  exact isReduced_of_isOpenImmersion UX.ι

private lemma disproof_aux :
    ¬ ∀ (R : CommRingCat.{0}) [Algebra.FiniteType ℤ R]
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
  intro hmain
  exact not_isCategoricalQuotient_baseChange
    (baseChangeGmAction phiZC actX)
    (isBaseChange_baseChangeGmAction phiZC actX)
    (hmain ZCat phiZC phiZC_inj phiZC_flat XSch pX actX
      (baseChangeGmAction phiZC actX) (isBaseChange_baseChangeGmAction phiZC actX)
      YSch pY piX isCategoricalQuotient_piX)

end MO234058Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234058.main) :=
  MO234058Disproof.disproof_aux
