import OMAStatements.S_mo_102382

namespace OMA.MO102382

universe u

open scoped TensorProduct

section SmoothEtaleCore

/-- `MvPolynomial (Fin n) R` is smooth over `R`. -/
lemma smooth_mvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    Algebra.Smooth R (MvPolynomial (Fin n) R) :=
  ⟨inferInstance, Algebra.FinitePresentation.mvPolynomial R R (Fin n)⟩

/-- Localization away from an element is étale. -/
lemma etale_of_isLocalization_away {A : Type u} [CommRing A] (r : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away r S] :
    Algebra.Etale A S :=
  ⟨Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r),
   IsLocalization.Away.finitePresentation r⟩

/-- `FormallySmooth` from `FormallyEtale`. -/
lemma formallySmooth_of_formallyEtale {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] : Algebra.FormallySmooth R A :=
  (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp inferInstance).2

/-- `FormallyUnramified` from `FormallyEtale`. -/
lemma formallyUnramified_of_formallyEtale {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] : Algebra.FormallyUnramified R A :=
  (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp inferInstance).1

/-- `Smooth` from `Etale`. -/
lemma smooth_of_etale {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] : Algebra.Smooth R A :=
  ⟨formallySmooth_of_formallyEtale, Algebra.Etale.finitePresentation⟩

/-- Functoriality of `KaehlerDifferential.map R R _ _` along a tower `R → P → Q → S`. -/
lemma kaehler_map_comp {R P Q S : Type u} [CommRing R] [CommRing P] [CommRing Q] [CommRing S]
    [Algebra R P] [Algebra R Q] [Algebra R S] [Algebra P Q] [Algebra Q S] [Algebra P S]
    [IsScalarTower R P Q] [IsScalarTower R Q S] [IsScalarTower R P S] [IsScalarTower P Q S]
    (η : Ω[P⁄R]) :
    KaehlerDifferential.map R R Q S (KaehlerDifferential.map R R P Q η) =
      KaehlerDifferential.map R R P S η := by
  let L₁ : Ω[P⁄R] →ₗ[P] Ω[S⁄R] :=
    ((KaehlerDifferential.map R R Q S).restrictScalars P).comp (KaehlerDifferential.map R R P Q)
  let L₂ : Ω[P⁄R] →ₗ[P] Ω[S⁄R] := KaehlerDifferential.map R R P S
  have h : L₁ = L₂ := by
    ext p
    change KaehlerDifferential.map R R Q S
        (KaehlerDifferential.map R R P Q (KaehlerDifferential.D R P p)) =
      KaehlerDifferential.map R R P S (KaehlerDifferential.D R P p)
    simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply P Q S]
  exact LinearMap.congr_fun h η

/-- Postcompose a derivation with a linear map. -/
def compDer {R A M N : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[A] N) (D : Derivation R A M) : Derivation R A N where
  toLinearMap := (f.restrictScalars R).comp D.toLinearMap
  map_one_eq_zero' := by
    change f (D 1) = 0
    rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    change f (D (a * b)) = a • f (D b) + b • f (D a)
    rw [D.leibniz, map_add, map_smul, map_smul]

/-- Adding an `R`-derivation `D : Q → N` (with `N^2 = ⊥`) to `algebraMap Q T` gives
an `R`-algebra homomorphism `Q →ₐ[R] T`. -/
def addDerivationAlgHom {R Q T : Type u} [CommRing R] [CommRing Q] [CommRing T]
    [Algebra R Q] [Algebra R T] [Algebra Q T] [IsScalarTower R Q T]
    (N : Ideal T) (hN : N ^ 2 = ⊥) (D : Derivation R Q N) : Q →ₐ[R] T where
  toFun q := algebraMap Q T q + (D q : T)
  map_one' := by
    have h1 : (D 1 : T) = 0 := by rw [Derivation.map_one_eq_zero]; rfl
    rw [map_one, h1, add_zero]
  map_mul' x y := by
    have hmul : (D x : T) * (D y : T) = 0 := by
      have h1 : (D x : T) * (D y : T) ∈ N ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul (D x).2 (D y).2
      rw [hN] at h1; exact h1
    have hleib : (D (x * y) : T) =
        algebraMap Q T x * (D y : T) + algebraMap Q T y * (D x : T) := by
      have h0 : (D (x * y) : T) = ((x • D y + y • D x : N) : T) :=
        congrArg Subtype.val (D.leibniz x y)
      rw [h0, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        Algebra.smul_def, Algebra.smul_def]
    rw [map_mul, hleib]
    linear_combination -hmul
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Submodule.coe_add]; ring
  commutes' r := by
    have hr : (D (algebraMap R Q r) : T) = 0 := by rw [Derivation.map_algebraMap]; rfl
    rw [hr, add_zero, IsScalarTower.algebraMap_apply R Q T]

/-- Clean helper for `etale_of_smooth_of_mapBaseChange_bijective`. -/
lemma shift_lift_by_derivation
    {R P Q T : Type u} [CommRing R] [CommRing P] [CommRing Q] [CommRing T]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Algebra R T] [Algebra Q T] [IsScalarTower R Q T]
    [Algebra P T] [IsScalarTower R P T] [IsScalarTower P Q T]
    (N : Ideal T) (hN : N ^ 2 = ⊥)
    (fP : P →ₐ[R] T)
    (hmem : ∀ p : P, fP p - algebraMap P T p ∈ N)
    (hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R P Q)) :
    ∃ w : Q →ₐ[R] T,
      (∀ q : Q, w q - algebraMap Q T q ∈ N) ∧
      (∀ p : P, w (algebraMap P Q p) = fP p) := by
  let Δ : Derivation R P N :=
    { toFun := fun p => ⟨fP p - algebraMap P T p, hmem p⟩
      map_add' := fun x y => by ext; simp only [Submodule.coe_add, map_add]; ring
      map_smul' := fun r x => by
        ext
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul fP, map_mul, fP.commutes]
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R P T]
        ring
      map_one_eq_zero' := by
        ext
        change fP 1 - algebraMap P T 1 = 0
        rw [map_one, map_one, sub_self]
      leibniz' := fun a b => by
        ext
        change fP (a * b) - algebraMap P T (a * b) =
          a • (fP b - algebraMap P T b) + b • (fP a - algebraMap P T a)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        have hmul : (fP a - algebraMap P T a) * (fP b - algebraMap P T b) = 0 := by
          have h1 : (fP a - algebraMap P T a) * (fP b - algebraMap P T b) ∈ N ^ 2 := by
            rw [sq]; exact Ideal.mul_mem_mul (hmem a) (hmem b)
          rw [hN] at h1; exact h1
        linear_combination hmul }
  let liftΔ : Ω[P⁄R] →ₗ[P] N := Derivation.liftKaehlerDifferential Δ
  let liftΔQ : (Q ⊗[P] Ω[P⁄R]) →ₗ[Q] N :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q => q • liftΔ
        map_add' := fun x y => LinearMap.ext fun ω => add_smul x y (liftΔ ω)
        map_smul' := fun r x => LinearMap.ext fun ω => mul_smul r x (liftΔ ω) }
  let e : (Q ⊗[P] Ω[P⁄R]) ≃ₗ[Q] Ω[Q⁄R] := LinearEquiv.ofBijective _ hbij
  let φQ : Ω[Q⁄R] →ₗ[Q] N := liftΔQ.comp e.symm.toLinearMap
  let D : Derivation R Q N := compDer φQ (KaehlerDifferential.D R Q)
  let w : Q →ₐ[R] T := addDerivationAlgHom N hN D
  refine ⟨w, ?_, ?_⟩
  · intro q
    change (algebraMap Q T q + (D q : T)) - algebraMap Q T q ∈ N
    rw [add_sub_cancel_left]
    exact (D q).2
  · intro p
    change algebraMap Q T (algebraMap P Q p) +
      (φQ (KaehlerDifferential.D R Q (algebraMap P Q p)) : T) = fP p
    have hD : KaehlerDifferential.D R Q (algebraMap P Q p) =
        e (1 ⊗ₜ[P] KaehlerDifferential.D R P p) := by
      change KaehlerDifferential.D R Q (algebraMap P Q p) =
        KaehlerDifferential.mapBaseChange R P Q (1 ⊗ₜ[P] KaehlerDifferential.D R P p)
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rw [hD]
    have hφ : φQ (e (1 ⊗ₜ[P] KaehlerDifferential.D R P p)) =
        liftΔ (KaehlerDifferential.D R P p) := by
      change liftΔQ (e.symm (e (1 ⊗ₜ[P] KaehlerDifferential.D R P p))) = _
      rw [e.symm_apply_apply]
      change (1 : Q) • liftΔ (KaehlerDifferential.D R P p) = _
      rw [one_smul]
    rw [hφ, Derivation.liftKaehlerDifferential_comp_D]
    change algebraMap Q T (algebraMap P Q p) + (fP p - algebraMap P T p) = fP p
    rw [← IsScalarTower.algebraMap_apply P Q T]
    ring

/-- Core étale criterion: if `P` and `Q` are smooth over `R` and `Q ⊗[P] Ω[P/R] → Ω[Q/R]`
is bijective, then `P → Q` is étale. -/
theorem etale_of_smooth_of_mapBaseChange_bijective
    (R P Q : Type u) [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Algebra.Smooth R P] [Algebra.Smooth R Q]
    (hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R P Q)) :
    Algebra.Etale P Q := by
  have hunram : Algebra.FormallyUnramified P Q := by
    refine ⟨?_⟩
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    obtain ⟨ω', rfl⟩ := KaehlerDifferential.map_surjective R P Q ω
    obtain ⟨x, hx⟩ := hbij.2 ω'
    exact (KaehlerDifferential.exact_mapBaseChange_map R P Q ω').mpr ⟨x, hx⟩
  have hsmooth : Algebra.FormallySmooth P Q := by
    rw [Algebra.FormallySmooth.iff_comp_surjective]
    intro T _ _ N hN u
    let _algRT : Algebra R T := RingHom.toAlgebra ((algebraMap P T).comp (algebraMap R P))
    have _towerRPT : IsScalarTower R P T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let uR : Q →ₐ[R] T ⧸ N := u.restrictScalars R
    obtain ⟨v, hv⟩ := Algebra.FormallySmooth.comp_surjective R Q N hN uR
    let fP : P →ₐ[R] T := IsScalarTower.toAlgHom R P T
    have hmem : ∀ p : P, fP p - v (algebraMap P Q p) ∈ N := by
      intro p
      have h1 : Ideal.Quotient.mk N (v (algebraMap P Q p)) = u (algebraMap P Q p) :=
        AlgHom.congr_fun hv (algebraMap P Q p)
      have h2 : Ideal.Quotient.mk N (fP p) = u (algebraMap P Q p) := by
        rw [u.commutes]; rfl
      exact Ideal.Quotient.eq.mp (h2.trans h1.symm)
    have hex : ∃ wR : Q →ₐ[R] T, (∀ q : Q, wR q - v q ∈ N) ∧
        (∀ p : P, wR (algebraMap P Q p) = fP p) := by
      let _algQT : Algebra Q T := v.toRingHom.toAlgebra
      have _towerRQT : IsScalarTower R Q T := IsScalarTower.of_algebraMap_eq' v.comp_algebraMap.symm
      let _algPTv : Algebra P T := (v.comp (IsScalarTower.toAlgHom R P Q)).toRingHom.toAlgebra
      have _towerRPTv : IsScalarTower R P T :=
        IsScalarTower.of_algebraMap_eq' (v.comp (IsScalarTower.toAlgHom R P Q)).comp_algebraMap.symm
      have _towerPQTv : IsScalarTower P Q T := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact @shift_lift_by_derivation R P Q T _ _ _ _ _ _ _ _ _algRT _algQT _towerRQT
        _algPTv _towerRPTv _towerPQTv N hN fP hmem hbij
    obtain ⟨wR, hwN, hwP⟩ := hex
    let w : Q →ₐ[P] T := { toRingHom := wR.toRingHom, commutes' := hwP }
    refine ⟨w, ?_⟩
    ext q
    have h1 : Ideal.Quotient.mk N (wR q) = Ideal.Quotient.mk N (v q) :=
      Ideal.Quotient.eq.mpr (hwN q)
    exact h1.trans (AlgHom.congr_fun hv q)
  have hfe : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨hunram, hsmooth⟩
  have _ : Algebra.FiniteType R P := Algebra.FiniteType.of_finitePresentation
  have hfp : Algebra.FinitePresentation P Q :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R P Q
  exact ⟨hfe, hfp⟩

/-- Any `R`-algebra map between two étale `R`-algebras is étale. -/
theorem etale_of_etale_of_etale
    (R P Q : Type u) [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Algebra.Etale R P] [Algebra.Etale R Q] :
    Algebra.Etale P Q := by
  have _ : Algebra.Smooth R P := smooth_of_etale
  have _ : Algebra.Smooth R Q := smooth_of_etale
  have _ : Subsingleton Ω[P⁄R] := Algebra.FormallyEtale.subsingleton_kaehlerDifferential
  have _ : Subsingleton Ω[Q⁄R] := Algebra.FormallyEtale.subsingleton_kaehlerDifferential
  have _ : Subsingleton (Q ⊗[P] Ω[P⁄R]) := by
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul q ω => rw [Subsingleton.elim ω 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    have hy : y = 0 := by
      induction y using TensorProduct.induction_on with
      | zero => rfl
      | tmul q ω => rw [Subsingleton.elim ω 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact hx.trans hy.symm
  exact etale_of_smooth_of_mapBaseChange_bijective R P Q
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- For any formally étale `Q → Q₁`, `Q₁ ⊗[Q] Ω[Q/R] → Ω[Q₁/R]` is bijective. -/
theorem mapBaseChange_bijective_of_formallyEtale
    (R Q Q₁ : Type u) [CommRing R] [CommRing Q] [CommRing Q₁]
    [Algebra R Q] [Algebra R Q₁] [Algebra Q Q₁] [IsScalarTower R Q Q₁]
    [Algebra.FormallyEtale Q Q₁] :
    Function.Bijective (KaehlerDifferential.mapBaseChange R Q Q₁) := by
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange R Q Q₁) := by
    intro ω
    have h0 : KaehlerDifferential.map R Q Q₁ Q₁ ω = 0 := Subsingleton.elim _ _
    exact (KaehlerDifferential.exact_mapBaseChange_map R Q Q₁ ω).mp h0
  let M := Q₁ ⊗[Q] Ω[Q⁄R]
  let fstH : TrivSqZeroExt Q₁ M →+* Q₁ := (TrivSqZeroExt.fstHom Q₁ Q₁ M).toRingHom
  let N : Ideal (TrivSqZeroExt Q₁ M) := RingHom.ker fstH
  have hN : N ^ 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [sq] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have haf : TrivSqZeroExt.fst a = 0 := RingHom.mem_ker.mp ha
      have hbf : TrivSqZeroExt.fst b = 0 := RingHom.mem_ker.mp hb
      apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.fst_mul, haf]
      · simp [TrivSqZeroExt.snd_mul, haf, hbf]
    · intro a b ha hb
      rw [Submodule.mem_bot] at ha hb ⊢
      rw [ha, hb, add_zero]
  let uHom : Q →+* TrivSqZeroExt Q₁ M :=
    { toFun := fun q => TrivSqZeroExt.inl (algebraMap Q Q₁ q) +
        TrivSqZeroExt.inr (1 ⊗ₜ[Q] KaehlerDifferential.D R Q q)
      map_one' := by
        apply TrivSqZeroExt.ext <;> simp [Derivation.map_one_eq_zero]
      map_mul' := fun a b => by
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, zero_add, add_zero, Derivation.leibniz, TensorProduct.tmul_add]
          rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
            TensorProduct.smul_tmul', TensorProduct.smul_tmul',
            Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
          simp only [smul_eq_mul, mul_one, op_smul_eq_smul]
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' := fun a b => by
        apply TrivSqZeroExt.ext
        · simp
        · simp [TensorProduct.tmul_add] }
  let _algQT : Algebra Q (TrivSqZeroExt Q₁ M) := uHom.toAlgebra
  let secQ : Q₁ →ₐ[Q] (TrivSqZeroExt Q₁ M) ⧸ N :=
    { toRingHom := (Ideal.Quotient.mk N).comp (TrivSqZeroExt.inlHom Q₁ M)
      commutes' := fun q => by
        change Ideal.Quotient.mk N (TrivSqZeroExt.inl (algebraMap Q Q₁ q)) =
          Ideal.Quotient.mk N (uHom q)
        rw [Ideal.Quotient.eq]
        show TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap Q Q₁ q) - uHom q) = 0
        simp [uHom] }
  obtain ⟨τ, hτ⟩ := (Algebra.FormallyEtale.comp_bijective Q Q₁ N hN).2 secQ
  have hτ_fst : ∀ x : Q₁, TrivSqZeroExt.fst (τ x) = x := by
    intro x
    have h1 : Ideal.Quotient.mk N (τ x) = Ideal.Quotient.mk N (TrivSqZeroExt.inl x) :=
      AlgHom.congr_fun hτ x
    have h2 : TrivSqZeroExt.fst (τ x - TrivSqZeroExt.inl x) = 0 := Ideal.Quotient.eq.mp h1
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, sub_eq_zero] at h2
    exact h2
  have hτ_q : ∀ q : Q,
      TrivSqZeroExt.snd (τ (algebraMap Q Q₁ q)) = 1 ⊗ₜ[Q] KaehlerDifferential.D R Q q := by
    intro q
    have h1 : τ (algebraMap Q Q₁ q) = uHom q := τ.commutes q
    rw [h1]
    simp [uHom]
  let D₁ : Derivation R Q₁ M :=
    { toFun := fun x => TrivSqZeroExt.snd (τ x)
      map_add' := fun x y => by rw [map_add τ, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by
        have hr : τ (algebraMap R Q₁ r) = TrivSqZeroExt.inl (algebraMap R Q₁ r) := by
          rw [IsScalarTower.algebraMap_apply R Q Q₁, τ.commutes]
          apply TrivSqZeroExt.ext
          · show TrivSqZeroExt.fst (uHom (algebraMap R Q r)) = algebraMap Q Q₁ (algebraMap R Q r)
            simp [uHom]
          · show TrivSqZeroExt.snd (uHom (algebraMap R Q r)) = 0
            simp [uHom, Derivation.map_algebraMap]
        change TrivSqZeroExt.snd (τ (r • x)) = r • TrivSqZeroExt.snd (τ x)
        rw [Algebra.smul_def, map_mul τ, hr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, smul_zero, add_zero]
        exact IsScalarTower.algebraMap_smul Q₁ r (TrivSqZeroExt.snd (τ x))
      map_one_eq_zero' := by
        change TrivSqZeroExt.snd (τ 1) = 0
        rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun a b => by
        change TrivSqZeroExt.snd (τ (a * b)) =
          a • TrivSqZeroExt.snd (τ b) + b • TrivSqZeroExt.snd (τ a)
        rw [map_mul, TrivSqZeroExt.snd_mul, hτ_fst a, hτ_fst b, op_smul_eq_smul] }
  let ψ : Ω[Q₁⁄R] →ₗ[Q₁] M := Derivation.liftKaehlerDifferential D₁
  have hcomp : (ψ.comp (KaehlerDifferential.mapBaseChange R Q Q₁)).restrictScalars Q =
      (LinearMap.id : M →ₗ[Q₁] M).restrictScalars Q := by
    apply TensorProduct.ext'
    intro q₁ ω
    let L₁ : Ω[Q⁄R] →ₗ[Q] M :=
      ((ψ.comp (KaehlerDifferential.mapBaseChange R Q Q₁)).restrictScalars Q).comp
        (TensorProduct.mk Q Q₁ Ω[Q⁄R] q₁)
    let L₂ : Ω[Q⁄R] →ₗ[Q] M := TensorProduct.mk Q Q₁ Ω[Q⁄R] q₁
    have hL : L₁ = L₂ := by
      ext q
      change ψ (KaehlerDifferential.mapBaseChange R Q Q₁ (q₁ ⊗ₜ[Q] KaehlerDifferential.D R Q q)) =
        q₁ ⊗ₜ[Q] KaehlerDifferential.D R Q q
      simp only [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, map_smul,
        ψ, Derivation.liftKaehlerDifferential_comp_D]
      change q₁ • TrivSqZeroExt.snd (τ (algebraMap Q Q₁ q)) = q₁ ⊗ₜ[Q] KaehlerDifferential.D R Q q
      rw [hτ_q q, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact LinearMap.congr_fun hL ω
  have hleft : Function.LeftInverse ψ (KaehlerDifferential.mapBaseChange R Q Q₁) :=
    fun x => LinearMap.congr_fun hcomp x
  exact ⟨hleft.injective, hsurj⟩

/-- Helper: if `g₁ - 1 ∈ J`, `Q₁ = Localization.Away g₁`, and `u₂ : Q₁` has
`u₂ - 1 ∈ J.map (algebraMap Q Q₁)`, then there exists `a₂ : Q` with `a₂ - 1 ∈ J`
such that `algebraMap Q Q₁ a₂ = algebraMap Q Q₁ (g₁ ^ k) * u₂`. -/
lemma exists_lift_one_add_mem_localization_away
    {Q : Type u} [CommRing Q] (J : Ideal Q) (g₁ : Q) (hg₁ : g₁ - 1 ∈ J)
    (Q₁ : Type u) [CommRing Q₁] [Algebra Q Q₁] [IsLocalization.Away g₁ Q₁]
    (u₂ : Q₁) (hu₂ : u₂ - 1 ∈ J.map (algebraMap Q Q₁)) :
    ∃ (a₂ : Q) (k : ℕ), a₂ - 1 ∈ J ∧ algebraMap Q Q₁ a₂ = algebraMap Q Q₁ (g₁ ^ k) * u₂ := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g₁) u₂
  obtain ⟨k, hk⟩ := s.2
  have hk' : g₁ ^ k = (s : Q) := hk
  have hmul : algebraMap Q Q₁ a = algebraMap Q Q₁ (g₁ ^ k) * u₂ := by
    rw [hk']
    simpa [mul_comm] using hs.symm
  have hmap_diff : algebraMap Q Q₁ (a - g₁ ^ k) ∈ J.map (algebraMap Q Q₁) := by
    rw [map_sub, hmul]
    have h1 : algebraMap Q Q₁ (g₁ ^ k) * u₂ - algebraMap Q Q₁ (g₁ ^ k) =
        algebraMap Q Q₁ (g₁ ^ k) * (u₂ - 1) := by ring
    rw [h1]
    exact Ideal.mul_mem_left _ _ hu₂
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g₁) Q₁] at hmap_diff
  obtain ⟨⟨j, ⟨m, hm⟩⟩, hjm⟩ := hmap_diff
  have hjm' : algebraMap Q Q₁ (m * (a - g₁ ^ k)) = algebraMap Q Q₁ j := by
    rw [map_mul, mul_comm]
    exact hjm
  obtain ⟨r, hr⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g₁) hjm'
  obtain ⟨n₁, hn₁⟩ := hm
  obtain ⟨n₂, hn₂⟩ := r.2
  have hn₁' : g₁ ^ n₁ = m := hn₁
  have hn₂' : g₁ ^ n₂ = (r : Q) := hn₂
  have hprod : g₁ ^ (n₂ + n₁) * (a - g₁ ^ k) ∈ J := by
    have hEq : g₁ ^ (n₂ + n₁) * (a - g₁ ^ k) = r.1 * j.1 := by
      rw [pow_add, mul_assoc, hn₁', hn₂']
      exact hr
    rw [hEq]
    exact Ideal.mul_mem_left J r.1 j.2
  have hmk_g₁ : Ideal.Quotient.mk J g₁ = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hg₁
  have ha_mod : a - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hprod
    simp only [map_mul, map_sub, map_pow, hmk_g₁, one_pow, one_mul, sub_eq_zero] at h0
    exact h0
  exact ⟨a, k, ha_mod, hmul⟩

/-- Nakayama étale locus lemma: if `P` and `Q` are smooth over `R`, `J : Ideal Q`,
and `mapBaseChange R P Q` is bijective modulo `J`, then there exists `g : Q` with
`g - 1 ∈ J` such that `P → Localization.Away g` is étale. -/
theorem nakayama_etale_locus
    (R P Q : Type u) [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Algebra.Smooth R P] [Algebra.Smooth R Q]
    (J : Ideal Q)
    (hsurj_mod : ∀ ω : Ω[Q⁄R], ∃ x : Q ⊗[P] Ω[P⁄R],
      ω - KaehlerDifferential.mapBaseChange R P Q x ∈ J • (⊤ : Submodule Q Ω[Q⁄R]))
    (hinj_mod : ∀ x : Q ⊗[P] Ω[P⁄R],
      KaehlerDifferential.mapBaseChange R P Q x ∈ J • (⊤ : Submodule Q Ω[Q⁄R]) →
      x ∈ J • (⊤ : Submodule Q (Q ⊗[P] Ω[P⁄R]))) :
    ∃ g : Q, g - 1 ∈ J ∧ Algebra.Etale P (Localization.Away g) := by
  let α := KaehlerDifferential.mapBaseChange R P Q
  have _ : Algebra.FiniteType R Q := Algebra.FiniteType.of_finitePresentation
  have _ : Algebra.FiniteType R P := Algebra.FiniteType.of_finitePresentation
  have _ : Module.Finite Q Ω[Q⁄R] := inferInstance
  let C₁ := Ω[Q⁄R] ⧸ LinearMap.range α
  have hC₁_fg : (⊤ : Submodule Q C₁).FG := by
    have _ : Module.Finite Q C₁ := Module.Finite.quotient Q (LinearMap.range α)
    exact Module.Finite.fg_top
  have hC₁_le : (⊤ : Submodule Q C₁) ≤ J • (⊤ : Submodule Q C₁) := by
    intro c _
    obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range α) c
    obtain ⟨x, hx⟩ := hsurj_mod ω
    have heq : Submodule.Quotient.mk (p := LinearMap.range α) ω =
        Submodule.Quotient.mk (p := LinearMap.range α) (ω - α x) := by
      rw [Submodule.Quotient.eq]
      have hsub : ω - (ω - α x) = α x := by abel
      rw [hsub]
      exact ⟨x, rfl⟩
    rw [heq]
    have hmap : (LinearMap.range α).mkQ (ω - α x) ∈
        Submodule.map (LinearMap.range α).mkQ (J • (⊤ : Submodule Q Ω[Q⁄R])) :=
      Submodule.mem_map_of_mem hx
    rw [Submodule.map_smul''] at hmap
    exact (Submodule.smul_mono le_rfl (le_top : _ ≤ (⊤ : Submodule Q C₁))) hmap
  obtain ⟨g₁, hg₁, hg₁_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J (⊤ : Submodule Q C₁)
      hC₁_fg hC₁_le
  have hg₁_range : ∀ ω : Ω[Q⁄R], g₁ • ω ∈ LinearMap.range α := by
    intro ω
    have h0 := hg₁_ann (Submodule.Quotient.mk ω) trivial
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have _etaleQQ₁ : Algebra.Etale Q (Localization.Away g₁) :=
    etale_of_isLocalization_away g₁ (Localization.Away g₁)
  have _smoothQQ₁ : Algebra.Smooth Q (Localization.Away g₁) := smooth_of_etale
  have _smoothRQ₁ : Algebra.Smooth R (Localization.Away g₁) :=
    Algebra.Smooth.comp R Q (Localization.Away g₁)
  have hbijQ₁ : Function.Bijective (KaehlerDifferential.mapBaseChange R Q (Localization.Away g₁)) :=
    mapBaseChange_bijective_of_formallyEtale R Q (Localization.Away g₁)
  let α₁ := KaehlerDifferential.mapBaseChange R P (Localization.Away g₁)
  let ιPQ : (Q ⊗[P] Ω[P⁄R]) →ₗ[Q] (Localization.Away g₁ ⊗[P] Ω[P⁄R]) :=
    TensorProduct.AlgebraTensorModule.map
      (Algebra.linearMap Q (Localization.Away g₁)) (LinearMap.id (M := Ω[P⁄R]))
  have hcomm : ∀ z : Q ⊗[P] Ω[P⁄R],
      α₁ (ιPQ z) =
        KaehlerDifferential.mapBaseChange R Q (Localization.Away g₁) (1 ⊗ₜ[Q] α z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q η =>
      simp only [ιPQ, TensorProduct.AlgebraTensorModule.map_tmul, Algebra.linearMap_apply,
        LinearMap.id_apply, α₁, α, KaehlerDifferential.mapBaseChange_tmul]
      rw [one_smul, map_smul, kaehler_map_comp,
        ← IsScalarTower.algebraMap_smul (R := Q) (Localization.Away g₁)]
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, TensorProduct.tmul_add, hz₁, hz₂]
  have hα₁_surj : Function.Surjective α₁ := by
    intro ω₁
    obtain ⟨t, rfl⟩ := hbijQ₁.2 ω₁
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul q₁ ω =>
      obtain ⟨x, hx⟩ := hg₁_range ω
      obtain ⟨u, hu_eq⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g₁) g₁
      let inv_g₁ : Localization.Away g₁ := ↑u⁻¹
      have hinv : inv_g₁ * algebraMap Q (Localization.Away g₁) g₁ = 1 := by
        rw [← hu_eq]; exact Units.inv_mul u
      refine ⟨(q₁ * inv_g₁) • ιPQ x, ?_⟩
      rw [map_smul, hcomm x, hx, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, hinv, mul_one]
    | add t₁ t₂ ht₁ ht₂ =>
      obtain ⟨x₁, hx₁⟩ := ht₁
      obtain ⟨x₂, hx₂⟩ := ht₂
      exact ⟨x₁ + x₂, by rw [map_add, map_add, hx₁, hx₂]⟩
  have _projQ₁ : Module.Projective (Localization.Away g₁) Ω[Localization.Away g₁⁄R] :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property α₁ LinearMap.id hα₁_surj
  have hs₁_app : ∀ y, α₁ (s₁ y) = y := fun y => LinearMap.congr_fun hs₁ y
  let K₁ : Submodule (Localization.Away g₁) (Localization.Away g₁ ⊗[P] Ω[P⁄R]) := LinearMap.ker α₁
  have _finP : Module.Finite P Ω[P⁄R] := inferInstance
  have _finQ₁P : Module.Finite (Localization.Away g₁) (Localization.Away g₁ ⊗[P] Ω[P⁄R]) :=
    inferInstance
  have hK₁_fg : K₁.FG := by
    let π : (Localization.Away g₁ ⊗[P] Ω[P⁄R]) →ₗ[Localization.Away g₁]
        (Localization.Away g₁ ⊗[P] Ω[P⁄R]) := LinearMap.id - s₁.comp α₁
    have hrange : LinearMap.range π = K₁ := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        show α₁ (w - s₁ (α₁ w)) = 0
        rw [map_sub, hs₁_app (α₁ w), sub_self]
      · intro hz
        refine ⟨z, ?_⟩
        show z - s₁ (α₁ z) = z
        rw [LinearMap.mem_ker.mp hz, map_zero, sub_zero]
    rw [← hrange, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map π
  let J₁ : Ideal (Localization.Away g₁) := J.map (algebraMap Q (Localization.Away g₁))
  have hK₁_le : K₁ ≤ J₁ • K₁ := by
    have hK₁_top : K₁ ≤ J₁ • (⊤ : Submodule (Localization.Away g₁)
        (Localization.Away g₁ ⊗[P] Ω[P⁄R])) := by
      intro z hz
      have hex_clear : ∀ w : Localization.Away g₁ ⊗[P] Ω[P⁄R],
          ∃ (k : ℕ) (w₀ : Q ⊗[P] Ω[P⁄R]),
            algebraMap Q (Localization.Away g₁) (g₁ ^ k) • w = ιPQ w₀ := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => exact ⟨0, 0, by simp⟩
        | tmul q₁ η =>
          obtain ⟨⟨a, ⟨s, k, hk⟩⟩, hs⟩ :=
            IsLocalization.surj (Submonoid.powers g₁) q₁
          have hk' : g₁ ^ k = s := hk
          refine ⟨k, a ⊗ₜ[P] η, ?_⟩
          simp only [ιPQ, TensorProduct.AlgebraTensorModule.map_tmul, Algebra.linearMap_apply,
            LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul]
          rw [hk', mul_comm, hs]
        | add w₁ w₂ h₁ h₂ =>
          obtain ⟨k₁, z₁, hz₁⟩ := h₁
          obtain ⟨k₂, z₂, hz₂⟩ := h₂
          refine ⟨k₁ + k₂, g₁ ^ k₂ • z₁ + g₁ ^ k₁ • z₂, ?_⟩
          rw [pow_add, map_mul, smul_add, map_add, map_smul, map_smul]
          have hA : (algebraMap Q (Localization.Away g₁) (g₁ ^ k₁) *
              algebraMap Q (Localization.Away g₁) (g₁ ^ k₂)) • w₁ = g₁ ^ k₂ • ιPQ z₁ := by
            rw [mul_comm, mul_smul, hz₁,
              IsScalarTower.algebraMap_smul (R := Q) (Localization.Away g₁)]
          have hB : (algebraMap Q (Localization.Away g₁) (g₁ ^ k₁) *
              algebraMap Q (Localization.Away g₁) (g₁ ^ k₂)) • w₂ = g₁ ^ k₁ • ιPQ z₂ := by
            rw [mul_smul, hz₂,
              IsScalarTower.algebraMap_smul (R := Q) (Localization.Away g₁)]
          rw [hA, hB]
      obtain ⟨k, z₀, hz₀⟩ := hex_clear z
      have hαz₀ :
          KaehlerDifferential.mapBaseChange R Q (Localization.Away g₁) (1 ⊗ₜ[Q] α z₀) = 0 := by
        rw [← hcomm z₀, ← hz₀, map_smul, LinearMap.mem_ker.mp hz, smul_zero]
      have h1z₀ : (1 : Localization.Away g₁) ⊗ₜ[Q] α z₀ = 0 :=
        hbijQ₁.1 (hαz₀.trans (map_zero _).symm)
      have hgm : ∃ m : ℕ, g₁ ^ m • α z₀ = 0 := by
        let S := Submonoid.powers g₁
        let LM := LocalizedModule S Ω[Q⁄R]
        let toLM : (Localization.Away g₁ ⊗[Q] Ω[Q⁄R]) →ₗ[Q] LM :=
          TensorProduct.lift
            { toFun := fun q₁ =>
                { toFun := fun ω => q₁ • LocalizedModule.mk ω 1
                  map_add' := fun x y => by
                    rw [← smul_add]; congr 1
                    exact (LocalizedModule.mkLinearMap S Ω[Q⁄R]).map_add x y
                  map_smul' := fun r x => by
                    change q₁ • LocalizedModule.mk (r • x) 1 =
                      r • (q₁ • LocalizedModule.mk x 1)
                    rw [show LocalizedModule.mk (r • x) (1 : S) =
                        r • LocalizedModule.mk x (1 : S) from
                      (LocalizedModule.mkLinearMap S Ω[Q⁄R]).map_smul r x, smul_comm] }
              map_add' := fun x y => LinearMap.ext fun ω => add_smul x y _
              map_smul' := fun r x => LinearMap.ext fun ω => by
                change (r • x) • LocalizedModule.mk ω (1 : S) =
                  r • (x • LocalizedModule.mk ω (1 : S))
                rw [smul_assoc] }
        have h0 : LocalizedModule.mk (α z₀) (1 : S) = LocalizedModule.mk 0 (1 : S) := by
          rw [LocalizedModule.zero_mk]
          have := congrArg toLM h1z₀
          simpa [toLM] using this
        rw [LocalizedModule.mk_eq] at h0
        obtain ⟨⟨s, m, hm⟩, hsm⟩ := h0
        have hm' : g₁ ^ m = s := hm
        simp only [one_smul, smul_zero] at hsm
        exact ⟨m, by rwa [hm']⟩
      obtain ⟨m, hm⟩ := hgm
      have hmemJ : g₁ ^ m • z₀ ∈ J • (⊤ : Submodule Q (Q ⊗[P] Ω[P⁄R])) := by
        apply hinj_mod
        rw [map_smul, hm]
        exact Submodule.zero_mem _
      have hι_mem : ιPQ (g₁ ^ m • z₀) ∈ J₁ • (⊤ : Submodule (Localization.Away g₁)
          (Localization.Away g₁ ⊗[P] Ω[P⁄R])) := by
        refine Submodule.smul_induction_on hmemJ ?_ ?_
        · intro r hr w _
          rw [map_smul, ← IsScalarTower.algebraMap_smul (R := Q) (Localization.Away g₁)]
          exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
        · intro w₁ w₂ hw₁ hw₂
          rw [map_add]
          exact Submodule.add_mem _ hw₁ hw₂
      obtain ⟨u, hu_eq⟩ := (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away g₁) g₁).pow (m + k)
      have hEq : z = (↑u⁻¹ : Localization.Away g₁) • ιPQ (g₁ ^ m • z₀) := by
        rw [map_smul, ← IsScalarTower.algebraMap_smul (R := Q) (Localization.Away g₁),
          ← hz₀, ← mul_smul, ← mul_smul, mul_assoc, ← map_mul, ← pow_add, map_pow, ← hu_eq,
          Units.inv_mul, one_smul]
      rw [hEq]
      exact Submodule.smul_mem _ _ hι_mem
    intro z hz
    have hzt := hK₁_top hz
    let π : (Localization.Away g₁ ⊗[P] Ω[P⁄R]) →ₗ[Localization.Away g₁]
        (Localization.Away g₁ ⊗[P] Ω[P⁄R]) := LinearMap.id - s₁.comp α₁
    have hπz : π z = z := by
      show z - s₁ (α₁ z) = z
      rw [LinearMap.mem_ker.mp hz, map_zero, sub_zero]
    rw [← hπz]
    refine Submodule.smul_induction_on hzt ?_ ?_
    · intro r hr w _
      rw [map_smul]
      have hπw : π w ∈ K₁ := by
        show α₁ (w - s₁ (α₁ w)) = 0
        rw [map_sub, hs₁_app (α₁ w), sub_self]
      exact Submodule.smul_mem_smul hr hπw
    · intro w₁ w₂ hw₁ hw₂
      rw [map_add]
      exact Submodule.add_mem _ hw₁ hw₂
  obtain ⟨u₂, hu₂, hu₂_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J₁ K₁ hK₁_fg hK₁_le
  obtain ⟨a₂, k₂, ha₂, ha₂_eq⟩ :=
    exists_lift_one_add_mem_localization_away J g₁ hg₁ (Localization.Away g₁) u₂ hu₂
  refine ⟨g₁ * a₂, ?_, ?_⟩
  · have h1 : g₁ * a₂ - 1 = g₁ * (a₂ - 1) + (g₁ - 1) := by ring
    rw [h1]
    exact J.add_mem (J.mul_mem_left g₁ ha₂) hg₁
  · have _etaleQQ₂ : Algebra.Etale Q (Localization.Away (g₁ * a₂)) :=
      etale_of_isLocalization_away (g₁ * a₂) (Localization.Away (g₁ * a₂))
    have _smoothQQ₂ : Algebra.Smooth Q (Localization.Away (g₁ * a₂)) := smooth_of_etale
    have _smoothRQ₂ : Algebra.Smooth R (Localization.Away (g₁ * a₂)) :=
      Algebra.Smooth.comp R Q (Localization.Away (g₁ * a₂))
    have hg₁_unit : IsUnit (algebraMap Q (Localization.Away (g₁ * a₂)) g₁) := by
      have hgu : IsUnit (algebraMap Q (Localization.Away (g₁ * a₂)) (g₁ * a₂)) :=
        IsLocalization.Away.algebraMap_isUnit (g₁ * a₂)
      rw [map_mul] at hgu
      exact isUnit_of_mul_isUnit_left hgu
    let f₁₂ : Localization.Away g₁ →ₐ[Q] Localization.Away (g₁ * a₂) :=
      { toRingHom := IsLocalization.Away.lift g₁ hg₁_unit
        commutes' := fun q => IsLocalization.lift_eq (M := Submonoid.powers g₁) _ q }
    let _algQ₁Q₂ : Algebra (Localization.Away g₁) (Localization.Away (g₁ * a₂)) :=
      f₁₂.toRingHom.toAlgebra
    have _towerQQ₁Q₂ : IsScalarTower Q (Localization.Away g₁) (Localization.Away (g₁ * a₂)) :=
      IsScalarTower.of_algebraMap_eq fun q => (f₁₂.commutes q).symm
    have _towerRQ₁Q₂ : IsScalarTower R (Localization.Away g₁) (Localization.Away (g₁ * a₂)) :=
      IsScalarTower.of_algebraMap_eq fun r => by
        change algebraMap Q (Localization.Away (g₁ * a₂)) (algebraMap R Q r) =
          f₁₂ (algebraMap Q (Localization.Away g₁) (algebraMap R Q r))
        exact (f₁₂.commutes _).symm
    have _towerPQ₁Q₂ : IsScalarTower P (Localization.Away g₁) (Localization.Away (g₁ * a₂)) :=
      IsScalarTower.of_algebraMap_eq fun p => by
        change algebraMap Q (Localization.Away (g₁ * a₂)) (algebraMap P Q p) =
          f₁₂ (algebraMap Q (Localization.Away g₁) (algebraMap P Q p))
        exact (f₁₂.commutes _).symm
    have _etaleQ₁Q₂ : Algebra.Etale (Localization.Away g₁) (Localization.Away (g₁ * a₂)) :=
      etale_of_etale_of_etale Q (Localization.Away g₁) (Localization.Away (g₁ * a₂))
    have hbijQ₁Q₂ : Function.Bijective
        (KaehlerDifferential.mapBaseChange R
          (Localization.Away g₁) (Localization.Away (g₁ * a₂))) :=
      mapBaseChange_bijective_of_formallyEtale R
        (Localization.Away g₁) (Localization.Away (g₁ * a₂))
    have ha₂_unit : IsUnit (algebraMap Q (Localization.Away (g₁ * a₂)) a₂) := by
      have hgu : IsUnit (algebraMap Q (Localization.Away (g₁ * a₂)) (g₁ * a₂)) :=
        IsLocalization.Away.algebraMap_isUnit (g₁ * a₂)
      rw [map_mul] at hgu
      exact isUnit_of_mul_isUnit_right hgu
    have hu₂_unit :
        IsUnit (algebraMap (Localization.Away g₁) (Localization.Away (g₁ * a₂)) u₂) := by
      have hEq :
          algebraMap (Localization.Away g₁) (Localization.Away (g₁ * a₂))
            (algebraMap Q (Localization.Away g₁) (g₁ ^ k₂)) *
          algebraMap (Localization.Away g₁) (Localization.Away (g₁ * a₂)) u₂ =
          algebraMap Q (Localization.Away (g₁ * a₂)) a₂ := by
        rw [← map_mul, ← ha₂_eq]
        exact f₁₂.commutes a₂
      exact isUnit_of_mul_isUnit_right (hEq.symm ▸ ha₂_unit)
    let α₂ := KaehlerDifferential.mapBaseChange R P (Localization.Away (g₁ * a₂))
    let e₁₂ : (Localization.Away (g₁ * a₂) ⊗[Localization.Away g₁] Ω[Localization.Away g₁⁄R]) ≃ₗ[
        Localization.Away (g₁ * a₂)] Ω[Localization.Away (g₁ * a₂)⁄R] :=
      LinearEquiv.ofBijective _ hbijQ₁Q₂
    let ι₁₂ : (Localization.Away g₁ ⊗[P] Ω[P⁄R]) →ₗ[Localization.Away g₁]
        (Localization.Away (g₁ * a₂) ⊗[P] Ω[P⁄R]) :=
      TensorProduct.AlgebraTensorModule.map
        (Algebra.linearMap (Localization.Away g₁) (Localization.Away (g₁ * a₂)))
        (LinearMap.id (M := Ω[P⁄R]))
    let baseS : (Localization.Away (g₁ * a₂) ⊗[Localization.Away g₁] Ω[Localization.Away g₁⁄R]) →ₗ[
        Localization.Away (g₁ * a₂)] (Localization.Away (g₁ * a₂) ⊗[P] Ω[P⁄R]) :=
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun q₂ => q₂ • (ι₁₂.comp s₁)
          map_add' := fun x y => LinearMap.ext fun ω => add_smul x y _
          map_smul' := fun r x => LinearMap.ext fun ω => mul_smul r x _ }
    let s₂ : Ω[Localization.Away (g₁ * a₂)⁄R] →ₗ[Localization.Away (g₁ * a₂)]
        (Localization.Away (g₁ * a₂) ⊗[P] Ω[P⁄R]) := baseS.comp e₁₂.symm.toLinearMap
    have hcomm₁₂ : ∀ z : Localization.Away g₁ ⊗[P] Ω[P⁄R],
        α₂ (ι₁₂ z) = e₁₂ (1 ⊗ₜ[Localization.Away g₁] α₁ z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul q₁ η =>
        simp only [ι₁₂, TensorProduct.AlgebraTensorModule.map_tmul, Algebra.linearMap_apply,
          LinearMap.id_apply, α₂, α₁, e₁₂, LinearEquiv.ofBijective_apply,
          KaehlerDifferential.mapBaseChange_tmul]
        rw [one_smul, map_smul, kaehler_map_comp,
          ← IsScalarTower.algebraMap_smul (R := Localization.Away g₁) (Localization.Away (g₁ * a₂))]
      | add z₁ z₂ hz₁ hz₂ => simp [map_add, TensorProduct.tmul_add, hz₁, hz₂]
    have hright : ∀ ω₂ : Ω[Localization.Away (g₁ * a₂)⁄R], α₂ (s₂ ω₂) = ω₂ := by
      intro ω₂
      obtain ⟨t, rfl⟩ := e₁₂.surjective ω₂
      change α₂ (baseS (e₁₂.symm (e₁₂ t))) = e₁₂ t
      rw [e₁₂.symm_apply_apply]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul q₂ ω₁ =>
        change α₂ (q₂ • ι₁₂ (s₁ ω₁)) = e₁₂ (q₂ ⊗ₜ[Localization.Away g₁] ω₁)
        rw [map_smul, hcomm₁₂ (s₁ ω₁), hs₁_app ω₁, ← map_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    have hleft : ∀ z₂ : Localization.Away (g₁ * a₂) ⊗[P] Ω[P⁄R], s₂ (α₂ z₂) = z₂ := by
      intro z₂
      induction z₂ using TensorProduct.induction_on with
      | zero => simp
      | tmul q₂ η =>
        have h1 : q₂ ⊗ₜ[P] η = q₂ • ι₁₂ (1 ⊗ₜ[P] η) := by
          simp [ι₁₂, TensorProduct.smul_tmul']
        rw [h1, map_smul, map_smul]
        congr 1
        let z₁ : Localization.Away g₁ ⊗[P] Ω[P⁄R] := 1 ⊗ₜ[P] η
        have hker : z₁ - s₁ (α₁ z₁) ∈ K₁ := by
          show α₁ (z₁ - s₁ (α₁ z₁)) = 0
          rw [map_sub, hs₁_app (α₁ z₁), sub_self]
        have hann : u₂ • (z₁ - s₁ (α₁ z₁)) = 0 := hu₂_ann _ hker
        have hι_eq : algebraMap (Localization.Away g₁) (Localization.Away (g₁ * a₂)) u₂ •
            ι₁₂ (z₁ - s₁ (α₁ z₁)) = 0 := by
          have := congrArg ι₁₂ hann
          rw [map_smul, ← IsScalarTower.algebraMap_smul (R := Localization.Away g₁)
            (Localization.Away (g₁ * a₂)), map_zero] at this
          exact this
        obtain ⟨v₂, hv₂⟩ := hu₂_unit
        have hdiff0 : ι₁₂ (z₁ - s₁ (α₁ z₁)) = 0 := by
          have h2 := congrArg (fun w : Localization.Away (g₁ * a₂) ⊗[P] Ω[P⁄R] =>
            (↑v₂⁻¹ : Localization.Away (g₁ * a₂)) • w) hι_eq
          rw [← mul_smul, ← hv₂, Units.inv_mul, one_smul, smul_zero] at h2
          exact h2
        rw [map_sub, sub_eq_zero] at hdiff0
        rw [hcomm₁₂ z₁]
        change baseS (e₁₂.symm (e₁₂ (1 ⊗ₜ[Localization.Away g₁] α₁ z₁))) = ι₁₂ z₁
        rw [e₁₂.symm_apply_apply]
        change (1 : Localization.Away (g₁ * a₂)) • ι₁₂ (s₁ (α₁ z₁)) = ι₁₂ z₁
        rw [one_smul, ← hdiff0]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    exact etale_of_smooth_of_mapBaseChange_bijective R P (Localization.Away (g₁ * a₂))
      ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

end SmoothEtaleCore


section ConormalAndSymmetric

/-- Promote an `A`-linear map between `A ⧸ I`-modules to an `A ⧸ I`-linear map. -/
def linearMapOverQuot {A M N : Type u} [CommRing A] (I : Ideal A)
    [AddCommGroup M] [Module A M] [Module (A ⧸ I) M] [IsScalarTower A (A ⧸ I) M]
    [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N]
    (f : M →ₗ[A] N) : M →ₗ[A ⧸ I] N where
  toFun := f
  map_add' := f.map_add
  map_smul' b m := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change f (algebraMap A (A ⧸ I) a • m) = algebraMap A (A ⧸ I) a • f m
    rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, f.map_smul]

/-- The conormal map `I / I^2 → (A ⧸ I) ⊗[A] Ω[A/R]` sending `[x] ↦ 1 ⊗ₜ D x`. -/
noncomputable def conormalMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) : I.Cotangent →ₗ[A ⧸ I] (A ⧸ I) ⊗[A] Ω[A⁄R] :=
  let raw : ↥I →ₗ[A] (A ⧸ I) ⊗[A] Ω[A⁄R] :=
    { toFun := fun x => (1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x.1
      map_add' := fun x y => by simp [TensorProduct.tmul_add]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul, Derivation.leibniz,
          TensorProduct.tmul_add]
        have hx0 : (1 : A ⧸ I) ⊗ₜ[A] (x.1 • KaehlerDifferential.D R A a) = 0 := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          change (Ideal.Quotient.mk I x.1) ⊗ₜ[A] KaehlerDifferential.D R A a = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.2, TensorProduct.zero_tmul]
        rw [hx0, add_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
  have hker : LinearMap.ker I.toCotangent ≤ LinearMap.ker raw := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [Ideal.toCotangent_eq_zero] at hx
    change (1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x.1 = 0
    rw [sq] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
        ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
      change (Ideal.Quotient.mk I a) ⊗ₜ[A] KaehlerDifferential.D R A b +
        (Ideal.Quotient.mk I b) ⊗ₜ[A] KaehlerDifferential.D R A a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, Ideal.Quotient.eq_zero_iff_mem.mpr hb,
        TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
    · intro a b ha hb
      rw [map_add, TensorProduct.tmul_add, ha, hb, add_zero]
  let fA : I.Cotangent →ₗ[A] (A ⧸ I) ⊗[A] Ω[A⁄R] :=
    (Submodule.liftQ (LinearMap.ker I.toCotangent) raw hker).comp
      (I.toCotangent.quotKerEquivOfSurjective I.toCotangent_surjective).symm.toLinearMap
  linearMapOverQuot I fA

@[simp]
lemma conormalMap_toCotangent (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) (x : ↥I) :
    conormalMap R A I (I.toCotangent x) = (1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x.1 := by
  unfold conormalMap
  dsimp only [linearMapOverQuot, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  have h1 : (I.toCotangent.quotKerEquivOfSurjective I.toCotangent_surjective).symm
      (I.toCotangent x) = Submodule.Quotient.mk x := by
    apply (I.toCotangent.quotKerEquivOfSurjective I.toCotangent_surjective).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

/-- Exactness of the second fundamental sequence at `(A ⧸ I) ⊗[A] Ω[A/R]`:
`ker (mapBaseChange R A (A ⧸ I)) = range (conormalMap R A I)`. -/
lemma ker_mapBaseChange_quotient_eq_range_conormalMap
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A) :
    LinearMap.ker (KaehlerDifferential.mapBaseChange R A (A ⧸ I)) =
      LinearMap.range (conormalMap R A I) := by
  apply le_antisymm
  · let P := LinearMap.range (conormalMap R A I)
    let M := ((A ⧸ I) ⊗[A] Ω[A⁄R]) ⧸ P
    have hD_vanish : ∀ x ∈ I, P.mkQ ((1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A x) = 0 := by
      intro x hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨I.toCotangent ⟨x, hx⟩, conormalMap_toCotangent R A I ⟨x, hx⟩⟩
    let rawA : A → M := fun a => P.mkQ ((1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D R A a)
    have hraw_eq : ∀ a b : A, a - b ∈ I → rawA a = rawA b := by
      intro a b hab
      have h0 := hD_vanish (a - b) hab
      dsimp only [rawA]
      rw [map_sub, TensorProduct.tmul_sub, map_sub, sub_eq_zero] at h0
      exact h0
    let DquotFun : (A ⧸ I) → M :=
      Quotient.lift rawA (fun a b hab => hraw_eq a b ((Submodule.quotientRel_def I).mp hab))
    let Dquot : Derivation R (A ⧸ I) M :=
      { toFun := DquotFun
        map_add' := fun x y => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change rawA (a + b) = rawA a + rawA b
          simp [rawA, TensorProduct.tmul_add]
        map_smul' := fun r x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change rawA (r • a) = r • rawA a
          simp only [rawA, Derivation.map_smul, TensorProduct.tmul_smul]
          rw [← IsScalarTower.algebraMap_smul (A ⧸ I) r, map_smul, IsScalarTower.algebraMap_smul]
        map_one_eq_zero' := by
          change rawA 1 = 0
          simp [rawA, Derivation.map_one_eq_zero]
        leibniz' := fun x y => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change rawA (a * b) = Ideal.Quotient.mk I a • rawA b + Ideal.Quotient.mk I b • rawA a
          simp only [rawA, Derivation.leibniz, TensorProduct.tmul_add, map_add,
            ← TensorProduct.smul_tmul]
          rfl }
    let ψ : Ω[A ⧸ I⁄R] →ₗ[A ⧸ I] M := Derivation.liftKaehlerDifferential Dquot
    have hψ : (ψ.comp (KaehlerDifferential.mapBaseChange R A (A ⧸ I))).restrictScalars A =
        P.mkQ.restrictScalars A := by
      apply TensorProduct.ext'
      intro b ω
      let L₁ : Ω[A⁄R] →ₗ[A] M :=
        ((ψ.comp (KaehlerDifferential.mapBaseChange R A (A ⧸ I))).restrictScalars A).comp
          (TensorProduct.mk A (A ⧸ I) Ω[A⁄R] b)
      let L₂ : Ω[A⁄R] →ₗ[A] M :=
        (P.mkQ.restrictScalars A).comp (TensorProduct.mk A (A ⧸ I) Ω[A⁄R] b)
      have hL : L₁ = L₂ := by
        ext a
        change ψ (KaehlerDifferential.mapBaseChange R A (A ⧸ I)
            (b ⊗ₜ[A] KaehlerDifferential.D R A a)) =
          P.mkQ (b ⊗ₜ[A] KaehlerDifferential.D R A a)
        rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, map_smul,
          Derivation.liftKaehlerDifferential_comp_D]
        change b • rawA a = P.mkQ (b ⊗ₜ[A] KaehlerDifferential.D R A a)
        dsimp only [rawA]
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact LinearMap.congr_fun hL ω
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have h0 : P.mkQ z = 0 := by
      have h1 := LinearMap.congr_fun hψ z
      change ψ (KaehlerDifferential.mapBaseChange R A (A ⧸ I) z) = P.mkQ z at h1
      rw [hz, map_zero] at h1
      exact h1.symm
    exact (Submodule.Quotient.mk_eq_zero P).mp h0
  · rintro z ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective c
    rw [LinearMap.mem_ker, conormalMap_toCotangent, KaehlerDifferential.mapBaseChange_tmul,
      one_smul, KaehlerDifferential.map_D]
    change KaehlerDifferential.D R (A ⧸ I) (Ideal.Quotient.mk I x.1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.2, map_zero]

/-- If `A` and `A ⧸ I` are formally smooth over `R`, the conormal map
`I.Cotangent → (A ⧸ I) ⊗[A] Ω[A/R]` admits an `(A ⧸ I)`-linear retraction. -/
theorem exists_conormal_retraction
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) [Algebra.FormallySmooth R A] [Algebra.FormallySmooth R (A ⧸ I)] :
    ∃ r : ((A ⧸ I) ⊗[A] Ω[A⁄R]) →ₗ[A ⧸ I] I.Cotangent,
      r.comp (conormalMap R A I) = LinearMap.id := by
  let f : A →ₐ[R] A ⧸ I := Ideal.Quotient.mkₐ R I
  have hker : RingHom.ker f.toRingHom = I := Ideal.mk_ker
  have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection f hsurj).mp inferInstance
  let eSq : (A ⧸ (RingHom.ker f.toRingHom) ^ 2) ≃ₐ[R] (A ⧸ I ^ 2) :=
    Ideal.quotientEquivAlgOfEq R (by rw [hker])
  let σ : A ⧸ I →ₐ[R] A ⧸ I ^ 2 := eSq.toAlgHom.comp g
  have hσ_sec : ∀ a : A, Ideal.Quotient.mk (I ^ 2) a - σ (Ideal.Quotient.mk I a) ∈
      I.cotangentIdeal := by
    intro a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) (σ (Ideal.Quotient.mk I a))
    have hfactor : Ideal.Quotient.mk I b = Ideal.Quotient.mk I a := by
      have h1 : f.kerSquareLift (eSq.symm (Ideal.Quotient.mk (I ^ 2) b)) = Ideal.Quotient.mk I b :=
        rfl
      rw [← h1, hb]
      have hcancel : eSq.symm (σ (Ideal.Quotient.mk I a)) = g (Ideal.Quotient.mk I a) := by
        dsimp only [σ]; exact eSq.symm_apply_apply _
      rw [hcancel]
      exact AlgHom.congr_fun hg (Ideal.Quotient.mk I a)
    have hab : a - b ∈ I := Ideal.Quotient.eq.mp hfactor.symm
    rw [← hb, ← map_sub]
    exact (Ideal.cotangentEquivIdeal I (I.toCotangent ⟨a - b, hab⟩)).2
  have hsq : ∀ x y : A ⧸ I ^ 2, x ∈ I.cotangentIdeal → y ∈ I.cotangentIdeal → x * y = 0 := by
    intro x y hx hy
    obtain ⟨cx, hcx⟩ := (Ideal.cotangentEquivIdeal I).surjective ⟨x, hx⟩
    obtain ⟨cy, hcy⟩ := (Ideal.cotangentEquivIdeal I).surjective ⟨y, hy⟩
    obtain ⟨ax, rfl⟩ := I.toCotangent_surjective cx
    obtain ⟨ay, rfl⟩ := I.toCotangent_surjective cy
    have hx' : x = Ideal.Quotient.mk (I ^ 2) ax.1 := (congrArg Subtype.val hcx).symm
    have hy' : y = Ideal.Quotient.mk (I ^ 2) ay.1 := (congrArg Subtype.val hcy).symm
    rw [hx', hy', ← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq]
    exact Ideal.mul_mem_mul ax.2 ay.2
  let D₀ : Derivation R A I.cotangentIdeal :=
    { toFun := fun a => ⟨Ideal.Quotient.mk (I ^ 2) a - σ (Ideal.Quotient.mk I a), hσ_sec a⟩
      map_add' := fun a b => by
        ext
        simp only [Submodule.coe_add, map_add]
        ring
      map_smul' := fun r a => by
        ext
        change Ideal.Quotient.mk (I ^ 2) (r • a) - σ (Ideal.Quotient.mk I (r • a)) =
          r • (Ideal.Quotient.mk (I ^ 2) a - σ (Ideal.Quotient.mk I a))
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul]
        have h1 : Ideal.Quotient.mk I (algebraMap R A r) = algebraMap R (A ⧸ I) r := rfl
        have h2 : Ideal.Quotient.mk (I ^ 2) (algebraMap R A r) = algebraMap R (A ⧸ I ^ 2) r := rfl
        rw [h1, h2, σ.commutes]
        ring
      map_one_eq_zero' := by
        ext
        change Ideal.Quotient.mk (I ^ 2) 1 - σ (Ideal.Quotient.mk I 1) = 0
        rw [map_one, map_one, map_one, sub_self]
      leibniz' := fun a b => by
        ext
        change Ideal.Quotient.mk (I ^ 2) (a * b) - σ (Ideal.Quotient.mk I (a * b)) =
          Ideal.Quotient.mk (I ^ 2) a *
            (Ideal.Quotient.mk (I ^ 2) b - σ (Ideal.Quotient.mk I b)) +
          Ideal.Quotient.mk (I ^ 2) b *
            (Ideal.Quotient.mk (I ^ 2) a - σ (Ideal.Quotient.mk I a))
        have hmul := hsq _ _ (hσ_sec a) (hσ_sec b)
        rw [map_mul, map_mul, map_mul]
        linear_combination -hmul }
  let D : Derivation R A I.Cotangent :=
    { toLinearMap := ((Ideal.cotangentEquivIdeal I).symm.toLinearMap.restrictScalars R).comp
        D₀.toLinearMap
      map_one_eq_zero' := by
        change (Ideal.cotangentEquivIdeal I).symm (D₀ 1) = 0
        rw [Derivation.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change (Ideal.cotangentEquivIdeal I).symm (D₀ (a * b)) =
          a • (Ideal.cotangentEquivIdeal I).symm (D₀ b) +
          b • (Ideal.cotangentEquivIdeal I).symm (D₀ a)
        rw [D₀.leibniz, map_add, map_smul, map_smul] }
  let liftD : Ω[A⁄R] →ₗ[A] I.Cotangent := Derivation.liftKaehlerDifferential D
  let rA : ((A ⧸ I) ⊗[A] Ω[A⁄R]) →ₗ[A] I.Cotangent :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun ω => b • liftD ω
            map_add' := fun x y => by rw [map_add, smul_add]
            map_smul' := fun a x => by
              rw [map_smul]
              change b • (a • liftD x) = a • (b • liftD x)
              rw [← IsScalarTower.algebraMap_smul (A ⧸ I) a,
                ← IsScalarTower.algebraMap_smul (A ⧸ I) a, smul_comm] }
        map_add' := fun x y => LinearMap.ext fun ω => add_smul x y _
        map_smul' := fun a x => LinearMap.ext fun ω => by
          change (a • x) • liftD ω = a • (x • liftD ω)
          rw [smul_assoc] }
  let r : ((A ⧸ I) ⊗[A] Ω[A⁄R]) →ₗ[A ⧸ I] I.Cotangent := linearMapOverQuot I rA
  refine ⟨r, LinearMap.ext fun c => ?_⟩
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective c
  change r (conormalMap R A I (I.toCotangent x)) = I.toCotangent x
  rw [conormalMap_toCotangent]
  change (1 : A ⧸ I) • liftD (KaehlerDifferential.D R A x.1) = I.toCotangent x
  rw [one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change (Ideal.cotangentEquivIdeal I).symm (D₀ x.1) = I.toCotangent x
  apply (Ideal.cotangentEquivIdeal I).injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  change Ideal.Quotient.mk (I ^ 2) x.1 - σ (Ideal.Quotient.mk I x.1) =
    (Ideal.cotangentEquivIdeal I (I.toCotangent x) : A ⧸ I ^ 2)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.2, map_zero, sub_zero]
  rfl

/-- Consequences: `I.Cotangent` is finite and projective over `A ⧸ I` whenever
`A` and `A ⧸ I` are smooth over `R`. -/
lemma cotangent_projective_and_finite
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (I : Ideal A) [Algebra.Smooth R (A ⧸ I)] :
    Module.Projective (A ⧸ I) I.Cotangent ∧ Module.Finite (A ⧸ I) I.Cotangent := by
  obtain ⟨r, hr⟩ := exists_conormal_retraction R A I
  have _ : Module.Projective A Ω[A⁄R] := Algebra.FormallySmooth.projective_kaehlerDifferential
  have _ : Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) := inferInstance
  have hproj : Module.Projective (A ⧸ I) I.Cotangent :=
    Module.Projective.of_split (conormalMap R A I) r hr
  have _ : Algebra.FiniteType R A := Algebra.FiniteType.of_finitePresentation
  have _ : Module.Finite A Ω[A⁄R] := inferInstance
  have _ : Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) := inferInstance
  have hsurj : Function.Surjective r :=
    Function.RightInverse.surjective (fun c => LinearMap.congr_fun hr c)
  have hfin : Module.Finite (A ⧸ I) I.Cotangent := Module.Finite.of_surjective r hsurj
  exact ⟨hproj, hfin⟩

/-- Split short exact sequence: `(A ⧸ I) ⊗[A] Ω[A/R] ≃ₗ[A ⧸ I] Ω[A⧸I / R] × I.Cotangent`. -/
lemma kaehler_mod_ideal_bijective_of_retraction
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) (r : ((A ⧸ I) ⊗[A] Ω[A⁄R]) →ₗ[A ⧸ I] I.Cotangent)
    (hr : r.comp (conormalMap R A I) = LinearMap.id) :
    Function.Bijective
      ((KaehlerDifferential.mapBaseChange R A (A ⧸ I)).prod r) := by
  constructor
  · intro x y hxy
    have hsub : ((KaehlerDifferential.mapBaseChange R A (A ⧸ I)).prod r) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h1 : KaehlerDifferential.mapBaseChange R A (A ⧸ I) (x - y) = 0 :=
      congrArg Prod.fst hsub
    have h2 : r (x - y) = 0 := congrArg Prod.snd hsub
    have hmem : x - y ∈ LinearMap.range (conormalMap R A I) := by
      rw [← ker_mapBaseChange_quotient_eq_range_conormalMap]
      exact h1
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c = 0 := by
      have := congrArg r hc
      rw [h2] at this
      have hid := LinearMap.congr_fun hr c
      exact hid.symm.trans this
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm
  · rintro ⟨ω, c⟩
    obtain ⟨x₀, hx₀⟩ :=
      KaehlerDifferential.mapBaseChange_surjective R A (A ⧸ I) Ideal.Quotient.mk_surjective ω
    refine ⟨x₀ + conormalMap R A I (c - r x₀), ?_⟩
    apply Prod.ext
    · change KaehlerDifferential.mapBaseChange R A (A ⧸ I)
        (x₀ + conormalMap R A I (c - r x₀)) = ω
      rw [map_add, hx₀]
      have h0 : KaehlerDifferential.mapBaseChange R A (A ⧸ I)
          (conormalMap R A I (c - r x₀)) = 0 := by
        have hmem : conormalMap R A I (c - r x₀) ∈
            LinearMap.ker (KaehlerDifferential.mapBaseChange R A (A ⧸ I)) := by
          rw [ker_mapBaseChange_quotient_eq_range_conormalMap]
          exact ⟨c - r x₀, rfl⟩
        exact hmem
      rw [h0, add_zero]
    · change r (x₀ + conormalMap R A I (c - r x₀)) = c
      rw [map_add, show r (conormalMap R A I (c - r x₀)) = c - r x₀ from
        LinearMap.congr_fun hr (c - r x₀)]
      abel

/-- `SymmetricAlgebra B M` is smooth over `B` whenever `M` is finite projective over `B`. -/
theorem smooth_symmetricAlgebra_of_finite_projective
    (B M : Type u) [CommRing B] [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.Projective B M] :
    Algebra.Smooth B (SymmetricAlgebra B M) := by
  classical
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' B M
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hi_app : ∀ x : M, p (i x) = x := fun x => LinearMap.congr_fun hi x
  let πSym : MvPolynomial (Fin m) B →ₐ[B] SymmetricAlgebra B M :=
    MvPolynomial.aeval (fun j => SymmetricAlgebra.ι B M (p (Pi.single j 1)))
  let linI : M →ₗ[B] MvPolynomial (Fin m) B :=
    { toFun := fun x => ∑ j : Fin m, MvPolynomial.C (i x j) * MvPolynomial.X j
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun b x => by
        simp only [RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
          mul_assoc, ← Finset.mul_sum]
        exact (MvPolynomial.smul_eq_C_mul _ _).symm }
  let ιSym : SymmetricAlgebra B M →ₐ[B] MvPolynomial (Fin m) B := SymmetricAlgebra.lift linI
  have hret : πSym.comp ιSym = AlgHom.id B (SymmetricAlgebra B M) := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change πSym (ιSym (SymmetricAlgebra.ι B M x)) = SymmetricAlgebra.ι B M x
    simp only [ιSym, SymmetricAlgebra.lift_ι_apply, linI, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_mul, πSym, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have hsum : ∑ j : Fin m, algebraMap B (SymmetricAlgebra B M) (i x j) *
        SymmetricAlgebra.ι B M (p (Pi.single j 1)) =
        SymmetricAlgebra.ι B M (p (∑ j : Fin m, i x j • Pi.single j 1)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [p.map_smul, (SymmetricAlgebra.ι B M).map_smul, Algebra.smul_def]
    rw [hsum]
    have hvec : (∑ j : Fin m, i x j • (Pi.single j (1 : B) : Fin m → B)) = i x := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, hi_app x]
  have hsurj : Function.Surjective πSym :=
    Function.RightInverse.surjective (fun y => AlgHom.congr_fun hret y)
  have hfs : Algebra.FormallySmooth B (SymmetricAlgebra B M) := by
    rw [Algebra.FormallySmooth.iff_comp_surjective]
    intro T _ _ N hN u
    obtain ⟨v, hv⟩ := Algebra.FormallySmooth.comp_surjective B (MvPolynomial (Fin m) B) N hN
      (u.comp πSym)
    refine ⟨v.comp ιSym, ?_⟩
    rw [← AlgHom.comp_assoc, hv, AlgHom.comp_assoc, hret, AlgHom.comp_id]
  have hker_fg : (RingHom.ker πSym.toRingHom).FG := by
    let S : Finset (MvPolynomial (Fin m) B) :=
      Finset.univ.image (fun j : Fin m => MvPolynomial.X j - ιSym (πSym (MvPolynomial.X j)))
    have hsub_all : ∀ F : MvPolynomial (Fin m) B,
        F - ιSym (πSym F) ∈ Ideal.span (S : Set (MvPolynomial (Fin m) B)) := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C b =>
        have hC : ιSym (πSym (MvPolynomial.C b)) = MvPolynomial.C b := by
          change ιSym (πSym (algebraMap B _ b)) = algebraMap B _ b
          rw [AlgHom.commutes, AlgHom.commutes]
        rw [hC, sub_self]
        exact Ideal.zero_mem _
      | add f g hf hg =>
        rw [map_add, map_add, show f + g - (ιSym (πSym f) + ιSym (πSym g)) =
          (f - ιSym (πSym f)) + (g - ιSym (πSym g)) by ring]
        exact Ideal.add_mem _ hf hg
      | mul_X f j hf =>
        rw [map_mul, map_mul]
        have hEq : f * MvPolynomial.X j - ιSym (πSym f) * ιSym (πSym (MvPolynomial.X j)) =
            (f - ιSym (πSym f)) * MvPolynomial.X j +
            ιSym (πSym f) * (MvPolynomial.X j - ιSym (πSym (MvPolynomial.X j))) := by ring
        rw [hEq]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ ?_)
        exact Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem
            (fun k : Fin m => MvPolynomial.X k - ιSym (πSym (MvPolynomial.X k)))
            (Finset.mem_univ j)))
    have hspan : Ideal.span (S : Set (MvPolynomial (Fin m) B)) = RingHom.ker πSym.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        obtain ⟨j, _, rfl⟩ := hx
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change πSym (MvPolynomial.X j - ιSym (πSym (MvPolynomial.X j))) = 0
        rw [map_sub]
        have h1 : πSym (ιSym (πSym (MvPolynomial.X j))) = πSym (MvPolynomial.X j) :=
          AlgHom.congr_fun hret _
        rw [h1, sub_self]
      · intro F hF
        rw [RingHom.mem_ker] at hF
        have h1 := hsub_all F
        change πSym F = 0 at hF
        rw [hF, map_zero, sub_zero] at h1
        exact h1
    exact ⟨S, hspan⟩
  have _ : Algebra.FinitePresentation B (MvPolynomial (Fin m) B) :=
    Algebra.FinitePresentation.mvPolynomial B B (Fin m)
  have hfp : Algebra.FinitePresentation B (SymmetricAlgebra B M) :=
    Algebra.FinitePresentation.of_surjective hsurj hker_fg
  exact ⟨hfs, hfp⟩

/-- Augmentation ideal of `SymmetricAlgebra B M` is finitely generated when `M` is finite. -/
lemma symmetricAlgebra_aug_fg
    (B M : Type u) [CommRing B] [AddCommGroup M] [Module B M] [Module.Finite B M] :
    (RingHom.ker (SymmetricAlgebra.lift (0 : M →ₗ[B] B)).toRingHom).FG := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := M)
  let p₀ : SymmetricAlgebra B M →ₐ[B] B := SymmetricAlgebra.lift (0 : M →ₗ[B] B)
  refine ⟨S.image (SymmetricAlgebra.ι B M), ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨x, _, rfl⟩ := hy
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change p₀ (SymmetricAlgebra.ι B M x) = 0
    simp [p₀]
  · intro y hy
    rw [RingHom.mem_ker] at hy
    have hsub : ∀ z : SymmetricAlgebra B M,
        z - algebraMap B (SymmetricAlgebra B M) (p₀ z) ∈
          Ideal.span
            ((S.image (SymmetricAlgebra.ι B M) : Finset _) : Set (SymmetricAlgebra B M)) := by
      let K := Ideal.span
        ((S.image (SymmetricAlgebra.ι B M) : Finset _) : Set (SymmetricAlgebra B M))
      have hι_mem : ∀ x : M, SymmetricAlgebra.ι B M x ∈ K := by
        intro x
        have hx : x ∈ Submodule.span B (S : Set M) := hS.symm ▸ Submodule.mem_top
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro s hs
          exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
        · rw [map_zero]; exact K.zero_mem
        · intro a b _ _ ha hb; rw [map_add]; exact K.add_mem ha hb
        · intro b a _ ha; rw [map_smul, Algebra.smul_def]; exact K.mul_mem_left _ ha
      have hfactor : Ideal.Quotient.mkₐ B K =
          ((Ideal.Quotient.mkₐ B K).comp (Algebra.ofId B (SymmetricAlgebra B M))).comp p₀ := by
        apply SymmetricAlgebra.algHom_ext
        ext x
        change Ideal.Quotient.mk K (SymmetricAlgebra.ι B M x) =
          Ideal.Quotient.mk K (algebraMap B (SymmetricAlgebra B M) (p₀ (SymmetricAlgebra.ι B M x)))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hι_mem x)]
        simp [p₀]
      intro z
      have h1 := AlgHom.congr_fun hfactor z
      exact Ideal.Quotient.eq.mp h1
    have h1 := hsub y
    change p₀ y = 0 at hy
    rw [hy, map_zero, sub_zero] at h1
    exact h1

/-- Canonical `B`-linear equivalence `J.Cotangent ≃ₗ[B] M` for the augmentation ideal
`J = ker(SymmetricAlgebra.lift 0)` of `SymmetricAlgebra B M`. -/
noncomputable def symmetricAlgebraCotangentEquiv
    (B M : Type u) [CommRing B] [AddCommGroup M] [Module B M] :
    (RingHom.ker (SymmetricAlgebra.lift (0 : M →ₗ[B] B)).toRingHom).Cotangent ≃ₗ[B] M := by
  let unopHom : Bᵐᵒᵖ →+* B :=
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun x y => mul_comm y.unop x.unop
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Module Bᵐᵒᵖ M := Module.compHom M unopHom
  haveI : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  let p₀ : SymmetricAlgebra B M →ₐ[B] B := SymmetricAlgebra.lift (0 : M →ₗ[B] B)
  let J : Ideal (SymmetricAlgebra B M) := RingHom.ker p₀.toRingHom
  let toTSZ : SymmetricAlgebra B M →ₐ[B] TrivSqZeroExt B M :=
    SymmetricAlgebra.lift (TrivSqZeroExt.inrHom B M)
  have hfst : ∀ z : SymmetricAlgebra B M, TrivSqZeroExt.fst (toTSZ z) = p₀ z := by
    have h : (TrivSqZeroExt.fstHom B B M).comp toTSZ = p₀ := by
      apply SymmetricAlgebra.algHom_ext
      ext x
      simp [toTSZ, p₀]
    exact fun z => AlgHom.congr_fun h z
  let rawB : ↥J →ₗ[B] M :=
    { toFun := fun z => TrivSqZeroExt.snd (toTSZ z.1)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun b x => by
        change TrivSqZeroExt.snd (toTSZ (algebraMap B _ b * x.1)) =
          b • TrivSqZeroExt.snd (toTSZ x.1)
        rw [map_mul, toTSZ.commutes, TrivSqZeroExt.snd_mul]
        have h1 : TrivSqZeroExt.fst (algebraMap B (TrivSqZeroExt B M) b) = b := rfl
        have h2 : TrivSqZeroExt.snd (algebraMap B (TrivSqZeroExt B M) b) = 0 := rfl
        rw [h1, h2, smul_zero, add_zero] }
  have hker : ∀ x : ↥J, J.toCotangent x = 0 → rawB x = 0 := by
    intro x hx
    rw [Ideal.toCotangent_eq_zero, sq] at hx
    change TrivSqZeroExt.snd (toTSZ x.1) = 0
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst a, hfst b]
      have ha0 : p₀ a = 0 := ha
      have hb0 : p₀ b = 0 := hb
      rw [ha0, hb0, zero_smul, op_smul_eq_smul, zero_smul, add_zero]
    · intro a b ha hb
      rw [map_add, TrivSqZeroExt.snd_add, ha, hb, add_zero]
  let fwdA : J.Cotangent →ₗ[B] M :=
    (Submodule.liftQ (LinearMap.ker (J.toCotangent.restrictScalars B)) rawB
      (fun x hx => hker x hx)).comp
      ((J.toCotangent.restrictScalars B).quotKerEquivOfSurjective
        J.toCotangent_surjective).symm.toLinearMap
  let bwd : M →ₗ[B] J.Cotangent :=
    { toFun := fun m => J.toCotangent ⟨SymmetricAlgebra.ι B M m, by
        rw [RingHom.mem_ker]; change p₀ (SymmetricAlgebra.ι B M m) = 0; simp [p₀]⟩
      map_add' := fun m₁ m₂ => by
        rw [← map_add]; congr 1; ext; exact (SymmetricAlgebra.ι B M).map_add m₁ m₂
      map_smul' := fun b m => by
        change J.toCotangent ⟨SymmetricAlgebra.ι B M (b • m), _⟩ =
          algebraMap B (SymmetricAlgebra B M) b • J.toCotangent ⟨SymmetricAlgebra.ι B M m, _⟩
        rw [← map_smul]; congr 1; ext
        change SymmetricAlgebra.ι B M (b • m) = algebraMap B _ b * SymmetricAlgebra.ι B M m
        rw [map_smul, Algebra.smul_def] }
  have hleft : ∀ m : M, fwdA (bwd m) = m := by
    intro m
    have hιm : SymmetricAlgebra.ι B M m ∈ J := by
      rw [RingHom.mem_ker]; change p₀ (SymmetricAlgebra.ι B M m) = 0; simp [p₀]
    dsimp only [fwdA, bwd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    have h1 : ((J.toCotangent.restrictScalars B).quotKerEquivOfSurjective
        J.toCotangent_surjective).symm (J.toCotangent ⟨SymmetricAlgebra.ι B M m, hιm⟩) =
        Submodule.Quotient.mk ⟨SymmetricAlgebra.ι B M m, hιm⟩ := by
      apply ((J.toCotangent.restrictScalars B).quotKerEquivOfSurjective
        J.toCotangent_surjective).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [h1]
    change TrivSqZeroExt.snd (toTSZ (SymmetricAlgebra.ι B M m)) = m
    simp [toTSZ]
  have hright : ∀ c : J.Cotangent, bwd (fwdA c) = c := by
    intro c
    obtain ⟨z, rfl⟩ := J.toCotangent_surjective c
    have hmod : ∀ w : SymmetricAlgebra B M,
        w - algebraMap B (SymmetricAlgebra B M) (p₀ w) -
          SymmetricAlgebra.ι B M (TrivSqZeroExt.snd (toTSZ w)) ∈ J ^ 2 := by
      let q : SymmetricAlgebra B M →ₐ[B] SymmetricAlgebra B M ⧸ J ^ 2 :=
        Ideal.Quotient.mkₐ B (J ^ 2)
      let tszToQ : TrivSqZeroExt B M →ₐ[B] SymmetricAlgebra B M ⧸ J ^ 2 :=
        { toFun := fun t => Ideal.Quotient.mk (J ^ 2)
            (algebraMap B (SymmetricAlgebra B M) t.fst + SymmetricAlgebra.ι B M t.snd)
          map_one' := by simp
          map_mul' := fun t₁ t₂ => by
            rw [← map_mul, Ideal.Quotient.eq]
            have hmul : SymmetricAlgebra.ι B M t₁.snd * SymmetricAlgebra.ι B M t₂.snd ∈ J ^ 2 := by
              rw [sq]
              exact Ideal.mul_mem_mul
                (by rw [RingHom.mem_ker]; change p₀ _ = 0; simp [p₀])
                (by rw [RingHom.mem_ker]; change p₀ _ = 0; simp [p₀])
            have hEq :
                (algebraMap B (SymmetricAlgebra B M) (t₁ * t₂).fst +
                  SymmetricAlgebra.ι B M (t₁ * t₂).snd) -
                (algebraMap B (SymmetricAlgebra B M) t₁.fst + SymmetricAlgebra.ι B M t₁.snd) *
                (algebraMap B (SymmetricAlgebra B M) t₂.fst + SymmetricAlgebra.ι B M t₂.snd) =
                -(SymmetricAlgebra.ι B M t₁.snd * SymmetricAlgebra.ι B M t₂.snd) := by
              simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
                map_mul, map_add, map_smul, Algebra.smul_def]
              ring
            rw [hEq]
            exact (J ^ 2).neg_mem hmul
          map_zero' := by simp
          map_add' := fun t₁ t₂ => by
            rw [← map_add]; congr 1
            simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
            ring
          commutes' := fun b => by
            change Ideal.Quotient.mk (J ^ 2)
              (algebraMap B (SymmetricAlgebra B M) b + SymmetricAlgebra.ι B M 0) =
              algebraMap B (SymmetricAlgebra B M ⧸ J ^ 2) b
            rw [map_zero, add_zero]
            rfl }
      have heq : q = tszToQ.comp toTSZ := by
        apply SymmetricAlgebra.algHom_ext
        ext m
        simp [q, tszToQ, toTSZ]
      intro w
      have hw := AlgHom.congr_fun heq w
      have hw' : w - (algebraMap B (SymmetricAlgebra B M) (p₀ w) +
          SymmetricAlgebra.ι B M (TrivSqZeroExt.snd (toTSZ w))) ∈ J ^ 2 := by
        rw [← Ideal.Quotient.eq, ← hfst w]
        exact hw
      simpa [sub_sub] using hw'
    have hz0 : p₀ z.1 = 0 := z.2
    have hmem : z.1 - SymmetricAlgebra.ι B M (TrivSqZeroExt.snd (toTSZ z.1)) ∈ J ^ 2 := by
      have := hmod z.1
      rwa [hz0, map_zero, sub_zero] at this
    have hfwd : fwdA (J.toCotangent z) = TrivSqZeroExt.snd (toTSZ z.1) := by
      dsimp only [fwdA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have h1 : ((J.toCotangent.restrictScalars B).quotKerEquivOfSurjective
          J.toCotangent_surjective).symm (J.toCotangent z) = Submodule.Quotient.mk z := by
        apply ((J.toCotangent.restrictScalars B).quotKerEquivOfSurjective
          J.toCotangent_surjective).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      rw [h1]; rfl
    rw [hfwd]
    dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]
    have := (J ^ 2).neg_mem hmem
    simpa using this
  exact LinearEquiv.ofLinearMap fwdA bwd (LinearMap.ext hleft) (LinearMap.ext hright)

lemma symmetricAlgebraCotangentEquiv_symm_apply
    (B : Type u) [CommRing B] (M : Type u) [AddCommGroup M] [Module B M] (m : M) :
    (symmetricAlgebraCotangentEquiv B M).symm m =
      (RingHom.ker (SymmetricAlgebra.lift (0 : M →ₗ[B] B)).toRingHom).toCotangent
        ⟨SymmetricAlgebra.ι B M m, by
          rw [RingHom.mem_ker]; simp⟩ := rfl

lemma symmetricAlgebraCotangentEquiv_toCotangent_eq_snd
    (B : Type u) [CommRing B] (M : Type u) [AddCommGroup M] [Module B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
    (z : ↥(RingHom.ker (SymmetricAlgebra.lift (0 : M →ₗ[B] B)).toRingHom)) :
    symmetricAlgebraCotangentEquiv B M
      ((RingHom.ker (SymmetricAlgebra.lift (0 : M →ₗ[B] B)).toRingHom).toCotangent z) =
        TrivSqZeroExt.snd (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom B M) z.1) := by
  let p₀ : SymmetricAlgebra B M →ₐ[B] B := SymmetricAlgebra.lift (0 : M →ₗ[B] B)
  let J : Ideal (SymmetricAlgebra B M) := RingHom.ker p₀.toRingHom
  let toTSZ : SymmetricAlgebra B M →ₐ[B] TrivSqZeroExt B M :=
    SymmetricAlgebra.lift (TrivSqZeroExt.inrHom B M)
  have hfst : ∀ w : SymmetricAlgebra B M, TrivSqZeroExt.fst (toTSZ w) = p₀ w := by
    have h : (TrivSqZeroExt.fstHom B B M).comp toTSZ = p₀ := by
      apply SymmetricAlgebra.algHom_ext; ext m; simp [toTSZ, p₀]
    exact fun w => AlgHom.congr_fun h w
  let tszToQ : TrivSqZeroExt B M →ₐ[B] SymmetricAlgebra B M ⧸ J ^ 2 :=
    { toFun := fun t => Ideal.Quotient.mk (J ^ 2)
        (algebraMap B (SymmetricAlgebra B M) t.fst + SymmetricAlgebra.ι B M t.snd)
      map_one' := by simp
      map_mul' := fun t₁ t₂ => by
        rw [← map_mul, Ideal.Quotient.eq]
        have hmul : SymmetricAlgebra.ι B M t₁.snd * SymmetricAlgebra.ι B M t₂.snd ∈ J ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul
            (by rw [RingHom.mem_ker]; change p₀ _ = 0; simp [p₀])
            (by rw [RingHom.mem_ker]; change p₀ _ = 0; simp [p₀])
        have hEq :
            (algebraMap B (SymmetricAlgebra B M) (t₁ * t₂).fst +
              SymmetricAlgebra.ι B M (t₁ * t₂).snd) -
            (algebraMap B (SymmetricAlgebra B M) t₁.fst + SymmetricAlgebra.ι B M t₁.snd) *
            (algebraMap B (SymmetricAlgebra B M) t₂.fst + SymmetricAlgebra.ι B M t₂.snd) =
            -(SymmetricAlgebra.ι B M t₁.snd * SymmetricAlgebra.ι B M t₂.snd) := by
          simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
            map_mul, map_add, map_smul, Algebra.smul_def]
          ring
        rw [hEq]
        exact (J ^ 2).neg_mem hmul
      map_zero' := by simp
      map_add' := fun t₁ t₂ => by
        rw [← map_add]; congr 1
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]; ring
      commutes' := fun b => by
        change Ideal.Quotient.mk (J ^ 2)
          (algebraMap B (SymmetricAlgebra B M) b + SymmetricAlgebra.ι B M 0) = _
        rw [map_zero, add_zero]; rfl }
  have heq : Ideal.Quotient.mkₐ B (J ^ 2) = tszToQ.comp toTSZ := by
    apply SymmetricAlgebra.algHom_ext; ext m; simp [tszToQ, toTSZ]
  have hmod : z.1 - SymmetricAlgebra.ι B M (TrivSqZeroExt.snd (toTSZ z.1)) ∈ J ^ 2 := by
    have hw := Ideal.Quotient.eq.mp (AlgHom.congr_fun heq z.1)
    change z.1 - (algebraMap B (SymmetricAlgebra B M) (toTSZ z.1).fst +
      SymmetricAlgebra.ι B M (toTSZ z.1).snd) ∈ J ^ 2 at hw
    have hz0 : p₀ z.1 = 0 := z.2
    rw [hfst z.1, hz0, (algebraMap B (SymmetricAlgebra B M)).map_zero, zero_add] at hw
    exact hw
  apply (symmetricAlgebraCotangentEquiv B M).symm.injective
  rw [LinearEquiv.symm_apply_apply, symmetricAlgebraCotangentEquiv_symm_apply,
    ← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]
  exact hmod

end ConormalAndSymmetric


section CommonEtaleNeighborhood

/-- Diamond-free wrapper giving `Q` a `P`-algebra structure via `φ : P →ₐ[R] Q`. -/
def AlgVia {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] (_φ : P →ₐ[R] Q) : Type u := Q

namespace AlgVia

variable {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q] (φ : P →ₐ[R] Q)

instance instCommRing : CommRing (AlgVia φ) := inferInstanceAs (CommRing Q)
instance instAlgebraR : Algebra R (AlgVia φ) := inferInstanceAs (Algebra R Q)
instance instAlgebraP : Algebra P (AlgVia φ) := φ.toRingHom.toAlgebra
instance instTower : IsScalarTower R P (AlgVia φ) :=
  IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm

/-- Canonical `R`-algebra equivalence `AlgVia φ ≃ₐ[R] Q`. -/
def equiv : AlgVia φ ≃ₐ[R] Q := AlgEquiv.refl

lemma smooth [Algebra.Smooth R Q] : Algebra.Smooth R (AlgVia φ) :=
  Algebra.Smooth.of_equiv (equiv φ).symm

end AlgVia

/-- Kernel of `M → (Q ⧸ J) ⊗[Q] M` (`m ↦ 1 ⊗ₜ m`) equals `J • ⊤`. -/
lemma mem_smul_top_iff_one_tmul_eq_zero {Q M : Type u} [CommRing Q] [AddCommGroup M]
    [Module Q M] (J : Ideal Q) (m : M) :
    m ∈ J • (⊤ : Submodule Q M) ↔ (1 : Q ⧸ J) ⊗ₜ[Q] m = 0 := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr x _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (Ideal.Quotient.mk J r) ⊗ₜ[Q] x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.zero_tmul]
    · intro x y hx hy
      rw [TensorProduct.tmul_add, hx, hy, add_zero]
  · intro h0
    let S : Submodule Q M := J • (⊤ : Submodule Q M)
    let toQ : ((Q ⧸ J) ⊗[Q] M) →ₗ[Q] (M ⧸ S) :=
      TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun x =>
                Quotient.liftOn' b (fun q => S.mkQ (q • x)) (fun q₁ q₂ hq => by
                  change S.mkQ (q₁ • x) = S.mkQ (q₂ • x)
                  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
                  exact Submodule.smul_mem_smul
                    ((Submodule.quotientRel_def J).mp hq) Submodule.mem_top)
              map_add' := fun x y => by
                obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
                change S.mkQ (q • (x + y)) = S.mkQ (q • x) + S.mkQ (q • y)
                rw [smul_add, map_add]
              map_smul' := fun r x => by
                obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
                change S.mkQ (q • (r • x)) = r • S.mkQ (q • x)
                rw [smul_comm, map_smul] }
          map_add' := fun b₁ b₂ => LinearMap.ext fun x => by
            obtain ⟨q₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
            obtain ⟨q₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
            change S.mkQ ((q₁ + q₂) • x) = S.mkQ (q₁ • x) + S.mkQ (q₂ • x)
            rw [add_smul, map_add]
          map_smul' := fun r b => LinearMap.ext fun x => by
            obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
            change S.mkQ ((r * q) • x) = r • S.mkQ (q • x)
            rw [mul_smul, map_smul] }
    have h1 : S.mkQ m = 0 := by
      have := congrArg toQ h0
      rw [map_zero] at this
      change S.mkQ ((1 : Q) • m) = 0 at this
      rwa [one_smul] at this
    exact (Submodule.Quotient.mk_eq_zero S).mp h1

/-- Surjectivity of `M → (Q ⧸ J) ⊗[Q] M` on pure tensors gives the modulo-`J` condition. -/
lemma exists_sub_mem_smul_top_of_one_tmul_eq {Q M : Type u} [CommRing Q] [AddCommGroup M]
    [Module Q M] (J : Ideal Q) (m₁ m₂ : M)
    (h : (1 : Q ⧸ J) ⊗ₜ[Q] m₁ = (1 : Q ⧸ J) ⊗ₜ[Q] m₂) :
    m₁ - m₂ ∈ J • (⊤ : Submodule Q M) := by
  rw [mem_smul_top_iff_one_tmul_eq_zero, TensorProduct.tmul_sub, h, sub_self]

/-- Induced map on cotangent modules from `algebraMap P Q` with `IP.map ≤ IQ`. -/
noncomputable def cotangentMapOfLe {P Q : Type u} [CommRing P] [CommRing Q] [Algebra P Q]
    (IP : Ideal P) (IQ : Ideal Q) (hle : IP.map (algebraMap P Q) ≤ IQ) :
    IP.Cotangent →ₗ[P] IQ.Cotangent :=
  let raw : ↥IP →ₗ[P] IQ.Cotangent :=
    { toFun := fun x => IQ.toCotangent ⟨algebraMap P Q x.1, hle (Ideal.mem_map_of_mem _ x.2)⟩
      map_add' := fun x y => by
        rw [← map_add]; congr 1; ext; exact map_add (algebraMap P Q) x.1 y.1
      map_smul' := fun p x => by
        change IQ.toCotangent ⟨algebraMap P Q (p * x.1), _⟩ =
          p • IQ.toCotangent ⟨algebraMap P Q x.1, _⟩
        have h : (⟨algebraMap P Q (p * x.1),
            hle (Ideal.mem_map_of_mem _ (IP.mul_mem_left p x.2))⟩ : ↥IQ) =
            algebraMap P Q p • ⟨algebraMap P Q x.1, hle (Ideal.mem_map_of_mem _ x.2)⟩ :=
          Subtype.ext (map_mul (algebraMap P Q) p x.1)
        rw [h, map_smul, IsScalarTower.algebraMap_smul] }
  have hker : LinearMap.ker IP.toCotangent ≤ LinearMap.ker raw := by
    intro x hx
    rw [LinearMap.mem_ker, Ideal.toCotangent_eq_zero] at hx
    rw [LinearMap.mem_ker]
    change IQ.toCotangent ⟨algebraMap P Q x.1, _⟩ = 0
    rw [Ideal.toCotangent_eq_zero]
    have h1 : algebraMap P Q x.1 ∈ (IP ^ 2).map (algebraMap P Q) := Ideal.mem_map_of_mem _ hx
    rw [Ideal.map_pow] at h1
    change algebraMap P Q x.1 ∈ IQ ^ 2
    rw [sq] at h1 ⊢
    exact Ideal.mul_mono hle hle h1
  (Submodule.liftQ (LinearMap.ker IP.toCotangent) raw hker).comp
    (IP.toCotangent.quotKerEquivOfSurjective IP.toCotangent_surjective).symm.toLinearMap

@[simp]
lemma cotangentMapOfLe_toCotangent {P Q : Type u} [CommRing P] [CommRing Q] [Algebra P Q]
    (IP : Ideal P) (IQ : Ideal Q) (hle : IP.map (algebraMap P Q) ≤ IQ) (x : ↥IP) :
    cotangentMapOfLe IP IQ hle (IP.toCotangent x) =
      IQ.toCotangent ⟨algebraMap P Q x.1, hle (Ideal.mem_map_of_mem _ x.2)⟩ := by
  unfold cotangentMapOfLe
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h1 : (IP.toCotangent.quotKerEquivOfSurjective IP.toCotangent_surjective).symm
      (IP.toCotangent x) = Submodule.Quotient.mk x := by
    apply (IP.toCotangent.quotKerEquivOfSurjective IP.toCotangent_surjective).injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  rw [h1]; rfl

/-- Induced map `P ⧸ IP →ₐ[R] Q ⧸ IQ` when `IP.map (algebraMap P Q) ≤ IQ`. -/
def quotientAlgHomOfLe {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    (IP : Ideal P) (IQ : Ideal Q) (hle : IP.map (algebraMap P Q) ≤ IQ) :
    (P ⧸ IP) →ₐ[R] (Q ⧸ IQ) :=
  Ideal.Quotient.liftₐ IP ((Ideal.Quotient.mkₐ R IQ).comp (IsScalarTower.toAlgHom R P Q))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ ha)))

/-- Lift a ring homomorphism `f : Q →+* T` to `Localization.Away g →+* T` whenever
`IsUnit (f g)`. -/
noncomputable def liftLocalizationAway {Q T : Type u} [CommRing Q] [CommRing T]
    (g : Q) (f : Q →+* T) (hg : IsUnit (f g)) : Localization.Away g →+* T :=
  IsLocalization.lift (M := Submonoid.powers g) (g := f) (fun s => by
    obtain ⟨k, hk⟩ := s.2
    have hk' : g ^ k = (s : Q) := hk
    rw [← hk', map_pow]
    exact hg.pow k)

@[simp]
lemma liftLocalizationAway_algebraMap {Q T : Type u} [CommRing Q] [CommRing T]
    (g : Q) (f : Q →+* T) (hg : IsUnit (f g)) (q : Q) :
    liftLocalizationAway g f hg (algebraMap Q (Localization.Away g) q) = f q :=
  IsLocalization.lift_eq (M := Submonoid.powers g) _ q

/-- Localization away from `g` with `g - 1 ∈ IQ` induces a bijection `Q ⧸ IQ → Q_g ⧸ IQ_g`. -/
lemma bijective_quotient_localization_away {Q : Type u} [CommRing Q] (IQ : Ideal Q)
    (g : Q) (hg : g - 1 ∈ IQ) :
    Function.Bijective
      (Ideal.Quotient.lift IQ
        ((Ideal.Quotient.mk (IQ.map (algebraMap Q (Localization.Away g)))).comp
          (algebraMap Q (Localization.Away g)))
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))) := by
  have hg_one : Ideal.Quotient.mk IQ g = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk IQ), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hg
  have hg_unit : IsUnit (Ideal.Quotient.mk IQ g) := hg_one.symm ▸ isUnit_one
  let liftInv : Localization.Away g →+* Q ⧸ IQ :=
    liftLocalizationAway g (Ideal.Quotient.mk IQ) hg_unit
  have hker : IQ.map (algebraMap Q (Localization.Away g)) ≤ RingHom.ker liftInv := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change liftInv (algebraMap Q (Localization.Away g) a) = 0
    rw [liftLocalizationAway_algebraMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let invMap : Localization.Away g ⧸ IQ.map (algebraMap Q (Localization.Away g)) →+* Q ⧸ IQ :=
    Ideal.Quotient.lift _ liftInv (fun _ hx => RingHom.mem_ker.mp (hker hx))
  let fwd := Ideal.Quotient.lift IQ
    ((Ideal.Quotient.mk (IQ.map (algebraMap Q (Localization.Away g)))).comp
      (algebraMap Q (Localization.Away g)))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have hleft : Function.LeftInverse invMap fwd := by
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change liftInv (algebraMap Q (Localization.Away g) q) = Ideal.Quotient.mk IQ q
    exact liftLocalizationAway_algebraMap g (Ideal.Quotient.mk IQ) hg_unit q
  have hright : Function.RightInverse invMap fwd := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, ⟨s, k, hk⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g) z
    have hk' : g ^ k = s := hk
    have hmul : z * algebraMap Q (Localization.Away g) (g ^ k) =
        algebraMap Q (Localization.Away g) a := by rw [hk']; exact hs
    have hmg : Ideal.Quotient.mk (IQ.map (algebraMap Q (Localization.Away g)))
        (algebraMap Q (Localization.Away g) g) = 1 := by
      have : algebraMap Q (Localization.Away g) g - 1 =
          algebraMap Q (Localization.Away g) (g - 1) := by rw [map_sub, map_one]
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, this]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg)
    have hlift_z : liftInv z = Ideal.Quotient.mk IQ a := by
      have h1 := congrArg liftInv hmul
      rw [map_mul, liftLocalizationAway_algebraMap, liftLocalizationAway_algebraMap,
        map_pow, hg_one, one_pow, mul_one] at h1
      exact h1
    change fwd (liftInv z) = Ideal.Quotient.mk _ z
    rw [hlift_z]
    change Ideal.Quotient.mk _ (algebraMap Q (Localization.Away g) a) = Ideal.Quotient.mk _ z
    rw [← hmul, map_mul, map_pow, map_pow, hmg, one_pow, mul_one]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Transport quotient-lift bijectivity along an equality of target ideals. -/
lemma bijective_quotient_lift_of_eq {A C : Type u} [CommRing A] [CommRing C]
    (I : Ideal A) (f : A →+* C) {J : Ideal C} (hJ : I.map f = J)
    (h : Function.Bijective
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f)
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ▸ Ideal.mem_map_of_mem f ha)))) :
    Function.Bijective
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map f)).comp f)
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f ha))) := by
  subst hJ
  exact h

/-- Diamond-free wrapper giving `Q` a `P`-algebra structure via `f : P →+* Q`. -/
def AlgViaRing {P Q : Type u} [CommRing P] [CommRing Q] (_f : P →+* Q) : Type u := Q

namespace AlgViaRing
variable {P Q : Type u} [CommRing P] [CommRing Q] (f : P →+* Q)
instance instCommRing : CommRing (AlgViaRing f) := inferInstanceAs (CommRing Q)
instance instAlgebra : Algebra P (AlgViaRing f) := f.toAlgebra
end AlgViaRing

/-- `RingHom.Etale` from `Algebra.Etale` regardless of definitional `Algebra` instance. -/
lemma ringHom_etale_algebraMap {P Q : Type u} [CommRing P] [CommRing Q] [Algebra P Q]
    [Algebra.Etale P Q] : RingHom.Etale (algebraMap P Q) := by
  let e : Q ≃ₐ[P] AlgViaRing (algebraMap P Q) :=
    { toRingEquiv := RingEquiv.refl Q
      commutes' := fun _ => rfl }
  have h : Algebra.Etale P (AlgViaRing (algebraMap P Q)) := Algebra.Etale.of_equiv e
  exact h

/-- Equivalence of cotangent modules induced by inverse ring homomorphisms preserving ideals. -/
noncomputable def cotangentEquivOfRingHoms {Q₁ Q₂ : Type u} [CommRing Q₁] [CommRing Q₂]
    (f : Q₁ →+* Q₂) (g : Q₂ →+* Q₁) (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (J₁ : Ideal Q₁) (J₂ : Ideal Q₂) (hJ : J₁.map f = J₂) :
    J₁.Cotangent ≃+ J₂.Cotangent := by
  letI alg12 : Algebra Q₁ Q₂ := f.toAlgebra
  letI alg21 : Algebra Q₂ Q₁ := g.toAlgebra
  have hle12 : J₁.map (algebraMap Q₁ Q₂) ≤ J₂ := hJ.le
  have hle21 : J₂.map (algebraMap Q₂ Q₁) ≤ J₁ := by
    rw [← hJ, Ideal.map_map]
    have hcomp : (algebraMap Q₂ Q₁).comp f = RingHom.id Q₁ := RingHom.ext hfg
    rw [hcomp, Ideal.map_id]
  let fwd := cotangentMapOfLe J₁ J₂ hle12
  let bwd := cotangentMapOfLe J₂ J₁ hle21
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := J₁.toCotangent_surjective c
        rw [cotangentMapOfLe_toCotangent, cotangentMapOfLe_toCotangent]
        congr 1; ext; exact hfg x.1
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := J₂.toCotangent_surjective c
        rw [cotangentMapOfLe_toCotangent, cotangentMapOfLe_toCotangent]
        congr 1; ext; exact hgf x.1
      map_add' := fwd.map_add }

lemma cotangentEquivOfRingHoms_toCotangent {Q₁ Q₂ : Type u} [CommRing Q₁] [CommRing Q₂]
    (f : Q₁ →+* Q₂) (g : Q₂ →+* Q₁) (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (J₁ : Ideal Q₁) (J₂ : Ideal Q₂) (hJ : J₁.map f = J₂) (x : ↥J₁) :
    cotangentEquivOfRingHoms f g hfg hgf J₁ J₂ hJ (J₁.toCotangent x) =
      J₂.toCotangent ⟨f x.1, hJ ▸ Ideal.mem_map_of_mem f x.2⟩ := by
  let _alg12 : Algebra Q₁ Q₂ := f.toAlgebra
  change cotangentMapOfLe J₁ J₂ hJ.le (J₁.toCotangent x) = _
  exact cotangentMapOfLe_toCotangent J₁ J₂ hJ.le x

/-- Composition of `RingHom.Etale` morphisms. -/
lemma ringHom_etale_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} (hf : RingHom.Etale f) (hg : RingHom.Etale g) :
    RingHom.Etale (g.comp f) := by
  let _algAB : Algebra A B := f.toAlgebra
  let _algBC : Algebra B C := g.toAlgebra
  let _algAC : Algebra A C := (g.comp f).toAlgebra
  have _tABC : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _etAB : Algebra.Etale A B := hf
  have _etBC : Algebra.Etale B C := hg
  exact Algebra.Etale.comp A B C

/-- Functorial equivalence on Kähler differentials induced by an `R`-algebra equivalence. -/
noncomputable def kaehlerEquivOfAlgEquiv {R B₁ B₂ : Type u} [CommRing R] [CommRing B₁]
    [CommRing B₂] [Algebra R B₁] [Algebra R B₂] (e : B₁ ≃ₐ[R] B₂) :
    Ω[B₁⁄R] ≃ₗ[R] Ω[B₂⁄R] := by
  letI alg12 : Algebra B₁ B₂ := e.toRingHom.toAlgebra
  haveI : IsScalarTower R B₁ B₂ := IsScalarTower.of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  letI alg21 : Algebra B₂ B₁ := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower R B₂ B₁ :=
    IsScalarTower.of_algebraMap_eq' e.symm.toAlgHom.comp_algebraMap.symm
  let fwd : Ω[B₁⁄R] →ₗ[B₁] Ω[B₂⁄R] := KaehlerDifferential.map R R B₁ B₂
  let bwd : Ω[B₂⁄R] →ₗ[B₂] Ω[B₁⁄R] := KaehlerDifferential.map R R B₂ B₁
  have hleft : ∀ ω : Ω[B₁⁄R], bwd (fwd ω) = ω := by
    let compL : Ω[B₁⁄R] →ₗ[B₁] Ω[B₁⁄R] :=
      { toFun := fun ω => bwd (fwd ω)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun b x => by
          rw [fwd.map_smul]
          change bwd (e b • fwd x) = b • bwd (fwd x)
          rw [bwd.map_smul]
          change e.symm (e b) • bwd (fwd x) = _
          rw [e.symm_apply_apply] }
    have hL : compL = LinearMap.id := by
      ext b
      change bwd (fwd (KaehlerDifferential.D R B₁ b)) = KaehlerDifferential.D R B₁ b
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D R B₁ (e.symm (e b)) = _
      rw [e.symm_apply_apply]
    exact fun ω => LinearMap.congr_fun hL ω
  have hright : ∀ ω : Ω[B₂⁄R], fwd (bwd ω) = ω := by
    let compR : Ω[B₂⁄R] →ₗ[B₂] Ω[B₂⁄R] :=
      { toFun := fun ω => fwd (bwd ω)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun b x => by
          rw [bwd.map_smul]
          change fwd (e.symm b • bwd x) = b • fwd (bwd x)
          rw [fwd.map_smul]
          change e (e.symm b) • fwd (bwd x) = _
          rw [e.apply_symm_apply] }
    have hR : compR = LinearMap.id := by
      ext b
      change fwd (bwd (KaehlerDifferential.D R B₂ b)) = KaehlerDifferential.D R B₂ b
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D R B₂ (e (e.symm b)) = _
      rw [e.apply_symm_apply]
    exact fun ω => LinearMap.congr_fun hR ω
  exact LinearEquiv.ofLinearMap (fwd.restrictScalars R) (bwd.restrictScalars R)
    (LinearMap.ext hright) (LinearMap.ext hleft)

lemma kaehlerEquivOfAlgEquiv_smul_D {R B₁ B₂ : Type u} [CommRing R] [CommRing B₁]
    [CommRing B₂] [Algebra R B₁] [Algebra R B₂] (e : B₁ ≃ₐ[R] B₂) (b₁ b₂ : B₁) :
    kaehlerEquivOfAlgEquiv e (b₁ • KaehlerDifferential.D R B₁ b₂) =
      e b₁ • KaehlerDifferential.D R B₂ (e b₂) := by
  let _alg12 : Algebra B₁ B₂ := e.toRingHom.toAlgebra
  have _ : IsScalarTower R B₁ B₂ := IsScalarTower.of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  change KaehlerDifferential.map R R B₁ B₂ (b₁ • KaehlerDifferential.D R B₁ b₂) = _
  rw [LinearMap.map_smul, KaehlerDifferential.map_D]
  rfl

/-- Shared key lemma: if `P` and `Q` are smooth over `R`, `IP ≤ IQ` with `IQ.FG`,
`P ⧸ IP → Q ⧸ IQ` bijective (and smooth over `R`), and `IP.Cotangent → IQ.Cotangent`
bijective, then there exists `g ∈ 1 + IQ` such that `P → Q_g` is étale and `IP Q_g = IQ Q_g`. -/
theorem exists_etale_nbhd_map_from_cotangent_iso
    (R P Q : Type u) [CommRing R] [CommRing P] [CommRing Q]
    [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Algebra.Smooth R P] [Algebra.Smooth R Q]
    (IP : Ideal P) (IQ : Ideal Q) [Algebra.Smooth R (P ⧸ IP)]
    (hIQ_fg : IQ.FG)
    (hle : IP.map (algebraMap P Q) ≤ IQ)
    (hquot_bij : Function.Bijective (quotientAlgHomOfLe (R := R) IP IQ hle))
    (hcot_bij : Function.Bijective (cotangentMapOfLe IP IQ hle)) :
    ∃ g : Q, g - 1 ∈ IQ ∧
      Algebra.Etale P (Localization.Away g) ∧
      IP.map (algebraMap P (Localization.Away g)) =
        IQ.map (algebraMap Q (Localization.Away g)) := by
  let eQuot : (P ⧸ IP) ≃ₐ[R] (Q ⧸ IQ) := AlgEquiv.ofBijective _ hquot_bij
  have _smoothQquot : Algebra.Smooth R (Q ⧸ IQ) := Algebra.Smooth.of_equiv eQuot
  have heQuot_smul : ∀ (p : P) (b : P ⧸ IP), eQuot (p • b) = p • eQuot b := by
    intro p b
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    rfl
  let Φ : ((P ⧸ IP) ⊗[P] Ω[P⁄R]) →ₗ[P] ((Q ⧸ IQ) ⊗[Q] Ω[Q⁄R]) :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun η => eQuot b ⊗ₜ[Q] KaehlerDifferential.map R R P Q η
            map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun p x => by
              rw [map_smul, ← IsScalarTower.algebraMap_smul Q p, ← TensorProduct.smul_tmul,
                IsScalarTower.algebraMap_smul Q p, TensorProduct.smul_tmul']
              rfl }
        map_add' := fun b₁ b₂ => LinearMap.ext fun η => by
          change eQuot (b₁ + b₂) ⊗ₜ[Q] KaehlerDifferential.map R R P Q η =
            eQuot b₁ ⊗ₜ[Q] KaehlerDifferential.map R R P Q η +
            eQuot b₂ ⊗ₜ[Q] KaehlerDifferential.map R R P Q η
          rw [map_add, TensorProduct.add_tmul]
        map_smul' := fun p b => LinearMap.ext fun η => by
          change eQuot (p • b) ⊗ₜ[Q] KaehlerDifferential.map R R P Q η =
            p • (eQuot b ⊗ₜ[Q] KaehlerDifferential.map R R P Q η)
          rw [heQuot_smul, TensorProduct.smul_tmul'] }
  have hΦ_conormal : ∀ c : IP.Cotangent,
      Φ (conormalMap R P IP c) = conormalMap R Q IQ (cotangentMapOfLe IP IQ hle c) := by
    intro c
    obtain ⟨x, rfl⟩ := IP.toCotangent_surjective c
    rw [conormalMap_toCotangent, cotangentMapOfLe_toCotangent, conormalMap_toCotangent]
    change eQuot 1 ⊗ₜ[Q] KaehlerDifferential.map R R P Q (KaehlerDifferential.D R P x.1) = _
    rw [map_one, KaehlerDifferential.map_D]
  let eΩ : Ω[P ⧸ IP⁄R] ≃ₗ[R] Ω[Q ⧸ IQ⁄R] := kaehlerEquivOfAlgEquiv eQuot
  have heΩ_smul : ∀ (b : P ⧸ IP) (ω : Ω[P ⧸ IP⁄R]), eΩ (b • ω) = eQuot b • eΩ ω := by
    intro b ω
    let _alg12 : Algebra (P ⧸ IP) (Q ⧸ IQ) := eQuot.toRingHom.toAlgebra
    have _t12 : IsScalarTower R (P ⧸ IP) (Q ⧸ IQ) :=
      IsScalarTower.of_algebraMap_eq' eQuot.toAlgHom.comp_algebraMap.symm
    change KaehlerDifferential.map R R (P ⧸ IP) (Q ⧸ IQ) (b • ω) =
      eQuot b • KaehlerDifferential.map R R (P ⧸ IP) (Q ⧸ IQ) ω
    rw [LinearMap.map_smul]
    rfl
  have hΦ_quot : ∀ z : (P ⧸ IP) ⊗[P] Ω[P⁄R],
      KaehlerDifferential.mapBaseChange R Q (Q ⧸ IQ) (Φ z) =
        eΩ (KaehlerDifferential.mapBaseChange R P (P ⧸ IP) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b η =>
      let L₁ : Ω[P⁄R] →ₗ[P] Ω[Q ⧸ IQ⁄R] :=
        { toFun := fun w => KaehlerDifferential.mapBaseChange R Q (Q ⧸ IQ) (Φ (b ⊗ₜ[P] w))
          map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add, map_add]
          map_smul' := fun p x => by
            rw [TensorProduct.tmul_smul, map_smul,
              ← IsScalarTower.algebraMap_smul (R := P) (Q ⧸ IQ) p, map_smul,
              IsScalarTower.algebraMap_smul (R := P) (Q ⧸ IQ) p]
            rfl }
      let L₂ : Ω[P⁄R] →ₗ[P] Ω[Q ⧸ IQ⁄R] :=
        { toFun := fun w => eΩ (KaehlerDifferential.mapBaseChange R P (P ⧸ IP) (b ⊗ₜ[P] w))
          map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add, map_add]
          map_smul' := fun p x => by
            rw [TensorProduct.tmul_smul,
              ← IsScalarTower.algebraMap_smul (R := P) (P ⧸ IP) p, map_smul, heΩ_smul]
            have hp : eQuot (Ideal.Quotient.mk IP p) = algebraMap P (Q ⧸ IQ) p :=
              (IsScalarTower.algebraMap_apply P Q (Q ⧸ IQ) p).symm
            change eQuot (Ideal.Quotient.mk IP p) • _ = _
            rw [hp, IsScalarTower.algebraMap_smul (R := P) (Q ⧸ IQ) p]
            rfl }
      have hL : L₁ = L₂ := by
        ext p
        change KaehlerDifferential.mapBaseChange R Q (Q ⧸ IQ)
            (eQuot b ⊗ₜ[Q] KaehlerDifferential.map R R P Q (KaehlerDifferential.D R P p)) =
          eΩ (KaehlerDifferential.mapBaseChange R P (P ⧸ IP)
            (b ⊗ₜ[P] KaehlerDifferential.D R P p))
        rw [KaehlerDifferential.map_D, KaehlerDifferential.mapBaseChange_tmul,
          KaehlerDifferential.map_D, KaehlerDifferential.mapBaseChange_tmul,
          KaehlerDifferential.map_D, kaehlerEquivOfAlgEquiv_smul_D]
        rfl
      exact LinearMap.congr_fun hL η
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hΦ_bij : Function.Bijective Φ := by
    obtain ⟨rP, hrP⟩ := exists_conormal_retraction R P IP
    obtain ⟨rQ, hrQ⟩ := exists_conormal_retraction R Q IQ
    have hconQ_inj : Function.Injective (conormalMap R Q IQ) :=
      Function.LeftInverse.injective (fun c => LinearMap.congr_fun hrQ c)
    constructor
    · intro z₁ z₂ h12
      have hz : Φ (z₁ - z₂) = 0 := by rw [map_sub, h12, sub_self]
      have hmb : KaehlerDifferential.mapBaseChange R P (P ⧸ IP) (z₁ - z₂) = 0 := by
        have h0 := congrArg (KaehlerDifferential.mapBaseChange R Q (Q ⧸ IQ)) hz
        rw [hΦ_quot, map_zero] at h0
        exact eΩ.injective (h0.trans (map_zero _).symm)
      have hmem : z₁ - z₂ ∈ LinearMap.range (conormalMap R P IP) := by
        rw [← ker_mapBaseChange_quotient_eq_range_conormalMap]; exact hmb
      obtain ⟨c, hc⟩ := hmem
      rw [← hc, hΦ_conormal] at hz
      have hcot0 : cotangentMapOfLe IP IQ hle c = 0 := hconQ_inj (hz.trans (map_zero _).symm)
      have hc0 : c = 0 := hcot_bij.1 (hcot0.trans (map_zero _).symm)
      rw [hc0, map_zero] at hc
      exact sub_eq_zero.mp hc.symm
    · intro w
      let ωP := eΩ.symm (KaehlerDifferential.mapBaseChange R Q (Q ⧸ IQ) w)
      obtain ⟨z₀, hz₀⟩ := KaehlerDifferential.mapBaseChange_surjective R P (P ⧸ IP)
        Ideal.Quotient.mk_surjective ωP
      have hdiff : w - Φ z₀ ∈ LinearMap.ker (KaehlerDifferential.mapBaseChange R Q (Q ⧸ IQ)) := by
        rw [LinearMap.mem_ker, map_sub, hΦ_quot, hz₀, eΩ.apply_symm_apply, sub_self]
      rw [ker_mapBaseChange_quotient_eq_range_conormalMap] at hdiff
      obtain ⟨cQ, hcQ⟩ := hdiff
      obtain ⟨cP, rfl⟩ := hcot_bij.2 cQ
      refine ⟨z₀ + conormalMap R P IP cP, ?_⟩
      rw [map_add, hΦ_conormal, hcQ, add_sub_cancel]
  let proj : (Q ⊗[P] Ω[P⁄R]) →ₗ[P] ((P ⧸ IP) ⊗[P] Ω[P⁄R]) :=
    TensorProduct.lift
      { toFun := fun q =>
          { toFun := fun η => eQuot.symm (Ideal.Quotient.mk IQ q) ⊗ₜ[P] η
            map_add' := fun x y => TensorProduct.tmul_add _ _ _
            map_smul' := fun p x => by
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
              rfl }
        map_add' := fun q₁ q₂ => LinearMap.ext fun η => by
          change eQuot.symm (Ideal.Quotient.mk IQ (q₁ + q₂)) ⊗ₜ[P] η =
            eQuot.symm (Ideal.Quotient.mk IQ q₁) ⊗ₜ[P] η +
            eQuot.symm (Ideal.Quotient.mk IQ q₂) ⊗ₜ[P] η
          rw [map_add, map_add, TensorProduct.add_tmul]
        map_smul' := fun p q => LinearMap.ext fun η => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [Algebra.smul_def, map_mul, map_mul]
          have hp : eQuot.symm (Ideal.Quotient.mk IQ (algebraMap P Q p)) =
              Ideal.Quotient.mk IP p := by
            apply eQuot.injective
            rw [eQuot.apply_symm_apply]
            rfl
          rw [hp]
          change (algebraMap P (P ⧸ IP) p * _) ⊗ₜ[P] η = _
          rw [← Algebra.smul_def, TensorProduct.smul_tmul'] }
  have hΦ_proj : ∀ x : Q ⊗[P] Ω[P⁄R],
      Φ (proj x) = (1 : Q ⧸ IQ) ⊗ₜ[Q] KaehlerDifferential.mapBaseChange R P Q x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q η =>
      simp only [proj, Φ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        KaehlerDifferential.mapBaseChange_tmul]
      rw [eQuot.apply_symm_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
  have hsurj_mod : ∀ ω : Ω[Q⁄R], ∃ x : Q ⊗[P] Ω[P⁄R],
      ω - KaehlerDifferential.mapBaseChange R P Q x ∈ IQ • (⊤ : Submodule Q Ω[Q⁄R]) := by
    intro ω
    obtain ⟨z, hz⟩ := hΦ_bij.2 ((1 : Q ⧸ IQ) ⊗ₜ[Q] ω)
    have hproj_surj : Function.Surjective proj := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | tmul b η =>
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (eQuot b)
        refine ⟨q ⊗ₜ[P] η, ?_⟩
        change eQuot.symm (Ideal.Quotient.mk IQ q) ⊗ₜ[P] η = b ⊗ₜ[P] η
        rw [hq, eQuot.symm_apply_apply]
      | add u₁ u₂ h₁ h₂ =>
        obtain ⟨x₁, hx₁⟩ := h₁
        obtain ⟨x₂, hx₂⟩ := h₂
        exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    obtain ⟨x, rfl⟩ := hproj_surj z
    refine ⟨x, ?_⟩
    apply exists_sub_mem_smul_top_of_one_tmul_eq IQ
    rw [← hΦ_proj x, hz]
  have hinj_mod : ∀ x : Q ⊗[P] Ω[P⁄R],
      KaehlerDifferential.mapBaseChange R P Q x ∈ IQ • (⊤ : Submodule Q Ω[Q⁄R]) →
      x ∈ IQ • (⊤ : Submodule Q (Q ⊗[P] Ω[P⁄R])) := by
    intro x hx
    rw [mem_smul_top_iff_one_tmul_eq_zero] at hx ⊢
    rw [← hΦ_proj x] at hx
    have hpx : proj x = 0 := hΦ_bij.1 (hx.trans (map_zero _).symm)
    let back : ((P ⧸ IP) ⊗[P] Ω[P⁄R]) →ₗ[P] ((Q ⧸ IQ) ⊗[Q] (Q ⊗[P] Ω[P⁄R])) :=
      TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun η => eQuot b ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η)
              map_add' := fun y₁ y₂ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
              map_smul' := fun p y => by
                rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul Q p,
                  ← TensorProduct.smul_tmul, IsScalarTower.algebraMap_smul Q p,
                  TensorProduct.smul_tmul']
                rfl }
          map_add' := fun b₁ b₂ => LinearMap.ext fun η => by
            change eQuot (b₁ + b₂) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η) =
              eQuot b₁ ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η) + eQuot b₂ ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η)
            rw [map_add, TensorProduct.add_tmul]
          map_smul' := fun p b => LinearMap.ext fun η => by
            change eQuot (p • b) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η) =
              p • (eQuot b ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η))
            rw [heQuot_smul, TensorProduct.smul_tmul'] }
    have hback_proj : ∀ y : Q ⊗[P] Ω[P⁄R], back (proj y) = (1 : Q ⧸ IQ) ⊗ₜ[Q] y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul q η =>
        change eQuot (eQuot.symm (Ideal.Quotient.mk IQ q)) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[P] η) =
          (1 : Q ⧸ IQ) ⊗ₜ[Q] (q ⊗ₜ[P] η)
        rw [eQuot.apply_symm_apply, show q ⊗ₜ[P] η = q • ((1 : Q) ⊗ₜ[P] η) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
        rfl
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
    rw [← hback_proj x, hpx, map_zero]
  obtain ⟨g₁, hg₁, het₁⟩ := nakayama_etale_locus R P Q IQ hsurj_mod hinj_mod
  let L : Ideal Q := IP.map (algebraMap P Q)
  let subL : Submodule Q ↥IQ := Submodule.comap IQ.subtype L
  let Qmod := ↥IQ ⧸ subL
  have hQmod_fg : (⊤ : Submodule Q Qmod).FG := by
    have _ : Module.Finite Q ↥IQ := Module.Finite.iff_fg.mpr hIQ_fg
    have _ : Module.Finite Q Qmod := Module.Finite.quotient Q subL
    exact Module.Finite.fg_top
  have hQmod_le : (⊤ : Submodule Q Qmod) ≤ IQ • (⊤ : Submodule Q Qmod) := by
    intro u _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective subL u
    obtain ⟨cP, hcP⟩ := hcot_bij.2 (IQ.toCotangent x)
    obtain ⟨y, rfl⟩ := IP.toCotangent_surjective cP
    rw [cotangentMapOfLe_toCotangent] at hcP
    have hdiff : x.1 - algebraMap P Q y.1 ∈ IQ ^ 2 := by
      rw [← Ideal.toCotangent_eq_zero IQ ⟨x.1 - algebraMap P Q y.1,
        IQ.sub_mem x.2 (hle (Ideal.mem_map_of_mem _ y.2))⟩]
      have hsub : (⟨x.1 - algebraMap P Q y.1,
          IQ.sub_mem x.2 (hle (Ideal.mem_map_of_mem _ y.2))⟩ : ↥IQ) =
          x - ⟨algebraMap P Q y.1, hle (Ideal.mem_map_of_mem _ y.2)⟩ := rfl
      rw [hsub, map_sub, hcP, sub_self]
    let d : ↥IQ := ⟨x.1 - algebraMap P Q y.1, IQ.sub_mem x.2 (hle (Ideal.mem_map_of_mem _ y.2))⟩
    have hmk_eq : Submodule.Quotient.mk (p := subL) x = Submodule.Quotient.mk (p := subL) d := by
      rw [Submodule.Quotient.eq]
      change x.1 - (x.1 - algebraMap P Q y.1) ∈ L
      rw [sub_sub_cancel]
      exact Ideal.mem_map_of_mem _ y.2
    rw [hmk_eq]
    have hd_mem : d ∈ IQ • (⊤ : Submodule Q ↥IQ) := by
      rw [sq] at hdiff
      have hlift : ∀ z : Q, z ∈ IQ * IQ → ∃ hz : z ∈ IQ,
          (⟨z, hz⟩ : ↥IQ) ∈ IQ • (⊤ : Submodule Q ↥IQ) := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          refine ⟨IQ.mul_mem_left a hb, ?_⟩
          have heq : (⟨a * b, IQ.mul_mem_left a hb⟩ : ↥IQ) = a • ⟨b, hb⟩ := rfl
          rw [heq]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · intro a b ha hb
          obtain ⟨ha', ha_mem⟩ := ha
          obtain ⟨hb', hb_mem⟩ := hb
          refine ⟨IQ.add_mem ha' hb', ?_⟩
          have heq : (⟨a + b, IQ.add_mem ha' hb'⟩ : ↥IQ) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
          rw [heq]
          exact Submodule.add_mem _ ha_mem hb_mem
      obtain ⟨_, hd'⟩ := hlift d.1 hdiff
      exact hd'
    have hmap : subL.mkQ d ∈ Submodule.map subL.mkQ (IQ • (⊤ : Submodule Q ↥IQ)) :=
      Submodule.mem_map_of_mem hd_mem
    rw [Submodule.map_smul''] at hmap
    exact (Submodule.smul_mono le_rfl (le_top : _ ≤ (⊤ : Submodule Q Qmod))) hmap
  obtain ⟨g₂, hg₂, hg₂_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul IQ (⊤ : Submodule Q Qmod)
      hQmod_fg hQmod_le
  have hg₂_mem : ∀ x ∈ IQ, g₂ * x ∈ L := by
    intro x hx
    have h0 := hg₂_ann (Submodule.Quotient.mk ⟨x, hx⟩) trivial
    rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero subL)] at h0
    exact h0
  refine ⟨g₁ * g₂, ?_, ?_, ?_⟩
  · have h1 : g₁ * g₂ - 1 = g₁ * (g₂ - 1) + (g₁ - 1) := by ring
    rw [h1]
    exact IQ.add_mem (IQ.mul_mem_left g₁ hg₂) hg₁
  · have hg₁_unit : IsUnit (algebraMap Q (Localization.Away (g₁ * g₂)) g₁) := by
      have hgu : IsUnit (algebraMap Q (Localization.Away (g₁ * g₂)) (g₁ * g₂)) :=
        IsLocalization.Away.algebraMap_isUnit (g₁ * g₂)
      rw [map_mul] at hgu
      exact isUnit_of_mul_isUnit_left hgu
    let f₁₂ : Localization.Away g₁ →ₐ[Q] Localization.Away (g₁ * g₂) :=
      { toRingHom := IsLocalization.Away.lift g₁ hg₁_unit
        commutes' := fun q => IsLocalization.lift_eq (M := Submonoid.powers g₁) _ q }
    let _algQ₁Q₂ : Algebra (Localization.Away g₁) (Localization.Away (g₁ * g₂)) :=
      f₁₂.toRingHom.toAlgebra
    have _towerQQ₁Q₂ : IsScalarTower Q (Localization.Away g₁) (Localization.Away (g₁ * g₂)) :=
      IsScalarTower.of_algebraMap_eq fun q => (f₁₂.commutes q).symm
    have _towerPQ₁Q₂ : IsScalarTower P (Localization.Away g₁) (Localization.Away (g₁ * g₂)) :=
      IsScalarTower.of_algebraMap_eq fun p => by
        change algebraMap Q (Localization.Away (g₁ * g₂)) (algebraMap P Q p) =
          f₁₂ (algebraMap Q (Localization.Away g₁) (algebraMap P Q p))
        exact (f₁₂.commutes _).symm
    have _etaleQQ₁ : Algebra.Etale Q (Localization.Away g₁) :=
      etale_of_isLocalization_away g₁ (Localization.Away g₁)
    have _etaleQQ₂ : Algebra.Etale Q (Localization.Away (g₁ * g₂)) :=
      etale_of_isLocalization_away (g₁ * g₂) (Localization.Away (g₁ * g₂))
    have _etaleQ₁Q₂ : Algebra.Etale (Localization.Away g₁) (Localization.Away (g₁ * g₂)) :=
      etale_of_etale_of_etale Q (Localization.Away g₁) (Localization.Away (g₁ * g₂))
    exact Algebra.Etale.comp P (Localization.Away g₁) (Localization.Away (g₁ * g₂))
  · apply le_antisymm
    · rw [IsScalarTower.algebraMap_eq P Q (Localization.Away (g₁ * g₂)), ← Ideal.map_map]
      exact Ideal.map_mono hle
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      have hg₂_unit : IsUnit (algebraMap Q (Localization.Away (g₁ * g₂)) g₂) := by
        have hgu : IsUnit (algebraMap Q (Localization.Away (g₁ * g₂)) (g₁ * g₂)) :=
          IsLocalization.Away.algebraMap_isUnit (g₁ * g₂)
        rw [map_mul] at hgu
        exact isUnit_of_mul_isUnit_right hgu
      obtain ⟨u, hu⟩ := hg₂_unit
      have hmul : algebraMap Q (Localization.Away (g₁ * g₂)) (g₂ * x) ∈
          IP.map (algebraMap P (Localization.Away (g₁ * g₂))) := by
        rw [IsScalarTower.algebraMap_eq P Q (Localization.Away (g₁ * g₂)), ← Ideal.map_map]
        exact Ideal.mem_map_of_mem _ (hg₂_mem x hx)
      have hEq : algebraMap Q (Localization.Away (g₁ * g₂)) x =
          (↑u⁻¹ : Localization.Away (g₁ * g₂)) *
            algebraMap Q (Localization.Away (g₁ * g₂)) (g₂ * x) := by
        rw [map_mul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [hEq]
      exact Ideal.mul_mem_left _ _ hmul

end CommonEtaleNeighborhood

section CommonNbhdConstruction

/-- If `C` is a finitely generated `B`-algebra with a `B`-algebra retraction `p : C →ₐ[B] B`,
then `RingHom.ker p.toRingHom` is a finitely generated ideal of `C`. -/
lemma fg_ker_of_retraction_of_finiteType {B C : Type u} [CommRing B] [CommRing C]
    [Algebra B C] [Algebra.FiniteType B C] (p : C →ₐ[B] B) :
    (RingHom.ker p.toRingHom).FG := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := B) (A := C)
  let G : Finset C := S.image (fun c => c - algebraMap B C (p c))
  refine ⟨G, ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨c, _, rfl⟩ := hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change p (c - algebraMap B C (p c)) = 0
    simp [p.commutes]
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hsub : ∀ z : C, z - algebraMap B C (p z) ∈ Ideal.span (G : Set C) := by
      let K := Ideal.span (G : Set C)
      have hmem_subalg : Algebra.adjoin B (S : Set C) ≤
          { carrier := {z : C | z - algebraMap B C (p z) ∈ K}
            mul_mem' := fun {a b} ha hb => by
              change a * b - algebraMap B C (p (a * b)) ∈ K
              rw [map_mul, map_mul]
              have hEq : a * b - algebraMap B C (p a) * algebraMap B C (p b) =
                  (a - algebraMap B C (p a)) * b +
                  algebraMap B C (p a) * (b - algebraMap B C (p b)) := by ring
              rw [hEq]
              exact K.add_mem (K.mul_mem_right b ha) (K.mul_mem_left _ hb)
            add_mem' := fun {a b} ha hb => by
              change a + b - algebraMap B C (p (a + b)) ∈ K
              rw [map_add, map_add, show a + b - (algebraMap B C (p a) + algebraMap B C (p b)) =
                (a - algebraMap B C (p a)) + (b - algebraMap B C (p b)) by ring]
              exact K.add_mem ha hb
            algebraMap_mem' := fun b => by
              change algebraMap B C b - algebraMap B C (p (algebraMap B C b)) ∈ K
              simp [p.commutes, K.zero_mem] } := by
        rw [Algebra.adjoin_le_iff]
        intro s hs
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
      intro z
      have hz : z ∈ Algebra.adjoin B (S : Set C) := hS.symm ▸ Algebra.mem_top
      exact hmem_subalg hz
    have h1 := hsub x
    change p x = 0 at hx
    rw [hx, map_zero, sub_zero] at h1
    exact h1

/-- Bijectivity of `cotangentMapOfLe` into `AlgVia Ψ` for
`Ψ : P →ₐ[R] SymmetricAlgebra B K₀.Cotangent` (over abstract `P`, `B`, `Ψ` to avoid `whnf`). -/
lemma bijective_cotangentMapOfLe_symAlg {R P B : Type u} [CommRing R] [CommRing P] [CommRing B]
    [Algebra R P] [Algebra R B] (K₀ : Ideal P) [Module B K₀.Cotangent]
    [Module Bᵐᵒᵖ K₀.Cotangent] [IsCentralScalar B K₀.Cotangent]
    [Algebra R (SymmetricAlgebra B K₀.Cotangent)]
    (Ψ : P →ₐ[R] SymmetricAlgebra B K₀.Cotangent)
    (hK₀ :
      K₀.map (algebraMap P (AlgVia (R := R) (P := P) (Q := SymmetricAlgebra B K₀.Cotangent) Ψ)) ≤
        (RingHom.ker (SymmetricAlgebra.lift (0 : K₀.Cotangent →ₗ[B] B)).toRingHom :
          Ideal (AlgVia (R := R) (P := P) (Q := SymmetricAlgebra B K₀.Cotangent) Ψ)))
    (hret : ∀ x : K₀,
      TrivSqZeroExt.snd (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom B K₀.Cotangent) (Ψ x.1)) =
        K₀.toCotangent x) :
    Function.Bijective (cotangentMapOfLe K₀
      (RingHom.ker (SymmetricAlgebra.lift (0 : K₀.Cotangent →ₗ[B] B)).toRingHom :
        Ideal (AlgVia (R := R) (P := P) (Q := SymmetricAlgebra B K₀.Cotangent) Ψ)) hK₀) := by
  let Q := AlgVia (R := R) (P := P) (Q := SymmetricAlgebra B K₀.Cotangent) Ψ
  let J₀ : Ideal (SymmetricAlgebra B K₀.Cotangent) :=
    RingHom.ker (SymmetricAlgebra.lift (0 : K₀.Cotangent →ₗ[B] B)).toRingHom
  let JQ : Ideal Q := J₀
  have hK₀' : K₀.map (algebraMap P Q) ≤ JQ := hK₀
  let eCot := symmetricAlgebraCotangentEquiv B K₀.Cotangent
  have hcomp : ∀ c : K₀.Cotangent, eCot (cotangentMapOfLe K₀ JQ hK₀' c) = c := by
    intro c
    obtain ⟨x, rfl⟩ := K₀.toCotangent_surjective c
    rw [cotangentMapOfLe_toCotangent]
    exact (symmetricAlgebraCotangentEquiv_toCotangent_eq_snd B K₀.Cotangent
      ⟨Ψ x.1, hK₀' (Ideal.mem_map_of_mem (algebraMap P Q) x.2)⟩).trans (hret x)
  have hcomp_eq : (eCot : JQ.Cotangent → K₀.Cotangent) ∘ cotangentMapOfLe K₀ JQ hK₀' = id :=
    funext hcomp
  have hbij_comp :
      Function.Bijective
        ((eCot : JQ.Cotangent → K₀.Cotangent) ∘ cotangentMapOfLe K₀ JQ hK₀') := by
    rw [hcomp_eq]; exact Function.bijective_id
  exact (eCot.bijective.of_comp_iff' _).mp hbij_comp

/-- Step A: For any smooth quotient `B = MvPolynomial (Fin n) R ⧸ K₀` over `R`, there is an
affine étale neighborhood `Sg` of `(MvPolynomial (Fin n) R, K₀)` equipped with an `R`-algebra
retraction `rS : B →ₐ[R] Sg` and projection `pS : Sg →ₐ[R] B` with `pS ∘ rS = id` and
`K₀.map _ = ker pS`. -/
lemma stepA_etale_retraction_for_polynomial_quotient
    (R : Type u) [CommRing R] (n : ℕ) (K₀ : Ideal (MvPolynomial (Fin n) R))
    [Algebra.Smooth R (MvPolynomial (Fin n) R ⧸ K₀)] :
    ∃ (Sg : Type u) (_ : CommRing Sg) (_ : Algebra R Sg)
      (ψ : MvPolynomial (Fin n) R →ₐ[R] Sg)
      (rS : (MvPolynomial (Fin n) R ⧸ K₀) →ₐ[R] Sg)
      (pS : Sg →ₐ[R] (MvPolynomial (Fin n) R ⧸ K₀)),
      RingHom.Etale ψ.toRingHom ∧
      pS.comp rS = AlgHom.id R _ ∧
      pS.comp ψ = Ideal.Quotient.mkₐ R K₀ ∧
      K₀.map ψ.toRingHom = RingHom.ker pS.toRingHom := by
  let P := MvPolynomial (Fin n) R
  have _smoothP : Algebra.Smooth R P := smooth_mvPolynomial R n
  obtain ⟨ret₀, hret₀⟩ := exists_conormal_retraction R P K₀
  obtain ⟨_projK₀, _finK₀⟩ := cotangent_projective_and_finite R P K₀
  let S₀ := SymmetricAlgebra (P ⧸ K₀) K₀.Cotangent
  let p₀ : S₀ →ₐ[P ⧸ K₀] (P ⧸ K₀) := SymmetricAlgebra.lift (0 : K₀.Cotangent →ₗ[P ⧸ K₀] P ⧸ K₀)
  let J₀ : Ideal S₀ := RingHom.ker p₀.toRingHom
  let _algRS₀ : Algebra R S₀ :=
    RingHom.toAlgebra ((algebraMap (P ⧸ K₀) S₀).comp (algebraMap R (P ⧸ K₀)))
  have _towerRBS₀ : IsScalarTower R (P ⧸ K₀) S₀ :=
    ⟨fun r b s => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
      change algebraMap (P ⧸ K₀) S₀ (Ideal.Quotient.mk K₀ (r • f)) * s =
        algebraMap (P ⧸ K₀) S₀ (algebraMap R (P ⧸ K₀) r) *
          (algebraMap (P ⧸ K₀) S₀ (Ideal.Quotient.mk K₀ f) * s)
      rw [Algebra.smul_def, map_mul, map_mul, mul_assoc]
      rfl⟩
  have _smoothBS₀ : Algebra.Smooth (P ⧸ K₀) S₀ :=
    smooth_symmetricAlgebra_of_finite_projective (P ⧸ K₀) K₀.Cotangent
  have _smoothRS₀ : Algebra.Smooth R S₀ := Algebra.Smooth.comp R (P ⧸ K₀) S₀
  let Ψ : P →ₐ[R] S₀ :=
    MvPolynomial.aeval (fun i : Fin n =>
      algebraMap (P ⧸ K₀) S₀ (Ideal.Quotient.mk K₀ (MvPolynomial.X i)) +
      SymmetricAlgebra.ι (P ⧸ K₀) K₀.Cotangent
        (ret₀ ((1 : P ⧸ K₀) ⊗ₜ[P] KaehlerDifferential.D R P (MvPolynomial.X i))))
  have hp₀Ψ : ∀ f : P, p₀ (Ψ f) = Ideal.Quotient.mk K₀ f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      have h1 : Ψ (MvPolynomial.C r) = algebraMap R S₀ r := MvPolynomial.aeval_C _ r
      rw [h1, IsScalarTower.algebraMap_apply R (P ⧸ K₀) S₀, p₀.commutes]
      rfl
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X f₁ i h₁ =>
      rw [map_mul, map_mul, map_mul, h₁]
      congr 1
      have hXi : Ψ (MvPolynomial.X i) =
          algebraMap (P ⧸ K₀) S₀ (Ideal.Quotient.mk K₀ (MvPolynomial.X i)) +
          SymmetricAlgebra.ι (P ⧸ K₀) K₀.Cotangent
            (ret₀ ((1 : P ⧸ K₀) ⊗ₜ[P] KaehlerDifferential.D R P (MvPolynomial.X i))) :=
        MvPolynomial.aeval_X _ i
      rw [hXi, map_add, p₀.commutes]
      change _ + SymmetricAlgebra.lift (0 : K₀.Cotangent →ₗ[P ⧸ K₀] P ⧸ K₀)
        (SymmetricAlgebra.ι (P ⧸ K₀) K₀.Cotangent _) = _
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
  -- Use diamond-free AlgVia Ψ!
  let Q := AlgVia (R := R) (P := P) (Q := S₀) Ψ
  have _smoothQ : Algebra.Smooth R Q := AlgVia.smooth Ψ
  let JQ : Ideal Q := J₀
  have hK₀J₀ : K₀.map (algebraMap P Q) ≤ JQ := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    change p₀ (Ψ f) = 0
    rw [hp₀Ψ f, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  have hquotA_bij : Function.Bijective (quotientAlgHomOfLe (R := R) K₀ JQ hK₀J₀) := by
    let invA : Q ⧸ JQ →+* P ⧸ K₀ :=
      Ideal.Quotient.lift JQ p₀.toRingHom (fun _ hx => RingHom.mem_ker.mp hx)
    have hleft : Function.LeftInverse invA (quotientAlgHomOfLe (R := R) K₀ JQ hK₀J₀) := by
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change p₀ (Ψ f) = Ideal.Quotient.mk K₀ f
      exact hp₀Ψ f
    have hright : Function.RightInverse invA (quotientAlgHomOfLe (R := R) K₀ JQ hK₀J₀) := by
      intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := K₀) (p₀ (AlgVia.equiv Ψ s))
      change quotientAlgHomOfLe (R := R) K₀ JQ hK₀J₀ (p₀ (AlgVia.equiv Ψ s)) =
        Ideal.Quotient.mk JQ s
      rw [← hf]
      change Ideal.Quotient.mk JQ (algebraMap P Q f) = Ideal.Quotient.mk JQ s
      rw [Ideal.Quotient.eq]
      change p₀ (Ψ f - AlgVia.equiv Ψ s) = 0
      rw [map_sub, hp₀Ψ f, hf, sub_self]
    exact ⟨hleft.injective, hright.surjective⟩
  have hcotA_bij : Function.Bijective (cotangentMapOfLe K₀ JQ hK₀J₀) := by
    let unopK₀ : (P ⧸ K₀)ᵐᵒᵖ →+* P ⧸ K₀ :=
      { toFun := MulOpposite.unop, map_one' := rfl, map_mul' := fun x y => mul_comm y.unop x.unop,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _modOpK₀ : Module (P ⧸ K₀)ᵐᵒᵖ K₀.Cotangent := Module.compHom K₀.Cotangent unopK₀
    have _centK₀ : IsCentralScalar (P ⧸ K₀) K₀.Cotangent := ⟨fun _ _ => rfl⟩
    let toTSZ : S₀ →ₐ[P ⧸ K₀] TrivSqZeroExt (P ⧸ K₀) K₀.Cotangent :=
      SymmetricAlgebra.lift (TrivSqZeroExt.inrHom (P ⧸ K₀) K₀.Cotangent)
    have htoTSZ_Ψ : ∀ f : P,
        toTSZ (Ψ f) = TrivSqZeroExt.inl (Ideal.Quotient.mk K₀ f) +
          TrivSqZeroExt.inr (ret₀ ((1 : P ⧸ K₀) ⊗ₜ[P] KaehlerDifferential.D R P f)) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C r =>
        have h1 : Ψ (MvPolynomial.C r) = algebraMap R S₀ r := MvPolynomial.aeval_C _ r
        rw [h1, IsScalarTower.algebraMap_apply R (P ⧸ K₀) S₀, toTSZ.commutes]
        have hD0 : KaehlerDifferential.D R P (MvPolynomial.C r) = 0 :=
          Derivation.map_algebraMap _ r
        rw [hD0, TensorProduct.tmul_zero, map_zero, TrivSqZeroExt.inr_zero, add_zero]
        rfl
      | add f₁ f₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂, map_add, map_add, TensorProduct.tmul_add, map_add,
          TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
        abel
      | mul_X f₁ i h₁ =>
        rw [map_mul, map_mul, h₁]
        have hXi : toTSZ (Ψ (MvPolynomial.X i)) =
            TrivSqZeroExt.inl (Ideal.Quotient.mk K₀ (MvPolynomial.X i)) +
            TrivSqZeroExt.inr (ret₀ ((1 : P ⧸ K₀) ⊗ₜ[P]
              KaehlerDifferential.D R P (MvPolynomial.X i))) := by
          rw [MvPolynomial.aeval_X, map_add, toTSZ.commutes]
          change TrivSqZeroExt.inl _ + SymmetricAlgebra.lift (TrivSqZeroExt.inrHom _ _)
            (SymmetricAlgebra.ι (P ⧸ K₀) K₀.Cotangent _) = _
          rw [SymmetricAlgebra.lift_ι_apply]
          rfl
        rw [hXi]
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, add_zero, zero_add, op_smul_eq_smul, Derivation.leibniz,
            TensorProduct.tmul_add, map_add]
          rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← ret₀.map_smul,
            ← ret₀.map_smul]
          congr 1
    exact bijective_cotangentMapOfLe_symAlg K₀ Ψ hK₀J₀ fun x => by
      change TrivSqZeroExt.snd (toTSZ (Ψ x.1)) = K₀.toCotangent x
      rw [htoTSZ_Ψ x.1, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, ← conormalMap_toCotangent R P K₀ x]
      exact LinearMap.congr_fun hret₀ (K₀.toCotangent x)
  obtain ⟨g, hg_mem, _etalePg, hK₀g_eq⟩ :=
    exists_etale_nbhd_map_from_cotangent_iso R P Q K₀ JQ
      (symmetricAlgebra_aug_fg (P ⧸ K₀) K₀.Cotangent) hK₀J₀ hquotA_bij hcotA_bij
  let Sg := Localization.Away g
  let p₀Q : Q →+* P ⧸ K₀ :=
    { toFun := p₀
      map_one' := p₀.map_one
      map_mul' := p₀.map_mul
      map_zero' := p₀.map_zero
      map_add' := p₀.map_add }
  let gSQ : S₀ →+* Q :=
    { toFun := (AlgVia.equiv Ψ).symm
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _ }
  have hp₀g : p₀Q g = 1 := by
    have h0 : p₀Q (g - 1) = 0 := RingHom.mem_ker.mp hg_mem
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  let pS_hom : Sg →+* P ⧸ K₀ :=
    liftLocalizationAway g p₀Q (hp₀g.symm ▸ isUnit_one)
  let pS : Sg →ₐ[R] (P ⧸ K₀) :=
    { toRingHom := pS_hom
      commutes' := fun r => by
        change pS_hom (algebraMap Q Sg (algebraMap R Q r)) = algebraMap R (P ⧸ K₀) r
        rw [liftLocalizationAway_algebraMap]
        exact p₀.commutes (algebraMap R (P ⧸ K₀) r) }
  let rS : (P ⧸ K₀) →ₐ[R] Sg :=
    { toRingHom := (algebraMap Q Sg).comp (gSQ.comp (algebraMap (P ⧸ K₀) S₀))
      commutes' := fun _ => rfl }
  refine ⟨Sg, inferInstance, inferInstance, IsScalarTower.toAlgHom R P Sg, rS, pS,
    ?_, ?_, ?_, ?_⟩
  · exact ringHom_etale_algebraMap (P := P) (Q := Sg)
  · ext b
    change pS_hom (algebraMap Q Sg (gSQ (algebraMap (P ⧸ K₀) S₀ b))) = b
    rw [liftLocalizationAway_algebraMap]
    exact p₀.commutes b
  · ext i
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_apply P Q Sg]
    change pS_hom (algebraMap Q Sg (algebraMap P Q (MvPolynomial.X i))) =
      Ideal.Quotient.mk K₀ (MvPolynomial.X i)
    rw [liftLocalizationAway_algebraMap]
    exact hp₀Ψ (MvPolynomial.X i)
  · change K₀.map (algebraMap P Sg) = RingHom.ker pS.toRingHom
    rw [hK₀g_eq]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change pS_hom (algebraMap Q Sg s) = 0
      rw [liftLocalizationAway_algebraMap]
      exact RingHom.mem_ker.mp hs
    · intro z hz
      rw [RingHom.mem_ker] at hz
      obtain ⟨⟨t, ⟨u, k, hk⟩⟩, ht⟩ := IsLocalization.surj (Submonoid.powers g) z
      have hk' : g ^ k = u := hk
      have hmul : z * algebraMap Q Sg (g ^ k) = algebraMap Q Sg t := by rw [hk']; exact ht
      have hp₀t : p₀Q t = 0 := by
        have h1 := congrArg pS_hom hmul
        rw [map_mul, liftLocalizationAway_algebraMap, liftLocalizationAway_algebraMap] at h1
        change pS z * p₀Q (g ^ k) = p₀Q t at h1
        rw [show pS z = 0 from hz, zero_mul] at h1
        exact h1.symm
      obtain ⟨v, hv⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Sg) g).pow k
      have hEq : z = (↑v⁻¹ : Sg) * algebraMap Q Sg t := by
        rw [← hmul, mul_comm (↑v⁻¹ : Sg), mul_assoc, map_pow, ← hv, Units.mul_inv, mul_one]
      rw [hEq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hp₀t))

/-- Step B: Every smooth closed embedding `Z = Spec(A ⧸ I) ↪ X = Spec(A)` admits an affine
étale neighborhood `C` of `(A, I)` with an `R`-algebra retraction `rC : A ⧸ I →ₐ[R] C`
and projection `pC : C →ₐ[R] A ⧸ I` such that `pC ∘ rC = id` and `I.map _ = ker pC`. -/
lemma stepB_etale_nbhd_with_retraction
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (I : Ideal A) [Algebra.Smooth R (A ⧸ I)] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (α : A →ₐ[R] C) (rC : (A ⧸ I) →ₐ[R] C) (pC : C →ₐ[R] (A ⧸ I)),
      RingHom.Etale α.toRingHom ∧
      pC.comp rC = AlgHom.id R (A ⧸ I) ∧
      pC.comp α = Ideal.Quotient.mkₐ R I ∧
      I.map α.toRingHom = RingHom.ker pC.toRingHom := by
  obtain ⟨n, πB, hπB_surj, _⟩ := Algebra.FinitePresentation.out (R := R) (A := A ⧸ I)
  let P := MvPolynomial (Fin n) R
  let K₀ : Ideal P := RingHom.ker πB.toRingHom
  let ePB : (P ⧸ K₀) ≃ₐ[R] (A ⧸ I) := Ideal.quotientKerAlgEquivOfSurjective hπB_surj
  have _smoothPK₀ : Algebra.Smooth R (P ⧸ K₀) := Algebra.Smooth.of_equiv ePB.symm
  obtain ⟨Sg, _, _, ψ, rS, pS, het_ψ, hpS_rS, hpS_ψ, hK₀_eq⟩ :=
    stepA_etale_retraction_for_polynomial_quotient R n K₀
  have hlift_gen : ∀ i : Fin n, ∃ a : A, Ideal.Quotient.mk I a = πB (MvPolynomial.X i) :=
    fun i => Ideal.Quotient.mk_surjective (πB (MvPolynomial.X i))
  choose aGen haGen using hlift_gen
  let lamP : P →ₐ[R] A := MvPolynomial.aeval aGen
  have hlamP_quot : (Ideal.Quotient.mkₐ R I).comp lamP = πB := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact haGen i
  let A' := AlgVia lamP
  let Sg' := AlgVia ψ
  let B' := AlgVia πB
  have _etPSg : Algebra.Etale P Sg' := het_ψ
  let C := TensorProduct P A' Sg'
  have _etAC : Algebra.Etale A' C := Algebra.Etale.baseChange P Sg' A'
  -- Build pC : C →ₐ[R] A ⧸ I and rC : A ⧸ I →ₐ[R] C
  let pS_P : Sg' →ₐ[P] B' :=
    { toRingHom := ePB.toRingHom.comp pS.toRingHom
      commutes' := fun f => by
        change ePB ((pS.comp ψ) f) = πB f
        rw [hpS_ψ]
        rfl }
  let mkI_P : A' →ₐ[P] B' :=
    { toRingHom := Ideal.Quotient.mk I
      commutes' := fun f => by
        change ((Ideal.Quotient.mkₐ R I).comp lamP) f = πB f
        rw [hlamP_quot] }
  let pC_P : C →ₐ[P] B' := Algebra.TensorProduct.lift mkI_P pS_P (fun _ _ => Commute.all _ _)
  let pC : C →ₐ[R] (A ⧸ I) := (AlgVia.equiv πB).toAlgHom.comp (pC_P.restrictScalars R)
  let α : A →ₐ[R] C :=
    ((Algebra.TensorProduct.includeLeft (R := P) (S := P) (A := A') (B := Sg')).restrictScalars
      R).comp (AlgVia.equiv lamP).symm.toAlgHom
  let rC : (A ⧸ I) →ₐ[R] C :=
    ((Algebra.TensorProduct.includeRight (R := P) (A := A') (B := Sg')).restrictScalars R).comp
      ((AlgVia.equiv ψ).symm.toAlgHom.comp (rS.comp ePB.symm.toAlgHom))
  refine ⟨C, inferInstance, inferInstance, α, rC, pC, ?_, ?_, ?_, ?_⟩
  · exact ringHom_etale_algebraMap (P := A') (Q := C)
  · ext b
    change pC ((1 : A') ⊗ₜ[P] (AlgVia.equiv ψ).symm (rS (ePB.symm b))) = b
    change Ideal.Quotient.mk I 1 * ePB (pS (rS (ePB.symm b))) = b
    have hr : pS (rS (ePB.symm b)) = ePB.symm b := AlgHom.congr_fun hpS_rS (ePB.symm b)
    rw [map_one, one_mul, hr, ePB.apply_symm_apply]
  · ext a
    change pC (a ⊗ₜ[P] (1 : Sg')) = Ideal.Quotient.mk I a
    change Ideal.Quotient.mk I a * ePB (pS 1) = Ideal.Quotient.mk I a
    rw [map_one, map_one, mul_one]
  · let IC : Ideal C := I.map α.toRingHom
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change Ideal.Quotient.mk I a * ePB (pS 1) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
    · let toA' := (AlgVia.equiv lamP).symm
      let toSg' := (AlgVia.equiv ψ).symm
      let ofA' := AlgVia.equiv lamP
      let ofSg' := AlgVia.equiv ψ
      have hK₀_in_IC : ∀ z ∈ K₀.map ψ.toRingHom, (1 : A') ⊗ₜ[P] (toSg' z) ∈ IC := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨f, hf, rfl⟩
          have hlamf : lamP f ∈ I := by
            have hl : Ideal.Quotient.mk I (lamP f) = πB f := AlgHom.congr_fun hlamP_quot f
            rw [← Ideal.Quotient.eq_zero_iff_mem, hl]
            exact RingHom.mem_ker.mp hf
          have hEq : (1 : A') ⊗ₜ[P] (toSg' (ψ f)) = α (lamP f) := by
            change (1 : A') ⊗ₜ[P] (algebraMap P Sg' f) = (algebraMap P A' f) ⊗ₜ[P] (1 : Sg')
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              ← TensorProduct.smul_tmul]
          change (1 : A') ⊗ₜ[P] (toSg' (ψ f)) ∈ IC
          rw [hEq]
          exact Ideal.mem_map_of_mem _ hlamf
        · rw [map_zero, TensorProduct.tmul_zero]; exact IC.zero_mem
        · intro x y _ _ hx hy; rw [map_add, TensorProduct.tmul_add]; exact IC.add_mem hx hy
        · intro s x _ hx
          have hEq : (1 : A') ⊗ₜ[P] (toSg' (s * x)) =
              ((1 : A') ⊗ₜ[P] (toSg' s)) * ((1 : A') ⊗ₜ[P] (toSg' x)) := by
            rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [smul_eq_mul, hEq]
          exact IC.mul_mem_left _ hx
      have hsub_all : ∀ c : C, c - rC (pC c) ∈ IC := by
        intro c
        induction c using TensorProduct.induction_on with
        | zero => simp [IC.zero_mem]
        | add c₁ c₂ h₁ h₂ =>
          rw [map_add, map_add, show c₁ + c₂ - (rC (pC c₁) + rC (pC c₂)) =
            (c₁ - rC (pC c₁)) + (c₂ - rC (pC c₂)) by ring]
          exact IC.add_mem h₁ h₂
        | tmul a s =>
          have ha_part : a ⊗ₜ[P] (1 : Sg') - rC (Ideal.Quotient.mk I (ofA' a)) ∈ IC := by
            obtain ⟨f, hf⟩ := hπB_surj (Ideal.Quotient.mk I (ofA' a))
            have ha_sub : ofA' a - lamP f ∈ I := by
              have hl : Ideal.Quotient.mk I (lamP f) = πB f := AlgHom.congr_fun hlamP_quot f
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hl, hf, sub_self]
            have h1 : a ⊗ₜ[P] (1 : Sg') - (toA' (lamP f)) ⊗ₜ[P] (1 : Sg') ∈ IC := by
              rw [← TensorProduct.sub_tmul]
              exact Ideal.mem_map_of_mem α.toRingHom ha_sub
            have h2 : (toA' (lamP f)) ⊗ₜ[P] (1 : Sg') - rC (Ideal.Quotient.mk I (ofA' a)) ∈ IC := by
              have hEq1 : (toA' (lamP f)) ⊗ₜ[P] (1 : Sg') = (1 : A') ⊗ₜ[P] (toSg' (ψ f)) := by
                change (algebraMap P A' f) ⊗ₜ[P] (1 : Sg') = (1 : A') ⊗ₜ[P] (algebraMap P Sg' f)
                rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                  TensorProduct.smul_tmul]
              have hEq2 : rC (Ideal.Quotient.mk I (ofA' a)) =
                  (1 : A') ⊗ₜ[P] (toSg' (rS (Ideal.Quotient.mk K₀ f))) := by
                change (1 : A') ⊗ₜ[P] (toSg' (rS (ePB.symm (Ideal.Quotient.mk I (ofA' a))))) = _
                congr 3
                apply ePB.injective
                rw [ePB.apply_symm_apply]
                exact hf.symm
              rw [hEq1, hEq2, ← TensorProduct.tmul_sub, ← map_sub]
              apply hK₀_in_IC
              rw [hK₀_eq, RingHom.mem_ker]
              change pS (ψ f - rS (Ideal.Quotient.mk K₀ f)) = 0
              have hψf : pS (ψ f) = Ideal.Quotient.mk K₀ f := AlgHom.congr_fun hpS_ψ f
              have hrSf : pS (rS (Ideal.Quotient.mk K₀ f)) = Ideal.Quotient.mk K₀ f :=
                AlgHom.congr_fun hpS_rS _
              rw [map_sub, hψf, hrSf, sub_self]
            have hsum := IC.add_mem h1 h2
            simpa only [sub_add_sub_cancel] using hsum
          have hs_part : (1 : A') ⊗ₜ[P] s - rC (ePB (pS (ofSg' s))) ∈ IC := by
            change (1 : A') ⊗ₜ[P] (toSg' (ofSg' s)) -
              (1 : A') ⊗ₜ[P] (toSg' (rS (ePB.symm (ePB (pS (ofSg' s)))))) ∈ IC
            rw [ePB.symm_apply_apply, ← TensorProduct.tmul_sub, ← map_sub]
            apply hK₀_in_IC
            rw [hK₀_eq, RingHom.mem_ker]
            change pS (ofSg' s - rS (pS (ofSg' s))) = 0
            have hrS : pS (rS (pS (ofSg' s))) = pS (ofSg' s) := AlgHom.congr_fun hpS_rS _
            rw [map_sub, hrS, sub_self]
          have hpC_tmul : pC (a ⊗ₜ[P] s) = Ideal.Quotient.mk I (ofA' a) * ePB (pS (ofSg' s)) := rfl
          rw [hpC_tmul, map_mul]
          have hfac : a ⊗ₜ[P] s = (a ⊗ₜ[P] (1 : Sg')) * ((1 : A') ⊗ₜ[P] s) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hfac]
          have hEq : (a ⊗ₜ[P] (1 : Sg')) * ((1 : A') ⊗ₜ[P] s) -
              rC (Ideal.Quotient.mk I (ofA' a)) * rC (ePB (pS (ofSg' s))) =
              (a ⊗ₜ[P] (1 : Sg') - rC (Ideal.Quotient.mk I (ofA' a))) * ((1 : A') ⊗ₜ[P] s) +
              rC (Ideal.Quotient.mk I (ofA' a)) * ((1 : A') ⊗ₜ[P] s - rC (ePB (pS (ofSg' s)))) := by
            ring
          rw [hEq]
          exact IC.add_mem (IC.mul_mem_right _ ha_part) (IC.mul_mem_left _ hs_part)
      intro c hc
      rw [RingHom.mem_ker] at hc
      have h1 := hsub_all c
      change pC c = 0 at hc
      rw [hc, map_zero, sub_zero] at h1
      exact h1

/-- Step C: Every closed embedding `Z = Spec(A ⧸ I) ↪ X = Spec(A)` of smooth affine `R`-schemes
possesses a common affine étale neighborhood with
`N_{X/Z} = Spec(SymmetricAlgebra (A ⧸ I) I.Cotangent)`. -/
theorem exists_common_etale_neighborhood
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (I : Ideal A) [Algebra.Smooth R (A ⧸ I)] :
    ∃ (C : Type u) (_ : CommRing C) (α : A →+* C)
      (β : SymmetricAlgebra (A ⧸ I) I.Cotangent →+* C),
      RingHom.Etale α ∧
      RingHom.Etale β ∧
      α.comp (algebraMap R A) =
        β.comp ((algebraMap (A ⧸ I) (SymmetricAlgebra (A ⧸ I) I.Cotangent)).comp
          (algebraMap R (A ⧸ I))) ∧
      I.map α =
        (RingHom.ker (SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)).toRingHom).map β ∧
      Function.Bijective
        (Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map α)).comp α)
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem α ha))) ∧
      Function.Bijective
        (Ideal.Quotient.lift
          (RingHom.ker (SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)).toRingHom)
          ((Ideal.Quotient.mk
            ((RingHom.ker
              (SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)).toRingHom).map β)).comp β)
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem β ha))) ∧
      ∀ x : A,
        Ideal.Quotient.mk (I.map α) (α x) =
          Ideal.Quotient.mk (I.map α)
            (β (algebraMap (A ⧸ I) (SymmetricAlgebra (A ⧸ I) I.Cotangent)
              (Ideal.Quotient.mk I x))) := by
  obtain ⟨C, _, _, α, rC, pC, het_α, hpC_rC, hpC_α, hIC_eq⟩ :=
    stepB_etale_nbhd_with_retraction R A I
  let C_A := AlgVia α
  have _etAC : Algebra.Etale A C_A := het_α
  have _smoothAC : Algebra.Smooth A C_A := smooth_of_etale
  have _smoothRC : Algebra.Smooth R C_A := Algebra.Smooth.comp R A C_A
  have _smoothRC_orig : Algebra.Smooth R C := Algebra.Smooth.of_equiv (AlgVia.equiv α)
  let pC_A : C_A →ₐ[R] (A ⧸ I) := pC.comp (AlgVia.equiv α).toAlgHom
  let IC_A : Ideal C_A := I.map (algebraMap A C_A)
  have hIC_A_eq : IC_A = RingHom.ker pC_A.toRingHom := by
    ext c; exact SetLike.ext_iff.mp hIC_eq c
  -- Bijectivity of A ⧸ I → C_A ⧸ IC_A
  have hquotAC_bij : Function.Bijective (quotientAlgHomOfLe (R := R) I IC_A le_rfl) := by
    let invAC : C_A ⧸ IC_A →+* A ⧸ I :=
      Ideal.Quotient.lift IC_A pC_A.toRingHom (fun _ hx => RingHom.mem_ker.mp (hIC_A_eq ▸ hx))
    have hleft : Function.LeftInverse invAC (quotientAlgHomOfLe (R := R) I IC_A le_rfl) := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact AlgHom.congr_fun hpC_α a
    have hright : Function.RightInverse invAC (quotientAlgHomOfLe (R := R) I IC_A le_rfl) := by
      intro y
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (pC_A c)
      change quotientAlgHomOfLe (R := R) I IC_A le_rfl (pC_A c) = Ideal.Quotient.mk IC_A c
      rw [← ha]
      change Ideal.Quotient.mk IC_A (algebraMap A C_A a) = Ideal.Quotient.mk IC_A c
      rw [Ideal.Quotient.eq, hIC_A_eq, RingHom.mem_ker]
      change pC_A (algebraMap A C_A a - c) = 0
      rw [map_sub, show pC_A (algebraMap A C_A a) = Ideal.Quotient.mk I a from
        AlgHom.congr_fun hpC_α a, ha, sub_self]
    exact ⟨hleft.injective, hright.surjective⟩
  -- Bijectivity of cotangentMapOfLe I IC_A le_rfl
  have hcotAC_bij : Function.Bijective (cotangentMapOfLe I IC_A le_rfl) := by
    constructor
    · obtain ⟨rA, hrA⟩ := exists_conormal_retraction R A I
      have hconA_inj : Function.Injective (conormalMap R A I) :=
        Function.LeftInverse.injective (fun c => LinearMap.congr_fun hrA c)
      have hbijAC : Function.Bijective (KaehlerDifferential.mapBaseChange R A C_A) :=
        mapBaseChange_bijective_of_formallyEtale R A C_A
      let eAC : (C_A ⊗[A] Ω[A⁄R]) ≃ₗ[C_A] Ω[C_A⁄R] := LinearEquiv.ofBijective _ hbijAC
      let eQAC : (A ⧸ I) ≃ₐ[R] (C_A ⧸ IC_A) := AlgEquiv.ofBijective _ hquotAC_bij
      let mid : (C_A ⊗[A] Ω[A⁄R]) →ₗ[A] ((A ⧸ I) ⊗[A] Ω[A⁄R]) :=
        TensorProduct.lift
          { toFun := fun c =>
              { toFun := fun ω => eQAC.symm (Ideal.Quotient.mk IC_A c) ⊗ₜ[A] ω
                map_add' := fun x y => TensorProduct.tmul_add _ _ _
                map_smul' := fun a x => by
                  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
                  rfl }
            map_add' := fun c₁ c₂ => LinearMap.ext fun ω => by
              change eQAC.symm (Ideal.Quotient.mk IC_A (c₁ + c₂)) ⊗ₜ[A] ω =
                eQAC.symm (Ideal.Quotient.mk IC_A c₁) ⊗ₜ[A] ω +
                eQAC.symm (Ideal.Quotient.mk IC_A c₂) ⊗ₜ[A] ω
              rw [map_add, map_add, TensorProduct.add_tmul]
            map_smul' := fun a c => LinearMap.ext fun ω => by
              change eQAC.symm (Ideal.Quotient.mk IC_A (algebraMap A C_A a * c)) ⊗ₜ[A] ω =
                a • (eQAC.symm (Ideal.Quotient.mk IC_A c) ⊗ₜ[A] ω)
              rw [map_mul, map_mul]
              have ha : eQAC.symm (Ideal.Quotient.mk IC_A (algebraMap A C_A a)) =
                  Ideal.Quotient.mk I a := by
                apply eQAC.injective; rw [eQAC.apply_symm_apply]; rfl
              rw [ha]
              change (algebraMap A (A ⧸ I) a * _) ⊗ₜ[A] ω = _
              rw [← Algebra.smul_def, TensorProduct.smul_tmul'] }
      have hmid_smul : ∀ (c : C_A) (z : C_A ⊗[A] Ω[A⁄R]),
          mid (c • z) = eQAC.symm (Ideal.Quotient.mk IC_A c) • mid z := by
        intro c z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul c' ω =>
          change eQAC.symm (Ideal.Quotient.mk IC_A (c * c')) ⊗ₜ[A] ω =
            eQAC.symm (Ideal.Quotient.mk IC_A c) • (eQAC.symm (Ideal.Quotient.mk IC_A c') ⊗ₜ[A] ω)
          rw [map_mul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      let _modC_T : Module C_A ((A ⧸ I) ⊗[A] Ω[A⁄R]) :=
        Module.compHom ((A ⧸ I) ⊗[A] Ω[A⁄R]) (eQAC.symm.toRingHom.comp (Ideal.Quotient.mk IC_A))
      let ψ_inv : ((C_A ⧸ IC_A) ⊗[C_A] Ω[C_A⁄R]) →ₗ[C_A] ((A ⧸ I) ⊗[A] Ω[A⁄R]) :=
        TensorProduct.lift
          { toFun := fun b =>
              { toFun := fun ω => eQAC.symm b • mid (eAC.symm ω)
                map_add' := fun x y => by rw [map_add, map_add, smul_add]
                map_smul' := fun c x => by
                  rw [map_smul, hmid_smul c (eAC.symm x)]
                  change eQAC.symm b • (eQAC.symm (Ideal.Quotient.mk IC_A c) • mid (eAC.symm x)) =
                    eQAC.symm (Ideal.Quotient.mk IC_A c) • (eQAC.symm b • mid (eAC.symm x))
                  rw [smul_comm] }
            map_add' := fun b₁ b₂ => LinearMap.ext fun ω => by
              change eQAC.symm (b₁ + b₂) • mid (eAC.symm ω) =
                eQAC.symm b₁ • mid (eAC.symm ω) + eQAC.symm b₂ • mid (eAC.symm ω)
              rw [map_add, add_smul]
            map_smul' := fun c b => LinearMap.ext fun ω => by
              change eQAC.symm (Ideal.Quotient.mk IC_A c * b) • mid (eAC.symm ω) =
                eQAC.symm (Ideal.Quotient.mk IC_A c) • (eQAC.symm b • mid (eAC.symm ω))
              rw [map_mul, mul_smul] }
      have hψ_comp : ∀ c : I.Cotangent,
          ψ_inv (conormalMap R C_A IC_A (cotangentMapOfLe I IC_A le_rfl c)) =
            conormalMap R A I c := by
        intro c
        obtain ⟨x, rfl⟩ := I.toCotangent_surjective c
        rw [cotangentMapOfLe_toCotangent, conormalMap_toCotangent, conormalMap_toCotangent]
        change eQAC.symm 1 • mid (eAC.symm (KaehlerDifferential.D R C_A (algebraMap A C_A x.1))) = _
        have hD : KaehlerDifferential.D R C_A (algebraMap A C_A x.1) =
            eAC ((1 : C_A) ⊗ₜ[A] KaehlerDifferential.D R A x.1) := by
          change _ = KaehlerDifferential.mapBaseChange R A C_A
            ((1 : C_A) ⊗ₜ[A] KaehlerDifferential.D R A x.1)
          rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
        rw [hD, eAC.symm_apply_apply, map_one, one_smul]
        change eQAC.symm (Ideal.Quotient.mk IC_A 1) ⊗ₜ[A] KaehlerDifferential.D R A x.1 = _
        rw [map_one, map_one]
      intro c₁ c₂ hc
      apply hconA_inj
      rw [← hψ_comp c₁, ← hψ_comp c₂, hc]
    · intro cC
      obtain ⟨x, rfl⟩ := IC_A.toCotangent_surjective cC
      have hsurj_mem : ∀ z : C_A, z ∈ IC_A → ∃ y : ↥I, z - algebraMap A C_A y.1 ∈ IC_A ^ 2 := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha⟩, by rw [sub_self]; exact (IC_A ^ 2).zero_mem⟩
        · exact ⟨0, by simp [(IC_A ^ 2).zero_mem]⟩
        · intro u v _ _ hu hv
          obtain ⟨yu, hyu⟩ := hu
          obtain ⟨yv, hyv⟩ := hv
          refine ⟨yu + yv, ?_⟩
          rw [Submodule.coe_add, map_add,
            show u + v - (algebraMap A C_A yu.1 + algebraMap A C_A yv.1) =
              (u - algebraMap A C_A yu.1) + (v - algebraMap A C_A yv.1) by ring]
          exact (IC_A ^ 2).add_mem hyu hyv
        · intro c u _ hrec
          obtain ⟨yu, hyu⟩ := hrec
          obtain ⟨b, hb⟩ := hquotAC_bij.2 (Ideal.Quotient.mk IC_A c)
          obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective b
          have hc_diff : c - algebraMap A C_A a₀ ∈ IC_A := by
            rw [← Ideal.Quotient.eq]
            exact hb.symm
          refine ⟨a₀ • yu, ?_⟩
          rw [smul_eq_mul, SetLike.val_smul, smul_eq_mul, map_mul]
          have hEq : c * u - algebraMap A C_A a₀ * algebraMap A C_A yu.1 =
              c * (u - algebraMap A C_A yu.1) +
              (c - algebraMap A C_A a₀) * algebraMap A C_A yu.1 := by ring
          rw [hEq]
          refine (IC_A ^ 2).add_mem (Ideal.mul_mem_left _ c hyu) ?_
          rw [sq]
          exact Ideal.mul_mem_mul hc_diff (Ideal.mem_map_of_mem _ yu.2)
      obtain ⟨y, hy⟩ := hsurj_mem x.1 x.2
      refine ⟨I.toCotangent y, ?_⟩
      rw [cotangentMapOfLe_toCotangent, ← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]
      have hneg := (IC_A ^ 2).neg_mem hy
      simpa using hneg
  -- Now switch to C_B := AlgVia rC to build Θ : NormalBundleAlg A I →ₐ[B] C_B cleanly!
  let C_B := AlgVia rC
  have _smoothRC_B : Algebra.Smooth R C_B := AlgVia.smooth rC
  have _ftRC_B : Algebra.FiniteType R C_B := Algebra.FiniteType.of_finitePresentation
  have _ftBC_B : Algebra.FiniteType (A ⧸ I) C_B :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  let pC_B : C_B →ₐ[A ⧸ I] (A ⧸ I) :=
    { toRingHom := (pC.comp (AlgVia.equiv rC).toAlgHom).toRingHom
      commutes' := fun b => AlgHom.congr_fun hpC_rC b }
  let IC_B : Ideal C_B := IC_A
  have hIC_B_eq : IC_B = RingHom.ker pC_B.toRingHom := by
    ext c; exact SetLike.ext_iff.mp hIC_eq c
  have hIC_fg : IC_B.FG := hIC_B_eq.symm ▸ fg_ker_of_retraction_of_finiteType pC_B
  obtain ⟨_projI, _finI⟩ := cotangent_projective_and_finite R A I
  let toCotB : ↥IC_B →ₗ[A ⧸ I] IC_B.Cotangent := IC_B.toCotangent.restrictScalars (A ⧸ I)
  have htoCotB_surj : Function.Surjective toCotB := IC_B.toCotangent_surjective
  let cotAC_B : I.Cotangent →ₗ[A ⧸ I] IC_B.Cotangent :=
    { toFun := cotangentMapOfLe I IC_A le_rfl
      map_add' := (cotangentMapOfLe I IC_A le_rfl).map_add
      map_smul' := fun b c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        change cotangentMapOfLe I IC_A le_rfl (a • c) =
          ((AlgVia.equiv α).symm (rC (Ideal.Quotient.mk I a))) • cotangentMapOfLe I IC_A le_rfl c
        rw [(cotangentMapOfLe I IC_A le_rfl).map_smul, ← IsScalarTower.algebraMap_smul C_A a]
        obtain ⟨x, hx⟩ := IC_A.toCotangent_surjective (cotangentMapOfLe I IC_A le_rfl c)
        rw [← hx, ← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]
        change (algebraMap A C_A a) * x.1 -
          ((AlgVia.equiv α).symm (rC (Ideal.Quotient.mk I a))) * x.1 ∈ IC_A ^ 2
        rw [← sub_mul, sq]
        refine Ideal.mul_mem_mul ?_ x.2
        rw [hIC_A_eq, RingHom.mem_ker]
        change pC (α a - rC (Ideal.Quotient.mk I a)) = 0
        have h1 : pC (α a) = Ideal.Quotient.mk I a := AlgHom.congr_fun hpC_α a
        have h2 : pC (rC (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk I a :=
          AlgHom.congr_fun hpC_rC _
        rw [map_sub, h1, h2, sub_self] }
  obtain ⟨t, ht⟩ := Module.projective_lifting_property toCotB cotAC_B htoCotB_surj
  let N := SymmetricAlgebra (A ⧸ I) I.Cotangent
  let pN : N →ₐ[A ⧸ I] (A ⧸ I) := SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)
  let JN : Ideal N := RingHom.ker pN.toRingHom
  let _algRN : Algebra R N :=
    RingHom.toAlgebra ((algebraMap (A ⧸ I) N).comp (algebraMap R (A ⧸ I)))
  have _towerRBN : IsScalarTower R (A ⧸ I) N := IsScalarTower.of_algebraMap_eq' rfl
  have _smoothBN : Algebra.Smooth (A ⧸ I) N :=
    smooth_symmetricAlgebra_of_finite_projective (A ⧸ I) I.Cotangent
  have _smoothRN : Algebra.Smooth R N := Algebra.Smooth.comp R (A ⧸ I) N
  let Θ_B : N →ₐ[A ⧸ I] C_B :=
    SymmetricAlgebra.lift ((IC_B.subtype.restrictScalars (A ⧸ I)).comp t)
  let Θ : N →ₐ[R] C :=
    { toRingHom := (AlgVia.equiv rC).toRingHom.comp Θ_B.toRingHom
      commutes' := fun r => by
        change Θ_B (algebraMap (A ⧸ I) N (algebraMap R (A ⧸ I) r)) = algebraMap R C r
        rw [Θ_B.commutes]
        exact rC.commutes r }
  let C_N := AlgVia Θ
  have _smoothRC_N : Algebra.Smooth R C_N := AlgVia.smooth Θ
  let pC_N : C_N →ₐ[R] (A ⧸ I) := pC.comp (AlgVia.equiv Θ).toAlgHom
  let IC_N : Ideal C_N := IC_A
  have hIC_N_eq : IC_N = RingHom.ker pC_N.toRingHom := by
    ext c; exact SetLike.ext_iff.mp hIC_eq c
  have hpC_Θ : pC_B.comp Θ_B = pN := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    change pC_B (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m)) =
      SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)
        (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m)
    rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply]
    exact RingHom.mem_ker.mp (hIC_B_eq ▸ (t m).2)
  have hJN_le : JN.map (algebraMap N C_N) ≤ IC_N := by
    rw [Ideal.map_le_iff_le_comap]
    intro w hw
    rw [Ideal.mem_comap, hIC_N_eq, RingHom.mem_ker]
    have h1 : pC_B (Θ_B w) = pN w := AlgHom.congr_fun hpC_Θ w
    change pC_B (Θ_B w) = 0
    rw [h1]
    exact RingHom.mem_ker.mp hw
  have _smoothNJN : Algebra.Smooth R (N ⧸ JN) := by
    let eNJN : (N ⧸ JN) ≃ₐ[R] (A ⧸ I) :=
      Ideal.quotientKerAlgEquivOfSurjective (f := pN.restrictScalars R) (fun b =>
        ⟨algebraMap (A ⧸ I) N b, pN.commutes b⟩)
    exact Algebra.Smooth.of_equiv eNJN.symm
  have hquotNC_bij : Function.Bijective (quotientAlgHomOfLe (R := R) JN IC_N hJN_le) := by
    let invNC : C_N ⧸ IC_N →+* N ⧸ JN :=
      Ideal.Quotient.lift IC_N
        ((Ideal.Quotient.mk JN).comp ((algebraMap (A ⧸ I) N).comp pC_N.toRingHom))
        (fun c hc => by
          change Ideal.Quotient.mk JN (algebraMap (A ⧸ I) N (pC_N c)) = 0
          rw [show pC_N c = 0 from RingHom.mem_ker.mp (hIC_N_eq ▸ hc), map_zero, map_zero])
    have hleft : Function.LeftInverse invNC (quotientAlgHomOfLe (R := R) JN IC_N hJN_le) := by
      intro x
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk JN (algebraMap (A ⧸ I) N ((pC_B.comp Θ_B) w)) =
        Ideal.Quotient.mk JN w
      rw [hpC_Θ, Ideal.Quotient.eq, RingHom.mem_ker]
      change pN (algebraMap (A ⧸ I) N (pN w) - w) = 0
      rw [map_sub, pN.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hright : Function.RightInverse invNC (quotientAlgHomOfLe (R := R) JN IC_N hJN_le) := by
      intro y
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk IC_N
          ((AlgVia.equiv Θ).symm ((AlgVia.equiv rC) (Θ_B (algebraMap (A ⧸ I) N (pC_N c))))) =
        Ideal.Quotient.mk IC_N c
      rw [Θ_B.commutes, Ideal.Quotient.eq, hIC_N_eq, RingHom.mem_ker]
      change pC (rC (pC_N c) - AlgVia.equiv Θ c) = 0
      have h1 : pC (rC (pC_N c)) = pC_N c := AlgHom.congr_fun hpC_rC (pC_N c)
      rw [map_sub, h1]
      exact sub_self _
    exact ⟨hleft.injective, hright.surjective⟩
  have hcotNC_bij : Function.Bijective (cotangentMapOfLe JN IC_N hJN_le) := by
    let eCotN := symmetricAlgebraCotangentEquiv (A ⧸ I) I.Cotangent
    have hcomp : ∀ m : I.Cotangent,
        cotangentMapOfLe JN IC_N hJN_le (eCotN.symm m) = cotangentMapOfLe I IC_A le_rfl m := by
      intro m
      have hιm : SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m ∈ JN := by
        rw [RingHom.mem_ker]
        change SymmetricAlgebra.lift (0 : I.Cotangent →ₗ[A ⧸ I] A ⧸ I)
          (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m) = 0
        rw [SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply]
      have hsymm : eCotN.symm m = JN.toCotangent ⟨SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m, hιm⟩ :=
        symmetricAlgebraCotangentEquiv_symm_apply (A ⧸ I) I.Cotangent m
      rw [hsymm, cotangentMapOfLe_toCotangent]
      change IC_B.toCotangent ⟨Θ_B (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m), _⟩ = _
      have hΘι : Θ_B (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m) = (t m).1 := by
        change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m) = (t m).1
        rw [SymmetricAlgebra.lift_ι_apply]
        rfl
      have hsub : (⟨Θ_B (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent m),
          hJN_le (Ideal.mem_map_of_mem _ hιm)⟩ : ↥IC_B) = t m := Subtype.ext hΘι
      rw [hsub]
      exact LinearMap.congr_fun ht m
    have hcomp_eq : cotangentMapOfLe JN IC_N hJN_le ∘ eCotN.symm.toEquiv =
        cotangentMapOfLe I IC_A le_rfl := funext hcomp
    have hbij_comp : Function.Bijective (cotangentMapOfLe JN IC_N hJN_le ∘ eCotN.symm.toEquiv) := by
      rw [hcomp_eq]; exact hcotAC_bij
    exact (eCotN.symm.toEquiv.bijective.of_comp_iff _).mp hbij_comp
  obtain ⟨h, hh_mem, _etaleNh, hJN_h_eq⟩ :=
    exists_etale_nbhd_map_from_cotangent_iso R N C_N JN IC_N hIC_fg hJN_le hquotNC_bij hcotNC_bij
  -- Final assembly on Ch := Localization.Away (h : C_N), transported to A → Ch via α!
  let Ch := Localization.Away h
  let locH : C →+* Ch := (algebraMap C_N Ch).comp (AlgVia.equiv Θ).symm.toRingHom
  let α_final : A →+* Ch := locH.comp α.toRingHom
  let β_final : N →+* Ch := algebraMap N Ch
  have het_loc : RingHom.Etale locH := by
    have hCN : RingHom.Etale (algebraMap C_N Ch) := by
      have _etCNCh : Algebra.Etale C_N Ch := etale_of_isLocalization_away h Ch
      exact ringHom_etale_algebraMap (P := C_N) (Q := Ch)
    exact hCN
  have het_α_final : RingHom.Etale α_final := ringHom_etale_comp het_α het_loc
  have hI_eq : I.map α_final = IC_N.map (algebraMap C_N Ch) := by
    have hmap : I.map ((AlgVia.equiv Θ).symm.toRingHom.comp α.toRingHom) = IC_N := by
      ext c; rfl
    change I.map ((algebraMap C_N Ch).comp ((AlgVia.equiv Θ).symm.toRingHom.comp α.toRingHom)) = _
    rw [← Ideal.map_map, hmap]
  refine ⟨Ch, inferInstance, α_final, β_final, het_α_final, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ringHom_etale_algebraMap (P := N) (Q := Ch)
  · ext r
    change locH (α (algebraMap R A r)) =
      algebraMap N Ch (algebraMap (A ⧸ I) N (algebraMap R (A ⧸ I) r))
    rw [α.commutes]
    change algebraMap C_N Ch (algebraMap R C_N r) = _
    rw [← IsScalarTower.algebraMap_apply R (A ⧸ I) N, ← IsScalarTower.algebraMap_apply R N Ch,
      ← IsScalarTower.algebraMap_apply R C_N Ch]
  · exact hI_eq.trans hJN_h_eq.symm
  · apply bijective_quotient_lift_of_eq I α_final hI_eq
    have h1 := bijective_quotient_localization_away IC_N h hh_mem
    have h2 := h1.comp hquotAC_bij
    have hfun :
        ⇑(Ideal.Quotient.lift I ((Ideal.Quotient.mk (IC_N.map (algebraMap C_N Ch))).comp α_final)
          (fun _ ha =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hI_eq ▸ Ideal.mem_map_of_mem α_final ha))) =
        ⇑(Ideal.Quotient.lift IC_N
          ((Ideal.Quotient.mk (IC_N.map (algebraMap C_N Ch))).comp (algebraMap C_N Ch))
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))) ∘
          ⇑(quotientAlgHomOfLe (R := R) I IC_A le_rfl) := by
      funext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [hfun]
    exact h2
  · apply bijective_quotient_lift_of_eq JN β_final hJN_h_eq
    have h1 := bijective_quotient_localization_away IC_N h hh_mem
    have h2 := h1.comp hquotNC_bij
    have hfun :
        ⇑(Ideal.Quotient.lift JN ((Ideal.Quotient.mk (IC_N.map (algebraMap C_N Ch))).comp β_final)
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
            (hJN_h_eq ▸ Ideal.mem_map_of_mem β_final ha))) =
        ⇑(Ideal.Quotient.lift IC_N
          ((Ideal.Quotient.mk (IC_N.map (algebraMap C_N Ch))).comp (algebraMap C_N Ch))
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))) ∘
          ⇑(quotientAlgHomOfLe (R := R) JN IC_N hJN_le) := by
      funext x
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [hfun]
    exact h2
  · intro x
    rw [Ideal.Quotient.eq]
    have hdiff : ((AlgVia.equiv Θ).symm (α x - rC (Ideal.Quotient.mk I x))) ∈ IC_N := by
      rw [hIC_N_eq, RingHom.mem_ker]
      change pC (α x - rC (Ideal.Quotient.mk I x)) = 0
      have h1 : pC (α x) = Ideal.Quotient.mk I x := AlgHom.congr_fun hpC_α x
      have h2 : pC (rC (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk I x :=
        AlgHom.congr_fun hpC_rC _
      rw [map_sub, h1, h2, sub_self]
    have hEq : α_final x - β_final (algebraMap (A ⧸ I) N (Ideal.Quotient.mk I x)) =
        algebraMap C_N Ch ((AlgVia.equiv Θ).symm (α x - rC (Ideal.Quotient.mk I x))) := by
      rw [map_sub, map_sub]
      congr 1
      change algebraMap C_N Ch
          ((Θ_B (algebraMap (A ⧸ I) N (Ideal.Quotient.mk I x)) : C_B) : C_N) = _
      rw [Θ_B.commutes]
      rfl
    rw [hEq, hI_eq]
    exact Ideal.mem_map_of_mem (algebraMap C_N Ch) hdiff

end CommonNbhdConstruction

section HenselizationAndCompletion

-- =========================================================================
-- PART 4A: Existence of Henselization for any ring pair (A, I)
-- =========================================================================

/-- Small type (in `Type u`) of presented affine étale neighborhoods of `(A, I)`. -/
structure EtaleNbhd (A : Type u) [CommRing A] (I : Ideal A) where
  n : ℕ
  K : Ideal (MvPolynomial (Fin n) A)
  etale : Algebra.Etale A (MvPolynomial (Fin n) A ⧸ K)
  sec : (MvPolynomial (Fin n) A ⧸ K) →ₐ[A] A ⧸ I

namespace EtaleNbhd

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Coordinate ring of a presented étale neighborhood. -/
abbrev Ring (e : EtaleNbhd A I) : Type u := MvPolynomial (Fin e.n) A ⧸ e.K

instance instEtaleRing (e : EtaleNbhd A I) : Algebra.Etale A e.Ring := e.etale

/-- Any étale `A`-algebra with a section to `A ⧸ I` is `A`-isomorphic to an `EtaleNbhd A I`. -/
lemma of_etale_alg (D : Type u) [CommRing D] [Algebra A D] [Algebra.Etale A D]
    (p : D →ₐ[A] A ⧸ I) :
    ∃ (e : EtaleNbhd A I) (iso : e.Ring ≃ₐ[A] D), p.comp iso.toAlgHom = e.sec := by
  obtain ⟨n, f, hf_surj, _⟩ := Algebra.FinitePresentation.out (R := A) (A := D)
  let K := RingHom.ker f.toRingHom
  let iso : (MvPolynomial (Fin n) A ⧸ K) ≃ₐ[A] D := Ideal.quotientKerAlgEquivOfSurjective hf_surj
  have het : Algebra.Etale A (MvPolynomial (Fin n) A ⧸ K) := Algebra.Etale.of_equiv iso.symm
  exact ⟨⟨n, K, het, p.comp iso.toAlgHom⟩, iso, rfl⟩

/-- Base neighborhood `A` itself (`n = 0, K = ⊥`). -/
noncomputable def base (A : Type u) [CommRing A] (I : Ideal A) : EtaleNbhd A I :=
  let iso : MvPolynomial (Fin 0) A ≃ₐ[A] A := MvPolynomial.isEmptyAlgEquiv A (Fin 0)
  let isoQ : (MvPolynomial (Fin 0) A ⧸ (⊥ : Ideal (MvPolynomial (Fin 0) A))) ≃ₐ[A] A :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ (⊥ : Ideal (MvPolynomial (Fin 0) A)) iso.toAlgHom
        (fun _ h => by rw [Ideal.mem_bot.mp h, map_zero]))
      ⟨fun x y h => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact congrArg (Ideal.Quotient.mk ⊥) (iso.injective h),
       fun a => ⟨Ideal.Quotient.mk ⊥ (iso.symm a), iso.apply_symm_apply a⟩⟩
  have het : Algebra.Etale A (MvPolynomial (Fin 0) A ⧸ (⊥ : Ideal (MvPolynomial (Fin 0) A))) :=
    Algebra.Etale.of_equiv isoQ.symm
  ⟨0, ⊥, het, (Ideal.Quotient.mkₐ A I).comp isoQ.toAlgHom⟩

/-- Any two neighborhoods are dominated by a third (via `e₁.Ring ⊗[A] e₂.Ring`). -/
lemma pair_dom (e₁ e₂ : EtaleNbhd A I) :
    ∃ (e₃ : EtaleNbhd A I) (f₁ : e₁.Ring →ₐ[A] e₃.Ring) (f₂ : e₂.Ring →ₐ[A] e₃.Ring),
      e₃.sec.comp f₁ = e₁.sec ∧ e₃.sec.comp f₂ = e₂.sec := by
  let D := TensorProduct A e₁.Ring e₂.Ring
  have _et1 : Algebra.Etale A e₁.Ring := e₁.etale
  have _et2 : Algebra.Etale A e₂.Ring := e₂.etale
  have _et1D : Algebra.Etale e₁.Ring D := Algebra.Etale.baseChange A e₂.Ring e₁.Ring
  have _etAD : Algebra.Etale A D := Algebra.Etale.comp A e₁.Ring D
  let pD : D →ₐ[A] A ⧸ I := Algebra.TensorProduct.lift e₁.sec e₂.sec (fun _ _ => Commute.all _ _)
  obtain ⟨e₃, iso, hiso⟩ := of_etale_alg (A := A) (I := I) D pD
  let f₁ : e₁.Ring →ₐ[A] e₃.Ring := iso.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let f₂ : e₂.Ring →ₐ[A] e₃.Ring := iso.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
  refine ⟨e₃, f₁, f₂, ?_, ?_⟩
  · ext x
    have h1 := AlgHom.congr_fun hiso (f₁ x)
    change pD (iso (iso.symm (x ⊗ₜ[A] 1))) = e₃.sec (f₁ x) at h1
    rw [iso.apply_symm_apply] at h1
    change e₃.sec (f₁ x) = e₁.sec x
    rw [← h1]
    change e₁.sec x * e₂.sec 1 = e₁.sec x
    rw [map_one, mul_one]
  · ext y
    have h1 := AlgHom.congr_fun hiso (f₂ y)
    change pD (iso (iso.symm (1 ⊗ₜ[A] y))) = e₃.sec (f₂ y) at h1
    rw [iso.apply_symm_apply] at h1
    change e₃.sec (f₂ y) = e₂.sec y
    rw [← h1]
    change e₁.sec 1 * e₂.sec y = e₂.sec y
    rw [map_one, one_mul]

/-- Pushout of two morphisms `f₁ : e₀ → e₁` and `f₂ : e₀ → e₂` in `EtaleNbhd A I`. -/
lemma pushout_dom (e₀ e₁ e₂ : EtaleNbhd A I)
    (f₁ : e₀.Ring →ₐ[A] e₁.Ring) (f₂ : e₀.Ring →ₐ[A] e₂.Ring)
    (hf₁ : e₁.sec.comp f₁ = e₀.sec) (hf₂ : e₂.sec.comp f₂ = e₀.sec) :
    ∃ (e₃ : EtaleNbhd A I) (g₁ : e₁.Ring →ₐ[A] e₃.Ring) (g₂ : e₂.Ring →ₐ[A] e₃.Ring),
      e₃.sec.comp g₁ = e₁.sec ∧ e₃.sec.comp g₂ = e₂.sec ∧ g₁.comp f₁ = g₂.comp f₂ := by
  let E₁ := AlgVia f₁
  let E₂ := AlgVia f₂
  let Q₀ := AlgVia e₀.sec
  have _etA1 : Algebra.Etale A E₁ := Algebra.Etale.of_equiv (AlgVia.equiv f₁).symm
  have _etA2 : Algebra.Etale A E₂ := Algebra.Etale.of_equiv (AlgVia.equiv f₂).symm
  have _et01 : Algebra.Etale e₀.Ring E₁ := etale_of_etale_of_etale A e₀.Ring E₁
  let D := TensorProduct e₀.Ring E₂ E₁
  have _tA2D : IsScalarTower A E₂ D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _et2D : Algebra.Etale E₂ D := Algebra.Etale.baseChange e₀.Ring E₁ E₂
  have _etAD : Algebra.Etale A D := Algebra.Etale.comp A E₂ D
  have _t002 : IsScalarTower e₀.Ring e₀.Ring E₂ :=
    ⟨fun r s x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, smul_eq_mul, map_mul, mul_assoc]⟩
  have _t00Q : IsScalarTower e₀.Ring e₀.Ring Q₀ :=
    ⟨fun r s x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, smul_eq_mul, map_mul, mul_assoc]⟩
  let s₁ : E₁ →ₐ[e₀.Ring] Q₀ :=
    { toRingHom :=
        ((AlgVia.equiv e₀.sec).symm.toAlgHom.comp
          (e₁.sec.comp (AlgVia.equiv f₁).toAlgHom)).toRingHom
      commutes' := fun x => AlgHom.congr_fun hf₁ x }
  let s₂ : E₂ →ₐ[e₀.Ring] Q₀ :=
    { toRingHom :=
        ((AlgVia.equiv e₀.sec).symm.toAlgHom.comp
          (e₂.sec.comp (AlgVia.equiv f₂).toAlgHom)).toRingHom
      commutes' := fun x => AlgHom.congr_fun hf₂ x }
  let pD_0 : D →ₐ[e₀.Ring] Q₀ := Algebra.TensorProduct.lift s₂ s₁ (fun _ _ => Commute.all _ _)
  let pD : D →ₐ[A] A ⧸ I :=
    { toRingHom := (AlgVia.equiv e₀.sec).toRingHom.comp pD_0.toRingHom
      commutes' := fun a => by
        change AlgVia.equiv e₀.sec (pD_0 ((algebraMap A E₂ a) ⊗ₜ[e₀.Ring] (1 : E₁))) =
          Ideal.Quotient.mk I a
        rw [Algebra.TensorProduct.lift_tmul]
        change e₂.sec (algebraMap A e₂.Ring a) * e₁.sec 1 = Ideal.Quotient.mk I a
        rw [e₂.sec.commutes, map_one, mul_one]; rfl }
  obtain ⟨e₃, iso, hiso⟩ := of_etale_alg (A := A) (I := I) D pD
  let inlA : e₂.Ring →ₐ[A] D :=
    { toRingHom := (algebraMap E₂ D).comp (AlgVia.equiv f₂).symm.toRingHom
      commutes' := fun _ => rfl }
  let inrA : e₁.Ring →ₐ[A] D :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight (R := e₀.Ring) (A := E₂) (B := E₁)).toRingHom.comp
          (AlgVia.equiv f₁).symm.toRingHom
      commutes' := fun a => by
        change (1 : E₂) ⊗ₜ[e₀.Ring] (algebraMap A E₁ a) =
          (algebraMap A E₂ a) ⊗ₜ[e₀.Ring] (1 : E₁)
        rw [IsScalarTower.algebraMap_apply A e₀.Ring E₁,
          IsScalarTower.algebraMap_apply A e₀.Ring E₂]
        exact ((Algebra.TensorProduct.includeRight (R := e₀.Ring) (A := E₂) (B := E₁)).commutes
          (algebraMap A e₀.Ring a)).trans
          (((Algebra.TensorProduct.includeLeft (R := e₀.Ring) (S := e₀.Ring) (A := E₂)
            (B := E₁)).commutes (algebraMap A e₀.Ring a)).symm) }
  let g₁ : e₁.Ring →ₐ[A] e₃.Ring := iso.symm.toAlgHom.comp inrA
  let g₂ : e₂.Ring →ₐ[A] e₃.Ring := iso.symm.toAlgHom.comp inlA
  refine ⟨e₃, g₁, g₂, ?_, ?_, ?_⟩
  · ext x
    have h1 := AlgHom.congr_fun hiso (g₁ x)
    change pD (iso (iso.symm ((1 : E₂) ⊗ₜ[e₀.Ring] ((AlgVia.equiv f₁).symm x)))) =
      e₃.sec (g₁ x) at h1
    rw [iso.apply_symm_apply] at h1
    change e₃.sec (g₁ x) = e₁.sec x
    rw [← h1]
    change e₂.sec 1 * e₁.sec x = e₁.sec x
    rw [map_one, one_mul]
  · ext y
    have h1 := AlgHom.congr_fun hiso (g₂ y)
    change pD (iso (iso.symm (((AlgVia.equiv f₂).symm y) ⊗ₜ[e₀.Ring] (1 : E₁)))) =
      e₃.sec (g₂ y) at h1
    rw [iso.apply_symm_apply] at h1
    change e₃.sec (g₂ y) = e₂.sec y
    rw [← h1]
    change e₂.sec y * e₁.sec 1 = e₂.sec y
    rw [map_one, mul_one]
  · ext x
    change iso.symm ((1 : E₂) ⊗ₜ[e₀.Ring] (algebraMap e₀.Ring E₁ x)) =
      iso.symm ((algebraMap e₀.Ring E₂ x) ⊗ₜ[e₀.Ring] (1 : E₁))
    congr 1
    exact ((Algebra.TensorProduct.includeRight (R := e₀.Ring) (A := E₂) (B := E₁)).commutes
      x).trans
      (((Algebra.TensorProduct.includeLeft (R := e₀.Ring) (S := e₀.Ring) (A := E₂)
        (B := E₁)).commutes x).symm)

/-- Equalizer of two parallel morphisms `u, v : e₁ → e₂` in `EtaleNbhd A I`. -/
lemma equalize_dom (e₁ e₂ : EtaleNbhd A I)
    (u v : e₁.Ring →ₐ[A] e₂.Ring)
    (hu : e₂.sec.comp u = e₁.sec) (hv : e₂.sec.comp v = e₁.sec) :
    ∃ (e₃ : EtaleNbhd A I) (h : e₂.Ring →ₐ[A] e₃.Ring),
      e₃.sec.comp h = e₂.sec ∧ h.comp u = h.comp v := by
  let P := TensorProduct A e₁.Ring e₁.Ring
  have _et1P : Algebra.Etale e₁.Ring P := Algebra.Etale.baseChange A e₁.Ring e₁.Ring
  have _etAP : Algebra.Etale A P := Algebra.Etale.comp A e₁.Ring P
  let μ : P →ₐ[A] e₁.Ring :=
    Algebra.TensorProduct.lift (AlgHom.id A e₁.Ring) (AlgHom.id A e₁.Ring)
      (fun _ _ => Commute.all _ _)
  let uv : P →ₐ[A] e₂.Ring := Algebra.TensorProduct.lift u v (fun _ _ => Commute.all _ _)
  let pP : P →ₐ[A] A ⧸ I := e₁.sec.comp μ
  let E₁ := AlgVia (R := A) (P := P) (Q := e₁.Ring) μ
  let E₂ := AlgVia (R := A) (P := P) (Q := e₂.Ring) uv
  let Q_P := AlgVia (R := A) (P := P) (Q := A ⧸ I) pP
  let eq₁ : E₁ ≃ₐ[A] e₁.Ring := AlgVia.equiv (R := A) (P := P) (Q := e₁.Ring) μ
  let eq₂ : E₂ ≃ₐ[A] e₂.Ring := AlgVia.equiv (R := A) (P := P) (Q := e₂.Ring) uv
  let eqP : Q_P ≃ₐ[A] A ⧸ I := AlgVia.equiv (R := A) (P := P) (Q := A ⧸ I) pP
  have _etA1 : Algebra.Etale A E₁ := Algebra.Etale.of_equiv eq₁.symm
  have _etA2 : Algebra.Etale A E₂ := Algebra.Etale.of_equiv eq₂.symm
  have _etP1 : Algebra.Etale P E₁ := etale_of_etale_of_etale A P E₁
  let D := TensorProduct P E₂ E₁
  have _tA2D : IsScalarTower A E₂ D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _et2D : Algebra.Etale E₂ D := Algebra.Etale.baseChange P E₁ E₂
  have _etAD : Algebra.Etale A D := Algebra.Etale.comp A E₂ D
  have _tPP2 : IsScalarTower P P E₂ :=
    ⟨fun r s x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, smul_eq_mul, map_mul, mul_assoc]⟩
  have _tPPQ : IsScalarTower P P Q_P :=
    ⟨fun r s x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, smul_eq_mul, map_mul, mul_assoc]⟩
  have hsec2 : ∀ z : P, e₂.sec (uv z) = pP z := by
    have hEq : e₂.sec.comp uv = pP := by
      apply Algebra.TensorProduct.ext'
      intro a b
      change e₂.sec (u a * v b) = e₁.sec (a * b)
      have ha : e₂.sec (u a) = e₁.sec a := AlgHom.congr_fun hu a
      have hb : e₂.sec (v b) = e₁.sec b := AlgHom.congr_fun hv b
      rw [map_mul, map_mul, ha, hb]
    exact fun z => AlgHom.congr_fun hEq z
  let s₂ : E₂ →ₐ[P] Q_P :=
    { toRingHom := (eqP.symm.toAlgHom.comp (e₂.sec.comp eq₂.toAlgHom)).toRingHom
      commutes' := hsec2 }
  let s₁ : E₁ →ₐ[P] Q_P :=
    { toRingHom := (eqP.symm.toAlgHom.comp (e₁.sec.comp eq₁.toAlgHom)).toRingHom
      commutes' := fun _ => rfl }
  let pD_P : D →ₐ[P] Q_P := Algebra.TensorProduct.lift s₂ s₁ (fun _ _ => Commute.all _ _)
  let pD : D →ₐ[A] A ⧸ I :=
    { toRingHom := eqP.toRingHom.comp pD_P.toRingHom
      commutes' := fun a => by
        change eqP (pD_P ((algebraMap A E₂ a) ⊗ₜ[P] (1 : E₁))) = Ideal.Quotient.mk I a
        rw [Algebra.TensorProduct.lift_tmul]
        change e₂.sec (algebraMap A e₂.Ring a) * e₁.sec 1 = Ideal.Quotient.mk I a
        rw [e₂.sec.commutes, map_one, mul_one]; rfl }
  obtain ⟨e₃, iso, hiso⟩ := of_etale_alg (A := A) (I := I) D pD
  let inlA : e₂.Ring →ₐ[A] D :=
    { toRingHom := (algebraMap E₂ D).comp eq₂.symm.toRingHom
      commutes' := fun _ => rfl }
  let h : e₂.Ring →ₐ[A] e₃.Ring := iso.symm.toAlgHom.comp inlA
  refine ⟨e₃, h, ?_, ?_⟩
  · ext y
    have h1 := AlgHom.congr_fun hiso (h y)
    change pD (iso (iso.symm ((eq₂.symm y) ⊗ₜ[P] (1 : E₁)))) = e₃.sec (h y) at h1
    rw [iso.apply_symm_apply] at h1
    change e₃.sec (h y) = e₂.sec y
    rw [← h1]
    change e₂.sec y * e₁.sec 1 = e₂.sec y
    rw [map_one, mul_one]
  · ext x
    change iso.symm ((eq₂.symm (u x)) ⊗ₜ[P] (1 : E₁)) =
      iso.symm ((eq₂.symm (v x)) ⊗ₜ[P] (1 : E₁))
    congr 1
    have hL : (eq₂.symm (u x)) ⊗ₜ[P] (1 : E₁) = (1 : E₂) ⊗ₜ[P] (eq₁.symm x) := by
      let zL : P := x ⊗ₜ[A] (1 : e₁.Ring)
      have hu_eq : u x = uv zL := by change u x = u x * v 1; rw [map_one, mul_one]
      have hμ_eq : x = μ zL := by change x = x * 1; rw [mul_one]
      rw [hu_eq, hμ_eq]
      exact ((Algebra.TensorProduct.includeLeft (R := P) (S := P) (A := E₂)
        (B := E₁)).commutes zL).trans
        (((Algebra.TensorProduct.includeRight (R := P) (A := E₂) (B := E₁)).commutes zL).symm)
    have hR : (eq₂.symm (v x)) ⊗ₜ[P] (1 : E₁) = (1 : E₂) ⊗ₜ[P] (eq₁.symm x) := by
      let zR : P := (1 : e₁.Ring) ⊗ₜ[A] x
      have hv_eq : v x = uv zR := by change v x = u 1 * v x; rw [map_one, one_mul]
      have hμ_eq : x = μ zR := by change x = 1 * x; rw [one_mul]
      rw [hv_eq, hμ_eq]
      exact ((Algebra.TensorProduct.includeLeft (R := P) (S := P) (A := E₂)
        (B := E₁)).commutes zR).trans
        (((Algebra.TensorProduct.includeRight (R := P) (A := E₂) (B := E₁)).commutes zR).symm)
    exact hL.trans hR.symm

end EtaleNbhd

/-- Equivalence relation defining the filtered colimit `HenselRing A I`. -/
def henselRel (A : Type u) [CommRing A] (I : Ideal A)
    (x y : Σ e : EtaleNbhd A I, e.Ring) : Prop :=
  ∃ (e₃ : EtaleNbhd A I) (f₁ : x.1.Ring →ₐ[A] e₃.Ring) (f₂ : y.1.Ring →ₐ[A] e₃.Ring),
    e₃.sec.comp f₁ = x.1.sec ∧ e₃.sec.comp f₂ = y.1.sec ∧ f₁ x.2 = f₂ y.2

lemma henselRel_equivalence (A : Type u) [CommRing A] (I : Ideal A) :
    Equivalence (henselRel A I) where
  refl x :=
    ⟨x.1, AlgHom.id A x.1.Ring, AlgHom.id A x.1.Ring, AlgHom.comp_id _, AlgHom.comp_id _, rfl⟩
  symm := fun ⟨e₃, f₁, f₂, h₁, h₂, heq⟩ => ⟨e₃, f₂, f₁, h₂, h₁, heq.symm⟩
  trans := fun {x y z} ⟨e₃, f₁, f₂, hf₁, hf₂, hxy⟩ ⟨e₅, g₂, g₃, hg₂, hg₃, hyz⟩ => by
    obtain ⟨e₆, k₃, k₅, hk₃, hk₅, hcomm⟩ := EtaleNbhd.pushout_dom y.1 e₃ e₅ f₂ g₂ hf₂ hg₂
    refine ⟨e₆, k₃.comp f₁, k₅.comp g₃, ?_, ?_, ?_⟩
    · rw [← AlgHom.comp_assoc, hk₃, hf₁]
    · rw [← AlgHom.comp_assoc, hk₅, hg₃]
    · change k₃ (f₁ x.2) = k₅ (g₃ z.2)
      rw [hxy, ← hyz]
      exact AlgHom.congr_fun hcomm y.2

def henselSetoid (A : Type u) [CommRing A] (I : Ideal A) :
    Setoid (Σ e : EtaleNbhd A I, e.Ring) :=
  ⟨henselRel A I, henselRel_equivalence A I⟩

/-- Explicit construction of the Henselization of `(A, I)` in `Type u`. -/
def HenselRing (A : Type u) [CommRing A] (I : Ideal A) : Type u :=
  Quotient (henselSetoid A I)

namespace HenselRing

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Canonical map from a neighborhood `e` into `HenselRing A I`. -/
def mk (e : EtaleNbhd A I) (x : e.Ring) : HenselRing A I :=
  Quotient.mk (henselSetoid A I) ⟨e, x⟩

lemma mk_eq_iff {e₁ e₂ : EtaleNbhd A I} {x₁ : e₁.Ring} {x₂ : e₂.Ring} :
    mk e₁ x₁ = mk e₂ x₂ ↔
      ∃ (e₃ : EtaleNbhd A I) (f₁ : e₁.Ring →ₐ[A] e₃.Ring) (f₂ : e₂.Ring →ₐ[A] e₃.Ring),
        e₃.sec.comp f₁ = e₁.sec ∧ e₃.sec.comp f₂ = e₂.sec ∧ f₁ x₁ = f₂ x₂ :=
  Quotient.eq (r := henselSetoid A I)

lemma mk_eq_of_hom {e₁ e₂ : EtaleNbhd A I} (f : e₁.Ring →ₐ[A] e₂.Ring)
    (hf : e₂.sec.comp f = e₁.sec) (x : e₁.Ring) :
    mk e₁ x = mk e₂ (f x) :=
  mk_eq_iff.mpr ⟨e₂, f, AlgHom.id A e₂.Ring, hf, AlgHom.comp_id _, rfl⟩

/-- Any two elements of `HenselRing A I` come from a single neighborhood `e`. -/
lemma exists_common_two (h₁ h₂ : HenselRing A I) :
    ∃ (e : EtaleNbhd A I) (x₁ x₂ : e.Ring), h₁ = mk e x₁ ∧ h₂ = mk e x₂ := by
  obtain ⟨⟨e₁, a₁⟩, rfl⟩ := Quotient.exists_rep h₁
  obtain ⟨⟨e₂, a₂⟩, rfl⟩ := Quotient.exists_rep h₂
  obtain ⟨e₃, f₁, f₂, hf₁, hf₂⟩ := EtaleNbhd.pair_dom e₁ e₂
  exact ⟨e₃, f₁ a₁, f₂ a₂, mk_eq_of_hom f₁ hf₁ a₁, mk_eq_of_hom f₂ hf₂ a₂⟩

/-- Any finite set of elements of `HenselRing A I` comes from a single neighborhood `e`. -/
lemma exists_common_finset (S : Finset (HenselRing A I)) :
    ∃ (e : EtaleNbhd A I) (lift : HenselRing A I → e.Ring), ∀ h ∈ S, mk e (lift h) = h := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨EtaleNbhd.base A I, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a S _ ih =>
    obtain ⟨eS, liftS, hS⟩ := ih
    obtain ⟨⟨ea, xa⟩, ha⟩ := Quotient.exists_rep a
    obtain ⟨e', fS, fa, hfS, hfa⟩ := EtaleNbhd.pair_dom eS ea
    refine ⟨e', fun h => if h = a then fa xa else fS (liftS h), fun h hh => ?_⟩
    rw [Finset.mem_insert] at hh
    rcases hh with rfl | hmem
    · simp only [↓reduceIte]
      exact (mk_eq_of_hom fa hfa xa).symm.trans ha
    · by_cases hha : h = a
      · subst hha; simp only [↓reduceIte]; exact (mk_eq_of_hom fa hfa xa).symm.trans ha
      · simp only [hha, ↓reduceIte]
        exact (mk_eq_of_hom fS hfS (liftS h)).symm.trans (hS h hmem)

/-- Equalize two elements `x, y : e.Ring` that become equal in `HenselRing A I`. -/
lemma exists_hom_eq_of_mk_eq {e : EtaleNbhd A I} {x y : e.Ring} (h : mk e x = mk e y) :
    ∃ (e' : EtaleNbhd A I) (f : e.Ring →ₐ[A] e'.Ring), e'.sec.comp f = e.sec ∧ f x = f y := by
  obtain ⟨e₁, f₁, f₂, hf₁, hf₂, heq⟩ := mk_eq_iff.mp h
  obtain ⟨e₂, g, hg, hcomm⟩ := EtaleNbhd.equalize_dom e e₁ f₁ f₂ hf₁ hf₂
  refine ⟨e₂, g.comp f₁, by rw [← AlgHom.comp_assoc, hg, hf₁], ?_⟩
  change g (f₁ x) = g (f₁ y)
  have hc : g (f₁ y) = g (f₂ y) := AlgHom.congr_fun hcomm y
  rw [heq, ← hc]

/-- Ring operations on `HenselRing A I` (defined via common neighborhood). -/
noncomputable def addAux (h₁ h₂ : HenselRing A I) : HenselRing A I :=
  let w := exists_common_two h₁ h₂
  mk w.choose (w.choose_spec.choose + w.choose_spec.choose_spec.choose)

lemma addAux_mk (e : EtaleNbhd A I) (x y : e.Ring) :
    addAux (mk e x) (mk e y) = mk e (x + y) := by
  unfold addAux
  set w := exists_common_two (mk e x) (mk e y)
  set e' := w.choose
  set x' := w.choose_spec.choose
  set y' := w.choose_spec.choose_spec.choose
  have hx : mk e x = mk e' x' := w.choose_spec.choose_spec.choose_spec.1
  have hy : mk e y = mk e' y' := w.choose_spec.choose_spec.choose_spec.2
  obtain ⟨e₁, f₁, f₂, hf₁, hf₂, hfx⟩ := mk_eq_iff.mp hx
  obtain ⟨e₂, g₁, g₂, hg₁, hg₂, hgy⟩ := mk_eq_iff.mp hy
  obtain ⟨e₃, k₁, k₂, hk₁, hk₂, hcommE⟩ := EtaleNbhd.pushout_dom e e₁ e₂ f₁ g₁ hf₁ hg₁
  -- Equalize k₁ ∘ f₂ and k₂ ∘ g₂ : e' → e₃
  obtain ⟨e₄, m, hm, heq'⟩ := EtaleNbhd.equalize_dom e' e₃ (k₁.comp f₂) (k₂.comp g₂)
    (by rw [← AlgHom.comp_assoc, hk₁, hf₂]) (by rw [← AlgHom.comp_assoc, hk₂, hg₂])
  refine mk_eq_iff.mpr ⟨e₄, m.comp (k₁.comp f₂), m.comp (k₁.comp f₁), ?_, ?_, ?_⟩
  · rw [← AlgHom.comp_assoc, hm, ← AlgHom.comp_assoc, hk₁, hf₂]
  · rw [← AlgHom.comp_assoc, hm, ← AlgHom.comp_assoc, hk₁, hf₁]
  · simp only [AlgHom.comp_apply, map_add]
    have h1 : m (k₁ (f₂ x')) = m (k₁ (f₁ x)) := by rw [hfx]
    have h2 : m (k₁ (f₂ y')) = m (k₁ (f₁ y)) := by
      have h_eq := AlgHom.congr_fun heq' y'
      change m (k₁ (f₂ y')) = m (k₂ (g₂ y')) at h_eq
      have h_ce : k₁ (f₁ y) = k₂ (g₁ y) := AlgHom.congr_fun hcommE y
      rw [h_eq, ← hgy, ← h_ce]
    rw [h1, h2]

noncomputable def mulAux (h₁ h₂ : HenselRing A I) : HenselRing A I :=
  let w := exists_common_two h₁ h₂
  mk w.choose (w.choose_spec.choose * w.choose_spec.choose_spec.choose)

lemma mulAux_mk (e : EtaleNbhd A I) (x y : e.Ring) :
    mulAux (mk e x) (mk e y) = mk e (x * y) := by
  unfold mulAux
  set w := exists_common_two (mk e x) (mk e y)
  set e' := w.choose
  set x' := w.choose_spec.choose
  set y' := w.choose_spec.choose_spec.choose
  have hx : mk e x = mk e' x' := w.choose_spec.choose_spec.choose_spec.1
  have hy : mk e y = mk e' y' := w.choose_spec.choose_spec.choose_spec.2
  obtain ⟨e₁, f₁, f₂, hf₁, hf₂, hfx⟩ := mk_eq_iff.mp hx
  obtain ⟨e₂, g₁, g₂, hg₁, hg₂, hgy⟩ := mk_eq_iff.mp hy
  obtain ⟨e₃, k₁, k₂, hk₁, hk₂, hcommE⟩ := EtaleNbhd.pushout_dom e e₁ e₂ f₁ g₁ hf₁ hg₁
  obtain ⟨e₄, m, hm, heq'⟩ := EtaleNbhd.equalize_dom e' e₃ (k₁.comp f₂) (k₂.comp g₂)
    (by rw [← AlgHom.comp_assoc, hk₁, hf₂]) (by rw [← AlgHom.comp_assoc, hk₂, hg₂])
  refine mk_eq_iff.mpr ⟨e₄, m.comp (k₁.comp f₂), m.comp (k₁.comp f₁), ?_, ?_, ?_⟩
  · rw [← AlgHom.comp_assoc, hm, ← AlgHom.comp_assoc, hk₁, hf₂]
  · rw [← AlgHom.comp_assoc, hm, ← AlgHom.comp_assoc, hk₁, hf₁]
  · simp only [AlgHom.comp_apply, map_mul]
    have h1 : m (k₁ (f₂ x')) = m (k₁ (f₁ x)) := by rw [hfx]
    have h2 : m (k₁ (f₂ y')) = m (k₁ (f₁ y)) := by
      have h_eq := AlgHom.congr_fun heq' y'
      change m (k₁ (f₂ y')) = m (k₂ (g₂ y')) at h_eq
      have h_ce : k₁ (f₁ y) = k₂ (g₁ y) := AlgHom.congr_fun hcommE y
      rw [h_eq, ← hgy, ← h_ce]
    rw [h1, h2]

noncomputable def negAux : HenselRing A I → HenselRing A I :=
  Quotient.lift (fun x => mk x.1 (-x.2)) (fun _ _ ⟨e₃, f₁, f₂, hf₁, hf₂, heq⟩ =>
    mk_eq_iff.mpr ⟨e₃, f₁, f₂, hf₁, hf₂, by rw [map_neg, map_neg, heq]⟩)

lemma negAux_mk (e : EtaleNbhd A I) (x : e.Ring) : negAux (mk e x) = mk e (-x) := rfl

lemma mk_zero_eq (e : EtaleNbhd A I) : mk e 0 = mk (EtaleNbhd.base A I) 0 := by
  obtain ⟨e', f₁, f₂, hf₁, hf₂⟩ := EtaleNbhd.pair_dom e (EtaleNbhd.base A I)
  exact mk_eq_iff.mpr ⟨e', f₁, f₂, hf₁, hf₂, by rw [map_zero, map_zero]⟩

lemma mk_one_eq (e : EtaleNbhd A I) : mk e 1 = mk (EtaleNbhd.base A I) 1 := by
  obtain ⟨e', f₁, f₂, hf₁, hf₂⟩ := EtaleNbhd.pair_dom e (EtaleNbhd.base A I)
  exact mk_eq_iff.mpr ⟨e', f₁, f₂, hf₁, hf₂, by rw [map_one, map_one]⟩

lemma exists_common_three (h₁ h₂ h₃ : HenselRing A I) :
    ∃ (e : EtaleNbhd A I) (x₁ x₂ x₃ : e.Ring), h₁ = mk e x₁ ∧ h₂ = mk e x₂ ∧ h₃ = mk e x₃ := by
  obtain ⟨e₁, a₁, a₂, rfl, rfl⟩ := exists_common_two h₁ h₂
  obtain ⟨⟨e₂, a₃⟩, rfl⟩ := Quotient.exists_rep h₃
  obtain ⟨e₃, f₁, f₂, hf₁, hf₂⟩ := EtaleNbhd.pair_dom e₁ e₂
  exact ⟨e₃, f₁ a₁, f₁ a₂, f₂ a₃,
    mk_eq_of_hom f₁ hf₁ a₁, mk_eq_of_hom f₁ hf₁ a₂, mk_eq_of_hom f₂ hf₂ a₃⟩

noncomputable instance instAdd : Add (HenselRing A I) := ⟨addAux⟩
noncomputable instance instZero : Zero (HenselRing A I) := ⟨mk (EtaleNbhd.base A I) 0⟩
noncomputable instance instNeg : Neg (HenselRing A I) := ⟨negAux⟩
noncomputable instance instMul : Mul (HenselRing A I) := ⟨mulAux⟩
noncomputable instance instOne : One (HenselRing A I) := ⟨mk (EtaleNbhd.base A I) 1⟩

noncomputable instance instCommRing : CommRing (HenselRing A I) where
  add := addAux
  add_assoc a b c := by
    obtain ⟨e, x, y, z, rfl, rfl, rfl⟩ := exists_common_three a b c
    change addAux (addAux (mk e x) (mk e y)) (mk e z) = addAux (mk e x) (addAux (mk e y) (mk e z))
    simp only [addAux_mk, add_assoc]
  zero := mk (EtaleNbhd.base A I) 0
  zero_add a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change addAux (mk (EtaleNbhd.base A I) 0) (mk e x) = mk e x
    rw [← mk_zero_eq e, addAux_mk, zero_add]
  add_zero a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change addAux (mk e x) (mk (EtaleNbhd.base A I) 0) = mk e x
    rw [← mk_zero_eq e, addAux_mk, add_zero]
  neg := negAux
  neg_add_cancel a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change addAux (negAux (mk e x)) (mk e x) = mk (EtaleNbhd.base A I) 0
    rw [negAux_mk, addAux_mk, neg_add_cancel, mk_zero_eq]
  add_comm a b := by
    obtain ⟨e, x, y, rfl, rfl⟩ := exists_common_two a b
    change addAux (mk e x) (mk e y) = addAux (mk e y) (mk e x)
    simp only [addAux_mk, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := mulAux
  mul_assoc a b c := by
    obtain ⟨e, x, y, z, rfl, rfl, rfl⟩ := exists_common_three a b c
    change mulAux (mulAux (mk e x) (mk e y)) (mk e z) = mulAux (mk e x) (mulAux (mk e y) (mk e z))
    simp only [mulAux_mk, mul_assoc]
  one := mk (EtaleNbhd.base A I) 1
  one_mul a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change mulAux (mk (EtaleNbhd.base A I) 1) (mk e x) = mk e x
    rw [← mk_one_eq e, mulAux_mk, one_mul]
  mul_one a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change mulAux (mk e x) (mk (EtaleNbhd.base A I) 1) = mk e x
    rw [← mk_one_eq e, mulAux_mk, mul_one]
  left_distrib a b c := by
    obtain ⟨e, x, y, z, rfl, rfl, rfl⟩ := exists_common_three a b c
    change mulAux (mk e x) (addAux (mk e y) (mk e z)) =
      addAux (mulAux (mk e x) (mk e y)) (mulAux (mk e x) (mk e z))
    simp only [addAux_mk, mulAux_mk, left_distrib]
  right_distrib a b c := by
    obtain ⟨e, x, y, z, rfl, rfl, rfl⟩ := exists_common_three a b c
    change mulAux (addAux (mk e x) (mk e y)) (mk e z) =
      addAux (mulAux (mk e x) (mk e z)) (mulAux (mk e y) (mk e z))
    simp only [addAux_mk, mulAux_mk, right_distrib]
  zero_mul a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change mulAux (mk (EtaleNbhd.base A I) 0) (mk e x) = mk (EtaleNbhd.base A I) 0
    rw [← mk_zero_eq e, mulAux_mk, zero_mul, mk_zero_eq]
  mul_zero a := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep a
    change mulAux (mk e x) (mk (EtaleNbhd.base A I) 0) = mk (EtaleNbhd.base A I) 0
    rw [← mk_zero_eq e, mulAux_mk, mul_zero, mk_zero_eq]
  mul_comm a b := by
    obtain ⟨e, x, y, rfl, rfl⟩ := exists_common_two a b
    change mulAux (mk e x) (mk e y) = mulAux (mk e y) (mk e x)
    simp only [mulAux_mk, mul_comm]

/-- Canonical ring homomorphism `e.Ring →+* HenselRing A I`. -/
noncomputable def toHensel (e : EtaleNbhd A I) : e.Ring →+* HenselRing A I where
  toFun := mk e
  map_one' := mk_one_eq e
  map_mul' x y := (mulAux_mk e x y).symm
  map_zero' := mk_zero_eq e
  map_add' x y := (addAux_mk e x y).symm

/-- Canonical structure map `η : A →+* HenselRing A I`. -/
noncomputable def η (A : Type u) [CommRing A] (I : Ideal A) : A →+* HenselRing A I :=
  (toHensel (EtaleNbhd.base A I)).comp (algebraMap A (EtaleNbhd.base A I).Ring)

lemma toHensel_algebraMap (e : EtaleNbhd A I) (a : A) :
    toHensel e (algebraMap A e.Ring a) = η A I a := by
  obtain ⟨e', f₁, f₂, hf₁, hf₂⟩ := EtaleNbhd.pair_dom e (EtaleNbhd.base A I)
  exact mk_eq_iff.mpr ⟨e', f₁, f₂, hf₁, hf₂, by rw [f₁.commutes, f₂.commutes]⟩

/-- Canonical projection `pH : HenselRing A I →+* A ⧸ I`. -/
noncomputable def pH (A : Type u) [CommRing A] (I : Ideal A) : HenselRing A I →+* A ⧸ I where
  toFun := Quotient.lift (fun x => x.1.sec x.2) (fun x y ⟨e₃, f₁, f₂, hf₁, hf₂, heq⟩ => by
    have h1 : e₃.sec (f₁ x.2) = x.1.sec x.2 := AlgHom.congr_fun hf₁ x.2
    have h2 : e₃.sec (f₂ y.2) = y.1.sec y.2 := AlgHom.congr_fun hf₂ y.2
    rw [← h1, ← h2, heq])
  map_one' := by
    change (EtaleNbhd.base A I).sec 1 = 1
    exact map_one _
  map_mul' a b := by
    obtain ⟨e, x, y, rfl, rfl⟩ := exists_common_two a b
    rw [show mk e x * mk e y = mk e (x * y) from mulAux_mk e x y]
    change e.sec (x * y) = e.sec x * e.sec y
    exact map_mul _ x y
  map_zero' := by
    change (EtaleNbhd.base A I).sec 0 = 0
    exact map_zero _
  map_add' a b := by
    obtain ⟨e, x, y, rfl, rfl⟩ := exists_common_two a b
    rw [show mk e x + mk e y = mk e (x + y) from addAux_mk e x y]
    change e.sec (x + y) = e.sec x + e.sec y
    exact map_add _ x y

@[simp]
lemma pH_mk (e : EtaleNbhd A I) (x : e.Ring) : pH A I (mk e x) = e.sec x := rfl

@[simp]
lemma pH_η (a : A) : pH A I (η A I a) = Ideal.Quotient.mk I a :=
  (EtaleNbhd.base A I).sec.commutes a

/-- For a formally smooth surjection `algebraMap B Q` with a ring section `r : Q →+* B`,
its kernel `K` satisfies `K ≤ K • K` (stated over abstract `[CommRing B]` to avoid `whnf`). -/
lemma ker_le_sq_of_formallySmooth_retraction {B Q : Type u} [CommRing B] [CommRing Q]
    [Algebra B Q] [Algebra.FormallySmooth B Q] (r : Q →+* B)
    (hr : ∀ q : Q, algebraMap B Q (r q) = q) :
    RingHom.ker (algebraMap B Q) ≤
      RingHom.ker (algebraMap B Q) • RingHom.ker (algebraMap B Q) := by
  let K : Ideal B := RingHom.ker (algebraMap B Q)
  let Kbar : Ideal (B ⧸ K ^ 2) := K.map (Ideal.Quotient.mk (K ^ 2))
  have hKbar_sq : Kbar ^ 2 = ⊥ := by
    dsimp only [Kbar]
    rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro k hk
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hk
  let qToQ : Q →ₐ[B] (B ⧸ K ^ 2) ⧸ Kbar :=
    { toRingHom := ((Ideal.Quotient.mk Kbar).comp (Ideal.Quotient.mk (K ^ 2))).comp r
      commutes' := fun z => by
        change Ideal.Quotient.mk Kbar (Ideal.Quotient.mk (K ^ 2) (r (algebraMap B Q z))) =
          Ideal.Quotient.mk Kbar (Ideal.Quotient.mk (K ^ 2) z)
        rw [Ideal.Quotient.eq, ← map_sub]
        apply Ideal.mem_map_of_mem
        rw [RingHom.mem_ker, map_sub, hr, sub_self] }
  obtain ⟨g, _⟩ := Algebra.FormallySmooth.comp_surjective B Q Kbar hKbar_sq qToQ
  intro k hk
  have h0 : Ideal.Quotient.mk (K ^ 2) k = 0 := by
    have h1 : algebraMap B (B ⧸ K ^ 2) k = g (algebraMap B Q k) := (g.commutes k).symm
    change Ideal.Quotient.mk (K ^ 2) k = g (algebraMap B Q k) at h1
    rw [RingHom.mem_ker.mp hk, map_zero] at h1
    exact h1
  rw [Ideal.Quotient.eq_zero_iff_mem, sq] at h0
  exact h0

/-- Abstract helper avoiding `whnf` on `MvPolynomial ⧸ K` when finding the annihilator `u`
with `sec u = 1` and `u * x ∈ I D`. -/
lemma exists_annihilator_of_etale_sec {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
    [Algebra.Etale A D] (I : Ideal A) (sec : D →ₐ[A] A ⧸ I) (x : D) (hx0 : sec x = 0) :
    ∃ u : D, sec u = 1 ∧ u * x ∈ I.map (algebraMap A D) := by
  let Be := TensorProduct A (A ⧸ I) D
  have _etBe : Algebra.Etale (A ⧸ I) Be := Algebra.Etale.baseChange A D (A ⧸ I)
  let fBe : Be →ₐ[A] (A ⧸ I) :=
    Algebra.TensorProduct.lift (AlgHom.id A (A ⧸ I)) sec (fun _ _ => Commute.all _ _)
  let s : Be →ₐ[A ⧸ I] (A ⧸ I) :=
    { toRingHom := fBe.toRingHom
      commutes' := fun b => by
        change fBe (b ⊗ₜ[A] (1 : D)) = b
        dsimp only [fBe]
        rw [Algebra.TensorProduct.lift_tmul]
        change b * sec 1 = b
        rw [map_one, mul_one] }
  let _algBeQ : Algebra Be (A ⧸ I) := s.toRingHom.toAlgebra
  have _towerBe : IsScalarTower (A ⧸ I) Be (A ⧸ I) :=
    ⟨fun b z q => by
      change s (b • z) * q = b * (s z * q)
      rw [map_smul, smul_eq_mul, mul_assoc]⟩
  have _etQ : Algebra.Etale (A ⧸ I) (A ⧸ I) := by
    have hfu : Algebra.FormallyUnramified (A ⧸ I) (A ⧸ I) := by
      refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_⟩
      have hL : (LinearMap.id : Ω[A ⧸ I⁄A ⧸ I] →ₗ[A ⧸ I] Ω[A ⧸ I⁄A ⧸ I]) = 0 := by
        ext b; exact Derivation.map_algebraMap _ b
      exact LinearMap.congr_fun hL ω
    have hfs : Algebra.FormallySmooth (A ⧸ I) (A ⧸ I) := by
      rw [Algebra.FormallySmooth.iff_comp_surjective]
      intro T _ _ N _ u
      exact ⟨Algebra.ofId (A ⧸ I) T, Subsingleton.elim _ _⟩
    exact ⟨Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨hfu, hfs⟩,
      Algebra.FinitePresentation.self (A ⧸ I)⟩
  have _etBeQ : Algebra.Etale Be (A ⧸ I) := etale_of_etale_of_etale (A ⧸ I) Be (A ⧸ I)
  have _fsBeQ : Algebra.FormallySmooth Be (A ⧸ I) := formallySmooth_of_formallyEtale
  have _ftBe : Algebra.FiniteType (A ⧸ I) Be :=
    Algebra.FiniteType.of_finitePresentation (R := A ⧸ I) (A := Be)
  let K : Ideal Be := RingHom.ker s.toRingHom
  have hK_fg : K.FG := by
    classical
    obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := A ⧸ I) (A := Be)
    let G : Finset Be := S.image (fun c => c - algebraMap (A ⧸ I) Be (s c))
    refine ⟨G, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨c, _, rfl⟩ := hz
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change s (c - algebraMap (A ⧸ I) Be (s c)) = 0
      rw [map_sub, s.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · intro z hz
      rw [RingHom.mem_ker] at hz
      have hsub : ∀ w : Be, w - algebraMap (A ⧸ I) Be (s w) ∈ Ideal.span (G : Set Be) := by
        let J := Ideal.span (G : Set Be)
        have hmem_subalg : Algebra.adjoin (A ⧸ I) (S : Set Be) ≤
            { carrier := {w : Be | w - algebraMap (A ⧸ I) Be (s w) ∈ J}
              mul_mem' := fun {a b} ha hb => by
                change a * b - algebraMap (A ⧸ I) Be (s (a * b)) ∈ J
                rw [map_mul, map_mul]
                have hEq : a * b - algebraMap (A ⧸ I) Be (s a) * algebraMap (A ⧸ I) Be (s b) =
                    (a - algebraMap (A ⧸ I) Be (s a)) * b +
                    algebraMap (A ⧸ I) Be (s a) * (b - algebraMap (A ⧸ I) Be (s b)) := by ring
                rw [hEq]
                exact J.add_mem (J.mul_mem_right b ha) (J.mul_mem_left _ hb)
              add_mem' := fun {a b} ha hb => by
                change a + b - algebraMap (A ⧸ I) Be (s (a + b)) ∈ J
                rw [map_add, map_add, show a + b - (algebraMap (A ⧸ I) Be (s a) +
                  algebraMap (A ⧸ I) Be (s b)) =
                  (a - algebraMap (A ⧸ I) Be (s a)) + (b - algebraMap (A ⧸ I) Be (s b)) by ring]
                exact J.add_mem ha hb
              algebraMap_mem' := fun b => by
                change algebraMap (A ⧸ I) Be b -
                  algebraMap (A ⧸ I) Be (s (algebraMap (A ⧸ I) Be b)) ∈ J
                rw [s.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
                exact J.zero_mem } := by
          rw [Algebra.adjoin_le_iff]
          intro c hc
          exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc))
        intro w
        exact hmem_subalg (hS.symm ▸ Algebra.mem_top)
      have h1 := hsub z
      change s z = 0 at hz
      rw [hz, map_zero, sub_zero] at h1
      exact h1
  have hK_le : K ≤ K • K :=
    ker_le_sq_of_formallySmooth_retraction (B := Be) (Q := A ⧸ I) (algebraMap (A ⧸ I) Be)
      (fun q => by
        change s (algebraMap (A ⧸ I) Be q) = q
        rw [s.commutes, Algebra.algebraMap_self, RingHom.id_apply])
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul K K hK_fg hK_le
  have hsurj_Be : Function.Surjective (fun y : D => (1 : A ⧸ I) ⊗ₜ[A] y) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul b y =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨a • y, ?_⟩
      dsimp only
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁⟩ := h₁
      obtain ⟨y₂, hy₂⟩ := h₂
      exact ⟨y₁ + y₂, by dsimp only at hy₁ hy₂ ⊢; rw [TensorProduct.tmul_add, hy₁, hy₂]⟩
  obtain ⟨u, hu⟩ := hsurj_Be r
  have hsec_u : sec u = 1 := by
    have hsr : s r = 1 := by
      have h0 : s (r - 1) = 0 := RingHom.mem_ker.mp hr_sub
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0
    rw [← hu] at hsr
    change (1 : A ⧸ I) * sec u = 1 at hsr
    rwa [one_mul] at hsr
  have h1ux : (1 : A ⧸ I) ⊗ₜ[A] (u * x) = 0 := by
    have hxK : (1 : A ⧸ I) ⊗ₜ[A] x ∈ K := by
      rw [RingHom.mem_ker]
      change (1 : A ⧸ I) * sec x = 0
      rw [one_mul, hx0]
    have h0 := hr_ann _ hxK
    rw [← hu, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h0
    exact h0
  have hux_mem : u * x ∈ I.map (algebraMap A D) := by
    have hsm : u * x ∈ I • (⊤ : Submodule A D) :=
      (mem_smul_top_iff_one_tmul_eq_zero I (u * x)).mpr h1ux
    refine Submodule.smul_induction_on hsm ?_ ?_
    · intro a ha y _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem _ ha)
    · intro y₁ y₂ hy₁ hy₂; exact Ideal.add_mem _ hy₁ hy₂
  exact ⟨u, hsec_u, hux_mem⟩

/-- `I.map η = RingHom.ker (pH A I)` and `quotientMapInduced I (η A I)` is bijective! -/
lemma map_η_eq_ker_pH (A : Type u) [CommRing A] (I : Ideal A) :
    I.map (η A I) = RingHom.ker (pH A I) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, pH_η]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  · intro h hh
    rw [RingHom.mem_ker] at hh
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep h
    have hx0 : e.sec x = 0 := hh
    obtain ⟨u, hsec_u, hux_mem⟩ := exists_annihilator_of_etale_sec I e.sec x hx0
    -- Localize e.Ring at u!
    let Du := Localization.Away u
    have _et_eu : Algebra.Etale e.Ring Du := etale_of_isLocalization_away u Du
    have _et_Au : Algebra.Etale A Du := Algebra.Etale.comp A e.Ring Du
    let sec_u : Du →ₐ[A] A ⧸ I :=
      { toRingHom := liftLocalizationAway u e.sec.toRingHom (hsec_u.symm ▸ isUnit_one)
        commutes' := fun a => by
          change liftLocalizationAway u e.sec.toRingHom _
              (algebraMap e.Ring Du (algebraMap A e.Ring a)) = Ideal.Quotient.mk I a
          rw [liftLocalizationAway_algebraMap]
          exact e.sec.commutes a }
    obtain ⟨eu, iso_u, hiso_u⟩ := EtaleNbhd.of_etale_alg (A := A) (I := I) Du sec_u
    let f_u : e.Ring →ₐ[A] eu.Ring := iso_u.symm.toAlgHom.comp (IsScalarTower.toAlgHom A e.Ring Du)
    have hf_u : eu.sec.comp f_u = e.sec := by
      ext y
      have h1 := AlgHom.congr_fun hiso_u (f_u y)
      change sec_u (iso_u (iso_u.symm (algebraMap e.Ring Du y))) = eu.sec (f_u y) at h1
      rw [iso_u.apply_symm_apply] at h1
      change eu.sec (f_u y) = e.sec y
      rw [← h1]
      exact liftLocalizationAway_algebraMap u e.sec.toRingHom (hsec_u.symm ▸ isUnit_one) y
    have hmk_eq : mk e x = mk eu (f_u x) := mk_eq_of_hom f_u hf_u x
    change mk e x ∈ Ideal.map (η A I) I
    rw [hmk_eq]
    -- In Du, algebraMap e.Ring Du x = u⁻¹ * algebraMap e.Ring Du (u * x) ∈ I.map (algebraMap A Du)
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := Du) u
    have hx_Du : algebraMap e.Ring Du x ∈ I.map (algebraMap A Du) := by
      have h1 : algebraMap e.Ring Du (u * x) ∈ I.map (algebraMap A Du) := by
        rw [IsScalarTower.algebraMap_eq A e.Ring Du, ← Ideal.map_map]
        exact Ideal.mem_map_of_mem _ hux_mem
      have hEq : algebraMap e.Ring Du x = (↑v⁻¹ : Du) * algebraMap e.Ring Du (u * x) := by
        rw [map_mul, ← mul_assoc, ← hv, Units.inv_mul, one_mul]
      rw [hEq]
      exact Ideal.mul_mem_left _ _ h1
    have hfx_mem : f_u x ∈ I.map (algebraMap A eu.Ring) := by
      have h1 := Ideal.mem_map_of_mem iso_u.symm.toRingHom hx_Du
      rw [Ideal.map_map] at h1
      have hcomp : iso_u.symm.toRingHom.comp (algebraMap A Du) = algebraMap A eu.Ring := by
        ext a; exact iso_u.symm.commutes a
      rw [hcomp] at h1
      exact h1
    have hfin := Ideal.mem_map_of_mem (toHensel eu) hfx_mem
    rw [Ideal.map_map] at hfin
    have hcomp2 : (toHensel eu).comp (algebraMap A eu.Ring) = η A I := by
      ext a; exact toHensel_algebraMap eu a
    rw [hcomp2] at hfin
    exact hfin

end HenselRing


namespace HenselRing

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Equalize finitely many pairs `(x, y)` in `e.Ring` that agree in `HenselRing A I`. -/
lemma exists_hom_eq_finset {e : EtaleNbhd A I} (S : Finset (e.Ring × e.Ring))
    (hS : ∀ p ∈ S, mk e p.1 = mk e p.2) :
    ∃ (e' : EtaleNbhd A I) (f : e.Ring →ₐ[A] e'.Ring),
      e'.sec.comp f = e.sec ∧ ∀ p ∈ S, f p.1 = f p.2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨e, AlgHom.id A e.Ring, AlgHom.comp_id _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a S _ ih =>
    obtain ⟨e₁, f₁, hf₁, hS₁⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have ha : mk e₁ (f₁ a.1) = mk e₁ (f₁ a.2) := by
      rw [← mk_eq_of_hom f₁ hf₁ a.1, ← mk_eq_of_hom f₁ hf₁ a.2]
      exact hS a (Finset.mem_insert_self a S)
    obtain ⟨e₂, f₂, hf₂, ha₂⟩ := exists_hom_eq_of_mk_eq ha
    refine ⟨e₂, f₂.comp f₁, by rw [← AlgHom.comp_assoc, hf₂, hf₁], fun p hp => ?_⟩
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hmem
    · exact ha₂
    · change f₂ (f₁ p.1) = f₂ (f₁ p.2)
      rw [hS₁ p hmem]

/-- Chain rule for Kähler differentials on `MvPolynomial (Fin m) R`. -/
lemma kaehler_D_mvPolynomial {R : Type u} [CommRing R] {m : ℕ} (F : MvPolynomial (Fin m) R) :
    KaehlerDifferential.D R (MvPolynomial (Fin m) R) F =
      ∑ k : Fin m, MvPolynomial.pderiv k F •
        KaehlerDifferential.D R (MvPolynomial (Fin m) R) (MvPolynomial.X k) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    have hD : KaehlerDifferential.D R (MvPolynomial (Fin m) R) (MvPolynomial.C r) = 0 :=
      Derivation.map_algebraMap _ r
    rw [hD]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.pderiv_C, zero_smul]
  | add f g hf hg =>
    rw [map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, add_smul]
  | mul_X f i hf =>
    rw [Derivation.leibniz, hf, Finset.smul_sum]
    have hXi : f • KaehlerDifferential.D R (MvPolynomial (Fin m) R) (MvPolynomial.X i) =
        ∑ k : Fin m, (f * MvPolynomial.pderiv k (MvPolynomial.X i)) •
          KaehlerDifferential.D R (MvPolynomial (Fin m) R) (MvPolynomial.X k) := by
      simp only [MvPolynomial.pderiv_X, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hXi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_smul, smul_smul,
      mul_comm (MvPolynomial.X i)]

/-- Express membership in `Ideal.span (F : Set R)` as an explicit finite sum over `F`. -/
lemma exists_sum_of_mem_span_finset {R : Type u} [CommRing R] (F : Finset R)
    {x : R} (hx : x ∈ Ideal.span (F : Set R)) :
    ∃ c : R → R, x = ∑ p ∈ F, c p * p := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hyF : y ∈ F := Finset.mem_coe.mp hy
    refine ⟨fun p => if p = y then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single y]
    · simp
    · intro p _ hpy; simp [hpy]
    · intro h; exact (h hyF).elim
  · exact ⟨fun _ => 0, by simp⟩
  · intro a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩
    refine ⟨fun p => ca p + cb p, ?_⟩
    rw [hca, hcb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (add_mul _ _ _).symm
  · intro r a _ ⟨ca, hca⟩
    refine ⟨fun p => r * ca p, ?_⟩
    rw [smul_eq_mul, hca, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm

/-- Express membership in `(Ideal.span (F : Set R)) ^ 2` as a double sum over `F × F`. -/
lemma exists_double_sum_of_mem_span_finset_sq {R : Type u} [CommRing R] (F : Finset R)
    {x : R} (hx : x ∈ (Ideal.span (F : Set R)) ^ 2) :
    ∃ c : R → R → R, x = ∑ p ∈ F, ∑ q ∈ F, c p q * (p * q) := by
  classical
  rw [sq] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨ca, hca⟩ := exists_sum_of_mem_span_finset F ha
    obtain ⟨cb, hcb⟩ := exists_sum_of_mem_span_finset F hb
    refine ⟨fun p q => ca p * cb q, ?_⟩
    rw [hca, hcb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  · intro a b ⟨ca, hca⟩ ⟨cb, hcb⟩
    refine ⟨fun p q => ca p q + cb p q, ?_⟩
    rw [hca, hcb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring

/-- Lift a polynomial `P : MvPolynomial (Fin m) (HenselRing A I)` using a coefficient lift
`lift : HenselRing A I → e.Ring`. -/
noncomputable def liftPoly {m : ℕ} (e : EtaleNbhd A I) (lift : HenselRing A I → e.Ring)
    (P : MvPolynomial (Fin m) (HenselRing A I)) : MvPolynomial (Fin m) e.Ring :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (lift (P.coeff d))

lemma map_liftPoly {m : ℕ} (e : EtaleNbhd A I) (lift : HenselRing A I → e.Ring)
    (P : MvPolynomial (Fin m) (HenselRing A I))
    (hlift : ∀ d ∈ P.support, mk e (lift (P.coeff d)) = P.coeff d) :
    MvPolynomial.map (toHensel e) (liftPoly e lift P) = P := by
  classical
  unfold liftPoly
  rw [map_sum]
  have h1 : ∑ d ∈ P.support,
        (MvPolynomial.map (toHensel e)) (MvPolynomial.monomial d (lift (P.coeff d))) =
      ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.map_monomial]
    congr 1
    exact hlift d hd
  rw [h1]
  exact (MvPolynomial.as_sum P).symm

/-- A finitely presented quotient `S[X_1,...,X_m] / ⟨F⟩` is formally smooth over `S`
whenever there exist `G j` with `G j - X j ∈ ⟨F⟩` and `p(G) ∈ ⟨F⟩^2` for all `p ∈ F`. -/
lemma formallySmooth_quotient_of_lift_sq {S : Type u} [CommRing S] {m : ℕ}
    (F : Finset (MvPolynomial (Fin m) S)) (G : Fin m → MvPolynomial (Fin m) S)
    (hG_sub :
      ∀ j : Fin m, G j - MvPolynomial.X j ∈ Ideal.span (F : Set (MvPolynomial (Fin m) S)))
    (hG_sq :
      ∀ p ∈ F, MvPolynomial.aeval G p ∈ Ideal.span (F : Set (MvPolynomial (Fin m) S)) ^ 2) :
    Algebra.FormallySmooth S
      (MvPolynomial (Fin m) S ⧸ Ideal.span (F : Set (MvPolynomial (Fin m) S))) := by
  let L : Ideal (MvPolynomial (Fin m) S) := Ideal.span (F : Set (MvPolynomial (Fin m) S))
  let f : MvPolynomial (Fin m) S →ₐ[S] (MvPolynomial (Fin m) S ⧸ L) := Ideal.Quotient.mkₐ S L
  have hker : RingHom.ker f.toRingHom = L := Ideal.mk_ker
  rw [Algebra.FormallySmooth.iff_split_surjection f Ideal.Quotient.mk_surjective]
  have hker_aeval : ∀ w ∈ L,
      ((Ideal.Quotient.mkₐ S (RingHom.ker f.toRingHom ^ 2)).comp
        (MvPolynomial.aeval G)) w = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro p hp
      change Ideal.Quotient.mk (RingHom.ker f.toRingHom ^ 2) (MvPolynomial.aeval G p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hker]
      exact hG_sq p (Finset.mem_coe.mp hp)
    · exact map_zero _
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero]
  let g : (MvPolynomial (Fin m) S ⧸ L) →ₐ[S]
      MvPolynomial (Fin m) S ⧸ RingHom.ker f.toRingHom ^ 2 :=
    Ideal.Quotient.liftₐ L
      ((Ideal.Quotient.mkₐ S (RingHom.ker f.toRingHom ^ 2)).comp (MvPolynomial.aeval G))
      hker_aeval
  refine ⟨g, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change f.kerSquareLift (Ideal.Quotient.mk (RingHom.ker f.toRingHom ^ 2)
    (MvPolynomial.aeval G (MvPolynomial.X j))) = Ideal.Quotient.mk L (MvPolynomial.X j)
  rw [MvPolynomial.aeval_X]
  change Ideal.Quotient.mk L (G j) = Ideal.Quotient.mk L (MvPolynomial.X j)
  rw [Ideal.Quotient.eq]
  exact hG_sub j

/-- Descend any étale `HenselRing A I`-algebra `E` to a presented étale `A`-algebra
over some `e₁ : EtaleNbhd A I`. -/
lemma etale_descent_to_nbhd (A : Type u) [CommRing A] (I : Ideal A)
    (E : Type u) [CommRing E] [Algebra (HenselRing A I) E]
    (hetE : Algebra.Etale (HenselRing A I) E) :
    ∃ (m : ℕ) (f : MvPolynomial (Fin m) (HenselRing A I) →ₐ[HenselRing A I] E)
      (F : Finset (MvPolynomial (Fin m) (HenselRing A I)))
      (e₁ : EtaleNbhd A I)
      (lp₁ : MvPolynomial (Fin m) (HenselRing A I) →
        MvPolynomial (Fin m) (AlgViaRing (algebraMap A e₁.Ring))),
      Function.Surjective f ∧
      Ideal.span (F : Set (MvPolynomial (Fin m) (HenselRing A I))) = RingHom.ker f.toRingHom ∧
      (∀ p ∈ F,
        MvPolynomial.map ((toHensel e₁).comp (RingHom.id e₁.Ring :
          AlgViaRing (algebraMap A e₁.Ring) →+* e₁.Ring)) (lp₁ p) = p) ∧
      Algebra.Etale A
        (MvPolynomial (Fin m) (AlgViaRing (algebraMap A e₁.Ring)) ⧸
          Ideal.span (lp₁ '' (F : Set (MvPolynomial (Fin m) (HenselRing A I))))) := by
  classical
  let H := HenselRing A I
  -- Step 1: Finite presentation of E over H
  obtain ⟨m, f, hf_surj, ⟨F, hF⟩⟩ := Algebra.FinitePresentation.out (R := H) (A := E)
  let L : Ideal (MvPolynomial (Fin m) H) := RingHom.ker f.toRingHom
  have hFL : Ideal.span (F : Set (MvPolynomial (Fin m) H)) = L := hF
  -- Step 2: FormallySmooth splitting witness G and cG, cSq
  have _fsE : Algebra.FormallySmooth H E := formallySmooth_of_formallyEtale
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection f hf_surj).mp _fsE
  have hliftG : ∀ j : Fin m, ∃ q : MvPolynomial (Fin m) H,
      Ideal.Quotient.mk (L ^ 2) q = g (f (MvPolynomial.X j)) :=
    fun j => Ideal.Quotient.mk_surjective _
  choose G hG using hliftG
  have hG_sub : ∀ j : Fin m, G j - MvPolynomial.X j ∈ L := by
    intro j
    rw [RingHom.mem_ker]
    change f (G j - MvPolynomial.X j) = 0
    have h1 : f (G j) = f.kerSquareLift (Ideal.Quotient.mk (L ^ 2) (G j)) := rfl
    have h2 : f.kerSquareLift (g (f (MvPolynomial.X j))) = f (MvPolynomial.X j) :=
      AlgHom.congr_fun hg (f (MvPolynomial.X j))
    rw [map_sub, h1, hG j, h2, sub_self]
  have hG_sq : ∀ p : MvPolynomial (Fin m) H, p ∈ F → MvPolynomial.aeval G p ∈ L ^ 2 := by
    intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have haeval : Ideal.Quotient.mk (L ^ 2) (MvPolynomial.aeval G p) = g (f p) := by
      have hEq : (Ideal.Quotient.mkₐ H (L ^ 2)).comp (MvPolynomial.aeval G) = g.comp f := by
        apply MvPolynomial.algHom_ext; intro j
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
        exact hG j
      exact AlgHom.congr_fun hEq p
    rw [haeval]
    have hpL : p ∈ L := by rw [← hFL]; exact Ideal.subset_span (Finset.mem_coe.mpr hp)
    have hfp : f p = 0 := RingHom.mem_ker.mp hpL
    rw [hfp, map_zero]
  have hex_cG : ∀ j : Fin m, ∃ c : MvPolynomial (Fin m) H → MvPolynomial (Fin m) H,
      G j - MvPolynomial.X j = ∑ p ∈ F, c p * p :=
    fun j => exists_sum_of_mem_span_finset F (by rw [hFL]; exact hG_sub j)
  choose cG hcG using hex_cG
  have hex_cSq : ∀ p : MvPolynomial (Fin m) H,
      ∃ c : MvPolynomial (Fin m) H → MvPolynomial (Fin m) H → MvPolynomial (Fin m) H,
        p ∈ F → MvPolynomial.aeval G p = ∑ q₁ ∈ F, ∑ q₂ ∈ F, c q₁ q₂ * (q₁ * q₂) := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨c, hc⟩ := exists_double_sum_of_mem_span_finset_sq F (by rw [hFL]; exact hG_sq p hp)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ _ => 0, fun h => (hp h).elim⟩
  choose cSq hcSq using hex_cSq
  -- Step 3: FormallyUnramified Jacobian witness cU, cJ
  let eEL : (MvPolynomial (Fin m) H ⧸ L) ≃ₐ[H] E := Ideal.quotientKerAlgEquivOfSurjective hf_surj
  have _etEL : Algebra.Etale H (MvPolynomial (Fin m) H ⧸ L) := Algebra.Etale.of_equiv eEL.symm
  have _subΩ : Subsingleton Ω[MvPolynomial (Fin m) H ⧸ L⁄H] :=
    Algebra.FormallyEtale.subsingleton_kaehlerDifferential
  have hjac : ∀ j : Fin m, ∃ cU : MvPolynomial (Fin m) H → MvPolynomial (Fin m) H,
      ∀ k : Fin m,
        (∑ p ∈ F, cU p * MvPolynomial.pderiv k p) - (if j = k then 1 else 0) ∈ L := by
    intro j
    have hmem : (1 : MvPolynomial (Fin m) H ⧸ L) ⊗ₜ[MvPolynomial (Fin m) H]
        KaehlerDifferential.D H (MvPolynomial (Fin m) H) (MvPolynomial.X j) ∈
        LinearMap.range (conormalMap H (MvPolynomial (Fin m) H) L) := by
      rw [← ker_mapBaseChange_quotient_eq_range_conormalMap, LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    obtain ⟨cotX, hcotX⟩ := hmem
    obtain ⟨xL, rfl⟩ := L.toCotangent_surjective cotX
    rw [conormalMap_toCotangent] at hcotX
    have hxL_span : xL.1 ∈ Ideal.span (F : Set _) := by rw [hFL]; exact xL.2
    obtain ⟨cU, hcU⟩ := exists_sum_of_mem_span_finset F hxL_span
    refine ⟨cU, fun k => ?_⟩
    -- Apply pderiv k (lifted through KaehlerDifferential) to hcotX!
    let pk : Ω[MvPolynomial (Fin m) H⁄H] →ₗ[MvPolynomial (Fin m) H] MvPolynomial (Fin m) H :=
      Derivation.liftKaehlerDifferential (MvPolynomial.pderiv k)
    let evalK : ((MvPolynomial (Fin m) H ⧸ L) ⊗[MvPolynomial (Fin m) H]
        Ω[MvPolynomial (Fin m) H⁄H]) →ₗ[MvPolynomial (Fin m) H] (MvPolynomial (Fin m) H ⧸ L) :=
      TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun ω => b * Ideal.Quotient.mk L (pk ω)
              map_add' := fun u v => by rw [map_add, map_add, mul_add]
              map_smul' := fun r u => by
                rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
                change b * (Ideal.Quotient.mk L r * Ideal.Quotient.mk L (pk u)) =
                  Ideal.Quotient.mk L r * (b * Ideal.Quotient.mk L (pk u))
                ring }
          map_add' := fun b₁ b₂ => LinearMap.ext fun ω => by
            change (b₁ + b₂) * _ = b₁ * _ + b₂ * _; ring
          map_smul' := fun r b => LinearMap.ext fun ω => by
            change (Ideal.Quotient.mk L r * b) * _ = Ideal.Quotient.mk L r * (b * _); ring }
    have h0 := congrArg evalK hcotX
    change (1 : MvPolynomial (Fin m) H ⧸ L) *
        Ideal.Quotient.mk L (pk (KaehlerDifferential.D H _ xL.1)) =
      (1 : MvPolynomial (Fin m) H ⧸ L) *
        Ideal.Quotient.mk L (pk (KaehlerDifferential.D H _ (MvPolynomial.X j))) at h0
    rw [one_mul, one_mul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.pderiv_X, Pi.single_apply,
      hcU, map_sum] at h0
    have hsum_mod : Ideal.Quotient.mk L (∑ p ∈ F, MvPolynomial.pderiv k (cU p * p)) =
        Ideal.Quotient.mk L (∑ p ∈ F, cU p * MvPolynomial.pderiv k p) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      have hp0 : Ideal.Quotient.mk L p = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (by rw [← hFL]; exact Ideal.subset_span (Finset.mem_coe.mpr hp))
      rw [hp0, zero_mul, add_zero]
    rw [hsum_mod] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h0]
    have hif : Ideal.Quotient.mk L (if j = k then (1 : MvPolynomial (Fin m) H) else 0) =
        Ideal.Quotient.mk L (if k = j then (1 : MvPolynomial (Fin m) H) else 0) := by
      by_cases hjk : j = k
      · subst hjk; rfl
      · have hkj : k ≠ j := fun h => hjk h.symm
        simp [hjk, hkj]
    rw [hif, sub_self]
  choose cU hcU using hjac
  have hex_cJ : ∀ (j k : Fin m),
      ∃ c : MvPolynomial (Fin m) H → MvPolynomial (Fin m) H,
        (∑ p ∈ F, cU j p * MvPolynomial.pderiv k p) - (if j = k then 1 else 0) =
          ∑ q ∈ F, c q * q :=
    fun j k => exists_sum_of_mem_span_finset F (by rw [hFL]; exact hcU j k)
  choose cJ hcJ using hex_cJ
  -- Step 4: Collect all coefficients into a single Finset H and descend to e₀, then equalize to e₁!
  let coeffsOf (P : MvPolynomial (Fin m) H) : Finset H := P.support.image P.coeff
  let S_all : Finset H :=
    F.biUnion coeffsOf ∪
    Finset.univ.biUnion (fun j : Fin m => coeffsOf (G j)) ∪
    Finset.univ.biUnion (fun j : Fin m => F.biUnion (fun p => coeffsOf (cG j p))) ∪
    F.biUnion (fun p => F.biUnion (fun q₁ => F.biUnion (fun q₂ => coeffsOf (cSq p q₁ q₂)))) ∪
    Finset.univ.biUnion (fun j : Fin m => F.biUnion (fun p => coeffsOf (cU j p))) ∪
    Finset.univ.biUnion (fun j : Fin m => Finset.univ.biUnion (fun k : Fin m =>
      F.biUnion (fun q => coeffsOf (cJ j k q))))
  obtain ⟨e₀, lift₀, hlift₀⟩ := exists_common_finset S_all
  have hmap_ok : ∀ P : MvPolynomial (Fin m) H, coeffsOf P ⊆ S_all →
      MvPolynomial.map (toHensel e₀) (liftPoly e₀ lift₀ P) = P := by
    intro P hP
    apply map_liftPoly
    intro d hd
    exact hlift₀ _ (hP (Finset.mem_image_of_mem _ hd))
  let lp := liftPoly (m := m) e₀ lift₀
  -- Finite list of difference polynomials in MvPolynomial (Fin m) e₀.Ring whose images in H are 0
  let diffG (j : Fin m) : MvPolynomial (Fin m) e₀.Ring :=
    lp (G j) - MvPolynomial.X j - ∑ p ∈ F, lp (cG j p) * lp p
  let diffSq (p : MvPolynomial (Fin m) H) : MvPolynomial (Fin m) e₀.Ring :=
    MvPolynomial.aeval (fun j => lp (G j)) (lp p) -
      ∑ q₁ ∈ F, ∑ q₂ ∈ F, lp (cSq p q₁ q₂) * (lp q₁ * lp q₂)
  let diffJac (j k : Fin m) : MvPolynomial (Fin m) e₀.Ring :=
    (∑ p ∈ F, lp (cU j p) * MvPolynomial.pderiv k (lp p)) - (if j = k then 1 else 0) -
      ∑ q ∈ F, lp (cJ j k q) * lp q
  have hdiffG_map : ∀ j : Fin m, MvPolynomial.map (toHensel e₀) (diffG j) = 0 := by
    intro j
    dsimp only [diffG]
    simp only [map_sub, map_sum, map_mul, MvPolynomial.map_X]
    rw [hmap_ok (G j) (by
      intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)]
    have hsum : ∑ p ∈ F, MvPolynomial.map (toHensel e₀) (lp (cG j p)) *
        MvPolynomial.map (toHensel e₀) (lp p) = ∑ p ∈ F, cG j p * p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hmap_ok (cG j p) (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨p, hp, hx⟩⟩),
        hmap_ok p (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)]
    rw [hsum, ← hcG j, sub_self]
  have hdiffSq_map : ∀ p ∈ F, MvPolynomial.map (toHensel e₀) (diffSq p) = 0 := by
    intro p hp
    dsimp only [diffSq]
    simp only [map_sub, map_sum, map_mul]
    have haeval : MvPolynomial.map (toHensel e₀) (MvPolynomial.aeval (fun j => lp (G j)) (lp p)) =
        MvPolynomial.aeval G p := by
      have h1 : ∀ w : MvPolynomial (Fin m) e₀.Ring,
          MvPolynomial.map (toHensel e₀) (MvPolynomial.aeval (fun j => lp (G j)) w) =
            MvPolynomial.aeval G (MvPolynomial.map (toHensel e₀) w) := by
        intro w
        induction w using MvPolynomial.induction_on with
        | C r => simp [MvPolynomial.map_C]
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | mul_X a j ha =>
          simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, ha]
          congr 1
          exact hmap_ok (G j) (by
            intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
            apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
      rw [h1, hmap_ok p (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)]
    rw [haeval]
    have hsum : ∑ q₁ ∈ F, ∑ q₂ ∈ F, MvPolynomial.map (toHensel e₀) (lp (cSq p q₁ q₂)) *
        (MvPolynomial.map (toHensel e₀) (lp q₁) * MvPolynomial.map (toHensel e₀) (lp q₂)) =
        ∑ q₁ ∈ F, ∑ q₂ ∈ F, cSq p q₁ q₂ * (q₁ * q₂) := by
      refine Finset.sum_congr rfl fun q₁ hq₁ => Finset.sum_congr rfl fun q₂ hq₂ => ?_
      rw [hmap_ok (cSq p q₁ q₂) (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₁, hq₁,
          Finset.mem_biUnion.mpr ⟨q₂, hq₂, hx⟩⟩⟩),
        hmap_ok q₁ (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨q₁, hq₁, hx⟩),
        hmap_ok q₂ (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨q₂, hq₂, hx⟩)]
    rw [hsum, ← hcSq p hp, sub_self]
  have hdiffJac_map : ∀ j k : Fin m, MvPolynomial.map (toHensel e₀) (diffJac j k) = 0 := by
    intro j k
    dsimp only [diffJac]
    simp only [map_sub, map_sum, map_mul]
    have hsum1 : ∑ p ∈ F, MvPolynomial.map (toHensel e₀) (lp (cU j p)) *
        MvPolynomial.map (toHensel e₀) (MvPolynomial.pderiv k (lp p)) =
        ∑ p ∈ F, cU j p * MvPolynomial.pderiv k p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hmap_ok (cU j p) (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨p, hp, hx⟩⟩)]
      congr 1
      -- map (pderiv k w) = pderiv k (map w)
      have hpd : ∀ w : MvPolynomial (Fin m) e₀.Ring,
          MvPolynomial.map (toHensel e₀) (MvPolynomial.pderiv k w) =
            MvPolynomial.pderiv k (MvPolynomial.map (toHensel e₀) w) := by
        intro w
        induction w using MvPolynomial.induction_on with
        | C r => simp [MvPolynomial.map_C]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, ha,
            MvPolynomial.pderiv_X, Pi.single_apply]
          by_cases hki : k = i <;> simp [hki]
      rw [hpd, hmap_ok p (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)]
    have hsum2 : ∑ q ∈ F, MvPolynomial.map (toHensel e₀) (lp (cJ j k q)) *
        MvPolynomial.map (toHensel e₀) (lp q) = ∑ q ∈ F, cJ j k q * q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hmap_ok (cJ j k q) (by
        intro x hx; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_biUnion.mpr ⟨q, hq, hx⟩⟩⟩),
        hmap_ok q (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨q, hq, hx⟩)]
    have hif : MvPolynomial.map (toHensel e₀)
        (if j = k then (1 : MvPolynomial (Fin m) e₀.Ring) else 0) =
        if j = k then (1 : MvPolynomial (Fin m) H) else 0 := by
      by_cases hjk : j = k <;> simp [hjk]
    rw [hsum1, hsum2, hif, ← hcJ j k, sub_self]
  -- Equalize all coefficients of diffG, diffSq, diffJac to 0 in a single e₁ ≥ e₀!
  let zeroPairs (P : MvPolynomial (Fin m) e₀.Ring) : Finset (e₀.Ring × e₀.Ring) :=
    P.support.image (fun d => (P.coeff d, 0))
  let EqSet : Finset (e₀.Ring × e₀.Ring) :=
    Finset.univ.biUnion (fun j => zeroPairs (diffG j)) ∪
    F.biUnion (fun p => zeroPairs (diffSq p)) ∪
    Finset.univ.biUnion (fun j => Finset.univ.biUnion (fun k => zeroPairs (diffJac j k)))
  have hEqSet : ∀ pr ∈ EqSet, mk e₀ pr.1 = mk e₀ pr.2 := by
    intro pr hpr
    have hzero_of : ∀ P : MvPolynomial (Fin m) e₀.Ring,
        MvPolynomial.map (toHensel e₀) P = 0 → ∀ x ∈ zeroPairs P, mk e₀ x.1 = mk e₀ x.2 := by
      intro P hP x hx
      rw [Finset.mem_image] at hx
      obtain ⟨d, _, rfl⟩ := hx
      change toHensel e₀ (P.coeff d) = toHensel e₀ 0
      rw [← MvPolynomial.coeff_map, hP, MvPolynomial.coeff_zero, map_zero]
    rw [Finset.mem_union, Finset.mem_union] at hpr
    rcases hpr with (h1 | h2) | h3
    · rw [Finset.mem_biUnion] at h1; obtain ⟨j, _, hj⟩ := h1; exact hzero_of _ (hdiffG_map j) _ hj
    · rw [Finset.mem_biUnion] at h2; obtain ⟨p, hp, hpp⟩ := h2
      exact hzero_of _ (hdiffSq_map p hp) _ hpp
    · rw [Finset.mem_biUnion] at h3; obtain ⟨j, _, hj⟩ := h3
      rw [Finset.mem_biUnion] at hj; obtain ⟨k, _, hk⟩ := hj
      exact hzero_of _ (hdiffJac_map j k) _ hk
  obtain ⟨e₁, u01, hu01, hEq₁⟩ := exists_hom_eq_finset EqSet hEqSet
  have hkill : ∀ P : MvPolynomial (Fin m) e₀.Ring, zeroPairs P ⊆ EqSet →
      MvPolynomial.map u01.toRingHom P = 0 := by
    intro P hP
    ext d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    by_cases hd : d ∈ P.support
    · have h0 := hEq₁ (P.coeff d, 0) (hP (Finset.mem_image_of_mem _ hd))
      simpa using h0
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
  -- Step 5: Define E₁ over R₁ := AlgViaRing (algebraMap A e₁.Ring) so R₁ has a single CommRing!
  let R₁ := AlgViaRing (algebraMap A e₁.Ring)
  let eqR₁ : e₁.Ring →+* R₁ := RingHom.id e₁.Ring
  let eqR₁_inv : R₁ →+* e₁.Ring := RingHom.id e₁.Ring
  have _etAR₁ : Algebra.Etale A R₁ := by
    let eR : e₁.Ring ≃ₐ[A] R₁ := { toRingEquiv := RingEquiv.refl _, commutes' := fun _ => rfl }
    exact Algebra.Etale.of_equiv eR
  let u01R : e₀.Ring →+* R₁ := eqR₁.comp u01.toRingHom
  let lp₁ (P : MvPolynomial (Fin m) H) : MvPolynomial (Fin m) R₁ :=
    MvPolynomial.map u01R (lp P)
  let F₁ : Finset (MvPolynomial (Fin m) R₁) := F.image lp₁
  let L₁ : Ideal (MvPolynomial (Fin m) R₁) := Ideal.span (F₁ : Set _)
  let E₁ := MvPolynomial (Fin m) R₁ ⧸ L₁
  have hfp₁ : Algebra.FinitePresentation R₁ E₁ := by
    have _ : Algebra.FinitePresentation R₁ (MvPolynomial (Fin m) R₁) :=
      Algebra.FinitePresentation.mvPolynomial R₁ R₁ (Fin m)
    exact Algebra.FinitePresentation.quotient ⟨F₁, rfl⟩
  have hfs₁ : Algebra.FormallySmooth R₁ E₁ := by
    let G₁ : Fin m → MvPolynomial (Fin m) R₁ := fun j => lp₁ (G j)
    have hG₁_sq : ∀ p ∈ F, MvPolynomial.aeval G₁ (lp₁ p) ∈ L₁ ^ 2 := by
      intro p hp
      have h0 : MvPolynomial.map u01R (diffSq p) = 0 := hkill _ (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
      dsimp only [diffSq] at h0
      simp only [map_sub, map_sum, map_mul] at h0
      have haeval : MvPolynomial.map u01R (MvPolynomial.aeval (fun j => lp (G j)) (lp p)) =
          MvPolynomial.aeval G₁ (lp₁ p) := by
        have h1 : ∀ w : MvPolynomial (Fin m) e₀.Ring,
            MvPolynomial.map u01R (MvPolynomial.aeval (fun j => lp (G j)) w) =
              MvPolynomial.aeval G₁ (MvPolynomial.map u01R w) := by
          intro w
          induction w using MvPolynomial.induction_on with
          | C r => simp [MvPolynomial.map_C]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
          | mul_X a j ha =>
            rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X,
              MvPolynomial.aeval_X, ha]
        exact h1 (lp p)
      rw [haeval, sub_eq_zero] at h0
      rw [h0, sq]
      refine Ideal.sum_mem _ fun q₁ hq₁ => Ideal.sum_mem _ fun q₂ hq₂ => ?_
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
        (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem lp₁ hq₁)))
        (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem lp₁ hq₂))))
    have hG₁_sub : ∀ j : Fin m, G₁ j - MvPolynomial.X j ∈ L₁ := by
      intro j
      have h0 : MvPolynomial.map u01R (diffG j) = 0 := hkill _ (by
        intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
      dsimp only [diffG] at h0
      simp only [map_sub, map_sum, map_mul, MvPolynomial.map_X, sub_eq_zero] at h0
      change G₁ j - MvPolynomial.X j ∈ L₁
      rw [h0]
      exact Ideal.sum_mem _ fun p hp =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem lp₁ hp)))
    refine formallySmooth_quotient_of_lift_sq F₁ G₁ hG₁_sub fun w hw => ?_
    rw [Finset.mem_image] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    exact hG₁_sq p hp
  have hfu₁ : Algebra.FormallyUnramified R₁ E₁ := by
    let E₁' := AlgViaRing (algebraMap R₁ E₁)
    let eqE₁ : E₁ ≃ₐ[R₁] E₁' := { toRingEquiv := RingEquiv.refl _, commutes' := fun _ => rfl }
    suffices Algebra.FormallyUnramified R₁ E₁' from Algebra.FormallyUnramified.of_equiv eqE₁.symm
    let mk₁ : MvPolynomial (Fin m) R₁ →+* E₁' := eqE₁.toRingHom.comp (Ideal.Quotient.mk L₁)
    refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_⟩
    have hDX : ∀ j : Fin m, KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X j)) = 0 := by
      intro j
      have hsum_zero : ∀ p ∈ F,
          ∑ k : Fin m, mk₁ (MvPolynomial.pderiv k (lp₁ p)) •
            KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X k)) = 0 := by
        intro p hp
        let mk₁A : MvPolynomial (Fin m) R₁ →ₐ[R₁] E₁' :=
          eqE₁.toAlgHom.comp (Ideal.Quotient.mkₐ R₁ L₁)
        let _algPE₁ : Algebra (MvPolynomial (Fin m) R₁) E₁' := mk₁A.toRingHom.toAlgebra
        have _towerPE₁ : IsScalarTower R₁ (MvPolynomial (Fin m) R₁) E₁' :=
          IsScalarTower.of_algebraMap_eq' mk₁A.comp_algebraMap.symm
        have hchain := congrArg (KaehlerDifferential.map R₁ R₁ (MvPolynomial (Fin m) R₁) E₁')
          (kaehler_D_mvPolynomial (lp₁ p))
        rw [KaehlerDifferential.map_D, map_sum] at hchain
        have hp0 : mk₁ (lp₁ p) = 0 := by
          change eqE₁ (Ideal.Quotient.mk L₁ (lp₁ p)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem lp₁ hp))), map_zero]
        change KaehlerDifferential.D R₁ E₁' (mk₁ (lp₁ p)) = _ at hchain
        rw [hp0, map_zero] at hchain
        rw [hchain]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.map_smul, KaehlerDifferential.map_D]
        rfl
      have hjac_k : ∀ k : Fin m,
          mk₁ (∑ p ∈ F, lp₁ (cU j p) * MvPolynomial.pderiv k (lp₁ p)) =
            if j = k then 1 else 0 := by
        intro k
        have h0 : MvPolynomial.map u01R (diffJac j k) = 0 := hkill _ (by
          intro x hx; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩⟩)
        dsimp only [diffJac] at h0
        simp only [map_sub, map_sum, map_mul, sub_eq_zero] at h0
        have hpd : ∀ w : MvPolynomial (Fin m) e₀.Ring,
            MvPolynomial.map u01R (MvPolynomial.pderiv k w) =
              MvPolynomial.pderiv k (MvPolynomial.map u01R w) := by
          intro w
          induction w using MvPolynomial.induction_on with
          | C r => simp [MvPolynomial.map_C]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
          | mul_X a i ha =>
            simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, ha,
              MvPolynomial.pderiv_X, Pi.single_apply]
            by_cases hki : k = i <;> simp [hki]
        have hsub_mem : (∑ p ∈ F, lp₁ (cU j p) * MvPolynomial.pderiv k (lp₁ p)) -
            (if j = k then 1 else 0) ∈ L₁ := by
          have h1 : (∑ p ∈ F, lp₁ (cU j p) * MvPolynomial.pderiv k (lp₁ p)) -
              (if j = k then (1 : MvPolynomial (Fin m) R₁) else 0) =
              ∑ q ∈ F, lp₁ (cJ j k q) * lp₁ q := by
            convert h0 using 2
            · refine Finset.sum_congr rfl fun p _ => by rw [hpd]
            · by_cases hjk : j = k <;> simp [hjk]
          rw [h1]
          exact Ideal.sum_mem _ fun q hq =>
            Ideal.mul_mem_left _ _
              (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem lp₁ hq)))
        have hq := congrArg eqE₁ (Ideal.Quotient.eq_zero_iff_mem.mpr hsub_mem)
        change mk₁ (_ - _) = 0 at hq
        rw [map_sub, sub_eq_zero] at hq
        rw [hq]
        by_cases hjk : j = k <;> simp [hjk]
      have h1 : KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X j)) =
          ∑ k : Fin m, (if j = k then (1 : E₁') else 0) •
            KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X k)) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [h1]
      have h2 : ∑ k : Fin m, (if j = k then (1 : E₁') else 0) •
            KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X k)) =
          ∑ p ∈ F, mk₁ (lp₁ (cU j p)) •
            (∑ k : Fin m, mk₁ (MvPolynomial.pderiv k (lp₁ p)) •
              KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X k))) := by
        calc _ = ∑ k : Fin m,
              (∑ p ∈ F, mk₁ (lp₁ (cU j p)) *
                mk₁ (MvPolynomial.pderiv k (lp₁ p))) •
              KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X k)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← hjac_k k, map_sum]
                congr 1
          _ = ∑ k : Fin m, ∑ p ∈ F,
              mk₁ (lp₁ (cU j p)) •
                (mk₁ (MvPolynomial.pderiv k (lp₁ p)) •
                  KaehlerDifferential.D R₁ E₁' (mk₁ (MvPolynomial.X k))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_smul]
                exact Finset.sum_congr rfl fun p _ => mul_smul _ _ _
          _ = _ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun p _ => (Finset.smul_sum).symm
      rw [h2]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hsum_zero p hp, smul_zero]
    have hL : (LinearMap.id : Ω[E₁'⁄R₁] →ₗ[E₁'] Ω[E₁'⁄R₁]) = 0 := by
      ext z
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (eqE₁.symm z)
      have hz : z = mk₁ w := by
        change z = eqE₁ (Ideal.Quotient.mk L₁ w)
        rw [hw, eqE₁.apply_symm_apply]
      rw [hz]
      clear hw hz z
      change KaehlerDifferential.D R₁ E₁' (mk₁ w) = 0
      induction w using MvPolynomial.induction_on with
      | C r =>
        change KaehlerDifferential.D R₁ E₁' (algebraMap R₁ E₁' r) = 0
        exact Derivation.map_algebraMap _ r
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | mul_X a j ha =>
        rw [map_mul, Derivation.leibniz, ha, hDX j, smul_zero, smul_zero, add_zero]
    exact LinearMap.congr_fun hL ω
  have _et₁E₁ : Algebra.Etale R₁ E₁ :=
    ⟨Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨hfu₁, hfs₁⟩, hfp₁⟩
  have _etAE₁ : Algebra.Etale A E₁ := Algebra.Etale.comp A R₁ E₁
  have _etAE₁_set :
      Algebra.Etale A (MvPolynomial (Fin m) R₁ ⧸ Ideal.span (lp₁ '' (F : Set _))) := by
    have hcoe : (F₁ : Set (MvPolynomial (Fin m) R₁)) = lp₁ '' (F : Set _) := Finset.coe_image
    exact hcoe ▸ _etAE₁
  refine ⟨m, f, F, e₁, lp₁, hf_surj, hF, ?_, _etAE₁_set⟩
  intro p hp
  have hcomp : ((toHensel e₁).comp eqR₁_inv).comp u01R = toHensel e₀ :=
    RingHom.ext fun r => (mk_eq_of_hom u01 hu01 r).symm
  change MvPolynomial.map ((toHensel e₁).comp eqR₁_inv) (MvPolynomial.map u01R (lp p)) = p
  rw [MvPolynomial.map_map, hcomp]
  exact hmap_ok p (by
    intro x hx; apply Finset.mem_union_left; apply Finset.mem_union_left
    apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)

/-- `HenselRing A I` with ideal `I.map (η A I)` is a Henselian pair! -/
theorem isHenselianPair (A : Type u) [CommRing A] (I : Ideal A) :
    ∀ (E : Type u) [CommRing E] [Algebra (HenselRing A I) E],
      Algebra.Etale (HenselRing A I) E →
      ∀ σ : E →ₐ[HenselRing A I] HenselRing A I ⧸ I.map (η A I),
        ∃! τ : E →ₐ[HenselRing A I] HenselRing A I,
          (Ideal.Quotient.mkₐ (HenselRing A I) (I.map (η A I))).comp τ = σ := by
  classical
  intro E _ _ hetE σ
  let H := HenselRing A I
  -- Quotient identification H ⧸ I.map η ≃+* A ⧸ I via pH
  let pH_quot : H ⧸ I.map (η A I) →+* A ⧸ I :=
    Ideal.Quotient.lift (I.map (η A I)) (pH A I)
      (fun _ hx => RingHom.mem_ker.mp ((map_η_eq_ker_pH A I) ▸ hx))
  have hpH_quot_inj : Function.Injective pH_quot := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq, map_η_eq_ker_pH, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hxy
  obtain ⟨m, f, F, e₁, lp₁, hf_surj, hF, hmap_p, _etAE₁⟩ := etale_descent_to_nbhd A I E hetE
  let L : Ideal (MvPolynomial (Fin m) H) := RingHom.ker f.toRingHom
  have hFL : Ideal.span (F : Set (MvPolynomial (Fin m) H)) = L := hF
  let eEL : (MvPolynomial (Fin m) H ⧸ L) ≃ₐ[H] E := Ideal.quotientKerAlgEquivOfSurjective hf_surj
  let R₁ := AlgViaRing (algebraMap A e₁.Ring)
  let eqR₁ : e₁.Ring →+* R₁ := RingHom.id e₁.Ring
  let eqR₁_inv : R₁ →+* e₁.Ring := RingHom.id e₁.Ring
  let L₁ : Ideal (MvPolynomial (Fin m) R₁) :=
    Ideal.span (lp₁ '' (F : Set (MvPolynomial (Fin m) H)))
  let E₁ := MvPolynomial (Fin m) R₁ ⧸ L₁
  have _etAE₁' : Algebra.Etale A E₁ := _etAE₁
  -- Step 6: Descend σ to σ₁ : E₁ →ₐ[A] A ⧸ I and obtain existence of τ : E →ₐ[H] H!
  let toH₁ : R₁ →+* H := (toHensel e₁).comp eqR₁_inv
  have hmap_p' : ∀ p ∈ F, MvPolynomial.map toH₁ (lp₁ p) = p := hmap_p
  let secR₁ : R₁ →+* A ⧸ I := e₁.sec.toRingHom.comp eqR₁_inv
  let ySec : Fin m → A ⧸ I := fun j => pH_quot (σ (f (MvPolynomial.X j)))
  let rawSec : MvPolynomial (Fin m) R₁ →+* A ⧸ I := MvPolynomial.eval₂Hom secR₁ ySec
  have hrawSec_eq : ∀ w : MvPolynomial (Fin m) R₁,
      rawSec w = pH_quot (σ (f (MvPolynomial.map toH₁ w))) := by
    have hEq : rawSec =
        pH_quot.comp (σ.toRingHom.comp (f.toRingHom.comp (MvPolynomial.map toH₁))) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [rawSec, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C]
        change secR₁ r = pH_quot (σ (f (MvPolynomial.C (toH₁ r))))
        rw [show f (MvPolynomial.C (toH₁ r)) = algebraMap H E (toH₁ r) from f.commutes (toH₁ r),
          σ.commutes]
        rfl
      · intro j
        simp only [rawSec, MvPolynomial.eval₂Hom_X', RingHom.comp_apply, MvPolynomial.map_X, ySec]
        rfl
    exact fun w => RingHom.congr_fun hEq w
  have hrawSec_ker : L₁ ≤ RingHom.ker rawSec := by
    rw [show L₁ = Ideal.span (lp₁ '' (F : Set (MvPolynomial (Fin m) H))) from rfl, Ideal.span_le]
    intro w hw
    obtain ⟨p, hp, rfl⟩ := hw
    have hpF : p ∈ F := Finset.mem_coe.mp hp
    rw [SetLike.mem_coe, RingHom.mem_ker, hrawSec_eq]
    have hpL : p ∈ L := by rw [← hFL]; exact Ideal.subset_span (Finset.mem_coe.mpr hpF)
    rw [hmap_p' p hpF, show f p = 0 from RingHom.mem_ker.mp hpL, map_zero, map_zero]
  let σ₁ : E₁ →ₐ[A] A ⧸ I :=
    { toRingHom := Ideal.Quotient.lift L₁ rawSec (fun _ hx => RingHom.mem_ker.mp (hrawSec_ker hx))
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply A R₁ E₁]
        change rawSec (MvPolynomial.C (algebraMap A R₁ a)) = Ideal.Quotient.mk I a
        simp only [rawSec, MvPolynomial.eval₂Hom_C, secR₁, eqR₁_inv]
        exact e₁.sec.commutes a }
  obtain ⟨eE, isoE, hisoE⟩ := EtaleNbhd.of_etale_alg (A := A) (I := I) E₁ σ₁
  -- Canonical map E₁ →+* H sending mk L₁ (X j) ↦ toHensel eE (isoE.symm (mk L₁ (X j)))
  let toH_E₁ : E₁ →+* H := (toHensel eE).comp isoE.symm.toRingHom
  have htoH_e₁ : ∀ r : R₁, toH_E₁ (algebraMap R₁ E₁ r) = toH₁ r := by
    intro r
    let incl : e₁.Ring →ₐ[A] eE.Ring :=
      { toRingHom := isoE.symm.toRingHom.comp ((algebraMap R₁ E₁).comp eqR₁)
        commutes' := fun a => by
          change isoE.symm (algebraMap A E₁ a) = algebraMap A eE.Ring a
          exact isoE.symm.commutes a }
    have hincl : eE.sec.comp incl = e₁.sec := by
      apply AlgHom.ext
      intro s
      have h1 := AlgHom.congr_fun hisoE (incl s)
      change σ₁ (isoE (isoE.symm (algebraMap R₁ E₁ (eqR₁ s)))) = eE.sec (incl s) at h1
      rw [isoE.apply_symm_apply] at h1
      rw [AlgHom.comp_apply, ← h1]
      have h2 : σ₁ (algebraMap R₁ E₁ (eqR₁ s)) = rawSec (MvPolynomial.C (eqR₁ s)) :=
        Ideal.Quotient.lift_mk L₁ rawSec (fun _ hx => RingHom.mem_ker.mp (hrawSec_ker hx))
      rw [h2]
      exact MvPolynomial.eval₂Hom_C secR₁ ySec (eqR₁ s)
    exact (mk_eq_of_hom incl hincl (eqR₁_inv r)).symm
  let xLift : Fin m → H := fun j => toH_E₁ (Ideal.Quotient.mk L₁ (MvPolynomial.X j))
  have hL_ker_lift : L ≤ RingHom.ker (MvPolynomial.aeval xLift).toRingHom := by
    rw [← hFL, Ideal.span_le]
    intro p hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have heval : ∀ w : MvPolynomial (Fin m) R₁,
        MvPolynomial.aeval xLift (MvPolynomial.map toH₁ w) =
          toH_E₁ (Ideal.Quotient.mk L₁ w) := by
      have hEq : (MvPolynomial.aeval xLift).toRingHom.comp (MvPolynomial.map toH₁) =
          toH_E₁.comp (Ideal.Quotient.mk L₁) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
          change toH₁ r = toH_E₁ (algebraMap R₁ E₁ r)
          exact (htoH_e₁ r).symm
        · intro j
          simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
          rfl
      exact fun w => RingHom.congr_fun hEq w
    change MvPolynomial.aeval xLift p = 0
    rw [← hmap_p' p hp, heval, show Ideal.Quotient.mk L₁ (lp₁ p) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span ⟨p, Finset.mem_coe.mpr hp, rfl⟩), map_zero]
  let τ : E →ₐ[H] H :=
    (Ideal.Quotient.liftₐ L (MvPolynomial.aeval xLift)
      (fun _ hx => RingHom.mem_ker.mp (hL_ker_lift hx))).comp eEL.symm.toAlgHom
  have hτ_sec : (Ideal.Quotient.mkₐ H (I.map (η A I))).comp τ = σ := by
    have hcomp : ((Ideal.Quotient.mkₐ H (I.map (η A I))).comp τ).comp f = σ.comp f := by
      apply MvPolynomial.algHom_ext
      intro j
      apply hpH_quot_inj
      change pH A I (τ (f (MvPolynomial.X j))) = ySec j
      have hτX : τ (f (MvPolynomial.X j)) = xLift j := by
        change (Ideal.Quotient.liftₐ L (MvPolynomial.aeval xLift)
            (fun _ hx => RingHom.mem_ker.mp (hL_ker_lift hx)))
            (eEL.symm (eEL (Ideal.Quotient.mk L (MvPolynomial.X j)))) = xLift j
        rw [eEL.symm_apply_apply]
        simp
      rw [hτX]
      change eE.sec (isoE.symm (Ideal.Quotient.mk L₁ (MvPolynomial.X j))) = ySec j
      have h1 := AlgHom.congr_fun hisoE (isoE.symm (Ideal.Quotient.mk L₁ (MvPolynomial.X j)))
      change σ₁ (isoE (isoE.symm (Ideal.Quotient.mk L₁ (MvPolynomial.X j)))) =
        eE.sec (isoE.symm (Ideal.Quotient.mk L₁ (MvPolynomial.X j))) at h1
      rw [isoE.apply_symm_apply] at h1
      rw [← h1]
      change rawSec (MvPolynomial.X j) = ySec j
      simp [rawSec]
    ext y
    obtain ⟨w, rfl⟩ := hf_surj y
    exact AlgHom.congr_fun hcomp w
  refine ⟨τ, hτ_sec, ?_⟩
  -- Step 7: Uniqueness of τ via equalize_dom!
  intro τ' hτ'
  let S_uniq : Finset H :=
    Finset.univ.image (fun j : Fin m => τ (f (MvPolynomial.X j))) ∪
    Finset.univ.image (fun j : Fin m => τ' (f (MvPolynomial.X j)))
  obtain ⟨e₂₀, lift₂, hlift₂⟩ := exists_common_finset S_uniq
  obtain ⟨e₂, k₁, k₂, hk₁, hk₂⟩ := EtaleNbhd.pair_dom e₁ e₂₀
  let k₁R : R₁ →+* e₂.Ring := k₁.toRingHom.comp eqR₁_inv
  let v₁ : Fin m → e₂.Ring := fun j => k₂ (lift₂ (τ (f (MvPolynomial.X j))))
  let v₂ : Fin m → e₂.Ring := fun j => k₂ (lift₂ (τ' (f (MvPolynomial.X j))))
  have hv₁ : ∀ j, mk e₂ (v₁ j) = τ (f (MvPolynomial.X j)) := fun j =>
    (mk_eq_of_hom k₂ hk₂ _).symm.trans
      (hlift₂ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  have hv₂ : ∀ j, mk e₂ (v₂ j) = τ' (f (MvPolynomial.X j)) := fun j =>
    (mk_eq_of_hom k₂ hk₂ _).symm.trans
      (hlift₂ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  let eqP : Finset (e₂.Ring × e₂.Ring) :=
    F.image (fun p => (MvPolynomial.eval₂ k₁R v₁ (lp₁ p), 0)) ∪
    F.image (fun p => (MvPolynomial.eval₂ k₁R v₂ (lp₁ p), 0))
  have heval_mk : ∀ (v : Fin m → e₂.Ring) (τ₀ : E →ₐ[H] H)
      (hv : ∀ j, mk e₂ (v j) = τ₀ (f (MvPolynomial.X j))) (w : MvPolynomial (Fin m) R₁),
      mk e₂ (MvPolynomial.eval₂ k₁R v w) = τ₀ (f (MvPolynomial.map toH₁ w)) := by
    intro v τ₀ hv w
    induction w using MvPolynomial.induction_on with
    | C r =>
      simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C]
      rw [show f (MvPolynomial.C (toH₁ r)) = algebraMap H E (toH₁ r) from f.commutes (toH₁ r),
        τ₀.commutes]
      exact (mk_eq_of_hom k₁ hk₁ (eqR₁_inv r)).symm
    | add a b ha hb =>
      rw [MvPolynomial.eval₂_add, map_add, map_add, map_add]
      change toHensel e₂ (_ + _) = _
      rw [map_add]; exact congrArg₂ (· + ·) ha hb
    | mul_X a j ha =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.map_X,
        map_mul, map_mul]
      change toHensel e₂ (_ * _) = _
      rw [map_mul]; exact congrArg₂ (· * ·) ha (hv j)
  have heqP : ∀ pr ∈ eqP, mk e₂ pr.1 = mk e₂ pr.2 := by
    intro pr hpr
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hpr
    rcases hpr with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hpL : p ∈ L := by rw [← hFL]; exact Ideal.subset_span (Finset.mem_coe.mpr hp)
      dsimp only
      rw [heval_mk v₁ τ hv₁, hmap_p' p hp, show f p = 0 from RingHom.mem_ker.mp hpL, map_zero]
      exact (mk_zero_eq e₂).symm
    · have hpL : p ∈ L := by rw [← hFL]; exact Ideal.subset_span (Finset.mem_coe.mpr hp)
      dsimp only
      rw [heval_mk v₂ τ' hv₂, hmap_p' p hp, show f p = 0 from RingHom.mem_ker.mp hpL, map_zero]
      exact (mk_zero_eq e₂).symm
  obtain ⟨e₃, k₃, hk₃, hEq₃⟩ := exists_hom_eq_finset eqP heqP
  let buildHom (v : Fin m → e₂.Ring) (τ₀ : E →ₐ[H] H)
      (hτ₀ : (Ideal.Quotient.mkₐ H (I.map (η A I))).comp τ₀ = σ)
      (hv : ∀ j, mk e₂ (v j) = τ₀ (f (MvPolynomial.X j)))
      (hkillF : ∀ p ∈ F, k₃ (MvPolynomial.eval₂ k₁R v (lp₁ p)) = 0) :
      { u : eE.Ring →ₐ[A] e₃.Ring // e₃.sec.comp u = eE.sec ∧
          ∀ j : Fin m, u (isoE.symm (Ideal.Quotient.mk L₁ (MvPolynomial.X j))) = k₃ (v j) } := by
    let raw : MvPolynomial (Fin m) R₁ →+* e₃.Ring :=
      MvPolynomial.eval₂Hom (k₃.toRingHom.comp k₁R) (fun j => k₃ (v j))
    have hraw_eq : ∀ w, raw w = k₃ (MvPolynomial.eval₂ k₁R v w) := by
      intro w
      induction w using MvPolynomial.induction_on with
      | C r => simp [raw]
      | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, MvPolynomial.eval₂_mul, map_mul, ha, MvPolynomial.eval₂_X]
        simp only [raw, MvPolynomial.eval₂Hom_X']
    have hker : L₁ ≤ RingHom.ker raw := by
      rw [show L₁ = Ideal.span (lp₁ '' (F : Set (MvPolynomial (Fin m) H))) from rfl, Ideal.span_le]
      intro w hw
      obtain ⟨p, hp, rfl⟩ := hw
      rw [SetLike.mem_coe, RingHom.mem_ker, hraw_eq]
      exact hkillF p (Finset.mem_coe.mp hp)
    let uE₁ : E₁ →ₐ[A] e₃.Ring :=
      { toRingHom := Ideal.Quotient.lift L₁ raw (fun _ hx => RingHom.mem_ker.mp (hker hx))
        commutes' := fun a => by
          rw [IsScalarTower.algebraMap_apply A R₁ E₁]
          change raw (MvPolynomial.C (algebraMap A R₁ a)) = algebraMap A e₃.Ring a
          simp only [raw, MvPolynomial.eval₂Hom_C]
          change k₃ (k₁ (algebraMap A e₁.Ring a)) = algebraMap A e₃.Ring a
          rw [k₁.commutes, k₃.commutes] }
    refine ⟨uE₁.comp isoE.toAlgHom, ?_, ?_⟩
    · rw [← hisoE]
      have hsec_E₁ : e₃.sec.comp uE₁ = σ₁ := by
        apply AlgHom.ext
        intro z
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        change e₃.sec (raw w) = rawSec w
        have hk3_app : e₃.sec (k₃ (MvPolynomial.eval₂ k₁R v w)) =
            e₂.sec (MvPolynomial.eval₂ k₁R v w) := AlgHom.congr_fun hk₃ _
        rw [hraw_eq w, hk3_app, hrawSec_eq w]
        change pH A I (mk e₂ (MvPolynomial.eval₂ k₁R v w)) = _
        rw [heval_mk v τ₀ hv w]
        have hτ_app : Ideal.Quotient.mk (I.map (η A I)) (τ₀ (f (MvPolynomial.map toH₁ w))) =
            σ (f (MvPolynomial.map toH₁ w)) := AlgHom.congr_fun hτ₀ _
        rw [← hτ_app]
        rfl
      rw [← AlgHom.comp_assoc, hsec_E₁]
    · intro j
      change uE₁ (isoE (isoE.symm (Ideal.Quotient.mk L₁ (MvPolynomial.X j)))) = k₃ (v j)
      rw [isoE.apply_symm_apply]
      change raw (MvPolynomial.X j) = k₃ (v j)
      simp [raw]
  have hkill₁ : ∀ p ∈ F, k₃ (MvPolynomial.eval₂ k₁R v₁ (lp₁ p)) = 0 := by
    intro p hp
    have h0 := hEq₃ (MvPolynomial.eval₂ k₁R v₁ (lp₁ p), 0)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    simpa using h0
  have hkill₂ : ∀ p ∈ F, k₃ (MvPolynomial.eval₂ k₁R v₂ (lp₁ p)) = 0 := by
    intro p hp
    have h0 := hEq₃ (MvPolynomial.eval₂ k₁R v₂ (lp₁ p), 0)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    simpa using h0
  let U₁ := buildHom v₁ τ hτ_sec hv₁ hkill₁
  let U₂ := buildHom v₂ τ' hτ' hv₂ hkill₂
  obtain ⟨e₄, k₄, hk₄, hcomm₄⟩ := EtaleNbhd.equalize_dom eE e₃ U₁.1 U₂.1 U₁.2.1 U₂.2.1
  have hcomp_eq : τ'.comp f = τ.comp f := by
    apply MvPolynomial.algHom_ext
    intro j
    change τ' (f (MvPolynomial.X j)) = τ (f (MvPolynomial.X j))
    rw [← hv₂ j, ← hv₁ j, mk_eq_of_hom k₃ hk₃ (v₂ j), mk_eq_of_hom k₃ hk₃ (v₁ j),
      mk_eq_of_hom k₄ hk₄ (k₃ (v₂ j)), mk_eq_of_hom k₄ hk₄ (k₃ (v₁ j))]
    congr 1
    rw [← U₁.2.2 j, ← U₂.2.2 j]
    exact (AlgHom.congr_fun hcomm₄ _).symm
  ext y
  obtain ⟨w, rfl⟩ := hf_surj y
  exact AlgHom.congr_fun hcomp_eq w

end HenselRing

end HenselizationAndCompletion

section FinalAssembly

open OMA.S_mo_102382

-- =========================================================================
-- PART 4C: Initiality of HenselRing, Yoneda Transfer, and Adic Completions
-- =========================================================================

/-- Ring equivalence of quotients along an equality of ideals. -/
def idealQuotientEquivOfEq {R : Type u} [CommRing R] {J₁ J₂ : Ideal R} (h : J₁ = J₂) :
    R ⧸ J₁ ≃+* R ⧸ J₂ :=
  h ▸ RingEquiv.refl (R ⧸ J₁)

lemma idealQuotientEquivOfEq_mk {R : Type u} [CommRing R] {J₁ J₂ : Ideal R} (h : J₁ = J₂) (x : R) :
    idealQuotientEquivOfEq h (Ideal.Quotient.mk J₁ x) = Ideal.Quotient.mk J₂ x := by
  subst h; rfl

/-- Transport bijectivity of `quotientMapInduced I η` to an equal target ideal `K = I.map η`. -/
lemma bijective_lift_of_ideal_eq {A H : Type u} [CommRing A] [CommRing H]
    (I : Ideal A) (η : A →+* H) {K : Ideal H} (hK : K = I.map η)
    (h : Function.Bijective (quotientMapInduced I η)) :
    Function.Bijective
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk K).comp η)
        (fun _ ha =>
          Ideal.Quotient.eq_zero_iff_mem.mpr (hK.symm ▸ Ideal.mem_map_of_mem η ha))) := by
  subst hK
  exact h

/-- Unique lifting of an étale neighborhood map `α : A →+* C` (with bijective quotient map
modulo `I`) to any Henselian pair `(T, L)` along a morphism `φ : A →+* T` with `I.map φ ≤ L`. -/
lemma exists_unique_etale_lift_to_henselian
    {A C T : Type u} [CommRing A] [CommRing C] [CommRing T]
    (I : Ideal A) (α : A →+* C) (hα : RingHom.Etale α)
    (hquot_α : Function.Bijective (quotientMapInduced I α))
    (L : Ideal T) (hT : IsHenselianPair T L)
    (φ : A →+* T) (hφ : I.map φ ≤ L) :
    ∃! u : C →+* T, u.comp α = φ := by
  let C_A := AlgViaRing α
  let T_A := AlgViaRing φ
  let L_A : Ideal T_A := L
  have _etAC : Algebra.Etale A C_A := hα
  let E := TensorProduct A T_A C_A
  have _etTE : Algebra.Etale T_A E := Algebra.Etale.baseChange A C_A T_A
  let eQA : A ⧸ I ≃+* C ⧸ I.map α := RingEquiv.ofBijective _ hquot_α
  let φQ : (A ⧸ I) →ₐ[A] (T_A ⧸ L_A) :=
    Ideal.Quotient.liftₐ I (Algebra.ofId A (T_A ⧸ L_A))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hφ (Ideal.mem_map_of_mem φ ha)))
  let sC : C_A →ₐ[A] (T_A ⧸ L_A) :=
    { toRingHom := φQ.toRingHom.comp (eQA.symm.toRingHom.comp (Ideal.Quotient.mk (I.map α)))
      commutes' := fun a => by
        change φQ (eQA.symm (eQA (Ideal.Quotient.mk I a))) = Ideal.Quotient.mk L_A (φ a)
        rw [eQA.symm_apply_apply]
        rfl }
  let σ_A : E →ₐ[A] (T_A ⧸ L_A) :=
    Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ A L_A) sC (fun _ _ => Commute.all _ _)
  let σ : E →ₐ[T_A] (T_A ⧸ L_A) :=
    { toRingHom := σ_A.toRingHom
      commutes' := fun t => by
        change Ideal.Quotient.mk L_A t * sC 1 = Ideal.Quotient.mk L_A t
        rw [map_one, mul_one] }
  have hT_A : IsHenselianPair T_A L_A := hT
  obtain ⟨τ, hτ, hτ_uniq⟩ := hT_A E _etTE σ
  let u₀ : C →+* T :=
    τ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := A) (A := T_A) (B := C_A)).toRingHom
  have hu₀ : u₀.comp α = φ := by
    ext a
    change τ ((1 : T_A) ⊗ₜ[A] (algebraMap A C_A a)) = algebraMap A T_A a
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one]
    change τ (algebraMap T_A E (algebraMap A T_A a)) = algebraMap A T_A a
    exact τ.commutes (algebraMap A T_A a)
  refine ⟨u₀, hu₀, fun u hu => ?_⟩
  let u_A : C_A →ₐ[A] T_A :=
    { toRingHom := u, commutes' := fun a => RingHom.congr_fun hu a }
  have hu_sec : ∀ c : C_A, Ideal.Quotient.mk L_A (u_A c) = sC c := by
    intro c
    let c₀ : C := c
    obtain ⟨b, hb⟩ := hquot_α.2 (Ideal.Quotient.mk (I.map α) c₀)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hca : c₀ - α a ∈ I.map α := by
      rw [← Ideal.Quotient.eq]
      exact hb.symm
    have hL : u_A c - algebraMap A T_A a ∈ L_A := by
      have h1 := Ideal.mem_map_of_mem u hca
      rw [Ideal.map_map, hu] at h1
      have hua : u (α a) = φ a := RingHom.congr_fun hu a
      rw [map_sub, hua] at h1
      exact hφ h1
    have hsC : sC c = Ideal.Quotient.mk L_A (algebraMap A T_A a) := by
      change φQ (eQA.symm (Ideal.Quotient.mk (I.map α) c)) = _
      rw [← hb]
      change φQ (eQA.symm (eQA (Ideal.Quotient.mk I a))) = _
      rw [eQA.symm_apply_apply]
      rfl
    rw [hsC, Ideal.Quotient.eq]
    exact hL
  let τ'_A : E →ₐ[A] T_A :=
    Algebra.TensorProduct.lift (AlgHom.id A T_A) u_A (fun _ _ => Commute.all _ _)
  let τ' : E →ₐ[T_A] T_A :=
    { toRingHom := τ'_A.toRingHom
      commutes' := fun t => by change t * u_A 1 = t; rw [map_one, mul_one] }
  have hτ' : (Ideal.Quotient.mkₐ T_A L_A).comp τ' = σ := by
    have hA : ((Ideal.Quotient.mkₐ T_A L_A).comp τ').restrictScalars A = σ.restrictScalars A := by
      apply Algebra.TensorProduct.ext'
      intro t c
      change Ideal.Quotient.mk L_A (t * u_A c) = Ideal.Quotient.mk L_A t * sC c
      rw [map_mul, hu_sec c]
    exact AlgHom.ext fun z => AlgHom.congr_fun hA z
  have hEq : τ' = τ := hτ_uniq τ' hτ'
  ext c
  have h1 := AlgHom.congr_fun hEq ((1 : T_A) ⊗ₜ[A] (c : C_A))
  change (1 : T) * u c = u₀ c at h1
  rwa [one_mul] at h1

/-- `(HenselRing A I, η A I)` is a Henselization of `(A, I)`. -/
theorem HenselRing.isHenselization (A : Type u) [CommRing A] (I : Ideal A) :
    IsHenselization A I (HenselRing A I) (HenselRing.η A I) := by
  refine ⟨HenselRing.isHenselianPair A I, ?_, ?_⟩
  · -- Quotient bijectivity
    let inv : HenselRing A I ⧸ I.map (HenselRing.η A I) →+* A ⧸ I :=
      Ideal.Quotient.lift (I.map (HenselRing.η A I)) (HenselRing.pH A I)
        (fun _ hx => RingHom.mem_ker.mp ((HenselRing.map_η_eq_ker_pH A I) ▸ hx))
    have hleft : Function.LeftInverse inv (quotientMapInduced I (HenselRing.η A I)) := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact HenselRing.pH_η a
    have hright : Function.RightInverse inv (quotientMapInduced I (HenselRing.η A I)) := by
      intro y
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (HenselRing.pH A I h)
      change quotientMapInduced I (HenselRing.η A I) (HenselRing.pH A I h) =
        Ideal.Quotient.mk _ h
      rw [← ha]
      change Ideal.Quotient.mk _ (HenselRing.η A I a) = Ideal.Quotient.mk _ h
      rw [Ideal.Quotient.eq, HenselRing.map_η_eq_ker_pH, RingHom.mem_ker, map_sub,
        HenselRing.pH_η, ha, sub_self]
    exact ⟨hleft.injective, hright.surjective⟩
  · -- Initiality for every Henselian pair (T, L)
    intro T _ L hT φ hφ
    let T_A := AlgViaRing φ
    let L_A : Ideal T_A := L
    have hT_A : IsHenselianPair T_A L_A := hT
    let φQ : (A ⧸ I) →ₐ[A] (T_A ⧸ L_A) :=
      Ideal.Quotient.liftₐ I (Algebra.ofId A (T_A ⧸ L_A))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hφ (Ideal.mem_map_of_mem φ ha)))
    have hex_nbhd : ∀ e : EtaleNbhd A I,
        ∃! u : e.Ring →ₐ[A] T_A, (Ideal.Quotient.mkₐ A L_A).comp u = φQ.comp e.sec := by
      intro e
      let ET := TensorProduct A T_A e.Ring
      have _etET : Algebra.Etale T_A ET := Algebra.Etale.baseChange A e.Ring T_A
      let σ_A : ET →ₐ[A] (T_A ⧸ L_A) :=
        Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ A L_A) (φQ.comp e.sec)
          (fun _ _ => Commute.all _ _)
      let σ : ET →ₐ[T_A] (T_A ⧸ L_A) :=
        { toRingHom := σ_A.toRingHom
          commutes' := fun t => by
            change Ideal.Quotient.mk L_A t * φQ (e.sec 1) = Ideal.Quotient.mk L_A t
            rw [map_one, map_one, mul_one] }
      obtain ⟨τ, hτ, hτ_uniq⟩ := hT_A ET _etET σ
      let u₀ : e.Ring →ₐ[A] T_A :=
        (τ.restrictScalars A).comp
          (Algebra.TensorProduct.includeRight (R := A) (A := T_A) (B := e.Ring))
      have hu₀ : (Ideal.Quotient.mkₐ A L_A).comp u₀ = φQ.comp e.sec := by
        ext x
        change Ideal.Quotient.mk L_A (τ ((1 : T_A) ⊗ₜ[A] x)) = φQ (e.sec x)
        have h1 := AlgHom.congr_fun hτ ((1 : T_A) ⊗ₜ[A] x)
        change Ideal.Quotient.mk L_A (τ ((1 : T_A) ⊗ₜ[A] x)) =
          Ideal.Quotient.mk L_A 1 * φQ (e.sec x) at h1
        rw [h1, map_one, one_mul]
      refine ⟨u₀, hu₀, fun u hu => ?_⟩
      let τ'_A : ET →ₐ[A] T_A :=
        Algebra.TensorProduct.lift (AlgHom.id A T_A) u (fun _ _ => Commute.all _ _)
      let τ' : ET →ₐ[T_A] T_A :=
        { toRingHom := τ'_A.toRingHom
          commutes' := fun t => by change t * u 1 = t; rw [map_one, mul_one] }
      have hτ' : (Ideal.Quotient.mkₐ T_A L_A).comp τ' = σ := by
        have hA : ((Ideal.Quotient.mkₐ T_A L_A).comp τ').restrictScalars A =
            σ.restrictScalars A := by
          apply Algebra.TensorProduct.ext'
          intro t x
          change Ideal.Quotient.mk L_A (t * u x) = Ideal.Quotient.mk L_A t * φQ (e.sec x)
          have hux : Ideal.Quotient.mk L_A (u x) = φQ (e.sec x) := AlgHom.congr_fun hu x
          rw [map_mul, hux]
        exact AlgHom.ext fun z => AlgHom.congr_fun hA z
      have hEq : τ' = τ := hτ_uniq τ' hτ'
      ext x
      have h1 := AlgHom.congr_fun hEq ((1 : T_A) ⊗ₜ[A] x)
      change (1 : T_A) * u x = u₀ x at h1
      rwa [one_mul] at h1
    let lift_e (e : EtaleNbhd A I) : e.Ring →ₐ[A] T_A := (hex_nbhd e).choose
    have hlift_sec (e : EtaleNbhd A I) :
        (Ideal.Quotient.mkₐ A L_A).comp (lift_e e) = φQ.comp e.sec :=
      (hex_nbhd e).choose_spec.1
    have hlift_uniq (e : EtaleNbhd A I) (u : e.Ring →ₐ[A] T_A)
        (hu : (Ideal.Quotient.mkₐ A L_A).comp u = φQ.comp e.sec) : u = lift_e e :=
      (hex_nbhd e).choose_spec.2 u hu
    have hlift_comp : ∀ {e₁ e₂ : EtaleNbhd A I} (f : e₁.Ring →ₐ[A] e₂.Ring),
        e₂.sec.comp f = e₁.sec → (lift_e e₂).comp f = lift_e e₁ := by
      intro e₁ e₂ f hf
      apply hlift_uniq
      rw [← AlgHom.comp_assoc, hlift_sec e₂, AlgHom.comp_assoc, hf]
    let ψ_fun : HenselRing A I → T :=
      Quotient.lift (fun p => (lift_e p.1 p.2 : T)) (fun p q ⟨e₃, f₁, f₂, hf₁, hf₂, heq⟩ => by
        have h1 := AlgHom.congr_fun (hlift_comp f₁ hf₁) p.2
        have h2 := AlgHom.congr_fun (hlift_comp f₂ hf₂) q.2
        change lift_e e₃ (f₁ p.2) = lift_e p.1 p.2 at h1
        change lift_e e₃ (f₂ q.2) = lift_e q.1 q.2 at h2
        rw [← h1, ← h2, heq])
    let ψ : HenselRing A I →+* T :=
      { toFun := ψ_fun
        map_one' := map_one (lift_e (EtaleNbhd.base A I))
        map_mul' := fun a b => by
          obtain ⟨e, x, y, rfl, rfl⟩ := HenselRing.exists_common_two a b
          rw [show HenselRing.mk e x * HenselRing.mk e y = HenselRing.mk e (x * y) from
            HenselRing.mulAux_mk e x y]
          exact map_mul (lift_e e) x y
        map_zero' := map_zero (lift_e (EtaleNbhd.base A I))
        map_add' := fun a b => by
          obtain ⟨e, x, y, rfl, rfl⟩ := HenselRing.exists_common_two a b
          rw [show HenselRing.mk e x + HenselRing.mk e y = HenselRing.mk e (x + y) from
            HenselRing.addAux_mk e x y]
          exact map_add (lift_e e) x y }
    have hψ : ψ.comp (HenselRing.η A I) = φ := by
      ext a
      exact (lift_e (EtaleNbhd.base A I)).commutes a
    refine ⟨ψ, hψ, fun ψ' hψ' => ?_⟩
    ext h
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep h
    let u_e : e.Ring →ₐ[A] T_A :=
      { toRingHom := ψ'.comp (HenselRing.toHensel e)
        commutes' := fun a => by
          change ψ' (HenselRing.toHensel e (algebraMap A e.Ring a)) = φ a
          rw [HenselRing.toHensel_algebraMap]
          exact RingHom.congr_fun hψ' a }
    have hu_e : (Ideal.Quotient.mkₐ A L_A).comp u_e = φQ.comp e.sec := by
      ext y
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (e.sec y)
      have hsub : HenselRing.mk e y - HenselRing.η A I a ∈ I.map (HenselRing.η A I) := by
        rw [HenselRing.map_η_eq_ker_pH, RingHom.mem_ker, map_sub, HenselRing.pH_mk,
          HenselRing.pH_η, ha, sub_self]
      have hL : u_e y - algebraMap A T_A a ∈ L_A := by
        have h1 := Ideal.mem_map_of_mem ψ' hsub
        rw [Ideal.map_map, hψ'] at h1
        have hψa : ψ' (HenselRing.η A I a) = φ a := RingHom.congr_fun hψ' a
        rw [map_sub, hψa] at h1
        exact hφ h1
      change Ideal.Quotient.mk L_A (u_e y) = φQ (e.sec y)
      rw [← ha]
      change Ideal.Quotient.mk L_A (u_e y) = Ideal.Quotient.mk L_A (algebraMap A T_A a)
      exact Ideal.Quotient.eq.mpr hL
    have heq_u := hlift_uniq e u_e hu_e
    exact AlgHom.congr_fun heq_u x

/-- Yoneda transfer of Henselization along an étale neighborhood `α : A →+* C`. -/
lemma henselization_of_etale_nbhd
    {A C H : Type u} [CommRing A] [CommRing C] [CommRing H]
    (I : Ideal A) (α : A →+* C) (hα : RingHom.Etale α)
    (hquot_α : Function.Bijective (quotientMapInduced I α))
    (η : A →+* H) (hH : IsHenselization A I H η) :
    ∃ αH : C →+* H, αH.comp α = η ∧ IsHenselization C (I.map α) H αH := by
  obtain ⟨αH, hαH, _⟩ :=
    exists_unique_etale_lift_to_henselian I α hα hquot_α (I.map η) hH.1 η le_rfl
  have hmap : (I.map α).map αH = I.map η := by rw [Ideal.map_map, hαH]
  refine ⟨αH, hαH, ?_, ?_, ?_⟩
  · rw [hmap]; exact hH.1
  · -- Bijectivity of quotientMapInduced (I.map α) αH from composition with quotientMapInduced I α
    have hcomp_bij : Function.Bijective
        (Ideal.Quotient.lift I ((Ideal.Quotient.mk ((I.map α).map αH)).comp η)
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
            (hmap.symm ▸ Ideal.mem_map_of_mem η ha))) :=
      bijective_lift_of_ideal_eq I η hmap hH.2.1
    have hfun :
        ⇑(Ideal.Quotient.lift I ((Ideal.Quotient.mk ((I.map α).map αH)).comp η)
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
            (hmap.symm ▸ Ideal.mem_map_of_mem η ha))) =
        ⇑(quotientMapInduced (I.map α) αH) ∘ ⇑(quotientMapInduced I α) := by
      funext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (η a) = Ideal.Quotient.mk _ (αH (α a))
      rw [← hαH]; rfl
    rw [hfun] at hcomp_bij
    exact (hquot_α.of_comp_iff (quotientMapInduced (I.map α) αH)).mp hcomp_bij
  · -- Initiality of (H, αH) for (C, I.map α)
    intro T _ L hT φC hφC
    have hφA : I.map (φC.comp α) ≤ L := by rw [← Ideal.map_map]; exact hφC
    obtain ⟨ψ, hψ, hψ_uniq⟩ := hH.2.2 T L hT (φC.comp α) hφA
    obtain ⟨u, _, hu_uniq⟩ :=
      exists_unique_etale_lift_to_henselian I α hα hquot_α L hT (φC.comp α) hφA
    have hψ_αH : ψ.comp αH = φC := by
      have h1 : ψ.comp αH = u :=
        hu_uniq (ψ.comp αH) (by dsimp only; rw [RingHom.comp_assoc, hαH, hψ])
      have h2 : φC = u := hu_uniq φC rfl
      exact h1.trans h2.symm
    refine ⟨ψ, hψ_αH, fun ψ' hψ' =>
      hψ_uniq ψ' (by dsimp only; rw [← hαH, ← RingHom.comp_assoc, hψ'])⟩

/-- Any two Henselizations of the same pair `(C, K)` are uniquely isomorphic preserving
structure maps. -/
lemma henselization_iso_of_same_pair
    {C H₁ H₂ : Type u} [CommRing C] [CommRing H₁] [CommRing H₂]
    (K : Ideal C) (γ₁ : C →+* H₁) (γ₂ : C →+* H₂)
    (h₁ : IsHenselization C K H₁ γ₁) (h₂ : IsHenselization C K H₂ γ₂) :
    ∃ e : H₁ ≃+* H₂, e.toRingHom.comp γ₁ = γ₂ := by
  obtain ⟨f₁₂, hf₁₂, _⟩ := h₁.2.2 H₂ (K.map γ₂) h₂.1 γ₂ le_rfl
  obtain ⟨f₂₁, hf₂₁, _⟩ := h₂.2.2 H₁ (K.map γ₁) h₁.1 γ₁ le_rfl
  obtain ⟨_, _, h1_uniq⟩ := h₁.2.2 H₁ (K.map γ₁) h₁.1 γ₁ le_rfl
  obtain ⟨_, _, h2_uniq⟩ := h₂.2.2 H₂ (K.map γ₂) h₂.1 γ₂ le_rfl
  have hL : f₂₁.comp f₁₂ = RingHom.id H₁ :=
    (h1_uniq (f₂₁.comp f₁₂) (by dsimp only; rw [RingHom.comp_assoc, hf₁₂, hf₂₁])).trans
      (h1_uniq (RingHom.id H₁) (RingHom.id_comp γ₁)).symm
  have hR : f₁₂.comp f₂₁ = RingHom.id H₂ :=
    (h2_uniq (f₁₂.comp f₂₁) (by dsimp only; rw [RingHom.comp_assoc, hf₂₁, hf₁₂])).trans
      (h2_uniq (RingHom.id H₂) (RingHom.id_comp γ₂)).symm
  exact ⟨{ toFun := f₁₂
           invFun := f₂₁
           left_inv := fun x => RingHom.congr_fun hL x
           right_inv := fun y => RingHom.congr_fun hR y
           map_mul' := f₁₂.map_mul
           map_add' := f₁₂.map_add }, hf₁₂⟩

/-- Uniqueness of lifts for formally unramified algebras across a square-zero ideal. -/
lemma formallyUnramified_lift_unique_sq_zero
    {A C S : Type u} [CommRing A] [CommRing C] [Algebra A C] [Algebra.FormallyUnramified A C]
    [CommRing S] [Algebra A S] (M : Ideal S) (hM : M ^ 2 = ⊥)
    (h₁ h₂ : C →ₐ[A] S)
    (hmod : (Ideal.Quotient.mkₐ A M).comp h₁ = (Ideal.Quotient.mkₐ A M).comp h₂) :
    h₁ = h₂ := by
  have hdiff : ∀ x : C, h₁ x - h₂ x ∈ M := fun x =>
    Ideal.Quotient.eq.mp (AlgHom.congr_fun hmod x)
  let _modCM : Module C ↥M := Module.compHom ↥M h₂.toRingHom
  have _towerACM : IsScalarTower A C ↥M :=
    ⟨fun a c m => Subtype.ext (by
      change h₂ (a • c) * m.1 = a • (h₂ c * m.1)
      rw [Algebra.smul_def, map_mul, h₂.commutes, Algebra.smul_def, mul_assoc])⟩
  let δ : Derivation A C ↥M :=
    { toFun := fun x => ⟨h₁ x - h₂ x, hdiff x⟩
      map_add' := fun x y => Subtype.ext (by
        change h₁ (x + y) - h₂ (x + y) = (h₁ x - h₂ x) + (h₁ y - h₂ y)
        rw [map_add, map_add]; ring)
      map_smul' := fun a x => Subtype.ext (by
        change h₁ (a • x) - h₂ (a • x) = a • (h₁ x - h₂ x)
        rw [Algebra.smul_def, map_mul, map_mul, h₁.commutes, h₂.commutes, Algebra.smul_def]; ring)
      map_one_eq_zero' := Subtype.ext (by
        change h₁ 1 - h₂ 1 = 0; rw [map_one, map_one, sub_self])
      leibniz' := fun x y => Subtype.ext (by
        change h₁ (x * y) - h₂ (x * y) = h₂ x * (h₁ y - h₂ y) + h₂ y * (h₁ x - h₂ x)
        have hprod : (h₁ x - h₂ x) * (h₁ y - h₂ y) = 0 := by
          have hm : (h₁ x - h₂ x) * (h₁ y - h₂ y) ∈ M ^ 2 := by
            rw [sq]; exact Ideal.mul_mem_mul (hdiff x) (hdiff y)
          rw [hM] at hm
          exact Ideal.mem_bot.mp hm
        rw [map_mul, map_mul]
        linear_combination hprod) }
  ext x
  have h0 : δ x = 0 := by
    have hD0 : KaehlerDifferential.D A C x = 0 := Subsingleton.elim _ _
    have h1 := Derivation.liftKaehlerDifferential_comp_D δ x
    rw [hD0, map_zero] at h1
    exact h1.symm
  exact sub_eq_zero.mp (congrArg Subtype.val h0)

/-- `I ^ n • ⊤ = I ^ n` as ideals of `A`. -/
lemma ideal_pow_smul_top {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ) :
    I ^ n • (⊤ : Ideal A) = I ^ n := by
  apply le_antisymm
  · exact Submodule.smul_le.mpr fun _ hr _ _ => (I ^ n).mul_mem_right _ hr
  · intro x hx
    have h := Submodule.smul_mem_smul hx (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))
    rw [show x • (1 : A) = x from mul_one x] at h
    exact h

/-- An étale neighborhood map `α : A →+* C` with `A ⧸ I ≃ C ⧸ I C` induces bijections
`A ⧸ I^n ≃ C ⧸ (I C)^n` for every `n : ℕ`. -/
lemma quotient_pow_bijective_of_etale
    {A C : Type u} [CommRing A] [CommRing C]
    (I : Ideal A) (α : A →+* C) (hα : RingHom.Etale α)
    (hquot : Function.Bijective (quotientMapInduced I α)) (n : ℕ) :
    Function.Bijective
      (Ideal.Quotient.lift (I ^ n • (⊤ : Ideal A))
        ((Ideal.Quotient.mk ((I.map α) ^ n • (⊤ : Ideal C))).comp α)
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [ideal_pow_smul_top] at ha ⊢
          rw [← Ideal.map_pow]
          exact Ideal.mem_map_of_mem α ha))) := by
  -- First prove bijectivity for plain I^n → (I.map α)^n
  let q (m : ℕ) : A ⧸ I ^ m →+* C ⧸ (I.map α) ^ m :=
    Ideal.Quotient.lift (I ^ m) ((Ideal.Quotient.mk ((I.map α) ^ m)).comp α)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.map_pow α I m ▸ Ideal.mem_map_of_mem α ha))
  have hq_bij : ∀ m : ℕ, Function.Bijective (q m) := by
    intro m
    cases m with
    | zero =>
      constructor
      · intro x y _
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]
        trivial
      · intro y
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨0, ?_⟩
        rw [map_zero]
        change Ideal.Quotient.mk ((I.map α) ^ 0) 0 = Ideal.Quotient.mk ((I.map α) ^ 0) c
        rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]
        trivial
    | succ k =>
      let C_A := AlgViaRing α
      let I_C : Ideal C_A := I.map (algebraMap A C_A)
      have _etAC : Algebra.Etale A C_A := hα
      have _fsAC : Algebra.FormallySmooth A C_A := formallySmooth_of_formallyEtale
      have _fuAC : Algebra.FormallyUnramified A C_A := formallyUnramified_of_formallyEtale
      let qA (m : ℕ) : A ⧸ I ^ m →+* C_A ⧸ I_C ^ m :=
        Ideal.Quotient.lift (I ^ m) ((Ideal.Quotient.mk (I_C ^ m)).comp (algebraMap A C_A))
          (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.map_pow (algebraMap A C_A) I m ▸ Ideal.mem_map_of_mem (algebraMap A C_A) ha))
      have hstep : ∀ j : ℕ,
          ∃ g : C_A →ₐ[A] (A ⧸ I ^ (j + 1)),
            (qA (j + 1)).comp g.toRingHom = Ideal.Quotient.mk (I_C ^ (j + 1)) := by
        intro j
        induction j with
        | zero =>
          let eQ := RingEquiv.ofBijective _ hquot
          let e1A : A ⧸ I ≃+* A ⧸ I ^ 1 := idealQuotientEquivOfEq (pow_one I).symm
          let e1C : C_A ⧸ I_C ^ 1 ≃+* C_A ⧸ I_C := idealQuotientEquivOfEq (pow_one I_C)
          let g0 : C_A →ₐ[A] (A ⧸ I ^ 1) :=
            { toRingHom := e1A.toRingHom.comp (eQ.symm.toRingHom.comp (e1C.toRingHom.comp
                (Ideal.Quotient.mk (I_C ^ 1))))
              commutes' := fun a => by
                change e1A (eQ.symm (e1C (Ideal.Quotient.mk (I_C ^ 1) (algebraMap A C_A a)))) =
                  Ideal.Quotient.mk (I ^ 1) a
                rw [idealQuotientEquivOfEq_mk]
                change e1A (eQ.symm (eQ (Ideal.Quotient.mk I a))) = Ideal.Quotient.mk (I ^ 1) a
                rw [eQ.symm_apply_apply, idealQuotientEquivOfEq_mk] }
          refine ⟨g0, ?_⟩
          ext c
          obtain ⟨b, hb⟩ := hquot.2 (Ideal.Quotient.mk (I.map α) c)
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
          have hg0c : g0 c = Ideal.Quotient.mk (I ^ 1) a := by
            change e1A (eQ.symm (e1C (Ideal.Quotient.mk (I_C ^ 1) c))) = Ideal.Quotient.mk (I ^ 1) a
            rw [idealQuotientEquivOfEq_mk]
            change e1A (eQ.symm (Ideal.Quotient.mk (I.map α) c)) = Ideal.Quotient.mk (I ^ 1) a
            rw [← hb]
            change e1A (eQ.symm (eQ (Ideal.Quotient.mk I a))) = Ideal.Quotient.mk (I ^ 1) a
            rw [eQ.symm_apply_apply, idealQuotientEquivOfEq_mk]
          change qA 1 (g0 c) = Ideal.Quotient.mk (I_C ^ 1) c
          rw [hg0c]
          change Ideal.Quotient.mk (I_C ^ 1) (algebraMap A C_A a) = Ideal.Quotient.mk (I_C ^ 1) c
          rw [Ideal.Quotient.eq, pow_one]
          exact Ideal.Quotient.eq.mp hb
        | succ j ih =>
          obtain ⟨gm, hgm⟩ := ih
          let m := j + 1
          let T := A ⧸ I ^ (m + 1)
          let N : Ideal T := (I ^ m).map (Ideal.Quotient.mk (I ^ (m + 1)))
          have hN2 : N ^ 2 = ⊥ := by
            rw [← Ideal.map_pow, ← pow_mul, eq_bot_iff, Ideal.map_le_iff_le_comap]
            intro x hx
            rw [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.pow_le_pow_right (by omega : m + 1 ≤ m * 2) hx
          let redA : T →ₐ[A] (A ⧸ I ^ m) :=
            Ideal.Quotient.liftₐ (I ^ (m + 1)) (Ideal.Quotient.mkₐ A (I ^ m))
              (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
                (Ideal.pow_le_pow_right (Nat.le_succ m) ha))
          let fwdTN : (T ⧸ N) →ₐ[A] (A ⧸ I ^ m) :=
            Ideal.Quotient.liftₐ N redA (fun x hx => by
              have hle : N ≤ RingHom.ker redA.toRingHom := by
                rw [Ideal.map_le_iff_le_comap]
                intro a ha
                rw [Ideal.mem_comap, RingHom.mem_ker]
                exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
              exact RingHom.mem_ker.mp (hle hx))
          let bwdTN : (A ⧸ I ^ m) →ₐ[A] (T ⧸ N) :=
            Ideal.Quotient.liftₐ (I ^ m)
              ((Ideal.Quotient.mkₐ A N).comp (Ideal.Quotient.mkₐ A (I ^ (m + 1))))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
          obtain ⟨gm1, hgm1⟩ :=
            Algebra.FormallySmooth.comp_surjective A C_A N hN2 (bwdTN.comp gm)
          have hred_gm1 : redA.comp gm1 = gm := by
            have h1 : fwdTN.comp ((Ideal.Quotient.mkₐ A N).comp gm1) = fwdTN.comp (bwdTN.comp gm) :=
              congrArg (AlgHom.comp fwdTN) hgm1
            ext c
            have hc := AlgHom.congr_fun h1 c
            change redA (gm1 c) = fwdTN (bwdTN (gm c)) at hc
            change redA (gm1 c) = gm c
            rw [hc]
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (gm c)
            rw [← ha]; rfl
          -- Prove (qA (m + 1)).comp gm1.toRingHom = mk (I_C ^ (m + 1)) via FormallyUnramified
          let S := C_A ⧸ I_C ^ (m + 1)
          let M : Ideal S := (I_C ^ m).map (Ideal.Quotient.mk (I_C ^ (m + 1)))
          have hM2 : M ^ 2 = ⊥ := by
            rw [show M ^ 2 = ((I_C ^ m) ^ 2).map (Ideal.Quotient.mk (I_C ^ (m + 1))) from
              (Ideal.map_pow (Ideal.Quotient.mk (I_C ^ (m + 1))) (I_C ^ m) 2).symm,
              ← pow_mul, eq_bot_iff, Ideal.map_le_iff_le_comap]
            intro x hx
            rw [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.pow_le_pow_right (by omega : m + 1 ≤ m * 2) hx
          let h₁ : C_A →ₐ[A] S :=
            { toRingHom := (qA (m + 1)).comp gm1.toRingHom
              commutes' := fun a => by
                change qA (m + 1) (gm1 (algebraMap A C_A a)) =
                  Ideal.Quotient.mk (I_C ^ (m + 1)) (algebraMap A C_A a)
                rw [gm1.commutes]; rfl }
          let h₂ : C_A →ₐ[A] S := Ideal.Quotient.mkₐ A (I_C ^ (m + 1))
          have hmod : (Ideal.Quotient.mkₐ A M).comp h₁ = (Ideal.Quotient.mkₐ A M).comp h₂ := by
            ext c
            change Ideal.Quotient.mk M (qA (m + 1) (gm1 c)) =
              Ideal.Quotient.mk M (Ideal.Quotient.mk (I_C ^ (m + 1)) c)
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (gm1 c)
            have hred_a : Ideal.Quotient.mk (I ^ m) a = gm c := by
              have h1 := AlgHom.congr_fun hred_gm1 c
              change redA (gm1 c) = gm c at h1
              rw [← ha] at h1
              exact h1
            have hqc : Ideal.Quotient.mk (I_C ^ m) (algebraMap A C_A a) =
                Ideal.Quotient.mk (I_C ^ m) c := by
              have h1 := RingHom.congr_fun hgm c
              change qA m (gm c) = Ideal.Quotient.mk (I_C ^ m) c at h1
              rw [← hred_a] at h1
              exact h1
            rw [← ha]
            change Ideal.Quotient.mk M (Ideal.Quotient.mk (I_C ^ (m + 1)) (algebraMap A C_A a)) =
              Ideal.Quotient.mk M (Ideal.Quotient.mk (I_C ^ (m + 1)) c)
            rw [Ideal.Quotient.eq, ← map_sub]
            exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp hqc)
          have heq := formallyUnramified_lift_unique_sq_zero M hM2 h₁ h₂ hmod
          exact ⟨gm1, congrArg AlgHom.toRingHom heq⟩
      obtain ⟨g, hg⟩ := hstep k
      have hker : I_C ^ (k + 1) ≤ RingHom.ker g.toRingHom := by
        change (I.map (algebraMap A C_A)) ^ (k + 1) ≤ RingHom.ker g.toRingHom
        rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change g (algebraMap A C_A a) = 0
        rw [g.commutes]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      let inv := Ideal.Quotient.lift (I_C ^ (k + 1)) g.toRingHom
        (fun _ hx => RingHom.mem_ker.mp (hker hx))
      have hleft : Function.LeftInverse inv (qA (k + 1)) := by
        intro x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact g.commutes a
      have hright : Function.RightInverse inv (qA (k + 1)) := by
        intro y
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact RingHom.congr_fun hg c
      exact ⟨hleft.injective, hright.surjective⟩
  -- Transport along I^n • ⊤ = I^n and (I.map α)^n • ⊤ = (I.map α)^n
  let eA : A ⧸ (I ^ n • (⊤ : Ideal A)) ≃+* A ⧸ I ^ n :=
    idealQuotientEquivOfEq (ideal_pow_smul_top I n)
  let eC : C ⧸ (I.map α) ^ n ≃+* C ⧸ ((I.map α) ^ n • (⊤ : Ideal C)) :=
    idealQuotientEquivOfEq (ideal_pow_smul_top (I.map α) n).symm
  have hcomp : Function.Bijective (⇑eC ∘ ⇑(q n) ∘ ⇑eA) :=
    eC.bijective.comp ((hq_bij n).comp eA.bijective)
  have hfun :
      ⇑(Ideal.Quotient.lift (I ^ n • (⊤ : Ideal A))
        ((Ideal.Quotient.mk ((I.map α) ^ n • (⊤ : Ideal C))).comp α)
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [ideal_pow_smul_top] at ha ⊢
          rw [← Ideal.map_pow]
          exact Ideal.mem_map_of_mem α ha))) =
      ⇑eC ∘ ⇑(q n) ∘ ⇑eA := by
    funext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (α a) = eC (q n (eA (Ideal.Quotient.mk _ a)))
    rw [idealQuotientEquivOfEq_mk]
    change Ideal.Quotient.mk _ (α a) = eC (Ideal.Quotient.mk _ (α a))
    rw [idealQuotientEquivOfEq_mk]
  rw [hfun]
  exact hcomp

/-- Ring equivalence of adic completions induced by an étale neighborhood `α : A →+* C`. -/
noncomputable def adicCompletionEquivOfEtale
    {A C : Type u} [CommRing A] [CommRing C]
    (I : Ideal A) (α : A →+* C) (hα : RingHom.Etale α)
    (hquot : Function.Bijective (quotientMapInduced I α)) :
    AdicCompletion I A ≃+* AdicCompletion (I.map α) C :=
  let e_n (n : ℕ) :
      (A ⧸ (I ^ n • (⊤ : Ideal A))) ≃+* (C ⧸ ((I.map α) ^ n • (⊤ : Ideal C))) :=
    RingEquiv.ofBijective _ (quotient_pow_bijective_of_etale I α hα hquot n)
  have htrans_fwd : ∀ {m n : ℕ} (h : m ≤ n) (x : A ⧸ (I ^ n • (⊤ : Ideal A))),
      AdicCompletion.transitionMap (I.map α) C h (e_n n x) =
        e_n m (AdicCompletion.transitionMap I A h x) := by
    intro m n h x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have htrans_bwd : ∀ {m n : ℕ} (h : m ≤ n) (y : C ⧸ ((I.map α) ^ n • (⊤ : Ideal C))),
      AdicCompletion.transitionMap I A h ((e_n n).symm y) =
        (e_n m).symm (AdicCompletion.transitionMap (I.map α) C h y) := by
    intro m n h y
    apply (e_n m).injective
    rw [← htrans_fwd h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  { toFun := fun x => ⟨fun n => e_n n (x.val n), fun h => by rw [htrans_fwd h, x.property h]⟩
    invFun := fun y =>
      ⟨fun n => (e_n n).symm (y.val n), fun h => by rw [htrans_bwd h, y.property h]⟩
    left_inv := fun x => AdicCompletion.ext fun n => (e_n n).symm_apply_apply (x.val n)
    right_inv := fun y => AdicCompletion.ext fun n => (e_n n).apply_symm_apply (y.val n)
    map_mul' := fun x y => AdicCompletion.ext fun n => by
      change e_n n ((x * y).val n) = (e_n n (x.val n)) * (e_n n (y.val n))
      rw [AdicCompletion.val_mul]
      exact (e_n n).map_mul (x.val n) (y.val n)
    map_add' := fun x y => AdicCompletion.ext fun n => by
      change e_n n ((x + y).val n) = e_n n (x.val n) + e_n n (y.val n)
      rw [congrFun (AdicCompletion.val_add x y) n]
      exact (e_n n).map_add (x.val n) (y.val n) }

lemma adicCompletionEquivOfEtale_of
    {A C : Type u} [CommRing A] [CommRing C]
    (I : Ideal A) (α : A →+* C) (hα : RingHom.Etale α)
    (hquot : Function.Bijective (quotientMapInduced I α)) (a : A) :
    adicCompletionEquivOfEtale I α hα hquot (AdicCompletion.of I A a) =
      AdicCompletion.of (I.map α) C (α a) := by
  apply AdicCompletion.ext
  intro n
  change (RingEquiv.ofBijective _ (quotient_pow_bijective_of_etale I α hα hquot n))
      ((AdicCompletion.of I A a).val n) = (AdicCompletion.of (I.map α) C (α a)).val n
  rw [AdicCompletion.of_apply, AdicCompletion.of_apply]
  rfl

lemma adicCompletionModIdeal_equiv_of_etale
    {A C : Type u} [CommRing A] [CommRing C]
    (I : Ideal A) (α : A →+* C) (hα : RingHom.Etale α)
    (hquot : Function.Bijective (quotientMapInduced I α)) (x : AdicCompletion I A) :
    adicCompletionModIdeal C (I.map α) (adicCompletionEquivOfEtale I α hα hquot x) =
      quotientMapInduced I α (adicCompletionModIdeal A I x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  change quotPowOneToIdeal C (I.map α)
      ((RingEquiv.ofBijective _ (quotient_pow_bijective_of_etale I α hα hquot 1)) (x.val 1)) =
    quotientMapInduced I α (quotPowOneToIdeal A I (x.val 1))
  rw [← ha]
  rfl

/-- Transport an adic completion equivalence across an equality of ideals. -/
noncomputable def adicCompletionEquivOfEq {C : Type u} [CommRing C] {J₁ J₂ : Ideal C}
    (h : J₁ = J₂) :
    AdicCompletion J₁ C ≃+* AdicCompletion J₂ C :=
  h ▸ RingEquiv.refl (AdicCompletion J₁ C)

lemma adicCompletionEquivOfEq_of {C : Type u} [CommRing C] {J₁ J₂ : Ideal C} (h : J₁ = J₂)
    (c : C) :
    adicCompletionEquivOfEq h (AdicCompletion.of J₁ C c) = AdicCompletion.of J₂ C c := by
  subst h; rfl

lemma adicCompletionModIdeal_equivOfEq {C : Type u} [CommRing C] {J₁ J₂ : Ideal C} (h : J₁ = J₂)
    (x : AdicCompletion J₁ C) :
    adicCompletionModIdeal C J₂ (adicCompletionEquivOfEq h x) =
      idealQuotientEquivOfEq h (adicCompletionModIdeal C J₁ x) := by
  subst h
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  change quotPowOneToIdeal C J₁ (x.val 1) =
    idealQuotientEquivOfEq rfl (quotPowOneToIdeal C J₁ (x.val 1))
  rw [← hc]
  rfl

/-- Main theorem combining Parts (1), (2), and (3) for MathOverflow 102382. -/
theorem main_proof (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (I : Ideal A) [Algebra.Smooth R (A ⧸ I)] :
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
  have hpart1 := exists_common_etale_neighborhood R A I
  obtain ⟨C, _, α, β, het_α, het_β, hR_comm, hIJ_raw, hquot_α, hquot_β, hZ_compat⟩ := hpart1
  have hIJ_eq : I.map α = (normalZeroIdeal A I).map β := hIJ_raw
  refine ⟨⟨C, inferInstance, α, β, het_α, het_β, hR_comm, hIJ_eq, hquot_α, hquot_β, hZ_compat⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Existence of Henselization of (A, I)
    exact ⟨HenselRing A I, inferInstance, HenselRing.η A I, HenselRing.isHenselization A I⟩
  · -- Existence of Henselization of (NormalBundleAlg A I, normalZeroIdeal A I)
    exact ⟨HenselRing (NormalBundleAlg A I) (normalZeroIdeal A I), inferInstance,
      HenselRing.η (NormalBundleAlg A I) (normalZeroIdeal A I),
      HenselRing.isHenselization (NormalBundleAlg A I) (normalZeroIdeal A I)⟩
  · -- Isomorphism of any two Henselizations over R and Z
    intro H₁ _ η₁ H₂ _ η₂ hH₁ hH₂
    obtain ⟨αH₁, hαH₁, hCH₁⟩ := henselization_of_etale_nbhd I α het_α hquot_α η₁ hH₁
    obtain ⟨βH₂, hβH₂, hCH₂⟩ :=
      henselization_of_etale_nbhd (normalZeroIdeal A I) β het_β hquot_β η₂ hH₂
    rw [← hIJ_eq] at hCH₂
    obtain ⟨e, he⟩ := henselization_iso_of_same_pair (I.map α) αH₁ βH₂ hCH₁ hCH₂
    refine ⟨e, ?_, ?_, ?_⟩
    · intro r
      have h1 : η₁ (algebraMap R A r) = αH₁ (α (algebraMap R A r)) :=
        (RingHom.congr_fun hαH₁ (algebraMap R A r)).symm
      have h2 : e (αH₁ (α (algebraMap R A r))) = βH₂ (α (algebraMap R A r)) :=
        RingHom.congr_fun he (α (algebraMap R A r))
      have h3 : α (algebraMap R A r) = β (normalBundleStructureMap R A I r) :=
        RingHom.congr_fun hR_comm r
      have h4 : βH₂ (β (normalBundleStructureMap R A I r)) =
          η₂ (normalBundleStructureMap R A I r) :=
        RingHom.congr_fun hβH₂ (normalBundleStructureMap R A I r)
      rw [h1, h2, h3, h4]
    · rw [← hαH₁, ← Ideal.map_map, Ideal.map_map, he, hIJ_eq, Ideal.map_map, hβH₂]
    · intro x
      rw [Ideal.Quotient.eq]
      have hx_mem : α x - β (algebraMap (A ⧸ I) (NormalBundleAlg A I) (Ideal.Quotient.mk I x)) ∈
          I.map α := Ideal.Quotient.eq.mp (hZ_compat x)
      have hmem2 := Ideal.mem_map_of_mem βH₂ hx_mem
      rw [hIJ_eq, Ideal.map_map, hβH₂, map_sub] at hmem2
      have h1 : βH₂ (α x) = e (η₁ x) := by
        rw [← RingHom.congr_fun he (α x)]
        change e (αH₁ (α x)) = e (η₁ x)
        rw [show αH₁ (α x) = η₁ x from RingHom.congr_fun hαH₁ x]
      have h2 : βH₂ (β (algebraMap (A ⧸ I) (NormalBundleAlg A I) (Ideal.Quotient.mk I x))) =
          η₂ (algebraMap (A ⧸ I) (NormalBundleAlg A I) (Ideal.Quotient.mk I x)) :=
        RingHom.congr_fun hβH₂ _
      rw [h1, h2] at hmem2
      exact hmem2
  · -- Part (3): Adic completions isomorphism over R and Z
    have hquot_α' : Function.Bijective (quotientMapInduced I α) := hquot_α
    have hquot_β' : Function.Bijective (quotientMapInduced (normalZeroIdeal A I) β) := hquot_β
    let e_α := adicCompletionEquivOfEtale I α het_α hquot_α'
    let e_β := adicCompletionEquivOfEtale (normalZeroIdeal A I) β het_β hquot_β'
    let e_eq := adicCompletionEquivOfEq hIJ_eq
    let e : AdicCompletion I A ≃+* AdicCompletion (normalZeroIdeal A I) (NormalBundleAlg A I) :=
      (e_α.trans e_eq).trans e_β.symm
    refine ⟨e, ?_, ?_⟩
    · intro r
      apply e_β.injective
      change e_β (e_β.symm (e_eq (e_α (AdicCompletion.of I A (algebraMap R A r))))) = _
      rw [e_β.apply_symm_apply]
      dsimp only [e_α, e_β, e_eq]
      rw [adicCompletionEquivOfEtale_of, adicCompletionEquivOfEq_of,
        adicCompletionEquivOfEtale_of]
      exact congrArg (AdicCompletion.of _ C) (RingHom.congr_fun hR_comm r)
    · intro x
      let y := e x
      have hy : e_β y = e_eq (e_α x) := e_β.apply_symm_apply _
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (adicCompletionModIdeal A I x)
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := normalZeroIdeal A I)
        (adicCompletionModIdeal (NormalBundleAlg A I) (normalZeroIdeal A I) y)
      have hbase : normalCompletionToBase A I y = normalZeroProj A I w := by
        change Ideal.Quotient.lift (normalZeroIdeal A I) (normalZeroProj A I).toRingHom
            (fun _ hx => RingHom.mem_ker.mp hx)
            (adicCompletionModIdeal (NormalBundleAlg A I) (normalZeroIdeal A I) y) = _
        rw [← hw]; rfl
      rw [hbase, ← ha]
      obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (I := I) (normalZeroProj A I w)
      rw [← ha']
      apply hquot_α.1
      change Ideal.Quotient.mk (I.map α) (α a') = Ideal.Quotient.mk (I.map α) (α a)
      -- Compare both in C ⧸ (normalZeroIdeal A I).map β via idealQuotientEquivOfEq hIJ_eq
      apply (idealQuotientEquivOfEq hIJ_eq).injective
      have hLHS : idealQuotientEquivOfEq hIJ_eq (Ideal.Quotient.mk (I.map α) (α a')) =
          Ideal.Quotient.mk ((normalZeroIdeal A I).map β) (β w) := by
        have hw_sub : w - algebraMap (A ⧸ I) (NormalBundleAlg A I) (Ideal.Quotient.mk I a') ∈
            normalZeroIdeal A I := by
          rw [normalZeroIdeal, RingHom.mem_ker, map_sub]
          change normalZeroProj A I w -
            normalZeroProj A I (algebraMap _ _ (Ideal.Quotient.mk I a')) = 0
          rw [(normalZeroProj A I).commutes, ha', Algebra.algebraMap_self, RingHom.id_apply,
            sub_self]
        have h1 := congrArg (idealQuotientEquivOfEq hIJ_eq) (hZ_compat a')
        rw [idealQuotientEquivOfEq_mk, idealQuotientEquivOfEq_mk] at h1
        rw [idealQuotientEquivOfEq_mk, h1, Ideal.Quotient.eq]
        have hmem := Ideal.mem_map_of_mem β ((normalZeroIdeal A I).neg_mem hw_sub)
        rw [map_neg, map_sub, neg_sub] at hmem
        exact hmem
      have hRHS : idealQuotientEquivOfEq hIJ_eq (Ideal.Quotient.mk (I.map α) (α a)) =
          Ideal.Quotient.mk ((normalZeroIdeal A I).map β) (β w) := by
        have h1 : Ideal.Quotient.mk (I.map α) (α a) =
            adicCompletionModIdeal C (I.map α) (e_α x) := by
          dsimp only [e_α]
          rw [adicCompletionModIdeal_equiv_of_etale, ← ha]; rfl
        have h2 : Ideal.Quotient.mk ((normalZeroIdeal A I).map β) (β w) =
            adicCompletionModIdeal C ((normalZeroIdeal A I).map β) (e_β y) := by
          dsimp only [e_β]
          rw [adicCompletionModIdeal_equiv_of_etale, ← hw]; rfl
        rw [h1, h2, hy]
        dsimp only [e_eq]
        rw [adicCompletionModIdeal_equivOfEq]
      exact hLHS.trans hRHS.symm

end FinalAssembly

end OMA.MO102382

theorem OMA.solution : type_of% @OMA.S_mo_102382.main :=
  OMA.MO102382.main_proof
