import OMAStatements.S_mo_277013

/-!
# Disproof of MO 277013: Not every permutation is the Nakayama permutation of a finite-dimensional Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field `K`.
We prove from first principles:
1. `comul_antipode`: the antipode `S` is an anti-coalgebra map.
2. Fundamental theorem of Hopf modules for `Module.Dual K A`, giving Larson–Sweedler:
   `finrank K (RIntDual K A) = 1`, bijectivity of `S`, a Frobenius right integral `λ ∈ A*`,
   a left integral `Λ ∈ A` with `λ Λ = 1` and modular character `α : A →ₐ[K] K`,
   the distinguished group-like `g ∈ A`, the Nakayama automorphism `νInv`, and Radford's formula
   for `νInv^[2 * k]`.
3. Frobenius Hom-duality + Fitting's lemma for indecomposable finitely generated projectives:
   if `HasNakayamaPerm A n σ`, then `S i ≃ₗ[A] Twist νInv (S (σ i))` for all `i : Fin n`.
4. Evaluating on the 1-dimensional trivial module `K_ε`:
   there is `i₀ : Fin n` such that `σ^[k] i₀ = i₀ → ∀ j, σ^[2 * k] j = j`.
5. For `n = 7` and `σ = (0 1 2)(3 4 5 6)` (cycle lengths 3 and 4), no `i₀ : Fin 7` satisfies this.
-/

namespace OMA.Disproof_mo_277013

open Coalgebra Bialgebra HopfAlgebra TensorProduct WithConv CategoryTheory

/-! ## Section 1: Basic Hopf Algebra Identities -/

section HopfBasics

variable {K A : Type} [Field K] [Ring A] [HopfAlgebra K A]

/-- Coassociativity in Sweedler sum form for any trilinear map `F : A →ₗ A →ₗ A →ₗ M`. -/
lemma coassoc_sum {M : Type*} [AddCommMonoid M] [Module K M]
    (F : A →ₗ[K] A →ₗ[K] A →ₗ[K] M) (a : A) :
    ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).left i)).index,
      F ((ℛ K ((ℛ K a).left i)).left j) ((ℛ K ((ℛ K a).left i)).right j) ((ℛ K a).right i) =
    ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).right i)).index,
      F ((ℛ K a).left i) ((ℛ K ((ℛ K a).right i)).left j) ((ℛ K ((ℛ K a).right i)).right j) := by
  let L : A →ₗ[K] (A ⊗[K] A →ₗ[K] M) :=
    { toFun := fun x => TensorProduct.lift (F x)
      map_add' := fun x y => by ext u v; simp
      map_smul' := fun c x => by ext u v; simp }
  let H : A ⊗[K] (A ⊗[K] A) →ₗ[K] M := TensorProduct.lift L
  have hEq := congrArg H (Coalgebra.sum_tmul_tmul_eq (ℛ K a)
    (fun i => ℛ K ((ℛ K a).left i)) (fun i => ℛ K ((ℛ K a).right i)))
  simpa [H, L, map_sum] using hEq

/-- Left counit in sum form: `∑ ε(a₁) • a₂ = a`. -/
lemma sum_counit_smul_right (a : A) :
    ∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).left i) • (ℛ K a).right i = a := by
  have h := congrArg (TensorProduct.lid K A) (Coalgebra.sum_counit_tmul_eq (ℛ K a))
  rw [map_sum] at h
  simpa only [TensorProduct.lid_tmul, one_smul] using h

/-- Right counit in sum form: `∑ ε(a₂) • a₁ = a`. -/
lemma sum_counit_smul_left (a : A) :
    ∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).right i) • (ℛ K a).left i = a := by
  have h := congrArg (TensorProduct.rid K A) (Coalgebra.sum_tmul_counit_eq (ℛ K a))
  rw [map_sum] at h
  simpa only [TensorProduct.rid_tmul, one_smul] using h

/-- The antipode is an anti-coalgebra map: `Δ(S a) = ∑ S(a₂) ⊗ S(a₁)`. -/
lemma comul_comp_antipode :
    comul (R := K) (A := A) ∘ₗ antipode K =
      TensorProduct.map (antipode K) (antipode K) ∘ₗ
        (TensorProduct.comm K A A).toLinearMap ∘ₗ comul (R := K) (A := A) := by
  let δ : A →ₗ[K] A ⊗[K] A := comul (R := K) (A := A)
  let Fmap : A →ₗ[K] A ⊗[K] A := δ ∘ₗ antipode K
  let Gmap : A →ₗ[K] A ⊗[K] A :=
    TensorProduct.map (antipode K) (antipode K) ∘ₗ (TensorProduct.comm K A A).toLinearMap ∘ₗ δ
  have hR : toConv δ * toConv Fmap = 1 := LinearMap.comul_right_inv
  have hL : toConv Gmap * toConv δ = 1 := by
    apply WithConv.ext
    ext a
    simp only [LinearMap.convMul_def, LinearMap.convOne_def, ofConv_toConv,
      LinearMap.comp_apply, Gmap, δ]
    rw [← (ℛ K a).eq, map_sum, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mul'_apply]
    have hstep :
        ∑ i ∈ (ℛ K a).index,
          (TensorProduct.map (antipode K) (antipode K)
            ((TensorProduct.comm K A A) (comul (R := K) ((ℛ K a).left i)))) *
          (comul (R := K) ((ℛ K a).right i)) =
        ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).left i)).index,
          ∑ k ∈ (ℛ K ((ℛ K a).right i)).index,
            (antipode K ((ℛ K ((ℛ K a).left i)).right j) * (ℛ K ((ℛ K a).right i)).left k) ⊗ₜ[K]
            (antipode K ((ℛ K ((ℛ K a).left i)).left j) * (ℛ K ((ℛ K a).right i)).right k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (ℛ K ((ℛ K a).left i)).eq, ← (ℛ K ((ℛ K a).right i)).eq]
      simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      exact Finset.sum_comm
    rw [hstep]
    let F₁ : A →ₗ[K] A →ₗ[K] A →ₗ[K] A ⊗[K] A :=
      { toFun := fun x =>
          { toFun := fun y =>
              { toFun := fun z =>
                  (LinearMap.mul' K (A ⊗[K] A))
                    ((antipode K y ⊗ₜ[K] antipode K x) ⊗ₜ[K] comul (R := K) z)
                map_add' := fun z₁ z₂ => by simp [map_add, TensorProduct.tmul_add]
                map_smul' := fun c z => by simp [map_smul, TensorProduct.tmul_smul] }
            map_add' := fun y₁ y₂ => by ext z; simp [map_add, TensorProduct.add_tmul]
            map_smul' := fun c y => by ext z; simp [map_smul, TensorProduct.smul_tmul] }
        map_add' := fun x₁ x₂ => by
          ext y z; simp [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
        map_smul' := fun c x => by
          ext y z; simp [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul] }
    have hF₁ : ∀ x y z : A,
        ∑ k ∈ (ℛ K z).index,
          (antipode K y * (ℛ K z).left k) ⊗ₜ[K] (antipode K x * (ℛ K z).right k) = F₁ x y z := by
      intro x y z
      simp only [F₁, LinearMap.coe_mk, AddHom.coe_mk, ← (ℛ K z).eq, LinearMap.mul'_apply,
        Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    simp_rw [hF₁]
    rw [coassoc_sum F₁ a]
    have hinner : ∀ x y : A,
        ∑ j ∈ (ℛ K y).index, F₁ x ((ℛ K y).left j) ((ℛ K y).right j) =
          (1 : A) ⊗ₜ[K] (antipode K x * y) := by
      intro x y
      let F₂ : A →ₗ[K] A →ₗ[K] A →ₗ[K] A ⊗[K] A :=
        { toFun := fun u =>
            { toFun := fun v =>
                { toFun := fun w => (antipode K u * v) ⊗ₜ[K] (antipode K x * w)
                  map_add' := fun w₁ w₂ => by simp [mul_add, TensorProduct.tmul_add]
                  map_smul' := fun c w => by simp [mul_smul_comm, TensorProduct.tmul_smul] }
              map_add' := fun v₁ v₂ => by ext w; simp [mul_add, TensorProduct.add_tmul]
              map_smul' := fun c v => by ext w; simp [mul_smul_comm, TensorProduct.smul_tmul] }
          map_add' := fun u₁ u₂ => by ext v w; simp [map_add, add_mul, TensorProduct.add_tmul]
          map_smul' := fun c u => by ext v w; simp [map_smul, smul_mul_assoc, TensorProduct.smul_tmul] }
      have h1 : ∑ j ∈ (ℛ K y).index, F₁ x ((ℛ K y).left j) ((ℛ K y).right j) =
          ∑ j ∈ (ℛ K y).index, ∑ k ∈ (ℛ K ((ℛ K y).right j)).index,
            F₂ ((ℛ K y).left j) ((ℛ K ((ℛ K y).right j)).left k)
              ((ℛ K ((ℛ K y).right j)).right k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hF₁]; rfl
      rw [h1, ← coassoc_sum F₂ y]
      have h2 : ∀ j ∈ (ℛ K y).index,
          ∑ k ∈ (ℛ K ((ℛ K y).left j)).index,
            F₂ ((ℛ K ((ℛ K y).left j)).left k) ((ℛ K ((ℛ K y).left j)).right k) ((ℛ K y).right j) =
          (counit (R := K) ((ℛ K y).left j) • (1 : A)) ⊗ₜ[K] (antipode K x * (ℛ K y).right j) := by
        intro j _
        simp only [F₂, LinearMap.coe_mk, AddHom.coe_mk, ← TensorProduct.sum_tmul,
          sum_antipode_mul_eq_smul]
      rw [Finset.sum_congr rfl h2]
      simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← mul_smul_comm,
        ← Finset.mul_sum, sum_counit_smul_right]
    simp_rw [hinner]
    rw [← TensorProduct.tmul_sum, sum_antipode_mul_eq_smul]
    simp [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  have hEq : toConv Fmap = toConv Gmap := by
    calc toConv Fmap = 1 * toConv Fmap := (one_mul _).symm
      _ = (toConv Gmap * toConv δ) * toConv Fmap := by rw [hL]
      _ = toConv Gmap * (toConv δ * toConv Fmap) := mul_assoc _ _ _
      _ = toConv Gmap * 1 := by rw [hR]
      _ = toConv Gmap := mul_one _
  exact WithConv.toConv_injective hEq

lemma comul_antipode (a : A) :
    comul (R := K) (antipode K a) =
      ∑ i ∈ (ℛ K a).index, antipode K ((ℛ K a).right i) ⊗ₜ[K] antipode K ((ℛ K a).left i) := by
  have h := LinearMap.congr_fun (comul_comp_antipode (K := K) (A := A)) a
  simp only [LinearMap.comp_apply, ← (ℛ K a).eq, map_sum, TensorProduct.comm_tmul,
    TensorProduct.map_tmul] at h
  exact h

/-- `rIntOp f b = ∑ f(b₁) • b₂`. -/
noncomputable def rIntOp (f : Module.Dual K A) : A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap ∘ₗ f.rTensor A ∘ₗ comul (R := K)

lemma rIntOp_apply (f : Module.Dual K A) (b : A) :
    rIntOp f b = ∑ i ∈ (ℛ K b).index, f ((ℛ K b).left i) • (ℛ K b).right i := by
  simp [rIntOp, ← (ℛ K b).eq, map_sum]

/-- `lIntOp f b = ∑ f(b₂) • b₁`. -/
noncomputable def lIntOp (f : Module.Dual K A) : A →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap ∘ₗ f.lTensor A ∘ₗ comul (R := K)

lemma lIntOp_apply (f : Module.Dual K A) (b : A) :
    lIntOp f b = ∑ i ∈ (ℛ K b).index, f ((ℛ K b).right i) • (ℛ K b).left i := by
  simp [lIntOp, ← (ℛ K b).eq, map_sum]

lemma rIntOp_add (f g : Module.Dual K A) (b : A) : rIntOp (f + g) b = rIntOp f b + rIntOp g b := by
  simp [rIntOp_apply, add_smul, Finset.sum_add_distrib]

lemma rIntOp_smul (c : K) (f : Module.Dual K A) (b : A) : rIntOp (c • f) b = c • rIntOp f b := by
  simp [rIntOp_apply, mul_smul, Finset.smul_sum]

lemma counit_rIntOp (f : Module.Dual K A) (b : A) : counit (R := K) (rIntOp f b) = f b := by
  rw [rIntOp_apply, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc ∑ i ∈ (ℛ K b).index, f ((ℛ K b).left i) * counit (R := K) ((ℛ K b).right i)
      = f (∑ i ∈ (ℛ K b).index, counit (R := K) ((ℛ K b).right i) • (ℛ K b).left i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp [mul_comm]
    _ = f b := by rw [sum_counit_smul_left]

lemma comul_rIntOp (f : Module.Dual K A) (b : A) :
    comul (R := K) (rIntOp f b) =
      ∑ i ∈ (ℛ K b).index, rIntOp f ((ℛ K b).left i) ⊗ₜ[K] (ℛ K b).right i := by
  rw [rIntOp_apply, map_sum]
  simp only [map_smul]
  have h1 : ∑ i ∈ (ℛ K b).index, f ((ℛ K b).left i) • comul (R := K) ((ℛ K b).right i) =
      ∑ i ∈ (ℛ K b).index, ∑ j ∈ (ℛ K ((ℛ K b).right i)).index,
        f ((ℛ K b).left i) •
          ((ℛ K ((ℛ K b).right i)).left j ⊗ₜ[K] (ℛ K ((ℛ K b).right i)).right j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ K ((ℛ K b).right i)).eq, Finset.smul_sum]
  rw [h1]
  let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A ⊗[K] A :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => f x • (y ⊗ₜ[K] z)
              map_add' := fun z₁ z₂ => by simp [TensorProduct.tmul_add]
              map_smul' := fun c z => by
                rw [TensorProduct.tmul_smul, smul_comm]; rfl }
          map_add' := fun y₁ y₂ => by ext z; simp [TensorProduct.add_tmul]
          map_smul' := fun c y => by
            ext z; change f x • ((c • y) ⊗ₜ[K] z) = c • (f x • (y ⊗ₜ[K] z))
            rw [← TensorProduct.smul_tmul', smul_comm] }
      map_add' := fun x₁ x₂ => by ext y z; simp [add_smul]
      map_smul' := fun c x => by ext y z; simp [mul_smul] }
  change ∑ i ∈ (ℛ K b).index, ∑ j ∈ (ℛ K ((ℛ K b).right i)).index,
      F ((ℛ K b).left i) ((ℛ K ((ℛ K b).right i)).left j) ((ℛ K ((ℛ K b).right i)).right j) = _
  rw [← coassoc_sum F b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rIntOp_apply, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [F, TensorProduct.smul_tmul']

/-- The `K`-subspace of right integrals in `A*`: `∑ f(b₁) • b₂ = f(b) • 1`. -/
def RIntDual (K A : Type) [Field K] [Ring A] [HopfAlgebra K A] : Submodule K (Module.Dual K A) where
  carrier := {f | ∀ b : A, rIntOp f b = f b • (1 : A)}
  add_mem' hf hg b := by simp [rIntOp_add, hf b, hg b, add_smul]
  zero_mem' b := by simp [rIntOp_apply]
  smul_mem' c f hf b := by simp [rIntOp_smul, hf b, smul_smul]

/-- Left `A`-action on `A*`: `(actL a f)(b) = f(S a * b)`. -/
def actL (a : A) (f : Module.Dual K A) : Module.Dual K A where
  toFun b := f (antipode K a * b)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [mul_smul_comm]

@[simp] lemma actL_apply (a : A) (f : Module.Dual K A) (b : A) :
    actL a f b = f (antipode K a * b) := rfl

lemma actL_one (f : Module.Dual K A) : actL (1 : A) f = f := by
  ext b; simp

lemma actL_mul (a₁ a₂ : A) (f : Module.Dual K A) :
    actL (a₁ * a₂) f = actL a₁ (actL a₂ f) := by
  ext b; simp [antipode_mul_antidistrib, mul_assoc]

/-- Bilinear `actL` as a `K`-linear map `A →ₗ[K] A* →ₗ[K] A*`. -/
def actLLin : A →ₗ[K] Module.Dual K A →ₗ[K] Module.Dual K A where
  toFun a :=
    { toFun := actL a
      map_add' := fun f g => by ext b; simp
      map_smul' := fun c f => by ext b; simp }
  map_add' a₁ a₂ := by ext f b; simp [add_mul]
  map_smul' c a := by ext f b; simp [smul_mul_assoc]

@[simp] lemma actLLin_apply (a : A) (f : Module.Dual K A) : actLLin a f = actL a f := rfl

/-- Key Hopf module compatibility identity in evaluation form:
`rIntOp (actL a f) b = ∑ a₁ * rIntOp f (S a₂ * b)`. -/
lemma rIntOp_actL (a : A) (f : Module.Dual K A) (b : A) :
    rIntOp (actL a f) b =
      ∑ i ∈ (ℛ K a).index, (ℛ K a).left i * rIntOp f (antipode K ((ℛ K a).right i) * b) := by
  have hterm : ∀ x : A,
      rIntOp f (antipode K x * b) =
        ∑ j ∈ (ℛ K x).index, ∑ k ∈ (ℛ K b).index,
          f (antipode K ((ℛ K x).right j) * (ℛ K b).left k) •
            (antipode K ((ℛ K x).left j) * (ℛ K b).right k) := by
    intro x
    rw [rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul,
      comul_antipode, ← (ℛ K b).eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      map_sum, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
    exact Finset.sum_comm
  simp_rw [hterm, Finset.mul_sum, mul_smul_comm, ← mul_assoc]
  let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A :=
    { toFun := fun u =>
        { toFun := fun v =>
            { toFun := fun w =>
                ∑ k ∈ (ℛ K b).index,
                  f (antipode K w * (ℛ K b).left k) • (u * antipode K v * (ℛ K b).right k)
              map_add' := fun w₁ w₂ => by
                simp only [map_add, add_mul, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c w => by
                simp only [map_smul, smul_mul_assoc, Finset.smul_sum, smul_eq_mul, mul_smul,
                  RingHom.id_apply] }
          map_add' := fun v₁ v₂ => by
            ext w; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
              mul_add, add_mul, smul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            ext w
            change ∑ k ∈ (ℛ K b).index,
                f (antipode K w * (ℛ K b).left k) • (u * antipode K (c • v) * (ℛ K b).right k) =
              c • ∑ k ∈ (ℛ K b).index,
                f (antipode K w * (ℛ K b).left k) • (u * antipode K v * (ℛ K b).right k)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, mul_smul_comm, smul_mul_assoc, smul_comm] }
      map_add' := fun u₁ u₂ => by
        ext v w; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_mul,
          smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext v w
        change ∑ k ∈ (ℛ K b).index,
            f (antipode K w * (ℛ K b).left k) • ((c • u) * antipode K v * (ℛ K b).right k) =
          c • ∑ k ∈ (ℛ K b).index,
            f (antipode K w * (ℛ K b).left k) • (u * antipode K v * (ℛ K b).right k)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_assoc, smul_mul_assoc, smul_comm] }
  change _ = ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).right i)).index,
      F ((ℛ K a).left i) ((ℛ K ((ℛ K a).right i)).left j) ((ℛ K ((ℛ K a).right i)).right j)
  rw [← coassoc_sum F a]
  have hcollapse : ∀ i ∈ (ℛ K a).index,
      ∑ j ∈ (ℛ K ((ℛ K a).left i)).index,
        F ((ℛ K ((ℛ K a).left i)).left j) ((ℛ K ((ℛ K a).left i)).right j) ((ℛ K a).right i) =
      ∑ k ∈ (ℛ K b).index,
        (counit (R := K) ((ℛ K a).left i) *
          f (antipode K ((ℛ K a).right i) * (ℛ K b).left k)) • (ℛ K b).right k := by
    intro i _
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul, sum_mul_antipode_eq_smul, smul_mul_assoc, one_mul,
      smul_comm, mul_smul]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_comm, rIntOp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [actL_apply]
  calc f (antipode K a * (ℛ K b).left k)
      = f (antipode K (∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).left i) • (ℛ K a).right i) *
          (ℛ K b).left k) := by rw [sum_counit_smul_right]
    _ = ∑ i ∈ (ℛ K a).index,
          counit (R := K) ((ℛ K a).left i) * f (antipode K ((ℛ K a).right i) * (ℛ K b).left k) := by
        simp [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]

end HopfBasics

/-! ## Section 2: Fundamental Theorem of Hopf Modules on `A*` & Larson–Sweedler -/

section LarsonSweedler

variable {K A : Type} [Field K] [Ring A] [HopfAlgebra K A] [FiniteDimensional K A]

/-- Dual basis expansion of `b ∈ A` via `Module.finBasis K A`. -/
lemma sum_dualBasis_smul (b : A) :
    let B := Module.finBasis K A
    ∑ i, B.dualBasis i b • B i = b := by
  intro B
  have h : ∀ i, B.dualBasis i b = B.repr b i := fun i => by
    conv_lhs => rw [← B.sum_repr b]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [Module.Basis.dualBasis_apply_self]
    · intro j _ hj; simp [Module.Basis.dualBasis_apply_self, hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [h]
  exact B.sum_repr b

/-- Dual basis expansion of `f ∈ A*` via `Module.finBasis K A`. -/
lemma sum_apply_smul_dualBasis (f : Module.Dual K A) :
    let B := Module.finBasis K A
    ∑ i, f (B i) • B.dualBasis i = f := by
  intro B
  ext b
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc ∑ i, f (B i) * B.dualBasis i b
      = f (∑ i, B.dualBasis i b • B i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    _ = f b := by rw [sum_dualBasis_smul]

/-- Evaluation map `(A ⊗ A*) → (A →ₗ A)` sending `x ⊗ f` to `b ↦ f(b) • x`. -/
noncomputable def evalDual : (A ⊗[K] Module.Dual K A) →ₗ[K] (A →ₗ[K] A) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun f =>
            { toFun := fun b => f b • x
              map_add' := fun b₁ b₂ => by simp [add_smul]
              map_smul' := fun c b => by simp [mul_smul] }
          map_add' := fun f g => by ext b; simp [add_smul]
          map_smul' := fun c f => by ext b; simp [mul_smul] }
      map_add' := fun x y => by ext f b; exact smul_add (f b) x y
      map_smul' := fun c x => by ext f b; exact smul_comm (f b) c x }

@[simp] lemma evalDual_tmul (x : A) (f : Module.Dual K A) (b : A) :
    evalDual (x ⊗ₜ[K] f) b = f b • x := rfl

lemma evalDual_add (t₁ t₂ : A ⊗[K] Module.Dual K A) (b : A) :
    evalDual (t₁ + t₂) b = evalDual t₁ b + evalDual t₂ b := by
  simp [map_add]

/-- Left `A`-coaction on `A*`: `coact f = ∑ i, rIntOp f (B i) ⊗ B.dualBasis i`. -/
noncomputable def coact : Module.Dual K A →ₗ[K] A ⊗[K] Module.Dual K A where
  toFun f :=
    let B := Module.finBasis K A
    ∑ i, rIntOp f (B i) ⊗ₜ[K] B.dualBasis i
  map_add' f g := by
    simp only [rIntOp_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [rIntOp_smul, TensorProduct.smul_tmul', RingHom.id_apply, Finset.smul_sum]

lemma evalDual_coact (f : Module.Dual K A) (b : A) :
    evalDual (coact f) b = rIntOp f b := by
  let B := Module.finBasis K A
  change evalDual (∑ i, rIntOp f (B i) ⊗ₜ[K] B.dualBasis i) b = rIntOp f b
  rw [map_sum]
  simp only [LinearMap.sum_apply, evalDual_tmul]
  calc ∑ i, (B.dualBasis i b) • rIntOp f (B i)
      = rIntOp f (∑ i, (B.dualBasis i b) • B i) := by rw [map_sum]; simp [map_smul]
    _ = rIntOp f b := by rw [sum_dualBasis_smul]

lemma eq_sum_evalDual (t : A ⊗[K] Module.Dual K A) :
    let B := Module.finBasis K A
    t = ∑ i, evalDual t (B i) ⊗ₜ[K] B.dualBasis i := by
  intro B
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [evalDual_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]
  | tmul x f =>
    simp only [evalDual_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    exact (sum_apply_smul_dualBasis f).symm

lemma evalDual_injective : Function.Injective (evalDual (K := K) (A := A)) := by
  intro t₁ t₂ h
  rw [eq_sum_evalDual t₁, eq_sum_evalDual t₂, h]

/-- Evaluation of `A ⊗ (A ⊗ A*)` at `b ∈ A` landing in `A ⊗ A`. -/
noncomputable def evalDual2 (t : A ⊗[K] (A ⊗[K] Module.Dual K A)) (b : A) : A ⊗[K] A :=
  ((TensorProduct.rid K (A ⊗[K] A)).toLinearMap ∘ₗ
    (Module.Dual.eval K A b).lTensor (A ⊗[K] A) ∘ₗ
    (TensorProduct.assoc K A A (Module.Dual K A)).symm.toLinearMap) t

lemma evalDual2_tmul (x y : A) (f : Module.Dual K A) (b : A) :
    evalDual2 (x ⊗ₜ[K] (y ⊗ₜ[K] f)) b = f b • (x ⊗ₜ[K] y) := by
  simp [evalDual2, TensorProduct.smul_tmul']

lemma evalDual2_sum {ι : Type*} (s : Finset ι)
    (g : ι → A ⊗[K] (A ⊗[K] Module.Dual K A)) (b : A) :
    evalDual2 (∑ i ∈ s, g i) b = ∑ i ∈ s, evalDual2 (g i) b := by
  simp [evalDual2, map_sum]

lemma evalDual2_injective {t₁ t₂ : A ⊗[K] (A ⊗[K] Module.Dual K A)}
    (h : ∀ b, evalDual2 t₁ b = evalDual2 t₂ b) : t₁ = t₂ := by
  let B := Module.finBasis K A
  have recon : ∀ t : A ⊗[K] (A ⊗[K] Module.Dual K A),
      t = ∑ i, (TensorProduct.assoc K A A (Module.Dual K A)) (evalDual2 t (B i) ⊗ₜ[K] B.dualBasis i) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [evalDual2]
    | add u v hu hv =>
      simp only [evalDual2, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hu hv ⊢
      rw [← hu, ← hv]
    | tmul x w =>
      induction w using TensorProduct.induction_on with
      | zero => simp [evalDual2]
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [TensorProduct.tmul_add, evalDual2, map_add, TensorProduct.add_tmul,
          Finset.sum_add_distrib] at hw₁ hw₂ ⊢
        rw [← hw₁, ← hw₂]
      | tmul y f =>
        simp only [evalDual2_tmul, TensorProduct.smul_tmul, map_smul, TensorProduct.assoc_tmul,
          ← TensorProduct.tmul_sum]
        congr 1; congr 1
        exact (sum_apply_smul_dualBasis f).symm
  rw [recon t₁, recon t₂]
  refine Finset.sum_congr rfl fun i _ => by rw [h]

/-- Coassociativity of `coact`. -/
lemma coassoc_coact (f : Module.Dual K A) :
    (TensorProduct.assoc K A A (Module.Dual K A)) ((comul (R := K)).rTensor _ (coact f)) =
      (coact (K := K) (A := A)).lTensor A (coact f) := by
  apply evalDual2_injective
  intro b
  let B := Module.finBasis K A
  -- Compute LHS
  have hL : evalDual2 ((TensorProduct.assoc K A A (Module.Dual K A))
      ((comul (R := K)).rTensor _ (coact f))) b = comul (R := K) (rIntOp f b) := by
    change evalDual2 ((TensorProduct.assoc K A A (Module.Dual K A))
      ((comul (R := K)).rTensor _ (∑ i, rIntOp f (B i) ⊗ₜ[K] B.dualBasis i))) b = _
    simp only [map_sum, LinearMap.rTensor_tmul, evalDual2, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul,
      Module.Dual.eval_apply, TensorProduct.rid_tmul]
    calc ∑ i, (B.dualBasis i b) • comul (R := K) (rIntOp f (B i))
        = comul (R := K) (rIntOp f (∑ i, (B.dualBasis i b) • B i)) := by
            rw [map_sum, map_sum]; simp [map_smul]
      _ = comul (R := K) (rIntOp f b) := by rw [sum_dualBasis_smul]
  -- Compute RHS
  have hR : evalDual2 ((coact (K := K) (A := A)).lTensor A (coact f)) b =
      comul (R := K) (rIntOp f b) := by
    change evalDual2 ((coact (K := K) (A := A)).lTensor A
      (∑ i, rIntOp f (B i) ⊗ₜ[K] B.dualBasis i)) b = _
    rw [map_sum, evalDual2_sum]
    simp only [LinearMap.lTensor_tmul]
    have hinner : ∀ i, evalDual2 (rIntOp f (B i) ⊗ₜ[K] coact (B.dualBasis i)) b =
        rIntOp f (B i) ⊗ₜ[K] rIntOp (B.dualBasis i) b := by
      intro i
      change evalDual2 (rIntOp f (B i) ⊗ₜ[K] ∑ j, rIntOp (B.dualBasis i) (B j) ⊗ₜ[K] B.dualBasis j) b = _
      rw [TensorProduct.tmul_sum, evalDual2_sum]
      simp only [evalDual2_tmul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
      congr 1
      calc ∑ j, (B.dualBasis j b) • rIntOp (B.dualBasis i) (B j)
          = rIntOp (B.dualBasis i) (∑ j, (B.dualBasis j b) • B j) := by rw [map_sum]; simp [map_smul]
        _ = rIntOp (B.dualBasis i) b := by rw [sum_dualBasis_smul]
    have hinner' : ∀ i, evalDual2 (rIntOp f (B i) ⊗ₜ[K] coact (B.dualBasis i)) b =
        ∑ k ∈ (ℛ K b).index,
          rIntOp f (B i) ⊗ₜ[K] (B.dualBasis i ((ℛ K b).left k) • (ℛ K b).right k) := by
      intro i
      rw [hinner i, rIntOp_apply (B.dualBasis i) b, TensorProduct.tmul_sum]
    simp_rw [hinner']
    rw [Finset.sum_comm, comul_rIntOp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    calc ∑ i, (B.dualBasis i ((ℛ K b).left k)) • rIntOp f (B i)
        = rIntOp f (∑ i, (B.dualBasis i ((ℛ K b).left k)) • B i) := by rw [map_sum]; simp [map_smul]
      _ = rIntOp f ((ℛ K b).left k) := by rw [sum_dualBasis_smul]
  rw [hL, hR]

/-- Hopf module compatibility of `coact` with `actL`. -/
noncomputable def mulAct : (A ⊗[K] A) →ₗ[K] (A ⊗[K] Module.Dual K A) →ₗ[K] (A ⊗[K] Module.Dual K A) :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun a₂ =>
            TensorProduct.map (LinearMap.mulLeft K a₁) (actLLin a₂)
          map_add' := fun x y => by ext u g; simp [TensorProduct.tmul_add]
          map_smul' := fun c x => by ext u g; simp [TensorProduct.tmul_smul] }
      map_add' := fun x y => by ext a₂ u g; simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun c x => by ext a₂ u g; simp [smul_mul_assoc, TensorProduct.smul_tmul'] }

@[simp] lemma mulAct_tmul (a₁ a₂ x : A) (g : Module.Dual K A) :
    mulAct (a₁ ⊗ₜ[K] a₂) (x ⊗ₜ[K] g) = (a₁ * x) ⊗ₜ[K] actL a₂ g := rfl

lemma coact_actL (a : A) (f : Module.Dual K A) :
    coact (actL a f) = mulAct (comul (R := K) a) (coact f) := by
  apply evalDual_injective
  ext b
  rw [evalDual_coact, rIntOp_actL]
  rw [← (ℛ K a).eq, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ t : A ⊗[K] Module.Dual K A,
      evalDual (mulAct ((ℛ K a).left i ⊗ₜ[K] (ℛ K a).right i) t) b =
        (ℛ K a).left i * evalDual t (antipode K ((ℛ K a).right i) * b) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [map_add, evalDual_add, mul_add, hu, hv]
    | tmul x g => simp [mul_smul_comm]
  rw [h1, evalDual_coact]

/-- The projection `P : A* →ₗ A*` onto right integrals: `P(f) = ∑ S(f_{-1}) • f_0`. -/
noncomputable def projInt : Module.Dual K A →ₗ[K] Module.Dual K A :=
  TensorProduct.lift (actLLin.comp (antipode K)) ∘ₗ coact

lemma projInt_tmul_sum (f : Module.Dual K A) :
    projInt f = TensorProduct.lift (actLLin.comp (antipode K)) (coact f) := rfl

/-- `coact (projInt f) = 1 ⊗ projInt f`, i.e., `projInt f ∈ RIntDual K A`. -/
lemma projInt_mem_RIntDual (f : Module.Dual K A) : projInt f ∈ RIntDual K A := by
  -- Show `coact (projInt f) = 1 ⊗ₜ projInt f`!
  have hco : coact (projInt f) = (1 : A) ⊗ₜ[K] projInt f := by
    let Gmap : A →ₗ[K] Module.Dual K A →ₗ[K] A ⊗[K] Module.Dual K A :=
      { toFun := fun x =>
          { toFun := fun g => mulAct (comul (R := K) (antipode K x)) (coact g)
            map_add' := fun g₁ g₂ => by simp [map_add]
            map_smul' := fun c g => by simp [map_smul] }
        map_add' := fun x₁ x₂ => by ext g; simp [map_add]
        map_smul' := fun c x => by ext g; simp [map_smul] }
    have hL : ∀ t : A ⊗[K] Module.Dual K A,
        coact (TensorProduct.lift (actLLin.comp (antipode K)) t) = TensorProduct.lift Gmap t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [map_add, hu, hv]
      | tmul x g => exact coact_actL (antipode K x) g
    let M : A ⊗[K] (A ⊗[K] Module.Dual K A) →ₗ[K] A ⊗[K] Module.Dual K A :=
      TensorProduct.lift
        { toFun := fun x => mulAct (comul (R := K) (antipode K x))
          map_add' := fun x₁ x₂ => by simp [map_add]
          map_smul' := fun c x => by simp [map_smul] }
    have h1 : coact (projInt f) = M ((coact (K := K) (A := A)).lTensor A (coact f)) := by
      rw [projInt_tmul_sum, hL]
      generalize coact f = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [map_add, hu, hv]
      | tmul x g => simp [M, Gmap]
    rw [h1, ← coassoc_coact f]
    have h2 : ∀ t : A ⊗[K] Module.Dual K A,
        M ((TensorProduct.assoc K A A (Module.Dual K A)) ((comul (R := K)).rTensor _ t)) =
          (1 : A) ⊗ₜ[K] TensorProduct.lift (actLLin.comp (antipode K)) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [map_add, hu, hv, TensorProduct.tmul_add]
      | tmul x g =>
        simp only [LinearMap.rTensor_tmul, ← (ℛ K x).eq, TensorProduct.sum_tmul, map_sum,
          TensorProduct.assoc_tmul]
        have hM : ∀ u v : A,
            M (u ⊗ₜ[K] (v ⊗ₜ[K] g)) =
              ∑ j ∈ (ℛ K u).index,
                (antipode K ((ℛ K u).right j) * v) ⊗ₜ[K]
                  actL (antipode K ((ℛ K u).left j)) g := by
          intro u v
          simp only [M, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            comul_antipode, map_sum, LinearMap.sum_apply, mulAct_tmul]
        simp_rw [hM]
        let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A ⊗[K] Module.Dual K A :=
          { toFun := fun u =>
              { toFun := fun v =>
                  { toFun := fun w => (antipode K v * w) ⊗ₜ[K] actL (antipode K u) g
                    map_add' := fun w₁ w₂ => by simp [mul_add, TensorProduct.add_tmul]
                    map_smul' := fun c w => by
                      change (antipode K v * (c • w)) ⊗ₜ[K] actL (antipode K u) g =
                        c • ((antipode K v * w) ⊗ₜ[K] actL (antipode K u) g)
                      rw [mul_smul_comm, ← TensorProduct.smul_tmul'] }
                map_add' := fun v₁ v₂ => by
                  ext w
                  change (antipode K (v₁ + v₂) * w) ⊗ₜ[K] actL (antipode K u) g =
                    (antipode K v₁ * w) ⊗ₜ[K] actL (antipode K u) g +
                      (antipode K v₂ * w) ⊗ₜ[K] actL (antipode K u) g
                  simp [map_add, add_mul, TensorProduct.add_tmul]
                map_smul' := fun c v => by
                  ext w
                  change (antipode K (c • v) * w) ⊗ₜ[K] actL (antipode K u) g =
                    c • ((antipode K v * w) ⊗ₜ[K] actL (antipode K u) g)
                  rw [map_smul, smul_mul_assoc, ← TensorProduct.smul_tmul'] }
            map_add' := fun u₁ u₂ => by
              ext v w
              change (antipode K v * w) ⊗ₜ[K] actL (antipode K (u₁ + u₂)) g =
                (antipode K v * w) ⊗ₜ[K] actL (antipode K u₁) g +
                  (antipode K v * w) ⊗ₜ[K] actL (antipode K u₂) g
              rw [map_add, ← actLLin_apply, map_add, LinearMap.add_apply, actLLin_apply,
                actLLin_apply, TensorProduct.tmul_add]
            map_smul' := fun c u => by
              ext v w
              change (antipode K v * w) ⊗ₜ[K] actL (antipode K (c • u)) g =
                c • ((antipode K v * w) ⊗ₜ[K] actL (antipode K u) g)
              rw [map_smul, ← actLLin_apply, map_smul, LinearMap.smul_apply, actLLin_apply,
                TensorProduct.tmul_smul] }
        have hF : ∀ u v w : A, F u v w = (antipode K v * w) ⊗ₜ[K] actL (antipode K u) g :=
          fun _ _ _ => rfl
        change ∑ i ∈ (ℛ K x).index, ∑ j ∈ (ℛ K ((ℛ K x).left i)).index,
            F ((ℛ K ((ℛ K x).left i)).left j) ((ℛ K ((ℛ K x).left i)).right j)
              ((ℛ K x).right i) = _
        rw [coassoc_sum F x]
        have hc : ∀ i ∈ (ℛ K x).index,
            ∑ j ∈ (ℛ K ((ℛ K x).right i)).index,
              F ((ℛ K x).left i) ((ℛ K ((ℛ K x).right i)).left j)
                ((ℛ K ((ℛ K x).right i)).right j) =
            (1 : A) ⊗ₜ[K] (counit (R := K) ((ℛ K x).right i) • actL (antipode K ((ℛ K x).left i)) g) := by
          intro i _
          simp_rw [hF]
          rw [← TensorProduct.sum_tmul, sum_antipode_mul_eq_smul, TensorProduct.smul_tmul]
        rw [Finset.sum_congr rfl hc, ← TensorProduct.tmul_sum]
        congr 1
        simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, actLLin_apply]
        calc ∑ i ∈ (ℛ K x).index,
              counit (R := K) ((ℛ K x).right i) • actL (antipode K ((ℛ K x).left i)) g
            = actLLin (antipode K (∑ i ∈ (ℛ K x).index,
                counit (R := K) ((ℛ K x).right i) • (ℛ K x).left i)) g := by
                simp [map_sum, map_smul]
          _ = actL (antipode K x) g := by rw [sum_counit_smul_left]; rfl
    exact h2 (coact f)
  intro b
  rw [← evalDual_coact, hco, evalDual_tmul]

lemma coact_of_mem_RIntDual {f : Module.Dual K A} (hf : f ∈ RIntDual K A) :
    coact f = (1 : A) ⊗ₜ[K] f := by
  apply evalDual_injective
  ext b
  rw [evalDual_coact, evalDual_tmul]
  exact hf b

/-- `projInt` as a linear map into `RIntDual K A`. -/
noncomputable def projIntSub : Module.Dual K A →ₗ[K] RIntDual K A :=
  LinearMap.codRestrict (RIntDual K A) projInt projInt_mem_RIntDual

lemma projInt_actL_of_mem (a : A) {f : Module.Dual K A} (hf : f ∈ RIntDual K A) :
    projInt (actL a f) = counit (R := K) a • f := by
  rw [projInt_tmul_sum, coact_actL, coact_of_mem_RIntDual hf]
  rw [← (ℛ K a).eq, map_sum, LinearMap.sum_apply, map_sum]
  have h1 : ∀ i ∈ (ℛ K a).index,
      TensorProduct.lift (actLLin.comp (antipode K))
        (mulAct ((ℛ K a).left i ⊗ₜ[K] (ℛ K a).right i) ((1 : A) ⊗ₜ[K] f)) =
      actLLin (antipode K ((ℛ K a).left i) * (ℛ K a).right i) f := by
    intro i _
    simp [mul_one, actL_mul]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ i ∈ (ℛ K a).index, actLLin (antipode K ((ℛ K a).left i) * (ℛ K a).right i) f =
      actLLin (∑ i ∈ (ℛ K a).index, antipode K ((ℛ K a).left i) * (ℛ K a).right i) f := by
    simp [map_sum]
  rw [h2, sum_antipode_mul_eq_smul, map_smul, LinearMap.smul_apply, actLLin_apply, actL_one]

/-- Fundamental Theorem of Hopf Modules for `A*`: `A ⊗ RIntDual K A ≃ₗ[K] A*`. -/
noncomputable def hopfModEquiv : A ⊗[K] RIntDual K A ≃ₗ[K] Module.Dual K A :=
  LinearEquiv.ofLinear
    (TensorProduct.lift
      { toFun := fun a => (actLLin a).comp (RIntDual K A).subtype
        map_add' := fun a₁ a₂ => by ext f b; simp [add_mul]
        map_smul' := fun c a => by ext f b; simp [smul_mul_assoc] })
    ((projIntSub (K := K) (A := A)).lTensor A ∘ₗ coact)
    (by
      apply LinearMap.ext
      intro f
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      let N : A ⊗[K] (A ⊗[K] Module.Dual K A) →ₗ[K] Module.Dual K A :=
        TensorProduct.lift
          { toFun := fun x =>
              TensorProduct.lift
                { toFun := fun y => actLLin (x * antipode K y)
                  map_add' := fun y₁ y₂ => by simp [map_add, mul_add]
                  map_smul' := fun c y => by simp [map_smul, mul_smul_comm] }
            map_add' := fun x₁ x₂ => by ext y g; simp [add_mul]
            map_smul' := fun c x => by ext y g; simp [smul_mul_assoc] }
      have h1 : ∀ t : A ⊗[K] Module.Dual K A,
          TensorProduct.lift
            { toFun := fun a => (actLLin a).comp (RIntDual K A).subtype
              map_add' := fun a₁ a₂ => by ext f b; simp [add_mul]
              map_smul' := fun c a => by ext f b; simp [smul_mul_assoc] }
            ((projIntSub (K := K) (A := A)).lTensor A t) =
          N ((coact (K := K) (A := A)).lTensor A t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [map_add, hu, hv]
        | tmul x g =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.lift.tmul, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype, projIntSub,
            LinearMap.codRestrict_apply, projInt_tmul_sum]
          generalize coact g = w
          induction w using TensorProduct.induction_on with
          | zero => simp [N, TensorProduct.tmul_zero, ← actLLin_apply]
          | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, map_add, hw₁, hw₂]
          | tmul y h => simp [N, actL_mul]
      rw [h1, ← coassoc_coact f]
      have h2 : ∀ t : A ⊗[K] Module.Dual K A,
          N ((TensorProduct.assoc K A A (Module.Dual K A)) ((comul (R := K)).rTensor _ t)) =
            (TensorProduct.lid K (Module.Dual K A)) ((counit (R := K)).rTensor _ t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [map_add, hu, hv]
        | tmul x g =>
          simp only [LinearMap.rTensor_tmul, ← (ℛ K x).eq, TensorProduct.sum_tmul, map_sum,
            TensorProduct.assoc_tmul]
          have hN : ∑ i ∈ (ℛ K x).index, N ((ℛ K x).left i ⊗ₜ[K] ((ℛ K x).right i ⊗ₜ[K] g)) =
              actLLin (∑ i ∈ (ℛ K x).index, (ℛ K x).left i * antipode K ((ℛ K x).right i)) g := by
            simp [N, map_sum]
          rw [hN, sum_mul_antipode_eq_smul, map_smul, LinearMap.smul_apply, actLLin_apply,
            actL_one]
          simp [TensorProduct.lid_tmul]
      rw [h2]
      ext b
      let B := Module.finBasis K A
      change ((TensorProduct.lid K (Module.Dual K A))
        ((counit (R := K)).rTensor _ (∑ i, rIntOp f (B i) ⊗ₜ[K] B.dualBasis i))) b = f b
      simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, counit_rIntOp,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      calc ∑ i, f (B i) * B.dualBasis i b
          = f (∑ i, B.dualBasis i b • B i) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
        _ = f b := by rw [sum_dualBasis_smul])
    (by
      apply TensorProduct.ext'
      intro a ⟨f, hf⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype, actLLin_apply, coact_actL,
        coact_of_mem_RIntDual hf]
      rw [← (ℛ K a).eq, map_sum, LinearMap.sum_apply, map_sum]
      have h1 : ∀ i ∈ (ℛ K a).index,
          (projIntSub (K := K) (A := A)).lTensor A
            (mulAct ((ℛ K a).left i ⊗ₜ[K] (ℛ K a).right i) ((1 : A) ⊗ₜ[K] f)) =
          (counit (R := K) ((ℛ K a).right i) • (ℛ K a).left i) ⊗ₜ[K] (⟨f, hf⟩ : RIntDual K A) := by
        intro i _
        simp only [mulAct_tmul, mul_one, LinearMap.lTensor_tmul]
        have hsub : projIntSub (actL ((ℛ K a).right i) f) =
            counit (R := K) ((ℛ K a).right i) • (⟨f, hf⟩ : RIntDual K A) := by
          ext b
          simp [projIntSub, projInt_actL_of_mem _ hf]
        rw [hsub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [Finset.sum_congr rfl h1, ← TensorProduct.sum_tmul, sum_counit_smul_left])

/-- Larson–Sweedler: `finrank K (RIntDual K A) = 1`. -/
lemma finrank_RIntDual [Nontrivial A] : Module.finrank K (RIntDual K A) = 1 := by
  have : FiniteDimensional K (RIntDual K A) := inferInstance
  have : Module.Free K (RIntDual K A) := Module.Free.of_divisionRing K (RIntDual K A)
  have h1 : Module.finrank K (A ⊗[K] RIntDual K A) = Module.finrank K (Module.Dual K A) :=
    (hopfModEquiv (K := K) (A := A)).finrank_eq
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq] at h1
  have hpos : 0 < Module.finrank K A := Module.finrank_pos
  nlinarith

/-- Existence of a nonzero right integral `λ ∈ A*`. -/
lemma exists_nonzero_rIntDual [Nontrivial A] :
    ∃ lam : Module.Dual K A, lam ∈ RIntDual K A ∧ lam ≠ 0 := by
  have hpos : 0 < Module.finrank K (RIntDual K A) := by rw [finrank_RIntDual]; omega
  have : Nontrivial (RIntDual K A) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨lam, hlam⟩, hne⟩ := exists_ne (0 : RIntDual K A)
  refine ⟨lam, hlam, fun h => hne (Subtype.ext h)⟩

/-- Every right integral in `A*` is a scalar multiple of any nonzero right integral `lam`. -/
lemma mem_RIntDual_eq_smul [Nontrivial A] {lam : Module.Dual K A}
    (hlam : lam ∈ RIntDual K A) (hne : lam ≠ 0) {mu : Module.Dual K A}
    (hmu : mu ∈ RIntDual K A) : ∃ c : K, mu = c • lam := by
  have hle : Submodule.span K ({lam} : Set (Module.Dual K A)) ≤ RIntDual K A := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hlam
  have heq : Submodule.span K ({lam} : Set (Module.Dual K A)) = RIntDual K A :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hne, finrank_RIntDual])
  have hmem : mu ∈ Submodule.span K ({lam} : Set (Module.Dual K A)) := heq ▸ hmu
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc.symm⟩

/-- For any nonzero right integral `lam`, `a ↦ actL a lam` is bijective (`A ≃ₗ[K] A*`). -/
lemma actL_rInt_bijective [Nontrivial A] {lam : Module.Dual K A}
    (hlam : lam ∈ RIntDual K A) (hne : lam ≠ 0) :
    Function.Bijective (fun a : A => actL a lam) := by
  let ψ : A →ₗ[K] Module.Dual K A := actLLin.flip lam
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : (hopfModEquiv (K := K) (A := A)) (a ⊗ₜ[K] ⟨lam, hlam⟩) = 0 := ha
    have ht0 : (a ⊗ₜ[K] (⟨lam, hlam⟩ : RIntDual K A)) = 0 :=
      (hopfModEquiv (K := K) (A := A)).injective (by simpa using h0)
    have hex : ∃ b : A, lam b ≠ 0 := by
      by_contra h; push_neg at h; apply hne; ext b; exact h b
    obtain ⟨b, hb⟩ := hex
    let ev : RIntDual K A →ₗ[K] K := (Module.Dual.eval K A b).comp (RIntDual K A).subtype
    have hsm : lam b • a = 0 := by
      have := congrArg ((TensorProduct.rid K A).toLinearMap ∘ₗ ev.lTensor A) ht0
      simpa [ev] using this
    exact (smul_eq_zero.mp hsm).resolve_left hb
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hψ_inj, Subspace.dual_finrank_eq]
  exact ⟨hψ_inj, hψ_surj⟩

/-- Bijectivity of the antipode `S : A → A` for any finite-dimensional Hopf algebra. -/
lemma antipode_bijective [Nontrivial A] : Function.Bijective (antipode K (A := A)) := by
  obtain ⟨lam, hlam, hne⟩ := exists_nonzero_rIntDual (K := K) (A := A)
  have hbij := actL_rInt_bijective hlam hne
  have hinj : Function.Injective (antipode K (A := A)) := by
    intro a₁ a₂ h
    apply hbij.injective
    ext b
    simp [actL_apply, h]
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Bijectivity of the Frobenius map `Φ a b = lam (a * b)`. -/
noncomputable def frobEquiv [Nontrivial A] {lam : Module.Dual K A}
    (hlam : lam ∈ RIntDual K A) (hne : lam ≠ 0) : A ≃ₗ[K] Module.Dual K A :=
  let φ : A →ₗ[K] Module.Dual K A :=
    { toFun := fun a =>
        { toFun := fun b => lam (a * b)
          map_add' := fun b₁ b₂ => by simp [mul_add]
          map_smul' := fun c b => by simp [mul_smul_comm] }
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun c a => by ext b; simp [smul_mul_assoc] }
  LinearEquiv.ofBijective φ <| by
    have hbij := actL_rInt_bijective hlam hne
    have hS := antipode_bijective (K := K) (A := A)
    have hcomp : (fun a : A => actL a lam) = φ ∘ antipode K := by ext a b; rfl
    rw [hcomp] at hbij
    constructor
    · intro a₁ a₂ h
      obtain ⟨u₁, rfl⟩ := hS.surjective a₁
      obtain ⟨u₂, rfl⟩ := hS.surjective a₂
      exact congrArg (antipode K) (hbij.injective h)
    · intro f
      obtain ⟨u, hu⟩ := hbij.surjective f
      exact ⟨antipode K u, hu⟩

@[simp] lemma frobEquiv_apply [Nontrivial A] {lam : Module.Dual K A}
    (hlam : lam ∈ RIntDual K A) (hne : lam ≠ 0) (a b : A) :
    frobEquiv hlam hne a b = lam (a * b) := rfl

end LarsonSweedler

/-! ## Section 3: Integrals, Nakayama Automorphism, and Radford's `(νInv)^2` Formula -/

section NakayamaRadford

variable {K A : Type} [Field K] [Ring A] [HopfAlgebra K A]

/-- Convolution of a linear functional `χ : A →ₗ K` on the left of `A`: `a ↦ ∑ χ(a₁) • a₂`. -/
noncomputable def windL (χ : Module.Dual K A) : A →ₗ[K] A := rIntOp χ

/-- Convolution of a linear functional `χ : A →ₗ K` on the right of `A`: `a ↦ ∑ χ(a₂) • a₁`. -/
noncomputable def windR (χ : Module.Dual K A) : A →ₗ[K] A := lIntOp χ

lemma windL_apply (χ : Module.Dual K A) (a : A) :
    windL χ a = ∑ i ∈ (ℛ K a).index, χ ((ℛ K a).left i) • (ℛ K a).right i := rIntOp_apply χ a

lemma windR_apply (χ : Module.Dual K A) (a : A) :
    windR χ a = ∑ i ∈ (ℛ K a).index, χ ((ℛ K a).right i) • (ℛ K a).left i := lIntOp_apply χ a

lemma windL_counit (a : A) : windL (counit (R := K)) a = a := by
  rw [windL_apply, sum_counit_smul_right]

lemma windR_counit (a : A) : windR (counit (R := K)) a = a := by
  rw [windR_apply, sum_counit_smul_left]

/-- Convolution product of two linear functionals `f, g : A →ₗ K`. -/
noncomputable def convDual (f g : Module.Dual K A) : Module.Dual K A :=
  (toConv f * toConv g).ofConv

lemma convDual_apply (f g : Module.Dual K A) (a : A) :
    convDual f g a = ∑ i ∈ (ℛ K a).index, f ((ℛ K a).left i) * g ((ℛ K a).right i) := by
  simp [convDual, (ℛ K a).convMul_apply]

lemma convDual_assoc (f g h : Module.Dual K A) :
    convDual (convDual f g) h = convDual f (convDual g h) := by
  change (toConv ((toConv f * toConv g).ofConv) * toConv h).ofConv =
    (toConv f * toConv ((toConv g * toConv h).ofConv)).ofConv
  simp [mul_assoc]

lemma convDual_counit_left (f : Module.Dual K A) : convDual (counit (R := K)) f = f := by
  ext a
  rw [convDual_apply]
  calc ∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).left i) * f ((ℛ K a).right i)
      = f (∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).left i) • (ℛ K a).right i) := by
          rw [map_sum]; simp [map_smul]
    _ = f a := by rw [sum_counit_smul_right]

lemma convDual_counit_right (f : Module.Dual K A) : convDual f (counit (R := K)) = f := by
  ext a
  rw [convDual_apply]
  calc ∑ i ∈ (ℛ K a).index, f ((ℛ K a).left i) * counit (R := K) ((ℛ K a).right i)
      = f (∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).right i) • (ℛ K a).left i) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    _ = f a := by rw [sum_counit_smul_left]

lemma windL_comp (f g : Module.Dual K A) (a : A) :
    windL g (windL f a) = windL (convDual f g) a := by
  rw [windL_apply f a, map_sum]
  simp only [map_smul, windL_apply, Finset.smul_sum, smul_smul]
  let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => (f x * g y) • z
              map_add' := fun z₁ z₂ => smul_add _ _ _
              map_smul' := fun c z => smul_comm _ _ _ }
          map_add' := fun y₁ y₂ => by
            ext z; change (f x * g (y₁ + y₂)) • z = (f x * g y₁) • z + (f x * g y₂) • z
            simp [mul_add, add_smul]
          map_smul' := fun c y => by
            ext z; change (f x * g (c • y)) • z = c • ((f x * g y) • z)
            rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul] }
      map_add' := fun x₁ x₂ => by
        ext y z; change (f (x₁ + x₂) * g y) • z = (f x₁ * g y) • z + (f x₂ * g y) • z
        simp [add_mul, add_smul]
      map_smul' := fun c x => by
        ext y z; change (f (c • x) * g y) • z = c • ((f x * g y) • z)
        rw [map_smul, smul_eq_mul, mul_assoc, mul_smul] }
  have hF : ∀ x y z : A, F x y z = (f x * g y) • z := fun _ _ _ => rfl
  change ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).right i)).index,
      F ((ℛ K a).left i) ((ℛ K ((ℛ K a).right i)).left j) ((ℛ K ((ℛ K a).right i)).right j) = _
  rw [← coassoc_sum F a]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hF]
  rw [← Finset.sum_smul, convDual_apply]

lemma windR_comp (f g : Module.Dual K A) (a : A) :
    windR f (windR g a) = windR (convDual f g) a := by
  rw [windR_apply g a, map_sum]
  simp only [map_smul, windR_apply, Finset.smul_sum, smul_smul]
  let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => (g z * f y) • x
              map_add' := fun z₁ z₂ => by simp [add_mul, add_smul]
              map_smul' := fun c z => by
                change (g (c • z) * f y) • x = c • ((g z * f y) • x)
                rw [map_smul, smul_eq_mul, mul_assoc, mul_smul] }
          map_add' := fun y₁ y₂ => by
            ext z; change (g z * f (y₁ + y₂)) • x = (g z * f y₁) • x + (g z * f y₂) • x
            simp [mul_add, add_smul]
          map_smul' := fun c y => by
            ext z; change (g z * f (c • y)) • x = c • ((g z * f y) • x)
            rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul] }
      map_add' := fun x₁ x₂ => by
        ext y z; change (g z * f y) • (x₁ + x₂) = (g z * f y) • x₁ + (g z * f y) • x₂
        exact smul_add _ _ _
      map_smul' := fun c x => by
        ext y z; change (g z * f y) • (c • x) = c • ((g z * f y) • x)
        exact smul_comm _ _ _ }
  have hF : ∀ x y z : A, F x y z = (g z * f y) • x := fun _ _ _ => rfl
  change ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).left i)).index,
      F ((ℛ K ((ℛ K a).left i)).left j) ((ℛ K ((ℛ K a).left i)).right j) ((ℛ K a).right i) = _
  rw [coassoc_sum F a]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hF]
  rw [← Finset.sum_smul, convDual_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma windL_windR_comm (f g : Module.Dual K A) (a : A) :
    windL f (windR g a) = windR g (windL f a) := by
  rw [windR_apply g a, map_sum]
  simp only [map_smul, windL_apply, Finset.smul_sum, smul_smul]
  let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => (g z * f x) • y
              map_add' := fun z₁ z₂ => by simp [add_mul, add_smul]
              map_smul' := fun c z => by
                change (g (c • z) * f x) • y = c • ((g z * f x) • y)
                rw [map_smul, smul_eq_mul, mul_assoc, mul_smul] }
          map_add' := fun y₁ y₂ => by
            ext z; change (g z * f x) • (y₁ + y₂) = (g z * f x) • y₁ + (g z * f x) • y₂
            exact smul_add _ _ _
          map_smul' := fun c y => by
            ext z; change (g z * f x) • (c • y) = c • ((g z * f x) • y)
            exact smul_comm _ _ _ }
      map_add' := fun x₁ x₂ => by
        ext y z; change (g z * f (x₁ + x₂)) • y = (g z * f x₁) • y + (g z * f x₂) • y
        simp [mul_add, add_smul]
      map_smul' := fun c x => by
        ext y z; change (g z * f (c • x)) • y = c • ((g z * f x) • y)
        rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul] }
  have hF : ∀ x y z : A, F x y z = (g z * f x) • y := fun _ _ _ => rfl
  change ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K ((ℛ K a).left i)).index,
      F ((ℛ K ((ℛ K a).left i)).left j) ((ℛ K ((ℛ K a).left i)).right j) ((ℛ K a).right i) = _
  rw [coassoc_sum F a, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hF]
  simp only [map_smul, windR_apply, Finset.smul_sum, smul_smul, mul_comm]

lemma windL_mul (χ : A →ₐ[K] K) (a b : A) :
    windL χ.toLinearMap (a * b) = windL χ.toLinearMap a * windL χ.toLinearMap b := by
  have hL : windL χ.toLinearMap (a * b) =
      ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K b).index,
        (χ ((ℛ K a).left i) • (ℛ K a).right i) * (χ ((ℛ K b).left j) • (ℛ K b).right j) := by
    rw [windL, rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul,
      ← (ℛ K a).eq, ← (ℛ K b).eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      map_sum, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
      AlgHom.toLinearMap_apply, map_mul, smul_mul_smul_comm]
    exact Finset.sum_comm
  rw [hL, windL_apply, windL_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl

lemma windL_one (χ : A →ₐ[K] K) : windL χ.toLinearMap (1 : A) = 1 := by
  simp [windL, rIntOp, Algebra.TensorProduct.one_def]

lemma windR_mul (χ : A →ₐ[K] K) (a b : A) :
    windR χ.toLinearMap (a * b) = windR χ.toLinearMap a * windR χ.toLinearMap b := by
  have hL : windR χ.toLinearMap (a * b) =
      ∑ i ∈ (ℛ K a).index, ∑ j ∈ (ℛ K b).index,
        (χ ((ℛ K a).right i) • (ℛ K a).left i) * (χ ((ℛ K b).right j) • (ℛ K b).left j) := by
    rw [windR, lIntOp, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul,
      ← (ℛ K a).eq, ← (ℛ K b).eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      map_sum, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
      AlgHom.toLinearMap_apply, map_mul, smul_mul_smul_comm]
    exact Finset.sum_comm
  rw [hL, windR_apply, windR_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl

lemma windR_one (χ : A →ₐ[K] K) : windR χ.toLinearMap (1 : A) = 1 := by
  simp [windR, lIntOp, Algebra.TensorProduct.one_def]

lemma convDual_algHom_antipode_left (χ : A →ₐ[K] K) :
    convDual (χ.toLinearMap.comp (antipode K)) χ.toLinearMap = counit (R := K) := by
  ext a
  rw [convDual_apply]
  calc ∑ i ∈ (ℛ K a).index, χ (antipode K ((ℛ K a).left i)) * χ ((ℛ K a).right i)
      = χ (∑ i ∈ (ℛ K a).index, antipode K ((ℛ K a).left i) * (ℛ K a).right i) := by
          rw [map_sum]; simp [map_mul]
    _ = χ (counit (R := K) a • (1 : A)) := by rw [sum_antipode_mul_eq_smul]
    _ = counit (R := K) a := by simp

lemma convDual_algHom_antipode_right (χ : A →ₐ[K] K) :
    convDual χ.toLinearMap (χ.toLinearMap.comp (antipode K)) = counit (R := K) := by
  ext a
  rw [convDual_apply]
  calc ∑ i ∈ (ℛ K a).index, χ ((ℛ K a).left i) * χ (antipode K ((ℛ K a).right i))
      = χ (∑ i ∈ (ℛ K a).index, (ℛ K a).left i * antipode K ((ℛ K a).right i)) := by
          rw [map_sum]; simp [map_mul]
    _ = χ (counit (R := K) a • (1 : A)) := by rw [sum_mul_antipode_eq_smul]
    _ = counit (R := K) a := by simp

lemma algHom_antipode_antipode (χ : A →ₐ[K] K) (a : A) :
    χ (antipode K (antipode K a)) = χ a := by
  -- Both `χ` and `χ ∘ S^2` are right convolution inverses of `χ ∘ S`!
  have hL : convDual (χ.toLinearMap.comp (antipode K)) χ.toLinearMap = counit (R := K) :=
    convDual_algHom_antipode_left χ
  have hR : convDual (χ.toLinearMap.comp (antipode K))
      (χ.toLinearMap.comp (antipode K ∘ₗ antipode K)) = counit (R := K) := by
    ext x
    rw [convDual_apply]
    have hS : χ (antipode K (counit (R := K) x • (1 : A))) = counit (R := K) x := by simp
    rw [← sum_mul_antipode_eq_smul (ℛ K x), map_sum, map_sum] at hS
    rw [← hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [antipode_mul_antidistrib, map_mul, mul_comm]
  have heq : χ.toLinearMap.comp (antipode K ∘ₗ antipode K) = χ.toLinearMap := by
    calc χ.toLinearMap.comp (antipode K ∘ₗ antipode K)
        = convDual (counit (R := K)) (χ.toLinearMap.comp (antipode K ∘ₗ antipode K)) :=
            (convDual_counit_left _).symm
      _ = convDual (convDual χ.toLinearMap (χ.toLinearMap.comp (antipode K)))
            (χ.toLinearMap.comp (antipode K ∘ₗ antipode K)) := by
            rw [convDual_algHom_antipode_right]
      _ = convDual χ.toLinearMap
            (convDual (χ.toLinearMap.comp (antipode K))
              (χ.toLinearMap.comp (antipode K ∘ₗ antipode K))) := convDual_assoc _ _ _
      _ = convDual χ.toLinearMap (counit (R := K)) := by rw [hR]
      _ = χ.toLinearMap := convDual_counit_right _
  exact LinearMap.congr_fun heq a

/-- Convolution power `χ^k` of a character `χ : A →ₐ[K] K` as a `K`-algebra hom `A →ₐ[K] K`. -/
noncomputable def convPow (χ : A →ₐ[K] K) : ℕ → (A →ₐ[K] K)
  | 0 => counitAlgHom K A
  | k + 1 =>
    AlgHom.ofLinearMap
      (convDual (convPow χ k).toLinearMap χ.toLinearMap)
      (by
        change (LinearMap.mul' K K)
          (TensorProduct.map (convPow χ k).toLinearMap χ.toLinearMap (comul (R := K) (1 : A))) = 1
        simp [Algebra.TensorProduct.one_def])
      (fun a b => by
        change convDual (convPow χ k).toLinearMap χ.toLinearMap (a * b) =
          convDual (convPow χ k).toLinearMap χ.toLinearMap a *
            convDual (convPow χ k).toLinearMap χ.toLinearMap b
        have h : convDual (convPow χ k).toLinearMap χ.toLinearMap (a * b) =
            (LinearMap.mul' K K)
              (TensorProduct.map (convPow χ k).toLinearMap χ.toLinearMap (comul (R := K) (a * b))) := by
          rw [convDual_apply, ← (ℛ K (a * b)).eq, map_sum, map_sum]; simp
        rw [h, Bialgebra.comul_mul, ← (ℛ K a).eq, ← (ℛ K b).eq]
        simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
          map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
          map_mul]
        rw [convDual_apply, convDual_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [AlgHom.toLinearMap_apply]; ring)

lemma convPow_zero (χ : A →ₐ[K] K) (a : A) : convPow χ 0 a = counit (R := K) a := rfl

lemma convPow_succ_toLinearMap (χ : A →ₐ[K] K) (k : ℕ) :
    (convPow χ (k + 1)).toLinearMap = convDual (convPow χ k).toLinearMap χ.toLinearMap := by
  ext a; rfl

lemma convPow_comm_succ (χ : A →ₐ[K] K) (k : ℕ) :
    convDual χ.toLinearMap (convPow χ k).toLinearMap = (convPow χ (k + 1)).toLinearMap := by
  induction k with
  | zero =>
    rw [convPow_succ_toLinearMap]
    change convDual χ.toLinearMap (counit (R := K)) = convDual (counit (R := K)) χ.toLinearMap
    rw [convDual_counit_right, convDual_counit_left]
  | succ k ih =>
    rw [convPow_succ_toLinearMap, convPow_succ_toLinearMap, ← convDual_assoc, ih]

/-- Bundle of the Nakayama automorphism `νInv`, Frobenius functional `lam`, modular character `α`,
and distinguished group-like `g` of a finite-dimensional Hopf algebra `A`. -/
structure HopfNakayamaData (K A : Type) [Field K] [Ring A] [HopfAlgebra K A] where
  lam : Module.Dual K A
  lam_nondeg : ∀ a : A, (∀ b : A, lam (a * b) = 0) → a = 0
  nuInv : A ≃ₐ[K] A
  lam_nakayama : ∀ z h : A, lam (z * h) = lam (nuInv h * z)
  alpha : A →ₐ[K] K
  g : Aˣ
  counit_nuInv_iter : ∀ (k : ℕ) (h : A), counit (R := K) (nuInv^[k] h) = convPow alpha k h
  nuInv_two_iter : ∀ (k : ℕ) (h : A),
    nuInv^[2 * k] h = ((g ^ k : Aˣ) : A) *
      windL (convPow alpha k).toLinearMap (windR (convPow alpha k).toLinearMap h) *
      (((g⁻¹ : Aˣ) ^ k : Aˣ) : A)

/-- Construction of `HopfNakayamaData K A` for every finite-dimensional Hopf algebra `A`. -/
lemma exists_hopfNakayamaData [FiniteDimensional K A] [Nontrivial A] :
    Nonempty (HopfNakayamaData K A) := by
  -- 1. Pick nonzero right integral `lam ∈ RIntDual K A` and Frobenius equivalence `Φ`
  obtain ⟨lam, hlam, hlam_ne⟩ := exists_nonzero_rIntDual (K := K) (A := A)
  let Φ := frobEquiv hlam hlam_ne
  let Sequiv : A ≃ₗ[K] A := LinearEquiv.ofBijective (antipode K (A := A)) antipode_bijective
  let Sinv : A →ₗ[K] A := Sequiv.symm.toLinearMap
  have hS_Sinv : ∀ a : A, antipode K (Sinv a) = a := Sequiv.apply_symm_apply
  have hSinv_S : ∀ a : A, Sinv (antipode K a) = a := Sequiv.symm_apply_apply
  have hSinv_mul : ∀ a b : A, Sinv (a * b) = Sinv b * Sinv a := by
    intro a b
    apply Sequiv.injective
    change antipode K (Sinv (a * b)) = antipode K (Sinv b * Sinv a)
    rw [hS_Sinv, antipode_mul_antidistrib, hS_Sinv, hS_Sinv]
  have hSinv_one : Sinv 1 = 1 := by
    apply Sequiv.injective; change antipode K (Sinv 1) = antipode K 1; simp [hS_Sinv]
  have hcounit_Sinv : ∀ a : A, counit (R := K) (Sinv a) = counit (R := K) a := by
    intro a; rw [← counit_antipode (R := K) (Sinv a), hS_Sinv]

  -- 2. Construct nonzero left integral `Λ ∈ A` with `lam Λ = 1` and modular character `α : A →ₐ K`
  let x : A := Φ.symm (counit (R := K))
  have hx_frob : ∀ b : A, lam (x * b) = counit (R := K) b := fun b => by
    change Φ x b = counit (R := K) b
    rw [show Φ x = counit (R := K) from Φ.apply_symm_apply (counit (R := K))]
  have hx_rint : ∀ h : A, x * h = counit (R := K) h • x := by
    intro h
    apply Φ.injective
    ext b
    simp only [Φ, map_smul, LinearMap.smul_apply, frobEquiv_apply, mul_assoc, hx_frob,
      Bialgebra.counit_mul, smul_eq_mul]
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := hx_frob 1
    rw [h0, zero_mul, map_zero, Bialgebra.counit_one] at h1
    exact zero_ne_one h1
  let Λ₀ : A := antipode K x
  have hΛ₀_ne : Λ₀ ≠ 0 := fun h0 => hx_ne (Sequiv.injective (by simpa [Λ₀, Sequiv] using h0))
  have hΛ₀_lint : ∀ h : A, h * Λ₀ = counit (R := K) h • Λ₀ := by
    intro h
    calc h * antipode K x = antipode K (x * Sinv h) := by rw [antipode_mul_antidistrib, hS_Sinv]
      _ = antipode K (counit (R := K) (Sinv h) • x) := by rw [hx_rint]
      _ = counit (R := K) h • Λ₀ := by rw [hcounit_Sinv, map_smul]
  -- Any left integral `y` is a scalar multiple of `Λ₀`
  have hlint_unique : ∀ y : A, (∀ h : A, h * y = counit (R := K) h • y) →
      y = lam (Sinv y) • Λ₀ := by
    intro y hy
    have hSy : ∀ h : A, Sinv y * h = counit (R := K) h • Sinv y := by
      intro h
      calc Sinv y * h = Sinv (antipode K h * y) := by rw [hSinv_mul, hSinv_S]
        _ = Sinv (counit (R := K) (antipode K h) • y) := by rw [hy]
        _ = counit (R := K) h • Sinv y := by rw [counit_antipode, map_smul]
    have hEq : Sinv y = lam (Sinv y) • x := by
      apply Φ.injective
      ext b
      simp only [Φ, map_smul, LinearMap.smul_apply, frobEquiv_apply, hSy b, smul_eq_mul, hx_frob,
        mul_comm]
    calc y = antipode K (Sinv y) := (hS_Sinv y).symm
      _ = antipode K (lam (Sinv y) • x) := congrArg (antipode K) hEq
      _ = lam (Sinv y) • Λ₀ := map_smul (antipode K) _ _
  -- Define modular character `α(h) = lam (Sinv (Λ₀ * h))`
  have hΛ₀_mul : ∀ h : A, Λ₀ * h = lam (Sinv (Λ₀ * h)) • Λ₀ := fun h =>
    hlint_unique (Λ₀ * h) fun u => by rw [← mul_assoc, hΛ₀_lint u, smul_mul_assoc]
  have hlamΛ₀_ne : lam Λ₀ ≠ 0 := by
    intro h0
    have hΦ0 : Φ Λ₀ = 0 := by
      ext b
      change lam (Λ₀ * b) = 0
      rw [hΛ₀_mul b, map_smul, h0, smul_zero]
    exact hΛ₀_ne (Φ.injective (by rw [hΦ0, map_zero]))
  let Λ : A := (lam Λ₀)⁻¹ • Λ₀
  have hlamΛ : lam Λ = 1 := by simp [Λ, inv_mul_cancel₀ hlamΛ₀_ne]
  have hΛ_ne : Λ ≠ 0 := fun h0 => by
    have := congrArg lam h0; rw [hlamΛ, map_zero] at this; exact one_ne_zero this
  have hΛ_lint : ∀ h : A, h * Λ = counit (R := K) h • Λ := fun h => by
    dsimp only [Λ]
    rw [mul_smul_comm, hΛ₀_lint, smul_comm]
  let α_fun : A → K := fun h => lam (Sinv (Λ₀ * h))
  have hΛ_mul : ∀ h : A, Λ * h = α_fun h • Λ := fun h => by
    dsimp only [Λ, α_fun]
    rw [smul_mul_assoc]
    conv_lhs => rw [hΛ₀_mul h]
    rw [smul_comm]
  let alpha : A →ₐ[K] K :=
    { toFun := α_fun
      map_one' := by
        have h := hΛ_mul 1
        rw [mul_one] at h
        by_contra hne
        have h0 : (α_fun 1 - 1) • Λ = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
        rcases smul_eq_zero.mp h0 with h1 | h1
        · exact hne (sub_eq_zero.mp h1)
        · exact hΛ_ne h1
      map_mul' := fun a b => by
        have h1 : Λ * (a * b) = α_fun (a * b) • Λ := hΛ_mul (a * b)
        have h2 : Λ * (a * b) = (α_fun a * α_fun b) • Λ := by
          rw [← mul_assoc, hΛ_mul a, smul_mul_assoc, hΛ_mul b, smul_smul]
        by_contra hne
        have h0 : (α_fun (a * b) - α_fun a * α_fun b) • Λ = 0 := by
          rw [sub_smul, ← h1, ← h2, sub_self]
        rcases smul_eq_zero.mp h0 with h3 | h3
        · exact hne (sub_eq_zero.mp h3)
        · exact hΛ_ne h3
      map_zero' := by simp [α_fun]
      map_add' := fun a b => by simp [α_fun, mul_add]
      commutes' := fun c => by
        have h' : Λ * algebraMap K A c = c • Λ := by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        by_contra hne
        have h0 : (α_fun (algebraMap K A c) - c) • Λ = 0 := by
          rw [sub_smul, ← hΛ_mul (algebraMap K A c), ← h', sub_self]
        rcases smul_eq_zero.mp h0 with h1 | h1
        · exact hne (sub_eq_zero.mp h1)
        · exact hΛ_ne h1 }
  have hΛ_right : ∀ h : A, Λ * h = alpha h • Λ := hΛ_mul

  -- 3. Identities (⋆₃), (⋆₄), (⋆₅), (⋆₆)
  -- (⋆₃): `∑ Λ₁ ⊗ h * Λ₂ = ∑ (S h * Λ₁) ⊗ Λ₂`
  have hstar3 : ∀ h : A,
      ∑ i ∈ (ℛ K Λ).index, (ℛ K Λ).left i ⊗ₜ[K] (h * (ℛ K Λ).right i) =
        ∑ i ∈ (ℛ K Λ).index, (antipode K h * (ℛ K Λ).left i) ⊗ₜ[K] (ℛ K Λ).right i := by
    intro h
    -- LHS = ∑ (S h₁ * h₂ * Λ₁) ⊗ (h₃ * Λ₂) = ∑ (S h₁ ⊗ 1) * Δ(h₂ * Λ)
    let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A ⊗[K] A :=
      { toFun := fun u =>
          { toFun := fun v =>
              { toFun := fun w =>
                  ∑ i ∈ (ℛ K Λ).index, (antipode K u * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i)
                map_add' := fun w₁ w₂ => by simp [add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib]
                map_smul' := fun c w => by
                  change ∑ i ∈ (ℛ K Λ).index, (antipode K u * (v * (ℛ K Λ).left i)) ⊗ₜ[K] ((c • w) * (ℛ K Λ).right i) =
                    c • ∑ i ∈ (ℛ K Λ).index, (antipode K u * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i)
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [smul_mul_assoc, TensorProduct.tmul_smul] }
            map_add' := fun v₁ v₂ => by
              ext w
              change ∑ i ∈ (ℛ K Λ).index, (antipode K u * ((v₁ + v₂) * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i) =
                (∑ i ∈ (ℛ K Λ).index, (antipode K u * (v₁ * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i)) +
                  (∑ i ∈ (ℛ K Λ).index, (antipode K u * (v₂ * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i))
              simp [add_mul, mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              ext w
              change ∑ i ∈ (ℛ K Λ).index, (antipode K u * ((c • v) * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i) =
                c • ∑ i ∈ (ℛ K Λ).index, (antipode K u * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i)
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_mul_assoc, mul_smul_comm, ← TensorProduct.smul_tmul'] }
        map_add' := fun u₁ u₂ => by
          ext v w
          change ∑ i ∈ (ℛ K Λ).index, (antipode K (u₁ + u₂) * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i) =
            (∑ i ∈ (ℛ K Λ).index, (antipode K u₁ * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i)) +
              (∑ i ∈ (ℛ K Λ).index, (antipode K u₂ * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i))
          simp [map_add, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext v w
          change ∑ i ∈ (ℛ K Λ).index, (antipode K (c • u) * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i) =
            c • ∑ i ∈ (ℛ K Λ).index, (antipode K u * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_mul_assoc, ← TensorProduct.smul_tmul'] }
    have hF : ∀ u v w : A, F u v w =
        ∑ i ∈ (ℛ K Λ).index, (antipode K u * (v * (ℛ K Λ).left i)) ⊗ₜ[K] (w * (ℛ K Λ).right i) :=
      fun _ _ _ => rfl
    have hL : ∑ i ∈ (ℛ K Λ).index, (ℛ K Λ).left i ⊗ₜ[K] (h * (ℛ K Λ).right i) =
        ∑ j ∈ (ℛ K h).index, ∑ k ∈ (ℛ K ((ℛ K h).left j)).index,
          F ((ℛ K ((ℛ K h).left j)).left k) ((ℛ K ((ℛ K h).left j)).right k) ((ℛ K h).right j) := by
      have hc : ∀ j ∈ (ℛ K h).index,
          ∑ k ∈ (ℛ K ((ℛ K h).left j)).index,
            F ((ℛ K ((ℛ K h).left j)).left k) ((ℛ K ((ℛ K h).left j)).right k) ((ℛ K h).right j) =
          counit (R := K) ((ℛ K h).left j) •
            ∑ i ∈ (ℛ K Λ).index, (ℛ K Λ).left i ⊗ₜ[K] ((ℛ K h).right j * (ℛ K Λ).right i) := by
        intro j _
        simp_rw [hF]
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc, ← TensorProduct.sum_tmul, ← Finset.sum_mul,
          sum_antipode_mul_eq_smul, smul_mul_assoc, one_mul, ← TensorProduct.smul_tmul']
      rw [Finset.sum_congr rfl hc]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, ← smul_mul_assoc,
        ← Finset.sum_mul, sum_counit_smul_right]
    have hR : ∑ j ∈ (ℛ K h).index, ∑ k ∈ (ℛ K ((ℛ K h).right j)).index,
          F ((ℛ K h).left j) ((ℛ K ((ℛ K h).right j)).left k) ((ℛ K ((ℛ K h).right j)).right k) =
        ∑ i ∈ (ℛ K Λ).index, (antipode K h * (ℛ K Λ).left i) ⊗ₜ[K] (ℛ K Λ).right i := by
      have hc : ∀ j ∈ (ℛ K h).index,
          ∑ k ∈ (ℛ K ((ℛ K h).right j)).index,
            F ((ℛ K h).left j) ((ℛ K ((ℛ K h).right j)).left k) ((ℛ K ((ℛ K h).right j)).right k) =
          counit (R := K) ((ℛ K h).right j) •
            ∑ i ∈ (ℛ K Λ).index, (antipode K ((ℛ K h).left j) * (ℛ K Λ).left i) ⊗ₜ[K] (ℛ K Λ).right i := by
        intro j _
        simp_rw [hF]
        have hmul : ∑ k ∈ (ℛ K ((ℛ K h).right j)).index, ∑ i ∈ (ℛ K Λ).index,
            (antipode K ((ℛ K h).left j) *
              ((ℛ K ((ℛ K h).right j)).left k * (ℛ K Λ).left i)) ⊗ₜ[K]
              ((ℛ K ((ℛ K h).right j)).right k * (ℛ K Λ).right i) =
            (LinearMap.mulLeft K (antipode K ((ℛ K h).left j))).rTensor A
              (comul (R := K) ((ℛ K h).right j * Λ)) := by
          rw [Bialgebra.comul_mul, ← (ℛ K ((ℛ K h).right j)).eq, ← (ℛ K Λ).eq, Finset.sum_mul]
          simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
            map_sum, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
        rw [hmul, hΛ_lint, map_smul, map_smul, ← (ℛ K Λ).eq, map_sum]
        simp [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
      rw [Finset.sum_congr rfl hc]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, ← smul_mul_assoc,
        ← map_smul, ← Finset.sum_mul, ← map_sum, sum_counit_smul_left]
    rw [hL, coassoc_sum F h, hR]

  -- (⋆₄): `∑ (Λ₁ * h) ⊗ Λ₂ = ∑ α(h₁) • (Λ₁ ⊗ (Λ₂ * S h₂))`
  have hstar4 : ∀ h : A,
      ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * h) ⊗ₜ[K] (ℛ K Λ).right i =
        ∑ j ∈ (ℛ K h).index, alpha ((ℛ K h).left j) •
          ∑ i ∈ (ℛ K Λ).index, (ℛ K Λ).left i ⊗ₜ[K] ((ℛ K Λ).right i * antipode K ((ℛ K h).right j)) := by
    intro h
    let F : A →ₗ[K] A →ₗ[K] A →ₗ[K] A ⊗[K] A :=
      { toFun := fun u =>
          { toFun := fun v =>
              { toFun := fun w =>
                  ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w)
                map_add' := fun w₁ w₂ => by
                  simp [map_add, mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
                map_smul' := fun c w => by
                  change ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K (c • w)) =
                    c • ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w)
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [map_smul, mul_smul_comm, TensorProduct.tmul_smul] }
            map_add' := fun v₁ v₂ => by
              ext w
              change ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * (v₁ + v₂)) * antipode K w) =
                (∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v₁) * antipode K w)) +
                  (∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v₂) * antipode K w))
              simp [mul_add, add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              ext w
              change ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * (c • v)) * antipode K w) =
                c • ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w)
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul] }
        map_add' := fun u₁ u₂ => by
          ext v w
          change ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * (u₁ + u₂)) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w) =
            (∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u₁) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w)) +
              (∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u₂) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w))
          simp [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext v w
          change ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * (c • u)) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w) =
            c • ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_smul_comm, ← TensorProduct.smul_tmul'] }
    have hF : ∀ u v w : A, F u v w =
        ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * u) ⊗ₜ[K] (((ℛ K Λ).right i * v) * antipode K w) :=
      fun _ _ _ => rfl
    have hL : ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * h) ⊗ₜ[K] (ℛ K Λ).right i =
        ∑ j ∈ (ℛ K h).index, ∑ k ∈ (ℛ K ((ℛ K h).right j)).index,
          F ((ℛ K h).left j) ((ℛ K ((ℛ K h).right j)).left k) ((ℛ K ((ℛ K h).right j)).right k) := by
      have hc : ∀ j ∈ (ℛ K h).index,
          ∑ k ∈ (ℛ K ((ℛ K h).right j)).index,
            F ((ℛ K h).left j) ((ℛ K ((ℛ K h).right j)).left k) ((ℛ K ((ℛ K h).right j)).right k) =
          counit (R := K) ((ℛ K h).right j) •
            ∑ i ∈ (ℛ K Λ).index, ((ℛ K Λ).left i * (ℛ K h).left j) ⊗ₜ[K] (ℛ K Λ).right i := by
        intro j _
        simp_rw [hF]
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, ← TensorProduct.tmul_sum, ← Finset.mul_sum,
          sum_mul_antipode_eq_smul, mul_smul_comm, mul_one, TensorProduct.tmul_smul]
      rw [Finset.sum_congr rfl hc]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, ← mul_smul_comm,
        ← Finset.mul_sum, sum_counit_smul_left]
    have hR : ∑ j ∈ (ℛ K h).index, ∑ k ∈ (ℛ K ((ℛ K h).left j)).index,
          F ((ℛ K ((ℛ K h).left j)).left k) ((ℛ K ((ℛ K h).left j)).right k) ((ℛ K h).right j) =
        ∑ j ∈ (ℛ K h).index, alpha ((ℛ K h).left j) •
          ∑ i ∈ (ℛ K Λ).index, (ℛ K Λ).left i ⊗ₜ[K] ((ℛ K Λ).right i * antipode K ((ℛ K h).right j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [hF]
      have hmul : ∑ k ∈ (ℛ K ((ℛ K h).left j)).index, ∑ i ∈ (ℛ K Λ).index,
          ((ℛ K Λ).left i * (ℛ K ((ℛ K h).left j)).left k) ⊗ₜ[K]
            (((ℛ K Λ).right i * (ℛ K ((ℛ K h).left j)).right k) * antipode K ((ℛ K h).right j)) =
          (LinearMap.mulRight K (antipode K ((ℛ K h).right j))).lTensor A
            (comul (R := K) (Λ * (ℛ K h).left j)) := by
        rw [Bialgebra.comul_mul, ← (ℛ K Λ).eq, ← (ℛ K ((ℛ K h).left j)).eq, Finset.sum_mul]
        simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
          map_sum, LinearMap.lTensor_tmul, LinearMap.mulRight_apply]
        exact Finset.sum_comm
      rw [hmul, hΛ_right, map_smul, map_smul, ← (ℛ K Λ).eq, map_sum]
      simp [LinearMap.lTensor_tmul, LinearMap.mulRight_apply]
    rw [hL, ← coassoc_sum F h, hR]

  -- (⋆₅): `h = ∑ lam (S h * Λ₁) • Λ₂`
  have hstar5 : ∀ h : A,
      h = ∑ i ∈ (ℛ K Λ).index, lam (antipode K h * (ℛ K Λ).left i) • (ℛ K Λ).right i := by
    intro h
    have h1 := congrArg ((TensorProduct.lid K A).toLinearMap ∘ₗ lam.rTensor A) (hstar3 h)
    simp only [map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul] at h1
    have hL : ∑ i ∈ (ℛ K Λ).index, lam ((ℛ K Λ).left i) • (h * (ℛ K Λ).right i) = h := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, ← rIntOp_apply, hlam Λ, hlamΛ, one_smul,
        mul_one]
    exact hL.symm.trans h1

  -- (⋆₆): `∑ lam (Λ₁ * h) • Λ₂ = ∑ α(h₁) • S(h₂)`
  have hstar6 : ∀ h : A,
      ∑ i ∈ (ℛ K Λ).index, lam ((ℛ K Λ).left i * h) • (ℛ K Λ).right i =
        ∑ j ∈ (ℛ K h).index, alpha ((ℛ K h).left j) • antipode K ((ℛ K h).right j) := by
    intro h
    have h1 := congrArg ((TensorProduct.lid K A).toLinearMap ∘ₗ lam.rTensor A) (hstar4 h)
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [← smul_mul_assoc, ← Finset.sum_mul, ← rIntOp_apply, hlam Λ, hlamΛ, one_smul,
      one_mul]

  -- 4. Nakayama automorphism `νInv h = ∑ α(h₁) • S(S h₂) = S² (windL α h)`
  let S2 : A ≃ₐ[K] A :=
    { toFun := fun a => antipode K (antipode K a)
      invFun := fun a => Sinv (Sinv a)
      left_inv := fun a => by simp [hSinv_S]
      right_inv := fun a => by simp [hS_Sinv]
      map_mul' := fun a b => by simp [antipode_mul_antidistrib]
      map_add' := fun a b => by simp
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }
  let wL_alpha : A ≃ₐ[K] A :=
    { toFun := windL alpha.toLinearMap
      invFun := windL (alpha.toLinearMap.comp (antipode K))
      left_inv := fun a => by
        rw [windL_comp, convDual_algHom_antipode_right, windL_counit]
      right_inv := fun a => by
        rw [windL_comp, convDual_algHom_antipode_left, windL_counit]
      map_mul' := windL_mul alpha
      map_add' := fun a b => map_add _ _ _
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one, windL_one] }
  let nuInv : A ≃ₐ[K] A := wL_alpha.trans S2
  have hnuInv_apply : ∀ h : A, nuInv h =
      ∑ j ∈ (ℛ K h).index, alpha ((ℛ K h).left j) • antipode K (antipode K ((ℛ K h).right j)) := by
    intro h
    simp [nuInv, wL_alpha, S2, windL_apply, map_sum, map_smul]
  have hlam_nak : ∀ z h : A, lam (z * h) = lam (nuInv h * z) := by
    intro z h
    -- Functional `c(w) = lam(w * h) - lam(nuInv h * w)` satisfies `∑ c(Λ₁) • Λ₂ = 0`!
    let c : Module.Dual K A :=
      { toFun := fun w => lam (w * h) - lam (nuInv h * w)
        map_add' := fun w₁ w₂ => by simp [add_mul, mul_add]; ring
        map_smul' := fun r w => by simp [smul_mul_assoc, mul_smul_comm, mul_sub] }
    have hc_sum : ∑ i ∈ (ℛ K Λ).index, c ((ℛ K Λ).left i) • (ℛ K Λ).right i = 0 := by
      simp only [c, LinearMap.coe_mk, AddHom.coe_mk, sub_smul, Finset.sum_sub_distrib, hstar6 h]
      have hsub : ∑ i ∈ (ℛ K Λ).index, lam (nuInv h * (ℛ K Λ).left i) • (ℛ K Λ).right i =
          ∑ j ∈ (ℛ K h).index, alpha ((ℛ K h).left j) • antipode K ((ℛ K h).right j) := by
        have h5 := hstar5 (∑ j ∈ (ℛ K h).index, alpha ((ℛ K h).left j) • antipode K ((ℛ K h).right j))
        rw [map_sum] at h5
        simp only [map_smul] at h5
        rw [← hnuInv_apply h] at h5
        exact h5.symm
      rw [hsub, sub_self]
    -- Write `c = Φ a` using surjectivity of `Φ`, then `0 = ∑ lam(a * Λ₁) • Λ₂ = Sinv a`!
    let a : A := Φ.symm c
    have ha : ∀ w, lam (a * w) = c w := fun w => by
      change Φ a w = c w
      rw [show Φ a = c from Φ.apply_symm_apply c]
    have hSinv_a : Sinv a = 0 := by
      have h5 := hstar5 (Sinv a)
      rw [hS_Sinv] at h5
      simp_rw [ha] at h5
      rw [hc_sum] at h5
      exact h5
    have ha0 : a = 0 := by rw [← hS_Sinv a, hSinv_a, map_zero]
    have hc0 : c z = 0 := by rw [← ha z, ha0, zero_mul, map_zero]
    exact sub_eq_zero.mp hc0

  -- 5. Distinguished group-like `g ∈ A`: `lIntOp lam b = lam b • g`
  -- For every `φ ∈ A*`, `convDual φ lam ∈ RIntDual K A`!
  have hconv_mem : ∀ φ : Module.Dual K A, convDual φ lam ∈ RIntDual K A := by
    intro φ b
    change windL (convDual φ lam) b = convDual φ lam b • (1 : A)
    rw [← windL_comp, windL, hlam (windL φ b), windL_apply, map_sum, convDual_apply]
    simp [map_smul]
  -- Extract linear functional `G : A* → K` with `convDual φ lam = G φ • lam`
  have hlam_smul_inj : ∀ r s : K, r • lam = s • lam → r = s := by
    intro r s hrs
    have hex : ∃ b : A, lam b ≠ 0 := by
      by_contra h; push Not at h; apply hlam_ne; ext b; exact h b
    obtain ⟨b, hb⟩ := hex
    have hval := LinearMap.congr_fun hrs b
    simp only [LinearMap.smul_apply, smul_eq_mul] at hval
    exact mul_right_cancel₀ hb hval
  let G : Module.Dual K (Module.Dual K A) :=
    { toFun := fun φ => (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem φ)).choose
      map_add' := fun φ₁ φ₂ => by
        have h1 := (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem φ₁)).choose_spec
        have h2 := (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem φ₂)).choose_spec
        have h12 := (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem (φ₁ + φ₂))).choose_spec
        have hadd : convDual (φ₁ + φ₂) lam = convDual φ₁ lam + convDual φ₂ lam := by
          ext b; simp [convDual_apply, add_mul, Finset.sum_add_distrib]
        apply hlam_smul_inj
        rw [add_smul, ← h1, ← h2, ← h12, hadd]
      map_smul' := fun c φ => by
        have h1 := (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem φ)).choose_spec
        have h2 := (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem (c • φ))).choose_spec
        have hsm : convDual (c • φ) lam = c • convDual φ lam := by
          ext b; simp [convDual_apply, mul_assoc, Finset.mul_sum]
        apply hlam_smul_inj
        change _ • lam = (c * _) • lam
        rw [mul_smul, ← h1, ← h2, hsm] }
  let B := Module.finBasis K A
  let g_val : A := ∑ i, G (B.dualBasis i) • B i
  have hg_eval : ∀ φ : Module.Dual K A, φ g_val = G φ := fun φ => by
    calc φ g_val = ∑ i, G (B.dualBasis i) * φ (B i) := by simp [g_val, map_sum, map_smul]
      _ = G (∑ i, φ (B i) • B.dualBasis i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      _ = G φ := by congr 1; exact sum_apply_smul_dualBasis φ
  have hg_conv : ∀ φ : Module.Dual K A, convDual φ lam = φ g_val • lam := fun φ => by
    rw [hg_eval]
    exact (mem_RIntDual_eq_smul hlam hlam_ne (hconv_mem φ)).choose_spec
  have hg_lintOp : ∀ b : A, lIntOp lam b = lam b • g_val := by
    intro b
    have hdual : ∀ φ : Module.Dual K A, φ (lIntOp lam b) = φ (lam b • g_val) := by
      intro φ
      calc φ (lIntOp lam b) = convDual φ lam b := by
            rw [lIntOp_apply, map_sum, convDual_apply]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
        _ = (φ g_val • lam) b := by rw [hg_conv φ]
        _ = φ (lam b • g_val) := by simp [mul_comm]
    calc lIntOp lam b = ∑ i, B.dualBasis i (lIntOp lam b) • B i := (sum_dualBasis_smul _).symm
      _ = ∑ i, B.dualBasis i (lam b • g_val) • B i := by simp_rw [hdual]
      _ = lam b • g_val := sum_dualBasis_smul _
  have hg_counit : counit (R := K) g_val = 1 := by
    apply hlam_smul_inj
    rw [one_smul]
    exact (hg_conv (counit (R := K))).symm.trans (convDual_counit_left lam)
  have hg_comul : comul (R := K) g_val = g_val ⊗ₜ[K] g_val := by
    -- Check pairing with `B.dualBasis i ⊗ B.dualBasis j`!
    have hpair : ∀ φ₁ φ₂ : Module.Dual K A,
        (LinearMap.mul' K K) (TensorProduct.map φ₁ φ₂ (comul (R := K) g_val)) =
          φ₁ g_val * φ₂ g_val := by
      intro φ₁ φ₂
      have h1 : convDual (convDual φ₁ φ₂) lam = (convDual φ₁ φ₂ g_val) • lam := hg_conv _
      have h2 : convDual (convDual φ₁ φ₂) lam = (φ₁ g_val * φ₂ g_val) • lam := by
        rw [convDual_assoc, hg_conv φ₂]
        have hsm : convDual φ₁ (φ₂ g_val • lam) = φ₂ g_val • convDual φ₁ lam := by
          ext b; simp [convDual_apply, mul_left_comm, Finset.mul_sum]
        rw [hsm, hg_conv φ₁, smul_smul, mul_comm]
      have heq : convDual φ₁ φ₂ g_val = φ₁ g_val * φ₂ g_val :=
        hlam_smul_inj _ _ (h1.symm.trans h2)
      rw [← heq, convDual_apply, ← (ℛ K g_val).eq, map_sum, map_sum]
      simp
    have hbasis : ∀ t : A ⊗[K] A,
        t = ∑ i, ∑ j, ((LinearMap.mul' K K) (TensorProduct.map (B.dualBasis i) (B.dualBasis j) t)) •
          (B i ⊗ₜ[K] B j) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add, add_smul, Finset.sum_add_distrib] at hu hv ⊢
        rw [← hu, ← hv]
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
        have : ∑ i, ∑ j, (B.dualBasis i u * B.dualBasis j v) • (B i ⊗ₜ[K] B j) =
            (∑ i, B.dualBasis i u • B i) ⊗ₜ[K] (∑ j, B.dualBasis j v • B j) := by
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
        rw [this, sum_dualBasis_smul, sum_dualBasis_smul]
    rw [hbasis (comul (R := K) g_val), hbasis (g_val ⊗ₜ[K] g_val)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpair]
    simp
  have hg_gl : IsGroupLikeElem K g_val := ⟨hg_counit, hg_comul⟩
  let g : Aˣ :=
    { val := g_val
      inv := antipode K g_val
      val_inv := hg_gl.mul_antipode_cancel
      inv_val := hg_gl.antipode_mul_cancel }

  -- 6. Left integrals in `A*` are 1-dimensional, giving `lam (S x) = c * lam (g * x)`
  have hlamS_lint : ∀ b : A, lIntOp (lam.comp (antipode K)) b = lam (antipode K b) • (1 : A) := by
    intro b
    apply Sequiv.injective
    change antipode K (lIntOp (lam.comp (antipode K)) b) = antipode K (lam (antipode K b) • (1 : A))
    rw [lIntOp_apply, map_sum]
    simp only [map_smul, LinearMap.comp_apply, antipode_one]
    have h1 : rIntOp lam (antipode K b) =
        ∑ i ∈ (ℛ K b).index, lam (antipode K ((ℛ K b).right i)) • antipode K ((ℛ K b).left i) := by
      rw [rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, comul_antipode]
      simp [map_sum, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rw [← h1, hlam]
  have hlamg_lint : ∀ b : A,
      lIntOp (lam.comp (LinearMap.mulLeft K g_val)) b = lam (g_val * b) • (1 : A) := by
    intro b
    have h1 : g_val * lIntOp (lam.comp (LinearMap.mulLeft K g_val)) b =
        lIntOp lam (g_val * b) := by
      conv_rhs => rw [lIntOp, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul,
        hg_comul, ← (ℛ K b).eq]
      rw [lIntOp_apply, Finset.mul_sum]
      simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_smul_comm]
    rw [hg_lintOp] at h1
    calc lIntOp (lam.comp (LinearMap.mulLeft K g_val)) b
        = ((g⁻¹ : Aˣ) : A) * (g_val * lIntOp (lam.comp (LinearMap.mulLeft K g_val)) b) := by
            rw [← mul_assoc]
            change _ = ((g⁻¹ : Aˣ) : A) * ((g : Aˣ) : A) * _
            rw [Units.inv_mul, one_mul]
      _ = ((g⁻¹ : Aˣ) : A) * (lam (g_val * b) • g_val) := by rw [h1]
      _ = lam (g_val * b) • (1 : A) := by
            rw [mul_smul_comm]; congr 1; exact hg_gl.antipode_mul_cancel
  -- Any left integral `mu` satisfies `mu ∘ S ∈ RIntDual K A`
  have hlint_comp_S : ∀ mu : Module.Dual K A,
      (∀ b, lIntOp mu b = mu b • (1 : A)) → mu.comp (antipode K) ∈ RIntDual K A := by
    intro mu hmu b
    rw [rIntOp_apply]
    simp only [LinearMap.comp_apply]
    have h1 : ∑ i ∈ (ℛ K b).index, mu (antipode K ((ℛ K b).left i)) • (ℛ K b).right i =
        Sinv (lIntOp mu (antipode K b)) := by
      rw [lIntOp, LinearMap.comp_apply, LinearMap.comp_apply, comul_antipode]
      simp only [map_sum, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, map_smul, hSinv_S]
    rw [h1, hmu, map_smul, hSinv_one]
  obtain ⟨c1, hc1⟩ := mem_RIntDual_eq_smul hlam hlam_ne
    (hlint_comp_S _ hlamS_lint)
  obtain ⟨c2, hc2⟩ := mem_RIntDual_eq_smul hlam hlam_ne
    (hlint_comp_S _ hlamg_lint)
  have hc1_ne : c1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc1
    have hval := LinearMap.congr_fun hc1 (Sinv (Sinv Λ))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hS_Sinv, hlamΛ] at hval
    exact one_ne_zero hval
  have hc2_ne : c2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc2
    have hval := LinearMap.congr_fun hc2 (Sinv (antipode K g_val * Λ))
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, hS_Sinv,
      ← mul_assoc, hg_gl.mul_antipode_cancel, one_mul, hlamΛ] at hval
    exact one_ne_zero hval
  let c : K := c1 * c2⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero hc1_ne (inv_ne_zero hc2_ne)
  have hlam_S : ∀ y : A, lam (antipode K y) = c * lam (g_val * y) := by
    intro y
    obtain ⟨u, rfl⟩ := Sequiv.surjective y
    have h1 := LinearMap.congr_fun hc1 u
    have h2 := LinearMap.congr_fun hc2 u
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      smul_eq_mul] at h1 h2
    change lam (antipode K (antipode K u)) = c * lam (g_val * antipode K u)
    rw [h1, h2]
    dsimp only [c]
    rw [mul_assoc, ← mul_assoc c2⁻¹, inv_mul_cancel₀ hc2_ne, one_mul]

  -- 7. Key relation `g * Sinv (nu (S b)) = nuInv b * g` and Radford's `(νInv)^2` formula!
  have hg_nu_rel : ∀ b : A, g_val * Sinv (nuInv.symm (antipode K b)) = nuInv b * g_val := by
    intro b
    apply Φ.injective
    ext a
    simp only [Φ, frobEquiv_apply]
    have hLHS : c * lam (g_val * Sinv (nuInv.symm (antipode K b)) * a) =
        lam (antipode K b * antipode K a) := by
      have h1 : lam (antipode K b * antipode K a) =
          lam (antipode K a * nuInv.symm (antipode K b)) := by
        rw [hlam_nak (antipode K a) (nuInv.symm (antipode K b)), nuInv.apply_symm_apply]
      rw [h1]
      have h2 : antipode K a * nuInv.symm (antipode K b) =
          antipode K (Sinv (nuInv.symm (antipode K b)) * a) := by
        rw [antipode_mul_antidistrib, hS_Sinv]
      rw [h2, hlam_S]
      congr 2
      exact mul_assoc _ _ _
    have hRHS : c * lam (nuInv b * g_val * a) = lam (antipode K b * antipode K a) := by
      rw [← antipode_mul_antidistrib, hlam_S (a * b), ← mul_assoc, hlam_nak (g_val * a) b,
        ← mul_assoc]
    have heq : c * lam (g_val * Sinv (nuInv.symm (antipode K b)) * a) =
        c * lam (nuInv b * g_val * a) := hLHS.trans hRHS.symm
    exact mul_left_cancel₀ hc_ne heq

  -- Express `comul (Sinv u) = ∑ Sinv u₂ ⊗ Sinv u₁` in 5 lines using `TensorProduct.congr Sequiv Sequiv`
  have hcomul_Sinv : ∀ u : A,
      comul (R := K) (Sinv u) =
        ∑ j ∈ (ℛ K u).index, Sinv ((ℛ K u).right j) ⊗ₜ[K] Sinv ((ℛ K u).left j) := by
    intro u
    apply (TensorProduct.congr Sequiv Sequiv).injective
    have hL : (TensorProduct.congr Sequiv Sequiv) (comul (R := K) (Sinv u)) =
        (TensorProduct.comm K A A) (comul (R := K) u) := by
      have hca := LinearMap.congr_fun (comul_comp_antipode (K := K) (A := A)) (Sinv u)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hS_Sinv] at hca
      have hswap : ∀ t : A ⊗[K] A,
          (TensorProduct.congr Sequiv Sequiv) t =
            (TensorProduct.comm K A A)
              (TensorProduct.map (antipode K) (antipode K) ((TensorProduct.comm K A A) t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul x y => rfl
      rw [hswap, ← hca]
    rw [hL, ← (ℛ K u).eq]
    simp [map_sum, hS_Sinv, Sequiv]

  -- `comul (S (S u)) = ∑ S² u₁ ⊗ S² u₂`
  have hcomul_S2 : ∀ u : A,
      comul (R := K) (antipode K (antipode K u)) =
        ∑ i ∈ (ℛ K u).index,
          antipode K (antipode K ((ℛ K u).left i)) ⊗ₜ[K] antipode K (antipode K ((ℛ K u).right i)) := by
    intro u
    have h1 := LinearMap.congr_fun (comul_comp_antipode (K := K) (A := A)) (antipode K u)
    simp only [LinearMap.comp_apply] at h1
    rw [h1, comul_antipode, map_sum, map_sum]
    simp only [LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul]

  -- `alpha (Sinv y) = alpha (S y)`
  have halpha_Sinv : ∀ y : A, alpha (Sinv y) = alpha (antipode K y) := fun y => by
    conv_rhs => rw [← hS_Sinv y]
    exact (algHom_antipode_antipode alpha (Sinv y)).symm

  -- `windL alpha (Sinv x) = Sinv (windR (alpha ∘ S) x)`
  have hwindL_Sinv : ∀ x : A,
      windL alpha.toLinearMap (Sinv x) = Sinv (windR (alpha.toLinearMap.comp (antipode K)) x) := by
    intro x
    rw [windL, rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, hcomul_Sinv, windR_apply,
      map_sum]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, LinearMap.comp_apply, map_smul,
      halpha_Sinv]

  -- `nuInv.symm (S b) = Sinv (windR alpha b)`
  have hnuInv_symm_S : ∀ b : A, nuInv.symm (antipode K b) = Sinv (windR alpha.toLinearMap b) := by
    intro b
    rw [AlgEquiv.symm_apply_eq]
    change antipode K b = S2 (windL alpha.toLinearMap (Sinv (windR alpha.toLinearMap b)))
    rw [hwindL_Sinv, windR_comp, convDual_algHom_antipode_left, windR_counit]
    simp [S2, hS_Sinv]

  -- From `hg_nu_rel`: `S² (nuInv b) = g * windR alpha b * S g`
  have hS2_nuInv : ∀ b : A,
      antipode K (antipode K (nuInv b)) = g_val * windR alpha.toLinearMap b * antipode K g_val := by
    intro b
    have h1 := congrArg (antipode K) (hg_nu_rel b)
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, hS_Sinv, hnuInv_symm_S] at h1
    have h2 := congrArg (antipode K) h1
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, hS_Sinv,
      hg_gl.antipode_antipode] at h2
    -- `h2 : windR alpha b * g_val = g_val * S² (nuInv b) ...` Wait: check order of factors!
    -- `hg_nu_rel b : g_val * Sinv (nuInv.symm (S b)) = nuInv b * g_val`
    -- `h1 : nuInv.symm (S b) * S g_val = S g_val * S (nuInv b)`
    -- `h2 : S² g_val * S (nuInv.symm (S b)) = S² (nuInv b) * S² g_val`
    -- Since `S² g_val = g_val` and `S (nuInv.symm (S b)) = S (Sinv (windR alpha b)) = windR alpha b`:
    -- `h2 : g_val * windR alpha b = S² (nuInv b) * g_val`!!
    calc antipode K (antipode K (nuInv b))
        = antipode K (antipode K (nuInv b)) * g_val * antipode K g_val := by
            rw [mul_assoc, hg_gl.mul_antipode_cancel, mul_one]
      _ = g_val * windR alpha.toLinearMap b * antipode K g_val := by rw [← h2]

  -- `S²` commutes with `windL (convPow alpha k)`
  have hS2_windL : ∀ (χ : A →ₐ[K] K) (y : A),
      windL χ.toLinearMap (antipode K (antipode K y)) =
        antipode K (antipode K (windL χ.toLinearMap y)) := by
    intro χ y
    conv_lhs => rw [windL, rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, hcomul_S2]
    rw [windL_apply, map_sum]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, map_smul, algHom_antipode_antipode]

  -- `nuInv (nuInv h) = g * windL alpha (windR alpha h) * S g`
  have hnuInv_sq : ∀ h : A,
      nuInv (nuInv h) = g_val * windL alpha.toLinearMap (windR alpha.toLinearMap h) * antipode K g_val := by
    intro h
    have hcomm : windL alpha.toLinearMap (nuInv h) = nuInv (windL alpha.toLinearMap h) := by
      change windL alpha.toLinearMap (antipode K (antipode K (windL alpha.toLinearMap h))) =
        antipode K (antipode K (windL alpha.toLinearMap (windL alpha.toLinearMap h)))
      exact hS2_windL alpha (windL alpha.toLinearMap h)
    calc nuInv (nuInv h) = antipode K (antipode K (windL alpha.toLinearMap (nuInv h))) := rfl
      _ = antipode K (antipode K (nuInv (windL alpha.toLinearMap h))) := by rw [hcomm]
      _ = g_val * windR alpha.toLinearMap (windL alpha.toLinearMap h) * antipode K g_val :=
            hS2_nuInv (windL alpha.toLinearMap h)
      _ = g_val * windL alpha.toLinearMap (windR alpha.toLinearMap h) * antipode K g_val := by
            rw [windL_windR_comm]

  -- `nuInv` fixes `g_val`? No, we only need `windL χ (g * x * S g) = g * windL χ x * S g` and
  -- `nuInv^[2] (g^k * x * (S g)^k) = g^(k+1) * windL α (windR α x) * (S g)^(k+1)`!
  have hwindL_conj_g : ∀ (χ : A →ₐ[K] K) (y : A),
      windL χ.toLinearMap (g_val * y * antipode K g_val) =
        g_val * windL χ.toLinearMap y * antipode K g_val := by
    intro χ y
    have hwg : windL χ.toLinearMap g_val = χ g_val • g_val := by
      rw [windL, rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, hg_comul]; simp
    have hwSg : windL χ.toLinearMap (antipode K g_val) = χ (antipode K g_val) • antipode K g_val := by
      rw [windL, rIntOp, LinearMap.comp_apply, LinearMap.comp_apply, hg_gl.antipode.2]; simp
    rw [windL_mul, windL_mul, hwg, hwSg]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h1 : χ g_val * χ (antipode K g_val) = 1 := by
      rw [← map_mul, hg_gl.mul_antipode_cancel, map_one]
    rw [mul_comm (χ (antipode K g_val)), h1, one_smul]

  have hwindR_conj_g : ∀ (χ : A →ₐ[K] K) (y : A),
      windR χ.toLinearMap (g_val * y * antipode K g_val) =
        g_val * windR χ.toLinearMap y * antipode K g_val := by
    intro χ y
    have hwg : windR χ.toLinearMap g_val = χ g_val • g_val := by
      rw [windR, lIntOp, LinearMap.comp_apply, LinearMap.comp_apply, hg_comul]; simp
    have hwSg : windR χ.toLinearMap (antipode K g_val) = χ (antipode K g_val) • antipode K g_val := by
      rw [windR, lIntOp, LinearMap.comp_apply, LinearMap.comp_apply, hg_gl.antipode.2]; simp
    rw [windR_mul, windR_mul, hwg, hwSg]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h1 : χ g_val * χ (antipode K g_val) = 1 := by
      rw [← map_mul, hg_gl.mul_antipode_cancel, map_one]
    rw [mul_comm (χ (antipode K g_val)), h1, one_smul]

  have hg_pow_succ : ∀ m : ℕ, ((g ^ (m + 1) : Aˣ) : A) = g_val * ((g ^ m : Aˣ) : A) := fun m => by
    rw [pow_succ', Units.val_mul]
  have hginv_pow_succ : ∀ m : ℕ, (((g⁻¹ : Aˣ) ^ (m + 1) : Aˣ) : A) =
      (((g⁻¹ : Aˣ) ^ m : Aˣ) : A) * antipode K g_val := fun m => by
    rw [pow_succ, Units.val_mul]; rfl

  have hnuInv_sq_conj : ∀ (k : ℕ) (y : A),
      nuInv (nuInv (((g ^ k : Aˣ) : A) * y * (((g⁻¹ : Aˣ) ^ k : Aˣ) : A))) =
        ((g ^ (k + 1) : Aˣ) : A) * windL alpha.toLinearMap (windR alpha.toLinearMap y) *
          (((g⁻¹ : Aˣ) ^ (k + 1) : Aˣ) : A) := by
    intro k y
    rw [hnuInv_sq]
    have hrec : ∀ m : ℕ, ∀ z : A,
        windL alpha.toLinearMap (windR alpha.toLinearMap (((g ^ m : Aˣ) : A) * z * (((g⁻¹ : Aˣ) ^ m : Aˣ) : A))) =
          ((g ^ m : Aˣ) : A) * windL alpha.toLinearMap (windR alpha.toLinearMap z) * (((g⁻¹ : Aˣ) ^ m : Aˣ) : A) := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        have hstep : ((g ^ (m + 1) : Aˣ) : A) * z * (((g⁻¹ : Aˣ) ^ (m + 1) : Aˣ) : A) =
            g_val * (((g ^ m : Aˣ) : A) * z * (((g⁻¹ : Aˣ) ^ m : Aˣ) : A)) * antipode K g_val := by
          rw [hg_pow_succ, hginv_pow_succ]
          simp only [mul_assoc]
        rw [hstep, hwindR_conj_g, hwindL_conj_g, ih, hg_pow_succ, hginv_pow_succ]
        simp only [mul_assoc]
    rw [hrec k y, hg_pow_succ, hginv_pow_succ]
    simp only [mul_assoc]

  have hnuInv_two_iter : ∀ (k : ℕ) (h : A),
      nuInv^[2 * k] h = ((g ^ k : Aˣ) : A) *
        windL (convPow alpha k).toLinearMap (windR (convPow alpha k).toLinearMap h) *
        (((g⁻¹ : Aˣ) ^ k : Aˣ) : A) := by
    intro k
    induction k with
    | zero =>
      intro h
      simp [convPow, windL_counit, windR_counit]
    | succ k ih =>
      intro h
      have hiter : nuInv^[2 * (k + 1)] h = nuInv (nuInv (nuInv^[2 * k] h)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      rw [hiter, ih, hnuInv_sq_conj]
      congr 2
      rw [← windL_windR_comm (convPow alpha k).toLinearMap alpha.toLinearMap,
        windR_comp, convPow_comm_succ, windL_comp, ← convPow_succ_toLinearMap]

  have hcounit_nuInv_iter : ∀ (k : ℕ) (h : A),
      counit (R := K) (nuInv^[k] h) = convPow alpha k h := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      rw [Function.iterate_succ_apply nuInv k h, ih]
      change convPow alpha k (antipode K (antipode K (windL alpha.toLinearMap h))) =
        convPow alpha (k + 1) h
      rw [algHom_antipode_antipode, windL_apply, map_sum]
      simp only [map_smul, smul_eq_mul]
      change ∑ i ∈ (ℛ K h).index, alpha.toLinearMap ((ℛ K h).left i) *
          (convPow alpha k).toLinearMap ((ℛ K h).right i) = (convPow alpha (k + 1)).toLinearMap h
      rw [← convDual_apply, convPow_comm_succ]

  exact ⟨
    { lam := lam
      lam_nondeg := fun a ha => Φ.injective (by ext b; simpa [Φ] using ha b)
      nuInv := nuInv
      lam_nakayama := hlam_nak
      alpha := alpha
      g := g
      counit_nuInv_iter := hcounit_nuInv_iter
      nuInv_two_iter := hnuInv_two_iter }⟩

end NakayamaRadford

/-! ## Section 4: Twisted Modules, Frobenius Hom-Duality, and Indecomposable Projective Top Uniqueness -/

section RepresentationTheory

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- Wrapper type representing the left `A`-module `M` twisted by an algebra automorphism `φ : A ≃ₐ[K] A`:
`a • of m := of (φ a • m)`. -/
structure Twist (φ : A ≃ₐ[K] A) (M : Type) where
  val : M

namespace Twist

variable {φ ψ : A ≃ₐ[K] A} {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

instance : AddCommGroup (Twist φ M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg Twist.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg Twist.mk (zero_add x.val)
  add_zero x := congrArg Twist.mk (add_zero x.val)
  neg_add_cancel x := congrArg Twist.mk (neg_add_cancel x.val)
  add_comm x y := congrArg Twist.mk (add_comm x.val y.val)
  nsmul_zero x := congrArg Twist.mk (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := congrArg Twist.mk (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := congrArg Twist.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := congrArg Twist.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg Twist.mk (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg x y := congrArg Twist.mk (sub_eq_add_neg x.val y.val)

instance : Module A (Twist φ M) where
  smul a x := ⟨φ a • x.val⟩
  one_smul x := congrArg Twist.mk (by change φ 1 • x.val = x.val; simp)
  mul_smul a b x := congrArg Twist.mk (by
    change φ (a * b) • x.val = φ a • (φ b • x.val); rw [map_mul, mul_smul])
  smul_zero a := congrArg Twist.mk (smul_zero _)
  smul_add a x y := congrArg Twist.mk (smul_add _ _ _)
  add_smul a b x := congrArg Twist.mk (by
    change φ (a + b) • x.val = φ a • x.val + φ b • x.val; rw [map_add, add_smul])
  zero_smul x := congrArg Twist.mk (by change φ 0 • x.val = 0; simp)

lemma isSimple (hM : IsSimpleModule A M) : IsSimpleModule A (Twist φ M) := by
  letI : IsSimpleModule A M := hM
  let e : Submodule A (Twist φ M) ≃o Submodule A M :=
    { toFun := fun S =>
        { carrier := {m | Twist.mk m ∈ S}
          add_mem' := fun hx hy => S.add_mem hx hy
          zero_mem' := S.zero_mem
          smul_mem' := fun a m hm => by
            have h := S.smul_mem (φ.symm a) hm
            simpa [show (φ.symm a • Twist.mk (φ := φ) m) = Twist.mk (a • m) by
              change Twist.mk (φ (φ.symm a) • m) = _; simp] using h }
      invFun := fun T =>
        { carrier := {x | x.val ∈ T}
          add_mem' := fun hx hy => T.add_mem hx hy
          zero_mem' := T.zero_mem
          smul_mem' := fun a x hx => T.smul_mem (φ a) hx }
      left_inv := fun S => by ext ⟨x⟩; rfl
      right_inv := fun T => by ext x; rfl
      map_rel_iff' := fun {S₁ S₂} => by
        constructor
        · intro h ⟨x⟩ hx; exact h hx
        · intro h x hx; exact h hx }
  rw [isSimpleModule_iff]
  exact e.isSimpleOrder_iff.mpr inferInstance

def congr (e : M ≃ₗ[A] N) : Twist φ M ≃ₗ[A] Twist φ N where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := congrArg Twist.mk (e.symm_apply_apply x.val)
  right_inv y := congrArg Twist.mk (e.apply_symm_apply y.val)
  map_add' x y := congrArg Twist.mk (map_add e x.val y.val)
  map_smul' a x := congrArg Twist.mk (map_smul e (φ a) x.val)

def comp : Twist φ (Twist ψ M) ≃ₗ[A] Twist (φ.trans ψ) M where
  toFun x := ⟨x.val.val⟩
  invFun y := ⟨⟨y.val⟩⟩
  left_inv x := by cases x with | mk v => cases v; rfl
  right_inv y := by cases y; rfl
  map_add' x y := by cases x with | mk u => cases y with | mk v => cases u; cases v; rfl
  map_smul' a x := by cases x with | mk v => cases v; rfl

def refl : M ≃ₗ[A] Twist (AlgEquiv.refl : A ≃ₐ[K] A) M where
  toFun m := ⟨m⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ofInner (u : Aˣ) (hφ : ∀ a : A, φ a = (u : A) * a * ((u⁻¹ : Aˣ) : A)) : M ≃ₗ[A] Twist φ M where
  toFun m := ⟨(u : A) • m⟩
  invFun x := ((u⁻¹ : Aˣ) : A) • x.val
  left_inv m := by
    change ((u⁻¹ : Aˣ) : A) • ((u : A) • m) = m
    rw [← mul_smul, Units.inv_mul, one_smul]
  right_inv x := congrArg Twist.mk (by
    change (u : A) • (((u⁻¹ : Aˣ) : A) • x.val) = x.val
    rw [← mul_smul, Units.mul_inv, one_smul])
  map_add' m₁ m₂ := congrArg Twist.mk (smul_add (u : A) m₁ m₂)
  map_smul' a m := congrArg Twist.mk (by
    change (u : A) • (a • m) = φ a • ((u : A) • m)
    rw [hφ a, ← mul_smul, ← mul_smul, mul_assoc, mul_assoc, Units.inv_mul, mul_one])

end Twist

/-- Frobenius Hom-duality: if `lam` is a nondegenerate Nakayama form with `lam (z * h) = lam (νInv h * z)`,
and `P` is finitely generated projective over `A`, then any nonzero `g : M →ₗ[A] P` induces a
nonzero `f : P →ₗ[A] Twist νInv M`. -/
lemma frobenius_hom_duality
    (lam : Module.Dual K A)
    (hnondeg : ∀ a : A, (∀ b : A, lam (a * b) = 0) → a = 0)
    (nuInv : A ≃ₐ[K] A)
    (hnak : ∀ z h : A, lam (z * h) = lam (nuInv h * z))
    {P M : Type} [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup M] [Module A M]
    (g : M →ₗ[A] P) (hg : g ≠ 0) :
    ∃ f : P →ₗ[A] Twist nuInv M, f ≠ 0 := by
  -- Express `P` as a direct summand of `Fin m → A`
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := P)
  let m : ℕ := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let π : (Fin m → A) →ₗ[A] P :=
    { toFun := fun v => ∑ i, v i • (e i : P)
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [mul_smul, Finset.smul_sum] }
  have hπ_surj : Function.Surjective π := by
    intro p
    have hp : p ∈ Submodule.span A (s : Set P) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hp
    obtain ⟨l, rfl⟩ := hp
    refine ⟨fun i => l (e i), ?_⟩
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
    have hsum : l.sum (fun i a => a • (i : P)) = ∑ x : s, l x • (x : P) :=
      Finsupp.sum_fintype l (fun i a => a • (i : P)) (fun _ => zero_smul _ _)
    rw [hsum]
    exact Fintype.sum_equiv e (fun i => l (e i) • (e i : P)) (fun x => l x • (x : P)) (fun _ => rfl)
  obtain ⟨ι, hπι⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  -- Define the pairing `pair g' f' = ∑ i, lam ((g' (f' (Pi.single i 1)).val) i)`
  let pair : (M →ₗ[A] (Fin m → A)) → ((Fin m → A) →ₗ[A] Twist nuInv M) → K :=
    fun g' f' => ∑ i, lam ((g' (f' (Pi.single i (1 : A))).val) i)
  -- Naturality of `pair` for any `A`-linear endomorphism `T` of `Fin m → A`
  have hnat : ∀ (T : (Fin m → A) →ₗ[A] (Fin m → A))
      (g' : M →ₗ[A] (Fin m → A)) (f' : (Fin m → A) →ₗ[A] Twist nuInv M),
      pair (T.comp g') f' = pair g' (f'.comp T) := by
    intro T g' f'
    have hT : ∀ v : Fin m → A, T v = ∑ i, v i • T (Pi.single i 1) := by
      intro v
      have hv : v = ∑ i, v i • Pi.single i (1 : A) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    simp only [pair, LinearMap.comp_apply]
    have hL : ∑ j, lam (T (g' (f' (Pi.single j 1)).val) j) =
        ∑ j, ∑ i, lam ((g' (f' (Pi.single j 1)).val) i * T (Pi.single i 1) j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT (g' (f' (Pi.single j 1)).val), Finset.sum_apply, map_sum]
      rfl
    have hR : ∑ i, lam ((g' (f' (T (Pi.single i 1))).val) i) =
        ∑ i, ∑ j, lam (nuInv (T (Pi.single i 1) j) * (g' (f' (Pi.single j 1)).val) i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hTi : T (Pi.single i 1) = ∑ j, T (Pi.single i 1) j • Pi.single j (1 : A) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hTi]
      rw [map_sum]
      simp only [map_smul]
      have hval : (∑ j, T (Pi.single i 1) j • f' (Pi.single j 1)).val =
          ∑ j, nuInv (T (Pi.single i 1) j) • (f' (Pi.single j 1)).val := by
        clear hL hTi
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => rfl
        | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
          exact congrArg₂ (· + ·) rfl ih
      rw [hval, map_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]; rfl
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact hnak _ _
  -- Since `g ≠ 0`, `ι ∘ₗ g ≠ 0`
  have hig_ne : ι.comp g ≠ 0 := by
    intro h0
    apply hg
    calc g = LinearMap.id.comp g := (LinearMap.id_comp g).symm
      _ = (π.comp ι).comp g := by rw [hπι]
      _ = π.comp (ι.comp g) := LinearMap.comp_assoc _ _ _
      _ = 0 := by rw [h0, LinearMap.comp_zero]
  -- Pick `m₀` and `i₀` with `a := (ι (g m₀)) i₀ ≠ 0`
  have hex : ∃ (m₀ : M) (i₀ : Fin m), (ι (g m₀)) i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hig_ne
    ext x i
    exact h x i
  obtain ⟨m₀, i₀, ha_ne⟩ := hex
  have hy_ex : ∃ b : A, lam (nuInv b * (ι (g m₀)) i₀) ≠ 0 := by
    by_contra h
    push_neg at h
    apply ha_ne
    apply hnondeg
    intro b
    rw [hnak]
    exact h b
  obtain ⟨b, hb_ne⟩ := hy_ex
  let f₀ : (Fin m → A) →ₗ[A] Twist nuInv M :=
    { toFun := fun v => v i₀ • Twist.mk (nuInv b • m₀)
      map_add' := fun v w => by simp [add_smul]
      map_smul' := fun r v => by simp [mul_smul] }
  have hpair_ne : pair (ι.comp g) f₀ ≠ 0 := by
    have hval : pair (ι.comp g) f₀ = lam (nuInv b * (ι (g m₀)) i₀) := by
      simp only [pair, LinearMap.comp_apply, f₀, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i₀]
      · simp only [Pi.single_eq_same, one_smul]
        rw [map_smul, map_smul]; rfl
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj.symm, zero_smul]
        change lam (ι (g 0) j) = 0
        simp
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hval]
    exact hb_ne
  -- Set `f := f₀ ∘ₗ ι : P →ₗ[A] Twist nuInv M`!
  refine ⟨f₀.comp ι, ?_⟩
  intro hf0
  apply hpair_ne
  have hT : (ι.comp π).comp (ι.comp g) = ι.comp g := by
    ext x i
    simp only [LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun hπι (g x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
  have hcomp0 : f₀.comp (ι.comp π) = 0 := by
    rw [← LinearMap.comp_assoc, hf0, LinearMap.zero_comp]
  rw [← hT, hnat (ι.comp π) (ι.comp g) f₀, hcomp0]
  simp only [pair, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by change lam (ι (g 0) i) = 0; simp

/-- Fitting's lemma consequence: a finitely generated indecomposable projective `A`-module over a
finite-dimensional `K`-algebra has at most one simple quotient up to isomorphism. -/
lemma simple_quotient_unique_of_indecomposable_projective [FiniteDimensional K A]
    {P X Y : Type} [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (hP_indec : OMA.S_mo_277013.IsIndecomposable A P)
    [AddCommGroup X] [Module A X] (hX : IsSimpleModule A X)
    [AddCommGroup Y] [Module A Y] (hY : IsSimpleModule A Y)
    (f : P →ₗ[A] X) (hf : f ≠ 0) (f' : P →ₗ[A] Y) (hf' : f' ≠ 0) :
    Nonempty (X ≃ₗ[A] Y) := by
  haveI : IsSimpleModule A X := hX
  haveI : IsSimpleModule A Y := hY
  by_contra hnot
  -- Both `f` and `f'` are surjective since `X, Y` are simple and `f, f' ≠ 0`
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range f) with hbot | htop
    · exfalso; apply hf; ext p
      have : f p ∈ (⊥ : Submodule A X) := hbot ▸ ⟨p, rfl⟩
      simpa using this
    · exact htop
  have hf'_surj : Function.Surjective f' := by
    rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range f') with hbot | htop
    · exfalso; apply hf'; ext p
      have : f' p ∈ (⊥ : Submodule A Y) := hbot ▸ ⟨p, rfl⟩
      simpa using this
    · exact htop
  -- Product map `fg : P →ₗ[A] X × Y` is surjective (otherwise `X ≃ₗ[A] Y`)
  let fg : P →ₗ[A] X × Y := f.prod f'
  have hfg_surj : Function.Surjective fg := by
    -- Show `∀ y : Y, (0, y) ∈ range fg`!
    let K_sub : Submodule A Y :=
      { carrier := {y | ((0 : X), y) ∈ LinearMap.range fg}
        add_mem' := fun {y₁ y₂} ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
          ⟨p₁ + p₂, by simp [map_add, hp₁, hp₂]⟩
        zero_mem' := ⟨0, by simp [map_zero]; rfl⟩
        smul_mem' := fun a {y} ⟨p, hp⟩ =>
          ⟨a • p, by simp [map_smul, hp]⟩ }
    have hK_top : K_sub = ⊤ := by
      rcases eq_bot_or_eq_top K_sub with hbot | htop
      · exfalso
        -- Then `fst : range fg → X` is injective AND surjective, giving `X ≃ₗ[A] range fg → Y`!
        let p₁ : LinearMap.range fg →ₗ[A] X := (LinearMap.fst A X Y).comp (LinearMap.range fg).subtype
        let p₂ : LinearMap.range fg →ₗ[A] Y := (LinearMap.snd A X Y).comp (LinearMap.range fg).subtype
        have hp₁_bij : Function.Bijective p₁ := by
          constructor
          · intro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
            have hx : x₁ = x₂ := heq
            have hdiff : ((0 : X), y₁ - y₂) ∈ LinearMap.range fg := by
              have hsub := Submodule.sub_mem _ h₁ h₂
              simpa [hx] using hsub
            have hy0 : y₁ - y₂ ∈ (⊥ : Submodule A Y) := hbot ▸ hdiff
            have hy : y₁ = y₂ := sub_eq_zero.mp (by simpa using hy0)
            exact Subtype.ext (Prod.ext hx hy)
          · intro x
            obtain ⟨p, rfl⟩ := hf_surj x
            exact ⟨⟨fg p, p, rfl⟩, rfl⟩
        let e₁ : LinearMap.range fg ≃ₗ[A] X := LinearEquiv.ofBijective p₁ hp₁_bij
        let φ : X →ₗ[A] Y := p₂.comp e₁.symm.toLinearMap
        have hφ_ne : φ ≠ 0 := by
          intro h0
          apply hf'
          ext p
          have h1 := LinearMap.congr_fun h0 (f p)
          have h2 : e₁.symm (f p) = ⟨fg p, p, rfl⟩ := by
            apply e₁.injective; simp [e₁, p₁, fg]
          simpa [φ, h2, p₂, fg] using h1
        have hφ_inj : Function.Injective φ := by
          rw [← LinearMap.ker_eq_bot]
          rcases eq_bot_or_eq_top (LinearMap.ker φ) with h | h
          · exact h
          · exfalso; apply hφ_ne; ext x
            have : x ∈ LinearMap.ker φ := h ▸ trivial
            exact this
        have hφ_surj : Function.Surjective φ := by
          rw [← LinearMap.range_eq_top]
          rcases eq_bot_or_eq_top (LinearMap.range φ) with h | h
          · exfalso; apply hφ_ne; ext x
            have : φ x ∈ (⊥ : Submodule A Y) := h ▸ ⟨x, rfl⟩
            simpa using this
          · exact h
        exact hnot ⟨LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩
      · exact htop
    intro ⟨x, y⟩
    obtain ⟨p₁, hp₁⟩ := hf_surj x
    have hmem : y - f' p₁ ∈ K_sub := hK_top ▸ trivial
    obtain ⟨p₂, hp₂⟩ := hmem
    refine ⟨p₁ + p₂, ?_⟩
    have h2x : f p₂ = 0 := congrArg Prod.fst hp₂
    have h2y : f' p₂ = y - f' p₁ := congrArg Prod.snd hp₂
    exact Prod.ext (by simp [fg, hp₁, h2x]) (by simp [fg, h2y])
  -- Lift `(f, 0) : P → X × Y` through the surjection `fg : P → X × Y` via projectivity of `P`
  obtain ⟨u, hu⟩ := Module.projective_lifting_property fg (f.prod (0 : P →ₗ[A] Y)) hfg_surj
  have hfu : f.comp u = f := by
    ext p; exact congrArg Prod.fst (LinearMap.congr_fun hu p)
  have hf'u : f'.comp u = 0 := by
    ext p; exact congrArg Prod.snd (LinearMap.congr_fun hu p)
  -- Equip `P` with a `K`-module structure via `algebraMap K A` so `FiniteDimensional K P` holds!
  letI : Module K P := Module.compHom P (algebraMap K A)
  haveI : IsScalarTower K A P :=
    ⟨fun c a p => by
      change (c • a) • p = algebraMap K A c • (a • p)
      rw [← mul_smul, Algebra.smul_def]⟩
  haveI : FiniteDimensional K P := Module.Finite.trans A P
  -- Apply Fitting's lemma `LinearMap.isCompl_iSup_ker_pow_iInf_range_pow` to `u` over `K`!
  let uK : P →ₗ[K] P := u.restrictScalars K
  have hpow_apply : ∀ (n : ℕ) (p : P), (uK ^ n) p = (u ^ n) p := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      simp only [pow_succ', Module.End.mul_apply, ih]
      rfl
  have hcomplK : IsCompl (⨆ n : ℕ, LinearMap.ker (uK ^ n)) (⨅ n : ℕ, LinearMap.range (uK ^ n)) :=
    LinearMap.isCompl_iSup_ker_pow_iInf_range_pow uK
  -- Lift `IsCompl` to `A`-submodules `N₁ := ⨆ n, ker (u ^ n)` and `N₂ := ⨅ n, range (u ^ n)`!
  let N₁ : Submodule A P := ⨆ n : ℕ, LinearMap.ker (u ^ n)
  let N₂ : Submodule A P := ⨅ n : ℕ, LinearMap.range (u ^ n)
  have hmem₁ : ∀ p : P, p ∈ N₁ ↔ p ∈ ⨆ n : ℕ, LinearMap.ker (uK ^ n) := by
    intro p
    have hdir : Directed (· ≤ ·) (fun n : ℕ => LinearMap.ker (u ^ n)) := by
      intro m n; refine ⟨max m n, ?_, ?_⟩
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
    have hdirK : Directed (· ≤ ·) (fun n : ℕ => LinearMap.ker (uK ^ n)) := by
      intro m n; refine ⟨max m n, ?_, ?_⟩
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
    rw [Submodule.mem_iSup_of_directed _ hdir, Submodule.mem_iSup_of_directed _ hdirK]
    simp only [LinearMap.mem_ker, hpow_apply]
  have hmem₂ : ∀ p : P, p ∈ N₂ ↔ p ∈ ⨅ n : ℕ, LinearMap.range (uK ^ n) := by
    intro p
    simp only [N₂, Submodule.mem_iInf, LinearMap.mem_range, hpow_apply]
  have hcomplA : IsCompl N₁ N₂ := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro p ⟨hp₁, hp₂⟩
      have h0 : p ∈ (⨆ n, LinearMap.ker (uK ^ n)) ⊓ (⨅ n, LinearMap.range (uK ^ n)) :=
        ⟨(hmem₁ p).mp hp₁, (hmem₂ p).mp hp₂⟩
      rw [hcomplK.inf_eq_bot] at h0
      exact h0
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      have hp : p ∈ (⨆ n, LinearMap.ker (uK ^ n)) ⊔ (⨅ n, LinearMap.range (uK ^ n)) := by
        rw [hcomplK.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hp ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := hp
      exact ⟨x, (hmem₁ x).mpr hx, y, (hmem₂ y).mpr hy, rfl⟩
  -- Indecomposability of `P`: either `N₁ = ⊥` or `N₂ = ⊥`
  rcases hP_indec.2 N₁ N₂ hcomplA with h1 | h2
  · -- Case 1: `N₁ = ⊥`, so `ker u = ⊥`, so `uK` is injective, hence surjective (finite dim)!
    have hu_inj : Function.Injective uK := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro p hp
      have hp1 : p ∈ N₁ := le_iSup (fun n : ℕ => LinearMap.ker (u ^ n)) 1 (by
        rw [LinearMap.mem_ker, pow_one]; exact hp)
      rw [h1] at hp1
      exact hp1
    have hu_surj : Function.Surjective uK := LinearMap.surjective_of_injective hu_inj
    apply hf'
    ext p
    obtain ⟨q, rfl⟩ := hu_surj p
    exact LinearMap.congr_fun hf'u q
  · -- Case 2: `N₂ = ⊥`, so `N₁ = ⊤`, so every `p` is killed by some `u^n` — contradicting `f (u^n p) = f p`!
    have hN₁_top : N₁ = ⊤ := by
      have := hcomplA.sup_eq_top; rw [h2, sup_bot_eq] at this; exact this
    have hfu_pow : ∀ (n : ℕ) (p : P), f ((u ^ n) p) = f p := by
      intro n
      induction n with
      | zero => intro p; rfl
      | succ n ih =>
        intro p
        rw [pow_succ', Module.End.mul_apply, ← LinearMap.comp_apply, hfu, ih]
    apply hf
    ext p
    have hp1 : p ∈ ⨆ n : ℕ, LinearMap.ker (uK ^ n) := (hmem₁ p).mp (hN₁_top ▸ trivial)
    have hdirK : Directed (· ≤ ·) (fun n : ℕ => LinearMap.ker (uK ^ n)) := by
      intro m n; refine ⟨max m n, ?_, ?_⟩
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
    rw [Submodule.mem_iSup_of_directed _ hdirK] at hp1
    obtain ⟨n, hn⟩ := hp1
    rw [LinearMap.mem_ker, hpow_apply] at hn
    rw [← hfu_pow n p, hn, map_zero]; rfl

end RepresentationTheory

/-! ## Section 5: Cycle-Length Obstruction and Disproof of MO 277013 -/

section MainDisproof

variable {K A : Type} [Field K] [Ring A] [HopfAlgebra K A]

/-- The 1-dimensional trivial left `A`-module `K_ε` defined by the counit `counit : A → K`. -/
structure TrivMod (K A : Type) where
  val : K

namespace TrivMod

instance : AddCommGroup (TrivMod K A) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg TrivMod.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg TrivMod.mk (zero_add x.val)
  add_zero x := congrArg TrivMod.mk (add_zero x.val)
  neg_add_cancel x := congrArg TrivMod.mk (neg_add_cancel x.val)
  add_comm x y := congrArg TrivMod.mk (add_comm x.val y.val)
  nsmul_zero x := congrArg TrivMod.mk (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := congrArg TrivMod.mk (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := congrArg TrivMod.mk (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := congrArg TrivMod.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg TrivMod.mk (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg x y := congrArg TrivMod.mk (sub_eq_add_neg x.val y.val)

instance : Module A (TrivMod K A) where
  smul a x := ⟨counit (R := K) a * x.val⟩
  one_smul x := congrArg TrivMod.mk (by change counit (R := K) 1 * x.val = x.val; simp)
  mul_smul a b x := congrArg TrivMod.mk (by
    change counit (R := K) (a * b) * x.val = counit (R := K) a * (counit (R := K) b * x.val)
    rw [Bialgebra.counit_mul, mul_assoc])
  smul_zero a := congrArg TrivMod.mk (mul_zero _)
  smul_add a x y := congrArg TrivMod.mk (mul_add _ _ _)
  add_smul a b x := congrArg TrivMod.mk (by
    change counit (R := K) (a + b) * x.val = counit (R := K) a * x.val + counit (R := K) b * x.val
    rw [map_add, add_mul])
  zero_smul x := congrArg TrivMod.mk (by change counit (R := K) 0 * x.val = 0; simp)

lemma isSimple : IsSimpleModule A (TrivMod K A) := by
  rw [isSimpleModule_iff]
  have hne : (⊥ : Submodule A (TrivMod K A)) ≠ ⊤ := by
    intro h
    have hmem : (⟨1⟩ : TrivMod K A) ∈ (⊥ : Submodule A (TrivMod K A)) := h ▸ trivial
    have h0 : (⟨1⟩ : TrivMod K A) = ⟨0⟩ := hmem
    exact one_ne_zero (congrArg TrivMod.val h0)
  haveI : Nontrivial (Submodule A (TrivMod K A)) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases hS : S = ⊥
  · left; exact hS
  · right
    rw [eq_top_iff]
    have hex : ∃ x ∈ S, x ≠ (0 : TrivMod K A) := by
      by_contra h; push Not at h; apply hS; ext x
      exact ⟨fun hx => h x hx, fun hx => (show x = 0 from hx) ▸ S.zero_mem⟩
    obtain ⟨⟨c⟩, hcS, hcne⟩ := hex
    have hc0 : c ≠ 0 := fun h => hcne (by subst h; rfl)
    intro ⟨y⟩ _
    have hsm := S.smul_mem (algebraMap K A (y * c⁻¹)) hcS
    have hval : (algebraMap K A (y * c⁻¹) • (⟨c⟩ : TrivMod K A)) = ⟨y⟩ := by
      change TrivMod.mk (counit (R := K) (algebraMap K A (y * c⁻¹)) * c) = ⟨y⟩
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one,
        mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    rw [hval] at hsm
    exact hsm

end TrivMod

/-- **Key Theorem**: For any finite-dimensional Hopf algebra `A` over a field `K` with Nakayama
permutation `σ` on `Fin n`, there is an index `i₀ : Fin n` (the trivial module `K_ε`) such that
whenever `σ^[k] i₀ = i₀`, we have `σ^[2 * k] j = j` for every `j : Fin n`. -/
theorem hopf_nakayama_cycle_constraint [FiniteDimensional K A] [Nontrivial A]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (hN : OMA.S_mo_277013.HasNakayamaPerm A n σ) :
    ∃ i₀ : Fin n, ∀ k : ℕ, σ^[k] i₀ = i₀ → ∀ j : Fin n, σ^[2 * k] j = j := by
  obtain ⟨S, P, hS_simp, hS_inj, hS_ex, hP_prop, hP_top, hP_soc⟩ := hN
  obtain ⟨D⟩ := exists_hopfNakayamaData (K := K) (A := A)
  -- Step 1: For every `i : Fin n`, `S i ≃ₗ[A] Twist D.nuInv (S (σ i))`
  have htwist_one : ∀ i : Fin n, Nonempty (S i ≃ₗ[A] Twist D.nuInv (S (σ i))) := by
    intro i
    obtain ⟨hPfin, hPproj, hPindec⟩ := hP_prop i
    obtain ⟨f, hf⟩ := hP_top i
    obtain ⟨g, hg⟩ := hP_soc i
    haveI : Module.Finite A (P i) := hPfin
    haveI : Module.Projective A (P i) := hPproj
    obtain ⟨f', hf'⟩ := frobenius_hom_duality D.lam D.lam_nondeg D.nuInv D.lam_nakayama g hg
    exact simple_quotient_unique_of_indecomposable_projective (K := K)
      hPindec (hS_simp i) (Twist.isSimple (hS_simp (σ i))) f hf f' hf'
  -- Step 2: By induction on `r : ℕ`, `S i ≃ₗ[A] Twist (D.nuInv ^ r) (S (σ^[r] i))`
  have htwist_iter : ∀ (r : ℕ) (i : Fin n), Nonempty (S i ≃ₗ[A] Twist (D.nuInv ^ r) (S (σ^[r] i))) := by
    intro r
    induction r with
    | zero =>
      intro i
      exact ⟨Twist.refl⟩
    | succ r ih =>
      intro i
      obtain ⟨e1⟩ := ih i
      obtain ⟨e2⟩ := htwist_one (σ^[r] i)
      have heq : (D.nuInv ^ r).trans D.nuInv = D.nuInv ^ (r + 1) := by
        ext a
        change D.nuInv ((D.nuInv ^ r) a) = (D.nuInv ^ (r + 1)) a
        rw [pow_succ']
        rfl
      have h3 : Twist (D.nuInv ^ r) (Twist D.nuInv (S (σ (σ^[r] i)))) ≃ₗ[A]
          Twist (D.nuInv ^ (r + 1)) (S (σ^[r + 1] i)) := by
        rw [Function.iterate_succ_apply', ← heq]
        exact Twist.comp
      exact ⟨e1.trans ((Twist.congr e2).trans h3)⟩
  -- Helper: `(D.nuInv ^ r) a = D.nuInv^[r] a`
  have hpow_eq_iter : ∀ (r : ℕ) (a : A), (D.nuInv ^ r) a = D.nuInv^[r] a := by
    intro r
    induction r with
    | zero => intro a; rfl
    | succ r ih =>
      intro a
      rw [pow_succ', Function.iterate_succ_apply']
      change D.nuInv ((D.nuInv ^ r) a) = D.nuInv (D.nuInv^[r] a)
      rw [ih]
  -- Step 3: Locate the trivial module `TrivMod K A` among `S i`
  obtain ⟨i₀, ⟨e₀⟩⟩ := hS_ex (ModuleCat.of A (TrivMod K A)) TrivMod.isSimple
  refine ⟨i₀, fun k hk j => ?_⟩
  -- Step 4: Deduce `convPow D.alpha k = counit` from `σ^[k] i₀ = i₀`
  obtain ⟨ek⟩ := htwist_iter k i₀
  rw [hk] at ek
  let etriv : TrivMod K A ≃ₗ[A] Twist (D.nuInv ^ k) (TrivMod K A) :=
    e₀.trans (ek.trans (Twist.congr e₀.symm))
  have halpha_k : ∀ h : A, convPow D.alpha k h = counit (R := K) h := by
    intro h
    set c : K := (etriv ⟨1⟩).val.val
    have hc_ne : c ≠ 0 := by
      intro h0
      have hmk : etriv ⟨1⟩ = ⟨⟨0⟩⟩ := by
        cases h' : etriv ⟨1⟩ with | mk v => cases v with | mk x =>
          have : x = 0 := by simpa [c, h'] using h0
          subst this; rfl
      have h1 : (⟨1⟩ : TrivMod K A) = ⟨0⟩ := etriv.injective (hmk.trans (map_zero etriv).symm)
      exact one_ne_zero (congrArg TrivMod.val h1)
    have hmap := congrArg (fun x : Twist (D.nuInv ^ k) (TrivMod K A) => x.val.val)
      (etriv.map_smul h ⟨1⟩)
    -- LHS = `counit h * c`, RHS = `counit ((D.nuInv ^ k) h) * c`
    have hL : (etriv (h • (⟨1⟩ : TrivMod K A))).val.val = counit (R := K) h * c := by
      have hsm : h • (⟨1⟩ : TrivMod K A) = algebraMap K A (counit (R := K) h) • (⟨1⟩ : TrivMod K A) := by
        change TrivMod.mk (counit (R := K) h * 1) =
          TrivMod.mk (counit (R := K) (algebraMap K A (counit (R := K) h)) * 1)
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hsm, etriv.map_smul]
      change counit (R := K) ((D.nuInv ^ k) (algebraMap K A (counit (R := K) h))) * c = _
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one,
        smul_eq_mul, mul_one]
    have hR : (h • etriv ⟨1⟩).val.val = convPow D.alpha k h * c := by
      change counit (R := K) ((D.nuInv ^ k) h) * c = _
      rw [hpow_eq_iter, D.counit_nuInv_iter]
    rw [hL, hR] at hmap
    exact (mul_right_cancel₀ hc_ne hmap).symm
  -- Step 5: Therefore `D.nuInv ^ (2 * k)` is inner (conjugation by `D.g ^ k`)!
  have hinner : ∀ h : A, (D.nuInv ^ (2 * k)) h = ((D.g ^ k : Aˣ) : A) * h * (((D.g ^ k)⁻¹ : Aˣ) : A) := by
    intro h
    rw [hpow_eq_iter, D.nuInv_two_iter]
    have hconv_eq : (convPow D.alpha k).toLinearMap = counit (R := K) := by
      ext a; exact halpha_k a
    rw [hconv_eq, windR_counit, windL_counit]
    simp [inv_pow]
  -- Step 6: Hence `S j ≃ₗ[A] S (σ^[2 * k] j)`, so `j = σ^[2 * k] j`!
  obtain ⟨ej⟩ := htwist_iter (2 * k) j
  have e_inn : S (σ^[2 * k] j) ≃ₗ[A] Twist (D.nuInv ^ (2 * k)) (S (σ^[2 * k] j)) :=
    Twist.ofInner (D.g ^ k) hinner
  exact (hS_inj j (σ^[2 * k] j) ⟨ej.trans e_inn.symm⟩).symm

/-- Explicit permutation `(0 1 2)(3 4 5 6)` on `Fin 7` (cycle lengths 3 and 4). -/
def counterPerm : Equiv.Perm (Fin 7) where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨0, by omega⟩
    | ⟨3, _⟩ => ⟨4, by omega⟩
    | ⟨4, _⟩ => ⟨5, by omega⟩
    | ⟨5, _⟩ => ⟨6, by omega⟩
    | ⟨6, _⟩ => ⟨3, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨6, by omega⟩
    | ⟨4, _⟩ => ⟨3, by omega⟩
    | ⟨5, _⟩ => ⟨4, by omega⟩
    | ⟨6, _⟩ => ⟨5, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

end MainDisproof

end OMA.Disproof_mo_277013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277013.main) := by
  intro hmain
  obtain ⟨K, _, A, _, _, hfin, hconn, hN⟩ :=
    hmain 7 (by omega) OMA.Disproof_mo_277013.counterPerm
  haveI : FiniteDimensional K A := hfin
  haveI : Nontrivial A := hconn.1
  obtain ⟨i₀, hi₀⟩ := OMA.Disproof_mo_277013.hopf_nakayama_cycle_constraint
    (K := K) (A := A) 7 OMA.Disproof_mo_277013.counterPerm hN
  fin_cases i₀
  · have h := hi₀ 3 (by decide) ⟨3, by omega⟩; exact absurd h (by decide)
  · have h := hi₀ 3 (by decide) ⟨3, by omega⟩; exact absurd h (by decide)
  · have h := hi₀ 3 (by decide) ⟨3, by omega⟩; exact absurd h (by decide)
  · have h := hi₀ 4 (by decide) ⟨0, by omega⟩; exact absurd h (by decide)
  · have h := hi₀ 4 (by decide) ⟨0, by omega⟩; exact absurd h (by decide)
  · have h := hi₀ 4 (by decide) ⟨0, by omega⟩; exact absurd h (by decide)
  · have h := hi₀ 4 (by decide) ⟨0, by omega⟩; exact absurd h (by decide)

