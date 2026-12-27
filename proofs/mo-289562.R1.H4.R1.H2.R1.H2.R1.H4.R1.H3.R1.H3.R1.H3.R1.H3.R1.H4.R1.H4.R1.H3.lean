import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3`
(Central local-to-global principle at maximal ideals of the center):
If `T = Rᵐᵒᵖ` is left Noetherian, `C = Subring.center T`, and every central localization
`Localization.AtPrime 𝔪 ⊗[C] T` (for `𝔪.IsMaximal`) has left global dimension at most `d`,
then for any left ideal `J` of `T`, taking a `d`-th finitely generated syzygy `K` of `T ⧸ J` and
its projectivity obstruction `q₀ ∈ Q`, flatness of `Localization.AtPrime 𝔪` over `C` implies
`1 ⊗ₜ q₀ = 0` in `Localization.AtPrime 𝔪 ⊗[C] Q` for every maximal ideal `𝔪` of `C`.
Hence for every maximal ideal `𝔪` there exists `s ∉ 𝔪` with `s • q₀ = 0`, so the annihilator
ideal `{c : C | c • q₀ = 0}` equals `⊤`, giving `q₀ = 0`. Therefore `K` is projective over `T`
and `projDim T (T ⧸ J) ≤ d < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562
open scoped TensorProduct

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

section BaseChange

variable {T : Type} [Ring T]

lemma center_smul_comm {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    (t : T) (c : Subring.center T) (m : M) :
    t • (c • m) = c • (t • m) := by
  rw [← algebraMap_smul T c m, ← algebraMap_smul T c (t • m), smul_smul, smul_smul]
  have hc : t * (c : T) = (c : T) * t := Subring.mem_center_iff.mp c.2 t
  change (t * (c : T)) • m = ((c : T) * t) • m
  rw [hc]

def smulCommClass_center (M : Type) [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M] :
    SMulCommClass T (Subring.center T) M where
  smul_comm t c m := center_smul_comm t c m

structure BC (C' : Type) [CommRing C'] [Algebra (Subring.center T) C']
    (M : Type) [AddCommGroup M] [Module (Subring.center T) M] where
  val : C' ⊗[Subring.center T] M

namespace BC

variable {C' : Type} [CommRing C'] [Algebra (Subring.center T) C']

lemma ext {M : Type} [AddCommGroup M] [Module (Subring.center T) M]
    {x y : BC (T := T) C' M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroup (M : Type) [AddCommGroup M] [Module (Subring.center T) M] :
    AddCommGroup (BC (T := T) C' M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _)
  add_assoc x y z := ext (add_assoc _ _ _)
  zero_add x := ext (zero_add _)
  add_zero x := ext (add_zero _)
  neg_add_cancel x := ext (neg_add_cancel _)
  add_comm x y := ext (add_comm _ _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul _ _)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    push_cast
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

lemma val_zero {M : Type} [AddCommGroup M] [Module (Subring.center T) M] :
    (0 : BC (T := T) C' M).val = 0 := rfl

lemma val_add {M : Type} [AddCommGroup M] [Module (Subring.center T) M]
    (x y : BC (T := T) C' M) : (x + y).val = x.val + y.val := rfl

def tMulMap {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M] (t : T) :
    M →ₗ[Subring.center T] M where
  toFun m := t • m
  map_add' m₁ m₂ := smul_add t m₁ m₂
  map_smul' c m := by
    simp only [RingHom.id_apply]
    exact center_smul_comm t c m

noncomputable def act (M : Type) [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M] :
    (C' ⊗[Subring.center T] T) →ₗ[Subring.center T]
      ((C' ⊗[Subring.center T] M) →ₗ[Subring.center T] (C' ⊗[Subring.center T] M)) :=
  TensorProduct.lift
    { toFun := fun c' =>
        { toFun := fun t => TensorProduct.map (LinearMap.mulLeft (Subring.center T) c') (tMulMap t)
          map_add' := fun t₁ t₂ => by
            apply TensorProduct.ext'
            intro d' m
            simp [tMulMap, add_smul, TensorProduct.tmul_add]
          map_smul' := fun c t => by
            apply TensorProduct.ext'
            intro d' m
            simp only [RingHom.id_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
              LinearMap.smul_apply, tMulMap, LinearMap.coe_mk, AddHom.coe_mk]
            rw [smul_assoc, TensorProduct.tmul_smul] }
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext; intro t
        apply TensorProduct.ext'
        intro d' m
        simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun c c' => by
        apply LinearMap.ext; intro t
        apply TensorProduct.ext'
        intro d' m
        simp [smul_mul_assoc, TensorProduct.smul_tmul'] }

lemma act_tmul_tmul {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    (c' d' : C') (t : T) (m : M) :
    act (T := T) (C' := C') M (c' ⊗ₜ[Subring.center T] t) (d' ⊗ₜ[Subring.center T] m) =
      (c' * d') ⊗ₜ[Subring.center T] (t • m) := rfl

lemma act_one {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    (x : C' ⊗[Subring.center T] M) :
    act (T := T) (C' := C') M 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d' m =>
    change act M (1 ⊗ₜ[Subring.center T] (1 : T)) (d' ⊗ₜ[Subring.center T] m) = _
    rw [act_tmul_tmul, one_mul, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

lemma act_mul {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    (s₁ s₂ : C' ⊗[Subring.center T] T) (x : C' ⊗[Subring.center T] M) :
    act (T := T) (C' := C') M (s₁ * s₂) x =
      act (T := T) (C' := C') M s₁ (act (T := T) (C' := C') M s₂ x) := by
  induction s₁ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | tmul a₁ t₁ =>
    induction s₂ using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd =>
      rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hc, hd]
    | tmul a₂ t₂ =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | tmul d' m =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, act_tmul_tmul, act_tmul_tmul, act_tmul_tmul,
          mul_assoc, mul_smul]

noncomputable instance instModule (M : Type) [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M] :
    Module (C' ⊗[Subring.center T] T) (BC (T := T) C' M) where
  smul s x := ⟨act (T := T) (C' := C') M s x.val⟩
  one_smul x := ext (act_one x.val)
  mul_smul s₁ s₂ x := ext (act_mul s₁ s₂ x.val)
  smul_zero s := ext (map_zero _)
  smul_add s x y := ext (map_add _ _ _)
  add_smul s₁ s₂ x := ext (by
    change act (T := T) (C' := C') M (s₁ + s₂) x.val =
      act (T := T) (C' := C') M s₁ x.val + act (T := T) (C' := C') M s₂ x.val
    rw [map_add, LinearMap.add_apply])
  zero_smul x := ext (by
    change act (T := T) (C' := C') M 0 x.val = 0
    rw [map_zero, LinearMap.zero_apply])

noncomputable instance instCenterModule (M : Type) [AddCommGroup M]
    [Module (Subring.center T) M] :
    Module (Subring.center T) (BC (T := T) C' M) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul _ _)
  mul_smul c₁ c₂ x := ext (mul_smul _ _ _)
  smul_zero c := ext (smul_zero _)
  smul_add c x y := ext (smul_add _ _ _)
  add_smul c₁ c₂ x := ext (add_smul _ _ _)
  zero_smul x := ext (zero_smul _ _)

instance instSMulCommClass (M : Type) [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M] :
    SMulCommClass (C' ⊗[Subring.center T] T) (Subring.center T) (BC (T := T) C' M) where
  smul_comm s c x := ext (map_smul (act (T := T) (C' := C') M s) c x.val)

lemma smul_val {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    (s : C' ⊗[Subring.center T] T) (x : BC (T := T) C' M) :
    (s • x).val = act (T := T) (C' := C') M s x.val := rfl

lemma csmul_val {M : Type} [AddCommGroup M] [Module (Subring.center T) M]
    (c : Subring.center T) (x : BC (T := T) C' M) :
    (c • x).val = c • x.val := rfl

noncomputable def map {M N : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup N] [Module T N]
    [Module (Subring.center T) N] [IsScalarTower (Subring.center T) T N]
    (f : M →ₗ[T] N) :
    BC (T := T) C' M →ₗ[C' ⊗[Subring.center T] T] BC (T := T) C' N where
  toFun x := ⟨(f.restrictScalars (Subring.center T)).lTensor C' x.val⟩
  map_add' x y := ext (map_add _ _ _)
  map_smul' s x := by
    apply ext
    simp only [RingHom.id_apply, smul_val]
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a' t =>
      induction x.val using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul d' m =>
        rw [act_tmul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, act_tmul_tmul]
        simp [map_smul]

lemma map_mk_tmul {M N : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup N] [Module T N]
    [Module (Subring.center T) N] [IsScalarTower (Subring.center T) T N]
    (f : M →ₗ[T] N) (d' : C') (m : M) :
    map (C' := C') f ⟨d' ⊗ₜ[Subring.center T] m⟩ = ⟨d' ⊗ₜ[Subring.center T] f m⟩ := rfl

lemma map_surjective {M N : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup N] [Module T N]
    [Module (Subring.center T) N] [IsScalarTower (Subring.center T) T N]
    {f : M →ₗ[T] N} (hf : Function.Surjective f) :
    Function.Surjective (map (C' := C') f) := by
  rintro ⟨y⟩
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul d' n =>
    rcases hf n with ⟨m, rfl⟩
    exact ⟨⟨d' ⊗ₜ[Subring.center T] m⟩, rfl⟩
  | add u v hu hv =>
    rcases hu with ⟨x₁, hx₁⟩
    rcases hv with ⟨x₂, hx₂⟩
    refine ⟨x₁ + x₂, ext ?_⟩
    rw [map_add, val_add, congrArg BC.val hx₁, congrArg BC.val hx₂]

lemma map_exact [Module.Flat (Subring.center T) C']
    {M N P : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup N] [Module T N]
    [Module (Subring.center T) N] [IsScalarTower (Subring.center T) T N]
    [AddCommGroup P] [Module T P]
    [Module (Subring.center T) P] [IsScalarTower (Subring.center T) T P]
    {f : M →ₗ[T] N} {g : N →ₗ[T] P} (hfg : Function.Exact f g) :
    Function.Exact (map (C' := C') f) (map (C' := C') g) := by
  have hex := Module.Flat.lTensor_exact C'
    (f := f.restrictScalars (Subring.center T))
    (g := g.restrictScalars (Subring.center T)) hfg
  intro ⟨y⟩
  constructor
  · intro hy
    have hy' : (g.restrictScalars (Subring.center T)).lTensor C' y = 0 := congrArg BC.val hy
    rcases (hex y).mp hy' with ⟨x, hx⟩
    exact ⟨⟨x⟩, ext hx⟩
  · rintro ⟨⟨x⟩, hx⟩
    apply ext
    exact (hex y).mpr ⟨x, congrArg BC.val hx⟩

lemma map_injective [Module.Flat (Subring.center T) C']
    {M N : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup N] [Module T N]
    [Module (Subring.center T) N] [IsScalarTower (Subring.center T) T N]
    {f : M →ₗ[T] N} (hf : Function.Injective f) :
    Function.Injective (map (C' := C') f) := by
  have hinj : Function.Injective ((f.restrictScalars (Subring.center T)).lTensor C') :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  intro ⟨x⟩ ⟨y⟩ hxy
  exact ext (hinj (congrArg BC.val hxy))

noncomputable def piEquiv (r : ℕ) :
    BC (T := T) C' (Fin r → T) ≃ₗ[C' ⊗[Subring.center T] T]
      (Fin r → (C' ⊗[Subring.center T] T)) :=
  let S := C' ⊗[Subring.center T] T
  let fwd : (C' ⊗[Subring.center T] (Fin r → T)) →ₗ[Subring.center T] (Fin r → S) :=
    TensorProduct.lift
      { toFun := fun c' =>
          { toFun := fun v i => c' ⊗ₜ[Subring.center T] v i
            map_add' := fun v₁ v₂ => by ext i; simp [TensorProduct.tmul_add]
            map_smul' := fun c v => by ext i; simp [TensorProduct.tmul_smul] }
        map_add' := fun c₁ c₂ => by
          apply LinearMap.ext; intro v; ext i; simp [TensorProduct.add_tmul]
        map_smul' := fun c c' => by
          apply LinearMap.ext; intro v; ext i; simp [TensorProduct.smul_tmul'] }
  let bwd : (Fin r → S) → (C' ⊗[Subring.center T] (Fin r → T)) :=
    fun g => ∑ i : Fin r,
      ((LinearMap.single (Subring.center T) (fun _ : Fin r => T) i).lTensor C') (g i)
  { toFun := fun x => fwd x.val
    invFun := fun g => ⟨bwd g⟩
    map_add' := fun x y => map_add fwd x.val y.val
    map_smul' := fun s x => by
      simp only [RingHom.id_apply, smul_val]
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, add_smul, ha, hb]
      | tmul a' t =>
        induction x.val using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [map_add, smul_add, hu, hv]
        | tmul d' v =>
          ext i
          rw [act_tmul_tmul]
          change (a' * d') ⊗ₜ[Subring.center T] (t * v i) =
            (a' ⊗ₜ[Subring.center T] t) * (d' ⊗ₜ[Subring.center T] v i)
          exact (Algebra.TensorProduct.tmul_mul_tmul a' d' t (v i)).symm
    left_inv := fun ⟨x⟩ => by
      apply ext
      induction x using TensorProduct.induction_on with
      | zero => simp [bwd]
      | add u v hu hv =>
        simp only [bwd, map_add, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        rw [hu, hv]
      | tmul d' v =>
        simp only [bwd, fwd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.lTensor_tmul, LinearMap.single_apply]
        rw [← TensorProduct.tmul_sum]
        congr 1
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
    right_inv := fun g => by
      ext j
      simp only [bwd, map_sum]
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin r,
          fwd (((LinearMap.single (Subring.center T) (fun _ : Fin r => T) i).lTensor C') (g i)) j =
            if j = i then g i else 0 := by
        intro i
        induction g i using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv =>
          simp only [map_add, Pi.add_apply, hu, hv]
          split_ifs <;> simp
        | tmul d' t =>
          simp only [fwd, LinearMap.lTensor_tmul, LinearMap.single_apply,
            TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
          split_ifs <;> simp
      simp [hterm] }

lemma projective_pi (r : ℕ) :
    Projective (ModuleCat.of (C' ⊗[Subring.center T] T) (BC (T := T) C' (Fin r → T))) := by
  have hfree : Projective (ModuleCat.of (C' ⊗[Subring.center T] T)
      (Fin r → (C' ⊗[Subring.center T] T))) :=
    ModuleCat.projective_of_free (Pi.basisFun (C' ⊗[Subring.center T] T) (Fin r))
  exact Projective.of_iso (piEquiv (T := T) (C' := C') r).toModuleIso.symm hfree

noncomputable def phiPure {M Y : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    (c' : C') (φ : M →ₗ[T] Y) :
    BC (T := T) C' M →ₗ[C' ⊗[Subring.center T] T] BC (T := T) C' Y where
  toFun x := ⟨TensorProduct.map (LinearMap.mulLeft (Subring.center T) c')
    (φ.restrictScalars (Subring.center T)) x.val⟩
  map_add' x y := ext (map_add _ _ _)
  map_smul' s x := by
    apply ext
    simp only [RingHom.id_apply, smul_val]
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a' t =>
      induction x.val using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul d' m =>
        simp only [act_tmul_tmul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
          LinearMap.coe_restrictScalars, map_smul]
        rw [mul_left_comm]

lemma phiPure_val {M Y : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    (c' : C') (φ : M →ₗ[T] Y) (x : BC (T := T) C' M) :
    (phiPure (T := T) (C' := C') c' φ x).val =
      TensorProduct.map (LinearMap.mulLeft (Subring.center T) c')
        (φ.restrictScalars (Subring.center T)) x.val := rfl

noncomputable def phiMap (M Y : Type) [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    [SMulCommClass T (Subring.center T) Y] :
    (C' ⊗[Subring.center T] (M →ₗ[T] Y)) →ₗ[Subring.center T]
      (BC (T := T) C' M →ₗ[C' ⊗[Subring.center T] T] BC (T := T) C' Y) :=
  TensorProduct.lift
    { toFun := fun c' =>
        { toFun := fun φ => phiPure (T := T) (C' := C') c' φ
          map_add' := fun φ₁ φ₂ => by
            apply LinearMap.ext; rintro ⟨x⟩; apply ext
            rw [LinearMap.add_apply, val_add, phiPure_val, phiPure_val, phiPure_val]
            induction x using TensorProduct.induction_on with
            | zero => simp
            | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, add_add_add_comm]
            | tmul d' m =>
              simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply,
                LinearMap.coe_restrictScalars, LinearMap.add_apply, TensorProduct.tmul_add]
          map_smul' := fun c φ => by
            apply LinearMap.ext; rintro ⟨x⟩; apply ext
            rw [RingHom.id_apply, LinearMap.smul_apply, csmul_val, phiPure_val, phiPure_val]
            induction x using TensorProduct.induction_on with
            | zero => simp
            | add u v hu hv => rw [map_add, map_add, smul_add, hu, hv]
            | tmul d' m =>
              simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply,
                LinearMap.coe_restrictScalars, LinearMap.smul_apply, TensorProduct.tmul_smul] }
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext; intro φ; apply LinearMap.ext; rintro ⟨x⟩; apply ext
        rw [LinearMap.add_apply, LinearMap.add_apply, val_add]
        change (phiPure (T := T) (C' := C') (c₁ + c₂) φ ⟨x⟩).val =
          (phiPure (T := T) (C' := C') c₁ φ ⟨x⟩).val + (phiPure (T := T) (C' := C') c₂ φ ⟨x⟩).val
        rw [phiPure_val, phiPure_val, phiPure_val]
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, add_add_add_comm]
        | tmul d' m =>
          simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply,
            LinearMap.coe_restrictScalars, add_mul, TensorProduct.add_tmul]
      map_smul' := fun c c' => by
        apply LinearMap.ext; intro φ; apply LinearMap.ext; rintro ⟨x⟩; apply ext
        rw [RingHom.id_apply, LinearMap.smul_apply, LinearMap.smul_apply, csmul_val]
        change (phiPure (T := T) (C' := C') (c • c') φ ⟨x⟩).val =
          c • (phiPure (T := T) (C' := C') c' φ ⟨x⟩).val
        rw [phiPure_val, phiPure_val]
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, smul_add, hu, hv]
        | tmul d' m =>
          simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply,
            LinearMap.coe_restrictScalars, smul_mul_assoc, TensorProduct.smul_tmul'] }

lemma phiMap_tmul_mk {M Y : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    [SMulCommClass T (Subring.center T) Y]
    (c' d' : C') (φ : M →ₗ[T] Y) (m : M) :
    phiMap (T := T) (C' := C') M Y (c' ⊗ₜ[Subring.center T] φ)
      ⟨d' ⊗ₜ[Subring.center T] m⟩ = ⟨(c' * d') ⊗ₜ[Subring.center T] φ m⟩ := rfl

lemma phiMap_one_id {M : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [SMulCommClass T (Subring.center T) M] :
    phiMap (T := T) (C' := C') M M (1 ⊗ₜ[Subring.center T] LinearMap.id) = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨x⟩; apply ext
  induction x using TensorProduct.induction_on with
  | zero =>
    have h0 : (⟨0⟩ : BC (T := T) C' M) = 0 := rfl
    rw [h0, map_zero, LinearMap.id_apply]
  | add u v hu hv =>
    have h1 : (⟨u + v⟩ : BC (T := T) C' M) = ⟨u⟩ + ⟨v⟩ := rfl
    rw [h1, map_add, val_add, LinearMap.id_apply, val_add]
    rw [LinearMap.id_apply] at hu hv
    rw [hu, hv]
  | tmul d' m =>
    rw [phiMap_tmul_mk, one_mul, LinearMap.id_apply, LinearMap.id_apply]

def precomp {M₁ M₂ Y : Type} [AddCommGroup M₁] [Module T M₁]
    [AddCommGroup M₂] [Module T M₂] [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [SMulCommClass T (Subring.center T) Y]
    (f : M₁ →ₗ[T] M₂) : (M₂ →ₗ[T] Y) →ₗ[Subring.center T] (M₁ →ₗ[T] Y) where
  toFun φ := φ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def postcomp {M Y₁ Y₂ : Type} [AddCommGroup M] [Module T M]
    [AddCommGroup Y₁] [Module T Y₁] [Module (Subring.center T) Y₁]
    [IsScalarTower (Subring.center T) T Y₁] [SMulCommClass T (Subring.center T) Y₁]
    [AddCommGroup Y₂] [Module T Y₂] [Module (Subring.center T) Y₂]
    [IsScalarTower (Subring.center T) T Y₂] [SMulCommClass T (Subring.center T) Y₂]
    (p : Y₁ →ₗ[T] Y₂) : (M →ₗ[T] Y₁) →ₗ[Subring.center T] (M →ₗ[T] Y₂) where
  toFun φ := p.comp φ
  map_add' _ _ := by apply LinearMap.ext; intro m; simp
  map_smul' c φ := by
    apply LinearMap.ext; intro m
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul T c (φ m), ← algebraMap_smul T c (p (φ m)), map_smul]

lemma phiMap_precomp {M₁ M₂ Y : Type} [AddCommGroup M₁] [Module T M₁]
    [Module (Subring.center T) M₁] [IsScalarTower (Subring.center T) T M₁]
    [AddCommGroup M₂] [Module T M₂]
    [Module (Subring.center T) M₂] [IsScalarTower (Subring.center T) T M₂]
    [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    [SMulCommClass T (Subring.center T) Y]
    (f : M₁ →ₗ[T] M₂) (u : C' ⊗[Subring.center T] (M₂ →ₗ[T] Y)) :
    phiMap (T := T) (C' := C') M₁ Y ((precomp f).lTensor C' u) =
      (phiMap (T := T) (C' := C') M₂ Y u).comp (map (C' := C') f) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.add_comp]
  | tmul c' φ =>
    apply LinearMap.ext; rintro ⟨x⟩; apply ext
    induction x using TensorProduct.induction_on with
    | zero =>
      have h0 : (⟨0⟩ : BC (T := T) C' M₁) = 0 := rfl
      rw [h0, map_zero, map_zero]
    | add v₁ v₂ hv₁ hv₂ =>
      have h1 : (⟨v₁ + v₂⟩ : BC (T := T) C' M₁) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      rw [h1, map_add, map_add, val_add, val_add, hv₁, hv₂]
    | tmul d' m =>
      simp only [LinearMap.lTensor_tmul, precomp, LinearMap.coe_mk, AddHom.coe_mk,
        phiMap_tmul_mk, LinearMap.comp_apply, map_mk_tmul]

lemma phiMap_postcomp {M Y₁ Y₂ : Type} [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [AddCommGroup Y₁] [Module T Y₁] [Module (Subring.center T) Y₁]
    [IsScalarTower (Subring.center T) T Y₁] [SMulCommClass T (Subring.center T) Y₁]
    [AddCommGroup Y₂] [Module T Y₂] [Module (Subring.center T) Y₂]
    [IsScalarTower (Subring.center T) T Y₂] [SMulCommClass T (Subring.center T) Y₂]
    (p : Y₁ →ₗ[T] Y₂) (u : C' ⊗[Subring.center T] (M →ₗ[T] Y₁)) :
    phiMap (T := T) (C' := C') M Y₂ ((postcomp p).lTensor C' u) =
      (map (C' := C') p).comp (phiMap (T := T) (C' := C') M Y₁ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.comp_add]
  | tmul c' φ =>
    apply LinearMap.ext; rintro ⟨x⟩; apply ext
    induction x using TensorProduct.induction_on with
    | zero =>
      have h0 : (⟨0⟩ : BC (T := T) C' M) = 0 := rfl
      rw [h0, map_zero, map_zero]
    | add v₁ v₂ hv₁ hv₂ =>
      have h1 : (⟨v₁ + v₂⟩ : BC (T := T) C' M) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      rw [h1, map_add, map_add, val_add, val_add, hv₁, hv₂]
    | tmul d' m =>
      simp only [LinearMap.lTensor_tmul, postcomp, LinearMap.coe_mk, AddHom.coe_mk,
        phiMap_tmul_mk, LinearMap.comp_apply, map_mk_tmul]

lemma phiMap_bijective_fin (r : ℕ) (Y : Type) [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    [SMulCommClass T (Subring.center T) Y] :
    Function.Bijective (phiMap (T := T) (C' := C') (Fin r → T) Y) := by
  let evalSingle : Fin r → Y →ₗ[Subring.center T] ((Fin r → T) →ₗ[T] Y) := fun i =>
    { toFun := fun y => (LinearMap.proj (R := T) (φ := fun _ : Fin r => T) i).smulRight y
      map_add' := fun y₁ y₂ => by apply LinearMap.ext; intro v; simp [smul_add]
      map_smul' := fun c y => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply,
          RingHom.id_apply]
        exact center_smul_comm (v i) c y }
  let invFun : (BC (T := T) C' (Fin r → T) →ₗ[C' ⊗[Subring.center T] T] BC (T := T) C' Y) →
      (C' ⊗[Subring.center T] ((Fin r → T) →ₗ[T] Y)) := fun g =>
    ∑ i : Fin r, (evalSingle i).lTensor C' (g ⟨1 ⊗ₜ[Subring.center T] Pi.single i (1 : T)⟩).val
  have hleft : Function.LeftInverse invFun (phiMap (T := T) (C' := C') (Fin r → T) Y) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp [invFun, val_zero]
    | add u₁ u₂ h₁ h₂ =>
      simp only [invFun, map_add, LinearMap.add_apply, val_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c' φ =>
      simp only [invFun, phiMap_tmul_mk, mul_one, LinearMap.lTensor_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      apply LinearMap.ext; intro v
      simp only [LinearMap.coe_sum, Finset.sum_apply, evalSingle, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smulRight_apply, LinearMap.proj_apply]
      have hv : ∑ i : Fin r, v i • Pi.single i (1 : T) = v := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hlin : ∑ i : Fin r, v i • φ (Pi.single i 1) =
          φ (∑ i : Fin r, v i • Pi.single i (1 : T)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => (map_smul φ (v i) (Pi.single i 1)).symm
      rw [hlin, hv]
  have hright : Function.RightInverse invFun (phiMap (T := T) (C' := C') (Fin r → T) Y) := by
    intro g
    apply LinearMap.ext; rintro ⟨x⟩; apply ext
    have hbasis : ∀ j : Fin r,
        (phiMap (T := T) (C' := C') (Fin r → T) Y (invFun g)
          ⟨1 ⊗ₜ[Subring.center T] Pi.single j (1 : T)⟩).val =
          (g ⟨1 ⊗ₜ[Subring.center T] Pi.single j (1 : T)⟩).val := by
      intro j
      simp only [invFun, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      have hval_sum : ∀ (s : Finset (Fin r)) (f : Fin r → BC (T := T) C' Y),
          (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
        intro s f
        classical
        induction s using Finset.induction with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]
      rw [hval_sum]
      have hterm : ∀ i : Fin r,
          (phiMap (T := T) (C' := C') (Fin r → T) Y
            ((evalSingle i).lTensor C' (g ⟨1 ⊗ₜ[Subring.center T] Pi.single i (1 : T)⟩).val)
            ⟨1 ⊗ₜ[Subring.center T] Pi.single j (1 : T)⟩).val =
            if j = i then (g ⟨1 ⊗ₜ[Subring.center T] Pi.single i (1 : T)⟩).val else 0 := by
        intro i
        generalize (g ⟨1 ⊗ₜ[Subring.center T] Pi.single i (1 : T)⟩).val = w
        induction w using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero, LinearMap.zero_apply, val_zero]
          split_ifs <;> rfl
        | add a b ha hb =>
          simp only [map_add, LinearMap.add_apply, val_add, ha, hb]
          split_ifs <;> simp
        | tmul c' y =>
          simp only [LinearMap.lTensor_tmul, phiMap_tmul_mk, mul_one, evalSingle,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply, LinearMap.proj_apply,
            Pi.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
      simp [hterm]
    induction x using TensorProduct.induction_on with
    | zero =>
      have h0 : (⟨0⟩ : BC (T := T) C' (Fin r → T)) = 0 := rfl
      rw [h0, map_zero, map_zero]
    | add u v hu hv =>
      have h1 : (⟨u + v⟩ : BC (T := T) C' (Fin r → T)) = ⟨u⟩ + ⟨v⟩ := rfl
      rw [h1, map_add, map_add, val_add, val_add, hu, hv]
    | tmul d' v =>
      have hdecomp : (⟨d' ⊗ₜ[Subring.center T] v⟩ : BC (T := T) C' (Fin r → T)) =
          ∑ j : Fin r, (d' ⊗ₜ[Subring.center T] v j) •
            (⟨1 ⊗ₜ[Subring.center T] Pi.single j (1 : T)⟩ : BC (T := T) C' (Fin r → T)) := by
        apply ext
        have hval_sum : ∀ (s : Finset (Fin r)) (f : Fin r → BC (T := T) C' (Fin r → T)),
            (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
          intro s f
          classical
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]
        rw [hval_sum]
        have hterm : ∀ j : Fin r,
            ((d' ⊗ₜ[Subring.center T] v j) •
              (⟨1 ⊗ₜ[Subring.center T] Pi.single j (1 : T)⟩ : BC (T := T) C' (Fin r → T))).val =
              d' ⊗ₜ[Subring.center T] (v j • Pi.single j (1 : T)) := by
          intro j
          rw [smul_val, act_tmul_tmul, mul_one]
        simp_rw [hterm]
        rw [← TensorProduct.tmul_sum]
        congr 1
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      rw [map_sum (phiMap (T := T) (C' := C') (Fin r → T) Y (invFun g)), map_sum g]
      have hval_sum : ∀ (s : Finset (Fin r)) (f : Fin r → BC (T := T) C' Y),
          (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
        intro s f
        classical
        induction s using Finset.induction with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]
      rw [hval_sum, hval_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_val, smul_val, hbasis j]
  exact ⟨hleft.injective, hright.surjective⟩

lemma phiMap_bijective_of_presentation [Module.Flat (Subring.center T) C']
    {r₀ r₁ : ℕ} {K Y : Type}
    [AddCommGroup K] [Module T K]
    [Module (Subring.center T) K] [IsScalarTower (Subring.center T) T K]
    [AddCommGroup Y] [Module T Y]
    [Module (Subring.center T) Y] [IsScalarTower (Subring.center T) T Y]
    [SMulCommClass T (Subring.center T) Y]
    (p : (Fin r₀ → T) →ₗ[T] K) (g : (Fin r₁ → T) →ₗ[T] (Fin r₀ → T))
    (hp : Function.Surjective p) (hgp : Function.Exact g p) :
    Function.Bijective (phiMap (T := T) (C' := C') K Y) := by
  have hpre_inj : Function.Injective (precomp (T := T) (Y := Y) p) := by
    intro φ₁ φ₂ h
    apply LinearMap.ext; intro k
    rcases hp k with ⟨v, rfl⟩
    exact LinearMap.congr_fun h v
  have hpre_exact : Function.Exact (precomp (T := T) (Y := Y) p)
      (precomp (T := T) (Y := Y) g) := by
    intro φ
    constructor
    · intro hφ
      have hker : ∀ v : Fin r₀ → T, p v = 0 → φ v = 0 := by
        intro v hv
        rcases (hgp v).mp hv with ⟨w, rfl⟩
        exact LinearMap.congr_fun hφ w
      let ψ : K →ₗ[T] Y :=
        { toFun := fun k => φ (Classical.choose (hp k))
          map_add' := fun k₁ k₂ => by
            have h1 := Classical.choose_spec (hp k₁)
            have h2 := Classical.choose_spec (hp k₂)
            have h12 := Classical.choose_spec (hp (k₁ + k₂))
            have hdiff : p (Classical.choose (hp (k₁ + k₂)) -
                (Classical.choose (hp k₁) + Classical.choose (hp k₂))) = 0 := by
              rw [map_sub, map_add, h1, h2, h12, sub_self]
            have h0 := hker _ hdiff
            rw [map_sub, map_add, sub_eq_zero] at h0
            exact h0
          map_smul' := fun t k => by
            have h1 := Classical.choose_spec (hp k)
            have h2 := Classical.choose_spec (hp (t • k))
            have hdiff : p (Classical.choose (hp (t • k)) - t • Classical.choose (hp k)) = 0 := by
              rw [map_sub, map_smul, h1, h2, sub_self]
            have h0 := hker _ hdiff
            rw [map_sub, map_smul, sub_eq_zero] at h0
            exact h0 }
      refine ⟨ψ, ?_⟩
      apply LinearMap.ext; intro v
      have h1 := Classical.choose_spec (hp (p v))
      have hdiff : p (Classical.choose (hp (p v)) - v) = 0 := by
        rw [map_sub, h1, sub_self]
      have h0 := hker _ hdiff
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    · rintro ⟨ψ, rfl⟩
      apply LinearMap.ext; intro w
      change ψ (p (g w)) = 0
      rw [(hgp (g w)).mpr ⟨w, rfl⟩, map_zero]
  have htop_inj : Function.Injective ((precomp (T := T) (Y := Y) p).lTensor C') :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hpre_inj
  have htop_exact : Function.Exact ((precomp (T := T) (Y := Y) p).lTensor C')
      ((precomp (T := T) (Y := Y) g).lTensor C') :=
    Module.Flat.lTensor_exact C' hpre_exact
  have hbij₀ := phiMap_bijective_fin (T := T) (C' := C') r₀ Y
  have hbij₁ := phiMap_bijective_fin (T := T) (C' := C') r₁ Y
  have hbp : Function.Surjective (map (C' := C') p) := map_surjective hp
  have hbgp : Function.Exact (map (C' := C') g) (map (C' := C') p) := map_exact hgp
  constructor
  · intro u₁ u₂ hu
    apply htop_inj
    apply hbij₀.1
    rw [phiMap_precomp, phiMap_precomp, hu]
  · intro h
    rcases hbij₀.2 (h.comp (map (C' := C') p)) with ⟨u₀, hu₀⟩
    have hg0 : ((precomp (T := T) (Y := Y) g).lTensor C') u₀ = 0 := by
      apply hbij₁.1
      rw [map_zero, phiMap_precomp, hu₀]
      apply LinearMap.ext; intro x
      change h (map (C' := C') p (map (C' := C') g x)) = 0
      rw [(hbgp (map (C' := C') g x)).mpr ⟨x, rfl⟩, map_zero]
    rcases (htop_exact u₀).mp hg0 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply LinearMap.ext; intro x
    rcases hbp x with ⟨v, rfl⟩
    have heq : (phiMap (T := T) (C' := C') K Y u).comp (map (C' := C') p) =
        h.comp (map (C' := C') p) := by
      rw [← phiMap_precomp, hu, hu₀]
    exact LinearMap.congr_fun heq v

lemma exists_fg_syzygy [IsNoetherianRing T] (d : ℕ)
    (M : Type) [AddCommGroup M] [Module T M]
    [Module (Subring.center T) M] [IsScalarTower (Subring.center T) T M]
    [Module.Finite T M] :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module T K)
      (_ : Module (Subring.center T) K) (_ : IsScalarTower (Subring.center T) T K)
      (_ : Module.Finite T K),
      (∀ (D : Type) [CommRing D] [Algebra (Subring.center T) D] [Module.Flat (Subring.center T) D],
        HasProjectiveDimensionLE (ModuleCat.of (D ⊗[Subring.center T] T) (BC (T := T) D M)) d →
        Projective (ModuleCat.of (D ⊗[Subring.center T] T) (BC (T := T) D K))) ∧
      (Projective (ModuleCat.of T K) → HasProjectiveDimensionLE (ModuleCat.of T M) d) := by
  induction d generalizing M with
  | zero =>
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · intro D _ _ _ hle
      exact projective_iff_hasProjectiveDimensionLT_one.mpr hle
    · intro hP
      exact projective_iff_hasProjectiveDimensionLT_one.mp hP
  | succ d ih =>
    rcases Module.Finite.exists_fin' T M with ⟨r, π, hπ⟩
    let K₁ : Submodule T (Fin r → T) := LinearMap.ker π
    have hK₁_fin : Module.Finite T K₁ := by
      have : IsNoetherian T (Fin r → T) := isNoetherian_pi
      exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K₁)
    let Cseq : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.moduleCatMk K₁.subtype π (by apply LinearMap.ext; rintro ⟨x, hx⟩; exact hx)
    have hCseq : Cseq.ShortExact := by
      refine
        { exact := ?_
          mono_f := ?_
          epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · rw [ModuleCat.mono_iff_injective]
        exact Subtype.val_injective
      · rw [ModuleCat.epi_iff_surjective]
        exact hπ
    have hPfree : Projective (ModuleCat.of T (Fin r → T)) :=
      ModuleCat.projective_of_free (Pi.basisFun T (Fin r))
    rcases ih K₁ with ⟨K, hAddK, hModK, hCModK, hTowK, hFinK, hBC, hback⟩
    refine ⟨K, hAddK, hModK, hCModK, hTowK, hFinK, ?_, ?_⟩
    · intro D _ _ _ hle
      let S := D ⊗[Subring.center T] T
      let Dseq : ShortComplex (ModuleCat.{0} S) :=
        ShortComplex.moduleCatMk (map (C' := D) K₁.subtype) (map (C' := D) π) (by
          apply LinearMap.ext; rintro ⟨x⟩
          have hex : Function.Exact K₁.subtype π := fun v => by simp [K₁]
          have hdex := map_exact (C' := D) hex
          exact (hdex (map (C' := D) K₁.subtype ⟨x⟩)).mpr ⟨⟨x⟩, rfl⟩)
      have hDseq : Dseq.ShortExact := by
        have hex : Function.Exact K₁.subtype π := fun v => by simp [K₁]
        refine
          { exact := ?_
            mono_f := ?_
            epi_g := ?_ }
        · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
          exact map_exact (C' := D) hex
        · rw [ModuleCat.mono_iff_injective]
          exact map_injective (C' := D) Subtype.val_injective
        · rw [ModuleCat.epi_iff_surjective]
          exact map_surjective (C' := D) hπ
      have hP_D : Projective Dseq.X₂ := projective_pi (T := T) (C' := D) r
      have hleK₁ : HasProjectiveDimensionLE
          (ModuleCat.of S (BC (T := T) D K₁)) d :=
        (hDseq.hasProjectiveDimensionLT_X₃_iff d hP_D).mp hle
      exact hBC D hleK₁
    · intro hPK
      have hleK₁ : HasProjectiveDimensionLE (ModuleCat.of T K₁) d := hback hPK
      exact (hCseq.hasProjectiveDimensionLT_X₃_iff d hPfree).mpr hleK₁

lemma exists_projectivity_obstruction [IsNoetherianRing T]
    (K : Type) [AddCommGroup K] [Module T K]
    [Module (Subring.center T) K] [IsScalarTower (Subring.center T) T K]
    [Module.Finite T K] :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module (Subring.center T) Q) (q₀ : Q),
      (q₀ = 0 → Projective (ModuleCat.of T K)) ∧
      (∀ (D : Type) [CommRing D] [Algebra (Subring.center T) D] [Module.Flat (Subring.center T) D],
        Projective (ModuleCat.of (D ⊗[Subring.center T] T) (BC (T := T) D K)) →
        (1 : D) ⊗ₜ[Subring.center T] q₀ = 0) := by
  let _ : SMulCommClass T (Subring.center T) K := smulCommClass_center K
  rcases Module.Finite.exists_fin' T K with ⟨r₀, p, hp⟩
  have hker_fin : Module.Finite T (LinearMap.ker p) := by
    have : IsNoetherian T (Fin r₀ → T) := isNoetherian_pi
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker p))
  rcases Module.Finite.exists_fin' T (LinearMap.ker p) with ⟨r₁, g₀, hg₀⟩
  let g : (Fin r₁ → T) →ₗ[T] (Fin r₀ → T) := (LinearMap.ker p).subtype.comp g₀
  have hgp : Function.Exact g p := by
    intro v
    constructor
    · intro hv
      rcases hg₀ ⟨v, hv⟩ with ⟨w, hw⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, rfl⟩
      exact (g₀ w).2
  let _ : SMulCommClass T (Subring.center T) (Fin r₀ → T) := smulCommClass_center (Fin r₀ → T)
  let pPost : (K →ₗ[T] (Fin r₀ → T)) →ₗ[Subring.center T] (K →ₗ[T] K) := postcomp p
  let Q := (K →ₗ[T] K) ⧸ LinearMap.range pPost
  let q₀ : Q := Submodule.Quotient.mk LinearMap.id
  refine ⟨Q, inferInstance, inferInstance, q₀, ?_, ?_⟩
  · intro hq0
    have hmem : (LinearMap.id : K →ₗ[T] K) ∈ LinearMap.range pPost :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range pPost)).mp hq0
    rcases hmem with ⟨s, hs⟩
    have hPfree : Projective (ModuleCat.of T (Fin r₀ → T)) :=
      ModuleCat.projective_of_free (Pi.basisFun T (Fin r₀))
    let ret : Retract (ModuleCat.of T K) (ModuleCat.of T (Fin r₀ → T)) :=
      { i := ModuleCat.ofHom s
        r := ModuleCat.ofHom p
        retract := by
          apply ModuleCat.hom_ext
          exact hs }
    exact ret.projective
  · intro D _ _ _ hPD
    let S := D ⊗[Subring.center T] T
    have hsurj : Function.Surjective (map (C' := D) p) := map_surjective hp
    have hepi : Epi (ModuleCat.ofHom (map (C' := D) p)) :=
      (ModuleCat.epi_iff_surjective _).mpr hsurj
    let σm : ModuleCat.of S (BC (T := T) D K) ⟶ ModuleCat.of S (BC (T := T) D (Fin r₀ → T)) :=
      Projective.factorThru (𝟙 (ModuleCat.of S (BC (T := T) D K)))
        (ModuleCat.ofHom (map (C' := D) p))
    have hσm : σm ≫ ModuleCat.ofHom (map (C' := D) p) = 𝟙 _ :=
      Projective.factorThru_comp _ _
    have hσ : (map (C' := D) p).comp σm.hom = LinearMap.id :=
      ModuleCat.hom_ext_iff.mp hσm
    have hbijF₀ := phiMap_bijective_of_presentation (T := T) (C' := D)
      (Y := Fin r₀ → T) p g hp hgp
    have hbijK := phiMap_bijective_of_presentation (T := T) (C' := D)
      (Y := K) p g hp hgp
    rcases hbijF₀.2 σm.hom with ⟨u, hu⟩
    have hu_eq : pPost.lTensor D u = (1 : D) ⊗ₜ[Subring.center T] LinearMap.id := by
      apply hbijK.1
      rw [phiMap_postcomp, hu, hσ, phiMap_one_id]
    have hq_apply := congrArg ((Submodule.mkQ (LinearMap.range pPost)).lTensor D) hu_eq
    have hzero : ((Submodule.mkQ (LinearMap.range pPost)).lTensor D) (pPost.lTensor D u) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hcomp : (Submodule.mkQ (LinearMap.range pPost)).comp pPost = 0 := by
        apply LinearMap.ext; intro φ
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩
      rw [hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [hzero, LinearMap.lTensor_tmul] at hq_apply
    exact hq_apply.symm

end BC

end BaseChange

theorem h3_proof :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro R _ _ _ hloc J
  rcases hloc with ⟨d, _, hmax⟩
  let T := Rᵐᵒᵖ
  have hJ_fin : Module.Finite T (T ⧸ J) :=
    Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
  rcases BC.exists_fg_syzygy (T := T) d (T ⧸ J) with
    ⟨K, _, _, _, _, _, hBC, hback⟩
  rcases BC.exists_projectivity_obstruction (T := T) K with
    ⟨Q, _, _, q₀, hq0_proj, hq0_kill⟩
  let ann : Ideal (Subring.center T) :=
    { carrier := {c : Subring.center T | c • q₀ = 0}
      zero_mem' := zero_smul _ _
      add_mem' := fun {a b} ha hb => by
        show (a + b) • q₀ = 0
        rw [add_smul, ha, hb, add_zero]
      smul_mem' := fun c {x} hx => by
        show (c * x) • q₀ = 0
        rw [mul_smul, hx, smul_zero] }
  have hann_top : ann = ⊤ := by
    by_contra hne
    rcases Ideal.exists_le_maximal ann hne with ⟨𝔪, h𝔪_max, hle⟩
    have : 𝔪.IsMaximal := h𝔪_max
    let D := Localization.AtPrime 𝔪
    have hgd_le : leftGlobalDim (D ⊗[Subring.center T] T) ≤ (d : ℕ∞) := hmax 𝔪
    have hle_bc : HasProjectiveDimensionLE
        (ModuleCat.of (D ⊗[Subring.center T] T) (BC (T := T) D (T ⧸ J))) d :=
      hasProjectiveDimensionLE_of_leftGlobalDim_le (D ⊗[Subring.center T] T) d hgd_le _
    have hPK_D : Projective (ModuleCat.of (D ⊗[Subring.center T] T) (BC (T := T) D K)) :=
      hBC D hle_bc
    have htmul0 : (1 : D) ⊗ₜ[Subring.center T] q₀ = 0 := hq0_kill D hPK_D
    have hmk0 : LocalizedModule.mk q₀ (1 : 𝔪.primeCompl) =
        LocalizedModule.mk (0 : Q) (1 : 𝔪.primeCompl) := by
      have h1 : (LocalizedModule.equivTensorProduct 𝔪.primeCompl Q).symm
          ((1 : D) ⊗ₜ[Subring.center T] q₀) = 0 := by
        rw [htmul0, map_zero]
      rw [LocalizedModule.equivTensorProduct_symm_apply_tmul_one] at h1
      exact h1.trans (LocalizedModule.zero_mk (1 : 𝔪.primeCompl)).symm
    rcases (LocalizedModule.mk_eq).mp hmk0 with ⟨u, hu⟩
    simp only [one_smul, smul_zero] at hu
    have hu_mem : (u : Subring.center T) ∈ ann := hu
    exact u.2 (hle hu_mem)
  have h1_mem : (1 : Subring.center T) ∈ ann := by
    rw [hann_top]
    trivial
  have hq0 : q₀ = 0 := by
    rw [← one_smul (Subring.center T) q₀]
    exact h1_mem
  have hle_TJ : HasProjectiveDimensionLE (ModuleCat.of T (T ⧸ J)) d :=
    hback (hq0_proj hq0)
  have hpd_le : projDim T (ModuleCat.of T (T ⧸ J)) ≤ (d : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T (ModuleCat.of T (T ⧸ J)) d).mp hle_TJ
  exact lt_of_le_of_lt hpd_le (WithTop.coe_lt_top d)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3.h3_proof
