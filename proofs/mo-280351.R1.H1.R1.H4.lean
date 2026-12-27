import OMAReductions.R_mo_280351_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-289656.lean#L1542-L1552 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-289656.lean

section

namespace OMA.S_mo_289656

open CategoryTheory CategoryTheory.Limits

universe u v

variable {A : Type u} [Ring A]

end OMA.S_mo_289656

end

namespace MO280351.KDuality

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

open scoped Classical

universe u v

section SmallBaseField

end SmallBaseField

section BasicCat

variable {A : Type u} [Ring A]

lemma hom_eq_apply {M N : ModuleCat.{u} A} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

def kMod (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : Module K M :=
  Module.compHom M (algebraMap K A)

lemma kMod_scalarTower (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    @IsScalarTower K A M _ _ (kMod K M).toSMul := by
  letI : Module K M := kMod K M
  exact ⟨fun c a x => by
    change (c • a) • x = algebraMap K A c • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩

def homToKLinear (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    @LinearMap K K _ _ (RingHom.id K) M N _ _ (kMod K M) (kMod K N) := by
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  exact
    { toFun := f.hom
      map_add' := map_add f.hom
      map_smul' := fun c x => by
        change f.hom (algebraMap K A c • x) = algebraMap K A c • f.hom x
        exact map_smul f.hom (algebraMap K A c) x }

lemma finiteDimensionalK_of_moduleFinite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    @FiniteDimensional K M _ _ (kMod K M) := by
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  exact Module.Finite.trans A M

lemma moduleFinite_of_finiteDimensionalK (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A)
    (hM : @FiniteDimensional K M _ _ (kMod K M)) : Module.Finite A M := by
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  exact Module.Finite.of_restrictScalars_finite K A M

abbrev prodObj (M N : ModuleCat.{u} A) : ModuleCat.{u} A := ModuleCat.of A (M × N)

def prodFst (M N : ModuleCat.{u} A) : prodObj M N ⟶ M :=
  ModuleCat.ofHom (LinearMap.fst A M N)

def prodSnd (M N : ModuleCat.{u} A) : prodObj M N ⟶ N :=
  ModuleCat.ofHom (LinearMap.snd A M N)

def prodLift {X M N : ModuleCat.{u} A} (f : X ⟶ M) (g : X ⟶ N) : X ⟶ prodObj M N :=
  ModuleCat.ofHom (f.hom.prod g.hom)

lemma injective_prodObj {M N : ModuleCat.{u} A} [Injective M] [Injective N] :
    Injective (prodObj M N) := by
  refine ⟨fun {X Y} f g hg => ?_⟩
  refine ⟨prodLift (Injective.factorThru (f ≫ prodFst M N) g)
      (Injective.factorThru (f ≫ prodSnd M N) g), ?_⟩
  ext x
  · exact hom_eq_apply (Injective.comp_factorThru (f ≫ prodFst M N) g) x
  · exact hom_eq_apply (Injective.comp_factorThru (f ≫ prodSnd M N) g) x

lemma exists_finite_free_surj (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (r : ℕ) (p : ModuleCat.of A (Fin r → A) ⟶ M), Epi p := by
  rcases Module.Finite.fg_top (R := A) (M := M) with ⟨s, hs⟩
  let r := Fintype.card s
  let e : Fin r ≃ s := (Fintype.equivFin s).symm
  let p_lin : (Fin r → A) →ₗ[A] M :=
    { toFun := fun c => ∑ i : Fin r, c i • (e i).1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨r, ModuleCat.ofHom p_lin, (ModuleCat.epi_iff_surjective _).2 ?_⟩
  intro m
  have hm : m ∈ Submodule.span A (s : Set M) := by rw [hs]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro x hx
    refine ⟨Pi.single (e.symm ⟨x, hx⟩) 1, ?_⟩
    simp only [ModuleCat.hom_ofHom, p_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (e.symm ⟨x, hx⟩)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact ⟨0, map_zero p_lin⟩
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
  · rintro a x _ ⟨cx, hcx⟩
    exact ⟨a • cx, by rw [map_smul, hcx]⟩

end BasicCat

section FittingAndRadical

variable {A : Type u} [Ring A]

end FittingAndRadical

section DualityAndInjectiveHulls

variable {A : Type u} [Ring A]

structure KDual (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : Type u where
  toFun : M → K
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : K) (x : M), toFun (algebraMap K A c • x) = c * toFun x

namespace KDual

variable {K : Type u} [Field K] [Algebra K A] {M : ModuleCat.{u} A}

lemma ext {φ ψ : KDual K M} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

lemma map_zero (φ : KDual K M) : φ.toFun 0 = 0 := by
  have h := φ.map_smul' 0 0
  rw [_root_.map_zero, zero_smul, zero_mul] at h
  exact h

instance : AddCommGroup (KDual K M) where
  add φ ψ := ⟨fun x => φ.toFun x + ψ.toFun x,
    fun x y => by rw [φ.map_add', ψ.map_add']; ring,
    fun c x => by rw [φ.map_smul', ψ.map_smul', mul_add]⟩
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩
  neg φ := ⟨fun x => -φ.toFun x,
    fun x y => by rw [φ.map_add', neg_add],
    fun c x => by rw [φ.map_smul', mul_neg]⟩
  add_assoc a b c := ext fun x => add_assoc _ _ _
  zero_add a := ext fun x => zero_add _
  add_zero a := ext fun x => add_zero _
  nsmul n φ := ⟨fun x => (n : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  nsmul_zero φ := ext fun x => by change ((0 : ℕ) : K) * φ.toFun x = 0; simp
  nsmul_succ n φ := ext fun x => by
    change ((n + 1 : ℕ) : K) * φ.toFun x = (n : K) * φ.toFun x + φ.toFun x; push_cast; ring
  zsmul z φ := ⟨fun x => (z : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  zsmul_zero' φ := ext fun x => by change ((0 : ℤ) : K) * φ.toFun x = 0; simp
  zsmul_succ' n φ := ext fun x => by
    change ((Int.ofNat n.succ : ℤ) : K) * φ.toFun x = ((Int.ofNat n : ℤ) : K) * φ.toFun x + φ.toFun x
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n φ := ext fun x => by
    change ((Int.negSucc n : ℤ) : K) * φ.toFun x = -(((Int.ofNat n.succ : ℤ) : K) * φ.toFun x)
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  neg_add_cancel a := ext fun x => neg_add_cancel _
  add_comm a b := ext fun x => add_comm _ _

instance : Module Aᵐᵒᵖ (KDual K M) where
  smul a φ := ⟨fun m => φ.toFun (a.unop • m),
    fun x y => by rw [smul_add, φ.map_add'],
    fun c x => by
      rw [← mul_smul, ← Algebra.commutes, mul_smul, φ.map_smul']⟩
  one_smul φ := ext fun m => by change φ.toFun ((1 : A) • m) = _; rw [one_smul]
  mul_smul a b φ := ext fun m => by
    change φ.toFun ((b.unop * a.unop) • m) = φ.toFun (b.unop • (a.unop • m)); rw [mul_smul]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b φ := ext fun m => by
    change φ.toFun ((a.unop + b.unop) • m) = _; rw [add_smul, φ.map_add']; rfl
  zero_smul φ := ext fun m => by
    change φ.toFun ((0 : A) • m) = 0; rw [zero_smul, φ.map_zero]

end KDual

abbrev kDual (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : ModuleCat.{u} Aᵐᵒᵖ :=
  ModuleCat.of Aᵐᵒᵖ (KDual K M)

structure KDualOp (K : Type u) [Field K] [Algebra K A] (N : ModuleCat.{u} Aᵐᵒᵖ) : Type u where
  toFun : N → K
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : K) (x : N), toFun (MulOpposite.op (algebraMap K A c) • x) = c * toFun x

namespace KDualOp

variable {K : Type u} [Field K] [Algebra K A] {N : ModuleCat.{u} Aᵐᵒᵖ}

lemma ext {φ ψ : KDualOp K N} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

lemma map_zero (φ : KDualOp K N) : φ.toFun 0 = 0 := by
  have h := φ.map_smul' 0 0
  rw [_root_.map_zero, MulOpposite.op_zero, zero_smul, zero_mul] at h
  exact h

instance : AddCommGroup (KDualOp K N) where
  add φ ψ := ⟨fun x => φ.toFun x + ψ.toFun x,
    fun x y => by rw [φ.map_add', ψ.map_add']; ring,
    fun c x => by rw [φ.map_smul', ψ.map_smul', mul_add]⟩
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩
  neg φ := ⟨fun x => -φ.toFun x,
    fun x y => by rw [φ.map_add', neg_add],
    fun c x => by rw [φ.map_smul', mul_neg]⟩
  add_assoc a b c := ext fun x => add_assoc _ _ _
  zero_add a := ext fun x => zero_add _
  add_zero a := ext fun x => add_zero _
  nsmul n φ := ⟨fun x => (n : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  nsmul_zero φ := ext fun x => by change ((0 : ℕ) : K) * φ.toFun x = 0; simp
  nsmul_succ n φ := ext fun x => by
    change ((n + 1 : ℕ) : K) * φ.toFun x = (n : K) * φ.toFun x + φ.toFun x; push_cast; ring
  zsmul z φ := ⟨fun x => (z : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  zsmul_zero' φ := ext fun x => by change ((0 : ℤ) : K) * φ.toFun x = 0; simp
  zsmul_succ' n φ := ext fun x => by
    change ((Int.ofNat n.succ : ℤ) : K) * φ.toFun x = ((Int.ofNat n : ℤ) : K) * φ.toFun x + φ.toFun x
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n φ := ext fun x => by
    change ((Int.negSucc n : ℤ) : K) * φ.toFun x = -(((Int.ofNat n.succ : ℤ) : K) * φ.toFun x)
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  neg_add_cancel a := ext fun x => neg_add_cancel _
  add_comm a b := ext fun x => add_comm _ _

instance : Module A (KDualOp K N) where
  smul a φ := ⟨fun n => φ.toFun (MulOpposite.op a • n),
    fun x y => by rw [smul_add, φ.map_add'],
    fun c x => by
      rw [← mul_smul]
      have hcomm : MulOpposite.op a * MulOpposite.op (algebraMap K A c) =
          MulOpposite.op (algebraMap K A c) * MulOpposite.op a := by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, Algebra.commutes]
      rw [hcomm, mul_smul, φ.map_smul']⟩
  one_smul φ := ext fun n => by change φ.toFun ((1 : Aᵐᵒᵖ) • n) = _; rw [one_smul]
  mul_smul a b φ := ext fun n => by
    change φ.toFun ((MulOpposite.op b * MulOpposite.op a) • n) = _; rw [mul_smul]; rfl
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b φ := ext fun n => by
    change φ.toFun ((MulOpposite.op a + MulOpposite.op b) • n) = _; rw [add_smul, φ.map_add']; rfl
  zero_smul φ := ext fun n => by
    change φ.toFun ((0 : Aᵐᵒᵖ) • n) = 0; rw [zero_smul, φ.map_zero]

end KDualOp

abbrev kDualOp (K : Type u) [Field K] [Algebra K A] (N : ModuleCat.{u} Aᵐᵒᵖ) : ModuleCat.{u} A :=
  ModuleCat.of A (KDualOp K N)

def kDualOpMap (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} Aᵐᵒᵖ} (f : M ⟶ N) :
    kDualOp K N ⟶ kDualOp K M :=
  ModuleCat.ofHom
    { toFun := fun φ => ⟨fun m => φ.toFun (f.hom m),
        fun x y => by rw [map_add, φ.map_add'],
        fun c x => by rw [map_smul, φ.map_smul']⟩
      map_add' := fun _ _ => KDualOp.ext fun _ => rfl
      map_smul' := fun a φ => KDualOp.ext fun m => by
        change φ.toFun (MulOpposite.op a • f.hom m) = φ.toFun (f.hom (MulOpposite.op a • m))
        rw [map_smul] }

def kDualEquivLinearMap (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    letI : Module K M := kMod K M
    letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
    kDual K M ≃ₗ[K] (M →ₗ[K] K) := by
  letI : Module K M := kMod K M
  letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
  exact
    { toFun := fun φ => ⟨⟨φ.toFun, φ.map_add'⟩, φ.map_smul'⟩
      invFun := fun f => ⟨f.toFun, f.map_add', f.map_smul'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => by
        ext m
        change φ.toFun (algebraMap K A c • m) = c * φ.toFun m
        exact φ.map_smul' c m }

def kDualOpEquivLinearMap (K : Type u) [Field K] [Algebra K A] (N : ModuleCat.{u} Aᵐᵒᵖ) :
    letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
    letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
    kDualOp K N ≃ₗ[K] (N →ₗ[K] K) := by
  letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
  letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
  exact
    { toFun := fun φ => ⟨⟨φ.toFun, φ.map_add'⟩, φ.map_smul'⟩
      invFun := fun f => ⟨f.toFun, f.map_add', f.map_smul'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => by
        ext n
        change φ.toFun (MulOpposite.op (algebraMap K A c) • n) = c * φ.toFun n
        exact φ.map_smul' c n }

lemma kDual_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite Aᵐᵒᵖ (kDual K M) := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
  have hfin : FiniteDimensional K (kDual K M) :=
    Module.Finite.equiv (kDualEquivLinearMap K M).symm
  exact moduleFinite_of_finiteDimensionalK K (A := Aᵐᵒᵖ) (kDual K M) hfin

lemma kDualOp_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (N : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N] :
    Module.Finite A (kDualOp K N) := by
  have : @FiniteDimensional K N _ _ (kMod K (A := Aᵐᵒᵖ) N) :=
    finiteDimensionalK_of_moduleFinite K (A := Aᵐᵒᵖ) N
  letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
  letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
  have hfin : FiniteDimensional K (kDualOp K N) :=
    Module.Finite.equiv (kDualOpEquivLinearMap K N).symm
  exact moduleFinite_of_finiteDimensionalK K (kDualOp K N) hfin

lemma kDualOpMap_mono_of_epi (K : Type u) [Field K] [Algebra K A]
    {M N : ModuleCat.{u} Aᵐᵒᵖ} (p : M ⟶ N) [Epi p] :
    Mono (kDualOpMap K p) := by
  rw [ModuleCat.mono_iff_injective]
  intro φ ψ h
  apply KDualOp.ext
  intro n
  rcases (ModuleCat.epi_iff_surjective p).1 inferInstance n with ⟨m, rfl⟩
  exact congrArg (fun f : KDualOp K M => f.toFun m) h

def kDualEval (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    M ⟶ kDualOp K (kDual K M) :=
  ModuleCat.ofHom
    { toFun := fun m => ⟨fun φ => φ.toFun m,
        fun _ _ => rfl,
        fun c φ => φ.map_smul' c m⟩
      map_add' := fun x y => KDualOp.ext fun φ => φ.map_add' x y
      map_smul' := fun _ _ => KDualOp.ext fun _ => rfl }

lemma kDualEval_mono (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    Mono (kDualEval K M) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  letI : Module K M := kMod K M
  by_contra hxy
  have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
  let e := LinearEquiv.toSpanNonzeroSingleton K M (x - y) hsub
  rcases LinearMap.exists_extend
      (LinearMap.toSpanSingleton K K (1 : K) ∘ₗ e.symm.toLinearMap) with ⟨φ, hφ⟩
  let φd : KDual K M := ⟨φ.toFun, φ.map_add', φ.map_smul'⟩
  have h1 : φ (x - y) = 1 := by
    have he := congrArg (fun f => f (e 1)) hφ
    change φ (e 1).1 = (LinearMap.toSpanSingleton K K (1 : K)) (e.symm (e 1)) at he
    rw [e.symm_apply_apply] at he
    have he1 : (e 1).1 = x - y := by simp [e]
    rw [he1] at he
    simpa using he
  have h0 : φ x = φ y := congrArg (fun f : KDualOp K (kDual K M) => f.toFun φd) h
  rw [map_sub, h0, sub_self] at h1
  exact zero_ne_one h1

lemma injective_kDualOp_reg (K : Type u) [Field K] [Algebra K A] :
    Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)) := by
  refine ⟨fun {X Y} f g hg => ?_⟩
  letI : Module K X := kMod K X
  letI : Module K Y := kMod K Y
  have hginj : Function.Injective (homToKLinear K g) := (ModuleCat.mono_iff_injective g).1 hg
  let l0_sub : LinearMap.range (homToKLinear K g) →ₗ[K] K :=
    { toFun := fun y => (f.hom ((LinearEquiv.ofInjective (homToKLinear K g) hginj).symm y)).toFun (1 : Aᵐᵒᵖ)
      map_add' := fun y₁ y₂ => by rw [map_add, map_add]; rfl
      map_smul' := fun c y => by
        rw [map_smul]
        change (f.hom (algebraMap K A c • _)).toFun (1 : Aᵐᵒᵖ) = c * _
        rw [map_smul]
        exact (f.hom _).map_smul' c (1 : Aᵐᵒᵖ) }
  rcases LinearMap.exists_extend l0_sub with ⟨l, hl⟩
  let ext_lin : Y →ₗ[A] kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) :=
    { toFun := fun y =>
        ⟨fun a => l (a.unop • y),
         fun a b => by change l ((a.unop + b.unop) • y) = _; rw [add_smul, map_add],
         fun c a => by
           change l ((a.unop * algebraMap K A c) • y) = c * l (a.unop • y)
           rw [← Algebra.commutes, mul_smul]
           exact l.map_smul c (a.unop • y)⟩
      map_add' := fun y₁ y₂ => KDualOp.ext fun a => by
        change l (a.unop • (y₁ + y₂)) = _; rw [smul_add, map_add]; rfl
      map_smul' := fun b y => KDualOp.ext fun a => by
        change l (a.unop • (b • y)) = l ((a.unop * b) • y); rw [mul_smul] }
  refine ⟨ModuleCat.ofHom ext_lin, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro x; apply KDualOp.ext; intro a
  change l (a.unop • g.hom x) = (f.hom x).toFun a
  have hmem : a.unop • g.hom x = (homToKLinear K g) (a.unop • x) := (map_smul g.hom a.unop x).symm
  have hl_eq : l ((homToKLinear K g) (a.unop • x)) = (f.hom (a.unop • x)).toFun (1 : Aᵐᵒᵖ) := by
    have h1 := congrArg (fun φ => φ ⟨(homToKLinear K g) (a.unop • x), ⟨a.unop • x, rfl⟩⟩) hl
    change l ((homToKLinear K g) (a.unop • x)) =
      (f.hom ((LinearEquiv.ofInjective (homToKLinear K g) hginj).symm
        (LinearEquiv.ofInjective (homToKLinear K g) hginj (a.unop • x)))).toFun (1 : Aᵐᵒᵖ) at h1
    rw [LinearEquiv.symm_apply_apply] at h1
    exact h1
  rw [hmem, hl_eq, map_smul]
  change (f.hom x).toFun (MulOpposite.op a.unop • (1 : Aᵐᵒᵖ)) = (f.hom x).toFun a
  simp

lemma injective_kDualOp_fin_free (K : Type u) [Field K] [Algebra K A] (r : ℕ) :
    Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) := by
  induction r with
  | zero =>
    refine ⟨fun {X Y} f g _ => ⟨0, ?_⟩⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro x; apply KDualOp.ext; intro a
    have ha : a = 0 := by ext i; exact i.elim0
    rw [ha]; exact ((f.hom x).map_zero).symm
  | succ r ih =>
    have : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)) := injective_kDualOp_reg K
    have : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) := ih
    have : Injective (prodObj (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ))
        (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ)))) := injective_prodObj
    let iso : kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin (r + 1) → Aᵐᵒᵖ)) ≅
        prodObj (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ))
          (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) :=
      { hom := ModuleCat.ofHom
          { toFun := fun φ =>
              (⟨fun a => φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) a 0),
                fun a b => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (a + b) (0 : Fin r → Aᵐᵒᵖ) =
                      Fin.cons (α := fun _ => Aᵐᵒᵖ) a 0 + Fin.cons (α := fun _ => Aᵐᵒᵖ) b 0 := by
                    ext i; refine Fin.cases rfl (fun j => by simp) i
                  rw [this, φ.map_add'],
                fun c a => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (MulOpposite.op (algebraMap K A c) * a) (0 : Fin r → Aᵐᵒᵖ) =
                      MulOpposite.op (algebraMap K A c) • Fin.cons (α := fun _ => Aᵐᵒᵖ) a 0 := by
                    ext i; refine Fin.cases rfl (fun j => by simp) i
                  change φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) (MulOpposite.op (algebraMap K A c) * a) 0) = _
                  rw [this, φ.map_smul']⟩,
               ⟨fun v => φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v),
                fun u v => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (0 : Aᵐᵒᵖ) (u + v) =
                      Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 u + Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v := by
                    ext i; refine Fin.cases (by simp) (fun j => rfl) i
                  rw [this, φ.map_add'],
                fun c v => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (0 : Aᵐᵒᵖ) (MulOpposite.op (algebraMap K A c) • v) =
                      MulOpposite.op (algebraMap K A c) • Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v := by
                    ext i; refine Fin.cases (by simp) (fun j => rfl) i
                  change φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 (MulOpposite.op (algebraMap K A c) • v)) = _
                  rw [this, φ.map_smul']⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun a φ => by
              apply Prod.ext
              · apply KDualOp.ext; intro x
                change φ.toFun (MulOpposite.op a • Fin.cons (α := fun _ => Aᵐᵒᵖ) x 0) =
                  φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) (MulOpposite.op a * x) 0)
                congr 1; ext i; refine Fin.cases rfl (fun j => by simp) i
              · apply KDualOp.ext; intro v
                change φ.toFun (MulOpposite.op a • Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v) =
                  φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 (MulOpposite.op a • v))
                congr 1; ext i; refine Fin.cases (by simp) (fun j => rfl) i }
        inv := ModuleCat.ofHom
          { toFun := fun p =>
              ⟨fun w => p.1.toFun (w 0) + p.2.toFun (fun j => w j.succ),
               fun u v => by
                 rw [Pi.add_apply, p.1.map_add', show (fun j : Fin r => (u + v) j.succ) =
                   (fun j => u j.succ) + (fun j => v j.succ) from rfl, p.2.map_add']; ring,
               fun c w => by
                 change p.1.toFun (MulOpposite.op (algebraMap K A c) • w 0) +
                   p.2.toFun (MulOpposite.op (algebraMap K A c) • fun j => w j.succ) = _
                 rw [p.1.map_smul', p.2.map_smul', mul_add]⟩
            map_add' := fun p q => KDualOp.ext fun w => by
              change (p.1.toFun (w 0) + q.1.toFun (w 0)) +
                (p.2.toFun (fun j => w j.succ) + q.2.toFun (fun j => w j.succ)) =
                (p.1.toFun (w 0) + p.2.toFun (fun j => w j.succ)) +
                (q.1.toFun (w 0) + q.2.toFun (fun j => w j.succ))
              ring
            map_smul' := fun _ _ => KDualOp.ext fun _ => rfl }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro w
          change φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) (w 0) 0) +
            φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 (fun j => w j.succ)) = φ.toFun w
          rw [← φ.map_add']; congr 1; ext i; refine Fin.cases (by simp) (fun j => by simp) i
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨p₁, p₂⟩
          apply Prod.ext
          · apply KDualOp.ext; intro a; change p₁.toFun a + p₂.toFun 0 = p₁.toFun a; rw [p₂.map_zero, add_zero]
          · apply KDualOp.ext; intro v; change p₁.toFun 0 + p₂.toFun v = p₂.toFun v; rw [p₁.map_zero, zero_add] }
    exact Injective.of_iso iso.symm inferInstance

lemma exists_injective_embedding (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (J : ModuleCat.{u} A) (f : M ⟶ J), Module.Finite A J ∧ Injective J ∧ Mono f := by
  have : Module.Finite Aᵐᵒᵖ (kDual K M) := kDual_finite K M
  rcases exists_finite_free_surj (kDual K M) with ⟨r, p, hp⟩
  have : Epi p := hp
  have : Mono (kDualOpMap K p) := kDualOpMap_mono_of_epi K p
  have : Mono (kDualEval K M) := kDualEval_mono K M
  refine ⟨kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ)),
    kDualEval K M ≫ kDualOpMap K p,
    kDualOp_finite K _, injective_kDualOp_fin_free K r, mono_comp _ _⟩

end DualityAndInjectiveHulls

end MO280351.KDuality

namespace MO280351.Transfer

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_280351

variable {R A : Type} [Ring R] [Ring A]

lemma vanishes_iff (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
    (h : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Subsingleton (Ext X S.X₁ (n+2)) ↔ Subsingleton (Ext X S.X₃ (n+1)) := by
  constructor
  · intro hv
    have hz (x : Ext X S.X₃ (n+1)) : x = 0 := by
      obtain ⟨a, e⟩ := Ext.covariant_sequence_exact₃ X h x rfl (Subsingleton.elim _ _)
      rw [← e, Ext.eq_zero_of_injective a, Ext.zero_comp]
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  · intro hv
    have hz (x : Ext X S.X₁ (n+2)) : x = 0 := by
      obtain ⟨a, e⟩ := Ext.covariant_sequence_exact₁ X h x
        (Ext.eq_zero_of_injective (I := S.X₂) _) rfl
      rw [← e, Subsingleton.eq_zero a, Ext.zero_comp]
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

lemma one_iff (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
    (h : S.ShortExact) [Injective S.X₂] :
    Subsingleton (Ext X S.X₁ 1) ↔ ∀ f : X ⟶ S.X₃, ∃ g : X ⟶ S.X₂, g ≫ S.g = f := by
  constructor
  · intro hv f
    obtain ⟨g, e⟩ := Ext.covariant_sequence_exact₃ X h (Ext.mk₀ f) rfl (Subsingleton.elim _ _)
    refine ⟨Ext.addEquiv₀ g, Ext.addEquiv₀.symm.injective ?_⟩
    rw [Ext.addEquiv₀_symm_apply, Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
    exact e
  · intro hl
    have hz (x : Ext X S.X₁ 1) : x = 0 := by
      obtain ⟨a, e⟩ := Ext.covariant_sequence_exact₁ X h x
        (Ext.eq_zero_of_injective (I := S.X₂) (n := 0) _) rfl
      obtain ⟨f, hf⟩ := hl (Ext.addEquiv₀ a)
      rw [← e, ← Ext.mk₀_addEquiv₀_apply a, ← hf, ← Ext.mk₀_comp_mk₀_assoc,
        h.comp_extClass, Ext.comp_zero]
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

end MO280351.Transfer

namespace MO280351.Tang

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits KDuality
open OMA.R_mo_280351_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.lean#L547-L559 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-289562.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.lean
-- Credit: @bigdegenenergy

private theorem finitePiPd (R : Type) [Ring R] {ι : Type} [Fintype ι]
    (F : ι → ModuleCat.{0} R) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLE (F i) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (∀ i, F i)) n := by
  letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  refine @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (ModuleCat.biproductIsoPi F) (n + 1) ?_
  apply HasProjectiveDimensionLT.mk
  intro k hk N e
  let eqv := Ext.biproductAddEquiv (biproduct.isBilimit F) N k
  apply eqv.injective
  rw [map_zero]
  funext i
  letI := h i
  exact (eqv e i).eq_zero_of_hasProjectiveDimensionLT (n + 1) hk

variable {R : Type} [Ring R] [Algebra (ZMod 2) R] [Finite R]

lemma pd_injective (d : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d) (I : ModuleCat.{0} R) [Injective I] [Finite I] :
    HasProjectiveDimensionLE I d := by
  let k := algebraMap (ZMod 2) R
  let K := ModuleCat.of (ZMod 2) (ZMod 2)
  let D := (ModuleCat.coextendScalars k).obj K
  let a := ModuleCat.restrictCoextendScalarsAdj.{0,0,0} k
  let Z := (ModuleCat.restrictScalars k).obj I
  letI : Module (ZMod 2) I := kMod (ZMod 2) I
  let h (φ : KDual (ZMod 2) I) : Z ⟶ K :=
    ModuleCat.ofHom (X := Z) (Y := K) (kDualEquivLinearMap (ZMod 2) I φ)
  let f (φ : KDual (ZMod 2) I) : I ⟶ D := a.homEquiv I K (h φ)
  let Q := ModuleCat.of R (KDual (ZMod 2) I → D)
  let i : I ⟶ Q := ModuleCat.ofHom (LinearMap.pi fun φ ↦ (f φ).hom)
  have mi : Mono i := by
    rw [ModuleCat.mono_iff_injective]
    intro x y e
    apply (ModuleCat.mono_iff_injective _).mp (kDualEval_mono (ZMod 2) I)
    apply KDualOp.ext
    intro φ
    have ee : (f φ).hom x = (f φ).hom y := congrFun e φ
    have ee' : ((a.homEquiv I K).symm (f φ)).hom x =
        ((a.homEquiv I K).symm (f φ)).hom y := by
      exact congrArg (a.counit.app K).hom ee
    rw [show (a.homEquiv I K).symm (f φ) = h φ from (a.homEquiv I K).symm_apply_apply _]
      at ee'
    exact ee'
  have rr : Retract I Q := ⟨i, Injective.factorThru (𝟙 I) i, by simp⟩
  have : Finite (KDual (ZMod 2) I) := Finite.of_injective
    (fun φ : KDual (ZMod 2) I ↦ φ.toFun) (fun _ _ he ↦ KDual.ext (congrFun he))
  letI := Fintype.ofFinite (KDual (ZMod 2) I)
  have : HasProjectiveDimensionLE Q d :=
    finitePiPd R (fun _ : KDual (ZMod 2) I ↦ D) d (fun _ ↦ hd)
  exact rr.hasProjectiveDimensionLT (d+1)

open Transfer

lemma discrepancy (d : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d)
    (M : ModuleCat.{0} R) [Finite M] (n : ℕ) (hm : HasProjectiveDimensionLE M n)
    (m : ℕ) (hi : ¬ HasInjectiveDimensionLT M (m+1)) :
    ∃ (Z : ModuleCat.{0} R) (_ : Finite Z) (s : ℕ),
      HasProjectiveDimensionLE Z s ∧ ¬ Subsingleton (Ext Z M (m+1)) := by
  induction m generalizing M n
  all_goals
    have fd : FiniteDimensional (ZMod 2) R := Module.Finite.of_finite
    have fm : Module.Finite R M := Module.Finite.of_finite
    obtain ⟨I, i, fi, ii, mi⟩ := exists_injective_embedding (ZMod 2) M
    let Z := cokernel i
    let p := cokernel.π i
    have finI : Finite I := Module.finite_of_finite R
    have fz : Finite Z := Finite.of_surjective p ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    let S := ShortComplex.mk i p (cokernel.condition i)
    have hs : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel i, mono_f := mi
        epi_g := inferInstanceAs (Epi (cokernel.π i)) }
    have hpi := pd_injective d hd I
    have hz : HasProjectiveDimensionLE Z (n+d+1) :=
      hs.hasProjectiveDimensionLT_X₃ (n+d+1)
        (hasProjectiveDimensionLT_of_ge M (n+1) _ (by omega))
        (hasProjectiveDimensionLT_of_ge I (d+1) _ (by omega))
  case zero =>
      refine ⟨Z, fz, n+d+1, hz, fun hv ↦ hi ?_⟩
      obtain ⟨t, ht⟩ := (one_iff Z hs).mp hv (𝟙 Z)
      apply injective_iff_hasInjectiveDimensionLT_one.mp
      apply injective_iff_subsingleton_ext_one.mpr
      intro Y
      apply (one_iff Y hs).mpr
      intro f
      exact ⟨f ≫ t, by rw [Category.assoc, ht, Category.comp_id]⟩
  case succ j ih _ =>
      have hh : ¬ HasInjectiveDimensionLT Z (j+1) :=
        fun h ↦ hi ((hs.hasInjectiveDimensionLT_X₃_iff j ii).mp h)
      obtain ⟨Y, fy, s, py, hy⟩ := ih Z (n+d+1) hz hh
      exact ⟨Y, fy, s, py, fun hv ↦ hy ((vanishes_iff Y hs j).mp hv)⟩

lemma chains (M : ModuleCat.{0} R) [Finite M] (n : ℕ) :
    ∃ S : ℕ → ShortComplex (ModuleCat.{0} R), (S 0).X₃ = M ∧
      (∀ j < n, (S j).ShortExact ∧ Projective (S j).X₂ ∧ Finite (S j).X₂ ∧
        (S j).X₁ = (S (j+1)).X₃) ∧
      (∀ j ≤ n, Finite (S j).X₃ ∧ ∀ k : ℕ,
        HasProjectiveDimensionLE (S j).X₃ k ↔ HasProjectiveDimensionLE M (k+j)) := by
  induction n generalizing M with
  | zero =>
    let S := ShortComplex.mk (𝟙 M) (0 : M ⟶ M) (by simp)
    refine ⟨fun _ ↦ S, rfl, by simp, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨inferInstanceAs (Finite M), fun k ↦ Iff.rfl⟩
  | succ n ih =>
    have : FiniteDimensional (ZMod 2) R := Module.Finite.of_finite
    have : Module.Finite R M := Module.Finite.of_finite
    obtain ⟨r, p, ep⟩ := exists_finite_free_surj M
    let P := ModuleCat.of R (Fin r → R)
    have pp : Projective P :=
      (IsProjective.iff_projective P).mp (inferInstanceAs (Module.Projective R (Fin r → R)))
    have fp' : Finite P := inferInstanceAs (Finite (Fin r → R))
    let B : ModuleCat.{0} R := kernel p
    have fk : Finite B :=
      Finite.of_injective (kernel.ι p) ((ModuleCat.mono_iff_injective _).mp inferInstance)
    obtain ⟨T, ht, he, hh⟩ := ih (kernel p)
    let E := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hE : E.ShortExact :=
      { exact := ShortComplex.exact_kernel p, mono_f := inferInstanceAs (Mono (kernel.ι p))
        epi_g := ep }
    let S : ℕ → ShortComplex (ModuleCat.{0} R)
      | 0 => E
      | j+1 => T j
    refine ⟨S, rfl, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact ⟨hE, pp, fp', ht.symm⟩
      · exact he j (by omega)
    · rintro (_ | j) hj
      · exact ⟨inferInstanceAs (Finite M), fun k ↦ Iff.rfl⟩
      · obtain ⟨fj, hp⟩ := hh j (by omega)
        refine ⟨fj, fun k ↦ ?_⟩
        rw [← Nat.add_assoc]
        exact (hp k).trans (hE.hasProjectiveDimensionLT_X₃_iff (k+j) pp).symm

lemma descend (M : ModuleCat.{0} R) [Finite M] (d s : ℕ)
    (hp : HasProjectiveDimensionLE M s) (hn : ¬ HasProjectiveDimensionLE M d) :
    ∃ (X : ModuleCat.{0} R) (_ : Finite X),
      HasProjectiveDimensionLE X (d+1) ∧ ¬ HasProjectiveDimensionLE X d := by
  classical
  have h : ∃ j : ℕ, HasProjectiveDimensionLE M j := ⟨s, hp⟩
  let j := Nat.find h
  have hh : HasProjectiveDimensionLE M j := Nat.find_spec h
  have hd : d < j := by
    by_contra! he
    exact hn (hasProjectiveDimensionLT_of_ge M (j+1) _ (by omega))
  let i := j-(d+1)
  obtain ⟨S, _, _, hs⟩ := chains M i
  obtain ⟨fi, he⟩ := hs i le_rfl
  refine ⟨(S i).X₃, fi, (he (d+1)).mpr ?_, fun f ↦ ?_⟩
  · rwa [show d+1+i=j by dsimp [i]; omega]
  · exact Nat.find_min h (show d+i < j by dsimp [i]; omega) ((he d).mp f)

theorem certificate (d : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d)
    (hi : ¬ HasInjectiveDimensionLT (ModuleCat.of R R) (d+1)) : H1 := by
  let M := ModuleCat.of R R
  have : Projective M := (IsProjective.iff_projective M).mp
    (inferInstanceAs (Module.Projective R R))
  have : Finite M := inferInstanceAs (Finite R)
  obtain ⟨Z, fz, s, hz, hn⟩ := discrepancy d hd M 0 inferInstance d hi
  obtain ⟨X, fx, px, nx⟩ := descend Z d s hz
    (fun he ↦ hn (HasProjectiveDimensionLT.subsingleton Z (d+1) _ le_rfl M))
  let k := algebraMap (ZMod 2) R
  let L := (ModuleCat.restrictScalars k).obj M
  let K := ModuleCat.of (ZMod 2) (ZMod 2)
  let D := (ModuleCat.coextendScalars k).obj K
  let E := ModuleCat.CoextendScalars.equiv k K
  have : Finite L := inferInstanceAs (Finite R)
  have : Finite K := inferInstanceAs (Finite (ZMod 2))
  have : Finite (L →ₗ[ZMod 2] K) := Finite.of_injective
    (fun f : L →ₗ[ZMod 2] K ↦ (f : L → K)) DFunLike.coe_injective
  have : Finite D := Finite.of_injective E E.injective
  obtain ⟨S, hS, h₁, h₂⟩ := chains D d
  obtain ⟨T, _, h₃, h₄⟩ := chains X (d+1)
  refine ⟨R, inferInstance, inferInstance, inferInstance, d, S, T, hS, h₁,
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr
      (((h₂ d le_rfl).2 0).mpr (by rw [Nat.zero_add]; exact hd)), h₃,
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr
      (((h₄ _ le_rfl).2 0).mpr (by rw [Nat.zero_add]; exact px)), ?_⟩
  intro f hf
  have rr : Retract (T d).X₃ (T d).X₂ := ⟨f, (T d).g, hf⟩
  have : Projective (T d).X₂ := (h₃ d (by omega)).2.1
  have bad := ((h₄ d (by omega)).2 0).mp (rr.hasProjectiveDimensionLT 1)
  rw [Nat.zero_add] at bad
  exact nx bad

end MO280351.Tang

theorem OMA.solution : OMA.R_mo_280351_R1_H1_R1.H4 := by
  rintro ⟨R, r, a, f, d, hd, hi⟩
  exact MO280351.Tang.certificate d hd hi
