import OMAReductions.R_mo_280351_R1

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

lemma enough [Finite R] [Algebra (ZMod 2) R] (Y : ModuleCat.{0} R) [Finite Y] :
    ∃ (I Z : ModuleCat.{0} R) (i : Y ⟶ I) (p : I ⟶ Z) (e : i ≫ p = 0),
      Injective I ∧ Finite Z ∧ (ShortComplex.mk i p e).ShortExact := by
  have : FiniteDimensional (ZMod 2) R := Module.Finite.of_finite
  have : Module.Finite R Y := Module.Finite.of_finite
  obtain ⟨I, i, fi, hi, mi⟩ := KDuality.exists_injective_embedding (ZMod 2) Y
  have : Finite I := Module.finite_of_finite R
  refine ⟨I, cokernel i, i, cokernel.π i, by simp, hi, ?_, ?_⟩
  · exact Finite.of_surjective (cokernel.π i) ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  · exact { exact := ShortComplex.exact_cokernel i, mono_f := mi, epi_g := inferInstanceAs
      (Epi (cokernel.π i)) }

lemma coind_injective (f : R →+* A) (I : ModuleCat.{0} R) [hi : Injective I] :
    Injective ((ModuleCat.coextendScalars f).obj I) := by
  have : (ModuleCat.restrictScalars.{0} f).PreservesMonomorphisms := by
    constructor
    intro X Y g h
    exact (ModuleCat.mono_iff_injective _).2 ((ModuleCat.mono_iff_injective g).1 h)
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (ModuleCat.restrictCoextendScalarsAdj.{0,0,0} f)
  exact (ModuleCat.coextendScalars f).injective_obj_of_injective hi

lemma coind_exact (f : R →+* A) {S : ShortComplex (ModuleCat.{0} R)} (h : S.ShortExact)
    [Injective S.X₂]
    (hv : Subsingleton (Ext ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) S.X₁ 1)) :
    (S.map (ModuleCat.coextendScalars f)).ShortExact := by
  let G := ModuleCat.coextendScalars.{0,0,0} f
  have : Mono S.f := h.mono_f
  refine { exact := h.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance
           mono_f := inferInstanceAs (Mono (G.map S.f))
           epi_g := (ModuleCat.epi_iff_surjective (G.map S.g)).2 ?_ }
  intro y
  let T := (ModuleCat.restrictScalars f).obj (ModuleCat.of A A)
  let m : T ⟶ S.X₃ := ModuleCat.ofHom (X := T) (ModuleCat.CoextendScalars.equiv f S.X₃ y)
  obtain ⟨g, e⟩ := (one_iff T h).mp hv m
  refine ⟨(ModuleCat.CoextendScalars.equiv f _).symm g.hom, ?_⟩
  apply (ModuleCat.CoextendScalars.equiv f S.X₃).injective
  exact congrArg (fun a : T ⟶ S.X₃ ↦ a.hom) e

lemma coind_iff [Finite R] [Algebra (ZMod 2) R] (f : R →+* A)
    (X : ModuleCat.{0} A) (Y : ModuleCat.{0} R) [Finite Y]
    (hv : ∀ n : ℕ, Subsingleton
      (Ext ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) Y (n+1))) (n : ℕ) :
    Subsingleton (Ext X ((ModuleCat.coextendScalars f).obj Y) (n+1)) ↔
    Subsingleton (Ext ((ModuleCat.restrictScalars f).obj X) Y (n+1)) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨I,Z,i,p,e,hi,fz,h⟩ := enough Y
    have h' := coind_exact f h (hv 0)
    have : Injective ((ShortComplex.mk i p e).map (ModuleCat.coextendScalars f)).X₂ :=
      coind_injective f I
    refine (one_iff X h').trans (Iff.trans ?_ (one_iff _ h).symm)
    let a := ModuleCat.restrictCoextendScalarsAdj.{0,0,0} f
    constructor
    · intro hl g
      obtain ⟨m, hm⟩ := hl (a.homEquiv X Z g)
      refine ⟨(a.homEquiv X I).symm m, ?_⟩
      apply (a.homEquiv X Z).injective
      exact (a.homEquiv_naturality_right ((a.homEquiv X I).symm m) p).trans
        ((congrArg (fun t ↦ t ≫ (ModuleCat.coextendScalars f).map p)
          ((a.homEquiv X I).apply_symm_apply m)).trans hm)
    · intro hl g
      obtain ⟨m, hm⟩ := hl ((a.homEquiv X Z).symm g)
      refine ⟨a.homEquiv X I m, ?_⟩
      change a.homEquiv X I m ≫ (ModuleCat.coextendScalars f).map p = g
      rw [← a.homEquiv_naturality_right]
      exact (a.homEquiv X Z).apply_eq_iff_eq_symm_apply.mpr hm
  | succ n ih =>
    obtain ⟨I,Z,i,p,e,hi,fz,h⟩ := enough Y
    have h' := coind_exact f h (hv 0)
    have : Injective ((ShortComplex.mk i p e).map (ModuleCat.coextendScalars f)).X₂ :=
      coind_injective f I
    exact (vanishes_iff X h' n).trans ((ih Z fun m ↦
      (vanishes_iff _ h m).mp (hv (m+1))).trans (vanishes_iff _ h n).symm)

lemma shift [Finite R] [Algebra (ZMod 2) R] (N : ModuleCat.{0} R) [Finite N] (d : ℕ) :
    ∃ (Y : ModuleCat.{0} R) (_ : Finite Y), ∀ (Z : ModuleCat.{0} R) (n : ℕ),
      Subsingleton (Ext Z Y (n+1)) ↔ Subsingleton (Ext Z N (n+1+d)) := by
  induction d with
  | zero => exact ⟨N, inferInstance, fun _ _ ↦ Iff.rfl⟩
  | succ d ih =>
    obtain ⟨M, fm, hm⟩ := ih
    obtain ⟨I,Y,i,p,e,hi,fy,h⟩ := enough M
    refine ⟨Y, fy, fun Z n ↦ ?_⟩
    rw [show n+1+d.succ = n+2+d by omega]
    exact (vanishes_iff Z h n).symm.trans (hm Z (n+1))

lemma transfer [Finite R] [Algebra (ZMod 2) R] [Finite A] (f : R →+* A) (p : A →+* R)
    (hp : p.comp f = RingHom.id R)
    (d : ℕ) (X N : ModuleCat.{0} R) [Finite X] [Finite N]
    (hd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) d)
    (hx : HasProjectiveDimensionLE X (d+1)) (hne : Nontrivial (Ext X N (d+1))) :
    ∃ U V : ModuleCat.{0} A, Finite U ∧ Finite V ∧ Nontrivial (Ext U V 1) ∧
      ∀ n : ℕ, Subsingleton (Ext U V (n+2)) := by
  obtain ⟨Y, fy, hy⟩ := shift N d
  let U := (ModuleCat.restrictScalars p).obj X
  let V := (ModuleCat.coextendScalars f).obj Y
  have hu : (ModuleCat.restrictScalars f).obj U = X := by
    have H : Module.compHom U f = X.isModule := by
      apply Module.ext'
      intro a x
      change p (f a) • (show X from x) = a • (show X from x)
      exact congrArg (fun r : R ↦ r • (show X from x)) (DFunLike.congr_fun hp a)
    change @ModuleCat.of R _ X _ (Module.compHom U f) = X
    rw [H]
  let T := (ModuleCat.restrictScalars f).obj (ModuleCat.of A A)
  have hty (n : ℕ) : Subsingleton (Ext T Y (n+1)) :=
    (hy T n).mpr (HasProjectiveDimensionLT.subsingleton T (d+1) _ (by omega) N)
  have ht (n : ℕ) : Subsingleton (Ext U V (n+1)) ↔ Subsingleton (Ext X N (n+1+d)) := by
    rw [coind_iff f U Y hty n, hu]
    exact hy X n
  have : Finite T := inferInstanceAs (Finite A)
  have : Finite (T →ₗ[R] Y) := Finite.of_injective (fun f : T →ₗ[R] Y ↦ (f : T → Y))
    DFunLike.coe_injective
  have : Finite V := by
    exact Finite.of_injective (ModuleCat.CoextendScalars.equiv f Y)
      (ModuleCat.CoextendScalars.equiv f Y).injective
  refine ⟨U, V, inferInstanceAs (Finite X), inferInstance, ?_, fun n ↦ (ht (n+1)).mpr ?_⟩
  · by_contra! h
    have h' := (ht 0).mp h
    rw [show 0+1+d = d+1 by omega] at h'
    exact not_subsingleton _ h'
  · exact HasProjectiveDimensionLT.subsingleton X (d+1+1) _ (by omega) N

open TrivSqZeroExt

lemma extension [Finite R] [Algebra (ZMod 2) R] (D : ModuleCat.{0} R) [Finite D]
    [Module Rᵐᵒᵖ D] [SMulCommClass R Rᵐᵒᵖ D]
    (t : D →+ ZMod 2) (ht : ∀ (r : R) (z : D), t (r • z) = t (MulOpposite.op r • z))
    (h₁ : ∀ r : R, r ≠ 0 → ∃ z : D, t (r • z) ≠ 0)
    (h₂ : ∀ z : D, z ≠ 0 → ∃ r : R, t (r • z) ≠ 0)
    (d : ℕ) (hd : HasProjectiveDimensionLE D d) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra (ZMod 2) B) (_ : Finite B)
      (f : R →+* B) (p : B →+* R), p.comp f = RingHom.id R ∧ IsSymmetricAlgebra (ZMod 2) B ∧
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) d := by
  let B := TrivSqZeroExt R D
  let f : R →+* B := inlHom R D
  let p : B →+* R :=
    { toFun := TrivSqZeroExt.fst
      map_one' := fst_one
      map_mul' := fst_mul
      map_zero' := fst_zero
      map_add' := fst_add }
  have hf : p.comp f = RingHom.id R := by ext; rfl
  let k := f.comp (algebraMap (ZMod 2) R)
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let alg : Algebra (ZMod 2) B := k.toAlgebra' (by
    intro a b
    rcases h01 a with rfl|rfl <;> simp)
  have : Finite B := inferInstanceAs (Finite (R × D))
  let T := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  refine ⟨B, inferInstance, alg, inferInstance, f, p, hf, ?_, ?_⟩
  · let l : B →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ t (TrivSqZeroExt.snd x)
        map_add' := fun a b ↦ map_add t (TrivSqZeroExt.snd a) (TrivSqZeroExt.snd b)
        map_smul' := fun a x ↦ by
          rcases h01 a with rfl | rfl <;> simp }
    have hl (a b : B) : l (a*b) =
        t (TrivSqZeroExt.fst a • TrivSqZeroExt.snd b) +
        t (TrivSqZeroExt.fst b • TrivSqZeroExt.snd a) := by
      change t (TrivSqZeroExt.snd (a * b)) = _
      rw [snd_mul, map_add, ht (TrivSqZeroExt.fst b)]
    refine ⟨l, fun a b ↦ by rw [hl, hl, add_comm], fun a ha ↦ ?_⟩
    by_cases h : TrivSqZeroExt.fst a = 0
    · have ne : TrivSqZeroExt.snd a ≠ 0 := fun hm ↦ ha (TrivSqZeroExt.ext h hm)
      obtain ⟨r, hr⟩ := h₂ _ ne
      exact ⟨inl r, by rw [hl, h, zero_smul, map_zero, zero_add]; exact hr⟩
    · obtain ⟨z, hz⟩ := h₁ _ h
      exact ⟨inr z, by rw [hl, fst_inr, zero_smul, map_zero, add_zero]; exact hz⟩
  · letI : Module R B := T.isModule
    let i : D ⟶ T := ModuleCat.ofHom (X := D) (Y := T)
      { toFun := fun z ↦ inr z
        map_add' := inr_add R
        map_smul' := fun a z ↦ by
          change inr (a • z) = (inl a : B) * inr z
          ext <;> simp }
    let q : T ⟶ ModuleCat.of R R := ModuleCat.ofHom (X := T) (Y := ModuleCat.of R R)
      { toFun := fun a ↦ p a
        map_add' := map_add p
        map_smul' := fun a z ↦ by
          change p (f a * (show B from z)) = a * p z
          rw [map_mul, show p (f a) = a from rfl] }
    have e : i ≫ q = 0 := by ext; rfl
    let S := ShortComplex.mk i q e
    have hs : S.ShortExact := by
      refine { exact := (ShortComplex.moduleCat_exact_iff _).2 ?_
               mono_f := (ModuleCat.mono_iff_injective i).2 inr_injective
               epi_g := (ModuleCat.epi_iff_surjective q).2 (fun r ↦ ⟨f r, rfl⟩) }
      intro x hx
      exact ⟨TrivSqZeroExt.snd (show B from x), TrivSqZeroExt.ext (Eq.symm hx) rfl⟩
    exact hs.hasProjectiveDimensionLT_X₂ (d+1) hd
      (inferInstanceAs (HasProjectiveDimensionLT (ModuleCat.of R R) (d+1)))

lemma trivial_extension [Finite R] [Algebra (ZMod 2) R] (d : ℕ)
    (hd : HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra (ZMod 2) B) (_ : Finite B)
      (f : R →+* B) (p : B →+* R), p.comp f = RingHom.id R ∧ IsSymmetricAlgebra (ZMod 2) B ∧
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) d := by
  let k := algebraMap (ZMod 2) R
  let L := (ModuleCat.restrictScalars k).obj (ModuleCat.of R R)
  let K := ModuleCat.of (ZMod 2) (ZMod 2)
  let D := (ModuleCat.coextendScalars k).obj K
  let E := ModuleCat.CoextendScalars.equiv k K
  let ev (z : D) (r : R) : ZMod 2 := E z r
  have ev_ext {z w : D} (h : ∀ r : R, ev z r = ev w r) : z = w :=
    E.injective (LinearMap.ext h)
  let mult (a : R) : L →ₗ[ZMod 2] L :=
    { toFun := fun r ↦ a * (show R from r)
      map_add' := fun x y ↦ mul_add a (show R from x) (show R from y)
      map_smul' := fun c x ↦ by
        change a * (algebraMap (ZMod 2) R c * (show R from x)) =
          algebraMap (ZMod 2) R c * (a * (show R from x))
        rw [← mul_assoc, ← Algebra.commutes, mul_assoc] }
  let right (a : Rᵐᵒᵖ) (z : D) : D := E.symm ((E z).comp (mult a.unop))
  letI : Module Rᵐᵒᵖ D :=
    { smul := right
      one_smul := fun z ↦ ev_ext fun r ↦ by
        change ev z (1 * r) = ev z r
        rw [one_mul]
      mul_smul := fun a b z ↦ ev_ext fun r ↦ by
        change ev z (b.unop * a.unop * r) = ev z (b.unop * (a.unop * r))
        rw [mul_assoc]
      smul_add := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      add_smul := fun a b z ↦ ev_ext fun r ↦ by
        change ev z ((a.unop + b.unop) * r) = ev z (a.unop*r) + ev z (b.unop*r)
        rw [add_mul]
        exact map_add (E z) _ _
      zero_smul := fun z ↦ ev_ext fun r ↦ by
        change ev z (0 * r) = 0
        rw [zero_mul]
        exact map_zero (E z) }
  have : SMulCommClass R Rᵐᵒᵖ D := ⟨fun a b z ↦ ev_ext fun r ↦ by
    change ev z (b.unop * (r * a)) = ev z (b.unop * r * a)
    rw [mul_assoc]⟩
  let t : D →+ ZMod 2 :=
    { toFun := fun z ↦ ev z 1
      map_add' := fun _ _ ↦ rfl
      map_zero' := rfl }
  have et (a : R) (z : D) : t (a • z) = ev z a := by
    change ev z (1 * a) = _
    rw [one_mul]
  have : Finite L := inferInstanceAs (Finite R)
  have : Finite K := inferInstanceAs (Finite (ZMod 2))
  have : Finite (L →ₗ[ZMod 2] K) := Finite.of_injective
    (fun f : L →ₗ[ZMod 2] K ↦ (f : L → K)) DFunLike.coe_injective
  have : Finite D := Finite.of_injective E E.injective
  apply extension D t _ _ _ d hd
  · intro a z
    rw [et]
    change ev z a = ev z (a * 1)
    rw [mul_one]
  · intro a ha
    obtain ⟨w, hw⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2)
      (show (a : L) ≠ 0 from ha)
    let w' : L →ₗ[ZMod 2] K :=
      { toFun := fun x ↦ w x
        map_add' := fun x y ↦ map_add w x y
        map_smul' := fun c x ↦ by
          change w (algebraMap (ZMod 2) R c * (show R from x)) = c • w x
          rw [← Algebra.smul_def, map_smul] }
    refine ⟨E.symm w', ?_⟩
    rw [et]
    exact hw
  · intro z hz
    by_contra! h
    apply hz
    apply ev_ext
    intro r
    rw [← et]
    exact h r

end MO280351.Transfer

theorem OMA.solution : OMA.R_mo_280351_R1.H2 := by
  intro R rr ar fr d X N fx fn hd hx hn
  obtain ⟨B, rb, ab, fb, f, p, hp, hB, hb⟩ :=
    MO280351.Transfer.trivial_extension d hd
  obtain ⟨U, V, hu, hv, hne, hall⟩ := MO280351.Transfer.transfer f p hp d X N hb hx hn
  exact ⟨B, rb, ab, fb, U, V, hB, hu, hv, hne, hall⟩
