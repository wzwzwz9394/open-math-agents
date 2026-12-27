import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2`
(Non-Jacobson normal regular element patching):
If `T` is left Noetherian, `x : T` is a normal left-regular element generating a two-sided
ideal `I = Ideal.span {x}`, `leftGlobalDim (T ⧸ I) ≤ d₁`, and `f : T →+* S` is an Ore
localization inverting `x` with `leftGlobalDim S ≤ d₂`, then every finitely generated
`x`-torsion-free left `T`-module `K` satisfies `HasProjectiveDimensionLE K (max (d₁ + 1) d₂)`.
Hence every cyclic left `T`-module `T ⧸ J` has `projDim T (T ⧸ J) ≤ max (d₁ + 1) d₂ + 1 < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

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

section NormalPatch

variable {T : Type} [Ring T] {x : T} {I : Ideal T} [I.IsTwoSided]

/-! ### Normal regular automorphism -/

lemma x_right_reg {S : Type} [Ring S] (f : T →+* S)
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (a : T) (ha : a * x = 0) : a = 0 := by
  apply hf_inj
  have h1 : f a * f x = 0 := by
    rw [← map_mul, ha, map_zero]
  exact hfx.mul_left_eq_zero.mp h1

lemma exists_mul_x_eq (hI : I = Ideal.span ({x} : Set T)) (t : T) :
    ∃ s : T, s * x = x * t := by
  have hxI : x ∈ I := by
    rw [hI]
    exact Ideal.subset_span rfl
  have hxt : x * t ∈ I := Ideal.IsTwoSided.mul_mem_of_left t hxI
  rw [hI, Submodule.mem_span_singleton] at hxt
  rcases hxt with ⟨s, hs⟩
  exact ⟨s, hs⟩

noncomputable def phiEquiv {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0) :
    T ≃+* T := by
  let toF : T → T := fun s => Classical.choose (hx_norm s)
  have htoF : ∀ s : T, s * x = x * toF s := fun s => Classical.choose_spec (hx_norm s)
  let invF : T → T := fun t => Classical.choose (exists_mul_x_eq hI t)
  have hinvF : ∀ t : T, invF t * x = x * t := fun t => Classical.choose_spec (exists_mul_x_eq hI t)
  have hcancel_l : ∀ a b : T, x * a = x * b → a = b := fun a b h => by
    have : x * (a - b) = 0 := by rw [mul_sub, h, sub_self]
    exact sub_eq_zero.mp (hx_lreg _ this)
  have hcancel_r : ∀ a b : T, a * x = b * x → a = b := fun a b h => by
    have : (a - b) * x = 0 := by rw [sub_mul, h, sub_self]
    exact sub_eq_zero.mp (x_right_reg f hfx hf_inj _ this)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun s => hcancel_r _ _ (by rw [hinvF, ← htoF])
      right_inv := fun t => hcancel_l _ _ (by rw [← htoF, hinvF])
      map_mul' := fun a b => hcancel_l _ _ (by
        rw [← htoF, mul_assoc, htoF b, ← mul_assoc, htoF a, mul_assoc])
      map_add' := fun a b => hcancel_l _ _ (by
        rw [← htoF, add_mul, htoF a, htoF b, ← mul_add]) }

lemma mul_x_eq_phi {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0) (s : T) :
    s * x = x * phiEquiv f hx_lreg hx_norm hI hfx hf_inj s :=
  Classical.choose_spec (hx_norm s)

lemma phi_symm_mul_x {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0) (t : T) :
    (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm t * x = x * t :=
  Classical.choose_spec (exists_mul_x_eq hI t)

lemma phi_symm_x {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0) :
    (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm x = x := by
  have h1 : ((phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm x - x) * x = 0 := by
    rw [sub_mul, phi_symm_mul_x, sub_self]
  exact sub_eq_zero.mp (x_right_reg f hfx hf_inj _ h1)

def iterRingHom (e : T ≃+* T) : ℕ → (T →+* T)
  | 0 => RingHom.id T
  | k + 1 => (iterRingHom e k).comp e.toRingHom

lemma iterRingHom_zero (e : T ≃+* T) (t : T) : iterRingHom e 0 t = t := rfl

lemma iterRingHom_succ (e : T ≃+* T) (k : ℕ) (t : T) :
    iterRingHom e (k + 1) t = iterRingHom e k (e t) := rfl

lemma iterRingHom_add (e : T ≃+* T) (a b : ℕ) (t : T) :
    iterRingHom e (a + b) t = iterRingHom e a (iterRingHom e b t) := by
  induction b generalizing t with
  | zero => simp [iterRingHom]
  | succ b ih =>
    rw [← Nat.add_assoc, iterRingHom_succ, iterRingHom_succ, ih]

lemma iterRingHom_fix (e : T ≃+* T) (he : e x = x) : ∀ k : ℕ, iterRingHom e k x = x
  | 0 => rfl
  | k + 1 => by rw [iterRingHom_succ, he, iterRingHom_fix e he k]

lemma iterRingHom_mul_pow_x {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0) :
    ∀ (k : ℕ) (t : T),
      iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t * x ^ k = x ^ k * t := by
  intro k
  induction k with
  | zero => intro t; simp [iterRingHom]
  | succ k ih =>
    intro t
    rw [iterRingHom_succ, pow_succ, ← mul_assoc, ih, mul_assoc, phi_symm_mul_x, ← mul_assoc]

lemma units_inv_pow_mul_pow {S : Type} [Ring S] (u : Sˣ) :
    ∀ k : ℕ, ((u⁻¹ : Sˣ) : S) ^ k * (u : S) ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc ((u⁻¹ : Sˣ) : S) (u : S),
      Units.inv_mul, one_mul, units_inv_pow_mul_pow u k]

lemma units_pow_mul_inv_pow {S : Type} [Ring S] (u : Sˣ) :
    ∀ k : ℕ, (u : S) ^ k * ((u⁻¹ : Sˣ) : S) ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (u : S) ((u⁻¹ : Sˣ) : S),
      Units.mul_inv, one_mul, units_pow_mul_inv_pow u k]

lemma f_mul_uinv_pow {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (k : ℕ) (t : T) :
    f t * ((hfx.unit⁻¹ : Sˣ) : S) ^ k =
      ((hfx.unit⁻¹ : Sˣ) : S) ^ k *
        f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t) := by
  let u : Sˣ := hfx.unit
  have hu : (u : S) = f x := hfx.unit_spec
  have hmul_inv : ((u⁻¹ : Sˣ) : S) ^ k * (u : S) ^ k = 1 := units_inv_pow_mul_pow u k
  have hinv_mul : (u : S) ^ k * ((u⁻¹ : Sˣ) : S) ^ k = 1 := units_pow_mul_inv_pow u k
  have h1 : (u : S) ^ k * (f t * ((u⁻¹ : Sˣ) : S) ^ k) * (u : S) ^ k =
      (u : S) ^ k * (((u⁻¹ : Sˣ) : S) ^ k *
        f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t)) * (u : S) ^ k := by
    calc (u : S) ^ k * (f t * ((u⁻¹ : Sˣ) : S) ^ k) * (u : S) ^ k
        = (u : S) ^ k * f t * (((u⁻¹ : Sˣ) : S) ^ k * (u : S) ^ k) := by
            simp only [mul_assoc]
      _ = (u : S) ^ k * f t := by rw [hmul_inv, mul_one]
      _ = f (x ^ k * t) := by rw [hu, map_mul, map_pow]
      _ = f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t * x ^ k) := by
            rw [iterRingHom_mul_pow_x]
      _ = f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t) * (u : S) ^ k := by
            rw [map_mul, map_pow, hu]
      _ = ((u : S) ^ k * ((u⁻¹ : Sˣ) : S) ^ k) *
            f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t) * (u : S) ^ k := by
            rw [hinv_mul, one_mul]
      _ = (u : S) ^ k * (((u⁻¹ : Sˣ) : S) ^ k *
            f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t)) * (u : S) ^ k := by
            simp only [mul_assoc]
  calc f t * ((u⁻¹ : Sˣ) : S) ^ k
      = (((u⁻¹ : Sˣ) : S) ^ k * (u : S) ^ k) * (f t * ((u⁻¹ : Sˣ) : S) ^ k) *
          ((u : S) ^ k * ((u⁻¹ : Sˣ) : S) ^ k) := by
            rw [hmul_inv, hinv_mul, one_mul, mul_one]
    _ = ((u⁻¹ : Sˣ) : S) ^ k * ((u : S) ^ k * (f t * ((u⁻¹ : Sˣ) : S) ^ k) * (u : S) ^ k) *
          ((u⁻¹ : Sˣ) : S) ^ k := by
            simp only [mul_assoc]
    _ = ((u⁻¹ : Sˣ) : S) ^ k * ((u : S) ^ k * (((u⁻¹ : Sˣ) : S) ^ k *
          f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t)) * (u : S) ^ k) *
          ((u⁻¹ : Sˣ) : S) ^ k := by
            rw [h1]
    _ = (((u⁻¹ : Sˣ) : S) ^ k * (u : S) ^ k) * (((u⁻¹ : Sˣ) : S) ^ k *
          f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t)) *
          ((u : S) ^ k * ((u⁻¹ : Sˣ) : S) ^ k) := by
            simp only [mul_assoc]
    _ = ((u⁻¹ : Sˣ) : S) ^ k *
          f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t) := by
            rw [hmul_inv, hinv_mul, one_mul, mul_one]

/-! ### Part 1: Quotient mod `x` and Ext vanishing for `T ⧸ I`-modules -/

def xSubmodule (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (M : Type) [AddCommGroup M] [Module T M] : Submodule T M where
  carrier := {m : M | ∃ y : M, m = x • y}
  zero_mem' := ⟨0, (smul_zero x).symm⟩
  add_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, (smul_add x y₁ y₂).symm⟩
  smul_mem' := by
    rintro s _ ⟨y, rfl⟩
    rcases hx_norm s with ⟨t, ht⟩
    exact ⟨t • y, by rw [smul_smul, ht, mul_smul]⟩

lemma mem_xSubmodule_of_mem_I (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    {M : Type} [AddCommGroup M] [Module T M] {r : T} (hr : r ∈ I) (m : M) :
    r • m ∈ xSubmodule hx_norm M := by
  rw [hI, Submodule.mem_span_singleton] at hr
  rcases hr with ⟨s, rfl⟩
  rcases hx_norm s with ⟨t, ht⟩
  refine ⟨t • m, ?_⟩
  change (s * x) • m = x • (t • m)
  rw [ht, mul_smul]

lemma mem_I_iff_exists_mul (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T)) (r : T) :
    r ∈ I ↔ ∃ t : T, r = x * t := by
  constructor
  · intro hr
    rw [hI, Submodule.mem_span_singleton] at hr
    rcases hr with ⟨s, rfl⟩
    rcases hx_norm s with ⟨t, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    have hxI : x ∈ I := by
      rw [hI]
      exact Ideal.subset_span rfl
    exact Ideal.IsTwoSided.mul_mem_of_left t hxI

def quotModule (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (M : Type) [AddCommGroup M] [Module T M] :
    Module (T ⧸ I) (M ⧸ xSubmodule hx_norm M) where
  smul r q := Quotient.liftOn₂' r q
    (fun a m => Submodule.Quotient.mk (a • m)) (by
      intro a₁ m₁ a₂ m₂ ha hm
      apply (Submodule.Quotient.eq _).mpr
      have ha' : a₁ - a₂ ∈ I := (Submodule.Quotient.eq I).mp (Quotient.sound ha)
      have hm' : m₁ - m₂ ∈ xSubmodule hx_norm M :=
        (Submodule.Quotient.eq (xSubmodule hx_norm M)).mp (Quotient.sound hm)
      have hdecomp : a₁ • m₁ - a₂ • m₂ = (a₁ - a₂) • m₁ + a₂ • (m₁ - m₂) := by
        rw [sub_smul, smul_sub]
        abel
      rw [hdecomp]
      exact (xSubmodule hx_norm M).add_mem
        (mem_xSubmodule_of_mem_I hx_norm hI ha' m₁)
        ((xSubmodule hx_norm M).smul_mem a₂ hm'))
  one_smul q := Quotient.inductionOn' q fun m => by
    change Submodule.Quotient.mk ((1 : T) • m) = Submodule.Quotient.mk m
    rw [one_smul]
  mul_smul r₁ r₂ q := Quotient.inductionOn₃' r₁ r₂ q fun a₁ a₂ m => by
    change Submodule.Quotient.mk ((a₁ * a₂) • m) = Submodule.Quotient.mk (a₁ • (a₂ • m))
    rw [mul_smul]
  smul_zero r := Quotient.inductionOn' r fun a => by
    change Submodule.Quotient.mk (a • (0 : M)) = Submodule.Quotient.mk 0
    rw [smul_zero]
  smul_add r q₁ q₂ := Quotient.inductionOn₃' r q₁ q₂ fun a m₁ m₂ => by
    change Submodule.Quotient.mk (a • (m₁ + m₂)) =
      Submodule.Quotient.mk (a • m₁) + Submodule.Quotient.mk (a • m₂)
    rw [smul_add, Submodule.Quotient.mk_add]
  add_smul r₁ r₂ q := Quotient.inductionOn₃' r₁ r₂ q fun a₁ a₂ m => by
    change Submodule.Quotient.mk ((a₁ + a₂) • m) =
      Submodule.Quotient.mk (a₁ • m) + Submodule.Quotient.mk (a₂ • m)
    rw [add_smul, Submodule.Quotient.mk_add]
  zero_smul q := Quotient.inductionOn' q fun m => by
    change Submodule.Quotient.mk ((0 : T) • m) = Submodule.Quotient.mk 0
    rw [zero_smul]

def quotMap (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (g : M →ₗ[T] N) :
    @LinearMap (T ⧸ I) (T ⧸ I) _ _ (RingHom.id (T ⧸ I))
      (M ⧸ xSubmodule hx_norm M) (N ⧸ xSubmodule hx_norm N) _ _
      (quotModule hx_norm hI M) (quotModule hx_norm hI N) := by
  letI : Module (T ⧸ I) (M ⧸ xSubmodule hx_norm M) := quotModule hx_norm hI M
  letI : Module (T ⧸ I) (N ⧸ xSubmodule hx_norm N) := quotModule hx_norm hI N
  refine
    { toFun := fun q => Quotient.liftOn' q (fun m => Submodule.Quotient.mk (g m)) (by
        intro m₁ m₂ hm
        apply (Submodule.Quotient.eq _).mpr
        have hm' : m₁ - m₂ ∈ xSubmodule hx_norm M :=
          (Submodule.Quotient.eq (xSubmodule hx_norm M)).mp (Quotient.sound hm)
        rcases hm' with ⟨y, hy⟩
        exact ⟨g y, by rw [← map_sub, hy, map_smul]⟩)
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun m₁ m₂ => by
        change Submodule.Quotient.mk (g (m₁ + m₂)) =
          Submodule.Quotient.mk (g m₁) + Submodule.Quotient.mk (g m₂)
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun r q => Quotient.inductionOn₂' r q fun a m => by
        change Submodule.Quotient.mk (g (a • m)) = Submodule.Quotient.mk (a • g m)
        rw [map_smul] }

lemma projective_quot_fin (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T)) (n : ℕ) :
    @Projective (ModuleCat.{0} (T ⧸ I)) _
      (@ModuleCat.of (T ⧸ I) _ ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) _
        (quotModule hx_norm hI (Fin n → T))) := by
  letI : Module (T ⧸ I) ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) :=
    quotModule hx_norm hI (Fin n → T)
  let φ : ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) →ₗ[T ⧸ I] (Fin n → T ⧸ I) :=
    { toFun := fun q => Quotient.liftOn' q (fun v j => Ideal.Quotient.mk I (v j)) (by
        intro v₁ v₂ hv
        funext j
        apply (Submodule.Quotient.eq I).mpr
        have hv' : v₁ - v₂ ∈ xSubmodule hx_norm (Fin n → T) :=
          (Submodule.Quotient.eq (xSubmodule hx_norm (Fin n → T))).mp (Quotient.sound hv)
        rcases hv' with ⟨w, hw⟩
        have hcomp : v₁ j - v₂ j = x * w j := congrFun hw j
        exact (mem_I_iff_exists_mul hx_norm hI (v₁ j - v₂ j)).mpr ⟨w j, hcomp⟩)
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun v₁ v₂ => by
        funext j
        exact map_add (Ideal.Quotient.mk I) (v₁ j) (v₂ j)
      map_smul' := fun r q => Quotient.inductionOn₂' r q fun a v => by
        funext j
        exact map_mul (Ideal.Quotient.mk I) a (v j) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun v₁ v₂ h => ?_) hq
      apply (Submodule.Quotient.eq _).mpr
      have hmem : ∀ j, ∃ t : T, v₁ j - v₂ j = x * t := fun j => by
        have hj : Ideal.Quotient.mk I (v₁ j) = Ideal.Quotient.mk I (v₂ j) := congrFun h j
        exact (mem_I_iff_exists_mul hx_norm hI _).mp ((Submodule.Quotient.eq I).mp hj)
      choose w hw using hmem
      exact ⟨w, funext hw⟩
    · intro g
      have hex : ∀ j, ∃ t : T, Ideal.Quotient.mk I t = g j := fun j =>
        Ideal.Quotient.mk_surjective (g j)
      choose v hv using hex
      exact ⟨Submodule.Quotient.mk v, funext hv⟩
  let e := LinearEquiv.ofBijective φ hbij
  have hfree : Module.Projective (T ⧸ I) (Fin n → T ⧸ I) := inferInstance
  have hproj : Module.Projective (T ⧸ I) ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) :=
    Module.Projective.of_equiv e.symm
  exact (IsProjective.iff_projective _).mp hproj

noncomputable def quotLiftToMod (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    {M : Type} [AddCommGroup M] [Module T M]
    (W : ModuleCat.{0} (T ⧸ I))
    (g : ModuleCat.of T M ⟶ (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W) :
    @ModuleCat.of (T ⧸ I) _ (M ⧸ xSubmodule hx_norm M) _ (quotModule hx_norm hI M) ⟶ W := by
  letI : Module (T ⧸ I) (M ⧸ xSubmodule hx_norm M) := quotModule hx_norm hI M
  refine ModuleCat.ofHom
    { toFun := fun q => Quotient.liftOn' q (fun m => g.hom m) (by
        intro m₁ m₂ hm
        have hm' : m₁ - m₂ ∈ xSubmodule hx_norm M :=
          (Submodule.Quotient.eq (xSubmodule hx_norm M)).mp (Quotient.sound hm)
        rcases hm' with ⟨y, hy⟩
        have hsub : g.hom m₁ - g.hom m₂ = (Ideal.Quotient.mk I x) • g.hom y := by
          rw [← map_sub, hy, map_smul]
          rfl
        have hx0 : Ideal.Quotient.mk I x = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, hI]
          exact Ideal.subset_span rfl
        rw [hx0, zero_smul] at hsub
        exact sub_eq_zero.mp hsub)
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun m₁ m₂ => map_add g.hom m₁ m₂
      map_smul' := fun r q => Quotient.inductionOn₂' r q fun a m => map_smul g.hom a m }

noncomputable def quotUnliftToMod (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    {M : Type} [AddCommGroup M] [Module T M]
    (W : ModuleCat.{0} (T ⧸ I))
    (u : @ModuleCat.of (T ⧸ I) _ (M ⧸ xSubmodule hx_norm M) _ (quotModule hx_norm hI M) ⟶ W) :
    ModuleCat.of T M ⟶ (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W := by
  letI : Module (T ⧸ I) (M ⧸ xSubmodule hx_norm M) := quotModule hx_norm hI M
  refine ModuleCat.ofHom
    (X := ModuleCat.of T M)
    (Y := (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W)
    { toFun := fun m => u.hom (Submodule.Quotient.mk m)
      map_add' := fun m₁ m₂ => by
        rw [Submodule.Quotient.mk_add, map_add]
        rfl
      map_smul' := fun a m => by
        change u.hom (Submodule.Quotient.mk (a • m)) = (Ideal.Quotient.mk I a) • u.hom _
        rw [← map_smul]
        rfl }

lemma ext_eq_zero_restrict_quot [IsNoetherianRing T]
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T)) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K],
        (∀ m : K, x • m = 0 → m = 0) →
        ∀ (W : ModuleCat.{0} (T ⧸ I)),
          letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
          letI : HasExt.{0} (ModuleCat.{0} (T ⧸ I)) :=
            hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (T ⧸ I))
          (∀ e : Ext.{0}
            (@ModuleCat.of (T ⧸ I) _ (K ⧸ xSubmodule hx_norm K) _ (quotModule hx_norm hI K))
            W k, e = 0) →
          ∀ e : Ext.{0} (ModuleCat.of T K)
            ((ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W) k, e = 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ K _ _ _ hxK W hW e
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    letI : HasExt.{0} (ModuleCat.{0} (T ⧸ I)) :=
      hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (T ⧸ I))
    letI : Module (T ⧸ I) (K ⧸ xSubmodule hx_norm K) := quotModule hx_norm hI K
    rcases Module.Finite.exists_fin' T K with ⟨n, p, hp⟩
    let P := Fin n → T
    let L : Submodule T P := LinearMap.ker p
    have : IsNoetherian T P := inferInstance
    have : IsNoetherian T L := inferInstance
    have : Module.Finite T L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    have hxL : ∀ l : L, x • l = 0 → l = 0 := fun l hl => by
      apply Subtype.ext
      funext j
      exact hx_lreg (l.1 j) (congrFun (congrArg Subtype.val hl) j)
    letI : Module (T ⧸ I) (P ⧸ xSubmodule hx_norm P) := quotModule hx_norm hI P
    letI : Module (T ⧸ I) (L ⧸ xSubmodule hx_norm L) := quotModule hx_norm hI L
    let iBar : (L ⧸ xSubmodule hx_norm L) →ₗ[T ⧸ I] (P ⧸ xSubmodule hx_norm P) :=
      quotMap hx_norm hI L.subtype
    let pBar : (P ⧸ xSubmodule hx_norm P) →ₗ[T ⧸ I] (K ⧸ xSubmodule hx_norm K) :=
      quotMap hx_norm hI p
    have hiBar_inj : Function.Injective iBar := by
      intro z₁ z₂ hz
      refine Quotient.inductionOn₂' z₁ z₂ (fun l₁ l₂ h => ?_) hz
      apply (Submodule.Quotient.eq _).mpr
      have h' : l₁.1 - l₂.1 ∈ xSubmodule hx_norm P := (Submodule.Quotient.eq _).mp h
      rcases h' with ⟨v, hv⟩
      have hpv : p v = 0 := by
        apply hxK
        rw [← map_smul, ← hv, map_sub, l₁.2, l₂.2, sub_self]
      exact ⟨⟨v, hpv⟩, Subtype.ext hv⟩
    have hpBar_surj : Function.Surjective pBar := by
      intro q
      refine Quotient.inductionOn' q fun k => ?_
      rcases hp k with ⟨v, rfl⟩
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    have hcompBar : ModuleCat.ofHom iBar ≫ ModuleCat.ofHom pBar = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      refine Quotient.inductionOn' z fun l => ?_
      change Submodule.Quotient.mk (p l.1) = 0
      rw [l.2, Submodule.Quotient.mk_zero]
    have hexactBar : Function.Exact iBar pBar := by
      intro u
      constructor
      · intro hu
        refine Quotient.inductionOn' u (fun v h => ?_) hu
        have h' : p v ∈ xSubmodule hx_norm K := (Submodule.Quotient.mk_eq_zero _).mp h
        rcases h' with ⟨k, hk⟩
        rcases hp k with ⟨w, rfl⟩
        have hl : v - x • w ∈ L := by
          show p (v - x • w) = 0
          rw [map_sub, map_smul, hk, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨v - x • w, hl⟩, ?_⟩
        apply (Submodule.Quotient.eq _).mpr
        refine ⟨-w, ?_⟩
        change (v - x • w) - v = x • (-w)
        rw [smul_neg]
        abel
      · rintro ⟨z, rfl⟩
        exact Quotient.inductionOn' z fun l => by
          show Submodule.Quotient.mk (p l.1) = 0
          rw [l.2, Submodule.Quotient.mk_zero]
    let CBar : ShortComplex (ModuleCat.{0} (T ⧸ I)) :=
      ShortComplex.mk (ModuleCat.ofHom iBar) (ModuleCat.ofHom pBar) hcompBar
    have hCBar : CBar.ShortExact :=
      ModuleCat.shortComplex_shortExact CBar hexactBar hiBar_inj hpBar_surj
    have hPBar_proj : Projective CBar.X₂ := projective_quot_fin hx_norm hI n
    have hcompT : ModuleCat.ofHom L.subtype ≫ ModuleCat.ofHom p = 0 := by
      ext l
      exact l.2
    let CT : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom L.subtype) (ModuleCat.ofHom p) hcompT
    have hCT : CT.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨l, rfl⟩
          exact l.2
      · exact Subtype.val_injective
      · exact hp
    have hP_proj : Projective CT.X₂ := (IsProjective.iff_projective P).mp inferInstance
    have : HasProjectiveDimensionLT CT.X₂ 1 := projective_iff_hasProjectiveDimensionLT_one.mp hP_proj
    have he_p : (Ext.mk₀ CT.g).comp e (zero_add (m + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (by omega)
    rcases Ext.contravariant_sequence_exact₃ hCT _ e he_p (n₀ := m) (by omega) with ⟨e₁, he₁⟩
    cases m with
    | zero =>
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective CT.X₁ _).2 e₁
      let gBar : CBar.X₁ ⟶ W := quotLiftToMod hx_norm hI W g
      have hBar0 : hCBar.extClass.comp (Ext.mk₀ gBar) (by omega : 1 + 0 = 1) = 0 := hW _
      rcases Ext.contravariant_sequence_exact₁ hCBar W (Ext.mk₀ gBar)
          (by omega : 1 + 0 = 1) hBar0 with ⟨uBar₀, huBar₀⟩
      obtain ⟨uBar, rfl⟩ := (Ext.mk₀_bijective CBar.X₂ W).2 uBar₀
      rw [Ext.mk₀_comp_mk₀] at huBar₀
      have huBar_eq : CBar.f ≫ uBar = gBar := (Ext.mk₀_bijective CBar.X₁ W).1 huBar₀
      let u : CT.X₂ ⟶ (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W :=
        quotUnliftToMod hx_norm hI W uBar
      have hgu : CT.f ≫ u = g := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro l
        change uBar.hom (Submodule.Quotient.mk l.1) = g.hom l
        have h1 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp huBar_eq)
          (Submodule.Quotient.mk l)
        exact h1
      rw [← he₁, ← hgu, ← Ext.mk₀_comp_mk₀]
      exact hCT.extClass_comp_assoc (Ext.mk₀ u)
    | succ m' =>
      have : HasProjectiveDimensionLT CBar.X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp hPBar_proj
      have hLBar : ∀ y : Ext.{0} CBar.X₁ W (m' + 1), y = 0 := fun y => by
        have hy0 : hCBar.extClass.comp y (by omega : 1 + (m' + 1) = m' + 2) = 0 := hW _
        rcases Ext.contravariant_sequence_exact₁ hCBar W y
            (by omega : 1 + (m' + 1) = m' + 2) hy0 with ⟨z, hz⟩
        have hz0 : z = 0 := Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT z 1 (by omega)
        rw [← hz, hz0, Ext.comp_zero]
      have he₁0 : e₁ = 0 := ih (by omega) L hxL W hLBar e₁
      rw [← he₁, he₁0, Ext.comp_zero]

def modQuotOfXZero (hI : I = Ideal.span ({x} : Set T))
    (V : Type) [AddCommGroup V] [Module T V]
    (hV : ∀ v : V, x • v = 0) : Module (T ⧸ I) V where
  smul r v := Quotient.liftOn' r (fun a => a • v) (by
    intro a₁ a₂ ha
    have ha' : a₁ - a₂ ∈ I := (Submodule.Quotient.eq I).mp (Quotient.sound ha)
    rw [hI, Submodule.mem_span_singleton] at ha'
    rcases ha' with ⟨s, hs⟩
    have hsub : a₁ • v - a₂ • v = 0 := by
      rw [← sub_smul, ← hs, smul_eq_mul, mul_smul, hV v, smul_zero]
    exact sub_eq_zero.mp hsub)
  one_smul v := by
    change (1 : T) • v = v
    exact one_smul T v
  mul_smul r₁ r₂ v := Quotient.inductionOn₂' r₁ r₂ fun a₁ a₂ => by
    change (a₁ * a₂) • v = a₁ • (a₂ • v)
    exact mul_smul a₁ a₂ v
  smul_zero r := Quotient.inductionOn' r fun a => smul_zero a
  smul_add r v₁ v₂ := Quotient.inductionOn' r fun a => smul_add a v₁ v₂
  add_smul r₁ r₂ v := Quotient.inductionOn₂' r₁ r₂ fun a₁ a₂ => add_smul a₁ a₂ v
  zero_smul v := by
    change (0 : T) • v = 0
    exact zero_smul T v

lemma ext_eq_zero_of_x_smul_zero [IsNoetherianRing T]
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (d₁ : ℕ) (hgdI : leftGlobalDim (T ⧸ I) ≤ (d₁ : ℕ∞))
    (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
    (hxK : ∀ m : K, x • m = 0 → m = 0)
    (V : Type) [AddCommGroup V] [Module T V] (hV : ∀ v : V, x • v = 0)
    (k : ℕ) (hk : d₁ < k) :
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    ∀ e : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T V) k, e = 0 := by
  letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  letI : HasExt.{0} (ModuleCat.{0} (T ⧸ I)) :=
    hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (T ⧸ I))
  intro e
  let W : ModuleCat.{0} (T ⧸ I) := @ModuleCat.of (T ⧸ I) _ V _ (modQuotOfXZero hI V hV)
  let eIso : ModuleCat.of T V ≅ (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W :=
    { hom := ModuleCat.ofHom
        (X := ModuleCat.of T V)
        (Y := (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W)
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      inv := ModuleCat.ofHom
        (X := (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj W)
        (Y := ModuleCat.of T V)
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := by
        apply ModuleCat.hom_ext
        ext v
        rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext
        ext v
        rfl }
  have hKBar : HasProjectiveDimensionLE
      (@ModuleCat.of (T ⧸ I) _ (K ⧸ xSubmodule hx_norm K) _ (quotModule hx_norm hI K)) d₁ :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le (T ⧸ I) d₁ hgdI _
  have hW : ∀ y : Ext.{0}
      (@ModuleCat.of (T ⧸ I) _ (K ⧸ xSubmodule hx_norm K) _ (quotModule hx_norm hI K)) W k,
      y = 0 := fun y => Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT y (d₁ + 1) (by omega)
  have he' : e.comp (Ext.mk₀ eIso.hom) (add_zero k) = 0 :=
    ext_eq_zero_restrict_quot hx_lreg hx_norm hI k (by omega) K hxK W hW _
  calc e = e.comp (Ext.mk₀ (𝟙 (ModuleCat.of T V))) (add_zero k) := (Ext.comp_mk₀_id e).symm
    _ = e.comp (Ext.mk₀ (eIso.hom ≫ eIso.inv)) (add_zero k) := by rw [eIso.hom_inv_id]
    _ = e.comp ((Ext.mk₀ eIso.hom).comp (Ext.mk₀ eIso.inv) (zero_add 0)) (add_zero k) := by
          rw [Ext.mk₀_comp_mk₀]
    _ = (e.comp (Ext.mk₀ eIso.hom) (add_zero k)).comp (Ext.mk₀ eIso.inv) (add_zero k) := by
          rw [Ext.comp_assoc (a₁₂ := k) _ _ _ (add_zero k) (zero_add 0) (add_zero k)]
    _ = 0 := by rw [he', Ext.zero_comp]

/-! ### Part 2: Ext vanishing for `x`-torsion modules -/

def powXTorsionSubmodule {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (V : Type) [AddCommGroup V] [Module T V] (m : ℕ) : Submodule T V where
  carrier := {v : V | x ^ m • v = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro a b ha hb
    change x ^ m • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  smul_mem' := by
    intro r v hv
    change x ^ m • (r • v) = 0
    rw [smul_smul, ← iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj m r,
      mul_smul, hv, smul_zero]

lemma ext_eq_zero_of_pow_x_smul_zero [IsNoetherianRing T]
    {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (d₁ : ℕ) (hgdI : leftGlobalDim (T ⧸ I) ≤ (d₁ : ℕ∞))
    (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
    (hxK : ∀ m : K, x • m = 0 → m = 0)
    (k : ℕ) (hk : d₁ < k) :
    ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module T V],
      (∀ v : V, x ^ m • v = 0) →
      letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      ∀ e : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T V) k, e = 0 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ hV e
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    have hV0 : ∀ v : V, v = 0 := fun v => by
      have := hV v
      simpa using this
    have hid : 𝟙 (ModuleCat.of T V) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      exact hV0 v
    rw [← Ext.comp_mk₀_id e, hid, Ext.mk₀_zero, Ext.comp_zero]
  | succ m ih =>
    intro V _ _ hV e
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    let V₁ : Submodule T V := powXTorsionSubmodule f hx_lreg hx_norm hI hfx hf_inj V 1
    have hV₁ : ∀ v : V₁, x • v = 0 := fun v => by
      apply Subtype.ext
      have hv : x ^ 1 • v.1 = 0 := v.2
      simpa using hv
    have hVQ : ∀ q : V ⧸ V₁, x ^ m • q = 0 := fun q =>
      Quotient.inductionOn' q fun v => by
        change Submodule.Quotient.mk (x ^ m • v) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change x ^ 1 • (x ^ m • v) = 0
        rw [smul_smul, ← pow_add, add_comm]
        exact hV v
    have hcomp : ModuleCat.ofHom V₁.subtype ≫ ModuleCat.ofHom V₁.mkQ = 0 := by
      ext v
      exact (Submodule.Quotient.mk_eq_zero V₁).mpr v.2
    let CV : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom V₁.subtype) (ModuleCat.ofHom V₁.mkQ) hcomp
    have hCV : CV.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, (Submodule.Quotient.mk_eq_zero V₁).mp hv⟩, rfl⟩
        · rintro ⟨a, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero V₁).mpr a.2
      · exact Subtype.val_injective
      · exact Submodule.mkQ_surjective V₁
    have hQ0 : e.comp (Ext.mk₀ CV.g) (add_zero k) = 0 := ih (V ⧸ V₁) hVQ _
    rcases Ext.covariant_sequence_exact₂ (ModuleCat.of T K) hCV e hQ0 with ⟨e₁, he₁⟩
    have he₁0 : e₁ = 0 :=
      ext_eq_zero_of_x_smul_zero hx_lreg hx_norm hI d₁ hgdI K hxK V₁ hV₁ k hk e₁
    rw [← he₁, he₁0, Ext.zero_comp]

lemma ext_eq_zero_of_directed_union [IsNoetherianRing T] :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
        (W : Type) [AddCommGroup W] [Module T W]
        (Wsub : ℕ → Submodule T W),
        Monotone Wsub →
        (∀ w : W, ∃ m : ℕ, w ∈ Wsub m) →
        letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
        (∀ m : ℕ, ∀ e : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T (Wsub m)) k, e = 0) →
        ∀ e : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T W) k, e = 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ K _ _ _ W _ _ Wsub hmono hcov hW e
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    rcases Module.Finite.exists_fin' T K with ⟨n, p, hp⟩
    let P := Fin n → T
    let L : Submodule T P := LinearMap.ker p
    have : IsNoetherian T P := inferInstance
    have : IsNoetherian T L := inferInstance
    have : Module.Finite T L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    have hcompT : ModuleCat.ofHom L.subtype ≫ ModuleCat.ofHom p = 0 := by
      ext l
      exact l.2
    let CT : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom L.subtype) (ModuleCat.ofHom p) hcompT
    have hCT : CT.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨l, rfl⟩
          exact l.2
      · exact Subtype.val_injective
      · exact hp
    have hP_proj : Projective CT.X₂ := (IsProjective.iff_projective P).mp inferInstance
    have : HasProjectiveDimensionLT CT.X₂ 1 := projective_iff_hasProjectiveDimensionLT_one.mp hP_proj
    have he_p : (Ext.mk₀ CT.g).comp e (zero_add (m + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (by omega)
    rcases Ext.contravariant_sequence_exact₃ hCT _ e he_p (n₀ := m) (by omega) with ⟨e₁, he₁⟩
    cases m with
    | zero =>
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective CT.X₁ _).2 e₁
      rcases (Module.Finite.fg_top (R := T) (M := L)) with ⟨s, hs⟩
      let idx : L → ℕ := fun l => Classical.choose (hcov (g.hom l))
      have hidx : ∀ l : L, g.hom l ∈ Wsub (idx l) := fun l =>
        Classical.choose_spec (hcov (g.hom l))
      let M : ℕ := s.sup idx
      have hmem : ∀ l : L, g.hom l ∈ Wsub M := by
        intro l
        have hl : l ∈ Submodule.span T (s : Set L) := by
          rw [hs]
          trivial
        have hrange : LinearMap.range g.hom ≤ Wsub M := by
          rw [LinearMap.range_eq_map, ← hs, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨a, ha, rfl⟩
          exact hmono (Finset.le_sup (f := idx) ha) (hidx a)
        exact hrange ⟨l, rfl⟩
      let g₀ : CT.X₁ ⟶ ModuleCat.of T (Wsub M) :=
        ModuleCat.ofHom (g.hom.codRestrict (Wsub M) hmem)
      have hg₀_eq : g₀ ≫ ModuleCat.ofHom (Wsub M).subtype = g := by
        apply ModuleCat.hom_ext
        ext l
        rfl
      have hM0 : hCT.extClass.comp (Ext.mk₀ g₀) (by omega : 1 + 0 = 1) = 0 := hW M _
      rcases Ext.contravariant_sequence_exact₁ hCT _ (Ext.mk₀ g₀)
          (by omega : 1 + 0 = 1) hM0 with ⟨u₀, hu₀⟩
      obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective CT.X₂ _).2 u₀
      rw [Ext.mk₀_comp_mk₀] at hu₀
      have hu_eq : CT.f ≫ u = g₀ := (Ext.mk₀_bijective CT.X₁ _).1 hu₀
      have hgu : CT.f ≫ (u ≫ ModuleCat.ofHom (Wsub M).subtype) = g := by
        rw [← Category.assoc, hu_eq, hg₀_eq]
      rw [← he₁, ← hgu, ← Ext.mk₀_comp_mk₀]
      exact hCT.extClass_comp_assoc (Ext.mk₀ _)
    | succ m' =>
      have hLm : ∀ j : ℕ, ∀ y : Ext.{0} CT.X₁ (ModuleCat.of T (Wsub j)) (m' + 1), y = 0 := by
        intro j y
        have hy0 : hCT.extClass.comp y (by omega : 1 + (m' + 1) = m' + 2) = 0 := hW j _
        rcases Ext.contravariant_sequence_exact₁ hCT _ y
            (by omega : 1 + (m' + 1) = m' + 2) hy0 with ⟨z, hz⟩
        have hz0 : z = 0 := Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT z 1 (by omega)
        rw [← hz, hz0, Ext.comp_zero]
      have he₁0 : e₁ = 0 := ih (by omega) L W Wsub hmono hcov hLm e₁
      rw [← he₁, he₁0, Ext.comp_zero]

lemma ext_eq_zero_of_x_torsion [IsNoetherianRing T]
    {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (d₁ : ℕ) (hgdI : leftGlobalDim (T ⧸ I) ≤ (d₁ : ℕ∞))
    (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
    (hxK : ∀ m : K, x • m = 0 → m = 0)
    (W : Type) [AddCommGroup W] [Module T W]
    (hW : ∀ w : W, ∃ m : ℕ, x ^ m • w = 0)
    (k : ℕ) (hk : d₁ < k) :
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    ∀ e : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T W) k, e = 0 := by
  let Wsub : ℕ → Submodule T W := powXTorsionSubmodule f hx_lreg hx_norm hI hfx hf_inj W
  have hmono : Monotone Wsub := by
    intro a b hab w hw
    change x ^ b • w = 0
    have hdiff : x ^ b = x ^ (b - a) * x ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hab]
    rw [hdiff, mul_smul, hw, smul_zero]
  have hcov : ∀ w : W, ∃ m : ℕ, w ∈ Wsub m := hW
  have hWm : ∀ m : ℕ,
      letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      ∀ e : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T (Wsub m)) k, e = 0 := fun m =>
    ext_eq_zero_of_pow_x_smul_zero f hx_lreg hx_norm hI hfx hf_inj d₁ hgdI K hxK k hk m
      (Wsub m) (fun v => Subtype.ext v.2)
  exact ext_eq_zero_of_directed_union k (by omega) K W Wsub hmono hcov hWm

/-! ### Part 3: Ore localization of modules `LocMod` and Ext vanishing for `S`-modules -/

def locRel (x : T) (N : Type) [AddCommGroup N] [Module T N] (p q : ℕ × N) : Prop :=
  ∃ a b : ℕ, p.1 + a = q.1 + b ∧ x ^ a • p.2 = x ^ b • q.2

def locSetoid (x : T) (N : Type) [AddCommGroup N] [Module T N] : Setoid (ℕ × N) where
  r := locRel x N
  iseqv :=
    { refl := fun _ => ⟨0, 0, rfl, rfl⟩
      symm := fun ⟨a, b, h1, h2⟩ => ⟨b, a, h1.symm, h2.symm⟩
      trans := fun {p q r} ⟨a, b, h1, h2⟩ ⟨c, d, h3, h4⟩ => by
        refine ⟨a + c, b + d, by omega, ?_⟩
        rw [add_comm a c, pow_add, mul_smul, h2, ← mul_smul, ← pow_add, add_comm c b,
          pow_add, mul_smul, h4, ← mul_smul, ← pow_add] }

abbrev LocMod (x : T) (N : Type) [AddCommGroup N] [Module T N] : Type :=
  Quotient (locSetoid x N)

def locMk (x : T) {N : Type} [AddCommGroup N] [Module T N] (k : ℕ) (n : N) : LocMod x N :=
  Quotient.mk (locSetoid x N) (k, n)

lemma locMk_eq_iff (x : T) {N : Type} [AddCommGroup N] [Module T N]
    {k₁ k₂ : ℕ} {n₁ n₂ : N} :
    locMk x k₁ n₁ = locMk x k₂ n₂ ↔ ∃ a b : ℕ, k₁ + a = k₂ + b ∧ x ^ a • n₁ = x ^ b • n₂ :=
  Quotient.eq (r := locSetoid x N)

lemma locMk_eq_zero_iff (x : T) {N : Type} [AddCommGroup N] [Module T N]
    {k : ℕ} {n : N} :
    locMk x k n = locMk x 0 (0 : N) ↔ ∃ m : ℕ, x ^ m • n = 0 := by
  rw [locMk_eq_iff]
  constructor
  · rintro ⟨a, b, _, h⟩
    rw [smul_zero] at h
    exact ⟨a, h⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, k + m, by omega, ?_⟩
    rw [hm, smul_zero]

instance instAddCommGroupLocMod (x : T) (N : Type) [AddCommGroup N] [Module T N] :
    AddCommGroup (LocMod x N) := by
  let addFn : LocMod x N → LocMod x N → LocMod x N :=
    Quotient.lift₂ (fun p q => locMk x (p.1 + q.1) (x ^ q.1 • p.2 + x ^ p.1 • q.2)) (by
      rintro ⟨k₁, n₁⟩ ⟨l₁, m₁⟩ ⟨k₂, n₂⟩ ⟨l₂, m₂⟩ ⟨a, b, hk, hn⟩ ⟨c, d, hl, hm⟩
      apply Quotient.sound
      refine ⟨a + c, b + d, by omega, ?_⟩
      change x ^ (a + c) • (x ^ l₁ • n₁ + x ^ k₁ • m₁) =
        x ^ (b + d) • (x ^ l₂ • n₂ + x ^ k₂ • m₂)
      rw [smul_add, smul_add]
      congr 1
      · calc x ^ (a + c) • (x ^ l₁ • n₁)
            = x ^ (l₁ + c) • (x ^ a • n₁) := by
                rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
                congr 2; omega
          _ = x ^ (l₂ + d) • (x ^ b • n₂) := by rw [hl, hn]
          _ = x ^ (b + d) • (x ^ l₂ • n₂) := by
                rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
                congr 2; omega
      · calc x ^ (a + c) • (x ^ k₁ • m₁)
            = x ^ (k₁ + a) • (x ^ c • m₁) := by
                rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
                congr 2; omega
          _ = x ^ (k₂ + b) • (x ^ d • m₂) := by rw [hk, hm]
          _ = x ^ (b + d) • (x ^ k₂ • m₂) := by
                rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
                congr 2; omega)
  let negFn : LocMod x N → LocMod x N :=
    Quotient.lift (fun p => locMk x p.1 (-p.2)) (by
      rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ ⟨a, b, hk, hn⟩
      apply Quotient.sound
      refine ⟨a, b, hk, ?_⟩
      change x ^ a • (-n₁) = x ^ b • (-n₂)
      rw [smul_neg, smul_neg, hn])
  letI : Zero (LocMod x N) := ⟨locMk x 0 (0 : N)⟩
  letI : Add (LocMod x N) := ⟨addFn⟩
  letI : Neg (LocMod x N) := ⟨negFn⟩
  refine
    { add := addFn
      zero := locMk x 0 (0 : N)
      neg := negFn
      nsmul := nsmulRec
      zsmul := zsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := fun u v w => Quotient.inductionOn₃ u v w fun p q r => by
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp only [pow_zero, smul_add, smul_smul, ← pow_add]
        rw [add_assoc, add_comm r.1 q.1, add_comm r.1 p.1]
      zero_add := fun u => Quotient.inductionOn u fun p => by
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp
      add_zero := fun u => Quotient.inductionOn u fun p => by
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp
      add_comm := fun u v => Quotient.inductionOn₂ u v fun p q => by
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp only [pow_zero, one_smul]
        rw [add_comm]
      neg_add_cancel := fun u => Quotient.inductionOn u fun p => by
        apply Quotient.sound
        refine ⟨0, p.1 + p.1, by omega, ?_⟩
        simp [smul_neg] }

lemma locMk_add (x : T) {N : Type} [AddCommGroup N] [Module T N]
    (k₁ k₂ : ℕ) (n₁ n₂ : N) :
    locMk x k₁ n₁ + locMk x k₂ n₂ = locMk x (k₁ + k₂) (x ^ k₂ • n₁ + x ^ k₁ • n₂) := rfl

lemma locMk_zero (x : T) {N : Type} [AddCommGroup N] [Module T N] :
    (0 : LocMod x N) = locMk x 0 (0 : N) := rfl

noncomputable def locSmulAux {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    {N : Type} [AddCommGroup N] [Module T N] (j : ℕ) (t : T) :
    LocMod x N → LocMod x N :=
  Quotient.lift
    (fun p => locMk x (j + p.1)
      (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm p.1 t • p.2))
    (by
      rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ ⟨a, b, hk, hn⟩
      apply Quotient.sound
      refine ⟨a, b, by omega, ?_⟩
      change x ^ a • (iterRingHom _ k₁ t • n₁) = x ^ b • (iterRingHom _ k₂ t • n₂)
      calc x ^ a • (iterRingHom _ k₁ t • n₁)
          = (x ^ a * iterRingHom _ k₁ t) • n₁ := smul_smul _ _ _
        _ = (iterRingHom _ (a + k₁) t * x ^ a) • n₁ := by
              rw [← iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj a, ← iterRingHom_add]
        _ = iterRingHom _ (a + k₁) t • (x ^ a • n₁) := mul_smul _ _ _
        _ = iterRingHom _ (b + k₂) t • (x ^ b • n₂) := by
              have hab : a + k₁ = b + k₂ := by omega
              rw [hab, hn]
        _ = (iterRingHom _ (b + k₂) t * x ^ b) • n₂ := (mul_smul _ _ _).symm
        _ = (x ^ b * iterRingHom _ k₂ t) • n₂ := by
              rw [iterRingHom_add, iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj b]
        _ = x ^ b • (iterRingHom _ k₂ t • n₂) := (smul_smul _ _ _).symm)

lemma locSmulAux_eq_of_ore {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    {N : Type} [AddCommGroup N] [Module T N]
    {s : S} {j₁ j₂ : ℕ} {t₁ t₂ : T}
    (h₁ : (f x) ^ j₁ * s = f t₁) (h₂ : (f x) ^ j₂ * s = f t₂) (q : LocMod x N) :
    locSmulAux f hx_lreg hx_norm hI hfx hf_inj j₁ t₁ q =
      locSmulAux f hx_lreg hx_norm hI hfx hf_inj j₂ t₂ q := by
  have ht : x ^ j₂ * t₁ = x ^ j₁ * t₂ := by
    have h12 : f (x ^ j₂ * t₁) = f (x ^ j₁ * t₂) := by
      calc f (x ^ j₂ * t₁)
          = (f x) ^ j₂ * f t₁ := by rw [map_mul, map_pow]
        _ = (f x) ^ j₂ * ((f x) ^ j₁ * s) := by rw [h₁]
        _ = (f x) ^ (j₂ + j₁) * s := by rw [← mul_assoc, ← pow_add]
        _ = (f x) ^ (j₁ + j₂) * s := by rw [add_comm]
        _ = (f x) ^ j₁ * ((f x) ^ j₂ * s) := by rw [pow_add, mul_assoc]
        _ = (f x) ^ j₁ * f t₂ := by rw [h₂]
        _ = f (x ^ j₁ * t₂) := by rw [map_mul, map_pow]
    have hdiff : f (x ^ j₂ * t₁ - x ^ j₁ * t₂) = 0 := by
      rw [map_sub, h12, sub_self]
    exact sub_eq_zero.mp (hf_inj _ hdiff)
  refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
  apply Quotient.sound
  refine ⟨j₂, j₁, by omega, ?_⟩
  change x ^ j₂ • (iterRingHom _ k t₁ • n) = x ^ j₁ • (iterRingHom _ k t₂ • n)
  let φk := iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k
  have hφx : φk x = x := iterRingHom_fix _ (phi_symm_x f hx_lreg hx_norm hI hfx hf_inj) k
  have hφt : x ^ j₂ * φk t₁ = x ^ j₁ * φk t₂ := by
    have := congrArg φk ht
    simpa [map_mul, map_pow, hφx] using this
  rw [smul_smul, smul_smul, hφt]

noncomputable def locModule {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    (N : Type) [AddCommGroup N] [Module T N] : Module S (LocMod x N) := by
  let smulFn : S → LocMod x N → LocMod x N := fun s q =>
    locSmulAux f hx_lreg hx_norm hI hfx hf_inj
      (Classical.choose (hS_ore s))
      (Classical.choose (Classical.choose_spec (hS_ore s))) q
  have hsmul_eq : ∀ (s : S) (j : ℕ) (t : T), (f x) ^ j * s = f t →
      ∀ q : LocMod x N, smulFn s q = locSmulAux f hx_lreg hx_norm hI hfx hf_inj j t q := by
    intro s j t h q
    exact locSmulAux_eq_of_ore f hx_lreg hx_norm hI hfx hf_inj
      (Classical.choose_spec (Classical.choose_spec (hS_ore s))) h q
  refine
    { smul := smulFn
      one_smul := fun q => by
        show smulFn 1 q = q
        rw [hsmul_eq 1 0 1 (by simp) q]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp [map_one]
      mul_smul := fun s₁ s₂ q => by
        show smulFn (s₁ * s₂) q = smulFn s₁ (smulFn s₂ q)
        rcases hS_ore s₁ with ⟨j₁, t₁, h₁⟩
        rcases hS_ore s₂ with ⟨j₂, t₂, h₂⟩
        let t₁' := iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm j₂ t₁
        have h12 : (f x) ^ (j₁ + j₂) * (s₁ * s₂) = f (t₁' * t₂) := by
          calc (f x) ^ (j₁ + j₂) * (s₁ * s₂)
              = (f x) ^ j₂ * ((f x) ^ j₁ * s₁) * s₂ := by
                  rw [add_comm, pow_add]; simp only [mul_assoc]
            _ = ((f x) ^ j₂ * f t₁) * s₂ := by rw [h₁]
            _ = f (x ^ j₂ * t₁) * s₂ := by rw [map_mul, map_pow]
            _ = f (t₁' * x ^ j₂) * s₂ := by
                  rw [iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj j₂ t₁]
            _ = f t₁' * ((f x) ^ j₂ * s₂) := by rw [map_mul, map_pow, mul_assoc]
            _ = f t₁' * f t₂ := by rw [h₂]
            _ = f (t₁' * t₂) := (map_mul f t₁' t₂).symm
        rw [hsmul_eq (s₁ * s₂) (j₁ + j₂) (t₁' * t₂) h12 q,
          hsmul_eq s₂ j₂ t₂ h₂ q, hsmul_eq s₁ j₁ t₁ h₁]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp only [pow_zero, one_smul]
        change iterRingHom _ k (t₁' * t₂) • n =
          iterRingHom _ (j₂ + k) t₁ • (iterRingHom _ k t₂ • n)
        rw [map_mul, mul_smul, ← iterRingHom_add, add_comm k j₂]
      smul_zero := fun s => by
        show smulFn s 0 = 0
        rcases hS_ore s with ⟨j, t, h⟩
        rw [hsmul_eq s j t h]
        apply Quotient.sound
        refine ⟨0, j, by omega, ?_⟩
        simp
      smul_add := fun s q₁ q₂ => by
        show smulFn s (q₁ + q₂) = smulFn s q₁ + smulFn s q₂
        rcases hS_ore s with ⟨j, t, h⟩
        rw [hsmul_eq s j t h, hsmul_eq s j t h, hsmul_eq s j t h]
        refine Quotient.inductionOn₂ q₁ q₂ fun ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ => ?_
        apply Quotient.sound
        refine ⟨j, 0, by omega, ?_⟩
        change x ^ j • (iterRingHom _ (k₁ + k₂) t • (x ^ k₂ • n₁ + x ^ k₁ • n₂)) =
          x ^ 0 • (x ^ (j + k₂) • (iterRingHom _ k₁ t • n₁) +
            x ^ (j + k₁) • (iterRingHom _ k₂ t • n₂))
        rw [pow_zero, one_smul, smul_add, smul_add]
        congr 1
        · rw [smul_smul, smul_smul, smul_smul,
            ← iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj (j + k₂),
            ← iterRingHom_add]
          have hcomm : x ^ j * (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm
              (k₁ + k₂) t * x ^ k₂) =
            iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm (j + k₂ + k₁) t *
              x ^ (j + k₂) := by
            rw [← mul_assoc, ← iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj j,
              ← iterRingHom_add, mul_assoc, ← pow_add]
            have hidx : j + (k₁ + k₂) = j + k₂ + k₁ := by omega
            rw [hidx]
          rw [mul_assoc, hcomm]
        · rw [smul_smul, smul_smul, smul_smul,
            ← iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj (j + k₁),
            ← iterRingHom_add]
          have hcomm : x ^ j * (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm
              (k₁ + k₂) t * x ^ k₁) =
            iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm (j + k₁ + k₂) t *
              x ^ (j + k₁) := by
            rw [← mul_assoc, ← iterRingHom_mul_pow_x f hx_lreg hx_norm hI hfx hf_inj j,
              ← iterRingHom_add, mul_assoc, ← pow_add]
            have hidx : j + (k₁ + k₂) = j + k₁ + k₂ := by omega
            rw [hidx]
          rw [mul_assoc, hcomm]
      add_smul := fun s₁ s₂ q => by
        show smulFn (s₁ + s₂) q = smulFn s₁ q + smulFn s₂ q
        rcases hS_ore s₁ with ⟨j₁, t₁, h₁⟩
        rcases hS_ore s₂ with ⟨j₂, t₂, h₂⟩
        have h12 : (f x) ^ (j₁ + j₂) * (s₁ + s₂) = f (x ^ j₂ * t₁ + x ^ j₁ * t₂) := by
          rw [mul_add, map_add, map_mul, map_mul, map_pow, map_pow]
          congr 1
          · rw [add_comm, pow_add, mul_assoc, h₁]
          · rw [pow_add, mul_assoc, h₂]
        rw [hsmul_eq (s₁ + s₂) (j₁ + j₂) (x ^ j₂ * t₁ + x ^ j₁ * t₂) h12 q,
          hsmul_eq s₁ j₁ t₁ h₁ q, hsmul_eq s₂ j₂ t₂ h₂ q]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        refine ⟨k, 0, by omega, ?_⟩
        change x ^ k • (iterRingHom _ k (x ^ j₂ * t₁ + x ^ j₁ * t₂) • n) =
          x ^ 0 • (x ^ (j₂ + k) • (iterRingHom _ k t₁ • n) +
            x ^ (j₁ + k) • (iterRingHom _ k t₂ • n))
        let φk := iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k
        have hφx : φk x = x := iterRingHom_fix _ (phi_symm_x f hx_lreg hx_norm hI hfx hf_inj) k
        rw [pow_zero, one_smul, map_add, map_mul, map_mul, map_pow, map_pow, hφx,
          add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          ← mul_assoc, ← pow_add, add_comm k j₂,
          ← mul_assoc, ← pow_add, add_comm k j₁]
      zero_smul := fun q => by
        show smulFn 0 q = 0
        rw [hsmul_eq 0 0 0 (by simp) q]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        refine ⟨0, k, by omega, ?_⟩
        simp [map_zero] }

lemma locModule_smul_mk {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    {N : Type} [AddCommGroup N] [Module T N]
    (s : S) (j : ℕ) (t : T) (h : (f x) ^ j * s = f t) (k : ℕ) (n : N) :
    letI : Module S (LocMod x N) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N
    s • locMk x k n =
      locMk x (j + k) (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t • n) := by
  letI : Module S (LocMod x N) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N
  exact locSmulAux_eq_of_ore f hx_lreg hx_norm hI hfx hf_inj
    (Classical.choose_spec (Classical.choose_spec (hS_ore s))) h (locMk x k n)

noncomputable def locMap {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (g : M →ₗ[T] N) :
    @LinearMap S S _ _ (RingHom.id S) (LocMod x M) (LocMod x N) _ _
      (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore M)
      (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N) := by
  letI : Module S (LocMod x M) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore M
  letI : Module S (LocMod x N) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N
  refine
    { toFun := Quotient.lift (fun p => locMk x p.1 (g p.2)) (by
        rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ ⟨a, b, hk, hm⟩
        apply Quotient.sound
        refine ⟨a, b, hk, ?_⟩
        change x ^ a • g m₁ = x ^ b • g m₂
        rw [← map_smul, ← map_smul, hm])
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ => by
        show locMk x (k₁ + k₂) (g (x ^ k₂ • m₁ + x ^ k₁ • m₂)) =
          locMk x (k₁ + k₂) (x ^ k₂ • g m₁ + x ^ k₁ • g m₂)
        rw [map_add, map_smul, map_smul]
      map_smul' := fun s q => by
        rcases hS_ore s with ⟨j, t, h⟩
        refine Quotient.inductionOn q fun ⟨k, m⟩ => ?_
        change Quotient.lift _ _ (s • locMk x k m) = s • locMk x k (g m)
        rw [locModule_smul_mk f hx_lreg hx_norm hI hfx hf_inj hS_ore s j t h k m,
          locModule_smul_mk f hx_lreg hx_norm hI hfx hf_inj hS_ore s j t h k (g m)]
        change locMk x (j + k) (g _) = locMk x (j + k) _
        rw [map_smul] }

noncomputable def locEta {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    (N : Type) [AddCommGroup N] [Module T N] :
    N →ₗ[T] (ModuleCat.restrictScalars.{0} f).obj
      (@ModuleCat.of S _ (LocMod x N) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N)) := by
  letI : Module S (LocMod x N) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N
  refine
    { toFun := fun n => locMk x 0 n
      map_add' := fun n₁ n₂ => by
        show locMk x 0 (n₁ + n₂) = locMk x 0 n₁ + locMk x 0 n₂
        rw [locMk_add]
        simp
      map_smul' := fun r n => by
        change locMk x 0 (r • n) = f r • locMk x 0 n
        rw [locModule_smul_mk f hx_lreg hx_norm hI hfx hf_inj hS_ore (f r) 0 r (by simp) 0 n]
        simp [iterRingHom] }

lemma locEta_ker_torsion {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    (N : Type) [AddCommGroup N] [Module T N]
    (n : N) (hn : locEta f hx_lreg hx_norm hI hfx hf_inj hS_ore N n = 0) :
    ∃ m : ℕ, x ^ m • n = 0 :=
  (locMk_eq_zero_iff x).mp hn

lemma locEta_coker_torsion {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    (N : Type) [AddCommGroup N] [Module T N]
    (q : (ModuleCat.restrictScalars.{0} f).obj
      (@ModuleCat.of S _ (LocMod x N) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N))) :
    ∃ (k : ℕ) (n : N), x ^ k • q = locEta f hx_lreg hx_norm hI hfx hf_inj hS_ore N n := by
  letI : Module S (LocMod x N) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N
  refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
  refine ⟨k, n, ?_⟩
  change f (x ^ k) • locMk x k n = locMk x 0 n
  rw [locModule_smul_mk f hx_lreg hx_norm hI hfx hf_inj hS_ore (f (x ^ k)) 0 (x ^ k) (by simp) k n]
  have hφx : iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k (x ^ k) = x ^ k := by
    rw [map_pow, iterRingHom_fix _ (phi_symm_x f hx_lreg hx_norm hI hfx hf_inj) k]
  rw [hφx, zero_add]
  apply Quotient.sound
  exact ⟨0, k, by omega, by simp⟩

noncomputable def locLiftToMod {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    {M : Type} [AddCommGroup M] [Module T M]
    (W : ModuleCat.{0} S)
    (g : ModuleCat.of T M ⟶ (ModuleCat.restrictScalars.{0} f).obj W) :
    @ModuleCat.of S _ (LocMod x M) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore M) ⟶ W := by
  letI : Module S (LocMod x M) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore M
  let u : Sˣ := hfx.unit
  have hu : (u : S) = f x := hfx.unit_spec
  have hinv_mul : ∀ k : ℕ, ((u⁻¹ : Sˣ) : S) ^ k * (f x) ^ k = 1 := fun k => by
    rw [← hu]
    exact units_inv_pow_mul_pow u k
  have hg_pow : ∀ (r : ℕ) (m : M), g.hom (x ^ r • m) = (f x) ^ r • g.hom m := fun r m => by
    have h1 : g.hom (x ^ r • m) = (f (x ^ r)) • g.hom m := g.hom.map_smul (x ^ r) m
    rw [h1, map_pow]
  refine ModuleCat.ofHom
    { toFun := Quotient.lift (fun p => (((u⁻¹ : Sˣ) : S) ^ p.1) • g.hom p.2) (by
        rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ ⟨a, b, hk, hm⟩
        calc ((u⁻¹ : Sˣ) : S) ^ k₁ • g.hom m₁
            = (((u⁻¹ : Sˣ) : S) ^ (k₁ + a) * (f x) ^ a) • g.hom m₁ := by
                rw [pow_add, mul_assoc, hinv_mul, mul_one]
          _ = ((u⁻¹ : Sˣ) : S) ^ (k₁ + a) • g.hom (x ^ a • m₁) := by
                rw [mul_smul, hg_pow]
          _ = ((u⁻¹ : Sˣ) : S) ^ (k₂ + b) • g.hom (x ^ b • m₂) := by rw [hk, hm]
          _ = (((u⁻¹ : Sˣ) : S) ^ (k₂ + b) * (f x) ^ b) • g.hom m₂ := by
                rw [hg_pow, ← mul_smul]
          _ = ((u⁻¹ : Sˣ) : S) ^ k₂ • g.hom m₂ := by
                rw [pow_add, mul_assoc, hinv_mul, mul_one])
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ => by
        show ((u⁻¹ : Sˣ) : S) ^ (k₁ + k₂) • g.hom (x ^ k₂ • m₁ + x ^ k₁ • m₂) =
          ((u⁻¹ : Sˣ) : S) ^ k₁ • g.hom m₁ + ((u⁻¹ : Sˣ) : S) ^ k₂ • g.hom m₂
        rw [map_add, smul_add, hg_pow, hg_pow, smul_smul, smul_smul]
        congr 1
        · rw [pow_add, mul_assoc, hinv_mul, mul_one]
        · rw [add_comm k₁ k₂, pow_add, mul_assoc, hinv_mul, mul_one]
      map_smul' := fun s q => by
        rcases hS_ore s with ⟨j, t, h⟩
        refine Quotient.inductionOn q fun ⟨k, m⟩ => ?_
        change Quotient.lift _ _ (s • locMk x k m) = s • (((u⁻¹ : Sˣ) : S) ^ k • g.hom m)
        rw [locModule_smul_mk f hx_lreg hx_norm hI hfx hf_inj hS_ore s j t h k m]
        change ((u⁻¹ : Sˣ) : S) ^ (j + k) • g.hom (iterRingHom _ k t • m) =
          s • (((u⁻¹ : Sˣ) : S) ^ k • g.hom m)
        have hgt : g.hom (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t • m) =
            f (iterRingHom (phiEquiv f hx_lreg hx_norm hI hfx hf_inj).symm k t) • g.hom m :=
          map_smul g.hom _ m
        rw [hgt, smul_smul, smul_smul]
        congr 1
        have hs : s = ((u⁻¹ : Sˣ) : S) ^ j * f t := by
          calc s = (((u⁻¹ : Sˣ) : S) ^ j * (f x) ^ j) * s := by rw [hinv_mul, one_mul]
            _ = ((u⁻¹ : Sˣ) : S) ^ j * ((f x) ^ j * s) := by rw [mul_assoc]
            _ = ((u⁻¹ : Sˣ) : S) ^ j * f t := by rw [h]
        rw [hs, mul_assoc, f_mul_uinv_pow f hx_lreg hx_norm hI hfx hf_inj k t,
          ← mul_assoc, ← pow_add] }

lemma projective_loc_fin {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t) (n : ℕ) :
    @Projective (ModuleCat.{0} S) _
      (@ModuleCat.of S _ (LocMod x (Fin n → T)) _
        (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore (Fin n → T))) := by
  letI : Module S (LocMod x (Fin n → T)) :=
    locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore (Fin n → T)
  let g₀ : ModuleCat.of T (Fin n → T) ⟶
      (ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S (Fin n → S)) :=
    ModuleCat.ofHom
      (X := ModuleCat.of T (Fin n → T))
      (Y := (ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S (Fin n → S)))
      { toFun := fun v j => f (v j)
        map_add' := fun v₁ v₂ => by funext j; exact map_add f (v₁ j) (v₂ j)
        map_smul' := fun r v => by funext j; exact map_mul f r (v j) }
  let φ : LocMod x (Fin n → T) →ₗ[S] (Fin n → S) :=
    (locLiftToMod f hx_lreg hx_norm hI hfx hf_inj hS_ore (ModuleCat.of S (Fin n → S)) g₀).hom
  let u : Sˣ := hfx.unit
  have hu : (u : S) = f x := hfx.unit_spec
  have hφ_apply : ∀ (k : ℕ) (v : Fin n → T) (j : Fin n),
      φ (locMk x k v) j = ((u⁻¹ : Sˣ) : S) ^ k * f (v j) := fun _ _ _ => rfl
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ h => ?_) hq
      apply Quotient.sound
      refine ⟨k₂, k₁, by omega, ?_⟩
      funext j
      have hj : ((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j) = ((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j) := by
        have hj' : φ (locMk x k₁ v₁) j = φ (locMk x k₂ v₂) j := congrFun h j
        rw [hφ_apply, hφ_apply] at hj'
        exact hj'
      have hmul : f (x ^ k₂ * v₁ j) = f (x ^ k₁ * v₂ j) := by
        have h1 := congrArg (fun z => (f x) ^ (k₁ + k₂) * z) hj
        have hinv : ∀ r : ℕ, (f x) ^ r * ((u⁻¹ : Sˣ) : S) ^ r = 1 := fun r => by
          rw [← hu]
          exact units_pow_mul_inv_pow u r
        have hlhs : (f x) ^ (k₁ + k₂) * (((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j)) =
            (f x) ^ k₂ * f (v₁ j) := by
          rw [add_comm, pow_add, mul_assoc, ← mul_assoc ((f x) ^ k₁), hinv, one_mul]
        have hrhs : (f x) ^ (k₁ + k₂) * (((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j)) =
            (f x) ^ k₁ * f (v₂ j) := by
          rw [pow_add, mul_assoc, ← mul_assoc ((f x) ^ k₂), hinv, one_mul]
        rw [hlhs, hrhs] at h1
        simpa [map_mul, map_pow] using h1
      have hdiff : f (x ^ k₂ * v₁ j - x ^ k₁ * v₂ j) = 0 := by
        rw [map_sub, hmul, sub_self]
      exact sub_eq_zero.mp (hf_inj _ hdiff)
    · intro w
      let kj : Fin n → ℕ := fun j => Classical.choose (hS_ore (w j))
      let tj : Fin n → T := fun j => Classical.choose (Classical.choose_spec (hS_ore (w j)))
      have hjt : ∀ j : Fin n, (f x) ^ (kj j) * w j = f (tj j) := fun j =>
        Classical.choose_spec (Classical.choose_spec (hS_ore (w j)))
      let K : ℕ := Finset.univ.sup kj
      let v : Fin n → T := fun j => x ^ (K - kj j) * tj j
      refine ⟨locMk x K v, ?_⟩
      funext j
      rw [hφ_apply]
      have hle : kj j ≤ K := Finset.le_sup (f := kj) (Finset.mem_univ j)
      have hinv : ((u⁻¹ : Sˣ) : S) ^ K * (f x) ^ K = 1 := by
        rw [← hu]
        exact units_inv_pow_mul_pow u K
      calc ((u⁻¹ : Sˣ) : S) ^ K * f (x ^ (K - kj j) * tj j)
          = ((u⁻¹ : Sˣ) : S) ^ K * ((f x) ^ (K - kj j) * f (tj j)) := by
              rw [map_mul, map_pow]
        _ = ((u⁻¹ : Sˣ) : S) ^ K * ((f x) ^ (K - kj j) * ((f x) ^ (kj j) * w j)) := by
              rw [hjt j]
        _ = (((u⁻¹ : Sˣ) : S) ^ K * (f x) ^ K) * w j := by
              rw [← mul_assoc ((f x) ^ (K - kj j)), ← pow_add, Nat.sub_add_cancel hle,
                ← mul_assoc]
        _ = w j := by rw [hinv, one_mul]
  let e := LinearEquiv.ofBijective φ hbij
  have hfree : Module.Projective S (Fin n → S) := inferInstance
  have hproj : Module.Projective S (LocMod x (Fin n → T)) := Module.Projective.of_equiv e.symm
  exact (IsProjective.iff_projective _).mp hproj

lemma ext_eq_zero_restrict_loc [IsNoetherianRing T]
    {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
        (W : ModuleCat.{0} S),
        letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
        letI : HasExt.{0} (ModuleCat.{0} S) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} S)
        (∀ e : Ext.{0}
          (@ModuleCat.of S _ (LocMod x K) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore K))
          W k, e = 0) →
        ∀ e : Ext.{0} (ModuleCat.of T K) ((ModuleCat.restrictScalars.{0} f).obj W) k, e = 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ K _ _ _ W hW e
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    letI : HasExt.{0} (ModuleCat.{0} S) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} S)
    letI : Module S (LocMod x K) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore K
    rcases Module.Finite.exists_fin' T K with ⟨n, p, hp⟩
    let P := Fin n → T
    let L : Submodule T P := LinearMap.ker p
    have : IsNoetherian T P := inferInstance
    have : IsNoetherian T L := inferInstance
    have : Module.Finite T L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    letI : Module S (LocMod x P) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore P
    letI : Module S (LocMod x L) := locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore L
    let iLoc : LocMod x L →ₗ[S] LocMod x P :=
      locMap f hx_lreg hx_norm hI hfx hf_inj hS_ore L.subtype
    let pLoc : LocMod x P →ₗ[S] LocMod x K :=
      locMap f hx_lreg hx_norm hI hfx hf_inj hS_ore p
    have hiLoc_inj : Function.Injective iLoc := by
      intro z₁ z₂ hz
      refine Quotient.inductionOn₂ z₁ z₂ (fun ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h => ?_) hz
      change locMk x k₁ l₁.1 = locMk x k₂ l₂.1 at h
      change locMk x k₁ l₁ = locMk x k₂ l₂
      rw [locMk_eq_iff] at h ⊢
      rcases h with ⟨a, b, hk, hv⟩
      exact ⟨a, b, hk, Subtype.ext hv⟩
    have hpLoc_surj : Function.Surjective pLoc := by
      intro q
      refine Quotient.inductionOn q fun ⟨j, y⟩ => ?_
      rcases hp y with ⟨v, rfl⟩
      exact ⟨locMk x j v, rfl⟩
    have hcompLoc : ModuleCat.ofHom iLoc ≫ ModuleCat.ofHom pLoc = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      refine Quotient.inductionOn z fun ⟨j, l⟩ => ?_
      change locMk x j (p l.1) = locMk x 0 0
      rw [l.2]
      exact Quotient.sound ⟨0, j, by omega, by simp⟩
    have hexactLoc : Function.Exact iLoc pLoc := by
      intro u
      constructor
      · intro hu
        refine Quotient.inductionOn u (fun ⟨j, v⟩ h => ?_) hu
        have h' : ∃ r : ℕ, x ^ r • p v = 0 := (locMk_eq_zero_iff x).mp h
        rcases h' with ⟨r, hr⟩
        have hl : x ^ r • v ∈ L := by
          show p (x ^ r • v) = 0
          rw [map_smul, hr]
        refine ⟨locMk x (j + r) ⟨x ^ r • v, hl⟩, ?_⟩
        apply Quotient.sound
        exact ⟨0, r, by omega, by simp⟩
      · rintro ⟨z, rfl⟩
        refine Quotient.inductionOn z fun ⟨j, l⟩ => ?_
        change locMk x j (p l.1) = locMk x 0 0
        rw [l.2]
        exact Quotient.sound ⟨0, j, by omega, by simp⟩
    let CLoc : ShortComplex (ModuleCat.{0} S) :=
      ShortComplex.mk (ModuleCat.ofHom iLoc) (ModuleCat.ofHom pLoc) hcompLoc
    have hCLoc : CLoc.ShortExact :=
      ModuleCat.shortComplex_shortExact CLoc hexactLoc hiLoc_inj hpLoc_surj
    have hPLoc_proj : Projective CLoc.X₂ :=
      projective_loc_fin f hx_lreg hx_norm hI hfx hf_inj hS_ore n
    have hcompT : ModuleCat.ofHom L.subtype ≫ ModuleCat.ofHom p = 0 := by
      ext l
      exact l.2
    let CT : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom L.subtype) (ModuleCat.ofHom p) hcompT
    have hCT : CT.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨l, rfl⟩
          exact l.2
      · exact Subtype.val_injective
      · exact hp
    have hP_proj : Projective CT.X₂ := (IsProjective.iff_projective P).mp inferInstance
    have : HasProjectiveDimensionLT CT.X₂ 1 := projective_iff_hasProjectiveDimensionLT_one.mp hP_proj
    have he_p : (Ext.mk₀ CT.g).comp e (zero_add (m + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (by omega)
    rcases Ext.contravariant_sequence_exact₃ hCT _ e he_p (n₀ := m) (by omega) with ⟨e₁, he₁⟩
    cases m with
    | zero =>
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective CT.X₁ _).2 e₁
      let gLoc : CLoc.X₁ ⟶ W :=
        locLiftToMod f hx_lreg hx_norm hI hfx hf_inj hS_ore W g
      have hLoc0 : hCLoc.extClass.comp (Ext.mk₀ gLoc) (by omega : 1 + 0 = 1) = 0 := hW _
      rcases Ext.contravariant_sequence_exact₁ hCLoc W (Ext.mk₀ gLoc)
          (by omega : 1 + 0 = 1) hLoc0 with ⟨uLoc₀, huLoc₀⟩
      obtain ⟨uLoc, rfl⟩ := (Ext.mk₀_bijective CLoc.X₂ W).2 uLoc₀
      rw [Ext.mk₀_comp_mk₀] at huLoc₀
      have huLoc_eq : CLoc.f ≫ uLoc = gLoc := (Ext.mk₀_bijective CLoc.X₁ W).1 huLoc₀
      let u : CT.X₂ ⟶ (ModuleCat.restrictScalars.{0} f).obj W :=
        ModuleCat.ofHom (locEta f hx_lreg hx_norm hI hfx hf_inj hS_ore P) ≫
          (ModuleCat.restrictScalars.{0} f).map uLoc
      have hgu : CT.f ≫ u = g := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro l
        change uLoc.hom (locMk x 0 l.1) = g.hom l
        have h1 : uLoc.hom (iLoc (locMk x 0 l)) = gLoc.hom (locMk x 0 l) :=
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp huLoc_eq) (locMk x 0 l)
        have h2 : iLoc (locMk x 0 l) = locMk x 0 l.1 := rfl
        have h3 : gLoc.hom (locMk x 0 l) = g.hom l := by
          change ((hfx.unit⁻¹ : Sˣ) : S) ^ 0 • g.hom l = g.hom l
          simp
        rw [h2, h3] at h1
        exact h1
      rw [← he₁, ← hgu, ← Ext.mk₀_comp_mk₀]
      exact hCT.extClass_comp_assoc (Ext.mk₀ u)
    | succ m' =>
      have : HasProjectiveDimensionLT CLoc.X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp hPLoc_proj
      have hLLoc : ∀ y : Ext.{0} CLoc.X₁ W (m' + 1), y = 0 := fun y => by
        have hy0 : hCLoc.extClass.comp y (by omega : 1 + (m' + 1) = m' + 2) = 0 := hW _
        rcases Ext.contravariant_sequence_exact₁ hCLoc W y
            (by omega : 1 + (m' + 1) = m' + 2) hy0 with ⟨z, hz⟩
        have hz0 : z = 0 := Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT z 1 (by omega)
        rw [← hz, hz0, Ext.comp_zero]
      have he₁0 : e₁ = 0 := ih (by omega) L W hLLoc e₁
      rw [← he₁, he₁0, Ext.comp_zero]

/-! ### Part 4: Combining quotient and localization bounds -/

lemma hasProjectiveDimensionLE_of_fg_torsionFree [IsNoetherianRing T]
    {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hfx : IsUnit (f x)) (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    (d₁ d₂ : ℕ)
    (hgdI : leftGlobalDim (T ⧸ I) ≤ (d₁ : ℕ∞))
    (hgdS : leftGlobalDim S ≤ (d₂ : ℕ∞))
    (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
    (hxK : ∀ m : K, x • m = 0 → m = 0) :
    HasProjectiveDimensionLE (ModuleCat.of T K) (max (d₁ + 1) d₂) := by
  letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  letI : HasExt.{0} (ModuleCat.{0} S) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} S)
  refine HasProjectiveDimensionLT.mk fun k hk N e => ?_
  have hk_d1_pred : d₁ < k - 1 := by omega
  have hk_d1 : d₁ < k := by omega
  have hk_d2 : d₂ < k := by omega
  have hk_pos : 1 ≤ k := by omega
  let W : ModuleCat.{0} S :=
    @ModuleCat.of S _ (LocMod x N) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore N)
  let UW := (ModuleCat.restrictScalars.{0} f).obj W
  let η : N →ₗ[T] UW := locEta f hx_lreg hx_norm hI hfx hf_inj hS_ore N
  let Kη : Submodule T N := LinearMap.ker η
  let Rη : Submodule T UW := LinearMap.range η
  let Cη := UW ⧸ Rη
  have hKη_tors : ∀ a : Kη, ∃ m : ℕ, x ^ m • a = 0 := fun a => by
    rcases locEta_ker_torsion f hx_lreg hx_norm hI hfx hf_inj hS_ore N a.1 a.2 with ⟨m, hm⟩
    exact ⟨m, Subtype.ext hm⟩
  have hCη_tors : ∀ c : Cη, ∃ m : ℕ, x ^ m • c = 0 := fun c =>
    Quotient.inductionOn' c fun q => by
      rcases locEta_coker_torsion f hx_lreg hx_norm hI hfx hf_inj hS_ore N q with ⟨m, n, hmn⟩
      refine ⟨m, ?_⟩
      change Submodule.Quotient.mk (x ^ m • q) = 0
      rw [Submodule.Quotient.mk_eq_zero, hmn]
      exact ⟨n, rfl⟩
  have hcomp2 : ModuleCat.ofHom Rη.subtype ≫ ModuleCat.ofHom Rη.mkQ = 0 := by
    ext a
    exact (Submodule.Quotient.mk_eq_zero Rη).mpr a.2
  let C2 : ShortComplex (ModuleCat.{0} T) :=
    ShortComplex.mk (ModuleCat.ofHom Rη.subtype) (ModuleCat.ofHom Rη.mkQ) hcomp2
  have hC2 : C2.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro q
      constructor
      · intro hq
        exact ⟨⟨q, (Submodule.Quotient.mk_eq_zero Rη).mp hq⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero Rη).mpr a.2
    · exact Subtype.val_injective
    · exact Submodule.mkQ_surjective Rη
  have hRη_zero : ∀ y : Ext.{0} (ModuleCat.of T K) (ModuleCat.of T Rη) k, y = 0 := by
    intro y
    have hKLoc : HasProjectiveDimensionLE
        (@ModuleCat.of S _ (LocMod x K) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore K))
        d₂ :=
      hasProjectiveDimensionLE_of_leftGlobalDim_le S d₂ hgdS _
    have hW0 : ∀ z : Ext.{0}
        (@ModuleCat.of S _ (LocMod x K) _ (locModule f hx_lreg hx_norm hI hfx hf_inj hS_ore K))
        W k, z = 0 := fun z => Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT z (d₂ + 1) (by omega)
    have hyUW : y.comp (Ext.mk₀ C2.f) (add_zero k) = 0 :=
      ext_eq_zero_restrict_loc f hx_lreg hx_norm hI hfx hf_inj hS_ore k hk_pos K W hW0 _
    rcases Ext.covariant_sequence_exact₁ (ModuleCat.of T K) hC2 y hyUW (n₀ := k - 1) (by omega) with ⟨z, hz⟩
    have hz0 : z = 0 :=
      ext_eq_zero_of_x_torsion f hx_lreg hx_norm hI hfx hf_inj d₁ hgdI K hxK Cη hCη_tors
        (k - 1) hk_d1_pred z
    rw [← hz, hz0, Ext.zero_comp]
  have hcomp1 : ModuleCat.ofHom Kη.subtype ≫ ModuleCat.ofHom η.rangeRestrict = 0 := by
    ext a
    exact a.2
  let C1 : ShortComplex (ModuleCat.{0} T) :=
    ShortComplex.mk (ModuleCat.ofHom Kη.subtype) (ModuleCat.ofHom η.rangeRestrict) hcomp1
  have hC1 : C1.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro a
      constructor
      · intro ha
        have h0 : η a = 0 := congrArg Subtype.val ha
        exact ⟨⟨a, h0⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        apply Subtype.ext
        exact b.2
    · exact Subtype.val_injective
    · exact LinearMap.surjective_rangeRestrict η
  have heR : e.comp (Ext.mk₀ C1.g) (add_zero k) = 0 := hRη_zero _
  rcases Ext.covariant_sequence_exact₂ (ModuleCat.of T K) hC1 e heR with ⟨e₁, he₁⟩
  have he₁0 : e₁ = 0 :=
    ext_eq_zero_of_x_torsion f hx_lreg hx_norm hI hfx hf_inj d₁ hgdI K hxK Kη hKη_tors
      k hk_d1 e₁
  rw [← he₁, he₁0, Ext.zero_comp]

lemma cyclic_pd_lt_top [IsNoetherianRing T]
    {S : Type} [Ring S] (f : T →+* S)
    (hx_lreg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hgdI : leftGlobalDim (T ⧸ I) < ⊤)
    (hfx : IsUnit (f x))
    (hS_ore : ∀ s : S, ∃ (k : ℕ) (t : T), (f x) ^ k * s = f t)
    (hf_inj : ∀ t : T, f t = 0 → t = 0)
    (hgdS : leftGlobalDim S < ⊤)
    (J : Ideal T) :
    projDim T (ModuleCat.of T (T ⧸ J)) < ⊤ := by
  rcases WithTop.ne_top_iff_exists.mp hgdI.ne with ⟨d₁, hd₁⟩
  rcases WithTop.ne_top_iff_exists.mp hgdS.ne with ⟨d₂, hd₂⟩
  have hgdI_le : leftGlobalDim (T ⧸ I) ≤ (d₁ : ℕ∞) := le_of_eq hd₁.symm
  have hgdS_le : leftGlobalDim S ≤ (d₂ : ℕ∞) := le_of_eq hd₂.symm
  have : IsNoetherian T J := inferInstance
  have : Module.Finite T J := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  have hxJ : ∀ a : J, x • a = 0 → a = 0 := fun a ha =>
    Subtype.ext (hx_lreg a.1 (congrArg Subtype.val ha))
  have hJ : HasProjectiveDimensionLE (ModuleCat.of T J) (max (d₁ + 1) d₂) :=
    hasProjectiveDimensionLE_of_fg_torsionFree f hx_lreg hx_norm hI hfx hf_inj hS_ore
      d₁ d₂ hgdI_le hgdS_le J hxJ
  have hcomp : ModuleCat.ofHom J.subtype ≫ ModuleCat.ofHom J.mkQ = 0 := by
    ext a
    exact (Submodule.Quotient.mk_eq_zero J).mpr a.2
  let C : ShortComplex (ModuleCat.{0} T) :=
    ShortComplex.mk (ModuleCat.ofHom J.subtype) (ModuleCat.ofHom J.mkQ) hcomp
  have hC : C.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro a
      constructor
      · intro ha
        exact ⟨⟨a, (Submodule.Quotient.mk_eq_zero J).mp ha⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero J).mpr b.2
    · exact Subtype.val_injective
    · exact Submodule.mkQ_surjective J
  have hR_proj : Projective C.X₂ := (IsProjective.iff_projective T).mp inferInstance
  have hQ : HasProjectiveDimensionLE (ModuleCat.of T (T ⧸ J)) (max (d₁ + 1) d₂ + 1) :=
    (hC.hasProjectiveDimensionLT_X₃_iff (max (d₁ + 1) d₂) hR_proj).mpr hJ
  have hle : projDim T (ModuleCat.of T (T ⧸ J)) ≤ ((max (d₁ + 1) d₂ + 1 : ℕ) : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T _ (max (d₁ + 1) d₂ + 1)).mp hQ
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top (max (d₁ + 1) d₂ + 1))

end NormalPatch

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro R _ _ _ hpatch J
  rcases hpatch with ⟨x, I, htwo, S, _, f, _, hx_lreg, hx_norm, hI, hgdI, hfx, hS_ore, hf_inj, hgdS⟩
  letI : I.IsTwoSided := htwo
  exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2.cyclic_pd_lt_top
    f hx_lreg hx_norm hI hgdI hfx hS_ore hf_inj hgdS J
