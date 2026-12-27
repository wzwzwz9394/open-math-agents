import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1`
(Small / McConnell-Robson general Jacobson-radical ideal change of rings):
Let `R` be a left and right Noetherian ring, `T := Rᵐᵒᵖ`, and `I : Ideal R` a two-sided ideal with
`I ≤ Ring.jacobson R`, `projDim R (R ⧸ I) ≤ r`, and `leftGlobalDim ((R ⧸ I)ᵐᵒᵖ) ≤ d`.
For any left ideal `J : Ideal T`, build a finite free syzygy tower `K₀ = T ⧸ J`,
`0 → K_{k+1} → F_k → K_k → 0` with `F_k = Fin m_k → T`.
1. Using character duality `OpDual R : Mod(T) → Mod(R)` (exact, sending projectives to injectives),
   `Ext^q_R(R ⧸ I, OpDual R K_k) = 0` for all `q ≥ 1` with `q + k ≥ r + 1`.
   In particular `Ext^1_R(R ⧸ I, OpDual R K_k) = 0` for all `k ≥ r`.
2. From `Ext^1_R(R ⧸ I, OpDual R K_k) = 0`, reducing modulo `Iop I` preserves short exactness of
   `0 → K_{k+1} / Iop·K_{k+1} → F_k / Iop·F_k → K_k / Iop·K_k → 0` over `(R ⧸ I)ᵐᵒᵖ`.
3. Since `leftGlobalDim ((R ⧸ I)ᵐᵒᵖ) ≤ d` and each `F_k / Iop·F_k` is free over `(R ⧸ I)ᵐᵒᵖ`,
   `K_{r+d} / Iop·K_{r+d}` is projective over `(R ⧸ I)ᵐᵒᵖ`.
4. Lifting the splitting of `0 → K_{r+d+1}/Iop → F_{r+d}/Iop → K_{r+d}/Iop → 0` to `F_{r+d} → K_{r+d+1}`,
   noncommutative Nakayama (`Iop I ≤ Ring.jacobson T`) and Noetherian Hopficity
   (`IsNoetherian.bijective_of_surjective_endomorphism`) split `0 → K_{r+d+1} → F_{r+d} → K_{r+d} → 0`
   over `T`. Thus `K_{r+d}` is projective over `T` and `projDim T (T ⧸ J) ≤ r + d < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

section ProjDimBridge

lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
      le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
    have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
        ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
      le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
    have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
        ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
      le_iSup (fun N : ModuleCat.{0} R =>
        ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((h k hlt a).trans (h k hlt b).symm)

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le {R : Type} [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d :=
  (projDim_le_iff M d).mp ((le_iSup (projDim R) M).trans hgd)

end ProjDimBridge

section JacobsonOpposite

lemma mul_add_one_right_inv_of_mem_jacobson {R : Type} [Ring R] {a : R}
    (ha : a ∈ Ring.jacobson R) : ∃ u : R, u * (a + 1) = 1 ∧ (a + 1) * u = 1 := by
  have ha' : a ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rwa [Ideal.jacobson_bot]
  obtain ⟨u, hu⟩ := Ideal.mem_jacobson_iff.mp ha' 1
  rw [Ideal.mem_bot, mul_one, ← mul_add_one, sub_eq_zero] at hu
  have hu1 : u - 1 ∈ Ring.jacobson R := by
    have h1 : u - 1 = -(u * a) := by
      have : u * a + u = 1 := by
        simpa [mul_add, mul_one] using hu
      calc u - 1 = u - (u * a + u) := by rw [this]
        _ = -(u * a) := by abel
    rw [h1]
    exact (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left u ha)
  have hu1' : u - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rwa [Ideal.jacobson_bot]
  obtain ⟨v, hv⟩ := Ideal.mem_jacobson_iff.mp hu1' 1
  rw [Ideal.mem_bot, mul_one, ← mul_add_one, sub_add_cancel, sub_eq_zero] at hv
  have hvu : v = a + 1 := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * (u * (a + 1)) := by rw [hu]
      _ = (v * u) * (a + 1) := by rw [mul_assoc]
      _ = 1 * (a + 1) := by rw [hv]
      _ = a + 1 := one_mul _
  rw [hvu] at hv
  exact ⟨u, hu, hv⟩

lemma op_mem_jacobson_of_mem_jacobson {R : Type} [Ring R] {x : R}
    (hx : x ∈ Ring.jacobson R) : MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hyx : y.unop * x ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_left y.unop hx
  obtain ⟨u, _, hright⟩ := mul_add_one_right_inv_of_mem_jacobson hyx
  refine ⟨MulOpposite.op (1 - x * u * y.unop), ?_⟩
  rw [Ideal.mem_bot, sub_eq_zero]
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one]
  calc x * (y.unop * (1 - x * u * y.unop)) + (1 - x * u * y.unop)
      = (x * y.unop + 1) * (1 - x * u * y.unop) := by
          simp only [add_mul, one_mul, mul_assoc]
    _ = (x * y.unop + 1) - (x * y.unop + 1) * (x * u * y.unop) := by
          rw [mul_sub, mul_one]
    _ = (x * y.unop + 1) - x * ((y.unop * x + 1) * u) * y.unop := by
          congr 1
          simp only [add_mul, one_mul, mul_add, mul_one, mul_assoc]
    _ = (x * y.unop + 1) - x * 1 * y.unop := by rw [hright]
    _ = 1 := by rw [mul_one, add_sub_cancel_left]

def Iop {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {x : Rᵐᵒᵖ | x.unop ∈ I}
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' c x hx := by
    change (c * x).unop ∈ I
    rw [MulOpposite.unop_mul]
    exact I.mul_mem_right c.unop hx

lemma Iop_le_jacobson {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) : Iop I ≤ Ring.jacobson Rᵐᵒᵖ := by
  intro x hx
  have h1 : x.unop ∈ Ring.jacobson R := hI hx
  simpa using op_mem_jacobson_of_mem_jacobson h1

end JacobsonOpposite

section OpDual

/-- Character dual of a left `Rᵐᵒᵖ`-module `M`, viewed as a left `R`-module via
`(r • c) m = c (op r • m)`. -/
structure OpDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type where
  toChar : CharacterModule M

namespace OpDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module Rᵐᵒᵖ N]
  [AddCommGroup P] [Module Rᵐᵒᵖ P]

lemma ext {c₁ c₂ : OpDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

instance : AddCommGroup (OpDual R M) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul_zero a := ext fun m => by
    change ((0 : ℕ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  nsmul_succ n a := ext fun m => by
    change ((n + 1) • a.toChar) m = (n • a.toChar) m + a.toChar m
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := ext fun m => by
    change ((0 : ℤ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  zsmul_succ' n a := ext fun m => by
    change ((Int.ofNat n.succ) • a.toChar) m = ((Int.ofNat n) • a.toChar) m + a.toChar m
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := ext fun m => by
    change ((Int.negSucc n) • a.toChar) m = -(((Int.ofNat n.succ) • a.toChar) m)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _

instance : Module R (OpDual R M) where
  smul r c :=
    ⟨{ toFun := fun m => c.toChar (MulOpposite.op r • m)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := ext fun m => by
    change c.toChar (MulOpposite.op (1 : R) • m) = c.toChar m
    simp
  mul_smul r₁ r₂ c := ext fun m => by
    change c.toChar (MulOpposite.op (r₁ * r₂) • m) =
      c.toChar (MulOpposite.op r₂ • (MulOpposite.op r₁ • m))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero r := ext fun m => rfl
  smul_add r c₁ c₂ := ext fun m => rfl
  add_smul r₁ r₂ c := ext fun m => by
    change c.toChar (MulOpposite.op (r₁ + r₂) • m) =
      c.toChar (MulOpposite.op r₁ • m) + c.toChar (MulOpposite.op r₂ • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar (MulOpposite.op (0 : R) • m) = 0
    simp

@[simp] lemma zero_apply (m : M) : (0 : OpDual R M).toChar m = 0 := rfl
@[simp] lemma smul_apply (r : R) (c : OpDual R M) (m : M) :
    (r • c).toChar m = c.toChar (MulOpposite.op r • m) := rfl

def map (f : M →ₗ[Rᵐᵒᵖ] N) : OpDual R N →ₗ[R] OpDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' r c := ext fun m => by
    change c.toChar (MulOpposite.op r • f m) = c.toChar (f (MulOpposite.op r • m))
    rw [LinearMap.map_smul]

@[simp] lemma map_apply (f : M →ₗ[Rᵐᵒᵖ] N) (c : OpDual R N) (m : M) :
    (map f c).toChar m = c.toChar (f m) := rfl

lemma map_injective_of_surjective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : OpDual R M => d.toChar m) h

lemma map_surjective_of_injective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

lemma map_exact_of_shortExact (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := (hex n).mp hn
      exact congrArg (fun d : OpDual R M => d.toChar m) hfc
    let liftFun : P → AddCircle (1 : ℚ) := fun p => c.toChar (Classical.choose (hg p))
    have hlift : ∀ n, liftFun (g n) = c.toChar n := by
      intro n
      have hspec : g (Classical.choose (hg (g n))) = g n := Classical.choose_spec (hg (g n))
      have hsub : g (Classical.choose (hg (g n)) - n) = 0 := by rw [map_sub, hspec, sub_self]
      have h0 := hvan _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let cP : OpDual R P :=
      ⟨{ toFun := liftFun
         map_zero' := by
           have := hlift 0
           rw [map_zero, map_zero] at this
           exact this
         map_add' := fun p₁ p₂ => by
           obtain ⟨n₁, rfl⟩ := hg p₁
           obtain ⟨n₂, rfl⟩ := hg p₂
           rw [← map_add, hlift, hlift, hlift, map_add] }⟩
    exact ⟨cP, ext fun n => hlift n⟩
  · rintro ⟨d, rfl⟩
    refine ext fun m => ?_
    change d.toChar (g (f m)) = 0
    have h0 : g (f m) = 0 := (hex (f m)).mpr ⟨m, rfl⟩
    rw [h0, map_zero]

lemma shortExact_dual (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.moduleCatMk (map g) (map f) (by
      apply LinearMap.ext; intro c; refine ext fun m => ?_
      change c.toChar (g (f m)) = 0
      rw [(hex (f m)).mpr ⟨m, rfl⟩, map_zero])).ShortExact := by
  exact ModuleCat.shortComplex_shortExact _
    (map_exact_of_shortExact f g hg hex)
    (map_injective_of_surjective g hg)
    (map_surjective_of_injective f hf)

/-- Auxiliary left `Rᵐᵒᵖ`-module structure on `CharacterModule Q` for a left `R`-module `Q`. -/
structure LeftDual (R : Type) [Ring R] (Q : Type) [AddCommGroup Q] [Module R Q] : Type where
  toChar : CharacterModule Q

lemma LeftDual.ext {Q : Type} [AddCommGroup Q] [Module R Q] {c₁ c₂ : LeftDual R Q}
    (h : ∀ q, c₁.toChar q = c₂.toChar q) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := Q) h

instance {Q : Type} [AddCommGroup Q] [Module R Q] : AddCommGroup (LeftDual R Q) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := LeftDual.ext fun q => add_assoc _ _ _
  zero_add a := LeftDual.ext fun q => zero_add _
  add_zero a := LeftDual.ext fun q => add_zero _
  nsmul_zero a := LeftDual.ext fun q => by
    change ((0 : ℕ) • a.toChar) q = (0 : CharacterModule Q) q; rw [zero_smul]
  nsmul_succ n a := LeftDual.ext fun q => by
    change ((n + 1) • a.toChar) q = (n • a.toChar) q + a.toChar q; rw [add_smul, one_smul]; rfl
  zsmul_zero' a := LeftDual.ext fun q => by
    change ((0 : ℤ) • a.toChar) q = (0 : CharacterModule Q) q; rw [zero_smul]
  zsmul_succ' n a := LeftDual.ext fun q => by
    change ((Int.ofNat n.succ) • a.toChar) q = ((Int.ofNat n) • a.toChar) q + a.toChar q
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := LeftDual.ext fun q => by
    change ((Int.negSucc n) • a.toChar) q = -(((Int.ofNat n.succ) • a.toChar) q)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := LeftDual.ext fun q => neg_add_cancel _
  add_comm a b := LeftDual.ext fun q => add_comm _ _

instance {Q : Type} [AddCommGroup Q] [Module R Q] : Module Rᵐᵒᵖ (LeftDual R Q) where
  smul a c :=
    ⟨{ toFun := fun q => c.toChar (a.unop • q)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := LeftDual.ext fun q => by
    change c.toChar ((1 : Rᵐᵒᵖ).unop • q) = c.toChar q; simp
  mul_smul a b c := LeftDual.ext fun q => by
    change c.toChar ((a * b).unop • q) = c.toChar (b.unop • (a.unop • q))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero a := LeftDual.ext fun q => rfl
  smul_add a c₁ c₂ := LeftDual.ext fun q => rfl
  add_smul a b c := LeftDual.ext fun q => by
    change c.toChar ((a + b).unop • q) = c.toChar (a.unop • q) + c.toChar (b.unop • q)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := LeftDual.ext fun q => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • q) = 0; simp

lemma injective_of_projective (P : Type) [AddCommGroup P] [Module Rᵐᵒᵖ P]
    [Module.Projective Rᵐᵒᵖ P] :
    Injective (ModuleCat.of R (OpDual R P)) := by
  rw [← Module.injective_iff_injective_object]
  refine ⟨fun {Q₁ Q₂} _ _ _ _ ι hι f => ?_⟩
  let fT : P →ₗ[Rᵐᵒᵖ] LeftDual R Q₁ :=
    { toFun := fun p =>
        ⟨{ toFun := fun q => (f q).toChar p
           map_zero' := by rw [map_zero]; rfl
           map_add' := fun x y => by rw [map_add]; rfl }⟩
      map_add' := fun p₁ p₂ => LeftDual.ext fun q => by
        change (f q).toChar (p₁ + p₂) = (f q).toChar p₁ + (f q).toChar p₂
        rw [map_add]
      map_smul' := fun a p => LeftDual.ext fun q => by
        change (f q).toChar (a • p) = (f (a.unop • q)).toChar p
        rw [LinearMap.map_smul]; simp }
  let ιDual : LeftDual R Q₂ →ₗ[Rᵐᵒᵖ] LeftDual R Q₁ :=
    { toFun := fun c => ⟨c.toChar.comp ι.toAddMonoidHom⟩
      map_add' := fun _ _ => LeftDual.ext fun _ => rfl
      map_smul' := fun a c => LeftDual.ext fun q => by
        change c.toChar (a.unop • ι q) = c.toChar (ι (a.unop • q))
        rw [LinearMap.map_smul] }
  have hsurj : Function.Surjective ιDual := by
    intro c
    obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      ι.toAddMonoidHom hι c.toChar
    exact ⟨⟨d⟩, LeftDual.ext fun q => congrArg (fun g : Q₁ →+ AddCircle (1 : ℚ) => g q) hd⟩
  obtain ⟨gT, hgT⟩ := Module.projective_lifting_property ιDual fT hsurj
  refine ⟨{ toFun := fun q₂ =>
              ⟨{ toFun := fun p => (gT p).toChar q₂
                 map_zero' := by change (gT 0).toChar q₂ = 0; rw [map_zero]; rfl
                 map_add' := fun p₁ p₂ => by
                   change (gT (p₁ + p₂)).toChar q₂ = (gT p₁).toChar q₂ + (gT p₂).toChar q₂
                   rw [map_add]; rfl }⟩
            map_add' := fun x y => ext fun p => map_add (gT p).toChar x y
            map_smul' := fun r q₂ => ext fun p => by
              change (gT p).toChar (r • q₂) = (gT (MulOpposite.op r • p)).toChar q₂
              have h1 : gT (MulOpposite.op r • p) = MulOpposite.op r • gT p :=
                map_smul gT (MulOpposite.op r) p
              rw [h1]
              change (gT p).toChar (r • q₂) = (gT p).toChar ((MulOpposite.op r).unop • q₂)
              simp }, ?_⟩
  intro q₁
  refine ext fun p => ?_
  have h1 := LinearMap.congr_fun hgT p
  exact congrArg (fun d : LeftDual R Q₁ => d.toChar q₁) h1

end OpDual

end OpDual

section ModI

variable {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- The quotient `M ⧸ (Iop I • ⊤)` for a left `Rᵐᵒᵖ`-module `M`. -/
abbrev ModI (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type :=
  M ⧸ (Iop I • (⊤ : Submodule Rᵐᵒᵖ M))

namespace ModI

variable {I} {M N P : Type}
  [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module Rᵐᵒᵖ N]
  [AddCommGroup P] [Module Rᵐᵒᵖ P]

lemma smul_mem_Iop_top {a : R} (ha : a ∈ I) (m : M) :
    MulOpposite.op a • m ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ M) :=
  Submodule.smul_mem_smul (show MulOpposite.op a ∈ Iop I from ha) Submodule.mem_top

/-- Left `(R ⧸ I)ᵐᵒᵖ`-module structure on `ModI I M`. -/
noncomputable instance instModuleQuot : Module (R ⧸ I)ᵐᵒᵖ (ModI I M) where
  smul q x :=
    Quotient.liftOn' q.unop
      (fun r => (MulOpposite.op r : Rᵐᵒᵖ) • x)
      (fun r₁ r₂ h => by
        have hdiff : r₁ - r₂ ∈ I := (Submodule.quotientRel_def I).mp h
        induction x using Submodule.Quotient.induction_on with
        | H m =>
          change Submodule.Quotient.mk (MulOpposite.op r₁ • m) =
            Submodule.Quotient.mk (MulOpposite.op r₂ • m)
          rw [Submodule.Quotient.eq]
          have : MulOpposite.op r₁ • m - MulOpposite.op r₂ • m =
              MulOpposite.op (r₁ - r₂) • m := by
            rw [← sub_smul, ← MulOpposite.op_sub]
          rw [this]
          exact smul_mem_Iop_top hdiff m)
  one_smul x := by
    change (MulOpposite.op (1 : R) : Rᵐᵒᵖ) • x = x
    simp
  mul_smul q₁ q₂ x := by
    rcases MulOpposite.op_surjective q₁ with ⟨u₁, rfl⟩
    rcases MulOpposite.op_surjective q₂ with ⟨u₂, rfl⟩
    induction u₁ using Submodule.Quotient.induction_on with
    | H r₁ =>
      induction u₂ using Submodule.Quotient.induction_on with
      | H r₂ =>
        change (MulOpposite.op (r₂ * r₁) : Rᵐᵒᵖ) • x =
          (MulOpposite.op r₁ : Rᵐᵒᵖ) • ((MulOpposite.op r₂ : Rᵐᵒᵖ) • x)
        rw [MulOpposite.op_mul, mul_smul]
  smul_zero q := by
    rcases MulOpposite.op_surjective q with ⟨u, rfl⟩
    induction u using Submodule.Quotient.induction_on with
    | H r =>
      change (MulOpposite.op r : Rᵐᵒᵖ) • (0 : ModI I M) = 0
      simp
  smul_add q x y := by
    rcases MulOpposite.op_surjective q with ⟨u, rfl⟩
    induction u using Submodule.Quotient.induction_on with
    | H r =>
      change (MulOpposite.op r : Rᵐᵒᵖ) • (x + y) =
        (MulOpposite.op r : Rᵐᵒᵖ) • x + (MulOpposite.op r : Rᵐᵒᵖ) • y
      rw [smul_add]
  add_smul q₁ q₂ x := by
    rcases MulOpposite.op_surjective q₁ with ⟨u₁, rfl⟩
    rcases MulOpposite.op_surjective q₂ with ⟨u₂, rfl⟩
    induction u₁ using Submodule.Quotient.induction_on with
    | H r₁ =>
      induction u₂ using Submodule.Quotient.induction_on with
      | H r₂ =>
        change (MulOpposite.op (r₁ + r₂) : Rᵐᵒᵖ) • x =
          (MulOpposite.op r₁ : Rᵐᵒᵖ) • x + (MulOpposite.op r₂ : Rᵐᵒᵖ) • x
        rw [MulOpposite.op_add, add_smul]
  zero_smul x := by
    change (MulOpposite.op (0 : R) : Rᵐᵒᵖ) • x = 0
    simp

noncomputable def map (f : M →ₗ[Rᵐᵒᵖ] N) : ModI I M →ₗ[(R ⧸ I)ᵐᵒᵖ] ModI I N where
  toFun := Submodule.mapQ (Iop I • ⊤) (Iop I • ⊤) f (by
    rw [Submodule.smul_le]
    intro a ha m _
    rw [Submodule.mem_comap, LinearMap.map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top)
  map_add' x y := map_add _ x y
  map_smul' q x := by
    rcases MulOpposite.op_surjective q with ⟨u, rfl⟩
    induction u using Submodule.Quotient.induction_on with
    | H r =>
      change Submodule.mapQ (Iop I • ⊤) (Iop I • ⊤) f _ ((MulOpposite.op r : Rᵐᵒᵖ) • x) =
        (MulOpposite.op r : Rᵐᵒᵖ) • Submodule.mapQ (Iop I • ⊤) (Iop I • ⊤) f _ x
      rw [LinearMap.map_smul]

@[simp] lemma map_mk (f : M →ₗ[Rᵐᵒᵖ] N) (m : M) :
    map (I := I) f (Submodule.Quotient.mk m) = Submodule.Quotient.mk (f m) := rfl

lemma map_surjective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Surjective f) :
    Function.Surjective (map (I := I) f) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H n =>
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨Submodule.Quotient.mk m, rfl⟩

lemma map_exact (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map (I := I) f) (map (I := I) g) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H n =>
    constructor
    · intro h0
      have hgn : g n ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ P) :=
        (Submodule.Quotient.mk_eq_zero _).mp h0
      have hlift : ∀ z ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ P),
          ∃ w ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ N), g w = z := by
        intro z hz
        exact Submodule.smul_induction_on hz
          (fun a ha p _ => by
            obtain ⟨u, rfl⟩ := hg p
            exact ⟨a • u, Submodule.smul_mem_smul ha Submodule.mem_top, LinearMap.map_smul g a u⟩)
          (fun z₁ z₂ ih₁ ih₂ => by
            obtain ⟨w₁, hw₁, rfl⟩ := ih₁
            obtain ⟨w₂, hw₂, rfl⟩ := ih₂
            exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, map_add g w₁ w₂⟩)
      obtain ⟨w, hw, hgw⟩ := hlift (g n) hgn
      have hsub : g (n - w) = 0 := by rw [map_sub, hgw, sub_self]
      obtain ⟨m, hm⟩ := (hex (n - w)).mp hsub
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      rw [map_mk, Submodule.Quotient.eq, hm]
      have : n - w - n = -w := by abel
      rw [this]
      exact Submodule.neg_mem _ hw
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Submodule.Quotient.induction_on with
      | H m =>
        rw [map_mk, map_mk, (hex (f m)).mpr ⟨m, rfl⟩, Submodule.Quotient.mk_zero]

lemma map_injective_of_subsingleton_ext1 (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hext : let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (OpDual R P)) 1)) :
    Function.Injective (map (I := I) f) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hxne
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hxne
  let qM : M →ₗ[Rᵐᵒᵖ] ModI I M := Submodule.mkQ (Iop I • ⊤)
  let cM : OpDual R M := ⟨χ.comp qM.toAddMonoidHom⟩
  have hcM_ann : ∀ a ∈ I, a • cM = 0 := by
    intro a ha
    refine OpDual.ext fun m => ?_
    change χ (qM (MulOpposite.op a • m)) = 0
    have hmem : MulOpposite.op a • m ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ M) :=
      smul_mem_Iop_top ha m
    have h0 : qM (MulOpposite.op a • m) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
    rw [h0, map_zero]
  let φM_lin : (R ⧸ I) →ₗ[R] OpDual R M :=
    Submodule.liftQ I (LinearMap.toSpanSingleton R (OpDual R M) cM) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hcM_ann a ha)
  let φM : ModuleCat.of R (R ⧸ I) ⟶ ModuleCat.of R (OpDual R M) := ModuleCat.ofHom φM_lin
  have hSd := OpDual.shortExact_dual f g hf hg hex
  have hcomp0 : (Ext.mk₀ φM).comp hSd.extClass (zero_add 1) = 0 :=
    @Subsingleton.elim _ hext _ _
  obtain ⟨eN, heN⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ I)) hSd (Ext.mk₀ φM)
    (zero_add 1) hcomp0
  obtain ⟨φN0, rfl⟩ := Ext.homEquiv₀.symm.surjective eN
  let φN : ModuleCat.of R (R ⧸ I) ⟶ ModuleCat.of R (OpDual R N) := φN0
  have hfac : φN ≫ ModuleCat.ofHom (OpDual.map f) = φM := by
    have hcomp : Ext.mk₀ (φN ≫ ModuleCat.ofHom (OpDual.map f)) = Ext.mk₀ φM := by
      rw [← Ext.mk₀_comp_mk₀]
      change (Ext.homEquiv₀.symm φN0).comp
        (Ext.mk₀ (ShortComplex.moduleCatMk (OpDual.map g) (OpDual.map f) _).g) (add_zero 0) =
        Ext.mk₀ φM
      exact heN
    exact Ext.homEquiv₀.symm.injective (by
      rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply]
      exact hcomp)
  let cN : OpDual R N := φN.hom (Ideal.Quotient.mk I 1)
  have hcN_ann : ∀ a ∈ I, a • cN = 0 := by
    intro a ha
    have h1 : a • (Ideal.Quotient.mk I 1 : R ⧸ I) = 0 := by
      change Ideal.Quotient.mk I (a * 1) = 0
      rw [mul_one]
      exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr ha
    have h2 : a • cN = φN.hom (a • (Ideal.Quotient.mk I 1 : R ⧸ I)) :=
      (LinearMap.map_smul φN.hom a (Ideal.Quotient.mk I 1)).symm
    rw [h2, h1, map_zero]
  have hcN_zero : ∀ w ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ N), cN.toChar w = 0 := by
    intro w hw
    exact Submodule.smul_induction_on hw
      (fun a ha n _ => by
        have haI : a.unop ∈ I := ha
        have h0 := congrArg (fun d : OpDual R N => d.toChar n) (hcN_ann a.unop haI)
        simpa [OpDual.smul_apply] using h0)
      (fun w₁ w₂ ih₁ ih₂ => by rw [map_add, ih₁, ih₂, add_zero])
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    have hfm : f m ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ N) :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    have h0 : cN.toChar (f m) = 0 := hcN_zero (f m) hfm
    have hEq : OpDual.map f cN = cM := by
      have hpt := congrArg (fun k => k.hom (Ideal.Quotient.mk I 1)) hfac
      change OpDual.map f cN = φM_lin (Submodule.Quotient.mk 1) at hpt
      dsimp only [φM_lin] at hpt
      rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul] at hpt
      exact hpt
    have hne : cN.toChar (f m) ≠ 0 := by
      have h1 : (OpDual.map f cN).toChar m = cM.toChar m :=
        congrArg (fun d : OpDual R M => d.toChar m) hEq
      rw [OpDual.map_apply] at h1
      rw [h1]
      exact hχ
    exact hne h0

/-- Reduction modulo `Iop I` of a finitely generated free `Rᵐᵒᵖ`-module is free over `(R ⧸ I)ᵐᵒᵖ`. -/
noncomputable def freeEquiv (m : ℕ) :
    ModI I (Fin m → Rᵐᵒᵖ) ≃ₗ[(R ⧸ I)ᵐᵒᵖ] (Fin m → (R ⧸ I)ᵐᵒᵖ) := by
  let q : Rᵐᵒᵖ →+* (R ⧸ I)ᵐᵒᵖ :=
    { toFun := fun t => MulOpposite.op (Ideal.Quotient.mk I t.unop)
      map_one' := rfl
      map_mul' := fun x y => by
        simp [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]
      map_zero' := rfl
      map_add' := fun x y => by
        simp [MulOpposite.unop_add, map_add, MulOpposite.op_add] }
  letI : Module Rᵐᵒᵖ (Fin m → (R ⧸ I)ᵐᵒᵖ) := Module.compHom (Fin m → (R ⧸ I)ᵐᵒᵖ) q
  let φ : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin m → (R ⧸ I)ᵐᵒᵖ) :=
    { toFun := fun v j => q (v j)
      map_add' := fun u v => by ext j; exact map_add q (u j) (v j)
      map_smul' := fun t v => by
        ext j
        change q (t * v j) = q t * q (v j)
        exact map_mul q t (v j) }
  have hker : LinearMap.ker φ = Iop I • (⊤ : Submodule Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ)) := by
    apply le_antisymm
    · intro v hv
      have hvj : ∀ j, v j ∈ Iop I := by
        intro j
        have h0 : q (v j) = 0 := congrFun hv j
        have h1 : Ideal.Quotient.mk I (v j).unop = 0 := MulOpposite.op_injective h0
        exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp h1
      have hvsum : v = ∑ j : Fin m, (v j) • Pi.single j (1 : Rᵐᵒᵖ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hvsum]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem_smul (hvj j) Submodule.mem_top
    · rw [Submodule.smul_le]
      intro a ha v _
      rw [LinearMap.mem_ker]
      ext j
      change q (a * v j) = 0
      rw [map_mul]
      have ha0 : q a = 0 := by
        change MulOpposite.op (Ideal.Quotient.mk I a.unop) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr ha]
        rfl
      rw [ha0, zero_mul]
  have hsurj : Function.Surjective φ := by
    intro w
    have hq : Function.Surjective q := fun y => by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y.unop
      refine ⟨MulOpposite.op r, ?_⟩
      change MulOpposite.op (Ideal.Quotient.mk I r) = y
      rw [hr, MulOpposite.op_unop]
    refine ⟨fun j => Classical.choose (hq (w j)), ?_⟩
    ext j
    exact Classical.choose_spec (hq (w j))
  let eAdd : ModI I (Fin m → Rᵐᵒᵖ) ≃+ (Fin m → (R ⧸ I)ᵐᵒᵖ) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).toAddEquiv.trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj).toAddEquiv
  exact
    { toAddEquiv := eAdd
      map_smul' := fun c x => by
        rcases MulOpposite.op_surjective c with ⟨u, rfl⟩
        induction u using Submodule.Quotient.induction_on with
        | H r =>
          induction x using Submodule.Quotient.induction_on with
          | H v =>
            ext j
            change q (MulOpposite.op r * v j) =
              MulOpposite.op (Ideal.Quotient.mk I r) * q (v j)
            rw [map_mul]
            rfl }

lemma projective_free (m : ℕ) :
    Projective (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (Fin m → Rᵐᵒᵖ))) := by
  haveI : Module.Projective (R ⧸ I)ᵐᵒᵖ (Fin m → (R ⧸ I)ᵐᵒᵖ) := inferInstance
  haveI : Module.Projective (R ⧸ I)ᵐᵒᵖ (ModI I (Fin m → Rᵐᵒᵖ)) :=
    Module.Projective.of_equiv (freeEquiv (I := I) m).symm
  exact (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (Fin m → Rᵐᵒᵖ))).projective_of_categoryTheory_projective

end ModI

end ModI

section SyzygyTower

/-- Bundled finitely generated left `T`-module. -/
structure FGMod (T : Type) [Ring T] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module T carrier
  finite : Module.Finite T carrier

instance {T : Type} [Ring T] (M : FGMod T) : AddCommGroup M.carrier := M.addCommGroup
instance {T : Type} [Ring T] (M : FGMod T) : Module T M.carrier := M.module
instance {T : Type} [Ring T] (M : FGMod T) : Module.Finite T M.carrier := M.finite

noncomputable def genFinset {T : Type} [Ring T] (M : FGMod T) : Finset M.carrier :=
  Classical.choose (Module.Finite.fg_top (R := T) (M := M.carrier))

lemma span_genFinset {T : Type} [Ring T] (M : FGMod T) :
    Submodule.span T (genFinset M : Set M.carrier) = ⊤ :=
  Classical.choose_spec (Module.Finite.fg_top (R := T) (M := M.carrier))

noncomputable def genCount {T : Type} [Ring T] (M : FGMod T) : ℕ :=
  (genFinset M).card

noncomputable def genVec {T : Type} [Ring T] (M : FGMod T) : Fin (genCount M) → M.carrier :=
  fun i => ((genFinset M).equivFin.symm i).1

noncomputable def genMap {T : Type} [Ring T] (M : FGMod T) :
    (Fin (genCount M) → T) →ₗ[T] M.carrier :=
  Fintype.linearCombination T (genVec M)

lemma genMap_surjective {T : Type} [Ring T] (M : FGMod T) :
    Function.Surjective (genMap M) := by
  unfold genMap
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  have hrange : Set.range (genVec M) = (genFinset M : Set M.carrier) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ((genFinset M).equivFin.symm i).2
    · intro hx
      exact ⟨(genFinset M).equivFin ⟨x, hx⟩, by simp [genVec]⟩
  rw [hrange, span_genFinset]

noncomputable def syz {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) : FGMod T where
  carrier := LinearMap.ker (genMap M)
  addCommGroup := inferInstance
  module := inferInstance
  finite := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)

noncomputable def syzIter {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) : ℕ → FGMod T
  | 0 => M
  | k + 1 => syz (syzIter M k)

noncomputable def syzIncl {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) (k : ℕ) :
    (syzIter M (k + 1)).carrier →ₗ[T] (Fin (genCount (syzIter M k)) → T) :=
  (LinearMap.ker (genMap (syzIter M k))).subtype

lemma syzIncl_injective {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) (k : ℕ) :
    Function.Injective (syzIncl M k) :=
  Submodule.injective_subtype _

lemma syz_exact {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) (k : ℕ) :
    Function.Exact (syzIncl M k) (genMap (syzIter M k)) := by
  change Function.Exact (LinearMap.ker (genMap (syzIter M k))).subtype (genMap (syzIter M k))
  rw [LinearMap.exact_iff, Submodule.range_subtype]

lemma syz_shortExact {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) (k : ℕ) :
    (ShortComplex.moduleCatMk (syzIncl M k) (genMap (syzIter M k)) (by
      apply LinearMap.ext; intro x; exact x.2)).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (syz_exact M k) (syzIncl_injective M k)
    (genMap_surjective (syzIter M k))

lemma ext_opDual_syzIter_subsingleton {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (I : Ideal R) [I.IsTwoSided] (r : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) r)
    (M : FGMod Rᵐᵒᵖ) :
    ∀ (k q : ℕ), 1 ≤ q → r + 1 ≤ q + k →
      let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I))
        (ModuleCat.of R (OpDual R (syzIter M k).carrier)) q) := by
  intro k
  induction k with
  | zero =>
    intro q _ hqr
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (r + 1) q (by omega) _
  | succ k ih =>
    intro q hq hqr
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    have hSd := OpDual.shortExact_dual (syzIncl M k) (genMap (syzIter M k))
      (syzIncl_injective M k) (genMap_surjective (syzIter M k)) (syz_exact M k)
    have hsubPrev : Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I))
        (ModuleCat.of R (OpDual R (syzIter M k).carrier)) (q + 1)) :=
      ih (q + 1) (by omega) (by omega)
    have hInj : Injective (ModuleCat.of R (OpDual R (Fin (genCount (syzIter M k)) → Rᵐᵒᵖ))) :=
      OpDual.injective_of_projective _
    have hInjLT : HasInjectiveDimensionLT
        (ModuleCat.of R (OpDual R (Fin (genCount (syzIter M k)) → Rᵐᵒᵖ))) 1 :=
      injective_iff_hasInjectiveDimensionLT_one.mp hInj
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ e : Ext.{0} (ModuleCat.of R (R ⧸ I))
        (ModuleCat.of R (OpDual R (syzIter M (k + 1)).carrier)) q, e = 0 from
      (h0 a).trans (h0 b).symm
    intro e
    have hcomp0 : e.comp hSd.extClass rfl = 0 :=
      @Subsingleton.elim _ hsubPrev _ _
    obtain ⟨e₂, he₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ I)) hSd e rfl hcomp0
    let e₂' : Ext.{0} (ModuleCat.of R (R ⧸ I))
        (ModuleCat.of R (OpDual R (Fin (genCount (syzIter M k)) → Rᵐᵒᵖ))) q := e₂
    have he₂0 : e₂' = 0 := by
      have : HasInjectiveDimensionLT (ModuleCat.of R (OpDual R (Fin (genCount (syzIter M k)) → Rᵐᵒᵖ))) 1 := hInjLT
      exact e₂'.eq_zero_of_hasInjectiveDimensionLT 1 hq
    rw [← he₂]
    change e₂'.comp (Ext.mk₀ (ModuleCat.ofHom (OpDual.map (syzIncl M k)))) (add_zero q) = 0
    rw [he₂0, Ext.zero_comp]

lemma modI_syz_shortExact {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (I : Ideal R) [I.IsTwoSided] (r : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) r)
    (M : FGMod Rᵐᵒᵖ) (k : ℕ) (hk : r ≤ k) :
    (ShortComplex.moduleCatMk
      (ModI.map (I := I) (syzIncl M k))
      (ModI.map (I := I) (genMap (syzIter M k)))
      (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun u => by
        change Submodule.Quotient.mk (genMap (syzIter M k) u.1) = 0
        rw [u.2, Submodule.Quotient.mk_zero])).ShortExact := by
  have hext1 := ext_opDual_syzIter_subsingleton I r hpd M k 1 le_rfl (by omega)
  exact ModuleCat.shortComplex_shortExact _
    (ModI.map_exact (syzIncl M k) (genMap (syzIter M k))
      (genMap_surjective (syzIter M k)) (syz_exact M k))
    (ModI.map_injective_of_subsingleton_ext1 (syzIncl M k) (genMap (syzIter M k))
      (syzIncl_injective M k) (genMap_surjective (syzIter M k)) (syz_exact M k) hext1)
    (ModI.map_surjective (genMap (syzIter M k)) (genMap_surjective (syzIter M k)))

lemma modI_projective_of_hasProjDimLE {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (I : Ideal R) [I.IsTwoSided] (r : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) r)
    (M : FGMod Rᵐᵒᵖ) (j : ℕ) :
    ∀ k : ℕ, r ≤ k →
      HasProjectiveDimensionLE (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (syzIter M k).carrier)) j →
      Projective (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (syzIter M (k + j)).carrier)) := by
  induction j with
  | zero =>
    intro k _ hle
    simpa using (projective_iff_hasProjectiveDimensionLE_zero _).mpr hle
  | succ j ih =>
    intro k hk hle
    have hS := modI_syz_shortExact I r hpd M k hk
    haveI hF : Projective (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (Fin (genCount (syzIter M k)) → Rᵐᵒᵖ))) :=
      ModI.projective_free (I := I) (genCount (syzIter M k))
    have hnext : HasProjectiveDimensionLE
        (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (syzIter M (k + 1)).carrier)) j :=
      (hS.hasProjectiveDimensionLT_X₃_iff j hF).mp hle
    have hres := ih (k + 1) (by omega) hnext
    have heq : k + 1 + j = k + (j + 1) := by omega
    rwa [heq] at hres

lemma projective_of_modI_projective {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (I : Ideal R) [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) (r : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) r)
    (M : FGMod Rᵐᵒᵖ) (k : ℕ) (hk : r ≤ k)
    (hP : Projective (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I (syzIter M k).carrier))) :
    Projective (ModuleCat.of Rᵐᵒᵖ (syzIter M k).carrier) := by
  let L := (syzIter M (k + 1)).carrier
  let F := Fin (genCount (syzIter M k)) → Rᵐᵒᵖ
  let K := (syzIter M k).carrier
  let ι : L →ₗ[Rᵐᵒᵖ] F := syzIncl M k
  let p : F →ₗ[Rᵐᵒᵖ] K := genMap (syzIter M k)
  have hSbar := modI_syz_shortExact I r hpd M k hk
  have hinjBar : Function.Injective (ModI.map (I := I) ι) := hSbar.moduleCat_injective_f
  have hsurjBar : Function.Surjective (ModI.map (I := I) p) := hSbar.moduleCat_surjective_g
  have hexBar : Function.Exact (ModI.map (I := I) ι) (ModI.map (I := I) p) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSbar.exact
  haveI : Module.Projective (R ⧸ I)ᵐᵒᵖ (ModI I K) :=
    (ModuleCat.of (R ⧸ I)ᵐᵒᵖ (ModI I K)).projective_of_module_projective
  obtain ⟨sBar, hsBar⟩ := Module.projective_lifting_property (ModI.map (I := I) p) LinearMap.id hsurjBar
  have hexistRet : ∀ y : ModI I F, ∃ l : ModI I L,
      ModI.map (I := I) ι l = y - sBar (ModI.map (I := I) p y) := by
    intro y
    refine (hexBar (y - sBar (ModI.map (I := I) p y))).mp ?_
    rw [map_sub, ← LinearMap.comp_apply, hsBar, LinearMap.id_apply, sub_self]
  let πBar : ModI I F →ₗ[Rᵐᵒᵖ] ModI I L :=
    { toFun := fun y => Classical.choose (hexistRet y)
      map_add' := fun y₁ y₂ => by
        apply hinjBar
        have h12 := Classical.choose_spec (hexistRet (y₁ + y₂))
        have h1 := Classical.choose_spec (hexistRet y₁)
        have h2 := Classical.choose_spec (hexistRet y₂)
        rw [h12, map_add (ModI.map (I := I) ι), h1, h2, map_add, map_add]
        abel
      map_smul' := fun t y => by
        apply hinjBar
        rw [RingHom.id_apply]
        have h1 := Classical.choose_spec (hexistRet (t • y))
        have h2 := Classical.choose_spec (hexistRet y)
        have hsmul : ∀ {A : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A] (a : Rᵐᵒᵖ) (z : ModI I A),
            a • z = (MulOpposite.op (Ideal.Quotient.mk I a.unop) : (R ⧸ I)ᵐᵒᵖ) • z := fun _ _ => rfl
        rw [h1, hsmul t (Classical.choose (hexistRet y)), map_smul (ModI.map (I := I) ι), ← hsmul t, h2]
        rw [hsmul t y, map_smul (ModI.map (I := I) p), map_smul sBar, ← hsmul t y, ← hsmul t (sBar ((ModI.map (I := I) p) y)), ← smul_sub] }
  have hπBar_ret : ∀ l : ModI I L, πBar (ModI.map (I := I) ι l) = l := by
    intro l
    apply hinjBar
    change ModI.map (I := I) ι (Classical.choose (hexistRet (ModI.map (I := I) ι l))) = _
    rw [Classical.choose_spec (hexistRet (ModI.map (I := I) ι l))]
    have h0 : ModI.map (I := I) p (ModI.map (I := I) ι l) = 0 :=
      (hexBar _).mpr ⟨l, rfl⟩
    rw [h0, map_zero, sub_zero]
  let qF : F →ₗ[Rᵐᵒᵖ] ModI I F := Submodule.mkQ (Iop I • ⊤)
  let qL : L →ₗ[Rᵐᵒᵖ] ModI I L := Submodule.mkQ (Iop I • ⊤)
  obtain ⟨π, hπ⟩ := Module.projective_lifting_property qL (πBar.comp qF) (Submodule.mkQ_surjective _)
  let φ : L →ₗ[Rᵐᵒᵖ] L := π.comp ι
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    let Q := L ⧸ LinearMap.range φ
    have hQfg : (⊤ : Submodule Rᵐᵒᵖ Q).FG := Module.Finite.fg_top
    have hQle : (⊤ : Submodule Rᵐᵒᵖ Q) ≤ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q) := by
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        have hqeq : qL (φ l) = qL l := by
          change (qL.comp π) (ι l) = qL l
          rw [hπ, LinearMap.comp_apply]
          exact hπBar_ret (qL l)
        have hdiff : l - φ l ∈ Iop I • (⊤ : Submodule Rᵐᵒᵖ L) :=
          (Submodule.Quotient.eq _).mp hqeq.symm
        have hmk : (Submodule.Quotient.mk l : Q) = Submodule.Quotient.mk (l - φ l) := by
          rw [Submodule.Quotient.eq]
          have : l - (l - φ l) = φ l := by abel
          rw [this]
          exact ⟨l, rfl⟩
        rw [hmk]
        have hmap : l - φ l ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L) :=
          Submodule.smul_mono_left (Iop_le_jacobson I hI) hdiff
        exact Submodule.smul_induction_on hmap
          (fun a ha u _ => by
            change a • (Submodule.Quotient.mk u : Q) ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q)
            exact Submodule.smul_mem_smul ha Submodule.mem_top)
          (fun u₁ u₂ ih₁ ih₂ => by
            rw [Submodule.Quotient.mk_add]
            exact Submodule.add_mem _ ih₁ ih₂)
    have hQbot : (⊤ : Submodule Rᵐᵒᵖ Q) = ⊥ :=
      Submodule.FG.eq_bot_of_le_jacobson_smul hQfg hQle
    rw [eq_top_iff]
    intro l _
    have h0 : (Submodule.Quotient.mk l : Q) = 0 := by
      have : (Submodule.Quotient.mk l : Q) ∈ (⊥ : Submodule Rᵐᵒᵖ Q) := by
        rw [← hQbot]; trivial
      exact this
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  haveI : IsNoetherian Rᵐᵒᵖ L := isNoetherian_of_isNoetherianRing_of_finite Rᵐᵒᵖ L
  let e : L ≃ₗ[Rᵐᵒᵖ] L := LinearEquiv.ofBijective φ
    (IsNoetherian.bijective_of_surjective_endomorphism φ hφ_surj)
  let ρ : F →ₗ[Rᵐᵒᵖ] L := e.symm.toLinearMap.comp π
  have hρι : ∀ l : L, ρ (ι l) = l := fun l => e.symm_apply_apply l
  have hp_surj : Function.Surjective p := genMap_surjective (syzIter M k)
  let σFun : K → F := fun x =>
    let v := Classical.choose (hp_surj x)
    v - ι (ρ v)
  have hσ_eq : ∀ v : F, σFun (p v) = v - ι (ρ v) := by
    intro v
    dsimp only [σFun]
    set w := Classical.choose (hp_surj (p v))
    have hw : p w = p v := Classical.choose_spec (hp_surj (p v))
    have hsub : p (w - v) = 0 := by rw [map_sub, hw, sub_self]
    obtain ⟨l, hl⟩ := (syz_exact M k (w - v)).mp hsub
    have hdiff : (w - ι (ρ w)) - (v - ι (ρ v)) = 0 := by
      have h1 : (w - ι (ρ w)) - (v - ι (ρ v)) = (w - v) - ι (ρ (w - v)) := by
        rw [map_sub, map_sub]; abel
      rw [h1, ← hl, hρι, sub_self]
    exact sub_eq_zero.mp hdiff
  let σ : K →ₗ[Rᵐᵒᵖ] F :=
    { toFun := σFun
      map_add' := fun x₁ x₂ => by
        obtain ⟨v₁, rfl⟩ := hp_surj x₁
        obtain ⟨v₂, rfl⟩ := hp_surj x₂
        rw [← map_add, hσ_eq, hσ_eq, hσ_eq, map_add, map_add]
        abel
      map_smul' := fun t x => by
        obtain ⟨v, rfl⟩ := hp_surj x
        rw [← LinearMap.map_smul, hσ_eq, hσ_eq, LinearMap.map_smul, LinearMap.map_smul, smul_sub]
        rfl }
  have hpσ : p.comp σ = LinearMap.id := by
    ext x
    obtain ⟨v, rfl⟩ := hp_surj x
    change p (σFun (p v)) = p v
    rw [hσ_eq, map_sub, show p (ι (ρ v)) = 0 from (ρ v).2, sub_zero]
  haveI : Module.Projective Rᵐᵒᵖ F := inferInstance
  haveI : Module.Projective Rᵐᵒᵖ K := Module.Projective.of_split σ p hpσ
  exact (ModuleCat.of Rᵐᵒᵖ K).projective_of_categoryTheory_projective

lemma hasProjectiveDimensionLE_of_syzIter_projective {T : Type} [Ring T] [IsNoetherianRing T]
    (M : FGMod T) (m : ℕ) :
    ∀ k : ℕ, Projective (ModuleCat.of T (syzIter M (k + m)).carrier) →
      HasProjectiveDimensionLE (ModuleCat.of T (syzIter M k).carrier) m := by
  induction m with
  | zero =>
    intro k hP
    simpa using (projective_iff_hasProjectiveDimensionLE_zero _).mp hP
  | succ m ih =>
    intro k hP
    have hS := syz_shortExact M k
    haveI hF : Projective (ModuleCat.of T (Fin (genCount (syzIter M k)) → T)) :=
      (ModuleCat.of T (Fin (genCount (syzIter M k)) → T)).projective_of_categoryTheory_projective
    have heq : k + 1 + m = k + (m + 1) := by omega
    have hP' : Projective (ModuleCat.of T (syzIter M (k + 1 + m)).carrier) := by
      rwa [heq]
    have hprev := ih (k + 1) hP'
    exact (hS.hasProjectiveDimensionLT_X₃_iff m hF).mpr hprev

end SyzygyTower

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro R _ _ _ hjac J
  rcases hjac with ⟨I, hTwo, _, hIjac, hpdI, hgdQ⟩
  letI : I.IsTwoSided := hTwo
  rcases WithTop.ne_top_iff_exists.mp hpdI.ne with ⟨r, hr⟩
  rcases WithTop.ne_top_iff_exists.mp hgdQ.ne with ⟨d, hd⟩
  have hpdI_le : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) r :=
    (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.projDim_le_iff _ r).mp (le_of_eq hr.symm)
  let M : OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.FGMod Rᵐᵒᵖ :=
    { carrier := Rᵐᵒᵖ ⧸ J
      addCommGroup := inferInstance
      module := inferInstance
      finite := inferInstance }
  have hModI_le : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of (R ⧸ I)ᵐᵒᵖ
        (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.ModI I
          (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.syzIter M r).carrier)) d :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.hasProjectiveDimensionLE_of_leftGlobalDim_le
      d (le_of_eq hd.symm) _
  have hModI_proj : CategoryTheory.Projective
      (ModuleCat.of (R ⧸ I)ᵐᵒᵖ
        (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.ModI I
          (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.syzIter M (r + d)).carrier)) :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.modI_projective_of_hasProjDimLE
      I r hpdI_le M d r le_rfl hModI_le
  have hSyz_proj : CategoryTheory.Projective
      (ModuleCat.of Rᵐᵒᵖ
        (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.syzIter M (0 + (r + d))).carrier) := by
    rw [Nat.zero_add]
    exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.projective_of_modI_projective
      I hIjac r hpdI_le M (r + d) (Nat.le_add_right r d) hModI_proj
  have hM_le : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) (r + d) :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.hasProjectiveDimensionLE_of_syzIter_projective
      M (r + d) 0 hSyz_proj
  have hle : OMA.S_mo_289562.projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ ((r + d : ℕ) : ℕ∞) :=
    (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.projDim_le_iff _ (r + d)).mpr hM_le
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top (r + d))
