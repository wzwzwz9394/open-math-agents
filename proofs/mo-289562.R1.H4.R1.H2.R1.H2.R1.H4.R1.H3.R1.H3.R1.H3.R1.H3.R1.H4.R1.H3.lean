import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3`
(Central Zariski open cover patching):
If `T = Rᵐᵒᵖ` is left Noetherian and `Subring.center T` has a finite family `z i` with
`∑ i, a i * z i = 1` such that each central localization `S i = T[z i⁻¹]` has
`leftGlobalDim (S i) ≤ d`, then for any finitely generated left `T`-module `K`, any left
`T`-module `N`, and any `k ≥ d + 1`, every `e : Ext T K N k` is annihilated by a power of each
`z i` via the central action on `N`. Hence `1` lies in the radical of the annihilator ideal of `e`
in `Subring.center T`, so `e = 0`. Thus `HasProjectiveDimensionLE (T ⧸ J) d` and
`projDim T (T ⧸ J) < ⊤` for every left ideal `J : Ideal T`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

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

section CentralPatch

variable {T : Type} [Ring T]

lemma center_mul_comm (c : Subring.center T) (t : T) : (c : T) * t = t * (c : T) :=
  (Subring.mem_center_iff.mp c.2 t).symm

lemma center_pow_mul_comm (c : Subring.center T) (k : ℕ) (t : T) :
    (c : T) ^ k * t = t * (c : T) ^ k :=
  Commute.pow_left (center_mul_comm c t) k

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

lemma f_center_mul_comm {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t) (s : S) :
    f (z : T) * s = s * f (z : T) := by
  rcases hore s with ⟨k, t, hk⟩
  let u : Sˣ := hfu.unit
  have hu : (u : S) = f (z : T) := hfu.unit_spec
  have hinv : ((u⁻¹ : Sˣ) : S) ^ k * (f (z : T)) ^ k = 1 := by
    rw [← hu]
    exact units_inv_pow_mul_pow u k
  have h1 : (f (z : T)) ^ k * (f (z : T) * s) = (f (z : T)) ^ k * (s * f (z : T)) := by
    calc (f (z : T)) ^ k * (f (z : T) * s)
        = f (z : T) * ((f (z : T)) ^ k * s) := by
            rw [← mul_assoc, ← pow_succ, pow_succ', mul_assoc]
      _ = f (z : T) * f t := by rw [hk]
      _ = f ((z : T) * t) := (map_mul f _ _).symm
      _ = f (t * (z : T)) := by rw [center_mul_comm z t]
      _ = f t * f (z : T) := map_mul f _ _
      _ = ((f (z : T)) ^ k * s) * f (z : T) := by rw [hk]
      _ = (f (z : T)) ^ k * (s * f (z : T)) := mul_assoc _ _ _
  calc f (z : T) * s
      = (((u⁻¹ : Sˣ) : S) ^ k * (f (z : T)) ^ k) * (f (z : T) * s) := by rw [hinv, one_mul]
    _ = ((u⁻¹ : Sˣ) : S) ^ k * ((f (z : T)) ^ k * (f (z : T) * s)) := mul_assoc _ _ _
    _ = ((u⁻¹ : Sˣ) : S) ^ k * ((f (z : T)) ^ k * (s * f (z : T))) := by rw [h1]
    _ = (((u⁻¹ : Sˣ) : S) ^ k * (f (z : T)) ^ k) * (s * f (z : T)) := (mul_assoc _ _ _).symm
    _ = s * f (z : T) := by rw [hinv, one_mul]

lemma uinv_mul_comm {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t) (s : S) :
    ((hfu.unit⁻¹ : Sˣ) : S) * s = s * ((hfu.unit⁻¹ : Sˣ) : S) := by
  let u : Sˣ := hfu.unit
  have hu : (u : S) = f (z : T) := hfu.unit_spec
  have hcomm : (u : S) * s = s * (u : S) := by
    rw [hu]
    exact f_center_mul_comm z f hfu hore s
  calc ((u⁻¹ : Sˣ) : S) * s
      = ((u⁻¹ : Sˣ) : S) * s * ((u : S) * ((u⁻¹ : Sˣ) : S)) := by rw [Units.mul_inv, mul_one]
    _ = ((u⁻¹ : Sˣ) : S) * (s * (u : S)) * ((u⁻¹ : Sˣ) : S) := by simp only [mul_assoc]
    _ = ((u⁻¹ : Sˣ) : S) * ((u : S) * s) * ((u⁻¹ : Sˣ) : S) := by rw [← hcomm]
    _ = (((u⁻¹ : Sˣ) : S) * (u : S)) * s * ((u⁻¹ : Sˣ) : S) := by simp only [mul_assoc]
    _ = s * ((u⁻¹ : Sˣ) : S) := by rw [Units.inv_mul, one_mul]

/-! Central localization of modules `LocMod` -/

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

def locEtaAddHom (x : T) (N : Type) [AddCommGroup N] [Module T N] :
    N →+ LocMod x N where
  toFun := locMk x 0
  map_zero' := rfl
  map_add' n₁ n₂ := by
    show locMk x 0 (n₁ + n₂) = locMk x 0 n₁ + locMk x 0 n₂
    rw [locMk_add]
    simp

lemma locEtaAddHom_apply (x : T) (N : Type) [AddCommGroup N] [Module T N] (n : N) :
    locEtaAddHom x N n = locMk x 0 n := rfl

def locSmulAux (z : Subring.center T) {N : Type} [AddCommGroup N] [Module T N]
    (j : ℕ) (t : T) : LocMod (z : T) N → LocMod (z : T) N :=
  Quotient.lift (fun p => locMk (z : T) (j + p.1) (t • p.2)) (by
    rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ ⟨a, b, hk, hn⟩
    apply Quotient.sound
    refine ⟨a, b, by omega, ?_⟩
    change (z : T) ^ a • (t • n₁) = (z : T) ^ b • (t • n₂)
    rw [smul_smul, center_pow_mul_comm z a t, mul_smul, hn, ← mul_smul,
      ← center_pow_mul_comm z b t, ← smul_smul])

lemma locSmulAux_eq_of_ore {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0)
    {N : Type} [AddCommGroup N] [Module T N]
    {s : S} {j₁ j₂ : ℕ} {t₁ t₂ : T}
    (h₁ : (f (z : T)) ^ j₁ * s = f t₁) (h₂ : (f (z : T)) ^ j₂ * s = f t₂)
    (q : LocMod (z : T) N) :
    locSmulAux z j₁ t₁ q = locSmulAux z j₂ t₂ q := by
  have h12 : f ((z : T) ^ j₂ * t₁ - (z : T) ^ j₁ * t₂) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂,
      ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm j₂ j₁, sub_self]
  rcases hker _ h12 with ⟨r, hr⟩
  have hpow : (z : T) ^ (r + j₂) * t₁ = (z : T) ^ (r + j₁) * t₂ := by
    rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at hr
    exact hr
  refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
  apply Quotient.sound
  refine ⟨r + j₂, r + j₁, by omega, ?_⟩
  change (z : T) ^ (r + j₂) • (t₁ • n) = (z : T) ^ (r + j₁) • (t₂ • n)
  rw [smul_smul, smul_smul, hpow]

noncomputable def locModule {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0)
    (N : Type) [AddCommGroup N] [Module T N] : Module S (LocMod (z : T) N) := by
  let smulFn : S → LocMod (z : T) N → LocMod (z : T) N := fun s q =>
    locSmulAux z (Classical.choose (hore s)) (Classical.choose (Classical.choose_spec (hore s))) q
  have hsmul_eq : ∀ (s : S) (j : ℕ) (t : T), (f (z : T)) ^ j * s = f t →
      ∀ q : LocMod (z : T) N, smulFn s q = locSmulAux z j t q := fun s j t h q =>
    locSmulAux_eq_of_ore z f hker (Classical.choose_spec (Classical.choose_spec (hore s))) h q
  refine
    { smul := smulFn
      one_smul := fun q => by
        show smulFn 1 q = q
        rw [hsmul_eq 1 0 1 (by simp) q]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        exact ⟨0, 0, by omega, by simp⟩
      mul_smul := fun s₁ s₂ q => by
        show smulFn (s₁ * s₂) q = smulFn s₁ (smulFn s₂ q)
        rcases hore s₁ with ⟨j₁, t₁, h₁⟩
        rcases hore s₂ with ⟨j₂, t₂, h₂⟩
        have hcomm : (f (z : T)) ^ j₂ * s₁ = s₁ * (f (z : T)) ^ j₂ :=
          Commute.pow_left (f_center_mul_comm z f hfu hore s₁) j₂
        have h12 : (f (z : T)) ^ (j₁ + j₂) * (s₁ * s₂) = f (t₁ * t₂) := by
          calc (f (z : T)) ^ (j₁ + j₂) * (s₁ * s₂)
              = (f (z : T)) ^ j₁ * ((f (z : T)) ^ j₂ * s₁) * s₂ := by
                  rw [pow_add]; simp only [mul_assoc]
            _ = (f (z : T)) ^ j₁ * (s₁ * (f (z : T)) ^ j₂) * s₂ := by rw [hcomm]
            _ = ((f (z : T)) ^ j₁ * s₁) * ((f (z : T)) ^ j₂ * s₂) := by simp only [mul_assoc]
            _ = f t₁ * f t₂ := by rw [h₁, h₂]
            _ = f (t₁ * t₂) := (map_mul f t₁ t₂).symm
        rw [hsmul_eq (s₁ * s₂) (j₁ + j₂) (t₁ * t₂) h12 q,
          hsmul_eq s₂ j₂ t₂ h₂ q, hsmul_eq s₁ j₁ t₁ h₁]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        refine ⟨0, 0, by omega, ?_⟩
        simp [mul_smul]
      smul_zero := fun s => by
        show smulFn s 0 = 0
        rcases hore s with ⟨j, t, h⟩
        rw [hsmul_eq s j t h, locMk_zero]
        apply Quotient.sound
        exact ⟨0, j, by omega, by simp⟩
      smul_add := fun s q₁ q₂ => by
        show smulFn s (q₁ + q₂) = smulFn s q₁ + smulFn s q₂
        rcases hore s with ⟨j, t, h⟩
        rw [hsmul_eq s j t h, hsmul_eq s j t h, hsmul_eq s j t h]
        refine Quotient.inductionOn₂ q₁ q₂ fun ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ => ?_
        change locSmulAux z j t (locMk (z : T) k₁ n₁ + locMk (z : T) k₂ n₂) =
          locMk (z : T) (j + k₁) (t • n₁) + locMk (z : T) (j + k₂) (t • n₂)
        rw [locMk_add, locMk_add]
        apply Quotient.sound
        refine ⟨j, 0, by omega, ?_⟩
        change (z : T) ^ j • (t • ((z : T) ^ k₂ • n₁ + (z : T) ^ k₁ • n₂)) =
          (z : T) ^ 0 • ((z : T) ^ (j + k₂) • (t • n₁) + (z : T) ^ (j + k₁) • (t • n₂))
        rw [pow_zero, one_smul, smul_add, smul_add]
        congr 1
        · rw [smul_smul, smul_smul, smul_smul, mul_assoc, ← center_pow_mul_comm z k₂ t,
            ← mul_assoc, ← pow_add]
        · rw [smul_smul, smul_smul, smul_smul, mul_assoc, ← center_pow_mul_comm z k₁ t,
            ← mul_assoc, ← pow_add]
      add_smul := fun s₁ s₂ q => by
        show smulFn (s₁ + s₂) q = smulFn s₁ q + smulFn s₂ q
        rcases hore s₁ with ⟨j₁, t₁, h₁⟩
        rcases hore s₂ with ⟨j₂, t₂, h₂⟩
        have h12 : (f (z : T)) ^ (j₁ + j₂) * (s₁ + s₂) =
            f ((z : T) ^ j₂ * t₁ + (z : T) ^ j₁ * t₂) := by
          rw [mul_add, map_add, map_mul, map_mul, map_pow, map_pow]
          congr 1
          · rw [add_comm, pow_add, mul_assoc, h₁]
          · rw [pow_add, mul_assoc, h₂]
        rw [hsmul_eq (s₁ + s₂) (j₁ + j₂) ((z : T) ^ j₂ * t₁ + (z : T) ^ j₁ * t₂) h12 q,
          hsmul_eq s₁ j₁ t₁ h₁ q, hsmul_eq s₂ j₂ t₂ h₂ q]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        change locMk (z : T) (j₁ + j₂ + k) (((z : T) ^ j₂ * t₁ + (z : T) ^ j₁ * t₂) • n) =
          locMk (z : T) (j₁ + k) (t₁ • n) + locMk (z : T) (j₂ + k) (t₂ • n)
        rw [locMk_add]
        apply Quotient.sound
        refine ⟨k, 0, by omega, ?_⟩
        change (z : T) ^ k • (((z : T) ^ j₂ * t₁ + (z : T) ^ j₁ * t₂) • n) =
          (z : T) ^ 0 • ((z : T) ^ (j₂ + k) • (t₁ • n) + (z : T) ^ (j₁ + k) • (t₂ • n))
        rw [pow_zero, one_smul, add_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          ← mul_assoc, ← pow_add, add_comm k j₂, ← mul_assoc, ← pow_add, add_comm k j₁]
      zero_smul := fun q => by
        show smulFn 0 q = 0
        rw [hsmul_eq 0 0 0 (by simp) q, locMk_zero]
        refine Quotient.inductionOn q fun ⟨k, n⟩ => ?_
        apply Quotient.sound
        exact ⟨0, k, by omega, by simp⟩ }

lemma locModule_smul_mk {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0)
    {N : Type} [AddCommGroup N] [Module T N]
    (s : S) (j : ℕ) (t : T) (h : (f (z : T)) ^ j * s = f t) (k : ℕ) (n : N) :
    letI : Module S (LocMod (z : T) N) := locModule z f hfu hore hker N
    s • locMk (z : T) k n = locMk (z : T) (j + k) (t • n) := by
  let _ : Module S (LocMod (z : T) N) := locModule z f hfu hore hker N
  exact locSmulAux_eq_of_ore z f hker
    (Classical.choose_spec (Classical.choose_spec (hore s))) h (locMk (z : T) k n)

lemma locModule_f_smul_mk {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0)
    {N : Type} [AddCommGroup N] [Module T N] (r : T) (k : ℕ) (n : N) :
    letI : Module S (LocMod (z : T) N) := locModule z f hfu hore hker N
    f r • locMk (z : T) k n = locMk (z : T) k (r • n) := by
  let _ : Module S (LocMod (z : T) N) := locModule z f hfu hore hker N
  simpa using locModule_smul_mk z f hfu hore hker (f r) 0 r (by simp) k n

noncomputable def locMap {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0)
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (g : M →ₗ[T] N) :
    @LinearMap S S _ _ (RingHom.id S) (LocMod (z : T) M) (LocMod (z : T) N) _ _
      (locModule z f hfu hore hker M) (locModule z f hfu hore hker N) := by
  letI : Module S (LocMod (z : T) M) := locModule z f hfu hore hker M
  letI : Module S (LocMod (z : T) N) := locModule z f hfu hore hker N
  let toF : LocMod (z : T) M → LocMod (z : T) N :=
    Quotient.lift (fun p => locMk (z : T) p.1 (g p.2)) (by
      rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ ⟨a, b, hk, hm⟩
      apply Quotient.sound
      refine ⟨a, b, hk, ?_⟩
      change (z : T) ^ a • g m₁ = (z : T) ^ b • g m₂
      rw [← map_smul, ← map_smul, hm])
  refine
    { toFun := toF
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ => by
        change toF (locMk (z : T) k₁ m₁ + locMk (z : T) k₂ m₂) =
          locMk (z : T) k₁ (g m₁) + locMk (z : T) k₂ (g m₂)
        rw [locMk_add, locMk_add]
        show locMk (z : T) (k₁ + k₂) (g ((z : T) ^ k₂ • m₁ + (z : T) ^ k₁ • m₂)) =
          locMk (z : T) (k₁ + k₂) ((z : T) ^ k₂ • g m₁ + (z : T) ^ k₁ • g m₂)
        rw [map_add, map_smul, map_smul]
      map_smul' := fun s q => by
        rcases hore s with ⟨j, t, h⟩
        refine Quotient.inductionOn q fun ⟨k, m⟩ => ?_
        change toF (s • locMk (z : T) k m) = s • locMk (z : T) k (g m)
        rw [locModule_smul_mk z f hfu hore hker s j t h k m,
          locModule_smul_mk z f hfu hore hker s j t h k (g m)]
        change locMk (z : T) (j + k) (g (t • m)) = locMk (z : T) (j + k) (t • g m)
        rw [map_smul] }

lemma locMap_mk {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0)
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (g : M →ₗ[T] N) (k : ℕ) (m : M) :
    locMap z f hfu hore hker g (locMk (z : T) k m) = locMk (z : T) k (g m) := rfl

lemma projective_loc_fin {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0) (n : ℕ) :
    @Projective (ModuleCat.{0} S) _
      (@ModuleCat.of S _ (LocMod (z : T) (Fin n → T)) _
        (locModule z f hfu hore hker (Fin n → T))) := by
  let _ : Module S (LocMod (z : T) (Fin n → T)) := locModule z f hfu hore hker (Fin n → T)
  let u : Sˣ := hfu.unit
  have hu : (u : S) = f (z : T) := hfu.unit_spec
  have hinv_mul : ∀ r : ℕ, ((u⁻¹ : Sˣ) : S) ^ r * (f (z : T)) ^ r = 1 := fun r => by
    rw [← hu]
    exact units_inv_pow_mul_pow u r
  have hmul_inv : ∀ r : ℕ, (f (z : T)) ^ r * ((u⁻¹ : Sˣ) : S) ^ r = 1 := fun r => by
    rw [← hu]
    exact units_pow_mul_inv_pow u r
  let φFun : LocMod (z : T) (Fin n → T) → (Fin n → S) :=
    Quotient.lift (fun p j => ((u⁻¹ : Sˣ) : S) ^ p.1 * f (p.2 j)) (by
      rintro ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ ⟨a, b, hk, hv⟩
      funext j
      have hvj : (z : T) ^ a * v₁ j = (z : T) ^ b * v₂ j := congrFun hv j
      calc ((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j)
          = (((u⁻¹ : Sˣ) : S) ^ (k₁ + a) * (f (z : T)) ^ a) * f (v₁ j) := by
              rw [pow_add, mul_assoc (((u⁻¹ : Sˣ) : S) ^ k₁), hinv_mul, mul_one]
        _ = ((u⁻¹ : Sˣ) : S) ^ (k₁ + a) * f ((z : T) ^ a * v₁ j) := by
              rw [mul_assoc, map_mul, map_pow]
        _ = ((u⁻¹ : Sˣ) : S) ^ (k₂ + b) * f ((z : T) ^ b * v₂ j) := by rw [hk, hvj]
        _ = (((u⁻¹ : Sˣ) : S) ^ (k₂ + b) * (f (z : T)) ^ b) * f (v₂ j) := by
              rw [map_mul, map_pow, mul_assoc]
        _ = ((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j) := by
              rw [pow_add, mul_assoc (((u⁻¹ : Sˣ) : S) ^ k₂), hinv_mul, mul_one])
  let φ : LocMod (z : T) (Fin n → T) →ₗ[S] (Fin n → S) :=
    { toFun := φFun
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ => by
        funext j
        change φFun (locMk (z : T) k₁ v₁ + locMk (z : T) k₂ v₂) j =
          ((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j) + ((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j)
        rw [locMk_add]
        change ((u⁻¹ : Sˣ) : S) ^ (k₁ + k₂) * f ((z : T) ^ k₂ * v₁ j + (z : T) ^ k₁ * v₂ j) =
          ((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j) + ((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j)
        rw [map_add, map_mul, map_mul, map_pow, map_pow, mul_add]
        congr 1
        · rw [← mul_assoc, pow_add, mul_assoc (((u⁻¹ : Sˣ) : S) ^ k₁), hinv_mul, mul_one]
        · rw [← mul_assoc, add_comm k₁ k₂, pow_add, mul_assoc (((u⁻¹ : Sˣ) : S) ^ k₂),
            hinv_mul, mul_one]
      map_smul' := fun s q => by
        rcases hore s with ⟨j, t, h⟩
        refine Quotient.inductionOn q fun ⟨k, v⟩ => ?_
        funext i
        change φFun (s • locMk (z : T) k v) i =
          s * (((u⁻¹ : Sˣ) : S) ^ k * f (v i))
        rw [locModule_smul_mk z f hfu hore hker s j t h k v]
        change ((u⁻¹ : Sˣ) : S) ^ (j + k) * f (t * v i) =
          s * (((u⁻¹ : Sˣ) : S) ^ k * f (v i))
        have hs : s = ((u⁻¹ : Sˣ) : S) ^ j * f t := by
          calc s = (((u⁻¹ : Sˣ) : S) ^ j * (f (z : T)) ^ j) * s := by rw [hinv_mul, one_mul]
            _ = ((u⁻¹ : Sˣ) : S) ^ j * ((f (z : T)) ^ j * s) := mul_assoc _ _ _
            _ = ((u⁻¹ : Sˣ) : S) ^ j * f t := by rw [h]
        have hcomm : ((u⁻¹ : Sˣ) : S) ^ k * f t = f t * ((u⁻¹ : Sˣ) : S) ^ k :=
          Commute.pow_left (uinv_mul_comm z f hfu hore (f t)) k
        rw [hs, map_mul, pow_add]
        calc ((u⁻¹ : Sˣ) : S) ^ j * ((u⁻¹ : Sˣ) : S) ^ k * (f t * f (v i))
            = ((u⁻¹ : Sˣ) : S) ^ j * (((u⁻¹ : Sˣ) : S) ^ k * f t) * f (v i) := by
                simp only [mul_assoc]
          _ = ((u⁻¹ : Sˣ) : S) ^ j * (f t * ((u⁻¹ : Sˣ) : S) ^ k) * f (v i) := by rw [hcomm]
          _ = ((u⁻¹ : Sˣ) : S) ^ j * f t * (((u⁻¹ : Sˣ) : S) ^ k * f (v i)) := by
                simp only [mul_assoc] }
  have hφ_apply : ∀ (k : ℕ) (v : Fin n → T) (j : Fin n),
      φ (locMk (z : T) k v) j = ((u⁻¹ : Sˣ) : S) ^ k * f (v j) := fun _ _ _ => rfl
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ h => ?_) hq
      have hkerj : ∀ j : Fin n, ∃ r : ℕ,
          (z : T) ^ r * ((z : T) ^ k₂ * v₁ j - (z : T) ^ k₁ * v₂ j) = 0 := fun j => by
        have hj : ((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j) = ((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j) := by
          have hj' : φ (locMk (z : T) k₁ v₁) j = φ (locMk (z : T) k₂ v₂) j := congrFun h j
          rw [hφ_apply, hφ_apply] at hj'
          exact hj'
        have hmul : f ((z : T) ^ k₂ * v₁ j) = f ((z : T) ^ k₁ * v₂ j) := by
          have h1 := congrArg (fun w => (f (z : T)) ^ (k₁ + k₂) * w) hj
          have hlhs : (f (z : T)) ^ (k₁ + k₂) * (((u⁻¹ : Sˣ) : S) ^ k₁ * f (v₁ j)) =
              (f (z : T)) ^ k₂ * f (v₁ j) := by
            rw [add_comm, pow_add, mul_assoc, ← mul_assoc ((f (z : T)) ^ k₁), hmul_inv, one_mul]
          have hrhs : (f (z : T)) ^ (k₁ + k₂) * (((u⁻¹ : Sˣ) : S) ^ k₂ * f (v₂ j)) =
              (f (z : T)) ^ k₁ * f (v₂ j) := by
            rw [pow_add, mul_assoc, ← mul_assoc ((f (z : T)) ^ k₂), hmul_inv, one_mul]
          rw [hlhs, hrhs] at h1
          simpa [map_mul, map_pow] using h1
        exact hker _ (by rw [map_sub, hmul, sub_self])
      choose rj hrj using hkerj
      let R : ℕ := Finset.univ.sup rj
      apply Quotient.sound
      refine ⟨R + k₂, R + k₁, by omega, ?_⟩
      funext j
      change (z : T) ^ (R + k₂) * v₁ j = (z : T) ^ (R + k₁) * v₂ j
      have hle : rj j ≤ R := Finset.le_sup (f := rj) (Finset.mem_univ j)
      have hR : (z : T) ^ R * ((z : T) ^ k₂ * v₁ j - (z : T) ^ k₁ * v₂ j) = 0 := by
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hrj j, mul_zero]
      rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at hR
      exact hR
    · intro w
      let kj : Fin n → ℕ := fun j => Classical.choose (hore (w j))
      let tj : Fin n → T := fun j => Classical.choose (Classical.choose_spec (hore (w j)))
      have hjt : ∀ j : Fin n, (f (z : T)) ^ (kj j) * w j = f (tj j) := fun j =>
        Classical.choose_spec (Classical.choose_spec (hore (w j)))
      let K : ℕ := Finset.univ.sup kj
      let v : Fin n → T := fun j => (z : T) ^ (K - kj j) * tj j
      refine ⟨locMk (z : T) K v, ?_⟩
      funext j
      rw [hφ_apply]
      have hle : kj j ≤ K := Finset.le_sup (f := kj) (Finset.mem_univ j)
      calc ((u⁻¹ : Sˣ) : S) ^ K * f ((z : T) ^ (K - kj j) * tj j)
          = ((u⁻¹ : Sˣ) : S) ^ K * ((f (z : T)) ^ (K - kj j) * f (tj j)) := by
              rw [map_mul, map_pow]
        _ = ((u⁻¹ : Sˣ) : S) ^ K * ((f (z : T)) ^ (K - kj j) * ((f (z : T)) ^ (kj j) * w j)) := by
              rw [hjt j]
        _ = (((u⁻¹ : Sˣ) : S) ^ K * (f (z : T)) ^ K) * w j := by
              rw [← mul_assoc ((f (z : T)) ^ (K - kj j)), ← pow_add, Nat.sub_add_cancel hle,
                ← mul_assoc]
        _ = w j := by rw [hinv_mul, one_mul]
  let e := LinearEquiv.ofBijective φ hbij
  have hfree : Module.Projective S (Fin n → S) := inferInstance
  have hproj : Module.Projective S (LocMod (z : T) (Fin n → T)) := Module.Projective.of_equiv e.symm
  exact (IsProjective.iff_projective _).mp hproj

/-! Central action on Ext groups -/

def centerSmul (c : Subring.center T) (N : ModuleCat.{0} T) : N ⟶ N :=
  ModuleCat.ofHom
    { toFun := fun x => (c : T) • x
      map_add' := fun x y => smul_add (c : T) x y
      map_smul' := fun t x => by
        show (c : T) • (t • x) = t • ((c : T) • x)
        rw [smul_smul, center_mul_comm c t, mul_smul] }

lemma centerSmul_one (N : ModuleCat.{0} T) : centerSmul (1 : Subring.center T) N = 𝟙 N := by
  apply ModuleCat.hom_ext
  ext x
  exact one_smul T x

lemma centerSmul_zero (N : ModuleCat.{0} T) : centerSmul (0 : Subring.center T) N = 0 := by
  apply ModuleCat.hom_ext
  ext x
  exact zero_smul T x

lemma centerSmul_add (c₁ c₂ : Subring.center T) (N : ModuleCat.{0} T) :
    centerSmul (c₁ + c₂) N = centerSmul c₁ N + centerSmul c₂ N := by
  apply ModuleCat.hom_ext
  ext x
  exact add_smul (c₁ : T) (c₂ : T) x

lemma centerSmul_mul (c₁ c₂ : Subring.center T) (N : ModuleCat.{0} T) :
    centerSmul (c₁ * c₂) N = centerSmul c₁ N ≫ centerSmul c₂ N := by
  apply ModuleCat.hom_ext
  ext x
  show ((c₁ : T) * (c₂ : T)) • x = (c₂ : T) • ((c₁ : T) • x)
  rw [center_mul_comm c₁ (c₂ : T), mul_smul]

noncomputable def centerAct (c : Subring.center T) {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k) :
    letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    Ext.{0} K N k :=
  letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  e.comp (Ext.mk₀ (centerSmul c N)) (add_zero k)

lemma centerAct_one {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k) :
    centerAct (1 : Subring.center T) e = e := by
  let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  unfold centerAct
  rw [centerSmul_one, Ext.comp_mk₀_id]

lemma centerAct_zero {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k) :
    centerAct (0 : Subring.center T) e = 0 := by
  let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  unfold centerAct
  rw [centerSmul_zero, Ext.mk₀_zero, Ext.comp_zero]

lemma centerAct_add (c₁ c₂ : Subring.center T) {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k) :
    centerAct (c₁ + c₂) e = centerAct c₁ e + centerAct c₂ e := by
  let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  unfold centerAct
  rw [centerSmul_add, Ext.mk₀_add, Ext.comp_add]

lemma centerAct_mul (c₁ c₂ : Subring.center T) {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k) :
    centerAct (c₁ * c₂) e = centerAct c₂ (centerAct c₁ e) := by
  let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
  unfold centerAct
  rw [centerSmul_mul, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]

def annihilatorIdeal {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k) : Ideal (Subring.center T) where
  carrier := {c : Subring.center T | centerAct c e = 0}
  zero_mem' := centerAct_zero e
  add_mem' := fun {a b} ha hb => by
    show centerAct (a + b) e = 0
    rw [centerAct_add, ha, hb, add_zero]
  smul_mem' := fun a {b} hb => by
    show centerAct (a * b) e = 0
    rw [mul_comm, centerAct_mul, hb]
    let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    exact Ext.zero_comp _ _ _ _ _

lemma eq_zero_of_exists_pow_centerAct_eq_zero {K N : ModuleCat.{0} T} {k : ℕ}
    (e : letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
      Ext.{0} K N k)
    (m : ℕ) (z a : Fin m → Subring.center T)
    (hsum : ∑ i : Fin m, a i * z i = 1)
    (h : ∀ i : Fin m, ∃ r : ℕ, centerAct (z i ^ r) e = 0) :
    e = 0 := by
  let I : Ideal (Subring.center T) := annihilatorIdeal e
  have hz_rad : ∀ i : Fin m, z i ∈ I.radical := fun i => by
    rcases h i with ⟨r, hr⟩
    exact ⟨r, hr⟩
  have h1_rad : (1 : Subring.center T) ∈ I.radical := by
    rw [← hsum]
    exact I.radical.sum_mem fun i _ => I.radical.mul_mem_left (a i) (hz_rad i)
  rcases h1_rad with ⟨N₀, hN₀⟩
  rw [one_pow] at hN₀
  have h1 : centerAct (1 : Subring.center T) e = 0 := hN₀
  rw [centerAct_one] at h1
  exact h1

/-! Local vanishing of Ext implies annihilation by a power of z -/

lemma exists_pow_centerAct_eq_zero [IsNoetherianRing T]
    {S : Type} [Ring S] (z : Subring.center T) (f : T →+* S)
    (hfu : IsUnit (f (z : T)))
    (hore : ∀ s : S, ∃ (k : ℕ) (t : T), (f (z : T)) ^ k * s = f t)
    (hker : ∀ t : T, f t = 0 → ∃ k : ℕ, (z : T) ^ k * t = 0) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
        (N : ModuleCat.{0} T),
        letI : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
        letI : HasExt.{0} (ModuleCat.{0} S) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} S)
        (∀ y : Ext.{0}
          (@ModuleCat.of S _ (LocMod (z : T) K) _ (locModule z f hfu hore hker K))
          (@ModuleCat.of S _ (LocMod (z : T) N) _ (locModule z f hfu hore hker N)) k, y = 0) →
        ∀ e : Ext.{0} (ModuleCat.of T K) N k,
          ∃ r : ℕ, centerAct (z ^ r) e = 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ K _ _ _ N hW e
    let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    let _ : HasExt.{0} (ModuleCat.{0} S) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} S)
    let _ : Module S (LocMod (z : T) K) := locModule z f hfu hore hker K
    let _ : Module S (LocMod (z : T) N) := locModule z f hfu hore hker N
    rcases Module.Finite.exists_fin' T K with ⟨n, p, hp⟩
    let P := Fin n → T
    let L : Submodule T P := LinearMap.ker p
    have : IsNoetherian T P := inferInstance
    have : IsNoetherian T L := inferInstance
    have : Module.Finite T L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    let _ : Module S (LocMod (z : T) P) := locModule z f hfu hore hker P
    let _ : Module S (LocMod (z : T) L) := locModule z f hfu hore hker L
    let iLoc : LocMod (z : T) L →ₗ[S] LocMod (z : T) P :=
      locMap z f hfu hore hker L.subtype
    let pLoc : LocMod (z : T) P →ₗ[S] LocMod (z : T) K :=
      locMap z f hfu hore hker p
    have hiLoc_inj : Function.Injective iLoc := by
      intro u₁ u₂ hu
      refine Quotient.inductionOn₂ u₁ u₂ (fun ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h => ?_) hu
      change locMk (z : T) k₁ l₁.1 = locMk (z : T) k₂ l₂.1 at h
      change locMk (z : T) k₁ l₁ = locMk (z : T) k₂ l₂
      rw [locMk_eq_iff] at h ⊢
      rcases h with ⟨a, b, hk, hv⟩
      exact ⟨a, b, hk, Subtype.ext hv⟩
    have hpLoc_surj : Function.Surjective pLoc := by
      intro q
      refine Quotient.inductionOn q fun ⟨j, y⟩ => ?_
      rcases hp y with ⟨v, rfl⟩
      exact ⟨locMk (z : T) j v, rfl⟩
    have hcompLoc : ModuleCat.ofHom iLoc ≫ ModuleCat.ofHom pLoc = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro u
      refine Quotient.inductionOn u fun ⟨j, l⟩ => ?_
      change pLoc (iLoc (locMk (z : T) j l)) = 0
      dsimp only [iLoc, pLoc]
      rw [locMap_mk, locMap_mk, Submodule.coe_subtype, l.2, locMk_zero]
      exact Quotient.sound ⟨0, j, by omega, by simp⟩
    have hexactLoc : Function.Exact iLoc pLoc := by
      intro u
      constructor
      · intro hu
        refine Quotient.inductionOn u (fun ⟨j, v⟩ h => ?_) hu
        change pLoc (locMk (z : T) j v) = 0 at h
        dsimp only [pLoc] at h
        rw [locMap_mk, locMk_zero] at h
        have h' : ∃ r : ℕ, (z : T) ^ r • p v = 0 := (locMk_eq_zero_iff (z : T)).mp h
        rcases h' with ⟨r, hr⟩
        have hl : (z : T) ^ r • v ∈ L := by
          show p ((z : T) ^ r • v) = 0
          rw [map_smul, hr]
        refine ⟨locMk (z : T) (j + r) ⟨(z : T) ^ r • v, hl⟩, ?_⟩
        apply Quotient.sound
        exact ⟨0, r, by omega, by simp⟩
      · rintro ⟨u', rfl⟩
        refine Quotient.inductionOn u' fun ⟨j, l⟩ => ?_
        change pLoc (iLoc (locMk (z : T) j l)) = 0
        dsimp only [iLoc, pLoc]
        rw [locMap_mk, locMap_mk, Submodule.coe_subtype, l.2, locMk_zero]
        exact Quotient.sound ⟨0, j, by omega, by simp⟩
    let CLoc : ShortComplex (ModuleCat.{0} S) :=
      ShortComplex.mk (ModuleCat.ofHom iLoc) (ModuleCat.ofHom pLoc) hcompLoc
    have hCLoc : CLoc.ShortExact :=
      ModuleCat.shortComplex_shortExact CLoc hexactLoc hiLoc_inj hpLoc_surj
    have hPLoc_proj : Projective CLoc.X₂ :=
      projective_loc_fin z f hfu hore hker n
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
    rcases Ext.contravariant_sequence_exact₃ hCT N e he_p (n₀ := m) (by omega) with ⟨e₁, he₁⟩
    cases m with
    | zero =>
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective CT.X₁ N).2 e₁
      let gLoc : CLoc.X₁ ⟶ ModuleCat.of S (LocMod (z : T) N) :=
        ModuleCat.ofHom (locMap z f hfu hore hker g.hom)
      have hLoc0 : hCLoc.extClass.comp (Ext.mk₀ gLoc) (by omega : 1 + 0 = 1) = 0 := hW _
      rcases Ext.contravariant_sequence_exact₁ hCLoc (ModuleCat.of S (LocMod (z : T) N))
          (Ext.mk₀ gLoc) (by omega : 1 + 0 = 1) hLoc0 with ⟨uLoc₀, huLoc₀⟩
      obtain ⟨uLoc, rfl⟩ := (Ext.mk₀_bijective CLoc.X₂ (ModuleCat.of S (LocMod (z : T) N))).2 uLoc₀
      rw [Ext.mk₀_comp_mk₀] at huLoc₀
      have huLoc_eq : CLoc.f ≫ uLoc = gLoc :=
        (Ext.mk₀_bijective CLoc.X₁ (ModuleCat.of S (LocMod (z : T) N))).1 huLoc₀
      have hrep : ∀ j : Fin n, ∃ q : ℕ × N,
          uLoc.hom (locMk (z : T) 0 (Pi.single j (1 : T))) = locMk (z : T) q.1 q.2 :=
        fun j => by
          rcases Quotient.exists_rep (uLoc.hom (locMk (z : T) 0 (Pi.single j (1 : T)))) with ⟨q, hq⟩
          exact ⟨q, hq.symm⟩
      choose qj hqj using hrep
      let kj : Fin n → ℕ := fun j => (qj j).1
      let yj : Fin n → N := fun j => (qj j).2
      let K₁ : ℕ := Finset.univ.sup kj
      let v : P →ₗ[T] N :=
        { toFun := fun x => ∑ j : Fin n, (x j * (z : T) ^ (K₁ - kj j)) • yj j
          map_add' := fun x₁ x₂ => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            change ((x₁ j + x₂ j) * (z : T) ^ (K₁ - kj j)) • yj j =
              (x₁ j * (z : T) ^ (K₁ - kj j)) • yj j + (x₂ j * (z : T) ^ (K₁ - kj j)) • yj j
            rw [add_mul, add_smul]
          map_smul' := fun r x => by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            change ((r * x j) * (z : T) ^ (K₁ - kj j)) • yj j =
              r • ((x j * (z : T) ^ (K₁ - kj j)) • yj j)
            rw [mul_assoc, mul_smul] }
      have hv_loc : ∀ x : P,
          locMk (z : T) 0 (v x) = f ((z : T) ^ K₁) • uLoc.hom (locMk (z : T) 0 x) := by
        intro x
        have hx_sum : x = ∑ j : Fin n, x j • Pi.single j (1 : T) := by
          funext i
          simp [Finset.sum_apply, Pi.single_apply]
        have hloc_x : locMk (z : T) 0 x =
            ∑ j : Fin n, f (x j) • locMk (z : T) 0 (Pi.single j (1 : T)) := by
          conv_lhs => rw [hx_sum]
          rw [← locEtaAddHom_apply (z : T) P, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [locEtaAddHom_apply (z : T) P]
          exact (locModule_f_smul_mk z f hfu hore hker (x j) 0 (Pi.single j (1 : T) : P)).symm
        rw [hloc_x, map_sum, Finset.smul_sum]
        have hv_apply : v x = ∑ j : Fin n, (x j * (z : T) ^ (K₁ - kj j)) • yj j := rfl
        rw [hv_apply, ← locEtaAddHom_apply (z : T) N, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [locEtaAddHom_apply (z : T) N, map_smul, hqj j, smul_smul, ← map_mul,
          locModule_f_smul_mk z f hfu hore hker ((z : T) ^ K₁ * x j) (kj j) (yj j)]
        have hle : kj j ≤ K₁ := Finset.le_sup (f := kj) (Finset.mem_univ j)
        apply Quotient.sound
        refine ⟨kj j, 0, by omega, ?_⟩
        rw [pow_zero, one_smul, smul_smul, ← mul_assoc, center_pow_mul_comm z (kj j) (x j),
          mul_assoc, ← pow_add, Nat.add_sub_of_le hle, center_pow_mul_comm z K₁ (x j)]
      have hl_loc : ∀ l : L,
          locMk (z : T) 0 (v l.1 - (z : T) ^ K₁ • g.hom l) = locMk (z : T) 0 (0 : N) := by
        intro l
        have h1 : locMk (z : T) 0 (v l.1) = locMk (z : T) 0 ((z : T) ^ K₁ • g.hom l) := by
          rw [hv_loc l.1]
          have h2 : uLoc.hom (iLoc (locMk (z : T) 0 l)) = gLoc.hom (locMk (z : T) 0 l) :=
            DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp huLoc_eq) (locMk (z : T) 0 l)
          have h3 : iLoc (locMk (z : T) 0 l) = locMk (z : T) 0 l.1 := rfl
          have h4 : gLoc.hom (locMk (z : T) 0 l) = locMk (z : T) 0 (g.hom l) := rfl
          rw [h3, h4] at h2
          rw [h2, locModule_f_smul_mk z f hfu hore hker ((z : T) ^ K₁) 0 (g.hom l)]
        rw [← locEtaAddHom_apply (z : T) N, ← locMk_zero, map_sub, sub_eq_zero,
          locEtaAddHom_apply (z : T) N, locEtaAddHom_apply (z : T) N]
        exact h1
      have hl_tors : ∀ l : L, ∃ r : ℕ, (z : T) ^ r • (v l.1 - (z : T) ^ K₁ • g.hom l) = 0 :=
        fun l => (locMk_eq_zero_iff (z : T)).mp (hl_loc l)
      choose rl hrl using hl_tors
      rcases (Module.Finite.fg_top (R := T) (M := L)) with ⟨s, hs⟩
      let K₂ : ℕ := s.sup rl
      let diffMap : L →ₗ[T] N :=
        { toFun := fun l => (z : T) ^ K₂ • (v l.1 - (z : T) ^ K₁ • g.hom l)
          map_add' := fun l₁ l₂ => by
            show (z : T) ^ K₂ • (v (l₁.1 + l₂.1) - (z : T) ^ K₁ • g.hom (l₁ + l₂)) = _
            rw [map_add, map_add, smul_add, add_sub_add_comm, smul_add]
          map_smul' := fun t l => by
            show (z : T) ^ K₂ • (v (t • l.1) - (z : T) ^ K₁ • g.hom (t • l)) =
              t • ((z : T) ^ K₂ • (v l.1 - (z : T) ^ K₁ • g.hom l))
            rw [map_smul, map_smul, smul_smul, center_pow_mul_comm z K₁ t, mul_smul, ← smul_sub,
              smul_smul, center_pow_mul_comm z K₂ t, mul_smul] }
      have hdiff_zero : ∀ l : L, diffMap l = 0 := by
        have htop : (⊤ : Submodule T L) ≤ LinearMap.ker diffMap := by
          rw [← hs, Submodule.span_le]
          intro a ha
          change (z : T) ^ K₂ • (v a.1 - (z : T) ^ K₁ • g.hom a) = 0
          have hle : rl a ≤ K₂ := Finset.le_sup (f := rl) ha
          rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hrl a, smul_zero]
        intro l
        exact htop trivial
      let w : CT.X₂ ⟶ N := ModuleCat.ofHom v ≫ centerSmul (z ^ K₂) N
      have hgw : CT.f ≫ w = g ≫ centerSmul (z ^ (K₂ + K₁)) N := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro l
        change (z : T) ^ K₂ • v l.1 = ((z ^ (K₂ + K₁) : Subring.center T) : T) • g.hom l
        have h0 : (z : T) ^ K₂ • (v l.1 - (z : T) ^ K₁ • g.hom l) = 0 := hdiff_zero l
        rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at h0
        simpa [SubmonoidClass.coe_pow] using h0
      refine ⟨K₂ + K₁, ?_⟩
      unfold centerAct
      rw [← he₁, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← hgw, ← Ext.mk₀_comp_mk₀]
      exact hCT.extClass_comp_assoc (Ext.mk₀ w)
    | succ m' =>
      have : HasProjectiveDimensionLT CLoc.X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp hPLoc_proj
      have hLLoc : ∀ y : Ext.{0} CLoc.X₁ (ModuleCat.of S (LocMod (z : T) N)) (m' + 1), y = 0 := by
        intro y
        have hy0 : hCLoc.extClass.comp y (by omega : 1 + (m' + 1) = m' + 2) = 0 := hW _
        rcases Ext.contravariant_sequence_exact₁ hCLoc _ y
            (by omega : 1 + (m' + 1) = m' + 2) hy0 with ⟨u, hu⟩
        have hu0 : u = 0 := Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT u 1 (by omega)
        rw [← hu, hu0, Ext.comp_zero]
      rcases ih (by omega) L N hLLoc e₁ with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      unfold centerAct at hr ⊢
      rw [← he₁, Ext.comp_assoc_of_third_deg_zero, hr, Ext.comp_zero]

lemma cyclic_pd_lt_top [IsNoetherianRing T]
    (m : ℕ) (z a : Fin m → Subring.center T)
    (hsum : ∑ i : Fin m, a i * z i = 1)
    (hloc : ∀ i : Fin m, ∃ (S : Type) (_ : Ring S) (f : T →+* S),
      IsUnit (f (z i : T)) ∧
      (∀ s : S, ∃ (k : ℕ) (t : T), (f (z i : T)) ^ k * s = f t) ∧
      (∀ t : T, f t = 0 → ∃ k : ℕ, (z i : T) ^ k * t = 0) ∧
      leftGlobalDim S < ⊤)
    (J : Ideal T) :
    projDim T (ModuleCat.of T (T ⧸ J)) < ⊤ := by
  have hloc' : ∀ i : Fin m, ∃ (S : Type) (_ : Ring S) (f : T →+* S) (di : ℕ),
      IsUnit (f (z i : T)) ∧
      (∀ s : S, ∃ (k : ℕ) (t : T), (f (z i : T)) ^ k * s = f t) ∧
      (∀ t : T, f t = 0 → ∃ k : ℕ, (z i : T) ^ k * t = 0) ∧
      leftGlobalDim S ≤ (di : ℕ∞) := fun i => by
    rcases hloc i with ⟨S, hS, f, hfu, hore, hker, hgd⟩
    rcases WithTop.ne_top_iff_exists.mp hgd.ne with ⟨di, hdi⟩
    exact ⟨S, hS, f, di, hfu, hore, hker, le_of_eq hdi.symm⟩
  choose S hS f di hfu hore hker hgd using hloc'
  let d : ℕ := Finset.univ.sup di
  have hfg : Module.Finite T (T ⧸ J) :=
    Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
  have hQ : HasProjectiveDimensionLE (ModuleCat.of T (T ⧸ J)) d := by
    let _ : HasExt.{0} (ModuleCat.{0} T) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} T)
    refine HasProjectiveDimensionLT.mk fun k hk N e => ?_
    refine eq_zero_of_exists_pow_centerAct_eq_zero e m z a hsum fun i => ?_
    let _ : Ring (S i) := hS i
    let _ : HasExt.{0} (ModuleCat.{0} (S i)) :=
      hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (S i))
    have hdi_le : di i ≤ d := Finset.le_sup (f := di) (Finset.mem_univ i)
    have hgd_d : leftGlobalDim (S i) ≤ (d : ℕ∞) :=
      (hgd i).trans (Nat.cast_le.mpr hdi_le)
    have hpd : HasProjectiveDimensionLE
        (@ModuleCat.of (S i) _ (LocMod (z i : T) (T ⧸ J)) _
          (locModule (z i) (f i) (hfu i) (hore i) (hker i) (T ⧸ J))) d :=
      hasProjectiveDimensionLE_of_leftGlobalDim_le (S i) d hgd_d _
    have hW : ∀ y : Ext.{0}
        (@ModuleCat.of (S i) _ (LocMod (z i : T) (T ⧸ J)) _
          (locModule (z i) (f i) (hfu i) (hore i) (hker i) (T ⧸ J)))
        (@ModuleCat.of (S i) _ (LocMod (z i : T) N) _
          (locModule (z i) (f i) (hfu i) (hore i) (hker i) N)) k, y = 0 :=
      fun y => Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT y (d + 1) hk
    exact exists_pow_centerAct_eq_zero (z i) (f i) (hfu i) (hore i) (hker i)
      k (by omega) (T ⧸ J) N hW e
  have hle : projDim T (ModuleCat.of T (T ⧸ J)) ≤ (d : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T _ d).mp hQ
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top d)

end CentralPatch

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro R _ _ _ hzar J
  rcases hzar with ⟨m, z, a, _, hsum, hloc⟩
  exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3.cyclic_pd_lt_top
    m z a hsum hloc J
