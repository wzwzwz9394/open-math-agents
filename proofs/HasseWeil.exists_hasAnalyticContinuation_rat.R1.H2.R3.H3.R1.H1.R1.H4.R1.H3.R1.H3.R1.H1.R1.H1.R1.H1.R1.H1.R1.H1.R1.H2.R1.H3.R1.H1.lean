import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Arithmetic transport of holomorphic invariant functions

The interpolation denominator on the level curve works for all powers of a
function. This forces the resulting conjugate quotient to have no interior
poles. At infinity the quotient of convergent expansions has the prescribed
formal series. Only coefficients in finite polynomial identities are
transported by field automorphisms.
-/

noncomputable section
namespace A1Fractions

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set
open scoped MatrixGroups Manifold PowerSeries

variable {m : ℕ}


def Invariant (m : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : Gamma0 m, ∀ z : ℍ, f (g.val • z) = f z


private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'


section Algebraic

open ModularForm
open scoped ModularForm

/-- The two functions used as affine coordinates. -/
def J (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

private lemma bpow {F : ℍ → ℂ} (hF : BoundedAtFilter atImInfty F) (n : ℕ) :
    BoundedAtFilter atImInfty (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const_boundedAtFilter _ (1 : ℂ)
  | succ n ih =>
    rw [pow_succ]
    exact BoundedAtFilter.mul ih hF

private lemma delta_bdd (n : ℕ) : BoundedAtFilter atImInfty (discriminant ^ n) :=
  bpow discriminant_isZeroAtImInfty.isBoundedAtImInfty n

/-- A ring of functions on the half-plane whose growth at infinity can be
cleared by multiplying by a power of the discriminant. -/
private def growth : Subring (ℍ → ℂ) where
  carrier := {F | MDiff F ∧ ∃ n : ℕ, BoundedAtFilter atImInfty (F * discriminant ^ n)}
  zero_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (0 : ℂ)
    · rw [zero_mul]
      exact const_boundedAtFilter _ (0 : ℂ)
  one_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (1 : ℂ)
    · rw [one_mul]
      exact delta_bdd 0
  add_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).add
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [show (F + G) * discriminant ^ (n+p) =
          F * discriminant ^ n * discriminant ^ p +
          G * discriminant ^ p * discriminant ^ n by rw [pow_add]; ring]
      exact BoundedAtFilter.add (BoundedAtFilter.mul hn (delta_bdd _))
        (BoundedAtFilter.mul hp (delta_bdd _))
  neg_mem' := by
    rintro F ⟨hf, n, hn⟩
    refine ⟨?_, n, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).neg
    · rw [neg_mul]
      exact BoundedAtFilter.neg hn
  mul_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [pow_add, mul_mul_mul_comm]
      exact BoundedAtFilter.mul hn hp

private def removeConstant {k : ℤ} (F E : ModularForm 𝒮ℒ k)
    (hE : (qExpansion 1 E).coeff 0 = 1) : CuspForm 𝒮ℒ k :=
  ModularForm.toCuspForm (F - (qExpansion 1 F).coeff 0 • E)
    ((ModularForm.isCuspForm_iff_coeffZero_eq_zero (F - (qExpansion 1 F).coeff 0 • E)).mp
      (ModularForm.sub_smul_isCuspForm F E hE))

set_option maxHeartbeats 1200000 in
private lemma divide_level_one {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) (n : ℕ)
    (F : ModularForm 𝒮ℒ ((n : ℤ) * 12)) :
    (fun z => F z / discriminant z ^ n) ∈ B := by
  induction n with
  | zero =>
    let G : ModularForm 𝒮ℒ 0 := ModularForm.mcast (by norm_num) F
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const G
    have he : (fun z => F z / discriminant z ^ 0) = algebraMap ℂ (ℍ → ℂ) c := by
      funext z
      rw [pow_zero, div_one]
      exact congrFun hc z
    rw [he]
    exact B.algebraMap_mem c
  | succ n ih =>
    let E : ModularForm 𝒮ℒ (((n + 1 : ℕ) : ℤ) * 12) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (n + 1)))
    have he (z : ℍ) : E z = E₄ z ^ (3 * (n + 1)) := by
      change (E₄.pow (3 * (n + 1))) z = _
      rw [ModularForm.coe_pow, Pi.pow_apply]
    have hE : (qExpansion 1 E).coeff 0 = 1 := by
      have h₄ : (qExpansion 1 E₄).coeff 0 = 1 :=
        EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
      change (qExpansion 1 (E₄.pow (3 * (n + 1)))).coeff 0 = 1
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, h₄, one_pow]
    let c := (qExpansion 1 F).coeff 0
    let G : ModularForm 𝒮ℒ ((n : ℤ) * 12) := ModularForm.mcast (by push_cast; ring)
      (CuspForm.discriminantEquiv (removeConstant F E hE))
    have hg (z : ℍ) : G z = (F z - c * E z) / discriminant z := rfl
    have eq : (fun z => F z / discriminant z ^ (n+1)) =
        (fun z => G z / discriminant z ^ n) +
          algebraMap ℂ (ℍ → ℂ) c * J ^ (n+1) := by
      funext z
      change F z / discriminant z ^ (n+1) =
        G z / discriminant z ^ n + c * J z ^ (n+1)
      rw [hg, he, J, div_pow, ← pow_mul, pow_succ (discriminant z)]
      have hd := discriminant_ne_zero z
      field_simp
      <;> ring
    rw [eq]
    exact B.add_mem (ih G) (B.mul_mem (B.algebraMap_mem c) (B.pow_mem hJ _))

open OnePoint in
private lemma full_mem {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) {F : ℍ → ℂ}
    (hF : F ∈ growth) (hi : ∀ (A : SL(2, ℤ)) z, F (A • z) = F z) : F ∈ B := by
  obtain ⟨hf,n,hn⟩ := hF
  let G := F * discriminant ^ n
  have hs (A : SL(2, ℤ)) : G ∣[(n : ℤ) * 12] A = G := by
    funext z
    rw [SL_slash_apply]
    change F (A • z) * discriminant (A • z) ^ n * denom A z ^ (-((n : ℤ) * 12)) =
      F z * discriminant z ^ n
    rw [hi, delta_move, mul_pow, _root_.zpow_neg, mul_comm (n : ℤ), _root_.zpow_mul, zpow_natCast]
    have h := denom_ne_zero A z
    field_simp
    <;> ring
  let H : ModularForm 𝒮ℒ ((n : ℤ) * 12) :=
    { toFun := G
      slash_action_eq' := by
        rintro _ ⟨A,rfl⟩
        exact hs A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
          ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro A _
        rw [hs]
        exact hn }
  have he : F = fun z => H z / discriminant z ^ n := by
    funext z
    exact (mul_div_cancel_right₀ (F z) (pow_ne_zero n (discriminant_ne_zero z))).symm
  rw [he]
  exact divide_level_one hJ n H

section Generator
variable (m) [NeZero m]

private def dilate (z : ℍ) : ℍ :=
  ⟨m * (z : ℂ), by
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    simpa using mul_pos hm z.im_pos⟩

private lemma dilate_im (z : ℍ) : (dilate m z).im = (m : ℝ) * z.im := by
  change ((m : ℂ) * (z : ℂ)).im = (m : ℝ) * (z : ℂ).im
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]

/-- A rational q-expansion which, together with J, separates the function field
of Γ₀(m). The denominator is nonzero throughout the half-plane. -/
def W (z : ℍ) : ℂ := E₄ (dilate m z) ^ 3 / discriminant z

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

private lemma e_holo : MDiff (fun z => E₄ (dilate m z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hu : MapsTo (fun z : ℂ => (m : ℂ) * z) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    change 0 < z.im at hz
    change 0 < ((m : ℂ) * z).im
    simpa using mul_pos (show 0 < (m : ℝ) by exact_mod_cast NeZero.pos m) hz
  have hf : MDiff (E₄ : ℍ → ℂ) := E₄.holo'
  refine ((UpperHalfPlane.mdifferentiable_iff.mp hf).comp (by fun_prop) hu).congr ?_
  intro z hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hu hz)] <;> rfl

private lemma W_holo : MDiff (W m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (e_holo m)).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma entry_denom (A : SL(2, ℤ)) (z : ℍ) :
    denom A z = (A 1 0 : ℂ) * z + A 1 1 := by simp [denom]

private lemma entry_smul (A : SL(2, ℤ)) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = ((A 0 0 : ℂ) * z + A 0 1) / denom A z := by
  rw [coe_specialLinearGroup_apply]
  simp [entry_denom]

private lemma W_invariant : Invariant m (W m) := by
  rintro ⟨A,hA⟩ z
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hA)
  have hd := A.property
  rw [Matrix.det_fin_two, hc] at hd
  let B : SL(2, ℤ) := ⟨!![A 0 0, (m : ℤ) * A 0 1; c, A 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hd⟩
  have hb : denom B (dilate m z) = denom A z := by
    rw [entry_denom, entry_denom, hc]
    change (c : ℂ) * ((m : ℂ) * z) + (A 1 1 : ℂ) = _
    push_cast
    ring
  have he : B • dilate m z = dilate m (A • z) := by
    rw [UpperHalfPlane.ext_iff, entry_smul, hb]
    change ((A 0 0 : ℂ) * ((m : ℂ) * z) + (((m : ℤ) * A 0 1 : ℤ) : ℂ)) / denom A z =
      (m : ℂ) * ((A • z : ℍ) : ℂ)
    rw [entry_smul]
    push_cast
    ring
  change W m (A • z) = W m z
  rw [W, W, ← he, e_move, hb, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl, mul_div_mul_left _ _
      (pow_ne_zero _ (denom_ne_zero _ _))]

-- A Bézout reduction of the first column of diag(m,1) A.  Only the
-- lower row of the reducing matrix is required.
private lemma reduce_column (A : SL(2, ℤ)) :
    ∃ (B : SL(2, ℤ)) (t : ℤ), 0 < t ∧ (t = 1 → A ∈ Gamma0 m) ∧
      B 1 0 * (m : ℤ) * A 0 0 + B 1 1 * A 1 0 = 0 ∧
      B 1 0 * (m : ℤ) * A 0 1 + B 1 1 * A 1 1 = t := by
  let x := (m : ℤ) * A 0 0
  let y := A 1 0
  let r : ℤ := Int.gcd x y
  obtain ⟨u,hu⟩ : r ∣ x := Int.gcd_dvd_left _ _
  obtain ⟨v,hv⟩ : r ∣ y := Int.gcd_dvd_right _ _
  let t := u * A 1 1 - v * (m : ℤ) * A 0 1
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have ht : r * t = (m : ℤ) := by
    change (m : ℤ) * A 0 0 = r * u at hu
    change A 1 0 = r * v at hv
    unfold t
    linear_combination (m : ℤ) * hd - A 1 1 * hu + (m : ℤ) * A 0 1 * hv
  have hm : 0 < (m : ℤ) := by exact_mod_cast NeZero.pos m
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hp : 0 < r * t := by rw [ht]; exact hm
  have hr' : r ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact lt_irrefl _ hp
  have ht' : 0 < t := by
    by_contra! h
    exact (mul_nonpos_of_nonneg_of_nonpos hr h).not_gt hp
  let a := Int.gcdA x y
  let b := Int.gcdB x y
  have he : a * u + b * v = 1 := by
    have h : r = x * a + y * b := Int.gcd_eq_gcd_ab x y
    rw [hu, hv] at h
    apply mul_left_cancel₀ hr'
    linear_combination -h
  let B : SL(2, ℤ) := ⟨!![a,b; -v,u], by
    rw [Matrix.det_fin_two_of]
    linear_combination he⟩
  refine ⟨B,t,ht',?_,?_,?_⟩
  · intro h
    rw [h, mul_one] at ht
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨v, ?_⟩
    rw [← ht]
    exact hv
  · change -v * (m : ℤ) * A 0 0 + u * A 1 0 = 0
    change (m : ℤ) * A 0 0 = r * u at hu
    change A 1 0 = r * v at hv
    linear_combination -v * hu + u * hv
  · change -v * (m : ℤ) * A 0 1 + u * A 1 1 = t
    unfold t
    ring

private lemma triangular (A : SL(2, ℤ)) :
    ∃ (B : SL(2, ℤ)) (t : ℤ), 0 < t ∧ (t = 1 → A ∈ Gamma0 m) ∧
      ∀ z : ℍ, denom B (dilate m (A • z)) * denom A z = (t : ℂ) := by
  obtain ⟨B,t,ht,hc,h1,h2⟩ := reduce_column m A
  refine ⟨B,t,ht,hc,fun z => ?_⟩
  have h1' : (B 1 0 : ℂ) * m * A 0 0 + B 1 1 * A 1 0 = 0 := by exact_mod_cast h1
  have h2' : (B 1 0 : ℂ) * m * A 0 1 + B 1 1 * A 1 1 = t := by exact_mod_cast h2
  rw [entry_denom B]
  change ((B 1 0 : ℂ) * ((m : ℂ) * ((A • z : ℍ) : ℂ)) + B 1 1) * denom A z = _
  rw [entry_smul, add_mul, mul_assoc (B 1 0 : ℂ), mul_assoc (m : ℂ),
    div_mul_cancel₀ _ (denom_ne_zero _ _), entry_denom]
  linear_combination (z : ℂ) * h1' + h2'

private lemma e_limit : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have ha := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hq : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  have he : cuspFunction 1 E₄ 0 = 1 := by
    rw [cuspFunction_apply_zero one_pos ha hp, ← qExpansion_coeff_zero one_pos ha hp, hq]
  rw [← he]
  exact (ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun z => eq_cuspFunction z one_ne_zero hp)

private lemma W_limit (A : SL(2, ℤ)) :
    ∃ t : ℤ, 0 < t ∧ (t = 1 → A ∈ Gamma0 m) ∧
      Tendsto (fun z : ℍ => W m (A • z) * discriminant z) atImInfty
        (𝓝 (1 / (t : ℂ) ^ 12)) := by
  obtain ⟨B,t,ht,hc,he⟩ := triangular m A
  refine ⟨t,ht,hc,?_⟩
  let v := fun z : ℍ => B • dilate m (A • z)
  have hv (z : ℍ) : (v z).im = (m / (t : ℝ) ^ 2) * z.im := by
    have hprod : Complex.normSq (denom B (dilate m (A • z))) * Complex.normSq (denom A z) =
        (t : ℝ) ^ 2 := by
      rw [← map_mul, he, Complex.normSq_intCast, sq]
    unfold v
    rw [ModularGroup.im_smul_eq_div_normSq, dilate_im,
      ModularGroup.im_smul_eq_div_normSq, ← hprod]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hv' : Tendsto v atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simp only [Function.comp_def, hv]
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    exact tendsto_comap.const_mul_atTop (div_pos hm (pow_pos htR 2))
  have h0 := ((e_limit.comp hv').pow 3).div_const ((t : ℂ) ^ 12)
  rw [one_pow] at h0
  refine h0.congr (fun z => ?_)
  change E₄ (B • dilate m (A • z)) ^ 3 / (t : ℂ) ^ 12 =
    W m (A • z) * discriminant z
  rw [W, e_move, delta_move, ← he z, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl, mul_pow]
  have hn := denom_ne_zero B (dilate m (A • z))
  have hn' := denom_ne_zero A z
  have hd := discriminant_ne_zero z
  field_simp
  <;> ring

private lemma W_growth (A : SL(2, ℤ)) : (fun z => W m (A • z)) ∈ growth := by
  obtain ⟨t, _, _, ht⟩ := W_limit m A
  refine ⟨(W_holo m).comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ))
    (by simp)), 1, ?_⟩
  rw [pow_one]
  exact ht.isBigO_one ℝ

/-- The stabiliser of the second coordinate is precisely Γ₀(m). -/
theorem W_stabilizer (A : SL(2, ℤ)) :
    (∀ z : ℍ, W m (A • z) = W m z) ↔ A ∈ Gamma0 m := by
  refine ⟨fun h => ?_, fun h => W_invariant m ⟨A,h⟩⟩
  obtain ⟨t, ht, hc, hlim⟩ := W_limit m A
  have hscale : Tendsto (dilate m) atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simp only [Function.comp_def, dilate_im]
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    exact tendsto_comap.const_mul_atTop hm
  have h1 : Tendsto (fun z : ℍ => W m (A • z) * discriminant z) atImInfty (𝓝 1) := by
    have hh := (e_limit.comp hscale).pow 3
    rw [one_pow] at hh
    refine hh.congr (fun z => ?_)
    rw [h, W, div_mul_cancel₀ _ (discriminant_ne_zero z)] <;> rfl
  have hq := tendsto_nhds_unique hlim h1
  have htC : (t : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ht.ne'
  rw [div_eq_iff (pow_ne_zero 12 htC), one_mul] at hq
  have he : t ^ 12 = 1 := by exact_mod_cast hq.symm
  apply hc
  by_contra hne
  exact (one_lt_pow₀ (by omega : 1 < t) (by decide : (12 : ℕ) ≠ 0)).ne' he

end Generator

section Interpolation

open scoped Classical

private abbrev Cosets (m : ℕ) := SL(2, ℤ) ⧸ Gamma0 m

private def rotate (A : SL(2, ℤ)) : (ℍ → ℂ) →+* (ℍ → ℂ) where
  toFun F z := F (A • z)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def branch (m : ℕ) (F : ℍ → ℂ) (i : Cosets m) : ℍ → ℂ :=
  rotate i.out⁻¹ F

private lemma branch_mk {F : ℍ → ℂ} (hF : Invariant m F) (A : SL(2, ℤ)) :
    branch m F (QuotientGroup.mk A) = rotate A⁻¹ F := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 m) A
  unfold branch
  rw [hg, _root_.mul_inv_rev]
  funext z
  change F ((g.val⁻¹ * A⁻¹) • z) = F (A⁻¹ • z)
  rw [mul_smul]
  exact hF g⁻¹ _

private lemma branch_eq {F : ℍ → ℂ} (hF : Invariant m F) :
    branch m F (QuotientGroup.mk 1) = F := by
  rw [branch_mk hF, inv_one]
  funext z
  change F ((1 : SL(2, ℤ)) • z) = F z
  rw [one_smul]

private lemma rotate_branch {F : ℍ → ℂ} (hF : Invariant m F)
    (A : SL(2, ℤ)) (i : Cosets m) :
    rotate A (branch m F i) = branch m F (A⁻¹ • i) := by
  induction i using QuotientGroup.induction_on with
  | _ B =>
    change rotate A (branch m F (QuotientGroup.mk B)) =
      branch m F (QuotientGroup.mk (A⁻¹ * B))
    rw [branch_mk hF, branch_mk hF, _root_.mul_inv_rev, inv_inv]
    funext z
    change F (B⁻¹ • A • z) = F ((B⁻¹ * A) • z)
    rw [mul_smul]

variable (m) [NeZero m]

def coordinateRing : Subalgebra ℂ (ℍ → ℂ) :=
  Algebra.adjoin ℂ ({J, W m} : Set (ℍ → ℂ))

section
variable [Fintype (Cosets m)]

-- Use the unnormalised Lagrange numerator as a polynomial over the ring of
-- functions. Permuting the cosets fixes each coefficient.
private def interpolate (F : ℍ → ℂ) : Polynomial (ℍ → ℂ) :=
  ∑ i : Cosets m, Polynomial.C (branch m F i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (-branch m (W m) j))

private lemma interpolate_invariant {F : ℍ → ℂ} (hF : Invariant m F) (A : SL(2, ℤ)) :
    (interpolate m F).map (rotate A) = interpolate m F := by
  let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
  unfold interpolate
  rw [Polynomial.map_sum]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, rotate_branch hF, Polynomial.map_prod]
  apply congrArg (fun p => Polynomial.C (branch m F (e i)) * p)
  apply Finset.prod_equiv e
  · intro j
    simp [e.injective.eq_iff]
  · intro j _
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_neg,
      rotate_branch (W_invariant m)]
    rfl

private lemma interpolate_growth {F : ℍ → ℂ}
    (hF : ∀ i : Cosets m, branch m F i ∈ growth) (n : ℕ) :
    (interpolate m F).coeff n ∈ growth := by
  let L := Polynomial.lifts growth.subtype
  have hp : interpolate m F ∈ L := by
    unfold interpolate
    apply L.sum_mem
    intro i _
    apply L.mul_mem
    · exact Polynomial.C_mem_lifts growth.subtype ⟨_,hF i⟩
    · apply L.prod_mem
      intro j _
      exact L.add_mem (Polynomial.X_mem_lifts growth.subtype)
        (Polynomial.C_mem_lifts growth.subtype ⟨_, growth.neg_mem (W_growth m j.out⁻¹)⟩)
  obtain ⟨c,hc⟩ := (Polynomial.lifts_iff_coeff_lifts (f := growth.subtype) _).mp hp n
  rw [← hc]
  exact c.property

private lemma interpolate_mem {F : ℍ → ℂ} (hi : Invariant m F)
    (hF : ∀ i : Cosets m, branch m F i ∈ growth) :
    (interpolate m F).eval (W m) ∈ coordinateRing m := by
  have hj : J ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  have hw : W m ∈ coordinateRing m := Algebra.subset_adjoin (by simp)
  rw [Polynomial.eval_eq_sum_range]
  apply (coordinateRing m).sum_mem
  intro n _
  refine (coordinateRing m).mul_mem (full_mem hj (interpolate_growth m hF n) ?_)
    ((coordinateRing m).pow_mem hw _)
  intro A z
  have he := congrArg (fun p : Polynomial (ℍ → ℂ) => p.coeff n)
    (interpolate_invariant m hi A)
  change ((interpolate m F).map (rotate A)).coeff n = _ at he
  rw [Polynomial.coeff_map] at he
  exact congrFun he z

private def commonFactor : ℍ → ℂ :=
  ∏ j ∈ Finset.univ.erase (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m),
    (W m + -branch m (W m) j)

private lemma interpolate_eval {F : ℍ → ℂ} (hi : Invariant m F) :
    (interpolate m F).eval (W m) = F * commonFactor m := by
  let o : Cosets m := QuotientGroup.mk 1
  unfold interpolate
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
  · simp only [o, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, branch_eq hi, commonFactor]
  · intro i _ hio
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hio, Finset.mem_univ _⟩)
    simp only [o, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      branch_eq (W_invariant m), add_neg_cancel]

private lemma commonFactor_ne : commonFactor m ≠ 0 := by
  let o : Cosets m := QuotientGroup.mk 1
  have hh (j : Cosets m) (_ : j ∈ Finset.univ.erase o) : MDiff (W m + -branch m (W m) j) :=
    (growth.add_mem (show W m ∈ growth by
      have h := W_growth m 1
      simpa only [one_smul] using h) (growth.neg_mem (W_growth m j.out⁻¹))).1
  intro hz
  obtain ⟨j,hj,he⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (s := Finset.univ.erase o) (f := fun j => W m + -branch m (W m) j) hh).mp hz
  have heq : W m = branch m (W m) j := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  have hmem := (W_stabilizer m j.out⁻¹).mp (fun z => congrFun heq.symm z)
  apply (Finset.mem_erase.mp hj).1
  calc
    j = QuotientGroup.mk j.out := (QuotientGroup.out_eq' j).symm
    _ = QuotientGroup.mk 1 := QuotientGroup.eq.mpr (by rw [mul_one]; exact hmem)

end


private lemma common_denominator :
    ∃ D ∈ coordinateRing m, D ≠ 0 ∧ MDiff D ∧
      ∀ F : ℍ → ℂ, Invariant m F →
      (∀ A : SL(2, ℤ), (fun z => F (A • z)) ∈ growth) → F * D ∈ coordinateRing m := by
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  refine ⟨commonFactor m, ?_, commonFactor_ne m, ?_, ?_⟩
  · have h1 : Invariant m 1 := fun _ _ => rfl
    have h := interpolate_mem m h1 (fun _ => growth.one_mem)
    rwa [interpolate_eval m h1, one_mul] at h
  · have hW : W m ∈ growth := by simpa only [one_smul] using W_growth m 1
    have hD : commonFactor m ∈ growth := by
      unfold commonFactor
      exact growth.prod_mem fun j _ =>
        growth.add_mem hW (growth.neg_mem (W_growth m j.out⁻¹))
    exact hD.1
  · intro F hi hF
    have h := interpolate_mem m hi (fun i => hF i.out⁻¹)
    rwa [interpolate_eval m hi] at h

end Interpolation

private lemma growth_of_exponential {F : ℍ → ℂ} (hh : MDiff F)
    (c : ℝ) (hg : ∀ z : ℍ, c < z.im → ‖F z‖ ≤ Real.exp (c * z.im)) :
    F ∈ growth := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  obtain ⟨e,he,heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => F z * Periodic.qParam 1 z ^ n) := by
    refine isBoundedAtImInfty_iff.mpr ⟨1, c+1, fun z hz => ?_⟩
    rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right (hg z (by linarith)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff, show c * z.im + (n : ℝ) *
      (-2 * Real.pi * z.im) = (c - n * (2 * Real.pi)) * z.im by ring]
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hn.le.trans (le_mul_of_one_le_right (by positivity) hπ))) z.im_pos.le
  refine ⟨hh,n,?_⟩
  have h : F * discriminant ^ n =
      (fun z => F z * Periodic.qParam 1 z ^ n) * e ^ n := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply, heq, mul_pow, mul_assoc]
  rw [h]
  exact BoundedAtFilter.mul hq (bpow (he.isBigO_one ℝ) n)

private lemma powers_grow {u : ℍ → ℂ} (l : ℕ)
    (hu : AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im})
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im))
    (A : SL(2, ℤ)) : (fun z => (u ^ l) (A • z)) ∈ growth := by
  have hh : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr hu.differentiableOn
  have hs : MDiff (fun z : ℍ => u (A • z)) :=
    hh.comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
  obtain ⟨c,_,hc⟩ := hg (mapGL ℚ A)
  rw [show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl, map_mapGL] at hc
  exact growth.pow_mem (growth_of_exponential hs c hc) l

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
    (ha : Sums t F a) (hb : Sums t G b) :
    Sums t (F * G) (a * b) := by
  let u := fun n => PowerSeries.coeff n F * t ^ n
  let v := fun n => PowerSeries.coeff n G * t ^ n
  change HasSum u a at ha
  change HasSum v b at hb
  have he : (fun n => PowerSeries.coeff n (F * G) * t ^ n) =
      (fun n : ℕ => ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, u s.1 * v s.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s hs
    dsimp only [u, v]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hs, pow_add, mul_mul_mul_comm]
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm, ha.tsum_eq, hb.tsum_eq] at h
  rwa [Sums, he]

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

private lemma sums_expand (q : ℕ) (hq : q ≠ 0) (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) :
    Sums t (PowerSeries.expand q hq F) a ↔ Sums (t^q) F a := by
  let H := fun n => PowerSeries.coeff n (PowerSeries.expand q hq F) * t ^ n
  have hi : Function.Injective (fun n : ℕ => q * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hz : ∀ n ∉ Set.range (fun m : ℕ => q * m), H n = 0 := by
    intro n hn
    have h : ¬ q ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    dsimp only [H]
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, zero_mul]
  have he : (H ∘ (fun n : ℕ => q * n)) = fun n => PowerSeries.coeff n F * (t ^ q) ^ n := by
    funext n
    simp only [Function.comp_apply, H, PowerSeries.coeff_expand_mul, pow_mul]
  change HasSum H a ↔ HasSum (fun n => PowerSeries.coeff n F * (t ^ q) ^ n) a
  rw [← hi.hasSum_iff hz, he]

def Expansion (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∀ᶠ z : ℍ in atImInfty, Sums (Periodic.qParam 1 z) F (f z)

section Expansions

variable {f g : ℍ → ℂ} {F G : ℂ⟦X⟧}

private lemma Expansion.mul (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f * g) (F * G) := by
  filter_upwards [hf,hg] with z h k using Sums.mul h k

private lemma Expansion.add (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f + g) (F + G) := by
  filter_upwards [hf,hg] with z h k
  unfold Sums at h k
  simpa only [Sums, map_add, add_mul, Pi.add_apply] using h.add k

private lemma Expansion.pow (hf : Expansion f F) (n : ℕ) :
    Expansion (f ^ n) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Eventually.of_forall fun _ => sums_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

private lemma expansion_const (c : ℂ) :
    Expansion (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ ℂ⟦X⟧ c) := by
  refine Eventually.of_forall fun z => ?_
  rw [PowerSeries.algebraMap_apply]
  change Sums _ (PowerSeries.C c) c
  have h := hasSum_single
    (f := fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c) * Periodic.qParam 1 z ^ n)
    0 (fun n hn => by simp [PowerSeries.coeff_C,hn])
  simpa [Sums] using h

-- Extract the constant term by dominated convergence. Discarding a
-- vanishing term and dividing by q lets us repeat at every order.
private lemma constant_limit (a : ℕ → ℂ) {g : ℍ → ℂ}
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) (g z)) :
    Tendsto g atImInfty (𝓝 (a 0)) := by
  obtain ⟨w,hw⟩ := h.exists
  let q := fun z : ℍ => Periodic.qParam 1 z
  have ht : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty zero_lt_one
  have ht' : ∀ᶠ z : ℍ in atImInfty, ‖q z‖ < ‖q w‖ := by
    have hw' : 0 < ‖q w‖ := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
    exact ht.norm.eventually (gt_mem_nhds (by simpa using hw'))
  have hl : Tendsto (fun z : ℍ => ∑' n, a n * q z ^ n) atImInfty
      (𝓝 (∑' n, a n * (0 : ℂ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun z n => a n * q z ^ n) (g := fun n => a n * (0 : ℂ) ^ n)
      hw.summable.norm (fun n => (ht.pow n).const_mul (a n)) ?_
    filter_upwards [ht'] with z hz n
    change ‖a n * q z ^ n‖ ≤ ‖a n * q w ^ n‖
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (norm_nonneg _)
  have hc : HasSum (fun n => a n * (0 : ℂ) ^ n) (a 0) := by
    simpa using hasSum_single (f := fun n => a n * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [zero_pow hn])
  rw [hc.tsum_eq] at hl
  exact hl.congr' (h.mono fun _ hs => hs.tsum_eq)

private lemma first_term (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    a 0 = 0 :=
  tendsto_nhds_unique (constant_limit a (g := fun _ => 0) h) tendsto_const_nhds

private lemma zero_series (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    ∀ i, a i = 0 := by
  have hs (i : ℕ) : ∀ᶠ z : ℍ in atImInfty,
      HasSum (fun n => a (n+i) * Periodic.qParam 1 z ^ n) 0 := by
    induction i with
    | zero => simpa only [Nat.add_zero] using h
    | succ i ih =>
      have h0 := first_term (fun n => a (n+i)) ih
      rw [zero_add] at h0
      filter_upwards [ih] with z hz
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, zero_add, h0, zero_mul,
        sub_zero] at hz
      have hq : Periodic.qParam 1 z ≠ 0 := Periodic.qParam_ne_zero _
      have he (n : ℕ) : n + 1 + i = n + i.succ := by omega
      simpa only [he, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hq, zero_mul]
        using hz.mul_right (Periodic.qParam 1 z)⁻¹
  intro i
  simpa only [zero_add] using first_term (fun n => a (n+i)) (hs i)

theorem Expansion.unique (hf : Expansion f F) (hg : Expansion f G) : F = G := by
  apply PowerSeries.ext
  have hz : ∀ n, PowerSeries.coeff n F - PowerSeries.coeff n G = 0 := by
    apply zero_series
    filter_upwards [hf,hg] with z h₁ h₂
    unfold Sums at h₁ h₂
    simpa only [sub_mul, sub_self] using h₁.sub h₂
  exact fun n => sub_eq_zero.mp (hz n)

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    HasSum (fun n => PowerSeries.coeff n F *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (f z)

private lemma expansion_iff : Expansion f F ↔ AtInfinity f F := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := (atImInfty_mem _).mp h
    refine ⟨max 0 B, le_max_left _ _, fun z hz => ?_⟩
    have h' : Sums (Periodic.qParam 1 z) F (f z) := hB z ((le_max_right 0 B).trans hz.le)
    simpa only [Sums, Periodic.qParam, Complex.ofReal_one, div_one] using h'
  · rintro ⟨B,_,hB⟩
    apply (atImInfty_mem _).mpr
    refine ⟨B+1, fun z hz => ?_⟩
    change Sums (Periodic.qParam 1 z) F (f z)
    simpa only [Sums, Periodic.qParam, Complex.ofReal_one, div_one] using hB z (by linarith)

private lemma Expansion.ne_zero (hf : Expansion f F) (ha : MDiff f) (hne : f ≠ 0) :
    F ≠ 0 := by
  rintro rfl
  have hhigh : ∀ᶠ z : ℍ in atImInfty, f z = 0 := by
    filter_upwards [hf] with z h
    unfold Sums at h
    refine h.unique ?_
    simp
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp hhigh
  let C := max B 0
  let z : ℂ := ⟨0,C+1⟩
  have hz : C < z.im := by change C < C+1; linarith
  have hz' : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz
  have he : f ∘ ofComplex =ᶠ[𝓝 z] 0 := by
    have ev : ∀ᶠ w : ℂ in 𝓝 z, C < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [ev] with w hw
    have hpos : 0 < w.im := lt_of_le_of_lt (le_max_right _ _) hw
    change f (ofComplex w) = 0
    apply hB
    rw [ofComplex_apply_of_im_pos hpos]
    exact le_trans (le_max_left _ _) hw.le
  have hol : AnalyticOnNhd ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    fun _ hw => (UpperHalfPlane.mdifferentiable_iff.mp ha).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have connected : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have heq := hol.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    connected (show z ∈ {w : ℂ | 0 < w.im} from hz') he
  apply hne
  funext w
  simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using heq
    (show (w : ℂ) ∈ {w : ℂ | 0 < w.im} from w.im_pos)

end Expansions

private lemma delta_expansion : Expansion discriminant (qExpansion 1 discriminant) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

private lemma four_expansion : Expansion (E₄ : ℍ → ℂ) (qExpansion 1 E₄) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z

private lemma shifted_four_expansion [NeZero m] :
    Expansion (fun z => E₄ (dilate m z))
      (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) := by
  refine Eventually.of_forall fun z => ?_
  apply (sums_expand m _ _ _ _).mpr
  have he : Periodic.qParam 1 (dilate m z) = Periodic.qParam 1 z ^ m := by
    simp only [Periodic.qParam, dilate, coe_mk, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [← he]
  exact ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL (dilate m z)

section Passage
variable [NeZero m]

private lemma J_holo : MDiff J := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from
    E₄.holo')).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
  rw [J, J, e_move, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))]

private lemma coordinate_reg {f : ℍ → ℂ} (hf : f ∈ coordinateRing m) :
    MDiff f ∧ Invariant m f := by
  unfold coordinateRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    rcases (show f = J ∨ f = W m by simpa only [mem_insert_iff, mem_singleton_iff] using h)
      with rfl | rfl
    · exact ⟨J_holo,fun g z => J_move g.val z⟩
    · exact ⟨W_holo m,W_invariant m⟩
  | algebraMap c =>
    refine ⟨?_,fun _ _ => rfl⟩
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const (c : ℂ)
  | add f g _ _ h k =>
    refine ⟨?_,fun a z => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp h.1).add
        (UpperHalfPlane.mdifferentiable_iff.mp k.1)
    · rw [Pi.add_apply, Pi.add_apply, h.2 a, k.2 a]
  | mul f g _ _ h k =>
    refine ⟨?_,fun a z => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp h.1).mul
        (UpperHalfPlane.mdifferentiable_iff.mp k.1)
    · rw [Pi.mul_apply, Pi.mul_apply, h.2 a, k.2 a]

private lemma times_delta {f : ℍ → ℂ} (hf : MDiff f) (n : ℕ) :
    MDiff (f * discriminant ^ n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
    ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)

end Passage

section Orbit

open scoped Polynomial Polynomial.Bivariate Classical

private lemma bieval {A : Type} [CommRing A] [Algebra ℂ A] (x y : A) (p : ℂ[X][Y]) :
    Polynomial.aevalAeval x y p =
      (p.map (Polynomial.aeval (R := ℂ) x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] <;> rfl

section
variable (m) [NeZero m] [Fintype (Cosets m)]

private def orbit (f : ℍ → ℂ) : Polynomial (ℍ → ℂ) :=
  ∏ i : Cosets m, (Polynomial.X + Polynomial.C (-branch m f i))

private lemma orbit_invariant {f : ℍ → ℂ} (hi : Invariant m f) (A : SL(2, ℤ)) :
    (orbit m f).map (rotate A) = orbit m f := by
  let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
  unfold orbit
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_neg,rotate_branch hi]
  <;> rfl

private lemma orbit_coeff_growth {f : ℍ → ℂ}
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) (n : ℕ) :
    (orbit m f).coeff n ∈ growth := by
  let L := Polynomial.lifts growth.subtype
  have h : orbit m f ∈ L := by
    unfold orbit
    apply L.prod_mem
    intro i _
    exact L.add_mem (Polynomial.X_mem_lifts growth.subtype)
      (Polynomial.C_mem_lifts growth.subtype ⟨_, growth.neg_mem (hg i.out⁻¹)⟩)
  obtain ⟨v,hv⟩ := (Polynomial.lifts_iff_coeff_lifts (f := growth.subtype) _).mp h n
  rw [← hv]
  exact v.property

private lemma orbit_lifts {f : ℍ → ℂ} (hi : Invariant m f)
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) :
    orbit m f ∈ Polynomial.lifts (Polynomial.aeval (R := ℂ) J).toRingHom := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hJ : J ∈ Algebra.adjoin ℂ ({J} : Set (ℍ → ℂ)) := Algebra.subset_adjoin (by simp)
  apply Algebra.adjoin_mem_exists_aeval ℂ J
  refine full_mem hJ (orbit_coeff_growth m hg n) ?_
  intro A z
  have h := congrArg (fun p : Polynomial (ℍ → ℂ) => p.coeff n) (orbit_invariant m hi A)
  change ((orbit m f).map (rotate A)).coeff n = _ at h
  rw [Polynomial.coeff_map] at h
  exact congrFun h z

private lemma orbit_root {f : ℍ → ℂ} (hi : Invariant m f) :
    (orbit m f).eval f = 0 := by
  unfold orbit
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m))
  rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,branch_eq hi,add_neg_cancel]

end

variable [NeZero m]

private lemma monic_aux {f : ℍ → ℂ} (hi : Invariant m f)
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) :
    ∃ p : ℂ[X][Y], p.Monic ∧ Polynomial.aevalAeval J f p = 0 := by
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  have hm : (orbit m f).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  obtain ⟨p,hp,_,hp'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (orbit_lifts m hi hg) hm
  exact ⟨p,hp',by rw [bieval,hp,orbit_root m hi]⟩

theorem monic_relation {f : ℍ → ℂ} (hi : Invariant m f) (hh : MDiff f)
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) :
    ∃ p : ℂ[X][Y], p.Monic ∧ Polynomial.aevalAeval J f p = 0 := by
  apply monic_aux hi
  intro A
  have ha : AnalyticOnNhd ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} :=
    fun _ hz => (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  simpa only [pow_one] using powers_grow 1 ha hg A

end Orbit

private def s (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

private lemma four :
    qExpansion 1 E₄ = 1 + 240 * PowerSeries.map (Int.castRingHom ℂ) (s 3) := by
  refine PowerSeries.ext fun n => ?_
  rw [E_qExpansion_coeff (k := 4) _ ⟨2, rfl⟩,
    show (240 : ℂ⟦X⟧) = PowerSeries.C (240 : ℂ) by rw [map_ofNat],
    map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, s,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · norm_num [hn, show bernoulli 4 = -1 / 30 by decide +kernel]

private lemma six :
    qExpansion 1 E₆ = 1 - 504 * PowerSeries.map (Int.castRingHom ℂ) (s 5) := by
  refine PowerSeries.ext fun n => ?_
  rw [E_qExpansion_coeff (k := 6) _ ⟨3, rfl⟩,
    show (504 : ℂ⟦X⟧) = PowerSeries.C (504 : ℂ) by rw [map_ofNat],
    map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, s,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · norm_num [hn, show bernoulli 6 = 1 / 42 by decide +kernel] <;> ring

private lemma discriminant_series :
    1728 * qExpansion 1 discriminant = (qExpansion 1 E₄) ^ 3 - (qExpansion 1 E₆) ^ 2 := by
  have h : (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) =
      (E₄.pow 3 : ℍ → ℂ) - (E₆.pow 2 : ℍ → ℂ) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant, Pi.sub_apply,
      ModularForm.coe_pow, Pi.pow_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hg := congrArg (qExpansion 1) h
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ)
      CuspForm.discriminant,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.smul_eq_C_mul, map_ofNat] at hg
  exact hg

private lemma periodic_of_shift {f : ℍ → ℂ} {d : ℕ}
    (hf : ∀ z : ℍ, f (ModularGroup.T ^ (d : ℤ) • z) = f z) :
    Periodic (f ∘ ofComplex) (d : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (d : ℝ) : ℂ).im := by simpa using hw
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : (⟨w + (d : ℝ),hw'⟩ : ℍ) =
        ModularGroup.T ^ (d : ℤ) • (⟨w,hw⟩ : ℍ) := by
      rw [modular_T_zpow_smul]
      ext
      simp [add_comm]
    rw [he, hf]
  · have hw' : (w + (d : ℝ) : ℂ).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private lemma exp_bound {f : ℍ → ℂ} {n : ℕ}
    (hf : IsBoundedAtImInfty (fun z => f z * discriminant z ^ n)) :
    ∃ K : ℝ, ∀ᶠ z : ℍ in atImInfty, ‖f z‖ ≤ Real.exp (K * z.im) := by
  obtain ⟨e, he, heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => f z * Periodic.qParam 1 z ^ n) := by
    have he' : IsBoundedAtImInfty (fun z => (e z ^ n)⁻¹) :=
      ((he.pow n).inv₀ (by simp)).isBigO_one ℝ
    have heq' : (fun z => f z * Periodic.qParam 1 z ^ n) =
        (fun z => f z * discriminant z ^ n) * (fun z => (e z ^ n)⁻¹) := by
      funext z
      have he0 : e z ≠ 0 := (mul_ne_zero_iff.mp
        (show Periodic.qParam 1 z * e z ≠ 0 by rw [← heq]; exact discriminant_ne_zero z)).2
      rw [Pi.mul_apply, heq, mul_pow, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ he0)]
    rw [heq']
    exact BoundedAtFilter.mul hf he'
  obtain ⟨M,B,hB⟩ := isBoundedAtImInfty_iff.mp hq
  refine ⟨1 + (n : ℝ) * 2 * Real.pi, ?_⟩
  apply (atImInfty_mem _).mpr
  refine ⟨max M B, fun z hz => ?_⟩
  have h := hB z ((le_max_right M B).trans hz)
  rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul] at h
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((n : ℝ) * (-2 * Real.pi * z.im)))).mp
  refine h.trans (((le_max_left M B).trans hz).trans ?_)
  rw [← Real.exp_add, show (1 + (n : ℝ) * 2 * Real.pi) * z.im +
    ↑n * (-2 * Real.pi * z.im) = z.im by ring]
  linarith [Real.add_one_le_exp z.im]

open OnePoint in
private lemma rational_growth {f : ℍ → ℂ}
    (hf : ∀ A : SL(2, ℤ), ∃ n : ℕ,
      IsBoundedAtImInfty (fun z : ℍ => f (A • z) * discriminant z ^ n))
    (g : GL (Fin 2) ℚ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im) := by
  let G := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g
  have hc : IsCusp (G • (∞ : OnePoint ℝ)) 𝒮ℒ := by
    apply isCusp_SL2Z_iff.mpr
    refine ⟨g • ∞, ?_⟩
    rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty]
  obtain ⟨A,hA⟩ := isCusp_SL2Z_iff'.mp hc
  let H := (A : GL (Fin 2) ℝ)⁻¹ * G
  have hH : H 1 0 = 0 := by
    apply smul_infty_eq_self_iff.mp
    unfold H
    rw [mul_smul, hA]
    exact inv_smul_smul _ _
  let r := |H 0 0 / H 1 1|
  have him (z : ℍ) : (H • z).im = r * z.im := by
    simp [r, im_smul, num, denom, hH, abs_div, abs_mul, abs_of_pos z.im_pos,
      mul_div_right_comm]
  obtain ⟨n,hn⟩ := hf A
  obtain ⟨K,hK⟩ := exp_bound (f := fun z => f (A • z)) hn
  have ht := (tendsto_smul_atImInfty hH).eventually hK
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp ht
  let C := max 0 (max B (K * r))
  refine ⟨C, le_max_left _ _, fun z hz => ?_⟩
  have hBC : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC : K * r ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h : ‖f (A • (H • z))‖ ≤ Real.exp (K * (H • z).im) := hB z (hBC.trans hz.le)
  have hAG : A • (H • z) = G • z := by
    change (A : GL (Fin 2) ℝ) • (H • z) = _
    rw [← mul_smul, show (A : GL (Fin 2) ℝ) * H = G by exact mul_inv_cancel_left _ _]
  rw [hAG, him, ← mul_assoc] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKC z.im_pos.le))

open scoped Polynomial Polynomial.Bivariate

variable {σ : ℂ ≃ₐ[ℚ] ℂ} {f g u v : ℍ → ℂ}

private lemma regular_mul (hf : MDiff f) (hg : MDiff g) : MDiff (f * g) :=
  UpperHalfPlane.mdifferentiable_iff.mpr
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).mul (UpperHalfPlane.mdifferentiable_iff.mp hg))

private lemma regular_add (hf : MDiff f) (hg : MDiff g) : MDiff (f + g) :=
  UpperHalfPlane.mdifferentiable_iff.mpr
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).add (UpperHalfPlane.mdifferentiable_iff.mp hg))

private lemma regular_pow (hf : MDiff f) (n : ℕ) : MDiff (f ^ n) :=
  UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp hf).pow n)

private lemma regular_one : MDiff (1 : ℍ → ℂ) :=
  UpperHalfPlane.mdifferentiable_iff.mpr (differentiableOn_const _)

private lemma prod_nonzero (hf : MDiff f) (hg : MDiff g) (nf : f ≠ 0) (ng : g ≠ 0) :
    f * g ≠ 0 :=
  fun h => ng (((UpperHalfPlane.mul_eq_zero_iff hf hg).mp h).resolve_left nf)

private lemma delta_nonzero (n : ℕ) : discriminant ^ n ≠ 0 :=
  fun h => pow_ne_zero n (discriminant_ne_zero _) (congrFun h UpperHalfPlane.I)

private lemma fixed_integer (σ : ℂ ≃ₐ[ℚ] ℂ) (F : ℤ⟦X⟧) :
    PowerSeries.map σ.toRingHom (PowerSeries.map (Int.castRingHom ℂ) F) =
      PowerSeries.map (Int.castRingHom ℂ) F := by
  apply PowerSeries.ext
  intro i
  simp only [PowerSeries.coeff_map]
  exact map_intCast σ.toRingHom (PowerSeries.coeff i F)

private lemma fixed_four (σ : ℂ ≃ₐ[ℚ] ℂ) :
    PowerSeries.map σ.toRingHom (qExpansion 1 E₄) = qExpansion 1 E₄ := by
  simp only [four, map_add, map_one, map_mul, map_ofNat, fixed_integer]

private lemma fixed_delta (σ : ℂ ≃ₐ[ℚ] ℂ) :
    PowerSeries.map σ.toRingHom (qExpansion 1 discriminant) = qExpansion 1 discriminant := by
  have h1728 : (1728 : ℂ⟦X⟧) ≠ 0 := by
    intro he
    have h0 := congrArg (PowerSeries.constantCoeff (R := ℂ)) he
    rw [map_ofNat, map_zero] at h0
    norm_num at h0
  apply mul_left_cancel₀ h1728
  have hs : PowerSeries.map σ.toRingHom (qExpansion 1 E₆) = qExpansion 1 E₆ := by
    simp only [six, map_sub, map_one, map_mul, map_ofNat, fixed_integer]
  have h := congrArg (PowerSeries.map σ.toRingHom) discriminant_series
  rw [map_mul, map_ofNat, map_sub, map_pow, map_pow, fixed_four, hs] at h
  exact h.trans discriminant_series.symm

/-- The automorphism acts only on coefficients, with no continuity required.
The exponent allows poles at infinity on both sides. -/
private def Paired (σ : ℂ ≃ₐ[ℚ] ℂ) (f g : ℍ → ℂ) : Prop :=
  ∃ (n : ℕ) (F : ℂ⟦X⟧), Expansion (f * discriminant ^ n) F ∧
    Expansion (g * discriminant ^ n) (PowerSeries.map σ.toRingHom F)

private lemma paired_of_exp {F : ℂ⟦X⟧} (h : Expansion f F)
    (k : Expansion g (PowerSeries.map σ.toRingHom F)) : Paired σ f g :=
  ⟨0, F, by simpa only [pow_zero, mul_one] using h, by simpa only [pow_zero, mul_one] using k⟩

private lemma paired_scalar (σ : ℂ ≃ₐ[ℚ] ℂ) (c : ℂ) :
    Paired σ (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ (ℍ → ℂ) (σ c)) := by
  apply paired_of_exp (expansion_const c)
  have h := expansion_const (σ c)
  rw [PowerSeries.algebraMap_apply] at h
  rw [PowerSeries.algebraMap_apply, PowerSeries.map_C]
  exact h

private lemma paired_one (σ : ℂ ≃ₐ[ℚ] ℂ) : Paired σ 1 1 := by
  simpa only [map_one] using paired_scalar σ 1

private lemma paired_J (σ : ℂ ≃ₐ[ℚ] ℂ) : Paired σ J J := by
  have h : J * discriminant = (E₄ : ℍ → ℂ) ^ 3 := by
    funext z
    exact div_mul_cancel₀ _ (discriminant_ne_zero _)
  refine ⟨1, qExpansion 1 E₄ ^ 3, ?_, ?_⟩
  · rw [pow_one, h]
    exact four_expansion.pow 3
  · rw [pow_one, h, map_pow, fixed_four]
    exact four_expansion.pow 3

private lemma Paired.align (h : Paired σ f g) (k : Paired σ u v) :
    ∃ (n : ℕ) (F G : ℂ⟦X⟧), Expansion (f * discriminant ^ n) F ∧
      Expansion (g * discriminant ^ n) (PowerSeries.map σ.toRingHom F) ∧
      Expansion (u * discriminant ^ n) G ∧
      Expansion (v * discriminant ^ n) (PowerSeries.map σ.toRingHom G) := by
  obtain ⟨a,F,hf,hg⟩ := h
  obtain ⟨b,G,hu,hv⟩ := k
  refine ⟨a+b, F * qExpansion 1 discriminant ^ b, G * qExpansion 1 discriminant ^ a,
    ?_, ?_, ?_, ?_⟩
  · rw [pow_add, ← mul_assoc]
    exact hf.mul (delta_expansion.pow b)
  · rw [pow_add, ← mul_assoc, map_mul, map_pow, fixed_delta]
    exact hg.mul (delta_expansion.pow b)
  · rw [Nat.add_comm, pow_add, ← mul_assoc]
    exact hu.mul (delta_expansion.pow a)
  · rw [Nat.add_comm, pow_add, ← mul_assoc, map_mul, map_pow, fixed_delta]
    exact hv.mul (delta_expansion.pow a)

private lemma Paired.add (h : Paired σ f g) (k : Paired σ u v) :
    Paired σ (f+u) (g+v) := by
  obtain ⟨n,F,G,hf,hg,hu,hv⟩ := h.align k
  exact ⟨n, F+G, by rw [add_mul]; exact hf.add hu, by rw [add_mul, map_add]; exact hg.add hv⟩

private lemma Paired.mul (h : Paired σ f g) (k : Paired σ u v) :
    Paired σ (f*u) (g*v) := by
  obtain ⟨a,F,hf,hg⟩ := h
  obtain ⟨b,G,hu,hv⟩ := k
  refine ⟨a+b,F*G,?_,?_⟩
  · rw [pow_add, mul_mul_mul_comm f u]
    exact hf.mul hu
  · rw [pow_add, mul_mul_mul_comm g v, map_mul]
    exact hg.mul hv

private lemma Paired.pow (h : Paired σ f g) (n : ℕ) : Paired σ (f^n) (g^n) := by
  induction n with
  | zero => simpa only [pow_zero] using paired_one σ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private lemma expansion_zero : Expansion 0 0 := by
  simpa only [map_zero] using expansion_const 0

private lemma Paired.zero (h : Paired σ f g) (hg : MDiff g) (hf : f = 0) : g = 0 := by
  obtain ⟨n,F,hf',hg'⟩ := h
  rw [hf, zero_mul] at hf'
  rw [hf'.unique expansion_zero, map_zero] at hg'
  by_contra hne
  exact hg'.ne_zero (times_delta hg n) (prod_nonzero hg
    (regular_pow delta_holo n) hne (delta_nonzero n)) rfl

private lemma Paired.nonzero (h : Paired σ f g) (hf : MDiff f) (hn : f ≠ 0) : g ≠ 0 := by
  obtain ⟨n,F,hf',hg'⟩ := h
  intro hg
  rw [hg, zero_mul] at hg'
  have hne := hf'.ne_zero (times_delta hf n) (prod_nonzero hf
    (regular_pow delta_holo n) hn (delta_nonzero n))
  exact hne (PowerSeries.map_injective σ.toRingHom σ.injective
    ((hg'.unique expansion_zero).trans (map_zero _).symm))

private lemma Paired.unique (h : Paired σ f g) (k : Paired σ f v)
    (hg : MDiff g) (hv : MDiff v) : g = v := by
  have k' : Paired σ (-f) (-v) := by
    simpa only [map_neg, map_one, neg_one_mul] using (paired_scalar σ (-1)).mul k
  have hv' : MDiff (-v) :=
    UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp hv).neg)
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact (h.add k').zero (regular_add hg hv') (add_neg_cancel f)

/-- A paired quotient may have a zero denominator at individual points.
We use identities of holomorphic products throughout. -/
private def Matches (σ : ℂ ≃ₐ[ℚ] ℂ) (f g : ℍ → ℂ) : Prop :=
  MDiff g ∧ ∃ D B : ℍ → ℂ, MDiff B ∧ B ≠ 0 ∧ Paired σ D B ∧ Paired σ (f*D) (g*B)

private lemma matched (h : Paired σ f g) (hg : MDiff g) : Matches σ f g :=
  ⟨hg, 1, 1, regular_one, one_ne_zero, paired_one σ, by simpa only [mul_one] using h⟩

private lemma Matches.zero (h : Matches σ f g) (hf : f = 0) : g = 0 := by
  obtain ⟨hg,D,B,hB,nB,_,h⟩ := h
  have e := h.zero (regular_mul hg hB) (by rw [hf, zero_mul])
  exact ((UpperHalfPlane.mul_eq_zero_iff hg hB).mp e).resolve_right nB

private lemma Matches.add (h : Matches σ f g) (k : Matches σ u v) :
    Matches σ (f+u) (g+v) := by
  obtain ⟨hg,D,B,hB,nB,hd,hp⟩ := h
  obtain ⟨hv,E,A,hA,nA,he,hq⟩ := k
  refine ⟨regular_add hg hv, D*E, B*A, regular_mul hB hA, prod_nonzero hB hA nB nA,
    hd.mul he, ?_⟩
  rw [show (f + u)*(D * E) = (f * D)*E + (u * E)*D by ring,
    show (g + v)*(B * A) = (g * B)*A + (v * A)*B by ring]
  exact (hp.mul he).add (hq.mul hd)

private lemma Matches.mul (h : Matches σ f g) (k : Matches σ u v) :
    Matches σ (f*u) (g*v) := by
  obtain ⟨hg,D,B,hB,nB,hd,hp⟩ := h
  obtain ⟨hv,E,A,hA,nA,he,hq⟩ := k
  refine ⟨regular_mul hg hv, D*E, B*A, regular_mul hB hA, prod_nonzero hB hA nB nA,
    hd.mul he, ?_⟩
  rw [mul_mul_mul_comm f u, mul_mul_mul_comm g v]
  exact hp.mul hq

private lemma Matches.pow (h : Matches σ f g) (n : ℕ) : Matches σ (f^n) (g^n) := by
  induction n with
  | zero => simpa only [pow_zero] using matched (paired_one σ) regular_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private lemma Matches.eval (h : Matches σ f g) (p : ℂ[X]) :
    Matches σ (Polynomial.aeval f p)
      (Polynomial.aeval g (p.map σ.toRingHom)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add]
    exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
    have hc : MDiff (algebraMap ℂ (ℍ → ℂ) (σ a)) :=
      UpperHalfPlane.mdifferentiable_iff.mpr (differentiableOn_const (σ a))
    exact (matched (paired_scalar σ a) hc).mul (h.pow n)

private lemma Matches.transfer (h : Matches σ f g) (p : ℂ[X][Y]) :
    Polynomial.aevalAeval J f p = 0 →
    Polynomial.aevalAeval J g (p.map (Polynomial.mapRingHom σ.toRingHom)) = 0 := by
  suffices h' : Matches σ (Polynomial.aevalAeval J f p)
      (Polynomial.aevalAeval J g (p.map (Polynomial.mapRingHom σ.toRingHom))) from h'.zero
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add]
    exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aevalAeval_Y, Polynomial.aevalAeval_Y,
      Polynomial.aevalAeval_C, Polynomial.aevalAeval_C]
    exact ((matched (paired_J σ) J_holo).eval a).mul (h.pow n)

private lemma paired_W [NeZero m] (σ : ℂ ≃ₐ[ℚ] ℂ) : Paired σ (W m) (W m) := by
  have h : W m * discriminant = (fun z => E₄ (dilate m z)) ^ 3 := by
    funext z
    exact div_mul_cancel₀ _ (discriminant_ne_zero _)
  have he := (shifted_four_expansion (m := m)).pow 3
  refine ⟨1, (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 E₄)) ^ 3, ?_, ?_⟩
  · rw [pow_one, h]
    exact he
  · rw [pow_one, h, map_pow, PowerSeries.map_expand, fixed_four]
    exact he

private lemma chart_pair [NeZero m] (σ : ℂ ≃ₐ[ℚ] ℂ) (hf : f ∈ coordinateRing m) :
    ∃ g ∈ coordinateRing m, Paired σ f g := by
  unfold coordinateRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    rcases (show f = J ∨ f = W m by simpa only [mem_insert_iff, mem_singleton_iff] using h)
      with rfl | rfl
    · exact ⟨J, Algebra.subset_adjoin (by simp), paired_J σ⟩
    · exact ⟨W m, Algebra.subset_adjoin (by simp), paired_W σ⟩
  | algebraMap c =>
    exact ⟨_, (coordinateRing m).algebraMap_mem (σ c), paired_scalar σ c⟩
  | add f g _ _ h k =>
    obtain ⟨u,hu,pu⟩ := h
    obtain ⟨v,hv,pv⟩ := k
    exact ⟨u+v, (coordinateRing m).add_mem hu hv, pu.add pv⟩
  | mul f g _ _ h k =>
    obtain ⟨u,hu,pu⟩ := h
    obtain ⟨v,hv,pv⟩ := k
    exact ⟨u*v, (coordinateRing m).mul_mem hu hv, pu.mul pv⟩

private abbrev half := {z : ℂ | 0 < z.im}

private lemma analytic_half (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) half :=
  fun _ hz => (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma finite_order (hf : MDiff f) (hn : f ≠ 0) (z : ℂ) (hz : z ∈ half) :
    analyticOrderAt (f ∘ ofComplex) z ≠ ⊤ := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hn
  have h : (f ∘ ofComplex) (w : ℂ) ≠ 0 := by
    rw [Function.comp_apply, ofComplex_apply]
    exact hw
  exact (analytic_half hf).analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
    (show (w : ℂ) ∈ half from w.im_pos) hz
    (by rw [analyticOrderAt_eq_zero.mpr (.inr h)]; exact ENat.zero_ne_top)

/-- If a single B clears all powers of A/B, the quotient has no poles.
At order a of A, it suffices to test the power a+2. -/
private lemma order_test {a b : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (na : analyticOrderAt a z ≠ ⊤) (nb : analyticOrderAt b z ≠ ⊤)
    (h : ∀ n : ℕ, ∃ c : ℂ → ℂ, AnalyticAt ℂ c z ∧ a ^ (n+1) = c * b ^ n) :
    0 ≤ meromorphicOrderAt (a / b) z := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp na
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp nb
  obtain ⟨c,hc,he⟩ := h (r+1)
  have e := congrArg (fun p : ℂ → ℂ => analyticOrderAt p z) he
  change analyticOrderAt (a ^ (r+1+1)) z = analyticOrderAt (c * b ^ (r+1)) z at e
  rw [analyticOrderAt_pow ha, analyticOrderAt_mul hc (hb.pow _),
    analyticOrderAt_pow hb, nsmul_eq_mul, nsmul_eq_mul, ← hr, ← hs] at e
  have hle : ((r+1 : ℕ) : ℕ∞) * s ≤ ((r+1+1 : ℕ) : ℕ∞) * r := by
    rw [e]
    exact le_add_self
  have hnat : (r+1)*s ≤ (r+1+1)*r := by exact_mod_cast hle
  have hrs : s ≤ r := by
    by_contra! gt
    nlinarith [Nat.mul_le_mul_left (r+1) (show r+1 ≤ s from gt)]
  rw [meromorphicOrderAt_div ha.meromorphicAt hb.meromorphicAt,
    ha.meromorphicOrderAt_eq, hb.meromorphicOrderAt_eq, ← hr, ← hs,
    ENat.map_natCast, ENat.map_natCast, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  rw [← WithTop.coe_zero, WithTop.coe_le_coe]
  exact sub_nonneg.mpr (by exact_mod_cast hrs)

private lemma quotient_regular {A B : ℍ → ℂ} (hA : MDiff A) (hB : MDiff B)
    (nA : A ≠ 0) (nB : B ≠ 0)
    (h : ∀ n : ℕ, ∃ C : ℍ → ℂ, MDiff C ∧ A ^ (n+1) = C * B ^ n) :
    ∃ g : ℍ → ℂ, MDiff g ∧ g * B = A := by
  let a := A ∘ ofComplex
  let b := B ∘ ofComplex
  have ha : AnalyticOnNhd ℂ a half := analytic_half hA
  have hb : AnalyticOnNhd ℂ b half := analytic_half hB
  have hm : MeromorphicOn (a / b) half := ha.meromorphicOn.div hb.meromorphicOn
  let t := toMeromorphicNFOn (a / b) half
  have ht : AnalyticOnNhd ℂ t half := by
    intro z hz
    apply (meromorphicNFOn_toMeromorphicNFOn (a / b) half hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hz]
    refine order_test (ha z hz) (hb z hz) (finite_order hA nA z hz)
      (finite_order hB nB z hz) ?_
    intro n
    obtain ⟨C, hC, he⟩ := h n
    exact ⟨C ∘ ofComplex, analytic_half hC z hz,
      funext fun w => congrFun he (ofComplex w)⟩
  let g : ℍ → ℂ := fun z => t z
  refine ⟨g, ?_, ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    apply ht.differentiableOn.congr
    intro z hz
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  · funext z
    have hz : (z : ℂ) ∈ half := z.im_pos
    have ev : ∀ᶠ w in 𝓝[≠] (z : ℂ), b w ≠ 0 :=
      (hb _ hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun e => finite_order hB nB _ hz (analyticOrderAt_eq_top.mpr e))
    have eq : t * b =ᶠ[𝓝[≠] (z : ℂ)] a := by
      filter_upwards [ev, hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz] with w hw he
      change t w * b w = a w
      exact (congrArg (fun c => c * b w) he).trans (div_mul_cancel₀ _ hw)
    have near : t * b =ᶠ[𝓝 (z : ℂ)] a :=
      (((ht _ hz).mul (hb _ hz)).frequently_eq_iff_eventually_eq (ha _ hz)).mp eq.frequently
    simpa only [a, b, g, Function.comp_apply, Pi.mul_apply, ofComplex_apply] using
      near.eq_of_nhds

private lemma invariant_quotient {A B : ℍ → ℂ} (iA : Invariant m A) (iB : Invariant m B)
    (dB : MDiff B) (nB : B ≠ 0) (hg : MDiff g) (he : g * B = A) :
    Invariant m g := by
  intro a z
  let r := fun w : ℍ => g (a.val • w)
  have hr : MDiff r := hg.comp (mdifferentiable_smul (g := (a.val : GL (Fin 2) ℝ)) (by simp))
  have hd : MDiff (r - g) :=
    UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp hr).sub
      (UpperHalfPlane.mdifferentiable_iff.mp hg))
  have hz : (r - g) * B = 0 := by
    rw [sub_mul, he, sub_eq_zero]
    funext w
    change g (a.val • w) * B w = A w
    rw [← iB a w, ← iA a w]
    exact congrFun he _
  have hrg := ((UpperHalfPlane.mul_eq_zero_iff hd dB).mp hz).resolve_right nB
  exact congrFun (sub_eq_zero.mp hrg) z

private lemma construct_conjugate [NeZero m] (σ : ℂ ≃ₐ[ℚ] ℂ) (hi : Invariant m f)
    (hf : MDiff f) (hn : f ≠ 0)
    (hg : ∀ a : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) a • z)‖ ≤ Real.exp (c * z.im)) :
    ∃ g : ℍ → ℂ, Invariant m g ∧ Matches σ f g := by
  obtain ⟨D,rD,nD,dD,hall⟩ := common_denominator m
  have hpow (n : ℕ) : f ^ n * D ∈ coordinateRing m := by
    refine hall _ ?_ (powers_grow n (analytic_half hf) hg)
    intro a z
    rw [Pi.pow_apply, Pi.pow_apply, hi]
  obtain ⟨B,rB,pB⟩ := chart_pair σ rD
  obtain ⟨A,rA,pA⟩ := chart_pair σ (show f * D ∈ coordinateRing m from
    by simpa only [pow_one] using hpow 1)
  obtain ⟨dB,iB⟩ := coordinate_reg rB
  obtain ⟨dA,iA⟩ := coordinate_reg rA
  have nA := pA.nonzero (regular_mul hf dD) (prod_nonzero hf dD hn nD)
  have nB := pB.nonzero dD nD
  have bound (n : ℕ) : ∃ C : ℍ → ℂ, MDiff C ∧ A ^ (n+1) = C * B ^ n := by
    obtain ⟨C,rC,pC⟩ := chart_pair σ (hpow (n+1))
    have dC := (coordinate_reg rC).1
    have h := pA.pow (n+1)
    rw [mul_pow, pow_succ' D, ← mul_assoc] at h
    exact ⟨C, dC, h.unique (pC.mul (pB.pow n)) (regular_pow dA _)
      (regular_mul dC (regular_pow dB _))⟩
  obtain ⟨g,dg,eq⟩ := quotient_regular dA dB nA nB bound
  exact ⟨g, invariant_quotient iA iB dB nB dg eq, dg, D, B, dB, nB, pB, by rwa [eq]⟩

variable {F G : ℂ⟦X⟧}

private lemma leading_limit (h : Expansion f F) (k : ℕ)
    (hk : ∀ n < k, PowerSeries.coeff n F = 0) :
    Tendsto (fun z : ℍ => f z / Periodic.qParam 1 z ^ k)
      atImInfty (𝓝 (PowerSeries.coeff k F)) := by
  have e : PowerSeries.coeff k F = (fun n => PowerSeries.coeff (n+k) F) 0 := by simp
  rw [e]
  apply constant_limit (fun n => PowerSeries.coeff (n+k) F)
  filter_upwards [h] with z hz
  have hsum : ∑ n ∈ Finset.range k,
      PowerSeries.coeff n F * Periodic.qParam 1 z ^ n = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hk n (Finset.mem_range.mp hn), zero_mul]
  unfold Sums at hz
  rw [← hasSum_nat_add_iff' k, hsum, sub_zero] at hz
  have hq : Periodic.qParam 1 z ^ k ≠ 0 := pow_ne_zero _ (Periodic.qParam_ne_zero _)
  simpa only [pow_add, ← mul_assoc, mul_inv_cancel_right₀ hq, div_eq_mul_inv] using
    hz.mul_right (Periodic.qParam 1 z ^ k)⁻¹

private lemma Expansion.eventually_ne (h : Expansion f F) (hn : F ≠ 0) :
    ∀ᶠ z : ℍ in atImInfty, f z ≠ 0 := by
  have ht := leading_limit h F.order.toNat (fun n => PowerSeries.coeff_of_lt_order_toNat n)
  filter_upwards [ht.eventually_ne (PowerSeries.coeff_order hn)] with z hz
  exact fun he => hz (by rw [he, zero_div])

private lemma regular_quotient_at_infty (h : Expansion (g * f) (G * F))
    (k : Expansion f F) (hn : F ≠ 0) : IsBoundedAtImInfty g := by
  have hf := leading_limit k F.order.toNat (fun n => PowerSeries.coeff_of_lt_order_toNat n)
  have hg := leading_limit h F.order.toNat (fun n hn' => PowerSeries.coeff_mul_of_lt_order
    (show (n : ℕ∞) < F.order by
      rw [← PowerSeries.coe_toNat_order hn, ENat.natCast_lt_natCast]
      exact hn'))
  have ht := hg.div hf (PowerSeries.coeff_order hn)
  have he : (fun z : ℍ => (g*f) z / Periodic.qParam 1 z ^ F.order.toNat /
      (f z / Periodic.qParam 1 z ^ F.order.toNat)) =ᶠ[atImInfty] g := by
    filter_upwards [k.eventually_ne hn] with z hz
    have hq : Periodic.qParam 1 z ^ F.order.toNat ≠ 0 :=
      pow_ne_zero _ (Periodic.qParam_ne_zero _)
    rw [Pi.mul_apply, div_div_div_cancel_right₀ hq, mul_div_cancel_right₀ _ hz]
  exact (ht.congr' he).isBigO_one ℝ

private lemma short_period (hi : Invariant m g) :
    Periodic (g ∘ ofComplex) (1 : ℝ) := by
  let a : Gamma0 m := ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩
  have hp : ∀ z : ℍ, g (ModularGroup.T ^ ((1 : ℕ) : ℤ) • z) = g z := by
    intro z
    rw [Nat.cast_one, zpow_one]
    exact hi a z
  simpa only [Nat.cast_one] using periodic_of_shift (d := 1) hp

private lemma Matches.at_infty (h : Matches σ f g) (hi : Invariant m g)
    (hF : Expansion f F) : Expansion g (PowerSeries.map σ.toRingHom F) := by
  obtain ⟨hg,D,B,hB,nB,hd,hp⟩ := h
  obtain ⟨d,P,Q,h₁,h₂,h₃,h₄⟩ := hd.align hp
  rw [mul_assoc] at h₃
  have eq : F * P = Q := (hF.mul h₁).unique h₃
  rw [mul_assoc, ← eq, map_mul] at h₄
  have hn := h₂.ne_zero (times_delta hB d) (prod_nonzero hB
    (regular_pow delta_holo d) nB (delta_nonzero d))
  have hb := regular_quotient_at_infty h₄ h₂ hn
  have hexp : Expansion g (qExpansion 1 g) :=
    Eventually.of_forall fun z =>
      UpperHalfPlane.hasSum_qExpansion zero_lt_one (short_period hi) hg hb z
  have e := mul_right_cancel₀ hn ((hexp.mul h₂).unique h₄)
  rw [← e]
  exact hexp

end Algebraic

section UniformGrowth

open ModularForm
open scoped ModularForm Polynomial Polynomial.Bivariate NNReal

-- Work with the original polynomial before conjugation, so that the
-- power of the discriminant is uniform in every coefficient embedding.
private lemma coeff_growth (q : ℂ[X]) :
    ∃ d : ℕ, ∀ σ : ℂ ≃ₐ[ℚ] ℂ, IsBoundedAtImInfty
      (fun z : ℍ => (q.map σ.toRingHom).eval (J z) * discriminant z ^ d) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨m + n, fun σ => ?_⟩
    have h := BoundedAtFilter.add (BoundedAtFilter.mul (hm σ) (delta_bdd n))
      (BoundedAtFilter.mul (hn σ) (delta_bdd m))
    have he : (fun z : ℍ =>
        ((p + q).map σ.toRingHom).eval (J z) * discriminant z ^ (m+n)) =
        (fun z : ℍ => (p.map σ.toRingHom).eval (J z) * discriminant z ^ m) *
          discriminant ^ n +
        (fun z : ℍ => (q.map σ.toRingHom).eval (J z) * discriminant z ^ n) *
          discriminant ^ m := by
      funext z
      simp only [Polynomial.map_add, Polynomial.eval_add, pow_add, Pi.add_apply,
        Pi.mul_apply, Pi.pow_apply]
      ring
    rw [he]
    exact h
  | monomial n a =>
    refine ⟨n, fun σ => ?_⟩
    have he : (fun z : ℍ =>
        ((Polynomial.monomial n a).map σ.toRingHom).eval (J z) * discriminant z ^ n) =
        (fun _ : ℍ => σ a) * ((E₄ : ℍ → ℂ) ^ 3) ^ n := by
      funext z
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, mul_assoc, ← mul_pow, J,
        div_mul_cancel₀ _ (discriminant_ne_zero _)] <;> rfl
    rw [he]
    haveI : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
    have hE : IsBoundedAtImInfty (E₄ : ℍ → ℂ) := ModularFormClass.bdd_at_infty E₄
    exact BoundedAtFilter.mul (const_boundedAtFilter _ _) (bpow (bpow hE 3) n)

private lemma scaled_bound {p : ℂ[X]} (hp : p.Monic)
    {x a : ℂ} (hx : p.IsRoot x) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i ∈ Finset.range p.natDegree, ‖p.coeff i * a‖ ≤ M) :
    ‖x * a‖ ≤ M + ‖a‖ := by
  have h := (Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero hx).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at h
  have hs : ((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊)) * ‖a‖₊ ≤
      (⟨M, hM⟩ : ℝ≥0) := by
    rw [NNReal.finset_sup_mul]
    refine Finset.sup_le fun i hi => ?_
    rw [← nnnorm_mul]
    exact hb i hi
  let bound : ℝ≥0 := ⟨M,hM⟩
  have hfinal : ‖x * a‖₊ ≤ bound + ‖a‖₊ := by
    rw [nnnorm_mul]
    refine (mul_le_mul_of_nonneg_right h bot_le).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hs le_rfl
  exact hfinal

private lemma growth_at_point (x y : ℍ → ℂ) (p : ℂ[X][Y]) (z : ℍ) :
    Polynomial.aevalAeval x y p z = p.evalEval (x z) (y z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Pi.add_apply, Polynomial.evalEval_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y,
      Pi.mul_apply, Pi.pow_apply, Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_C,
      Polynomial.evalEval_X]

theorem uniform_growth (p : ℂ[X][Y]) (hp : p.Monic) :
    ∃ d : ℕ, ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (g : ℍ → ℂ),
      Polynomial.aevalAeval J g (Polynomial.map (Polynomial.mapRingHom σ.toRingHom) p) = 0 →
      ∀ A : SL(2, ℤ), IsBoundedAtImInfty (fun z : ℍ => g (A • z) * discriminant z ^ d) := by
  classical
  choose d hd using fun i : ℕ => coeff_growth (p.coeff i)
  let s := Finset.range p.natDegree
  let n := s.sup d
  refine ⟨n, fun σ g hg A => ?_⟩
  let q := p.map (Polynomial.mapRingHom σ.toRingHom)
  let Q := fun z => q.map (Polynomial.evalRingHom (J z))
  have hq : q.Monic := hp.map _
  have hQ (z : ℍ) : (Q z).Monic := hq.map _
  have hdeg (z : ℍ) : (Q z).natDegree = p.natDegree :=
    (hq.natDegree_map _).trans (hp.natDegree_map _)
  have hr (z : ℍ) : (Q z).IsRoot (g (A • z)) := by
    have h := congrFun hg (A • z)
    change Polynomial.aevalAeval J g q (A • z) = 0 at h
    rw [growth_at_point, J_move] at h
    change (q.map (Polynomial.evalRingHom (J z))).eval (g (A • z)) = 0
    rw [Polynomial.map_evalRingHom_eval, h]
  have hb (i : s) : IsBoundedAtImInfty
      (fun z : ℍ => (Q z).coeff i.val * discriminant z ^ n) := by
    have hi : d i.val ≤ n := Finset.le_sup (f := d) i.property
    have he : (fun z : ℍ => (Q z).coeff i.val * discriminant z ^ n) =
        (fun z : ℍ => ((p.coeff i.val).map σ.toRingHom).eval (J z) *
          discriminant z ^ d i.val) * discriminant ^ (n - d i.val) := by
      funext z
      dsimp only [Q, q]
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Pi.mul_apply,
        Pi.pow_apply, mul_assoc, ← pow_add, Nat.add_sub_of_le hi] <;> rfl
    rw [he]
    exact BoundedAtFilter.mul (hd i.val σ) (delta_bdd _)
  choose M B hMB using fun i : s => isBoundedAtImInfty_iff.mp (hb i)
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddAbove
  obtain ⟨b, hbr⟩ := (Set.finite_range B).bddAbove
  obtain ⟨r, a, hra⟩ := isBoundedAtImInfty_iff.mp (delta_bdd n)
  refine isBoundedAtImInfty_iff.mpr ⟨max 0 m + r, max a b, fun z hz => ?_⟩
  refine (scaled_bound (hQ z) (hr z) (a := discriminant z ^ n) (le_max_left 0 m) ?_).trans
    (add_le_add le_rfl (hra z ((le_max_left _ _).trans hz)))
  intro i hi
  rw [hdeg] at hi
  let k : s := ⟨i,hi⟩
  have hB : B k ≤ z.im := (hbr ⟨k, rfl⟩).trans ((le_max_right _ _).trans hz)
  exact (hMB k z hB).trans ((hm ⟨k,rfl⟩).trans (le_max_right _ _))

end UniformGrowth

end A1Fractions

open A1Fractions UpperHalfPlane Function Filter
open scoped Manifold MatrixGroups PowerSeries

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro m hm σ n hn f F J₀ G₀ T₀ N₀ hi hh hg hnz ht
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨B, hB, hhigh⟩ := hnz
  let w : ℍ := ⟨⟨0, B+1⟩, by change 0 < B+1; linarith⟩
  have hw : f w ≠ 0 := hhigh w (by change B < B+1; linarith)
  have hf : f ≠ 0 := fun h => hw (congrFun h w)
  have ex : Expansion (f ^ n) F := expansion_iff.mpr ht
  obtain ⟨g,ig,matchg⟩ := construct_conjugate (m := m) σ hi hh hf hg
  obtain ⟨p,hp,he⟩ := monic_relation (m := m) hi hh hg
  obtain ⟨d, hd⟩ := uniform_growth p hp
  have hbound := hd σ g (matchg.transfer p he)
  have ipow : Invariant m (g ^ n) := by
    intro a z
    rw [Pi.pow_apply, Pi.pow_apply, ig]
  have eg := (matchg.pow n).at_infty ipow ex
  refine ⟨g, ig, matchg.1, rational_growth (fun A => ⟨d, hbound A⟩),
    ?_, expansion_iff.mp eg, matchg.transfer⟩
  have nF := ex.ne_zero (regular_pow hh n) (fun e => pow_ne_zero n hw (congrFun e w))
  have nG : PowerSeries.map σ.toRingHom F ≠ 0 := fun e =>
    nF (PowerSeries.map_injective σ.toRingHom σ.injective (e.trans (map_zero _).symm))
  obtain ⟨C, hc⟩ := (atImInfty_mem _).mp (eg.eventually_ne nG)
  refine ⟨max 0 C, le_max_left _ _, fun z hz h => ?_⟩
  have e : (g ^ n) z = 0 := by rw [Pi.pow_apply, h, zero_pow hn.ne']
  exact hc z ((le_max_right 0 C).trans hz.le) e

end
