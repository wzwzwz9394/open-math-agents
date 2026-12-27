import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Bounding all conjugate root spaces

The coset polynomial of an invariant power gives a single pole bound for
all its coefficient conjugates. A second coset product reduces evaluation
on each space with fixed multiplier to detection of a level-one form.
Fourier expansion on that finite-dimensional space is linear.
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

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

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
private lemma first_term (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    a 0 = 0 := by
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
  have hz : Tendsto (fun z : ℍ => ∑' n, a n * q z ^ n) atImInfty (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with z he using he.tsum_eq.symm
  have hc : HasSum (fun n => a n * (0 : ℂ) ^ n) (a 0) := by
    simpa using hasSum_single (f := fun n => a n * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [zero_pow hn])
  exact hc.tsum_eq.symm.trans (tendsto_nhds_unique hl hz)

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

private def Matches (σ : ℂ ≃ₐ[ℚ] ℂ) (f g : ℍ → ℂ) : Prop :=
  MDiff g ∧ Paired σ f g

private lemma matched (h : Paired σ f g) (hg : MDiff g) : Matches σ f g := ⟨hg, h⟩

private lemma Matches.zero (h : Matches σ f g) : f = 0 → g = 0 := h.2.zero h.1

private lemma Matches.add (h : Matches σ f g) (k : Matches σ u v) :
    Matches σ (f+u) (g+v) := ⟨regular_add h.1 k.1, h.2.add k.2⟩

private lemma Matches.mul (h : Matches σ f g) (k : Matches σ u v) :
    Matches σ (f*u) (g*v) := ⟨regular_mul h.1 k.1, h.2.mul k.2⟩

private lemma Matches.pow (h : Matches σ f g) (n : ℕ) : Matches σ (f^n) (g^n) :=
  ⟨regular_pow h.1 n, h.2.pow n⟩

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

section MultiplierSpaces

open ModularForm
open scoped ModularForm Classical

-- Evaluation at finitely many points detects any member of a fixed
-- space of level-one modular forms.
private lemma detect_level_one (k : ℤ) :
    ∃ n : ℕ, ∃ x : Fin n → ℍ, ∀ F : ModularForm 𝒮ℒ k, (∀ i, F (x i) = 0) → F = 0 := by
  let L : ℍ → ModularForm 𝒮ℒ k →ₗ[ℂ] ℂ := fun z =>
    { toFun := fun F => F z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨t, ht, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range L)
  choose x hx using ht
  refine ⟨_, x, fun F hF => ?_⟩
  have hv : ∀ A ∈ Submodule.span ℂ (Set.range t), A F = 0 := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A h =>
      obtain ⟨i, rfl⟩ := h
      rw [← hx i]
      exact hF i
    | zero => rfl
    | add A B _ _ hA hB => rw [LinearMap.add_apply, hA, hB, zero_add]
    | smul c A _ hA => rw [LinearMap.smul_apply, hA, smul_zero]
  ext z : 1
  exact hv (L z) (by rw [hs]; exact Submodule.subset_span (Set.mem_range_self z))

private lemma product_holo {ι : Type} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) : MDiff (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const (1 : ℂ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp (hf i)).mul
      (UpperHalfPlane.mdifferentiable_iff.mp ih)

-- The norm over cosets of an invariant function, after clearing the
-- uniform pole bound, is a level-one form of fixed weight.
open OnePoint in
private lemma detect_invariant (m r : ℕ) [NeZero m] :
    ∃ n : ℕ, ∃ x : Fin n → ℍ, ∀ F : ℍ → ℂ, MDiff F → Invariant m F →
      (∀ A : SL(2, ℤ), IsBoundedAtImInfty
        (fun z : ℍ => F (A • z) * discriminant z ^ r)) →
      (∀ i, F (x i) = 0) → F = 0 := by
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  let k := r * Fintype.card (Cosets m)
  obtain ⟨n, x, hx⟩ := detect_level_one ((k : ℤ) * 12)
  refine ⟨n, x, fun F hh hi hb hF => ?_⟩
  let N := ∏ i : Cosets m, branch m F i
  have hN (A : SL(2, ℤ)) : rotate A N = N := by
    let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
    unfold N
    rw [map_prod]
    exact Fintype.prod_equiv e _ _ (fun i => rotate_branch hi A i)
  have hmove (A : SL(2, ℤ)) (z : ℍ) : N (A • z) = N z := congrFun (hN A) z
  have hB (i : Cosets m) : MDiff (branch m F i) :=
    hh.comp (mdifferentiable_smul (g := ((i.out⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)) (by simp))
  let G := N * discriminant ^ k
  have hs (A : SL(2, ℤ)) : G ∣[(k : ℤ) * 12] A = G := by
    funext z
    rw [SL_slash_apply]
    change N (A • z) * discriminant (A • z) ^ k * denom A z ^ (-((k : ℤ) * 12)) =
      N z * discriminant z ^ k
    rw [hmove, delta_move, mul_pow, _root_.zpow_neg, mul_comm (k : ℤ),
      _root_.zpow_mul, zpow_natCast]
    have hd := denom_ne_zero A z
    field_simp
    <;> ring
  have hgb : IsBoundedAtImInfty G := by
    have he : G = ∏ i : Cosets m, (branch m F i * discriminant ^ r) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul] <;> rfl
    rw [he]
    exact BoundedAtFilter.prod (f := fun i => branch m F i * discriminant ^ r)
      Finset.univ fun i _ => hb i.out⁻¹
  let H : ModularForm 𝒮ℒ ((k : ℤ) * 12) :=
    { toFun := G
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact hs A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (UpperHalfPlane.mdifferentiable_iff.mp
          (product_holo Finset.univ (branch m F) hB)).mul
          ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro A _
        rw [hs]
        exact hgb }
  have hH : H = 0 := by
    apply hx
    intro i
    change N (x i) * discriminant (x i) ^ k = 0
    apply mul_eq_zero_of_left
    unfold N
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m))
    rw [branch_eq hi, hF]
  have hN0 : N = 0 := by
    funext z
    have hh' : N z * discriminant z ^ k = 0 := by
      change H z = 0
      rw [hH] <;> rfl
    exact (mul_eq_zero.mp hh').resolve_right (pow_ne_zero _ (discriminant_ne_zero _))
  obtain ⟨i, _, h⟩ := (UpperHalfPlane.prod_eq_zero_iff (s := Finset.univ)
    (f := branch m F) (fun i _ => hB i)).mp hN0
  funext z
  have he := congrFun h (i.out • z)
  change F (i.out⁻¹ • i.out • z) = 0 at he
  rw [inv_smul_smul] at he
  exact he

private lemma bounded_of_power {f : ℍ → ℂ} {l : ℕ} [NeZero l]
    (h : IsBoundedAtImInfty (f ^ l)) : IsBoundedAtImInfty f := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp h
  refine isBoundedAtImInfty_iff.mpr ⟨max 1 M, A, fun z hz => ?_⟩
  rcases le_total ‖f z‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · have he := hM z hz
    rw [Pi.pow_apply, norm_pow] at he
    exact (le_self_pow₀ h1 (NeZero.ne l)).trans (he.trans (le_max_right _ _))

private lemma linear_bound {l d : ℕ} [NeZero l] {f : ℍ → ℂ}
    (h : IsBoundedAtImInfty (fun z : ℍ => f z ^ l * discriminant z ^ d)) :
    IsBoundedAtImInfty (fun z : ℍ => f z * discriminant z ^ d) := by
  apply bounded_of_power (l := l)
  have hd : d ≤ d * l := Nat.le_mul_of_pos_right _ (NeZero.pos l)
  have he : (fun z : ℍ => f z * discriminant z ^ d) ^ l =
      (fun z : ℍ => f z ^ l * discriminant z ^ d) * discriminant ^ (d * l - d) := by
    funext z
    rw [Pi.pow_apply, mul_pow, ← pow_mul, Pi.mul_apply, Pi.pow_apply, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hd]
  rw [he]
  exact BoundedAtFilter.mul h (delta_bdd _)

private def multiplierSpace {m : ℕ} (l d : ℕ) (y : Gamma0 m → ZMod l) :
    Submodule ℂ (ℍ → ℂ) where
  carrier := {v | MDiff v ∧
    (∀ a : Gamma0 m, ∀ z : ℍ, v (a.val • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (y a).val * v z) ∧
    ∀ A : SL(2, ℤ), IsBoundedAtImInfty (fun z : ℍ => v (A • z) * discriminant z ^ d)}
  zero_mem' := by
    refine ⟨?_, by simp, fun _ => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (0 : ℂ)
    · simp only [Pi.zero_apply, zero_mul]
      exact const_boundedAtFilter _ (0 : ℂ)
  add_mem' := by
    rintro u v ⟨hu, iu, bu⟩ ⟨hv, iv, bv⟩
    refine ⟨?_, fun a z => ?_, fun A => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hu).add
        (UpperHalfPlane.mdifferentiable_iff.mp hv)
    · rw [Pi.add_apply, Pi.add_apply, iu, iv, mul_add]
    · simp only [Pi.add_apply, add_mul]
      exact BoundedAtFilter.add (bu A) (bv A)
  smul_mem' := by
    rintro c u ⟨hu, iu, bu⟩
    refine ⟨?_, fun a z => ?_, fun A => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (differentiableOn_const c).mul (UpperHalfPlane.mdifferentiable_iff.mp hu)
    · simp only [Pi.smul_apply, smul_eq_mul, iu]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact BoundedAtFilter.mul (const_boundedAtFilter _ c) (bu A)

theorem finite_multiplier (m l d : ℕ) [NeZero m] [NeZero l] (y : Gamma0 m → ZMod l) :
    FiniteDimensional ℂ (Submodule.span ℂ {v : ℍ → ℂ | MDiff v ∧
      (∀ a : Gamma0 m, ∀ z : ℍ, v (a.val • z) =
        Complex.exp (2 * Real.pi * Complex.I / l) ^ (y a).val * v z) ∧
      ∀ A : SL(2, ℤ), IsBoundedAtImInfty (fun z : ℍ => v (A • z) ^ l * discriminant z ^ d)}) := by
  let B := multiplierSpace l d y
  obtain ⟨n, x, hx⟩ := detect_invariant m (d * l)
  let T : B →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f i => f.val (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro f hf
    obtain ⟨hh, hi, hb⟩ := f.property
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / l)) l :=
      Complex.isPrimitiveRoot_exp l (NeZero.ne l)
    have hz : f.val ^ l = 0 := by
      apply hx
      · rw [UpperHalfPlane.mdifferentiable_iff]
        exact (UpperHalfPlane.mdifferentiable_iff.mp hh).pow _
      · intro a z
        rw [Pi.pow_apply, Pi.pow_apply, hi, mul_pow, ← pow_mul, Nat.mul_comm _ l,
          pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      · intro A
        have he : (fun z : ℍ => (f.val ^ l) (A • z) * discriminant z ^ (d * l)) =
            (fun z : ℍ => f.val (A • z) * discriminant z ^ d) ^ l := by
          funext z
          rw [Pi.pow_apply, Pi.pow_apply, mul_pow, pow_mul]
        rw [he]
        exact bpow (hb A) _
      · intro i
        have h0 : f.val (x i) = 0 := congrFun hf i
        rw [Pi.pow_apply, h0, zero_pow (NeZero.ne l)]
    apply Subtype.ext
    funext z
    exact (pow_eq_zero_iff (NeZero.ne l)).mp (congrFun hz z)
  haveI : FiniteDimensional ℂ B := FiniteDimensional.of_injective T hT
  apply Submodule.finiteDimensional_of_le (S₂ := B)
  apply Submodule.span_le.mpr
  rintro v ⟨hh, hi, hb⟩
  exact ⟨hh, hi, fun A => linear_bound (f := fun z => v (A • z)) (hb A)⟩

end MultiplierSpaces

end A1Fractions
end

noncomputable section
namespace KummerRootSpaces

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open Filter Topology Function
open scoped MatrixGroups PowerSeries Manifold

open A1Fractions

private lemma sums_rescale (ξ t : ℂ) (F : ℂ⟦X⟧) (a : ℂ)
    (h : Sums (ξ * t) F a) : Sums t (PowerSeries.rescale ξ F) a := by
  have e : (fun n => PowerSeries.coeff n (PowerSeries.rescale ξ F) * t ^ n) =
      (fun n => PowerSeries.coeff n F * (ξ * t)^n) := by
    funext n
    rw [PowerSeries.coeff_rescale, mul_pow]
    ring
  rwa [Sums, e]

def parameter (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → Sums (parameter z) F (f z)

def root (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

def Regular (u : ℍ → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun z : ℂ => u (ofComplex z)) {z : ℂ | 0 < z.im}

def Nonvanishing (u : ℍ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → u z ≠ 0

def CuspGrowth (u : ℍ → ℂ) : Prop :=
  ∀ g : GL (Fin 2) ℚ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im →
    ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (C * z.im)

variable {m l : ℕ} [NeZero l]

def Multiplier (x : Gamma0 m → ZMod l) (u : ℍ → ℂ) : Prop :=
  ∀ (a : Gamma0 m) (z : ℍ), u ((a : SL(2, ℤ)) • z) = root l ^ (x a).val * u z

def Represents (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) : Prop :=
  ∃ u : ℍ → ℂ, Regular u ∧ Nonvanishing u ∧ CuspGrowth u ∧
    AtInfinity (fun z => u z ^ l) F ∧ Multiplier x u

private lemma root_primitive : IsPrimitiveRoot (root l) l :=
  Complex.isPrimitiveRoot_exp l (NeZero.ne l)

private lemma high (C : ℝ) (hC : 0 ≤ C) : ∃ z : ℍ, C < z.im := by
  refine ⟨⟨⟨0, C + 1⟩, by change 0 < C + 1; linarith⟩, ?_⟩
  change C < C + 1
  linarith

private lemma periodic_of_shift {f : ℍ → ℂ} {d : ℕ}
    (hf : ∀ z : ℍ, f (ModularGroup.T ^ (d : ℤ) • z) = f z) :
    Periodic (f ∘ ofComplex) (d : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (d : ℝ) : ℂ).im := by simpa using hw
    rw [comp_apply, comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : (⟨w + (d : ℝ),hw'⟩ : ℍ) =
        ModularGroup.T ^ (d : ℤ) • (⟨w,hw⟩ : ℍ) := by
      rw [modular_T_zpow_smul]
      ext
      simp [add_comm]
    rw [he, hf]
  · have hw' : (w + (d : ℝ) : ℂ).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private lemma phase_power (x : ZMod l) : (root l ^ x.val) ^ l = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, root_primitive.pow_eq_one, one_pow]

private def move (C : ℝ) (hC : 0 ≤ C) (z : ℍ) : ℍ :=
  ⟨(C : ℂ) * Complex.I + (z : ℂ), by simpa using add_pos_of_nonneg_of_pos hC z.im_pos⟩

private lemma moved (C : ℝ) (hC : 0 ≤ C) (z : ℍ) : (move C hC z).im = C + z.im := by
  change ((C : ℂ) * Complex.I + (z : ℂ)).im = _
  simp

private lemma shifted {h C : ℝ} (hC : 0 ≤ C) {F : ℂ⟦X⟧} {u : ℍ → ℂ}
    (hf : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam h z) F (u z)) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ z : ℍ,
      Sums (Periodic.qParam h z) (PowerSeries.rescale t F) (u (move C hC z)) := by
  let t := Periodic.qParam h ((C : ℂ) * Complex.I)
  refine ⟨t, Complex.exp_ne_zero _, fun z => sums_rescale _ _ _ _ ?_⟩
  have eq : t * Periodic.qParam h z = Periodic.qParam h (move C hC z) := by
    dsimp only [t, Periodic.qParam, move]
    rw [mul_add, add_div, Complex.exp_add]
  rw [eq]
  exact hf _ (by rw [moved]; linarith [z.im_pos])

private lemma sums_zero {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) {F : ℂ⟦X⟧}
    (hf : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam h z) F 0) : F = 0 := by
  obtain ⟨t, ht, hs⟩ := shifted hC (u := fun _ => 0) hf
  have hper : Periodic ((0 : ℍ → ℂ) ∘ ofComplex) h := fun _ => rfl
  have hd : MDiff (0 : ℍ → ℂ) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const _
  have ha := analyticAt_cuspFunction_zero hh hper hd zero_form_isBoundedAtImInfty
  letI : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, fun _ _ e => e⟩
  apply PowerSeries.ext
  intro n
  have hsum : ∀ z : ℍ, HasSum (fun k : ℕ =>
      PowerSeries.coeff k (PowerSeries.rescale t F) • Periodic.qParam h z ^ k)
      ((0 : ℍ → ℂ) z) := hs
  have eq := UpperHalfPlane.qExpansion_coeff_unique (F := ℍ → ℂ)
    (0 : ℍ → ℂ) hh ha hsum n
  change PowerSeries.coeff n (PowerSeries.rescale t F) =
    PowerSeries.coeff n (qExpansion h (0 : ℍ → ℂ)) at eq
  rw [qExpansion_zero, map_zero, PowerSeries.coeff_rescale] at eq
  rw [map_zero]
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ ht)

private lemma bounded_root {u : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hf : AtInfinity (fun z => u z ^ l) F) : IsBoundedAtImInfty u := by
  obtain ⟨C, hC, h⟩ := hf
  have h' : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam 1 z) F (u z ^ l) := by
    simpa only [Periodic.qParam, Complex.ofReal_one, div_one, parameter] using h
  obtain ⟨t, _, hs⟩ := shifted hC (u := fun z => u z ^ l) h'
  have hb : IsBoundedAtImInfty (fun z => u (move C hC z) ^ l) :=
    isBoundedAtImInfty_of_hasSum_qExpansion (h := 1)
      (c := fun n => PowerSeries.coeff n (PowerSeries.rescale t F)) zero_lt_one hs
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hb
  refine isBoundedAtImInfty_iff.mpr ⟨max M 1, C + max A 1, ?_⟩
  intro z hz
  have hi : ((z : ℂ) - (C : ℂ) * Complex.I).im = z.im - C := by simp
  let w : ℍ := ⟨(z : ℂ) - (C : ℂ) * Complex.I, by
    rw [hi]; linarith [le_max_right A (1 : ℝ)]⟩
  have hw : A ≤ w.im := by
    change A ≤ ((z : ℂ) - (C : ℂ) * Complex.I).im
    rw [hi]; linarith [le_max_left A (1 : ℝ)]
  have eq : move C hC w = z := by
    apply UpperHalfPlane.ext
    change (C : ℂ) * Complex.I + ((z : ℂ) - (C : ℂ) * Complex.I) = (z : ℂ)
    ring
  have hle := hM w hw
  rw [eq, norm_pow] at hle
  rcases le_total ‖u z‖ 1 with small | large
  · exact small.trans (le_max_right _ _)
  · exact (le_self_pow₀ large (NeZero.ne l)).trans (hle.trans (le_max_left _ _))

private lemma wide_period {x : Gamma0 m → ZMod l} {u : ℍ → ℂ}
    (hu : Multiplier x u) : Periodic (u ∘ ofComplex) (l : ℝ) := by
  let a : Gamma0 m := ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩
  have step (n : ℕ) (z : ℍ) :
      u (ModularGroup.T ^ n • z) = (root l ^ (x a).val) ^ n * u z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      change u (a.val • (ModularGroup.T ^ n • z)) = _
      rw [hu a, ih, pow_succ', mul_assoc]
  apply periodic_of_shift
  intro z
  rw [zpow_natCast, step, phase_power, one_mul]

private lemma positive : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)

private lemma mdiff {u : ℍ → ℂ} (hu : Regular u) : MDiff u :=
  UpperHalfPlane.mdifferentiable_iff.mpr fun z hz => (hu z hz).differentiableAt.differentiableWithinAt

private lemma Sums.pow {t : ℂ} {F : ℂ⟦X⟧} {a : ℂ} (h : Sums t F a) (n : ℕ) :
    Sums t (F ^ n) (a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using sums_one t
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private lemma expansion {x : Gamma0 m → ZMod l} {u : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hu : Regular u) (ht : Multiplier x u) (hf : AtInfinity (fun z => u z ^ l) F) :
    PowerSeries.expand l (NeZero.ne l) F = qExpansion l u ^ l := by
  have hb := bounded_root hf
  obtain ⟨C, hC, hs⟩ := hf
  apply sub_eq_zero.mp
  apply sums_zero (positive (l := l)) hC
  intro z hz
  have tpow : parameter z = Periodic.qParam l z ^ l := by
    have hn : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
    dsimp only [parameter, Periodic.qParam]
    rw [Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1
    field_simp <;> ring
  have first := hs z hz
  rw [tpow] at first
  have hf := (sums_expand l (NeZero.ne l) _ _ _).mpr first
  have hg : Sums (Periodic.qParam l z) (qExpansion l u) (u z) :=
    UpperHalfPlane.hasSum_qExpansion positive (wide_period ht) (mdiff hu) hb z
  unfold Sums at hf ⊢
  simpa only [map_sub, sub_mul, sub_self] using hf.sub (Sums.pow hg l)

private lemma root_ratio {A B : ℂ⟦X⟧} (hb : B ≠ 0) (he : A ^ l = B ^ l) :
    ∃ c : ℂ, A = c • B := by
  let K := FractionRing (ℂ⟦X⟧)
  let j := algebraMap (ℂ⟦X⟧) K
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let i := j.comp PowerSeries.C
  have hi : Function.Injective i := hj.comp PowerSeries.C_injective
  have hn : j B ≠ 0 := fun h => hb (hj (h.trans (map_zero j).symm))
  have hp : (j A / j B) ^ l = 1 := by
    rw [div_pow, ← map_pow, ← map_pow, he, div_self]
    exact fun h => pow_ne_zero l hb (hj (h.trans (map_zero j).symm))
  have hz : IsPrimitiveRoot (i (root l)) l := root_primitive.map_of_injective hi
  obtain ⟨n, _, h⟩ := hz.eq_pow_of_pow_eq_one hp
  refine ⟨root l ^ n, hj ?_⟩
  rw [PowerSeries.smul_eq_C_mul, map_mul]
  change j A = i (root l ^ n) * j B
  rw [map_pow]
  exact (div_eq_iff hn).mp h.symm

/-- Restrict to functions regular at infinity before taking the Fourier
coefficients, so additivity requires no choices of representatives. -/
private def regularPart (S : Submodule ℂ (ℍ → ℂ)) (y : Gamma0 m → ZMod l) :
    Submodule ℂ (ℍ → ℂ) where
  carrier := {u | u ∈ S ∧ MDiff u ∧ IsBoundedAtImInfty u ∧ Multiplier y u}
  zero_mem' := by
    refine ⟨S.zero_mem, ?_, zero_form_isBoundedAtImInfty, fun _ _ => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (0 : ℂ)
    · simp
  add_mem' := by
    rintro u v ⟨us, hu, bu, tu⟩ ⟨vs, hv, bv, tv⟩
    refine ⟨S.add_mem us vs, A1Fractions.regular_add hu hv,
      (boundedAtImInftySubalgebra ℂ).add_mem bu bv, fun a z => ?_⟩
    rw [Pi.add_apply, tu a, tv a, Pi.add_apply, mul_add]
  smul_mem' := by
    rintro c u ⟨us, hu, bu, tu⟩
    refine ⟨S.smul_mem c us, ?_, (boundedAtImInftySubalgebra ℂ).smul_mem bu c, fun a z => ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (differentiableOn_const c).mul (UpperHalfPlane.mdifferentiable_iff.mp hu)
    · rw [Pi.smul_apply, tu a, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma finite_coeff (S : Submodule ℂ (ℍ → ℂ)) [FiniteDimensional ℂ S]
    (y : Gamma0 m → ZMod l) :
    ∃ D : Submodule ℂ (ℕ → ℂ), FiniteDimensional ℂ D ∧ ∀ u : ℍ → ℂ, u ∈ S →
      MDiff u → IsBoundedAtImInfty u → Multiplier y u →
        (fun n => PowerSeries.coeff n (qExpansion l u)) ∈ D := by
  have hsub : regularPart S y ≤ S := fun _ h => h.1
  haveI : FiniteDimensional ℂ (regularPart S y) := Submodule.finiteDimensional_of_le hsub
  have ana (u : regularPart S y) : AnalyticAt ℂ (cuspFunction l u.val) 0 := by
    obtain ⟨_,h,b,t⟩ := u.property
    exact analyticAt_cuspFunction_zero positive (wide_period t) h b
  let Q : regularPart S y →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun u n => PowerSeries.coeff n (qExpansion l u.val)
      map_add' := by
        intro u v
        funext n
        change PowerSeries.coeff n (qExpansion l (u.val + v.val)) = _
        rw [qExpansion_add (ana u) (ana v), map_add] <;> rfl
      map_smul' := by
        intro c u
        funext n
        change PowerSeries.coeff n (qExpansion l (c • u.val)) = _
        rw [qExpansion_smul (ana u), PowerSeries.coeff_smul] <;> rfl }
  exact ⟨LinearMap.range Q, inferInstance, fun u us h b t => ⟨⟨u, us, h, b, t⟩, rfl⟩⟩

private lemma finite_orbit [NeZero m] (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧)
    (hx : Represents x F) (y : Gamma0 m → ZMod l) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {f : ℕ → ℂ | ∃ σ : ℂ ≃ₐ[ℚ] ℂ, Represents y (PowerSeries.map σ.toRingHom F) ∧
        PowerSeries.expand l (NeZero.ne l) (PowerSeries.map σ.toRingHom F) =
          PowerSeries.mk f ^ l}) := by
  obtain ⟨u, hu, _, gu, eu, tu⟩ := hx
  have hi : A1Fractions.Invariant m (u ^ l) := by
    intro a z
    rw [Pi.pow_apply, tu a, Pi.pow_apply, mul_pow, phase_power, one_mul]
  obtain ⟨p,hp,he⟩ := A1Fractions.monic_aux hi (A1Fractions.powers_grow l hu gu)
  obtain ⟨d,hd⟩ := A1Fractions.uniform_growth p hp
  let S := Submodule.span ℂ {v : ℍ → ℂ | MDiff v ∧ Multiplier y v ∧
    ∀ A : SL(2, ℤ), IsBoundedAtImInfty
      (fun z : ℍ => v (A • z) ^ l * ModularForm.discriminant z ^ d)}
  haveI : FiniteDimensional ℂ S := A1Fractions.finite_multiplier m l d y
  obtain ⟨D,hD,hcoeff⟩ := finite_coeff S y
  apply Submodule.finiteDimensional_of_le (S₂ := D)
  apply Submodule.span_le.mpr
  rintro f ⟨σ, ⟨v, hv, ⟨C, hC, nz⟩, _, ev, tv⟩, heq⟩
  have ex : A1Fractions.Expansion (u ^ l) F := A1Fractions.expansion_iff.mpr eu
  have ey : A1Fractions.Expansion (v ^ l) (PowerSeries.map σ.toRingHom F) :=
    A1Fractions.expansion_iff.mpr ev
  have hpair : A1Fractions.Paired σ (u ^ l) (v ^ l) := A1Fractions.paired_of_exp ex ey
  have tr := A1Fractions.matched hpair (A1Fractions.regular_pow (mdiff hv) l)
  have hbound := hd σ (v ^ l) (tr.transfer p he)
  have vs : v ∈ S := Submodule.subset_span ⟨mdiff hv, tv, hbound⟩
  have bv := bounded_root ev
  have ne : qExpansion l v ≠ 0 := by
    obtain ⟨z, hz⟩ := high C hC
    intro eq
    exact nz z hz (congrFun ((qExpansion_eq_zero_iff positive (wide_period tv)
      (mdiff hv) bv).mp eq) z)
  obtain ⟨c, hc⟩ := root_ratio ne (heq.symm.trans (expansion hv tv ev))
  have h : f = c • (fun n => PowerSeries.coeff n (qExpansion l v)) := by
    funext n
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, Pi.smul_apply] using
      congrArg (PowerSeries.coeff n) hc
  rw [h]
  exact D.smul_mem c (hcoeff v vs (mdiff hv) bv tv)

end KummerRootSpaces

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro m hm l hl
  letI : NeZero m := ⟨hm.ne'⟩
  exact fun x F hx y => KummerRootSpaces.finite_orbit x F hx y

end
