import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "A smooth three-torus diffeomorphism with simple
Lebesgue spectrum" (2026), repo https://github.com/openai/math,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, path lean/OAI/Dynamics/ThreeTorus,
license Apache-2.0.
Statement wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum credited to
@biondadave; reduction R1 also adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6.
This closed atomic reduction tree packages the 35-module (1.66 MB) formal proof of
`exists_physical_basis` together with a direct bridge to `R1.H1` into 4 reductions and 5 leaf
proofs (each <= 420 KB).
-/


-- === MOD: OAI.Dynamics.ThreeTorus.ColorBlocks ===
section

namespace OAI

/-! Block transfer, cofinal frequency trees, color-density products, finite iteration, and actual anchored blocks. -/

section

/-! Uniform-in-frequency estimator bounds and the correct parameter order for
transferring both block tests to actual densities. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

public def blockModelColors {m n : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q : UnitAddCircle → ℂ) (ell : ℝ) (L : Fin n → ℤ) : Fin m → UnitAddCircle → ℝ :=
  fun r z => p r z*blockProduct n ell (b r-q z) (fun i => L i • z)

public def blockDiagonalEstimator {n : ℕ} (q : UnitAddCircle → ℂ) (ell : ℝ)
    (L : Fin n → ℤ) (z : UnitAddCircle) : ℂ :=
  blockPhaseEstimator q n ell z (fun i => L i • z)

lemma continuous_blockPhaseEstimator_diagonal {n : ℕ} {q : UnitAddCircle → ℂ}
    (hq : Continuous q) (ell : ℝ) (L : Fin n → ℤ) :
    Continuous (blockDiagonalEstimator q ell L) := by
  unfold blockDiagonalEstimator blockPhaseEstimator
  fun_prop

lemma continuous_blockModelColors {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q : UnitAddCircle → ℂ}
    (hq : Continuous q) (ell : ℝ) (L : Fin n → ℤ) (r : Fin m) :
    Continuous (blockModelColors p b q ell L r) := by
  unfold blockModelColors blockProduct blockFactor
  fun_prop

lemma blockModelColors_nonneg {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    {q : UnitAddCircle → ℂ} (hq : ∀ z, ‖q z‖ ≤ 2) {ell : ℝ} (he : 0 ≤ ell)
    (hes : 6*ell ≤ 1) (L : Fin n → ℤ) (r : Fin m) (z : UnitAddCircle) :
    0 ≤ blockModelColors p b q ell L r z := by
  apply mul_nonneg (hp r z)
  apply blockProduct_nonneg n he (b r-q z) _ (fun i => L i • z)
  calc
    2*ell*‖b r-q z‖ ≤ 2*ell*(1+2) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hb r) (hq z))
    _ ≤ 1 := by linarith

lemma blockPhaseEstimator_norm {n : ℕ} (hn : 0 < n) {ell : ℝ} (he : 0 < ell)
    {q : UnitAddCircle → ℂ} (hq : ∀ z, ‖q z‖ ≤ 2)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    ‖blockPhaseEstimator q n ell z y‖ ≤ 2+1/ell := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : ‖∑ i, fourier 1 (y i)‖ ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ i, ‖fourier 1 (y i)‖ := norm_sum_le _ _
      _ = n := by simp only [fourier_apply, Circle.norm_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hi : ‖((n:ℂ)*(ell:ℂ))⁻¹‖ = ((n:ℝ)*ell)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  calc
    _ ≤ ‖q z‖+‖((n:ℂ)*(ell:ℂ))⁻¹*∑ i, fourier 1 (y i)‖ := norm_add_le _ _
    _ ≤ 2+((n:ℝ)*ell)⁻¹*(n:ℝ) := by
      rw [norm_mul,hi]
      exact add_le_add (hq z) (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (mul_nonneg hnR.le he.le)))
    _ = 2+1/ell := by field_simp

lemma block_estimator_weight_bound {m n : ℕ} (hn : 0 < n) {ell : ℝ} (he : 0 < ell)
    {q A : UnitAddCircle → ℂ} (hq : ∀ z, ‖q z‖ ≤ 2) {C : ℝ}
    (hA : ∀ z, ‖A z‖ ≤ C) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    (k : ℕ) (L : Fin n → ℤ) (r : Fin m) (z : UnitAddCircle) :
    ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2 ≤
      (C+2+1/ell+(k:ℝ)+1)^2 := by
  have hk : ‖((k:ℂ)+1)*b r‖ ≤ (k:ℝ)+1 := by
    rw [norm_mul]
    have heq : (k:ℂ)+1 = ((k:ℝ)+1:ℝ) := by push_cast; rfl
    rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simpa using mul_le_mul_of_nonneg_left (hb r) (show 0 ≤ (k:ℝ)+1 by positivity)
  have hnorm : ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖ ≤
      C+2+1/ell+(k:ℝ)+1 := by
    calc
      _ ≤ ‖A z+blockDiagonalEstimator q ell L z‖+‖((k:ℂ)+1)*b r‖ := norm_sub_le _ _
      _ ≤ ‖A z‖+‖blockDiagonalEstimator q ell L z‖+‖((k:ℂ)+1)*b r‖ := by gcongr; exact norm_add_le _ _
      _ ≤ C+(2+1/ell)+((k:ℝ)+1) := add_le_add
        (add_le_add (hA z) (blockPhaseEstimator_norm hn he hq z _)) hk
      _ = _ := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma integral_blockErrorTest_diagonal {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q A : UnitAddCircle → ℂ}
    (hq : Continuous q) (hA : Continuous A) (k : ℕ) (ell : ℝ) (L : Fin n → ℤ) :
    (∫ z, blockErrorTest p b q A k n ell z (fun i => L i • z) ∂phaseHaar) =
    ∑ r, ∫ z, blockModelColors p b q ell L r z*
      ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2 ∂phaseHaar := by
  apply integral_finsetSum
  intro r _
  apply continuous_circle_integrable
  exact (continuous_blockModelColors hp b hq ell L r).mul
    (((hA.add (continuous_blockPhaseEstimator_diagonal hq ell L)).sub continuous_const).norm.pow 2)

/-- The analytic tolerance is fixed before all diagonal frequency choices.
The conclusion applies to any actual nonnegative continuous densities with
that total color error. It makes no assertion that geometry realizes them. -/
theorem block_diagonal_transfer {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    (hb : ∀ r, ‖b r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : Continuous A) (k : ℕ)
    {ell delta nu : ℝ} (hell : 0 < ell) (hs : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) ≤ delta)
    (hnu : 0 < nu) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ B : (j : ℕ) → (Fin j → ℤ) → ℤ,
      ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
        (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
        ∀ g : Fin m → UnitAddCircle → ℝ,
          (∀ r, Continuous (g r)) → (∀ r z, 0 ≤ g r z) →
          colorL1Distance (blockModelColors p b q ell L) g ≤ e0 →
          ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-nu ≤
             ∫ z, Real.sqrt (blockTotal g z) ∂phaseHaar) ∧
          ((∑ r, ∫ z, g r z*
              ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2 ∂phaseHaar) ≤
            (∫ z, blockPreviousError p b A k z ∂phaseHaar)+4/delta+nu) := by
  have hn : 0 < n := by
    by_contra hh
    have hz : n = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz,Nat.cast_zero,zero_mul] at hn0
    linarith
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  have hAb : ∀ z, ‖A z‖ ≤ C := fun z => hC z (mem_univ z)
  let W : ℝ := (C+2+1/ell+(k:ℝ)+1)^2
  have hW : 0 ≤ W := sq_nonneg _
  let e0 : ℝ := min ((nu/2)^2) ((nu/2)/(W+1))
  have he0 : 0 < e0 := lt_min (sq_pos_of_pos (by linarith))
    (div_pos (by linarith) (by linarith))
  refine ⟨e0,he0,?_⟩
  intro B
  obtain ⟨L,hL,hB,hS,hE⟩ := block_model_diagonal hp hc b hb hq hqB
    (CircleBounded.continuous hA) k hell hs hd hd1 hn0 hn1 hmass hcenter
    (show 0 < nu/2 by linarith) B
  refine ⟨L,hL,hB,?_⟩
  intro g hgc hg hclose
  have hmodels := continuous_blockModelColors hc b hq ell L
  have hmodel0 := blockModelColors_nonneg hp hb hqB hell.le hs L
  have hsqrt : Real.sqrt (colorL1Distance (blockModelColors p b q ell L) g) ≤ nu/2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, hclose.trans (min_le_left _ _)⟩
  have hweight : W*colorL1Distance (blockModelColors p b q ell L) g ≤ nu/2 := by
    have he := hclose.trans (min_le_right _ _)
    have hprod := (le_div_iff₀ (show 0 < W+1 by linarith)).1 he
    have hnE := colorL1Distance_nonneg (blockModelColors p b q ell L) g
    nlinarith
  constructor
  · have hstab := color_hellinger_stability hmodel0 hg hmodels hgc
    have heq : blockTotal (blockModelColors p b q ell L) =
        fun z => blockModelDensity p b q n ell z (fun i => L i • z) := rfl
    rw [heq] at hstab
    linarith
  · let w : Fin m → UnitAddCircle → ℝ := fun r z =>
      ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2
    have hwc (r : Fin m) : Continuous (w r) := by
      exact (((hA.add (continuous_blockPhaseEstimator_diagonal hq ell L)).sub continuous_const).norm.pow 2)
    have hwb (r : Fin m) (z : UnitAddCircle) : 0 ≤ w r z ∧ w r z ≤ W :=
      ⟨sq_nonneg _,block_estimator_weight_bound hn hell hqB hAb hb k L r z⟩
    have hstab := color_weighted_stability hmodels hgc hwc hwb
    rw [integral_blockErrorTest_diagonal hc b hq hA k ell L] at hE
    change (∑ r, ∫ z, g r z*w r z ∂phaseHaar) ≤ _
    change (∑ r, ∫ z, blockModelColors p b q ell L r z*w r z ∂phaseHaar) ≤ _ at hE
    linarith

end ThreeTorus
end
end

section

/-! A finite tree of actual constructions with cofinal next integers admits
successive lower bounds of exactly the form required by the fixed phase tests.
This is dependent choice on a finite tree, not independence of the diagonal. -/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma finite_frequency_tree {n : ℕ}
    (R : (k : ℕ) → (Fin k → ℤ) → Prop)
    (hzero : R 0 (fun i => Fin.elim0 i))
    (hstep : ∀ k (v : Fin k → ℤ), k < n → R k v →
      ∀ᶠ N : ℤ in atTop, R (k+1) (Fin.snoc v N)) :
    ∃ B : (k : ℕ) → (Fin k → ℤ) → ℤ,
      ∀ L : Fin n → ℤ,
        (∀ j : Fin n, B j (fun i => L ⟨i.val,i.isLt.trans j.isLt⟩) < L j) → R n L := by
  classical
  have hbound : ∀ k (v : Fin k → ℤ), ∃ b : ℤ,
      ∀ N : ℤ, b < N → k < n → R k v → R (k+1) (Fin.snoc v N) := by
    intro k v
    by_cases hh : k < n ∧ R k v
    · obtain ⟨b,hb⟩ := eventually_atTop.1 (hstep k v hh.1 hh.2)
      exact ⟨b,fun N hN _ _ => hb N hN.le⟩
    · exact ⟨0,fun _ _ hk hv => (hh ⟨hk,hv⟩).elim⟩
  choose B hB using hbound
  refine ⟨B,?_⟩
  intro L hL
  have hind : ∀ k (hk : k ≤ n), R k (fun i => L ⟨i.val,i.isLt.trans_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      convert hzero using 1
    | succ k ih =>
      intro hk
      have hk' : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hh := hB k (fun i => L ⟨i.val,i.isLt.trans hk'⟩)
        (L ⟨k,hk'⟩) (hL ⟨k,hk'⟩) hk' (ih hk'.le)
      convert hh using 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
  simpa only [Fin.eta] using hind n le_rfl

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public def colorMass {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) : ℝ :=
  ∑ r, ∫ z, p r z ∂phaseHaar

public def colorModel {m k : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (a : Fin m → UnitAddCircle → ℂ) (ell : ℝ) (L : Fin k → ℤ)
    (r : Fin m) (z : UnitAddCircle) : ℝ :=
  p r z*∏ j, colorFactor a ell (L j) r z

lemma colorFactor_bounds {m : ℕ} {a : Fin m → UnitAddCircle → ℂ}
    (ha : ∀ r z, ‖a r z‖ ≤ 3) {ell : ℝ} (he : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (N : ℤ) (r : Fin m) (z : UnitAddCircle) :
    0 ≤ colorFactor a ell N r z ∧ colorFactor a ell N r z ≤ 2 := by
  have hh := blockFactor_bounds he (a r z) (N • z)
  have hm := mul_le_mul_of_nonneg_left (ha r z) (show 0 ≤ 2*ell by positivity)
  have hEq : colorFactor a ell N r z = blockFactor ell (a r z) (N • z) := by
    unfold colorFactor blockFactor
    rw [mul_comm (fourier (-1) _) (a r z),fourier_neg]
  rw [hEq]
  constructor <;> linarith [hh.1,hh.2]

lemma continuous_colorModel {m k : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) {a : Fin m → UnitAddCircle → ℂ}
    (ha : ∀ r, Continuous (a r)) (ell : ℝ) (L : Fin k → ℤ) (r : Fin m) :
    Continuous (colorModel p a ell L r) := by
  apply (hp r).mul
  exact continuous_finsetProd _ (fun j _ => continuous_colorFactor ha ell (L j) r)

lemma colorModel_zero {m : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (a : Fin m → UnitAddCircle → ℂ) (ell : ℝ) (L : Fin 0 → ℤ) :
    colorModel p a ell L = p := by
  funext r z
  simp [colorModel]

lemma colorModel_snoc {m k : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (a : Fin m → UnitAddCircle → ℂ) (ell : ℝ) (L : Fin k → ℤ) (N : ℤ) :
    colorModel p a ell (Fin.snoc L N) =
      fun r z => colorModel p a ell L r z*colorFactor a ell N r z := by
  funext r z
  simp only [colorModel,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  ring

lemma colorModel_bounds {m k : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {a : Fin m → UnitAddCircle → ℂ}
    (ha : ∀ r z, ‖a r z‖ ≤ 3) {ell : ℝ} (he : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (L : Fin k → ℤ) (r : Fin m) (z : UnitAddCircle) :
    0 ≤ colorModel p a ell L r z ∧ colorModel p a ell L r z ≤ p r z*2^k := by
  have h0 := fun j => (colorFactor_bounds ha he hs (L j) r z).1
  have h2 := fun j => (colorFactor_bounds ha he hs (L j) r z).2
  constructor
  · exact mul_nonneg (hp r z) (Finset.prod_nonneg (fun j _ => h0 j))
  · apply mul_le_mul_of_nonneg_left _ (hp r z)
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun j _ => h0 j) (fun j _ => h2 j)

lemma colorMass_le_add_distance {m : ℕ} {p g : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (hg : ∀ r, Continuous (g r)) :
    colorMass g ≤ colorMass p+colorL1Distance p g := by
  have hh r : (∫ z, g r z ∂phaseHaar) ≤ (∫ z, p r z ∂phaseHaar)+
      (∫ z, |p r z-g r z| ∂phaseHaar) := by
    have ht := integral_mono (continuous_circle_integrable (hg r))
      (continuous_circle_integrable ((hp r).add ((hp r).sub (hg r)).abs))
      (fun z => by
        change g r z ≤ p r z+|p r z-g r z|
        linarith [neg_le_abs (p r z-g r z)])
    change (∫ z, g r z ∂phaseHaar) ≤ ∫ z, p r z+|p r z-g r z| ∂phaseHaar at ht
    erw [integral_add (continuous_circle_integrable (hp r))
      (continuous_circle_integrable ((hp r).sub (hg r)).abs)] at ht
    exact ht
  simpa only [colorMass,colorL1Distance,Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun r _ => hh r)

lemma colorModel_mass_bound {m k : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (hp0 : ∀ r z, 0 ≤ p r z)
    {a : Fin m → UnitAddCircle → ℂ} (ha : ∀ r, Continuous (a r))
    (ha3 : ∀ r z, ‖a r z‖ ≤ 3) {ell : ℝ} (he : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (L : Fin k → ℤ) : colorMass (colorModel p a ell L) ≤ colorMass p*2^k := by
  have hh r : (∫ z, colorModel p a ell L r z ∂phaseHaar) ≤ (∫ z, p r z ∂phaseHaar)*2^k := by
    have ht := integral_mono (continuous_circle_integrable (continuous_colorModel hp ha ell L r))
      ((continuous_circle_integrable (hp r)).mul_const _)
      (fun z => (colorModel_bounds hp0 ha3 he hs L r z).2)
    simpa only [integral_mul_const] using ht
  simpa only [colorMass,Finset.sum_mul] using Finset.sum_le_sum (s := Finset.univ) (fun r _ => hh r)

lemma colorL1Distance_symm {m : ℕ} (p g : Fin m → UnitAddCircle → ℝ) :
    colorL1Distance p g = colorL1Distance g p := by
  unfold colorL1Distance
  simp_rw [abs_sub_comm]

lemma colorModel_step_error {m k : ℕ} {p g h : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (hg : ∀ r, Continuous (g r))
    (hh : ∀ r, Continuous (h r)) {a : Fin m → UnitAddCircle → ℂ}
    (ha : ∀ r, Continuous (a r)) (ha3 : ∀ r z, ‖a r z‖ ≤ 3)
    {ell : ℝ} (he : 0 ≤ ell) (hs : 6*ell ≤ 1) (L : Fin k → ℤ) (N : ℤ) :
    colorL1Distance (colorModel p a ell (Fin.snoc L N)) h ≤
      2*colorL1Distance (colorModel p a ell L) g+
        colorL1Distance (fun r z => g r z*colorFactor a ell N r z) h := by
  rw [colorModel_snoc]
  apply (colorL1Distance_triangle
    (fun r => (continuous_colorModel hp ha ell L r).mul (continuous_colorFactor ha ell N r))
    (fun r => (hg r).mul (continuous_colorFactor ha ell N r)) hh).trans
  apply add_le_add _ le_rfl
  apply colorL1Distance_mul_bound (fun r => continuous_colorModel hp ha ell L r) hg
    (fun r => continuous_colorFactor ha ell N r)
  intro r z
  rw [abs_of_nonneg (colorFactor_bounds ha3 he hs N r z).1]
  exact (colorFactor_bounds ha3 he hs N r z).2

lemma colorModel_initial_error {m k : ℕ} {p g : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (hg : ∀ r, Continuous (g r))
    {a : Fin m → UnitAddCircle → ℂ} (ha : ∀ r, Continuous (a r))
    (ha3 : ∀ r z, ‖a r z‖ ≤ 3) {ell : ℝ} (he : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (L : Fin k → ℤ) :
    colorL1Distance (colorModel p a ell L) (colorModel g a ell L) ≤
      2^k*colorL1Distance p g := by
  apply colorL1Distance_mul_bound hp hg
    (fun r => continuous_finsetProd _ (fun j _ => continuous_colorFactor ha ell (L j) r))
  intro r z
  have hh := colorModel_bounds (p := fun _ _ => 1) (by intros; norm_num) ha3 he hs L r z
  simp only [colorModel, one_mul] at hh
  rw [abs_of_nonneg hh.1]
  exact hh.2

lemma colorModel_eq_blockModelColors {m k : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (b : Fin m → ℂ) (q : UnitAddCircle → ℂ) (ell : ℝ) (L : Fin k → ℤ) :
    colorModel p (fun r z => b r-q z) ell L = blockModelColors p b q ell L := by
  funext r z
  unfold colorModel blockModelColors blockProduct
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold colorFactor blockFactor
  rw [fourier_neg,mul_comm (starRingEnd ℂ _) (b r-q z)]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma ColoredPair.physicalError_chart {R : Type} {C : ColoredState R} {N : ℕ}
    (s : ColoredPair C N) (f g : TripleTorus → ℂ) :
    physicalError (f ∘ s.chart) (g ∘ s.chart) = physicalError f g := by
  change physicalError ((f ∘ passageChart (s.transmit.H N)) ∘ passageChart (s.refresh.H s.n))
    ((g ∘ passageChart (s.transmit.H N)) ∘ passageChart (s.refresh.H s.n)) = _
  rw [ThreeTorus.physicalError_chart (s.refresh.Hcontinuous s.n).measurable,
    ThreeTorus.physicalError_chart (s.transmit.Hcontinuous N).measurable]

/-- A finite trace contains actual neutral--signal pairs, including their
smooth geometry and exact intermediate speeds. -/
public inductive ColoredPath {R : Type} (C : ColoredState R) :
    {k : ℕ} → (Fin k → ℤ) → ColoredState R → Equiv.Perm TripleTorus → Prop
  | nil : ColoredPath C (fun i => Fin.elim0 i) C (Equiv.refl TripleTorus)
  | snoc {k : ℕ} {L : Fin k → ℤ} {D : ColoredState R} {α : Equiv.Perm TripleTorus}
      (h : ColoredPath C L D α) {N : ℕ} (s : ColoredPair D N) :
      ColoredPath C (Fin.snoc L (N:ℤ)) s.output (α.trans s.chart)

namespace ColoredPath
variable {R : Type} {C D : ColoredState R} {k : ℕ} {L : Fin k → ℤ}
    {α : Equiv.Perm TripleTorus} (h : ColoredPath C L D α)
include h
lemma continuous : Continuous α := by
  induction h with
  | nil => exact continuous_id
  | snoc h s ih => exact s.chart_continuous.comp ih
lemma preserves : MeasurePreserving α tripleVolume tripleVolume := by
  induction h with
  | nil => exact MeasurePreserving.id tripleVolume
  | snoc h s ih => exact s.chart_preserves.comp ih
lemma physicalError_eq (f g : TripleTorus → ℂ) :
    physicalError (f ∘ α) (g ∘ α) = physicalError f g := by
  induction h generalizing f g with
  | nil => rfl
  | @snoc k L D α h N s ih =>
    change physicalError ((f ∘ s.chart) ∘ α) ((g ∘ s.chart) ∘ α) = _
    rw [ih,s.physicalError_chart]
end ColoredPath

lemma eventually_int_of_eventually_nat {P : ℤ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, P (n:ℤ)) : ∀ᶠ n : ℤ in atTop, P n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (b:ℤ)] with N hN
  have hN0 : 0 ≤ N := (Int.natCast_nonneg b).trans hN
  have hbN : b ≤ N.toNat := by omega
  simpa only [Int.toNat_of_nonneg hN0] using hb N.toNat hbN

end ThreeTorus
end
end

section
noncomputable section
open scoped BigOperators
namespace ThreeTorus

public def iterationError (t : ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)*2^k*t

lemma iterationError_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ iterationError t k := by
  unfold iterationError
  positivity

lemma iterationError_step {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    2*iterationError t k+t ≤ iterationError t (k+1) := by
  have hp : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hp ht
  unfold iterationError
  rw [pow_succ] at hh ⊢
  push_cast
  nlinarith

/-- Choices are uniform over the future actual packet states. -/
lemma finite_iteration_budget (n : ℕ) {M γ ε : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ)
    (hε : 0 < ε) :
    ∃ t ω U : ℝ, 0 < t ∧ 0 < ω ∧ 0 < U ∧ iterationError t n < ε ∧
      (∀ k ≤ n, M*2^k+iterationError t k ≤ U) ∧
      ∀ k ≤ n, 2*γ*(((k:ℝ)+1)*ω)*U ≤ t/2 := by
  let v : ℝ := ((n:ℝ)+1)*2^n
  have hv : 0 < v := by dsimp [v]; positivity
  let t := ε/(2*v)
  have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hv)
  have htEq : v*t = ε/2 := by dsimp [t]; field_simp
  let U := 2^n*(M+((n:ℝ)+1)*t)+1
  have hU : 0 < U := by dsimp [U]; positivity
  let ω := (t/2)/(2*γ*((n:ℝ)+1)*(U+1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  refine ⟨t,ω,U,ht,hω,hU,?_,?_,?_⟩
  · change v*t < ε
    rw [htEq]
    linarith
  · intro k hk
    have hk' : (k:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hk
    have hp : (2:ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) hk
    have h1 := mul_le_mul_of_nonneg_left hp hM
    have h2 : ((k:ℝ)+1)*2^k*t ≤ ((n:ℝ)+1)*2^n*t := by gcongr
    dsimp [iterationError,U]
    nlinarith
  · intro k hk
    have hk' : (k:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hk
    calc
      _ ≤ 2*γ*(((n:ℝ)+1)*ω)*(U+1) := by gcongr; linarith
      _ = t/2 := by
        dsimp [ω]
        have hn : (n:ℝ)+1 ≠ 0 := by positivity
        have hU' : U+1 ≠ 0 := by positivity
        field_simp

lemma finite_color_tolerance (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ e : ℝ, 0 < e ∧ e ≤ t/2 ∧ (m:ℝ)*e < t/2 := by
  have hm : 0 < (m:ℝ)+1 := by positivity
  let e := (t/2)/((m:ℝ)+1)
  have he : 0 < e := div_pos (half_pos ht) hm
  have heq : e*((m:ℝ)+1) = t/2 := div_mul_cancel₀ _ (ne_of_gt hm)
  refine ⟨e,he,?_,?_⟩
  · have h := mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) he.le
    nlinarith
  · nlinarith

end ThreeTorus
end
end

section

/-! Concrete finite colored iteration. The cofinal-frequency tree is built
from actual neutral--signal pairs. The error budget is fixed before the
initial anchor state and before any future packet index type is known. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public def ColoredSignalRealizes (b D : ℝ) (d : ℝ → ℂ) (γ ell : ℝ) : Prop :=
  ∀ (R : Type) [DecidableEq R], ∀ (C : ColoredState R),
    ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
    ∀ (a : R → UnitAddCircle → ℂ), (∀ r, Continuous (a r)) →
    ∀ ω : ℝ, 0 ≤ ω → C.Matches d a ω →
    ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∀ᶠ N : ℕ in atTop, ∃ s : ColoredPair C N, s.Tracks η ∧ ∀ r,
      physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε ∧
      (∫ z, |s.output.density r z-C.density r z*colorFactor a ell (N:ℤ) r z| ∂phaseHaar) <
        2*γ*ω*(∫ z, C.density r z ∂phaseHaar)+ε

/-- The interface is discharged by the actual geometric construction. -/
theorem exists_concrete_colored_signal {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ColoredSignalRealizes b D d γ (refreshedStrength (signalPrimeProduct L) γ) :=
  exists_colored_signal hb hbD hd hdc hdr hd0 hds

/-- Fixed data and a small coefficient tolerance first; the threshold tree is
chosen on the actual initial state; ALL diagonals above that tree are realized
with small product-model and physical errors. No independence of the diagonal,
modeled next state, or unproved packet producer is used. -/
theorem ColoredSignalRealizes.iterate {b D γ ell : ℝ} {d : ℝ → ℂ}
    (hsignal : ColoredSignalRealizes b D d γ ell)
    (hd : Continuous d) (hdc : HasCompactSupport d) (hγ : 0 < γ)
    (hell : 0 ≤ ell) (hells : 6*ell ≤ 1)
    (m n : ℕ) (a : Fin m → UnitAddCircle → ℂ)
    (ha : ∀ r, Continuous (a r)) (ha3 : ∀ r z, ‖a r z‖ ≤ 3)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ C : ColoredState (Fin m),
      colorMass C.density ≤ M → ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      C.Matches d a ω →
      ∃ B : (j : ℕ) → (Fin j → ℤ) → ℤ, ∀ L : Fin n → ℤ,
        (∀ j : Fin n, B j (fun i => L ⟨i.val,i.isLt.trans j.isLt⟩) < L j) →
        ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
          ColoredPath C L E α ∧
          colorL1Distance (colorModel C.density a ell L) E.density < ε ∧
          (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
          ∃ μ : ℝ, 0 < μ ∧ E.InBand b D μ ∧ E.Matches d a (((n:ℝ)+1)*ω) := by
  classical
  obtain ⟨t,ω,U,ht,hω,hU,hfinal,hmassBound,hsubstitution⟩ := finite_iteration_budget n hM hγ hε
  obtain ⟨e,he,het,hem⟩ := finite_color_tolerance m ht
  refine ⟨ω,hω,?_⟩
  intro C hmass margin hmargin hband hmatch
  let Reach (k : ℕ) (L : Fin k → ℤ) : Prop :=
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus, ∃ μ : ℝ,
      0 < μ ∧ ColoredPath C L E α ∧ E.InBand b D μ ∧
      E.Matches d a (((k:ℝ)+1)*ω) ∧
      colorL1Distance (colorModel C.density a ell L) E.density ≤ iterationError t k ∧
      ∀ r, physicalError (C.vector r) (E.vector r ∘ α) ≤ iterationError t k
  have hzero : Reach 0 (fun i => Fin.elim0 i) := by
    refine ⟨C,Equiv.refl _,margin,hmargin,ColoredPath.nil,hband,?_,?_,?_⟩
    · simpa using hmatch
    · rw [colorModel_zero]
      simpa [colorL1Distance,iterationError] using ht.le
    · intro r
      simpa [physicalError,iterationError] using ht.le
  have hstep : ∀ k (L : Fin k → ℤ), k < n → Reach k L →
      ∀ᶠ N : ℤ in atTop, Reach (k+1) (Fin.snoc L N) := by
    intro k L hk hreach
    obtain ⟨E,α,μ,hμ,hpath,hbandE,hmatchE,herror,hphysical⟩ := hreach
    have hmassE : colorMass E.density ≤ U := by
      have hmodel := colorModel_mass_bound C.density_continuous C.density_nonneg ha ha3 hell hells L
      have hbase := mul_le_mul_of_nonneg_right hmass (show (0:ℝ) ≤ 2^k by positivity)
      exact (colorMass_le_add_distance
        (continuous_colorModel C.density_continuous ha ell L) E.density_continuous).trans
        ((add_le_add (hmodel.trans hbase) herror).trans (hmassBound k hk.le))
    obtain ⟨η₀,hη₀,hcoeff⟩ := core_coefficient_drift_budget E.packets hd hdc
      (fun i => a (E.color i)) (fun i => ha (E.color i)) hω hmatchE
    let η := min η₀ (μ/2)
    have hη : 0 < η := lt_min hη₀ (half_pos hμ)
    have hωk : 0 ≤ ((k:ℝ)+1)*ω := by positivity
    have hready := hsignal (Fin m) E μ hμ hbandE a ha (((k:ℝ)+1)*ω) hωk hmatchE e η he hη
    apply eventually_int_of_eventually_nat
    filter_upwards [hready] with N hN
    obtain ⟨s,htrack,hcolor⟩ := hN
    have hbandNext : s.output.InBand b D (μ/2) :=
      htrack.band_margin hbandE (min_le_right _ _)
    have hcoeffNext : s.output.Matches d a ((((k+1:ℕ):ℝ)+1)*ω) := by
      intro i y _hy
      have hh := hcoeff _ s.final (Sigma.fst ∘ Sigma.fst) s.output.scale
        (htrack.mono (min_le_left _ _)) i y
      change ‖d ((s.final.m i:ℝ)/s.output.scale)-
        a (E.color ((Sigma.fst ∘ Sigma.fst) i))
          ((s.final.m i:ℝ)*s.final.V y:UnitAddCircle)‖ ≤ _
      have heq : ((((k+1:ℕ):ℝ)+1)*ω) = ((k:ℝ)+1)*ω+ω := by push_cast; ring
      rw [heq]
      exact hh
    have hdensityStep : colorL1Distance
        (fun r z => E.density r z*colorFactor a ell (N:ℤ) r z) s.output.density ≤ t := by
      rw [colorL1Distance_symm]
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ => (hcolor r).2.le)
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      change colorL1Distance s.output.density
        (fun r z => E.density r z*colorFactor a ell (N:ℤ) r z) ≤
          2*γ*(((k:ℝ)+1)*ω)*colorMass E.density+(m:ℝ)*e at hh
      have hb := mul_le_mul_of_nonneg_left hmassE (show 0 ≤ 2*γ*(((k:ℝ)+1)*ω) by positivity)
      have hs := hsubstitution k hk.le
      linarith
    refine ⟨s.output,α.trans s.chart,μ/2,half_pos hμ,hpath.snoc s,hbandNext,hcoeffNext,?_,?_⟩
    · have hh := colorModel_step_error C.density_continuous E.density_continuous
        s.output.density_continuous ha ha3 hell hells L (N:ℤ)
      have hs := iterationError_step ht.le k
      linarith
    · intro r
      have htwo := hpath.physicalError_eq (E.vector r) (s.output.vector r ∘ s.chart)
      have hh := physicalError_triangle (C.vector_continuous r)
        ((E.vector_continuous r).comp hpath.continuous)
        ((s.output.vector_continuous r).comp (s.chart_continuous.comp hpath.continuous))
      change physicalError (C.vector r) (s.output.vector r ∘ (α.trans s.chart)) ≤
        2*physicalError (C.vector r) (E.vector r ∘ α)+
          2*physicalError (E.vector r ∘ α) ((s.output.vector r ∘ s.chart) ∘ α) at hh
      rw [htwo] at hh
      have hs := iterationError_step ht.le k
      have hp := hphysical r
      have hp' := (hcolor r).1
      linarith
  obtain ⟨B,hB⟩ := finite_frequency_tree Reach hzero hstep
  refine ⟨B,?_⟩
  intro L hL
  obtain ⟨E,α,μ,hμ,hpath,hbandE,hmatchE,herr,hphys⟩ := hB L hL
  exact ⟨E,α,hpath,herr.trans_lt hfinal,fun r => (hphys r).trans_lt hfinal,
    μ,hμ,hbandE,hmatchE⟩

end ThreeTorus
end
end

section

/-! The fixed pre-anchor model tests are achieved by the actual packet family
constructed along a dependent finite path. This does not assume independent
phases for the realized packets. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma colorMass_eq_integral_total {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) :
    colorMass p = ∫ z, blockTotal p z ∂phaseHaar := by
  unfold colorMass blockTotal
  rw [integral_finsetSum]
  intro r _
  exact continuous_circle_integrable (hp r)

/-- Accuracy requirements for the actual anchor are fixed BEFORE that anchor
is made. Given any such actual anchor, the two block tests are achieved on one
actual endpoint of a sequence of neutral/signal pairs. -/
theorem ColoredSignalRealizes.block {b D γ ell : ℝ} {d : ℝ → ℂ}
    (hsignal : ColoredSignalRealizes b D d γ ell)
    (hdc : Continuous d) (hds : HasCompactSupport d) (hγ : 0 < γ)
    {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (tags : Fin m → ℂ)
    (htags : ∀ r, ‖tags r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : Continuous A) (k : ℕ)
    {delta nu ε : ℝ} (hell : 0 < ell) (hells : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p tags z-q z‖^2 ∂phaseHaar) ≤ delta)
    (hnu : 0 < nu) (hε : 0 < ε) :
    ∃ e ω : ℝ, 0 < e ∧ 0 < ω ∧
      ∀ C : ColoredState (Fin m), colorL1Distance p C.density ≤ e →
      ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      C.Matches d (fun r z => tags r-q z) ω →
      ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
        ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
          ColoredPath C L E α ∧
          (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
          ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-nu ≤
            ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
          ((∑ r, ∫ z, E.density r z*
            ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
            (∫ z, blockPreviousError p tags A k z ∂phaseHaar)+4/delta+nu) := by
  obtain ⟨e0,he0,htests⟩ := block_diagonal_transfer hp hc tags htags hq hqB hA k
    hell hells hd hd1 hn0 hn1 hmass hcenter hnu
  let a : Fin m → UnitAddCircle → ℂ := fun r z => tags r-q z
  have ha : ∀ r, Continuous (a r) := fun r => continuous_const.sub hq
  have ha3 : ∀ r z, ‖a r z‖ ≤ 3 := fun r z =>
    (norm_sub_le _ _).trans (by linarith [htags r,hqB z])
  obtain ⟨ω,hω,hiteration⟩ := hsignal.iterate hdc hds hγ hell.le hells m n a ha ha3
    (M := 3) (by norm_num) (lt_min (half_pos he0) hε)
  let e : ℝ := min 1 (e0/(2*2^n))
  have he : 0 < e := lt_min zero_lt_one (div_pos he0 (by positivity))
  refine ⟨e,ω,he,hω,?_⟩
  intro C hclose margin hmargin hband hmatch
  have hmassC : colorMass C.density ≤ 3 := by
    have h0 := colorMass_le_add_distance hc C.density_continuous
    rw [colorMass_eq_integral_total hc] at h0
    have he1 : e ≤ 1 := min_le_left _ _
    linarith
  obtain ⟨B,hB⟩ := hiteration C hmassC margin hmargin hband hmatch
  obtain ⟨L,hL,hLB,htest⟩ := htests B
  obtain ⟨E,α,hpath,hdensity,hphysical,_hend⟩ := hB L hLB
  have hinitial := colorModel_initial_error hc C.density_continuous ha ha3 hell.le hells L
  have hsmall : 2^n*colorL1Distance p C.density ≤ e0/2 := by
    have he2 : e ≤ e0/(2*2^n) := min_le_right _ _
    have hprod := (le_div_iff₀ (show (0:ℝ) < 2*2^n by positivity)).1 (hclose.trans he2)
    nlinarith
  have hmodels := colorL1Distance_triangle (continuous_colorModel hc ha ell L)
    (continuous_colorModel C.density_continuous ha ell L) E.density_continuous
  have herr : colorL1Distance (blockModelColors p tags q ell L) E.density ≤ e0 := by
    rw [← colorModel_eq_blockModelColors]
    change colorL1Distance (colorModel p a ell L) E.density ≤ e0
    have hi := hinitial.trans hsmall
    have hd' := lt_of_lt_of_le hdensity (min_le_left (e0/2) ε)
    linarith
  obtain ⟨hsqrt,hpred⟩ := htest E.density E.density_continuous E.density_nonneg herr
  exact ⟨L,hL,E,α,hpath,(fun r => (hphysical r).trans_le (min_le_right _ _)),hsqrt,hpred⟩

end ThreeTorus
end
end

section

/-! The pre-anchor smooth signal is chosen before the anchor integer and
before its accuracy tolerances. This is source 04, the band-function step. -/
noncomputable section
open Set Function Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Smooth interpolation near a finite pairwise disjoint compact family off
zero, with the exact reflection required by the real signal law. -/
theorem exists_symmetric_anchor_band {ι : Type*} [Fintype ι]
    (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K)) (h0 : ∀ i, 0 ∉ K i)
    (τ : ι → ι) (hKr : ∀ i x, x ∈ K i → -x ∈ K (τ i))
    (b : ι → ℂ) (hbr : ∀ i, b (τ i) = conj (b i))
    {q : UnitAddCircle → ℂ}
    (hqs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)))
    (hqr : ∀ z, q (-z) = conj (q z)) :
    ∃ d : ℝ → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d ∧ HasCompactSupport d ∧
      d 0 = 0 ∧ (∀ x, d (-x) = conj (d x)) ∧
      ∀ i x, x ∈ K i → d =ᶠ[𝓝 x] (fun y => b i-q (y:UnitAddCircle)) := by
  classical
  obtain ⟨χ,hχ,hχd⟩ := finite_disjoint_frequency_cutoffs K (fun _ => ({0}:Set ℝ)ᶜ)
    hK (fun _ => isOpen_compl_singleton) (fun i x hx he => h0 i (he ▸ hx)) hdisj
  let f (x : ℝ) : ℂ := ∑ i, (χ i x:ℂ)*(b i-q (x:UnitAddCircle))
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    ContDiff.sum (fun i _ => (Complex.ofRealCLM.contDiff.comp (hχ i).1).mul (contDiff_const.sub hqs))
  have hfc : HasCompactSupport f := by
    have hh i : HasCompactSupport (fun x => (χ i x:ℂ)*(b i-q (x:UnitAddCircle))) :=
      ((hχ i).2.1.comp_left (show ((0:ℝ):ℂ) = 0 from rfl)).mul_right
    have he : f = ∑ i, (fun x => (χ i x:ℂ)*(b i-q (x:UnitAddCircle))) := by
      funext x
      simp only [f,Finset.sum_apply]
    rw [he]
    exact HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hh i)
  have hf0 : f 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hc0 : χ i 0 = 0 := by
      by_contra hn
      exact (hχ i).2.2.1 (subset_tsupport _ hn) rfl
    simp only [hc0,Complex.ofReal_zero,zero_mul]
  have hflocal i x (hx : x ∈ K i) : f =ᶠ[𝓝 x] (fun y => b i-q (y:UnitAddCircle)) := by
    filter_upwards [(hχ i).2.2.2.2 x hx] with y hy
    unfold f
    rw [Finset.sum_eq_single i]
    · simp only [Pi.one_apply] at hy
      rw [hy,Complex.ofReal_one,one_mul]
    · intro j _ hji
      have hz : χ j y = 0 := by
        by_contra hn
        have hi : χ i y ≠ 0 := by rw [hy]; exact one_ne_zero
        exact Set.disjoint_left.mp (hχd hji) (subset_tsupport _ hn) (subset_tsupport _ hi)
      rw [hz,Complex.ofReal_zero,zero_mul]
    · simp
  let d (x : ℝ) := (f x+conj (f (-x)))/2
  have hds : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d :=
    (hfs.add (Complex.conjCLE.contDiff.comp (hfs.comp contDiff_neg))).div_const _
  have hdc : HasCompactSupport d := by
    have hh : HasCompactSupport (fun x : ℝ => conj (f (-x))) :=
      (hfc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
    exact (hfc.add hh).mul_right
  refine ⟨d,hds,hdc,by simp [d,hf0],?_,?_⟩
  · intro x
    simp only [d,neg_neg,map_div₀,map_add,starRingEnd_self_apply,map_ofNat]
    ring
  · intro i x hx
    have h₂ := (hflocal (τ i) (-x) (hKr i x hx)).comp_tendsto (continuous_neg.tendsto x)
    filter_upwards [hflocal i x hx,h₂] with y hy hz
    simp only [Function.comp_apply] at hz
    dsimp only [d] at *
    rw [hy,hz,hbr,AddCircle.coe_neg,hqr]
    simp only [map_sub,starRingEnd_self_apply]
    ring

end ThreeTorus
end
end

section

/-! Uniform open room for actual anchors, and their exact temporal deviation.
These bounds do not take a model density or a later passage as input. -/
noncomputable section
open Set Function Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma finite_positive_lower {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) : ∃ e : ℝ, 0 < e ∧ ∀ i, e ≤ a i := by
  classical
  have hh : ∀ s : Finset ι, ∃ e : ℝ, 0 < e ∧ ∀ i ∈ s, e ≤ a i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨e,he,hs⟩ := ih
      refine ⟨min e (a i),lt_min he (ha i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs j hj)
  obtain ⟨e,he,hs⟩ := hh Finset.univ
  exact ⟨e,he,fun i => hs i (Finset.mem_univ _)⟩

/-- A single positive enlargement works for every compact frequency image.
The band bounds also contain the entire compact signal support. -/
theorem anchor_uniform_room {ι : Type*} [Fintype ι]
    (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i)) (h0 : ∀ i, 0 ∉ K i)
    {d : ℝ → ℂ} (hdc : HasCompactSupport d)
    (a : ι → ℝ → ℂ) (hl : ∀ i x, x ∈ K i → d =ᶠ[𝓝 x] a i) :
    ∃ b D μ τ : ℝ, 0 < b ∧ b < D ∧ 0 < μ ∧ 0 < τ ∧
      support d ⊆ Icc (-D) D ∧
      ∀ i x, x ∈ K i → ∀ y, |y-x| < τ →
        d y = a i y ∧ b+μ ≤ |y| ∧ |y| ≤ D-μ := by
  classical
  let E := ⋃ i, K i
  have hEc : IsCompact E := isCompact_iUnion hK
  have hE0 : E ⊆ ({0}:Set ℝ)ᶜ := by
    intro x hx hzero
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact h0 i (hzero ▸ hi)
  obtain ⟨r,hr,hroom⟩ := hEc.exists_thickening_subset_open isOpen_compl_singleton hE0
  have hlow i x (hx : x ∈ K i) : r ≤ |x| := by
    by_contra h
    have hh : (0:ℝ) ∈ Metric.thickening r E := Metric.mem_thickening_iff.mpr
      ⟨x,mem_iUnion.mpr ⟨i,hx⟩,by simpa only [dist_zero_left,Real.norm_eq_abs] using lt_of_not_ge h⟩
    exact hroom hh rfl
  have hlocal i : K i ⊆ interior {x | d x = a i x} := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (hl i x hx)
  choose t ht hsub using fun i => (hK i).exists_thickening_subset_open isOpen_interior (hlocal i)
  obtain ⟨t₀,ht₀,htall⟩ := finite_positive_lower t ht
  obtain ⟨M,hM⟩ := (hEc.union hdc).isBounded.exists_norm_le
  let R := max M 0
  let τ := min t₀ (min (r/4) (1/2))
  have hτ : 0 < τ := lt_min ht₀ (lt_min (by positivity) (by norm_num))
  refine ⟨r/4,R+r+2,r/4,τ,by positivity,by dsimp [R]; linarith [le_max_right M 0],
    by positivity,hτ,?_,?_⟩
  · intro x hx
    have hb : |x| ≤ R := (hM x (Or.inr (subset_tsupport d hx))).trans (le_max_left _ _)
    have ha := abs_le.mp hb
    dsimp [R] at *
    constructor <;> linarith
  · intro i x hx y hxy
    have he : y ∈ Metric.thickening (t i) (K i) := Metric.mem_thickening_iff.mpr
      ⟨x,hx,by simpa only [Real.dist_eq] using hxy.trans_le ((min_le_left _ _).trans (htall i))⟩
    have hyx : |y-x| < r/4 := hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hyx' : |y-x| < 1/2 := hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hxlo := hlow i x hx
    have hxhi : |x| ≤ R := (hM x (Or.inl (mem_iUnion.mpr ⟨i,hx⟩))).trans (le_max_left _ _)
    have hlower := (abs_le.mp (abs_abs_sub_abs_le_abs_sub y x)).1
    have hupper := (abs_le.mp (abs_abs_sub_abs_le_abs_sub y x)).2
    have heq : y ∈ {x | d x = a i x} := interior_subset (hsub i he)
    refine ⟨heq,?_,?_⟩ <;> dsimp [R] at * <;> linarith

lemma anchor_temporal_deviation {j : ℤ} {n : ℕ} (hn : 0 < n) (J : ℝ)
    {D R : ℝ} (hj : |(j:ℝ)/(n:ℝ)| ≤ D) (hJ : |J| ≤ R) :
    dist ((j:ℝ)*((1+J/(n:ℝ))/(n:ℝ)):UnitAddCircle) ((j:ℝ)/(n:ℝ):UnitAddCircle) ≤ D*R/(n:ℝ) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ |(j:ℝ)*((1+J/(n:ℝ))/(n:ℝ))-(j:ℝ)/(n:ℝ)| := circle_dist_le_real _ _
    _ = |(j:ℝ)/(n:ℝ)| *|J|/(n:ℝ) := by
      have he : (j:ℝ)*((1+J/(n:ℝ))/(n:ℝ))-(j:ℝ)/(n:ℝ) = ((j:ℝ)/(n:ℝ))*J/(n:ℝ) := by ring
      rw [he,abs_div,abs_mul,abs_of_pos hnR]
    _ ≤ D*R/(n:ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul hj hJ (abs_nonneg _) ((abs_nonneg _).trans hj)) hnR.le

/-- Coefficient substitution on EVERY new speed point (not only a nonzero
spectral-density set). This is what the next real packet passage needs. -/
theorem anchor_coefficient_budget {ι : Type*} [Fintype ι]
    {q : UnitAddCircle → ℂ} (hq : Continuous q)
    {d : ℝ → ℂ} (a : ι → ℂ) {D ω : ℝ} (hω : 0 < ω) :
    ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ (j : ℤ) (i : ι) (J : ℝ), |(j:ℝ)/(n:ℝ)| ≤ D → |J| ≤ R →
        d ((j:ℝ)/(n:ℝ)) = a i-q ((j:ℝ)/(n:ℝ):UnitAddCircle) →
        ‖d ((j:ℝ)/(n:ℝ))-(a i-q ((j:ℝ)*((1+J/(n:ℝ))/(n:ℝ)):UnitAddCircle))‖ < ω := by
  obtain ⟨η,hη,hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hq) ω hω
  intro R
  have ht : ∀ᶠ n : ℕ in atTop, D*R/(n:ℝ) < η :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hη))
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n hn hnp
  refine ⟨hnp,?_⟩
  intro j i J hj hJ he
  rw [he]
  have hh := hU ((anchor_temporal_deviation hnp J hj hJ).trans_lt hn)
  rw [dist_eq_norm] at hh
  convert hh using 1
  congr 1
  ring

end ThreeTorus
end
end

section

/-! The correctly ordered anchor constructs the literal finite output state,
with coefficient matching valid on every next packet core. -/
noncomputable section
open Set Function Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Carrier first; signal, band and all block tolerances afterwards; anchor
integer last and still arbitrarily large. No modeled next densities occur. -/
theorem eventually_anchor_state {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent) :
    ∀ᶠ c : ℕ in atTop,
      ∀ (d : ℝ → ℂ) (q : UnitAddCircle → ℂ) (a : ι → ℂ), Continuous q →
      ∀ b D margin τ : ℝ, 0 < τ →
      (∀ i x, x ∈ F.core i → ∀ s,
        |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ →
        d s = a i-q (s:UnitAddCircle) ∧ b+margin ≤ |s| ∧ |s| ≤ D-margin) →
      ∀ ε ω κ : ℝ, 0 < ε → 0 < ω → 0 < κ →
      ∃ g : PassageGeometryFamily F.V, g.c = c ∧
      ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
        0 < δ ∧ δ < κ ∧ 0 < L ∧ g.J₀ = neutralJitterReal cut L 0 ∧
      ∃ S : ℕ → ι → Finset ℤ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z| ∂phaseHaar) < ε) ∧
          (∀ i, b+margin ≤ |(G.m i:ℝ)/n| ∧ |(G.m i:ℝ)/n| ≤ D-margin) ∧
          ∀ i y, ‖d ((G.m i:ℝ)/n)-
            (a i.1-q ((G.m i:ℝ)*G.V y:UnitAddCircle))‖ < ω := by
  filter_upwards [eventually_neutral_anchor_family F hi hmod] with c hc
  intro d q a hq b D margin τ hτ hroom ε ω κ hε hω hκ
  obtain ⟨hcp,δ,cut,L,χ,Δ,H,hδ,_hδ',hδκ,hL,hχ,_hχd,hΔ,hΔt,hHc,hHe,
    hgeo,hgraph,hlimit,S,_hSd,hS,hgood⟩ := hc 1 (by norm_num) ε τ κ hε hτ hκ
  let g : PassageGeometryFamily F.V :=
    ⟨c,hcp,Δ,H,neutralJitter cut L 0,neutralJitterReal cut L 0,(fun _ => rfl),
      continuous_neutralJitter cut L 0,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit⟩
  obtain ⟨R,_hR,hRJ⟩ := periodic_real_bound (neutralJitterReal_smooth cut L 0).continuous
    (neutralJitterReal_periodic cut L 0)
  have hbudget := anchor_coefficient_budget (d := d) (D := D-margin) hq a hω R
  refine ⟨g,rfl,δ,cut,L,hδ,hδκ,hL,rfl,S,?_⟩
  filter_upwards [hgood,hbudget] with n hn hnω
  obtain ⟨hnp,haul,G,hGi,hGmod,hGV,hGm,hGA,_hGden,hgroup⟩ := hn
  have hloc (i : PassageOutputIndex (S n)) :
      d ((G.m i:ℝ)/n) = a i.1-q (((G.m i:ℝ)/(n:ℝ)):UnitAddCircle) ∧
      b+margin ≤ |(G.m i:ℝ)/n| ∧ |(G.m i:ℝ)/n| ≤ D-margin := by
    obtain ⟨x,hx,hx'⟩ := (hχ i.1).2.2.2.2 _
      (subset_tsupport _ ((hS n hnp i.1 _).mp i.2.property))
    rw [hGm]
    exact hroom i.1 x hx _ hx'
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,?_,fun i => (hloc i).2,?_⟩
  · intro i
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) (fun i s _ => χ i s)
      H n hGm hGA i
    have hp : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i) (S n i) n =
        outputDensity G i := by
      have hh := hgroup i (fun _ => True)
      change _ = fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z
      simpa only [Finset.filter_true,ite_true] using hh
    have hh := haul i
    dsimp only at hh
    rw [← hv,hp] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro i y
    rw [hGV]
    exact hnω.2 (G.m i) i.1 (neutralJitterReal cut L 0 y) (hloc i).2.2 (hRJ y) (hloc i).1

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma colorVector_output {ι R : Type*} [Fintype ι] [DecidableEq R]
    {S : ι → Finset ℤ} (G : PassagePackets (PassageOutputIndex S))
    (c : ι → R) (r : R) (x : TripleTorus) :
    colorVector G (c ∘ Sigma.fst) r x =
      ∑ i, if c i = r then outputVector G i x else 0 := by
  unfold colorVector outputVector
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = r
  · simp only [Function.comp_apply,h,ite_true]
  · simp only [Function.comp_apply,h,ite_false,Finset.sum_const_zero]

lemma colorDensity_output {ι R : Type*} [Fintype ι] [DecidableEq R]
    {S : ι → Finset ℤ} (G : PassagePackets (PassageOutputIndex S))
    (c : ι → R) (r : R) (z : UnitAddCircle) :
    colorDensity G (c ∘ Sigma.fst) r z =
      ∑ i, if c i = r then outputDensity G i z else 0 := by
  unfold colorDensity outputDensity
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = r
  · simp only [Function.comp_apply,h,ite_true]
  · simp only [Function.comp_apply,h,ite_false,Finset.sum_const_zero]

public structure ColoredAnchor {R : Type} (C : ColoredState R) (n : ℕ) where
  geometry : PassageGeometryFamily C.packets.V
  indices : C.Index → Finset ℤ
  n_pos : 0 < n
  final : PassagePackets (PassageOutputIndex indices)
  final_injective : Injective final.m
  final_spare : final.SpareIndependent
  final_speed : final.V = fun x => (1+geometry.J₀ x/n)/n
  final_index : ∀ i, final.m i = i.2.val

namespace ColoredAnchor
variable {R : Type} {C : ColoredState R} {n : ℕ} (s : ColoredAnchor C n)
public def output : ColoredState R where
  Index := PassageOutputIndex s.indices
  finite := inferInstance
  packets := s.final
  injective := s.final_injective
  spare := s.final_spare
  color := C.color ∘ Sigma.fst
  scale := n
  scale_pos := by exact_mod_cast s.n_pos

public def chart : Equiv.Perm TripleTorus := passageChart (s.geometry.H n)
lemma chart_continuous : Continuous s.chart := continuous_passageChart (s.geometry.Hcontinuous n)
lemma chart_preserves : MeasurePreserving s.chart tripleVolume tripleVolume :=
  measurePreserving_passageChart (s.geometry.Hcontinuous n).measurable
end ColoredAnchor

/-- The carrier precedes the block signal and every block accuracy requirement.
The output retains the literal actual geometry and finite amplitudes. -/
theorem eventually_colored_anchor {m : ℕ} (C : ColoredState (Fin m)) :
    ∀ᶠ c : ℕ in atTop,
      ∀ (d : ℝ → ℂ) (q : UnitAddCircle → ℂ) (tags : Fin m → ℂ), Continuous q →
      ∀ b D margin τ : ℝ, 0 < τ →
      (∀ i x, x ∈ C.packets.core i → ∀ s,
        |s-(C.packets.m i:ℝ)*((c:ℝ)+C.packets.V x)| < τ →
        d s = tags (C.color i)-q (s:UnitAddCircle) ∧ b+margin ≤ |s| ∧ |s| ≤ D-margin) →
      ∀ ε e ω κ : ℝ, 0 < ε → 0 < e → 0 < ω → 0 < κ →
      ∀ᶠ n : ℕ in atTop, ∃ s : ColoredAnchor C n,
        s.geometry.c = c ∧
        (∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ K : ℝ,
          0 < δ ∧ δ < κ ∧ 0 < K ∧ s.geometry.J₀ = neutralJitterReal cut K 0) ∧
        (∀ r, physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε) ∧
        colorL1Distance C.density s.output.density < e ∧
        s.output.InBand b D margin ∧
        s.output.Matches d (fun r z => tags r-q z) ω := by
  classical
  filter_upwards [eventually_anchor_state C.packets C.injective C.spare] with c hc
  intro d q tags hq b D margin τ hτ hroom ε e ω κ hε he hω hκ
  let K : ℝ := Fintype.card C.Index
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let e' : ℝ := min (ε/(K^2+1)) (e/((m:ℝ)*K+1))
  have he' : 0 < e' := lt_min (div_pos hε (by positivity)) (div_pos he (by positivity))
  have hphysicalBudget : K^2*e' < ε := by
    have he1 : e' ≤ ε/(K^2+1) := min_le_left _ _
    have hp := (le_div_iff₀ (show 0 < K^2+1 by positivity)).1 he1
    nlinarith
  have hdensityBudget : (m:ℝ)*K*e' < e := by
    have he1 : e' ≤ e/((m:ℝ)*K+1) := min_le_right _ _
    have hp := (le_div_iff₀ (show 0 < (m:ℝ)*K+1 by positivity)).1 he1
    nlinarith
  obtain ⟨g,hgc,δ,cut,L,hδ,hδκ,hL,hgJ,S,hready⟩ := hc d q (tags ∘ C.color) hq
    b D margin τ hτ hroom e' ω κ he' hω hκ
  filter_upwards [hready] with n hn
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,herror,hband,hmatch⟩ := hn
  let s : ColoredAnchor C n := ⟨g,S n,hnp,G,hGi,hGmod,hGV,hGm⟩
  refine ⟨s,hgc,⟨δ,cut,L,hδ,hδκ,hL,hgJ⟩,?_,?_,hband,?_⟩
  · intro r
    have hh := colored_physical_bound
      (fun i => continuous_packet (C.packets.continuous_amplitude i))
      (fun i => (continuous_outputVector G i).comp (continuous_passageChart (g.Hcontinuous n)))
      C.color r he'.le (fun i => (herror i).1.le) hphysicalBudget
    change physicalError (C.vector r) _ < ε at hh
    have heq : (s.output.vector r ∘ s.chart) =
        (fun x => ∑ i, if C.color i = r then outputVector G i (passageChart (g.H n) x) else 0) := by
      funext x
      exact colorVector_output G C.color r _
    rw [heq]
    exact hh
  · have hcolor r : (∫ z, |C.density r z-s.output.density r z| ∂phaseHaar) ≤ K*e' := by
      have hh := colored_density_bound
        (fun i => continuous_outputDensity G i) C.packets.density_continuous C.color r
        (fun _ => 0) (γ := 0) (ω := 0) he'.le (fun i => by simpa using (herror i).2.le)
      simp only [zero_mul,zero_add] at hh
      have heq : (fun z => ∑ i, if C.color i = r then outputDensity G i z else 0) =
          s.output.density r := by
        funext z
        exact (colorDensity_output G C.color r z).symm
      change (∫ z, |(fun z => ∑ i, if C.color i = r then outputDensity G i z else 0) z-
        C.density r z| ∂phaseHaar) ≤ K*e' at hh
      rw [heq] at hh
      simpa only [abs_sub_comm] using hh
    apply (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hcolor r)).trans_lt
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hdensityBudget
  · intro i y _hy
    exact (hmatch i y).le

end ThreeTorus
end
end

section

/-! A complete pre-anchor-to-endpoint actual block construction. This is the
connected geometric/analytic core; symmetry propagation and global smooth
neighborhood budgeting are separate remaining obligations for prediction. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma exists_block_length {ell delta : ℝ} (he : 0 < ell) (hd : 0 < delta)
    (hes : ell^2 ≤ delta/2) :
    ∃ n : ℕ, 0 < n ∧ delta/2 ≤ (n:ℝ)*ell^2 ∧ (n:ℝ)*ell^2 ≤ delta := by
  let n := ⌊delta/ell^2⌋₊
  have hsq : 0 < ell^2 := sq_pos_of_pos he
  have hu : (n:ℝ)*ell^2 ≤ delta :=
    (le_div_iff₀ hsq).mp (Nat.floor_le (by positivity))
  have hl : delta < ((n:ℝ)+1)*ell^2 :=
    (div_lt_iff₀ hsq).mp (Nat.lt_floor_add_one (delta/ell^2))
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    simp only [hz,Nat.cast_zero,zero_add,one_mul] at hl
    linarith
  exact ⟨n,hn,by nlinarith,hu⟩

/-- All signal parameters and tolerances are fixed before the anchor. The
endpoint is a genuine actual state linked by its anchor and finite passage
path, and satisfies both prescribed source block inequalities. The input
reflection hypotheses are the ordinary packet reality conditions needed to
construct the real-symmetric band signal. -/
theorem actual_block_of_center {m : ℕ} (C : ColoredState (Fin m))
    (τ : C.Index → C.Index)
    (hmr : ∀ i, C.packets.m (τ i) = -C.packets.m i)
    (hcore : ∀ i, C.packets.core i ⊆ C.packets.core (τ i))
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htr : ∀ i, tags (C.color (τ i)) = conj (tags (C.color i)))
    {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)))
    (hqr : ∀ z, q (-z) = conj (q z)) (hqB : ∀ z, ‖q z‖ ≤ 2)
    (hA : Continuous A) (k : ℕ) {delta nu ε κ : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hnu : 0 < nu) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal C.density z)*
      ‖blockTagMean C.density tags z-q z‖^2 ∂phaseHaar) ≤ delta) :
    ∃ n : ℕ, ∃ ell : ℝ, 0 < n ∧ 0 < ell ∧ 6*ell ≤ 1 ∧
      delta/2 ≤ (n:ℝ)*ell^2 ∧ (n:ℝ)*ell^2 ≤ delta ∧
      ∃ N : ℕ, ∃ s : ColoredAnchor C N,
        (∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ K : ℝ,
          0 < δ ∧ δ < κ ∧ 0 < K ∧ s.geometry.J₀ = neutralJitterReal cut K 0) ∧
        ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
          ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
            ColoredPath s.output L E α ∧
            (∀ r, physicalError (C.vector r) (E.vector r ∘ s.chart.trans α) < ε) ∧
            ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-300*delta^2-nu ≤
              ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
            ((∑ r, ∫ z, E.density r z*
              ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
              (∫ z, blockPreviousError C.density tags A k z ∂phaseHaar)+4/delta+nu) := by
  classical
  obtain ⟨c,hsep,hanchor⟩ := ((eventually_integral_speed_separation C.packets.m
    C.packets.periodic.lift C.packets.nonzero C.packets.speed_continuous).and
    (eventually_colored_anchor C)).exists
  let K : C.Index → Set ℝ := fun i =>
    (fun x => (C.packets.m i:ℝ)*((c:ℝ)+C.packets.V x)) '' C.packets.core i
  have hK i : IsCompact (K i) := (C.packets.core_compact i).image
    (continuous_const.mul (continuous_const.add C.packets.smooth_speed.continuous))
  have hK0 i : 0 ∉ K i := by
    rintro ⟨x,_hx,he⟩
    exact hsep.2.1 i (x:UnitAddCircle) he
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    change Disjoint (K i) (K j)
    rw [Set.disjoint_left]
    rintro z ⟨x,_hx,rfl⟩ ⟨y,_hy,he⟩
    exact hij (C.injective (hsep.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle) he.symm))
  have hKr i x (hx : x ∈ K i) : -x ∈ K (τ i) := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨y,hcore i hy,?_⟩
    simp only [hmr,Int.cast_neg,neg_mul]
  obtain ⟨d,hds,hdcompact,hd0,hdr,hdlocal⟩ := exists_symmetric_anchor_band K hK hKd hK0
    τ hKr (tags ∘ C.color) htr hqs hqr
  obtain ⟨b,D,μ,t,hb,hbD,hμ,ht,hdsupport,hroom⟩ := anchor_uniform_room K hK hK0 hdcompact
    (fun i y => tags (C.color i)-q (y:UnitAddCircle)) hdlocal
  obtain ⟨P,γ₀,_hP,_hPD,hγ₀,hsignal⟩ := exists_concrete_colored_signal hb hbD hds hdcompact hdr hd0 hdsupport
  let γ : ℝ := min γ₀ (delta/2)/2
  have hγ : 0 < γ := half_pos (lt_min hγ₀ (half_pos hd))
  have hγ₀' : γ ≤ γ₀ := by
    have hh := min_le_left γ₀ (delta/2)
    dsimp [γ]
    linarith [lt_min hγ₀ (half_pos hd)]
  have hγd : γ ≤ delta/2 := by
    have hh := min_le_right γ₀ (delta/2)
    dsimp [γ]
    linarith [lt_min hγ₀ (half_pos hd)]
  let ell := refreshedStrength (signalPrimeProduct P) γ
  have hell : 0 < ell := refreshedStrength_pos _ hγ
  have helg : ell ≤ γ := refreshedStrength_le _ hγ.le
  have hells : 6*ell ≤ 1 := by linarith
  have helld : ell^2 ≤ delta/2 := by
    have hel1 : ell ≤ 1 := by linarith
    nlinarith
  obtain ⟨n,hn,hn0,hn1⟩ := exists_block_length hell hd helld
  obtain ⟨_hbound,hsig⟩ := hsignal γ hγ hγ₀'
  obtain ⟨e,ω,he,hω,hblock⟩ := hsig.block hds.continuous hdcompact hγ C.density_nonneg
    C.density_continuous tags htags hq hqB hA k hell hells hd hd1 hn0 hn1 hmass hcenter hnu
    (show 0 < ε/4 by positivity)
  have hanchorReady := hanchor d q tags hq b D μ t ht
    (fun i x hx s hs => hroom i _ ⟨x,hx,rfl⟩ s hs)
    (ε/4) e ω κ (by positivity) he hω hκ
  obtain ⟨N,s,_hsc,hjitter,hphysical,hclose,hband,hmatch⟩ := hanchorReady.exists
  obtain ⟨L,hL,E,α,hpath,hmovement,hsqrt,hpred⟩ := hblock s.output hclose.le μ hμ hband hmatch
  refine ⟨n,ell,hn,hell,hells,hn0,hn1,N,s,hjitter,L,hL,E,α,hpath,?_,hsqrt,hpred⟩
  intro r
  have hmove : physicalError (s.output.vector r ∘ s.chart)
      ((E.vector r ∘ α) ∘ s.chart) < ε/4 := by
    change physicalError (s.output.vector r ∘ passageChart (s.geometry.H N))
      ((E.vector r ∘ α) ∘ passageChart (s.geometry.H N)) < ε/4
    rw [physicalError_chart (s.geometry.Hcontinuous N).measurable]
    exact hmovement r
  have htriangle := physicalError_triangle (C.vector_continuous r)
    ((s.output.vector_continuous r).comp s.chart_continuous)
    (((E.vector_continuous r).comp hpath.continuous).comp s.chart_continuous)
  change physicalError (C.vector r) ((E.vector r ∘ α) ∘ s.chart) < ε
  have hfirst := hphysical r
  linarith

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PacketAlgebra ===
section

namespace OAI

/-! Finite packet algebra and physical L2 metric estimates. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace PassagePackets

variable {ι κ : Type*}

public def reindex (F : PassagePackets ι) (r : κ → ι) : PassagePackets κ where
  m := F.m ∘ r
  nonzero := fun i => F.nonzero (r i)
  A := F.A ∘ r
  A₀ := F.A₀ ∘ r
  o := F.o
  l := F.l
  u := F.u
  R := F.R
  lo := F.lo
  uo := F.uo
  lu := F.lu
  Rpos := F.Rpos
  lift_matches := fun i => F.lift_matches (r i)
  two := fun i => F.two (r i)
  continuous_lift := fun i => F.continuous_lift (r i)
  continuous_deriv := fun i => F.continuous_deriv (r i)
  smooth_lift := fun i => F.smooth_lift (r i)
  support_lift := fun i => F.support_lift (r i)
  continuous_amplitude := fun i => F.continuous_amplitude (r i)
  smooth_amplitude := fun i => F.smooth_amplitude (r i)
  V := F.V
  periodic := F.periodic
  smooth_speed := F.smooth_speed
  positive_deriv := F.positive_deriv

lemma reindex_good (F : PassagePackets ι) (r : κ → ι) {δ : ℝ} (h : F.GoodArc δ) :
    (F.reindex r).GoodArc δ := h

lemma reindex_reflection (F : PassagePackets ι) {r : κ → ι}
    {τ : ι → ι} {σ : κ → κ} (h : F.Reflection τ) (he : ∀ i, r (σ i)=τ (r i)) :
    (F.reindex r).Reflection σ := by
  constructor
  · intro i; change F.m (r (σ i)) = -F.m (r i); rw [he,h.index]
  · intro i p; change F.A (r (σ i)) p = conj (F.A (r i) p); rw [he,h.amplitude]
  · intro i a x; change F.A₀ (r (σ i)) a x = conj (F.A₀ (r i) a x); rw [he,h.lift]

/-- Two arbitrary smooth packet lists in the SAME good arc and speed may be
merged. The coefficient supports are not required to be disjoint. -/
public def append (F : PassagePackets ι) (G : PassagePackets κ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hF : F.GoodArc δ) (hG : G.GoodArc δ) (_hV : G.V=F.V) :
    PassagePackets (ι ⊕ κ) := by
  let l := min F.l G.l
  let u := max F.u G.u
  let R := min (l-δ) (1-δ-u)/4
  have hl : δ < l := lt_min hF.2.1 hG.2.1
  have hu : u < 1-δ := max_lt hF.2.2.1 hG.2.2.1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRl : 2*R < l-δ := by
    have ha : min (l-δ) (1-δ-u) ≤ l-δ := min_le_left _ _
    dsimp only [R]; linarith
  have hRu : 2*R < 1-δ-u := by
    have ha : min (l-δ) (1-δ-u) ≤ 1-δ-u := min_le_right _ _
    dsimp only [R]; linarith
  refine {
    m := Sum.elim F.m G.m
    nonzero := ?_
    A := Sum.elim F.A G.A
    A₀ := Sum.elim F.A₀ G.A₀
    o := 0
    l := l
    u := u
    R := R
    lo := hδ.trans hl.le
    uo := by linarith
    lu := (min_le_left _ _).trans (F.lu.trans (le_max_left _ _))
    Rpos := hR
    lift_matches := ?_
    two := ?_
    continuous_lift := ?_
    continuous_deriv := ?_
    smooth_lift := ?_
    support_lift := ?_
    continuous_amplitude := ?_
    smooth_amplitude := ?_
    V := F.V
    periodic := F.periodic
    smooth_speed := F.smooth_speed
    positive_deriv := ?_ }
  · intro i; cases i with
    | inl i => exact F.nonzero i
    | inr i => exact G.nonzero i
  · intro i a x hx; cases i with
    | inl i => exact F.lift_matches i a x (by rwa [hF.1])
    | inr i => exact G.lift_matches i a x (by rwa [hG.1])
  · intro i; cases i with
    | inl i => exact F.two i
    | inr i => exact G.two i
  · intro i; cases i with
    | inl i => exact F.continuous_lift i
    | inr i => exact G.continuous_lift i
  · intro i; cases i with
    | inl i => exact F.continuous_deriv i
    | inr i => exact G.continuous_deriv i
  · intro i; cases i with
    | inl i => exact F.smooth_lift i
    | inr i => exact G.smooth_lift i
  · intro i a x hx; cases i with
    | inl i => exact ⟨(min_le_left _ _).trans_lt (F.support_lift i a hx).1,
        (F.support_lift i a hx).2.trans (le_max_left _ _)⟩
    | inr i => exact ⟨(min_le_right _ _).trans_lt (G.support_lift i a hx).1,
        (G.support_lift i a hx).2.trans (le_max_right _ _)⟩
  · intro i; cases i with
    | inl i => exact F.continuous_amplitude i
    | inr i => exact G.continuous_amplitude i
  · intro i; cases i with
    | inl i => exact F.smooth_amplitude i
    | inr i => exact G.smooth_amplitude i
  · intro x hx
    exact hF.2.2.2 x ⟨by linarith [hx.1],by linarith [hx.2]⟩

lemma append_good (F : PassagePackets ι) (G : PassagePackets κ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hF : F.GoodArc δ) (hG : G.GoodArc δ) (hV : G.V=F.V) :
    (F.append G hδ hF hG hV).GoodArc δ :=
  ⟨rfl,lt_min hF.2.1 hG.2.1,max_lt hF.2.2.1 hG.2.2.1,hF.2.2.2⟩

lemma append_reflection (F : PassagePackets ι) (G : PassagePackets κ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hF : F.GoodArc δ) (hG : G.GoodArc δ) (hV : G.V=F.V)
    {τ : ι → ι} {σ : κ → κ} (hrF : F.Reflection τ) (hrG : G.Reflection σ) :
    (F.append G hδ hF hG hV).Reflection (Sum.map τ σ) := by
  constructor
  · intro i; cases i with
    | inl i => exact hrF.index i
    | inr i => exact hrG.index i
  · intro i p; cases i with
    | inl i => exact hrF.amplitude i p
    | inr i => exact hrG.amplitude i p
  · intro i a x; cases i with
    | inl i => exact hrF.lift i a x
    | inr i => exact hrG.lift i a x

/-- Finite regrouping of amplitudes. Used only for equal-mode terms; this
constructor does not assert an orthogonality or spectral identity. -/
public def regroup [Fintype ι] (F : PassagePackets ι) (s : κ → Finset ι)
    (m : κ → ℤ) (hm : ∀ i, m i ≠ 0) (c : κ → ι → ℂ) : PassagePackets κ where
  m := m
  nonzero := hm
  A := fun i p => ∑ j ∈ s i, c i j * F.A j p
  A₀ := fun i a x => ∑ j ∈ s i, c i j * F.A₀ j a x
  o := F.o
  l := F.l
  u := F.u
  R := F.R
  lo := F.lo
  uo := F.uo
  lu := F.lu
  Rpos := F.Rpos
  lift_matches := fun i a x hx => Finset.sum_congr rfl (fun j _ => by rw [F.lift_matches j a x hx])
  two := fun i a => ContDiff.sum (fun j _ => contDiff_const.mul (F.two j a))
  continuous_lift := fun i => continuous_finsetSum _ (fun j _ => continuous_const.mul (F.continuous_lift j))
  continuous_deriv := by
    intro i
    have hd (a : UnitAddCircle) (j : ι) : Differentiable ℝ (F.A₀ j a) :=
      (F.two j a).differentiable (by norm_num)
    have he : (fun p : UnitAddCircle × ℝ => deriv (fun x => ∑ j ∈ s i, c i j * F.A₀ j p.1 x) p.2) =
        fun p => ∑ j ∈ s i, c i j * deriv (F.A₀ j p.1) p.2 := by
      funext p
      rw [deriv_fun_sum (fun j _ => (hd p.1 j).differentiableAt.const_mul _)]
      exact Finset.sum_congr rfl (fun j _ => deriv_const_mul _ (hd p.1 j).differentiableAt)
    rw [he]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (F.continuous_deriv j))
  smooth_lift := fun i => ContDiff.sum (fun j _ => contDiff_const.mul (F.smooth_lift j))
  support_lift := by
    intro i a x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    have hz : F.A₀ j a x = 0 := by by_contra hz; exact hn (F.support_lift j a hz)
    rw [hz,mul_zero]
  continuous_amplitude := fun i => continuous_finsetSum _ (fun j _ => continuous_const.mul (F.continuous_amplitude j))
  smooth_amplitude := fun i => ContDiff.sum (fun j _ => contDiff_const.mul (F.smooth_amplitude j))
  V := F.V
  periodic := F.periodic
  smooth_speed := F.smooth_speed
  positive_deriv := F.positive_deriv

end PassagePackets
end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public def physicalDist (f g : TripleTorus → ℂ) : ℝ := Real.sqrt (physicalError f g)
lemma physicalDist_nonneg (f g : TripleTorus → ℂ) : 0 ≤ physicalDist f g := Real.sqrt_nonneg _
lemma physicalDist_sq (f g : TripleTorus → ℂ) : physicalDist f g^2=physicalError f g :=
  Real.sq_sqrt (physicalError_nonneg f g)
lemma physicalDist_lt_iff (f g : TripleTorus → ℂ) {ε : ℝ} (hε : 0 < ε) :
    physicalDist f g < ε ↔ physicalError f g < ε^2 := Real.sqrt_lt' hε
lemma physicalDist_symm (f g : TripleTorus → ℂ) : physicalDist f g=physicalDist g f := by
  simp only [physicalDist,physicalError,norm_sub_rev]
lemma physicalDist_chart {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H)
    (f g : TripleTorus → ℂ) :
    physicalDist (f ∘ passageChart H) (g ∘ passageChart H)=physicalDist f g := by
  rw [physicalDist,physicalError_chart hH]
  rfl
lemma physicalDist_equiv (e : TripleTorus ≃ᵐ TripleTorus)
    (he : MeasurePreserving e tripleVolume tripleVolume) (f g : TripleTorus → ℂ) :
    physicalDist (f ∘ e) (g ∘ e)=physicalDist f g := by
  exact congrArg Real.sqrt (he.integral_comp e.measurableEmbedding (fun x => ‖f x-g x‖^2))
lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 ν) : ‖hf.toLp f‖^2=∫ x, ‖f x‖^2 ∂ν := by
  calc
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂ν := L2.inner_def _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
lemma physicalError_eq_norm {f g : TripleTorus → ℂ}
    (hf : MemLp f 2 tripleVolume) (hg : MemLp g 2 tripleVolume) :
    physicalError f g=‖hf.toLp f-hg.toLp g‖^2 := by
  rw [← hf.toLp_sub hg,norm_toLp_sq]
  rfl
lemma physicalDist_eq_norm {f g : TripleTorus → ℂ}
    (hf : MemLp f 2 tripleVolume) (hg : MemLp g 2 tripleVolume) :
    physicalDist f g=‖hf.toLp f-hg.toLp g‖ := by
  rw [physicalDist,physicalError_eq_norm hf hg,Real.sqrt_sq (norm_nonneg _)]
lemma physicalDist_triangle {f g h : TripleTorus → ℂ}
    (hf : MemLp f 2 tripleVolume) (hg : MemLp g 2 tripleVolume) (hh : MemLp h 2 tripleVolume) :
    physicalDist f h ≤ physicalDist f g+physicalDist g h := by
  rw [physicalDist_eq_norm hf hh,physicalDist_eq_norm hf hg,physicalDist_eq_norm hg hh]
  simpa only [dist_eq_norm] using dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)
lemma physicalDist_finsum {ι : Type*} [Fintype ι] {f g : ι → TripleTorus → ℂ}
    (hf : ∀ i, MemLp (f i) 2 tripleVolume) (hg : ∀ i, MemLp (g i) 2 tripleVolume) :
    physicalDist (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) ≤ ∑ i, physicalDist (f i) (g i) := by
  classical
  have hsum (a : ι → TripleTorus → ℂ) (ha : ∀ i, MemLp (a i) 2 tripleVolume) :
      (memLp_finsetSum Finset.univ (fun i _ => ha i)).toLp (fun x => ∑ i, a i x) =
        ∑ i, (ha i).toLp (a i) := by
    apply Lp.ext
    filter_upwards [(memLp_finsetSum Finset.univ (fun i _ => ha i)).coeFn_toLp,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => (ha i).toLp (a i)),
      ae_all_iff.mpr (fun i => (ha i).coeFn_toLp)] with x hx hy hz
    rw [hx,hy]
    exact Finset.sum_congr rfl (fun i _ => (hz i).symm)
  rw [physicalDist_eq_norm (memLp_finsetSum Finset.univ (fun i _ => hf i))
    (memLp_finsetSum Finset.univ (fun i _ => hg i)),hsum f hf,hsum g hg,← Finset.sum_sub_distrib]
  simp_rw [physicalDist_eq_norm (hf _) (hg _)]
  exact norm_sum_le Finset.univ (fun i => (hf i).toLp (f i)-(hg i).toLp (g i))

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.SymmetricPackets ===
section

namespace OAI

/-! Reflected neutral and signal producers, symmetric colors, physical control, and grouped cutoffs. -/

section

/-! The actual retained family, including its real compactly supported lifts,
preserves conjugation, with the literal inherited parent on its finite indices. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma retainedRealAmplitude_reflect (ψ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (s : ℝ) (j : ℤ) (a : UnitAddCircle) (x : ℝ) :
    retainedRealAmplitude ψ (fun s a => χ (-s) a) (-m) H (fun p => conj (A p)) s j a x =
      conj (retainedRealAmplitude ψ χ m H A (-s) (-j) a x) := by
  simp only [retainedRealAmplitude,retainedRealCore,exactPassageCoeff_neg,
    map_mul,Complex.conj_ofReal,fourier_neg]

public def reflectedOutputIndex {ι : Type*} (τ : ι → ι) (S : ι → Finset ℤ)
    (hs : ∀ i j, j ∈ S (τ i) ↔ -j ∈ S i) : PassageOutputIndex S → PassageOutputIndex S :=
  fun i => ⟨τ i.1,⟨-i.2.val,(hs i.1 (-i.2.val)).mpr (by simpa only [neg_neg] using i.2.property)⟩⟩

lemma literal_output_reflection {ι : Type*} (F : PassagePackets ι)
    {τ : ι → ι} (hr : F.Reflection τ)
    (ψ : UnitAddCircle → ℝ) (ψ₀ : ℝ → ℝ) (χ : ι → ℝ → UnitAddCircle → ℝ)
    (H : ℕ → UnitAddCircle → UnitAddCircle) (n : ℕ) (S : ι → Finset ℤ)
    (hs : ∀ i j, j ∈ S (τ i) ↔ -j ∈ S i)
    (hχ : ∀ i s a, χ (τ i) s a = χ i (-s) a)
    (G : PassagePackets (PassageOutputIndex S))
    (hGm : ∀ i, G.m i = i.2.val)
    (hGA : ∀ i, G.A i = retainedAmplitude ψ (χ i.1) (F.m i.1) H (F.A i.1) n i.2.val)
    (hGA₀ : ∀ i, G.A₀ i = retainedRealAmplitude ψ₀ (χ i.1) (F.m i.1) (H n) (F.A i.1)
      ((i.2.val:ℝ)/n) i.2.val) :
    ∃ τG : PassageOutputIndex S → PassageOutputIndex S,
      (∀ i, (τG i).1 = τ i.1) ∧ G.Reflection τG := by
  let τG := reflectedOutputIndex τ S hs
  have hχ' i : χ (τ i) = fun s a => χ i (-s) a := funext (fun s => funext (hχ i s))
  have hA i : F.A (τ i) = fun p => conj (F.A i p) := funext (hr.amplitude i)
  refine ⟨τG,fun _ => rfl,⟨?_,?_,?_⟩⟩
  · intro i
    simp only [hGm,τG,reflectedOutputIndex]
  · intro i p
    rw [hGA,hGA]
    change retainedAmplitude ψ (χ (τ i.1)) (F.m (τ i.1)) H (F.A (τ i.1)) n (-i.2.val) p = _
    rw [hχ',hr.index,hA,retainedAmplitude_reflect,neg_neg]
  · intro i a x
    rw [hGA₀,hGA₀]
    change retainedRealAmplitude ψ₀ (χ (τ i.1)) (F.m (τ i.1)) (H n) (F.A (τ i.1))
      (((-i.2.val:ℤ):ℝ)/n) (-i.2.val) a x = _
    rw [hχ',hr.index,hA,retainedRealAmplitude_reflect]
    simp only [Int.cast_neg,neg_div,neg_neg]

lemma scalar_exact_indices_reflect {ι : Type*} {τ : ι → ι}
    {χ : ι → ℝ → ℝ} (hχ : ∀ i s, χ (τ i) s = χ i (-s))
    {S : ι → Finset ℤ} {n : ℕ} (he : ∀ i j, j ∈ S i ↔ χ i ((j:ℝ)/n) ≠ 0) :
    ∀ i j, j ∈ S (τ i) ↔ -j ∈ S i := by
  intro i j
  rw [he,he,hχ]
  simp only [Int.cast_neg,neg_div]

end ThreeTorus
end
end

section

/-! Full actual neutral producer, with conjugation of both amplitudes and
compact real lifts, inherited parent indices, and arbitrary final good arc. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

theorem eventually_neutral_anchor_reflected_family {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {τref : ι → ι} (hr : F.Reflection τref)
    :
    ∀ᶠ c : ℕ in atTop, ∀ Q : ℕ, 0 < Q → ∀ ε τ κ : ℝ, 0 < ε → 0 < τ → 0 < κ →
      0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
      ∃ χ : ι → ℝ → ℝ, ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ 0 < L ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i,
          |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ψ := neutralCircleCutoff cut
      let J := neutralJitter cut L 0
      let J₀ := neutralJitterReal cut L 0
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          (∀ i,
            let f := retainedPassage (F.m i) (H n) (F.A i) (S n i) (fun j _ => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s)
              (F.m i) H (F.A i) (S n i) n
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-f (passageChart (H n) x)‖^2
              ∂tripleVolume) < ε ∧
            (∫ z, |p z-F.density i z| ∂AddCircle.haarAddCircle) < ε ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
            (∑ h : Fin Q, ∫ z,
              |exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s) (F.m i) H (F.A i)
                ((S n i).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
                  (Q:ℝ)⁻¹*F.density i z| ∂AddCircle.haarAddCircle) < ε) ∧
          ∃ G : PassagePackets (PassageOutputIndex (S n)),
            Injective G.m ∧ G.SpareIndependent ∧
            G.V = (fun x => (1+J₀ x/n)/n) ∧
            (∀ i, G.m i = i.2.val) ∧
            (∀ i, G.A i = retainedAmplitude ψ (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) n i.2.val) ∧
            (∀ i, G.density i = exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
              (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) {i.2.val} n) ∧
            (∀ i (E : ℤ → Prop) [DecidablePred E],
              exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
                (fun s _ => χ i s) (F.m i) H (F.A i) ((S n i).filter E) n =
              fun z => ∑ j : ↥(S n i), if E j.val then G.density ⟨i,j⟩ z else 0) ∧
            ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
              (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧ G.GoodArc δ := by
  classical
  filter_upwards [eventually_integral_speed_separation F.m F.periodic.lift F.nonzero F.speed_continuous] with c hsep
  intro Q hQ ε τ κ hε hτ hκ
  obtain ⟨B,hB,hAB⟩ := F.amplitude_bound
  have hden : 0 < 32*(B+1) := by positivity
  obtain ⟨δ,hδ,hδall⟩ := exists_between (lt_min
    (lt_min (by norm_num : (0:ℝ)<1/8) (div_pos hε hden)) hκ)
  have hδhi := hδall.trans_le (min_le_left _ _)
  have hδκ := hδall.trans_le (min_le_right _ _)
  have hδ' : δ < 1/8 := hδhi.trans_le (min_le_left _ _)
  have hδB : 8*δ*B < ε/4 := by
    have hh := (lt_div_iff₀ hden).mp (hδhi.trans_le (min_le_right _ _))
    nlinarith
  let cut := lawCutoffs δ hδ hδ'
  obtain ⟨hcp,χ,hχ,hdisj,hχsym⟩ := tracked_symmetric_cutoffs_fixed_carrier F hi hmod hr hsep hτ
  let Fc := F.carrier (c:ℤ)
  let X : ι → ℝ → UnitAddCircle → ℝ := fun i s _ => χ i s
  have hXs i : CylinderSmooth (X i).uncurry := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => χ i p.1)
    exact (hχ i).1.comp contDiff_fst
  have hXc i : Continuous (X i).uncurry := (hχ i).1.continuous.comp continuous_fst
  have hXcompact i : HasCompactSupport (X i).uncurry := compactSupport_frequency_cylinder (hχ i).2.1
  have hXzero i (a : UnitAddCircle) : X i 0 a = 0 := (hχ i).2.2.1
  have hXbound i s (a : UnitAddCircle) : 0 ≤ X i s a ∧ X i s a ≤ 1 := (hχ i).2.2.2.1 s
  have hXW i s a : stationaryWeight (Icc (Fc.l-Fc.R) (Fc.u+Fc.R))
      (fun x => (Fc.m i:ℝ)*Fc.V x) (Fc.A₀ i a) s ≠ 0 → X i s a = 1 := by
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using
      (hχ i).2.2.2.2.2 (Icc (F.l-F.R) (F.u+F.R)) a s
  have hzero i : 0 ∉ (fun x => (Fc.m i:ℝ)*Fc.V x) '' Icc Fc.l Fc.u := by
    rintro ⟨x,_hx,he⟩
    apply hsep.2.1 i (x:UnitAddCircle)
    change (F.m i:ℝ)*((c:ℝ)+F.V x) = 0
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using he
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,Cq,_hC,_hCq,hrest⟩ :=
    exists_simultaneous_neutral_residue_passage Fc.nonzero Fc.lift_matches Fc.two Fc.continuous_lift
      Fc.continuous_deriv Fc.smooth_lift Fc.support_lift Fc.lo Fc.uo Fc.lu Fc.Rpos
      Fc.periodic Fc.smooth_speed Fc.positive_deriv hzero Fc.continuous_amplitude Fc.smooth_amplitude
      (B := fun _ => B) (fun _ => hB) hAB cut hδ hδ' hXs hXc hXcompact hXzero hXbound hXW hQ
  have hsmall : 0 < ε/4 := by positivity
  have hCT i : ∀ᶠ L : ℝ in atTop, C i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  have hCqT i : ∀ᶠ L : ℝ in atTop, Cq i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  obtain ⟨L,hL,hCL,hCqL⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((Filter.eventually_all).mpr hCT).and ((Filter.eventually_all).mpr hCqT))).exists
  obtain ⟨hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ := hrest L hL 0
  have hTE' n (hn : 0 < n) i j : j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
    simpa only [X,exists_const] using hTE n hn i j
  have hSd n (hn : 0 < n) : Pairwise (fun i j => Disjoint (S n i) (S n j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact Set.disjoint_left.mp (hdisj hij)
      (subset_tsupport _ ((hTE' n hn i k).mp hki)) (subset_tsupport _ ((hTE' n hn j k).mp hkj))
  refine ⟨hcp,δ,cut,L,χ,Δ,H,hδ,hδ',hδκ,hL,?_,hdisj,hΔ,hΔt,hHc,?_,?_,?_,?_,S,hSd,hTE',?_⟩
  · exact fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1,(hχ i).2.2.2.2.1⟩
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hHe
  · exact hgeo
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hgraph
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hlimit
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0 := hn.1
  refine ⟨hn0,?_,?_⟩
  · intro i
    have hh := hn.2 i
    dsimp only at hh ⊢
    have hPM := (Fc.density_marginal (F.carrier_spare (c:ℤ) hmod) i).trans
      (F.density_carrier hmod (c:ℤ) i)
    rw [hPM] at hh
    refine ⟨lt_trans hh.1 (by linarith), lt_trans hh.2.1 (by linarith [hCL i]),
      hh.2.2.2.1,lt_trans hh.2.2.2.2.2 (by linarith [hCqL i])⟩
  · let Hl (n : ℕ) (x : ℝ) := (n:ℝ)*((∫ t in 0..x, Fc.V t)+Δ n*x)
    have hHl n : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n) :=
      contDiff_const.mul ((contDiff_real_primitive Fc.smooth_speed).add (contDiff_const.mul contDiff_id))
    have hJs := neutralJitterReal_smooth cut L 0
    have hJd x (hx : x ∈ Ioo δ (1-δ)) : 0 < deriv (neutralJitterReal cut L 0) x := by
      rw [neutralJitterReal_deriv cut hδ L 0 hx]
      exact hL
    obtain ⟨G,hGm,hGA,hGA₀,hGV,hGo,hGl,hGu,hGmod⟩ := literal_output_packets
      F.m F.A H Hl X (S n) (hSN n hn0) F.continuous_amplitude F.smooth_amplitude
      hXs hXc hHc hHl hHe cut hδ hδ' (neutralJitterReal_periodic cut L 0) hJs hJd hn0
    have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff cut (x:UnitAddCircle) = cut.ψ x := by
      intro x hx
      rw [neutralCircleCutoff_coe]
      exact periodize_eq_on_unit ((subset_tsupport cut.ψ).trans
        (cut.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
    have hsψ : tsupport cut.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
      intro x hx
      have hh := cut.ψ_support hx
      exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
    have hJinj : InjOn (neutralJitterReal cut L 0) (Ioo δ (1-δ)) := by
      intro x hx y hy he
      rw [neutralJitterReal_affine cut hδ L 0 ⟨hx.1.le,hx.2.le⟩,
        neutralJitterReal_affine cut hδ L 0 ⟨hy.1.le,hy.2.le⟩] at he
      nlinarith
    have hGden (i : PassageOutputIndex (S n)) : G.density i =
        exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0) (neutralCircleCutoff cut)
          (X i.1) (F.m i.1) H (F.A i.1) {i.2.val} n := by
      apply literal_packet_canonical_density G hGmod i (hGm i) (hGA i) ?_
        (continuous_neutralJitter cut L 0) hJs (fun _ _ => rfl) isOpen_Ioo hJinj
        (fun x hx => (hJd x hx).ne') (continuous_neutralCircleCutoff cut) cut.ψ_smooth cut.ψ_compact
        heψ hsψ (hXc i.1) (hXs i.1) hHc hHl hHe (F.continuous_amplitude i.1)
        (F.smooth_amplitude i.1) hn0
      intro a
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      change (G.V x:UnitAddCircle) = _
      rw [hGV]
      rfl
    refine ⟨G,?_,hGmod,hGV,hGm,hGA,hGden,?_,?_⟩
    · have he : G.m = fun i : PassageOutputIndex (S n) => i.2.val := funext hGm
      rw [he]
      exact output_index_injective (hSd n hn0)
    · intro i E inst
      simp_rw [hGden]
      exact exactRetainedPacketDensity_filtered_singletons hJs isOpen_Ioo hJinj
        (fun x hx => (hJd x hx).ne') cut.ψ_smooth cut.ψ_compact heψ hsψ (hXs i)
        hHl hHe (F.smooth_amplitude i) hn0 (hSN n hn0 i) E

    · obtain ⟨τG,hτG,hrG⟩ := literal_output_reflection F hr (neutralCircleCutoff cut) cut.ψ X H n (S n)
        (scalar_exact_indices_reflect hχsym (hTE' n hn0)) (fun i s _ => hχsym i s)
        G hGm hGA hGA₀
      refine ⟨τG,hτG,hrG,hGo,hGl,hGu,?_⟩
      intro x hx
      rw [hGV]
      exact positive_deriv_new_speed hn0 (hJd x hx)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

theorem exists_neutral_reflected_tracked_family {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {τref : ι → ι} (hr : F.Reflection τref)
    {B D ε η κ : ℝ} (hB : 0 < B) (hD : ∀ i, |(F.m i:ℝ)/B| ≤ D)
    (hε : 0 < ε) (hη : 0 < η) (hκ : 0 < κ) {Q : ℕ} [NeZero Q] (hQ : 0 < Q) :
    ∃ c : ℕ, 0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
      ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ 0 < L ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let J := neutralJitter cut L 0
      let J₀ := neutralJitterReal cut L 0
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z| ∂phaseHaar) < ε ∧
            (∑ h : Fin Q, ∫ z,
              |(∑ j : ↥(S n i), if signalResidue Q j.val = h then G.density ⟨i,j⟩ z else 0)-
                  (Q:ℝ)⁻¹*F.density i z| ∂phaseHaar) < ε) ∧
          (∀ i, ∃ x ∈ F.core i.1,
            |(G.m i:ℝ)/((n:ℝ)*c*B)-(F.m i.1:ℝ)/B| < η ∧
            ∀ y, dist ((G.m i:ℝ)*G.V y:UnitAddCircle)
              ((F.m i.1:ℝ)*F.V x:UnitAddCircle) < η) ∧
          ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
            (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧ G.GoodArc δ := by
  classical
  obtain ⟨P,_hP,hPV⟩ := F.speed_bound
  obtain ⟨M,_hM,hMm⟩ := F.angular_bound
  let τ := η/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτη : τ < η/2 := by dsimp [τ]; linarith
  have hraw := (eventually_neutral_anchor_reflected_family F hi hmod hr).mono
    (fun _ hc => hc Q hQ ε τ κ hε hτ hκ)
  obtain ⟨c,hc,hbud⟩ := (hraw.and
    (support_drift_budgets (D := D) (P := P) (M := M) hB hη)).exists
  obtain ⟨hcp,δ,cut,L,χ,Δ,H,hδ,hδ',hδκ,hL,hχ,_hχd,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,_hSd,hS,hgood⟩ := hc
  have hb := hbud.2 τ hτ hτη
  obtain ⟨R,_hR,hRJ⟩ := periodic_real_bound (neutralJitterReal_smooth cut L 0).continuous
    (neutralJitterReal_periodic cut L 0)
  refine ⟨c,hcp,δ,cut,L,Δ,H,hδ,hδ',hδκ,hL,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,?_⟩
  filter_upwards [hgood,hb.2 R] with n hn hnb
  obtain ⟨hnp,haul,G,hGi,hGmod,hGV,hGm,hGA,_hGden,hgroup,hreflect⟩ := hn
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,?_,?_,hreflect⟩
  · intro i
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) (fun i s _ => χ i s)
      H n hGm hGA i
    have hp : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i) (S n i) n =
        outputDensity G i := by
      have hh := hgroup i (fun _ => True)
      change _ = fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z
      simpa only [Finset.filter_true,ite_true] using hh
    have hr (h : Fin Q) : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i)
          ((S n i).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n =
        (fun z => ∑ j : ↥(S n i), if signalResidue Q j.val = h then G.density ⟨i,j⟩ z else 0) := by
      rw [hgroup]
      funext z
      apply Finset.sum_congr rfl
      intro j _
      simp only [signalResidue_eq_iff Q]
    have hh := haul i
    dsimp only at hh
    rw [← hv,hp] at hh
    simp_rw [hr] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.2⟩
  · intro i
    obtain ⟨x,hx,ha,ht⟩ := literal_output_tracking hcp hnp hB hD hPV hMm hRJ
      (fun i j hj => (hS n hnp i j).mp hj) (fun i => (hχ i).2.2.2.2) hGm hGV i
    exact ⟨x,hx,ha.trans_lt hb.1,fun y => (ht y).trans_lt hnb.2⟩

end ThreeTorus
end
end

section

/-! Uniform-before-all-future-packet-types signal producer, with actual
conjugate amplitudes and compact lifts preserved, not only model symmetry. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

theorem exists_signal_state_reflected_family
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ τref : ι → ι, F.Reflection τref → ∀ B : ℝ, 0 < B →
      (∀ i, b ≤ |(F.m i:ℝ)/B|) →
      ∀ ε τ κ : ℝ, 0 < ε → 0 < τ → 0 < κ →
      ∀ᶠ c : ℕ in atTop, 0 < c ∧
      ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ χ : ι → ℝ → ℝ,
      ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i,
          |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ρ := signalJitter α γ d (signalPrimeProduct L) B c
      let ψ := neutralCircleCutoff cut
      let J := quantileCircleJitter ρ cut
      let J₀ := lawJitter ρ cut
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
      (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ e : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ e
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ e (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          (∀ i,
            let f := retainedPassage (F.m i) (H n) (F.A i) (S n i) (fun j _ => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s)
              (F.m i) H (F.A i) (S n i) n
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-f (passageChart (H n) x)‖^2
              ∂tripleVolume) < ε ∧
            (∫ z, |p z-F.density i z*signalCircleModel (signalPrimeProduct L) γ B d
              (F.m i) ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) < ε ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle)) ∧
          ∃ G : PassagePackets (PassageOutputIndex (S n)),
            Injective G.m ∧ G.SpareIndependent ∧
            G.V = (fun x => (1+J₀ x/n)/n) ∧
            (∀ i, G.m i = i.2.val) ∧
            (∀ i, G.A i = retainedAmplitude ψ (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) n i.2.val) ∧
            (∀ i, G.density i = exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
              (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) {i.2.val} n) ∧
            (∀ i (E : ℤ → Prop) [DecidablePred E],
              exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
                (fun s _ => χ i s) (F.m i) H (F.A i) ((S n i).filter E) n =
              fun z => ∑ j : ↥(S n i), if E j.val then G.density ⟨i,j⟩ z else 0) ∧
            ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
              (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧ G.GoodArc δ := by
  classical
  obtain ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,hγ⟩ := exists_actual_signal_family hb hbD hd hdc hdr hd0 hds
  refine ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hsignal⟩ := hγ γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod τref hr B hB hm ε τ κ hε hτ hκ
  obtain ⟨M,hM,hAM⟩ := F.amplitude_bound
  obtain ⟨W,hW,hWM⟩ := F.weight_mass_bound
  let K := M+W+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hMK : M ≤ K := by dsimp [K]; linarith
  have hWK : W ≤ K := by dsimp [K]; linarith
  let ε₀ := ε/(8*K)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hδall⟩ := exists_between (lt_min (lt_min (by norm_num : (0:ℝ)<1/8)
    (div_pos hε (show 0 < 32*K by positivity))) hκ)
  have hδhi := hδall.trans_le (min_le_left _ _)
  have hδκ := hδall.trans_le (min_le_right _ _)
  have hδ' : δ < 1/8 := hδhi.trans_le (min_le_left _ _)
  have hδK : 32*δ*K < ε := by
    have hh := (lt_div_iff₀ (show 0 < 32*K by positivity)).mp (hδhi.trans_le (min_le_right _ _))
    nlinarith
  have hδM : 8*δ*M < ε/4 := by nlinarith [mul_le_mul_of_nonneg_left hMK hδ.le]
  have hε₀K : ε₀*K = ε/8 := by dsimp [ε₀]; field_simp
  have hcoef : 0 ≤ 4*δ+ε₀ := by positivity
  have hCK : K*(4*δ+ε₀) < ε/4 := by nlinarith
  let cut := lawCutoffs δ hδ hδ'
  have hsignal' := hsignal ι B hB F.m hm F.A F.A₀ F.V F.o F.l F.u F.R
    F.lift_matches F.two F.continuous_lift F.continuous_deriv F.smooth_lift F.support_lift
    F.lo F.uo F.lu F.Rpos F.periodic F.smooth_speed F.positive_deriv
    F.continuous_amplitude F.smooth_amplitude hmod.1 hmod.2 ε₀ hε₀
  filter_upwards [eventually_integral_speed_separation F.m F.periodic.lift F.nonzero F.speed_continuous,hsignal'] with c hc hs
  obtain ⟨hcp,χ,hχ,hdisj,hχsym⟩ := tracked_symmetric_cutoffs_fixed_carrier F hi hmod hr hc hτ
  let Fc := F.carrier (c:ℤ)
  let X : ι → ℝ → UnitAddCircle → ℝ := fun i s _ => χ i s
  have hXs i : CylinderSmooth (X i).uncurry := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => χ i p.1)
    exact (hχ i).1.comp contDiff_fst
  have hXc i : Continuous (X i).uncurry := (hχ i).1.continuous.comp continuous_fst
  have hXcompact i : HasCompactSupport (X i).uncurry := compactSupport_frequency_cylinder (hχ i).2.1
  have hXzero i (a : UnitAddCircle) : X i 0 a = 0 := (hχ i).2.2.1
  have hXbound i s (a : UnitAddCircle) : 0 ≤ X i s a ∧ X i s a ≤ 1 := (hχ i).2.2.2.1 s
  have hXW i s a : stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
      (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → X i s a = 1 :=
    (hχ i).2.2.2.2.2 _ a s
  obtain ⟨hρs,hρi,hρp,hρm,Δ,H,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ :=
    hs.2.2 δ cut hδ hδ' X hXs hXc hXcompact hXzero hXbound hXW
  have hTE' n (hn : 0 < n) i j : j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
    simpa only [X,exists_const] using hTE n hn i j
  have hSd n (hn : 0 < n) : Pairwise (fun i j => Disjoint (S n i) (S n j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact Set.disjoint_left.mp (hdisj hij)
      (subset_tsupport _ ((hTE' n hn i k).mp hki)) (subset_tsupport _ ((hTE' n hn j k).mp hkj))
  refine ⟨hcp,δ,cut,χ,Δ,H,hδ,hδ',hδκ,?_,hdisj,hΔ,hΔt,hHc,hHe,hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,hSd,hTE',?_⟩
  · exact fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1,(hχ i).2.2.2.2.1⟩
  have hsmall : 0 < ε/4 := by positivity
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0 := hn.1
  refine ⟨hn0,?_,?_⟩
  · intro i
    have hh := hn.2 i
    dsimp only at hh ⊢
    have hden : foldCircleDensity (stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
        (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i 0)) = F.density i := by
      simpa only [Fc,PassagePackets.carrier,Int.cast_natCast,PassagePackets.density,
        PassagePackets.weight] using F.density_carrier hmod (c:ℤ) i
    have hmass : (∫ s, stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
        (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i 0) s)*(4*δ+ε₀) < ε/4 := by
      have he := F.weight_mass_carrier hmod (c:ℤ) i
      dsimp only [PassagePackets.weight,PassagePackets.carrier] at he
      simp only [Int.cast_natCast] at he
      rw [he]
      exact (mul_le_mul_of_nonneg_right ((hWM i).trans hWK) hcoef).trans_lt hCK
    have hAint : Integrable (fun u : UnitAddCircle => ‖F.A i (u,0)‖^2) AddCircle.haarAddCircle :=
      (((F.continuous_amplitude i).comp (continuous_id.prodMk continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hMint : (∫ u, ‖F.A i (u,0)‖^2 ∂AddCircle.haarAddCircle) ≤ M := by
      calc
        _ ≤ ∫ _u : UnitAddCircle, M ∂AddCircle.haarAddCircle := integral_mono hAint (integrable_const _) (fun u => hAM i (u,0))
        _ = M := by simp
    rw [hden] at hh
    refine ⟨lt_trans hh.1 ?_,lt_trans hh.2.1 (by linarith),hh.2.2.2.1⟩
    have hhM := mul_le_mul_of_nonneg_left hMint (show 0 ≤ 8*δ by positivity)
    linarith
  · let ρ := signalJitter α γ d (signalPrimeProduct L) B c
    let Hl (n : ℕ) (x : ℝ) := (n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x)
    have hHl n : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n) :=
      contDiff_const.mul ((contDiff_real_primitive (contDiff_const.add F.smooth_speed)).add
        (contDiff_const.mul contDiff_id))
    have hJs := lawJitter_smooth cut hρs hρi hρp hρm
    have hJd x (hx : x ∈ Ioo δ (1-δ)) : 0 < deriv (lawJitter ρ cut) x := by
      obtain ⟨he,hp⟩ := lawJitter_deriv_pos cut hρs hρi hρp hρm hδ hx
      rwa [he.deriv]
    obtain ⟨G,hGm,hGA,hGA₀,hGV,hGo,hGl,hGu,hGmod⟩ := literal_output_packets
      F.m F.A H Hl X (S n) (hSN n hn0) F.continuous_amplitude F.smooth_amplitude
      hXs hXc hHc hHl hHe cut hδ hδ' (periodize_periodic _) hJs hJd hn0
    have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff cut (x:UnitAddCircle) = cut.ψ x := by
      intro x hx
      rw [neutralCircleCutoff_coe]
      exact periodize_eq_on_unit ((subset_tsupport cut.ψ).trans
        (cut.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
    have hsψ : tsupport cut.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
      intro x hx
      have hh := cut.ψ_support hx
      exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
    have hGden (i : PassageOutputIndex (S n)) : G.density i =
        exactRetainedPacketDensity (Ioo δ (1-δ)) (lawJitter ρ cut) (neutralCircleCutoff cut)
          (X i.1) (F.m i.1) H (F.A i.1) {i.2.val} n := by
      apply literal_packet_canonical_density G hGmod i (hGm i) (hGA i) ?_
        (continuous_quantileCircleJitter cut hρs hρi hρp hρm) hJs (fun _ _ => rfl)
        isOpen_Ioo (lawJitter_injOn cut hρs.continuous hρi hρp hρm hδ)
        (fun x hx => (hJd x hx).ne') (continuous_neutralCircleCutoff cut) cut.ψ_smooth cut.ψ_compact
        heψ hsψ (hXc i.1) (hXs i.1) hHc hHl hHe (F.continuous_amplitude i.1)
        (F.smooth_amplitude i.1) hn0
      intro a
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      change (G.V x:UnitAddCircle) = _
      rw [hGV]
      rfl
    refine ⟨G,?_,hGmod,hGV,hGm,hGA,hGden,?_,?_⟩
    · have he : G.m = fun i : PassageOutputIndex (S n) => i.2.val := funext hGm
      rw [he]
      exact output_index_injective (hSd n hn0)
    · intro i E inst
      simp_rw [hGden]
      exact exactRetainedPacketDensity_filtered_singletons hJs isOpen_Ioo (lawJitter_injOn cut hρs.continuous hρi hρp hρm hδ)
        (fun x hx => (hJd x hx).ne') cut.ψ_smooth cut.ψ_compact heψ hsψ (hXs i)
        hHl hHe (F.smooth_amplitude i) hn0 (hSN n hn0 i) E

    · obtain ⟨τG,hτG,hrG⟩ := literal_output_reflection F hr (neutralCircleCutoff cut) cut.ψ X H n (S n)
        (scalar_exact_indices_reflect hχsym (hTE' n hn0)) (fun i s _ => hχsym i s)
        G hGm hGA hGA₀
      refine ⟨τG,hτG,hrG,hGo,hGl,hGu,?_⟩
      intro x hx
      rw [hGV]
      exact positive_deriv_new_speed hn0 (hJd x hx)

end ThreeTorus
end
end

section

/-! Actual transmission with support-linked tracking and its smooth geometric
family. Its positive strength precedes every later finite literal packet list. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

theorem exists_signal_reflected_tracked_family
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ τref : ι → ι, F.Reflection τref → ∀ B : ℝ, 0 < B →
      (∀ i, b ≤ |(F.m i:ℝ)/B|) →
      ∀ ε η κ : ℝ, 0 < ε → 0 < η → 0 < κ →
      ∃ c : ℕ, 0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ,
      ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ρ := signalJitter α γ d (signalPrimeProduct L) B c
      let J := quantileCircleJitter ρ cut
      let J₀ := lawJitter ρ cut
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
      (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ e : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ e
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ e (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z*signalCircleModel
              (signalPrimeProduct L) γ B d (F.m i) ((n:ℤ) • z)| ∂phaseHaar) < ε) ∧
          (∀ i, ∃ x ∈ F.core i.1,
            |(G.m i:ℝ)/((n:ℝ)*c*B)-(F.m i.1:ℝ)/B| < η ∧
            ∀ y, dist ((G.m i:ℝ)*G.V y:UnitAddCircle)
              ((F.m i.1:ℝ)*F.V x:UnitAddCircle) < η) ∧
          ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
            (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧ G.GoodArc δ := by
  classical
  obtain ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,hfamily⟩ := exists_signal_state_reflected_family hb hbD hd hdc hdr hd0 hds
  refine ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hstate⟩ := hfamily γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod τref hr B hB hm ε η κ hε hη hκ
  obtain ⟨P,_hP,hPV⟩ := F.speed_bound
  obtain ⟨M,_hM,hMm⟩ := F.angular_bound
  have hD i : |(F.m i:ℝ)/B| ≤ M/B := by
    rw [abs_div,abs_of_pos hB]
    exact div_le_div_of_nonneg_right (hMm i) hB.le
  let τ := η/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτη : τ < η/2 := by dsimp [τ]; linarith
  obtain ⟨c,hc,hbud⟩ := ((hstate ι F hi hmod τref hr B hB hm ε τ κ hε hτ hκ).and
    (support_drift_budgets (D := M/B) (P := P) (M := M) hB hη)).exists
  obtain ⟨hcp,δ,cut,χ,Δ,H,hδ,hδ',hδκ,hχ,_hχd,hΔ,hΔt,hHc,hHe,
    hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,_hSd,hS,hgood⟩ := hc
  have hb := hbud.2 τ hτ hτη
  obtain ⟨R,_hR,hRJ⟩ := periodic_real_bound (lawJitter_smooth cut hρs hρi hρp hρm).continuous
    (periodize_periodic _)
  refine ⟨c,hcp,δ,cut,Δ,H,hδ,hδ',hδκ,hΔ,hΔt,hHc,hHe,hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,?_⟩
  filter_upwards [hgood,hb.2 R] with n hn hnb
  obtain ⟨hnp,haul,G,hGi,hGmod,hGV,hGm,hGA,_hGden,hgroup,hreflect⟩ := hn
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,?_,?_,hreflect⟩
  · intro i
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) (fun i s _ => χ i s)
      H n hGm hGA i
    have hp : exactRetainedPacketDensity (Ioo δ (1-δ))
        (lawJitter (signalJitter α γ d (signalPrimeProduct L) B c) cut)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i) (S n i) n =
        outputDensity G i := by
      have hh := hgroup i (fun _ => True)
      change _ = fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z
      simpa only [Finset.filter_true,ite_true] using hh
    have hh := haul i
    dsimp only at hh
    rw [← hv,hp] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro i
    obtain ⟨x,hx,ha,ht⟩ := literal_output_tracking hcp hnp hB hD hPV hMm hRJ
      (fun i j hj => (hS n hnp i j).mp hj) (fun i => (hχ i).2.2.2.2) hGm hGV i
    exact ⟨x,hx,ha.trans_lt hb.1,fun y => (ht y).trans_lt hnb.2⟩

end ThreeTorus
end
end

section

/-! Unconditional constructors of the tracked geometric state data. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

theorem exists_neutral_reflected_geometry_state {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {τref : ι → ι} (hr : F.Reflection τref)
    {B D ε η κ : ℝ} (hB : 0 < B) (hD : ∀ i, |(F.m i:ℝ)/B| ≤ D)
    (hε : 0 < ε) (hη : 0 < η) (hκ : 0 < κ) {Q : ℕ} [NeZero Q] (hQ : 0 < Q) :
    ∃ g : PassageGeometryFamily F.V, ∃ S : ℕ → ι → Finset ℤ,
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ G : PassagePackets (PassageOutputIndex (S n)),
        Injective G.m ∧ G.SpareIndependent ∧
        G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
        (∀ i,
          (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
            outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
          (∫ z, |outputDensity G i z-F.density i z| ∂phaseHaar) < ε ∧
          (∑ h : Fin Q, ∫ z,
            |(∑ j : ↥(S n i), if signalResidue Q j.val = h then G.density ⟨i,j⟩ z else 0)-
              (Q:ℝ)⁻¹*F.density i z| ∂phaseHaar) < ε) ∧
        StateTracks F G Sigma.fst B (g.scale B n) η ∧
        ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
          (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧
          ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ G.GoodArc δ := by
  obtain ⟨c,hc,δ,cut,L,Δ,H,hδ,hδ',hδκ,_hL,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,hgood⟩ :=
    exists_neutral_reflected_tracked_family F hi hmod hr hB hD hε hη hκ hQ
  let g : PassageGeometryFamily F.V :=
    ⟨c,hc,Δ,H,neutralJitter cut L 0,neutralJitterReal cut L 0,(fun _ => rfl),
      continuous_neutralJitter cut L 0,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit⟩
  refine ⟨g,S,?_⟩
  filter_upwards [hgood] with n hn
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,herr,htrack,τG,hτG,hrG,hgoodG⟩ := hn
  exact ⟨hnp,G,hGi,hGmod,hGV,hGm,herr,htrack,τG,hτG,hrG,δ,hδ,hδ',hδκ,hgoodG⟩

theorem exists_signal_reflected_geometry_state
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ τref : ι → ι, F.Reflection τref → ∀ B : ℝ, 0 < B →
      (∀ i, b ≤ |(F.m i:ℝ)/B|) →
      ∀ ε η κ : ℝ, 0 < ε → 0 < η → 0 < κ →
      ∃ g : PassageGeometryFamily F.V, ∃ S : ℕ → ι → Finset ℤ,
        ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z*signalCircleModel
              (signalPrimeProduct L) γ B d (F.m i) ((n:ℤ) • z)| ∂phaseHaar) < ε) ∧
          StateTracks F G Sigma.fst B (g.scale B n) η ∧
        ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
          (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧
          ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ G.GoodArc δ := by
  obtain ⟨α,L,γ₀,_hα,_hαb,hL,hLD,hγ₀,hfamily⟩ := exists_signal_reflected_tracked_family hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hstate⟩ := hfamily γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod τref hr B hB hm ε η κ hε hη hκ
  obtain ⟨c,hc,δ,cut,Δ,H,hδ,hδ',hδκ,hΔ,hΔt,hHc,hHe,
    hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,hgood⟩ := hstate ι F hi hmod τref hr B hB hm ε η κ hε hη hκ
  let ρ := signalJitter α γ d (signalPrimeProduct L) B c
  let g : PassageGeometryFamily F.V :=
    ⟨c,hc,Δ,H,quantileCircleJitter ρ cut,lawJitter ρ cut,(fun _ => rfl),
      continuous_quantileCircleJitter cut hρs hρi hρp hρm,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit⟩
  refine ⟨g,S,?_⟩
  filter_upwards [hgood] with n hn
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,herr,htrack,τG,hτG,hrG,hgoodG⟩ := hn
  exact ⟨hnp,G,hGi,hGmod,hGV,hGm,herr,htrack,τG,hτG,hrG,δ,hδ,hδ',hδκ,hgoodG⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

/-- Actual refresh/transmit state, with the exact positive strength fixed before
all data and error budgets. Each input packet can carry its original color's
continuous coefficient; finite color grouping is by summation. -/
theorem exists_refresh_transmit_reflected_state
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ τref : ι → ι, F.Reflection τref → ∀ B : ℝ, 0 < B →
      ∀ margin : ℝ, 0 < margin →
      (∀ i, b+margin ≤ |(F.m i:ℝ)/B| ∧ |(F.m i:ℝ)/B| ≤ D-margin) →
      ∀ (a : ι → UnitAddCircle → ℂ), (∀ i, Continuous (a i)) →
      ∀ ω : ℝ, 0 ≤ ω →
      (∀ i x, x ∈ F.core i →
        ‖d ((F.m i:ℝ)/B)-a i ((F.m i:ℝ)*F.V x:UnitAddCircle)‖ ≤ ω) →
      ∀ ε η κ₀ : ℝ, 0 < ε → 0 < η → 0 < κ₀ →
      ∃ g : PassageGeometryFamily F.V, ∃ S : ℕ → ι → Finset ℤ,
        ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          ∃ g' : PassageGeometryFamily G.V,
          ∃ T : ℕ → PassageOutputIndex (S n) → Finset ℤ,
          ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∃ K : PassagePackets (PassageOutputIndex (T N)),
            Injective K.m ∧ K.SpareIndependent ∧
            K.V = (fun x => (1+g'.J₀ x/N)/N) ∧ (∀ i, K.m i = i.2.val) ∧
            (∀ i,
              physicalError (packet (F.m i) (F.A i))
                (pairOutputVector K i ∘ passageChart (g'.H N) ∘ passageChart (g.H n)) < ε ∧
              (∫ z, |pairOutputDensity K i z-F.density i z*
                (1+2*refreshedStrength (signalPrimeProduct L) γ*
                  (fourier (-1) ((N:ℤ) • z)*a i z).re)| ∂phaseHaar) <
                2*γ*ω*(∫ z, |F.density i z| ∂phaseHaar)+ε) ∧
            StateTracks F K (Sigma.fst ∘ Sigma.fst) B (g'.scale (g.scale B n) N) η ∧
            ∃ τK : PassageOutputIndex (T N) → PassageOutputIndex (T N),
              (∀ i, ((τK i).1).1 = τref i.1.1) ∧ K.Reflection τK ∧
              ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ₀ ∧ K.GoodArc δ := by
  classical
  obtain ⟨L,γ₀,hL,hLD,hγ₀,hfamily⟩ := exists_signal_reflected_geometry_state.{u} hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hsignal⟩ := hfamily γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod τref hrF B hB margin hmargin hband a ha ω hω hmatch ε η κ₀ hε hη hκ₀
  obtain ⟨A,hA,haA⟩ := finite_circle_coefficients_bound a ha
  obtain ⟨M₀,hM₀⟩ := (Set.finite_range (fun i => ∫ z, |F.density i z| ∂phaseHaar)).isCompact.isBounded.exists_norm_le
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hmass i : (∫ z, |F.density i z| ∂phaseHaar) ≤ M :=
    (le_abs_self _).trans ((hM₀ _ (mem_range_self i)).trans (le_max_left _ _))
  obtain ⟨κ,r,t,hκ,hr,ht,hphys,hbud⟩ := refresh_pair_error_budgets hγp.le hω hA hM hε
  obtain ⟨η₀,hη₀,hcoeff⟩ := coefficient_match_drift_budget F hd.continuous hdc a ha hκ hmatch
  let η₁ := min η₀ (min margin (η/2))
  have hη₁ : 0 < η₁ := lt_min hη₀ (lt_min hmargin (half_pos hη))
  have hη₁₀ : η₁ ≤ η₀ := min_le_left _ _
  have hη₁m : η₁ ≤ margin := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁η : η₁ ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,S,hrefresh⟩ := exists_neutral_reflected_geometry_state F hi hmod hrF hB
    (fun i => (hband i).2.trans (by linarith : D-margin ≤ D)) hr hη₁ hκ₀
    (signalPrimeProduct_pos L)
  refine ⟨g,S,?_⟩
  filter_upwards [hrefresh] with n hn
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,hGerror,hGtrack,τG,hτG,hrG,_hgoodG⟩ := hn
  have hB' := g.scale_pos hB hnp
  have hGband j : b ≤ |(G.m j:ℝ)/g.scale B n| := by
    obtain ⟨x,_hx,ha',_ht'⟩ := hGtrack j
    exact (normalized_band_under_drift (hband j.1).1 (hband j.1).2
      (ha'.trans_le hη₁m)).1.le
  have hcm := hcoeff (PassageOutputIndex (S n)) G Sigma.fst (g.scale B n)
    ((hGtrack.mono hη₁₀).density)
  obtain ⟨e,he,heb⟩ := transmission_sum_budget (S n) ht
  obtain ⟨g',T,htransmit⟩ := hsignal (PassageOutputIndex (S n)) G hGi hGmod τG hrG
    (g.scale B n) hB' hGband e (η/2) κ₀ he (half_pos hη) hκ₀
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,g',T,?_⟩
  filter_upwards [htransmit] with N hN
  obtain ⟨hNp,K,hKi,hKmod,hKV,hKm,hKerror,hKtrack,τK,hτK,hrK,hgoodK⟩ := hN
  refine ⟨hNp,K,hKi,hKmod,hKV,hKm,?_,?_,τK,?_,hrK,hgoodK⟩
  · intro i
    constructor
    · have hsecond := transmission_pair_physical G K (g'.Hcontinuous N) i
        (fun j => (hKerror j).1) (heb i).2
      have hsecond' : physicalError (outputVector G i ∘ passageChart (g.H n))
          (pairOutputVector K i ∘ passageChart (g'.H N) ∘ passageChart (g.H n)) < t := by
        change physicalError (outputVector G i ∘ passageChart (g.H n))
          ((pairOutputVector K i ∘ passageChart (g'.H N)) ∘ passageChart (g.H n)) < t
        rwa [physicalError_chart (g.Hcontinuous n).measurable]
      have hfirst : physicalError (packet (F.m i) (F.A i))
          (outputVector G i ∘ passageChart (g.H n)) < r := (hGerror i).1
      have hh := physicalError_triangle (continuous_packet (m := F.m i) (F.continuous_amplitude i))
        ((continuous_outputVector G i).comp (continuous_passageChart (g.Hcontinuous n)))
        (((continuous_pairOutputVector K i).comp (continuous_passageChart (g'.Hcontinuous N))).comp
          (continuous_passageChart (g.Hcontinuous n)))
      change physicalError (packet (F.m i) (F.A i))
        (pairOutputVector K i ∘ passageChart (g'.H N) ∘ passageChart (g.H n)) ≤ _ at hh
      simp only [Function.comp_assoc] at hh
      linarith
    · let p : ↥(S n i) → UnitAddCircle → ℝ := fun j => G.density ⟨i,j⟩
      let rr : ↥(S n i) → Fin (signalPrimeProduct L) :=
        fun j => signalResidue (signalPrimeProduct L) (G.m ⟨i,j⟩)
      let cc : ↥(S n i) → ℂ := fun j => d ((G.m ⟨i,j⟩:ℝ)/g.scale B n)
      let ee : UnitAddCircle → ℂ := fun z => fourier (-1) ((N:ℤ) • z)
      have hee : Continuous ee := (fourier (-1)).continuous.comp (continuous_zsmul (N:ℤ))
      have hT := transmission_pair_density K
        (fun j z => G.density j z*signalCircleModel (signalPrimeProduct L) γ (g.scale B n) d (G.m j) ((N:ℤ) • z))
        (fun j => (G.density_continuous j).mul
          ((continuous_signalCircleModel _ _ _ _ _).comp (continuous_zsmul (N:ℤ)))) i
        (fun j => (hKerror j).2) (heb i).1
      have hmodel : (fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z*
        signalCircleModel (signalPrimeProduct L) γ (g.scale B n) d (G.m ⟨i,j⟩) ((N:ℤ) • z)) =
          refreshSignalAggregate rr (signalUnitResidues (signalPrimeProduct L)) p cc γ ee := by
        funext z
        exact signal_sum_aggregate _ _ _ _ _ _ _ _
      rw [show (∫ z, |pairOutputDensity K i z-(∑ j : ↥(S n i), G.density ⟨i,j⟩ z*
        signalCircleModel (signalPrimeProduct L) γ (g.scale B n) d (G.m ⟨i,j⟩) ((N:ℤ) • z))| ∂phaseHaar) =
        ∫ z, |pairOutputDensity K i z-refreshSignalAggregate rr
          (signalUnitResidues (signalPrimeProduct L)) p cc γ ee z| ∂phaseHaar by rw [← hmodel]] at hT
      have hE : (∫ z, refreshResidueError rr p (F.density i) z ∂phaseHaar) < r := by
        rw [refresh_residue_integral_eq G (F.density i) (F.density_continuous i) _ hGm i]
        exact (hGerror i).2.2
      have hbound := refresh_transmit_L1 rr (signalUnitResidues (signalPrimeProduct L)) cc
        (fun j => G.density_continuous ⟨i,j⟩) (ha i) hee (F.density_continuous i)
        (continuous_pairOutputDensity K i) hγp.le (by positivity : 0 ≤ ω+κ)
        (fun j z => G.density_nonneg ⟨i,j⟩ z)
        (fun z => by simpa only [ee,fourier_apply,Circle.norm_coe] using (le_refl (1:ℝ)))
        (haA i) (fun j z hj => hcm ⟨i,j⟩ z hj)
      simp only [Fintype.card_fin] at hbound
      change _ ≤ _ at hbound
      apply hbound.trans_lt
      exact hbud _ _ _ (integral_nonneg (fun _ => abs_nonneg _)) (hmass i)
        (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))) hE hT
  · exact (hGtrack.trans hKtrack).mono (by linarith)
  · intro i
    rw [hτK,hτG]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

namespace ColoredState
variable {R : Type} [DecidableEq R] (C : ColoredState R)

public def Reflection (τR : R → R) : Prop :=
  ∃ τ : C.Index → C.Index, C.packets.Reflection τ ∧
    ∀ i, C.color (τ i) = τR (C.color i)

lemma Reflection.density {τR : R → R} (hr : C.Reflection τR)
    (hτR : Involutive τR) (r : R) (z : UnitAddCircle) :
    C.density (τR r) z = C.density r (-z) := by
  classical
  obtain ⟨τ,hτ,hcolor⟩ := hr
  let e := (hτ.involutive C.injective).toPerm
  change (∑ i, if C.color i = τR r then C.packets.density i z else 0) =
    ∑ i, if C.color i = r then C.packets.density i (-z) else 0
  rw [← Equiv.sum_comp e (fun i => if C.color i = τR r then C.packets.density i z else 0)]
  apply Finset.sum_congr rfl
  intro i _
  change (if C.color (τ i) = τR r then C.packets.density (τ i) z else 0) = _
  rw [hcolor,hτ.density]
  simp only [hτR.injective.eq_iff]

end ColoredState

/-- Symmetric actual refresh--signal pairs, retaining the complete good arc
with arbitrarily small excluded measure. -/
theorem exists_colored_reflected_signal {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (R : Type) [DecidableEq R], ∀ (C : ColoredState R),
      ∀ τR : R → R, C.Reflection τR →
      ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      ∀ (a : R → UnitAddCircle → ℂ), (∀ r, Continuous (a r)) →
      ∀ ω : ℝ, 0 ≤ ω → C.Matches d a ω →
      ∀ ε η κ : ℝ, 0 < ε → 0 < η → 0 < κ →
      ∀ᶠ N : ℕ in atTop, ∃ s : ColoredPair C N, s.Tracks η ∧
        s.output.Reflection τR ∧
        (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ s.final.GoodArc δ) ∧
        ∀ r,
        physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε ∧
        (∫ z, |s.output.density r z-C.density r z*
          colorFactor a (refreshedStrength (signalPrimeProduct L) γ) (N:ℤ) r z| ∂phaseHaar) <
            2*γ*ω*(∫ z, C.density r z ∂phaseHaar)+ε := by
  classical
  obtain ⟨L,γ₀,hL,hLD,hγ₀,hfamily⟩ := exists_refresh_transmit_reflected_state hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγ hγs
  obtain ⟨hsmall,hpair⟩ := hfamily γ hγ hγs
  refine ⟨hsmall,?_⟩
  intro R inst C τR hrC margin hmargin hband a ha ω hω hmatch ε η κ hε hη hκ
  obtain ⟨τ,hr,hτ⟩ := hrC
  obtain ⟨e,he,hecard,hecard2⟩ := finite_card_error_budget C.Index hε
  obtain ⟨g,S,hG⟩ := hpair C.Index C.packets C.injective C.spare τ hr C.scale C.scale_pos
    margin hmargin hband (fun i => a (C.color i)) (fun i => ha (C.color i))
    ω hω hmatch e η κ he hη hκ
  obtain ⟨n,hn⟩ := hG.exists
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,g',T,hK⟩ := hn
  filter_upwards [hK] with N hN
  obtain ⟨hNp,K,hKi,hKmod,hKV,hKm,herror,htrack,τK,hτK,hrK,hgoodK⟩ := hN
  let s : ColoredPair C N :=
    ⟨g,S n,n,hnp,G,hGi,hGmod,hGV,hGm,g',T N,hNp,K,hKi,hKmod,hKV,hKm⟩
  refine ⟨s,htrack,⟨τK,hrK,?_⟩,hgoodK,?_⟩
  · intro i
    change C.color ((τK i).1.1) = τR (C.color i.1.1)
    exact (congrArg C.color (hτK i)).trans (hτ i.1.1)
  · exact color_pair_errors C.packets K C.color a ha (g.Hcontinuous n) (g'.Hcontinuous N)
      N (refreshedStrength (signalPrimeProduct L) γ) he hecard hecard2 herror

end ThreeTorus
end
end

section

/-! Finite physical C-infinity restrictions, on both the map and inverse,
threaded through the actual refresh and transmission integer choices. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public structure PhysicalJetData where
  size : ℕ
  sign : Fin size → ℤ
  domain : Fin size → Set Cover
  compact : ∀ i, IsCompact (domain i)
  order : Fin size → ℕ

namespace PhysicalJetData

public def Close (Q : PhysicalJetData) (ε : ℝ) (F : PhysicalFrame) (V : ℝ → ℝ)
    (G : PhysicalFrame) (W : ℝ → ℝ) : Prop :=
  ∀ i x, x ∈ Q.domain i → dist
    (iteratedFDeriv ℝ (Q.order i) (G.mapLift W (Q.sign i)) x)
    (iteratedFDeriv ℝ (Q.order i) (F.mapLift V (Q.sign i)) x) ≤ ε

lemma close_refl (Q : PhysicalJetData) (F : PhysicalFrame) (V : ℝ → ℝ) :
    Q.Close 0 F V F V := by intro i x hx; simp

lemma Close.mono {Q : PhysicalJetData} {ε η : ℝ} {F G : PhysicalFrame} {V W : ℝ → ℝ}
    (h : Q.Close ε F V G W) (he : ε ≤ η) : Q.Close η F V G W :=
  fun i x hx => (h i x hx).trans he

lemma Close.trans {Q : PhysicalJetData} {ε η : ℝ} {F G H : PhysicalFrame}
    {V W U : ℝ → ℝ} (h : Q.Close ε F V G W) (h' : Q.Close η G W H U) :
    Q.Close (ε+η) F V H U := by
  intro i x hx
  exact (dist_triangle _ _ _).trans (by linarith [h i x hx,h' i x hx])

lemma eventually_next (Q : PhysicalJetData) (F : PhysicalFrame) {V : ℝ → ℝ}
    (g : PassageGeometryFamily V) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Q.Close ε F V (F.next g hV n) (fun a => (1+g.J₀ a/n)/n) := by
  have hj : ∀ᶠ n : ℕ in atTop, ∀ i : Fin Q.size, ∀ x ∈ Q.domain i,
      dist (iteratedFDeriv ℝ (Q.order i)
        (fun y => F.backward (Q.sign i) (g.correctedFamily (Q.sign i:ℝ)
          ((n:ℝ)⁻¹,g.Δ n) (F.forward y))) x)
        (iteratedFDeriv ℝ (Q.order i) (F.mapLift V (Q.sign i)) x) < ε := by
    apply eventually_all.2
    intro i
    simpa only [PhysicalFrame.mapLift,coverTwist,Function.comp_def,dist_comm] using
      (Metric.tendstoUniformlyOn_iff.1 (g.physical_jets_tendsto hV hJ F.forward_smooth
        (F.backward_smooth (Q.sign i)) (Q.sign i:ℝ) (Q.compact i) (Q.order i))) ε hε
  filter_upwards [hj,eventually_gt_atTop 0] with n hn hnp
  intro i x hx
  rw [F.next_mapLift g hV hnp]
  exact (hn i x hx).le

end PhysicalJetData

namespace ColoredPair
variable {R : Type} {C : ColoredState R} {N : ℕ} (s : ColoredPair C N)

public def nextFrame (F : PhysicalFrame) : PhysicalFrame :=
  (F.next s.refresh C.packets.smooth_speed s.n).next s.transmit s.middle.smooth_speed N

lemma nextFrame_chart (F : PhysicalFrame) : (s.nextFrame F).chart = F.chart.trans s.chart := by
  apply Equiv.ext
  intro x
  rfl

end ColoredPair

end ThreeTorus
end
end

section

/-! Unconditional neutral passage for general spare-dependent amplitudes and
possibly repeated old modes. Cutoffs and old families are fixed before all
jitter and passage-integer selections. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Generic actual neutral output. It intentionally does not assert
injectivity of the new modes: the first support separation does not give it. -/
theorem exists_general_neutral {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {c : ℕ} (hc : 0 < c)
    (h0 : ∀ x : ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ : ι → ℝ → UnitAddCircle → ℝ)
    (hχs : ∀ i, CylinderSmooth (χ i).uncurry)
    (hχc : ∀ i, HasCompactSupport (χ i).uncurry)
    (hχ0 : ∀ i a, χ i 0 a = 0)
    (hχb : ∀ i s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1)
    (hχW : ∀ i (C : Set ℝ) a s, stationaryWeight C
      (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s a = 1)
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ, ∃ g : PassageGeometryFamily F.V,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ 0 < L ∧ g.c = c ∧
      g.J = neutralJitter cut L 0 ∧ g.J₀ = neutralJitterReal cut L 0 ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          ∃ G : PassagePackets (PassageOutputIndex (S n)),
            G.SpareIndependent ∧ G.V = (fun x => (1+g.J₀ x/n)/n) ∧
            (∀ i, G.m i = i.2.val) ∧
            (∀ i, G.A i = retainedAmplitude (neutralCircleCutoff cut) (χ i.1)
              (F.m i.1) g.H (F.A i.1) n i.2.val) ∧
            (∀ i, G.A₀ i = retainedRealAmplitude cut.ψ (χ i.1) (F.m i.1) (g.H n)
              (F.A i.1) ((i.2.val:ℝ)/n) i.2.val) ∧
            G.GoodArc δ ∧
            ∀ i, (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
              (∫ z, |outputDensity G i z-F.marginalDensity i z| ∂phaseHaar) < ε := by
  classical
  obtain ⟨B,hB,hAB⟩ := F.amplitude_bound
  have hden : 0 < 32*(B+1) := by positivity
  obtain ⟨δ,hδ,hδall⟩ := exists_between (lt_min
    (lt_min (by norm_num : (0:ℝ)<1/8) (div_pos hε hden)) hκ)
  have hδhi := hδall.trans_le (min_le_left _ _)
  have hδκ := hδall.trans_le (min_le_right _ _)
  have hδ' : δ < 1/8 := hδhi.trans_le (min_le_left _ _)
  have hδB : 8*δ*B < ε/4 := by
    have hh := (lt_div_iff₀ hden).mp (hδhi.trans_le (min_le_right _ _))
    nlinarith
  let cut := lawCutoffs δ hδ hδ'
  let Fc := F.carrier (c:ℤ)
  have hXc i : Continuous (χ i).uncurry := (hχs i).continuous
  have hXW i s a : stationaryWeight (Icc (Fc.l-Fc.R) (Fc.u+Fc.R))
      (fun x => (Fc.m i:ℝ)*Fc.V x) (Fc.A₀ i a) s ≠ 0 → χ i s a = 1 := by
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using
      hχW i (Icc (F.l-F.R) (F.u+F.R)) a s
  have hzero i : 0 ∉ (fun x => (Fc.m i:ℝ)*Fc.V x) '' Icc Fc.l Fc.u := by
    rintro ⟨x,_hx,he⟩
    have hh : (F.m i:ℝ)*((c:ℝ)+F.V x) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast F.nonzero i) (h0 x)
    exact hh (by simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using he)
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,_hC,hrest⟩ :=
    exists_simultaneous_neutral_passage Fc.nonzero Fc.lift_matches Fc.two Fc.continuous_lift
      Fc.continuous_deriv Fc.smooth_lift Fc.support_lift Fc.lo Fc.uo Fc.lu Fc.Rpos
      Fc.periodic Fc.smooth_speed Fc.positive_deriv hzero Fc.continuous_amplitude Fc.smooth_amplitude
      (B := fun _ => B) (fun _ => hB) hAB cut hδ hδ' hχs hXc hχc hχ0 hχb hXW
  have hsmall : 0 < ε/4 := by positivity
  have hCT i : ∀ᶠ L : ℝ in atTop, C i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  obtain ⟨L,hL,hCL⟩ := ((eventually_gt_atTop (0:ℝ)).and ((Filter.eventually_all).mpr hCT)).exists
  obtain ⟨hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ := hrest L hL 0
  let g : PassageGeometryFamily F.V := {
    c := c, c_pos := hc, Δ := Δ, H := H,
    J := neutralJitter cut L 0, J₀ := neutralJitterReal cut L 0,
    Jmatch := fun _ => rfl, Jcontinuous := continuous_neutralJitter cut L 0,
    delta_bound := hΔ, delta_tendsto := hΔt, Hcontinuous := hHc,
    Hformula := by simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hHe,
    geometry := hgeo,
    graph := by simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hgraph,
    convergence := by simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hlimit }
  refine ⟨δ,cut,L,g,hδ,hδ',hδκ,hL,rfl,rfl,rfl,S,hTE,?_⟩
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0 := hn.1
  let Hl (n : ℕ) (x : ℝ) := (n:ℝ)*((∫ t in 0..x, Fc.V t)+Δ n*x)
  have hHl n : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n) :=
    contDiff_const.mul ((contDiff_real_primitive Fc.smooth_speed).add (contDiff_const.mul contDiff_id))
  have hJs := neutralJitterReal_smooth cut L 0
  have hJd x (hx : x ∈ Ioo δ (1-δ)) : 0 < deriv (neutralJitterReal cut L 0) x := by
    rw [neutralJitterReal_deriv cut hδ L 0 hx]
    exact hL
  obtain ⟨G,hGm,hGA,hGA₀,hGV,hGo,hGl,hGu,hGmod⟩ := literal_output_packets
    F.m F.A H Hl χ (S n) (hSN n hn0) F.continuous_amplitude F.smooth_amplitude
    hχs hXc hHc hHl hHe cut hδ hδ' (neutralJitterReal_periodic cut L 0) hJs hJd hn0
  have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff cut (x:UnitAddCircle) = cut.ψ x := by
    intro x hx
    rw [neutralCircleCutoff_coe]
    exact periodize_eq_on_unit ((subset_tsupport cut.ψ).trans
      (cut.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
  have hsψ : tsupport cut.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
    intro x hx
    have hh := cut.ψ_support hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have hJinj : InjOn (neutralJitterReal cut L 0) (Ioo δ (1-δ)) := by
    intro x hx y hy he
    rw [neutralJitterReal_affine cut hδ L 0 ⟨hx.1.le,hx.2.le⟩,
      neutralJitterReal_affine cut hδ L 0 ⟨hy.1.le,hy.2.le⟩] at he
    nlinarith
  have hGden (i : PassageOutputIndex (S n)) : G.density i =
      exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0) (neutralCircleCutoff cut)
        (χ i.1) (F.m i.1) H (F.A i.1) {i.2.val} n := by
    apply literal_packet_canonical_density G hGmod i (hGm i) (hGA i) ?_
      (continuous_neutralJitter cut L 0) hJs (fun _ _ => rfl) isOpen_Ioo hJinj
      (fun x hx => (hJd x hx).ne') (continuous_neutralCircleCutoff cut) cut.ψ_smooth cut.ψ_compact
      heψ hsψ (hXc i.1) (hχs i.1) hHc hHl hHe (F.continuous_amplitude i.1)
      (F.smooth_amplitude i.1) hn0
    intro a
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    change (G.V x:UnitAddCircle) = _
    rw [hGV]
    rfl
  have hgroup i : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
      (neutralCircleCutoff cut) (χ i) (F.m i) H (F.A i) (S n i) n = outputDensity G i := by
    have hh := exactRetainedPacketDensity_filtered_singletons (m := F.m i) hJs isOpen_Ioo hJinj
      (fun x hx => (hJd x hx).ne') cut.ψ_smooth cut.ψ_compact heψ hsψ (hχs i)
      hHl hHe (F.smooth_amplitude i) hn0 (hSN n hn0 i) (fun _ => True)
    simp only [Finset.filter_true,ite_true] at hh
    rw [hh]
    unfold outputDensity
    simp_rw [hGden]
  refine ⟨hn0,G,hGmod,hGV,hGm,hGA,hGA₀,⟨hGo,hGl,hGu,?_⟩,?_⟩
  · intro x hx
    rw [hGV]
    exact positive_deriv_new_speed hn0 (hJd x hx)
  · intro i
    have hh := hn.2 i
    dsimp only at hh
    rw [show Fc.m = F.m from rfl,show Fc.A = F.A from rfl] at hh
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) χ H n hGm hGA i
    have hde : (∫ z, |outputDensity G i z-Fc.marginalDensity i z| ∂phaseHaar) =
        ∫ z, |outputDensity G i z-F.marginalDensity i z| ∂phaseHaar := by
      apply integral_congr_ae
      filter_upwards [F.marginalDensity_carrier (c:ℤ) i] with z hz
      rw [hz]
    change _ ∧ (∫ z, |outputDensity G i z-F.marginalDensity i z| ∂phaseHaar) < ε
    rw [← hv] at hh
    refine ⟨hh.1.trans (by linarith),?_⟩
    have hds : (∫ z, |outputDensity G i z-Fc.marginalDensity i z| ∂phaseHaar) < C i/L+4*δ*B+ε/4 := by
      change (∫ z, |outputDensity G i z-foldCircleDensity (fun s => ∫ a,
        stationaryWeight (Icc (Fc.l-Fc.R) (Fc.u+Fc.R)) (fun x => (Fc.m i:ℝ)*Fc.V x)
          (Fc.A₀ i a) s ∂AddCircle.haarAddCircle) z| ∂phaseHaar) < _
      rw [← hgroup]
      exact hh.2.1
    rw [hde] at hds
    exact hds.trans (by linarith [hCL i])

end ThreeTorus
end
end

section

/-! Actual general neutral steps with arbitrary repeated indices, carrying the
literal coefficient formulas, physical charts and controlled cover jets. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public structure NeutralStep {ι : Type*} (F : PassagePackets ι) where
  δ : ℝ
  cut : LawCutoffs δ
  L : ℝ
  δpos : 0 < δ
  δsmall : δ < 1/8
  Lpos : 0 < L
  geometry : PassageGeometryFamily F.V
  jitter : geometry.J₀ = neutralJitterReal cut L 0
  n : ℕ
  positive : 0 < n
  χ : ι → ℝ → UnitAddCircle → ℝ
  S : ι → Finset ℤ
  indices : ∀ i j, j ∈ S i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0
  final : PassagePackets (PassageOutputIndex S)
  spare : final.SpareIndependent
  speed : final.V = (fun x => (1+geometry.J₀ x/n)/n)
  mode : ∀ i, final.m i = i.2.val
  amplitude : ∀ i, final.A i = retainedAmplitude (neutralCircleCutoff cut) (χ i.1)
    (F.m i.1) geometry.H (F.A i.1) n i.2.val
  lift : ∀ i, final.A₀ i = retainedRealAmplitude cut.ψ (χ i.1) (F.m i.1) (geometry.H n)
    (F.A i.1) ((i.2.val:ℝ)/n) i.2.val
  good : final.GoodArc δ

namespace NeutralStep
variable {ι : Type*} {F : PassagePackets ι} (s : NeutralStep F)

public def chart : Equiv.Perm TripleTorus := passageChart (s.geometry.H s.n)
public def nextFrame (frame : PhysicalFrame) : PhysicalFrame :=
  frame.next s.geometry F.smooth_speed s.n

lemma nextFrame_chart (frame : PhysicalFrame) :
    (s.nextFrame frame).chart = frame.chart.trans s.chart := rfl

lemma nonzero (i : ι) (j : ℤ) (hj : j ∈ s.S i) : j ≠ 0 := by
  simpa only [s.mode] using s.final.nonzero ⟨i,⟨j,hj⟩⟩

lemma reflection {τ : ι → ι} (hr : F.Reflection τ) (hτ : Involutive τ)
    (hχ : ∀ i x a, s.χ (τ i) x a = s.χ i (-x) a) :
    ∃ τG : PassageOutputIndex s.S → PassageOutputIndex s.S,
      (∀ i, (τG i).1 = τ i.1) ∧ Involutive τG ∧ s.final.Reflection τG := by
  have hs (i : ι) (j : ℤ) : j ∈ s.S (τ i) ↔ -j ∈ s.S i := by
    rw [s.indices,s.indices]
    simp only [hχ,Int.cast_neg,neg_div]
  obtain ⟨τG,hparent,hrG⟩ := literal_output_reflection F hr (neutralCircleCutoff s.cut)
    s.cut.ψ s.χ s.geometry.H s.n s.S hs hχ s.final s.mode s.amplitude s.lift
  refine ⟨τG,hparent,?_,hrG⟩
  intro i
  have h₁ : (τG (τG i)).1 = i.1 := by rw [hparent,hparent,hτ]
  have h₂ : (τG (τG i)).2.val = i.2.val := by
    rw [← s.mode,hrG.index,hrG.index,neg_neg,s.mode]
  have hext (a b : PassageOutputIndex s.S) (hp : a.1 = b.1) (hm : a.2.val = b.2.val) : a = b := by
    rcases a with ⟨a,ja⟩
    rcases b with ⟨b,jb⟩
    dsimp only at hp hm
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hm)
  exact hext _ _ h₁ h₂

end NeutralStep

/-- Finite physical restrictions are imposed only after the coefficients,
cutoffs, carrier, broad jitter and its rounding sequence have all been fixed. -/
theorem exists_controlled_neutral {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {c : ℕ} (hc : 0 < c)
    (h0 : ∀ x : ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ : ι → ℝ → UnitAddCircle → ℝ)
    (hχs : ∀ i, CylinderSmooth (χ i).uncurry)
    (hχc : ∀ i, HasCompactSupport (χ i).uncurry)
    (hχ0 : ∀ i a, χ i 0 a = 0)
    (hχb : ∀ i x a, 0 ≤ χ i x a ∧ χ i x a ≤ 1)
    (hχW : ∀ i (C : Set ℝ) a x, stationaryWeight C
      (fun t => (F.m i:ℝ)*((c:ℝ)+F.V t)) (F.A₀ i a) x ≠ 0 → χ i x a = 1)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ s : NeutralStep F, s.χ = χ ∧ s.geometry.c = c ∧ s.δ < κ ∧
      Q.Close ζ frame F.V (s.nextFrame frame) s.final.V ∧
      ∀ i, (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
        outputVector s.final i (s.chart x)‖^2 ∂tripleVolume) < ε ∧
        (∫ z, |outputDensity s.final i z-F.marginalDensity i z| ∂phaseHaar) < ε := by
  classical
  obtain ⟨δ,cut,L,g,hδ,hδ',hδκ,hL,hgc,_hgJ,hgJ₀,S,hS,hgood⟩ :=
    exists_general_neutral F hc h0 χ hχs hχc hχ0 hχb hχW hε hκ
  have hJs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀ := by
    rw [hgJ₀]
    exact neutralJitterReal_smooth cut L 0
  obtain ⟨n,hn,hjet⟩ := (hgood.and (Q.eventually_next frame g F.smooth_speed hJs hζ)).exists
  obtain ⟨hnp,G,hGmod,hGV,hGm,hGA,hGA₀,hGgood,herr⟩ := hn
  let s : NeutralStep F := ⟨δ,cut,L,hδ,hδ',hL,g,hgJ₀,n,hnp,χ,S n,hS n hnp,
    G,hGmod,hGV,hGm,hGA,hGA₀,hGgood⟩
  refine ⟨s,rfl,hgc,hδκ,?_,herr⟩
  change Q.Close ζ frame F.V (frame.next g F.smooth_speed n) G.V
  rw [hGV]
  exact hjet

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- An arbitrary cofinal restriction may be imposed on the LAST integer. No
passage or smooth producer is assumed by this restriction. -/
theorem exists_controlled_neutral_eventually {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {c : ℕ} (hc : 0 < c)
    (h0 : ∀ x : ℝ, (c:ℝ)+F.V x ≠ 0)
    (χ : ι → ℝ → UnitAddCircle → ℝ)
    (hχs : ∀ i, CylinderSmooth (χ i).uncurry)
    (hχc : ∀ i, HasCompactSupport (χ i).uncurry)
    (hχ0 : ∀ i a, χ i 0 a = 0)
    (hχb : ∀ i x a, 0 ≤ χ i x a ∧ χ i x a ≤ 1)
    (hχW : ∀ i (C : Set ℝ) a x, stationaryWeight C
      (fun t => (F.m i:ℝ)*((c:ℝ)+F.V t)) (F.A₀ i a) x ≠ 0 → χ i x a = 1)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    (P : ℕ → Prop) (hP : ∀ᶠ n : ℕ in atTop, P n)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ s : NeutralStep F, s.χ = χ ∧ s.geometry.c = c ∧ s.δ < κ ∧ P s.n ∧
      Q.Close ζ frame F.V (s.nextFrame frame) s.final.V ∧
      ∀ i, physicalError (packet (F.m i) (F.A i))
        (outputVector s.final i ∘ s.chart) < ε ∧
        (∫ z, |outputDensity s.final i z-F.marginalDensity i z| ∂phaseHaar) < ε := by
  classical
  obtain ⟨δ,cut,L,g,hδ,hδ',hδκ,hL,hgc,_hgJ,hgJ₀,S,hS,hgood⟩ :=
    exists_general_neutral F hc h0 χ hχs hχc hχ0 hχb hχW hε hκ
  have hJs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀ := by
    rw [hgJ₀]
    exact neutralJitterReal_smooth cut L 0
  obtain ⟨n,⟨hn,hjet⟩,hPn⟩ :=
    ((hgood.and (Q.eventually_next frame g F.smooth_speed hJs hζ)).and hP).exists
  obtain ⟨hnp,G,hGmod,hGV,hGm,hGA,hGA₀,hGgood,herr⟩ := hn
  let s : NeutralStep F := ⟨δ,cut,L,hδ,hδ',hL,g,hgJ₀,n,hnp,χ,S n,hS n hnp,
    G,hGmod,hGV,hGm,hGA,hGA₀,hGgood⟩
  refine ⟨s,rfl,hgc,hδκ,hPn,?_,herr⟩
  change Q.Close ζ frame F.V (frame.next g F.smooth_speed n) G.V
  rw [hGV]
  exact hjet

lemma compact_cylinder_gap {ι : Type*} [Finite ι]
    (χ : ι → ℝ → UnitAddCircle → ℝ)
    (hc : ∀ i, HasCompactSupport (χ i).uncurry)
    (h0 : ∀ i, tsupport (χ i).uncurry ⊆ {p | p.1 ≠ 0}) :
    ∃ a : ℝ, 0 < a ∧ ∀ i x z, χ i x z ≠ 0 → a ≤ |x| := by
  let E : Set ℝ := ⋃ i, Prod.fst '' tsupport (χ i).uncurry
  have hE : IsCompact E := isCompact_iUnion (fun i => (hc i).image continuous_fst)
  have hz : 0 ∉ E := by
    rintro ⟨_,⟨i,rfl⟩,p,hp,he⟩
    exact h0 i hp he
  obtain ⟨a,ha,haE⟩ := Metric.mem_nhds_iff.1 (hE.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨a,ha,?_⟩
  intro i x z hx
  by_contra h
  have hxE : x ∈ E := mem_iUnion.2 ⟨i,⟨(x,z),subset_tsupport _ hx,rfl⟩⟩
  exact haE (by simpa [Metric.mem_ball,Real.dist_eq] using lt_of_not_ge h) hxE

lemma eventually_retained_indices_large {ι : Type*}
    (χ : ι → ℝ → UnitAddCircle → ℝ) {a : ℝ} (ha : 0 < a)
    (hχ : ∀ i x z, χ i x z ≠ 0 → a ≤ |x|) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i (j : ℤ), (∃ z, χ i ((j:ℝ)/n) z ≠ 0) → K < |(j:ℝ)| := by
  have hn : ∀ᶠ n : ℕ in atTop, K/a < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hn,eventually_gt_atTop 0] with n hn hnp
  intro i j hj
  obtain ⟨z,hz⟩ := hj
  have hr : (0:ℝ) < n := by exact_mod_cast hnp
  have hh := hχ i _ z hz
  rw [abs_div,abs_of_pos hr] at hh
  have hk : K < a*(n:ℝ) := (div_lt_iff₀ ha).mp hn |>.trans_eq (mul_comm _ _)
  exact hk.trans_le ((le_div_iff₀ hr).mp hh)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- The simultaneous-list version of neutral cutoffs: repeated occurrences of
one angular mode share exactly the same cutoff, whereas different modes have
disjoint retained sets. In particular F and H are not falsely declared
orthogonal to one another. -/
theorem mode_grouped_neutral_cutoffs {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (τ : ι → ι) (_hτ : Involutive τ) (hr : F.Reflection τ) :
    ∃ c : ℕ, 0 < c ∧ (∀ x : ℝ, (c:ℝ)+F.V x ≠ 0) ∧
      ∃ χ : ι → ℝ → UnitAddCircle → ℝ,
        (∀ i, CylinderSmooth (χ i).uncurry ∧ HasCompactSupport (χ i).uncurry ∧
          tsupport (χ i).uncurry ⊆ {p | p.1 ≠ 0} ∧
          (∀ s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1) ∧
          ∀ (C : Set ℝ) a s, stationaryWeight C
            (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s a = 1) ∧
        (∀ i j, F.m i ≠ F.m j → Disjoint (tsupport (χ i).uncurry) (tsupport (χ j).uncurry)) ∧
        (∀ i j, F.m i = F.m j → χ i = χ j) ∧
        (∀ i s a, χ (τ i) s a = χ i (-s) a) := by
  classical
  let m : Option ι → ℤ := fun i => i.elim 1 F.m
  have hm (i : Option ι) : m i ≠ 0 := by
    cases i with
    | none => norm_num [m]
    | some i => exact F.nonzero i
  obtain ⟨c,hc,hc0,hsep⟩ := exists_integral_speed_separation m F.periodic.lift hm F.speed_continuous
  let V : ℝ → ℝ := fun x => (c:ℝ)+F.V x
  have h0 (x : ℝ) : V x ≠ 0 := by simpa [m,V] using hc0 none (x:UnitAddCircle)
  have hV : Continuous V := continuous_const.add F.smooth_speed.continuous
  let M := ↥(range F.m)
  let : Finite M := (finite_range F.m).to_subtype
  let a (i : ι) : M := ⟨F.m i,mem_range_self i⟩
  let negM (k : M) : M := ⟨-k.val,by
    obtain ⟨i,hi⟩ := k.property
    exact ⟨τ i,by simp only [hr.index,hi]⟩⟩
  have hneg (i : ι) : a (τ i) = negM (a i) := Subtype.ext (hr.index i)
  have hnn (k : M) : negM (negM k) = k := Subtype.ext (neg_neg _)
  let E (k : M) : Set (ℝ × UnitAddCircle) :=
    ⋃ i : {i : ι // F.m i = k.val}, stationaryImage (F.m i.val) V (F.cylinderCore i.val)
  have hEc k : IsCompact (E k) := isCompact_iUnion (fun i =>
    stationaryImage_compact hV (F.cylinderCore_compact i.val))
  have hEd : Pairwise (Disjoint on E) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,pi,hpi,hip⟩ := mem_iUnion.mp hp
    obtain ⟨j,pj,hpj,hjp⟩ := mem_iUnion.mp hq
    have hh := congrArg Prod.fst (hip.trans hjp.symm)
    have hij := hsep (some i.val) (some j.val) (pi.1:UnitAddCircle) (pj.1:UnitAddCircle) hh
    exact hkl (Subtype.ext (i.property.symm.trans (hij.trans j.property)))
  let U : Set (ℝ × UnitAddCircle) := {p | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have hEU k : E k ⊆ U := by
    intro p hp
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hp
    exact mul_ne_zero (by exact_mod_cast F.nonzero i.val) (h0 q.1)
  obtain ⟨ξ,hξ,hξd⟩ := finite_disjoint_cylinder_cutoffs E (fun _ => U) hEc (fun _ => hU) hEU hEd
  let χ : ι → ℝ → UnitAddCircle → ℝ := fun i s z => ξ (a i) (s,z)*ξ (negM (a i)) (-s,z)
  have hsub i : tsupport (χ i).uncurry ⊆ tsupport (ξ (a i)) := tsupport_mul_subset_left
  have hre i {s : ℝ} {z : UnitAddCircle} (hs : (s,z) ∈ stationaryImage (F.m i) V (F.cylinderCore i)) :
      (-s,z) ∈ E (negM (a i)) := by
    obtain ⟨p,hp,he⟩ := hs
    refine mem_iUnion.mpr ⟨⟨τ i,hr.index i⟩,p,(F.reflection_cylinderCore hr i).symm ▸ hp,?_⟩
    apply Prod.ext
    · change (F.m (τ i):ℝ)*V p.1 = -s
      rw [hr.index,Int.cast_neg,neg_mul]
      exact congrArg Neg.neg (show (F.m i:ℝ)*V p.1 = s from congrArg Prod.fst he)
    · exact (show p.2 = z from congrArg Prod.snd he)
  have hsE (i : ι) (C : Set ℝ) (a : UnitAddCircle) (s : ℝ)
      (hs : stationaryWeight C (fun x => (F.m i:ℝ)*V x) (F.A₀ i a) s ≠ 0) :
      (s,a) ∈ stationaryImage (F.m i) V (F.cylinderCore i) := by
    obtain ⟨x,hx,hxs⟩ := stationaryWeight_support_subset
      (show support (F.A₀ i a) ⊆ {x | (x,a) ∈ F.cylinderCore i} from
        fun x hx => F.support_subset_cylinderCore i a hx) hs
    exact ⟨(x,a),hx,Prod.ext hxs rfl⟩
  refine ⟨c,hc,h0,χ,fun i => ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (hξ (a i)).1.mul ((hξ (negM (a i))).1.comp (contDiff_fst.neg.prodMk contDiff_snd))
  · exact (hξ (a i)).2.1.mul_right
  · exact (hsub i).trans (hξ (a i)).2.2.1
  · intro s z
    exact ⟨mul_nonneg ((hξ (a i)).2.2.2.1 (s,z)).1 ((hξ (negM (a i))).2.2.2.1 (-s,z)).1,
      (mul_le_mul ((hξ (a i)).2.2.2.1 (s,z)).2 ((hξ (negM (a i))).2.2.2.1 (-s,z)).2
        ((hξ (negM (a i))).2.2.2.1 (-s,z)).1 zero_le_one).trans (by norm_num)⟩
  · intro C z s hs
    have hse := hsE i C z s hs
    have h1 := ((hξ (a i)).2.2.2.2 (s,z) (mem_iUnion.mpr ⟨⟨i,rfl⟩,hse⟩)).self_of_nhds
    have h2 := ((hξ (negM (a i))).2.2.2.2 (-s,z) (hre i hse)).self_of_nhds
    change ξ (a i) (s,z) = 1 at h1
    change ξ (negM (a i)) (-s,z) = 1 at h2
    simp only [χ,h1,h2,one_mul]
  · intro i j hij
    exact (hξd (fun h => hij (congrArg Subtype.val h))).mono (hsub i) (hsub j)
  · intro i j hij
    have he : a i = a j := Subtype.ext hij
    simp only [χ,he]
  · intro i s z
    simp only [χ,hneg,hnn,neg_neg,mul_comm]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- A repeated-mode neutral cutoff, independent of the spare coordinate.
Separation is in scalar frequency, not just on the cylinder. -/
theorem scalar_grouped_neutral_cutoffs {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {τ : ι → ι} (hr : F.Reflection τ) :
    ∃ c : ℕ, 0 < c ∧ (∀ x : ℝ, (c:ℝ)+F.V x ≠ 0) ∧
      ∃ χ : ι → ℝ → ℝ,
        (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
          χ i 0=0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
          ∀ (C : Set ℝ) a s, stationaryWeight C
            (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s=1) ∧
        (∀ i j, F.m i ≠ F.m j → Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
        (∀ i j, F.m i=F.m j → χ i=χ j) ∧
        ∀ i s, χ (τ i) s=χ i (-s) := by
  classical
  let m : Option ι → ℤ := fun i => i.elim 1 F.m
  have hm (i : Option ι) : m i ≠ 0 := by
    cases i with
    | none => norm_num [m]
    | some i => exact F.nonzero i
  obtain ⟨c,hc,hc0,hsep⟩ := exists_integral_speed_separation m F.periodic.lift hm F.speed_continuous
  let V : ℝ → ℝ := fun x => (c:ℝ)+F.V x
  have h0 (x : ℝ) : V x ≠ 0 := by simpa [m,V] using hc0 none (x:UnitAddCircle)
  have hV : Continuous V := continuous_const.add F.smooth_speed.continuous
  let M := ↥(range F.m)
  let : Finite M := (finite_range F.m).to_subtype
  let a (i : ι) : M := ⟨F.m i,mem_range_self i⟩
  let negM (k : M) : M := ⟨-k.val,by
    obtain ⟨i,hi⟩ := k.property
    exact ⟨τ i,by simp only [hr.index,hi]⟩⟩
  have hneg (i : ι) : a (τ i)=negM (a i) := Subtype.ext (hr.index i)
  have hnn (k : M) : negM (negM k)=k := Subtype.ext (neg_neg _)
  let E (k : M) := (fun x => (k.val:ℝ)*V x) '' Icc F.l F.u
  have hEc k : IsCompact (E k) := isCompact_Icc.image (continuous_const.mul hV)
  have hEd : Pairwise (Disjoint on E) := by
    intro k l hkl
    obtain ⟨i,hi⟩ := k.property
    obtain ⟨j,hj⟩ := l.property
    apply Set.disjoint_left.mpr
    rintro s ⟨x,_hx,hx⟩ ⟨y,_hy,hy⟩
    have he : (F.m i:ℝ)*((c:ℝ)+F.V x)=(F.m j:ℝ)*((c:ℝ)+F.V y) := by
      rw [hi,hj]; exact hx.trans hy.symm
    exact hkl (Subtype.ext (hi.symm.trans ((hsep (some i) (some j) (x:UnitAddCircle) (y:UnitAddCircle) he).trans hj)))
  have hEU k : E k ⊆ ({0}:Set ℝ)ᶜ := by
    rintro s ⟨x,_hx,rfl⟩ hs
    obtain ⟨i,hi⟩ := k.property
    exact mul_ne_zero (by rw [← hi]; exact_mod_cast F.nonzero i) (h0 x) hs
  obtain ⟨ξ,hξ,hξd⟩ := finite_disjoint_frequency_cutoffs E (fun _ => ({0}:Set ℝ)ᶜ)
    hEc (fun _ => isOpen_compl_singleton) hEU hEd
  let χ : ι → ℝ → ℝ := fun i s => ξ (a i) s*ξ (negM (a i)) (-s)
  have hsub i : tsupport (χ i) ⊆ tsupport (ξ (a i)) := tsupport_mul_subset_left
  have hre (k : M) {s : ℝ} (hs : s ∈ E k) : -s ∈ E (negM k) := by
    obtain ⟨x,hx,rfl⟩ := hs
    exact ⟨x,hx,by simp only [negM,Int.cast_neg,neg_mul]⟩
  refine ⟨c,hc,h0,χ,fun i => ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (hξ (a i)).1.mul ((hξ (negM (a i))).1.comp contDiff_id.neg)
  · exact (hξ (a i)).2.1.mul_right
  · by_contra hn
    exact (hξ (a i)).2.2.1 (hsub i (subset_tsupport (χ i) hn)) rfl
  · intro s
    exact ⟨mul_nonneg ((hξ (a i)).2.2.2.1 s).1 ((hξ (negM (a i))).2.2.2.1 (-s)).1,
      (mul_le_mul ((hξ (a i)).2.2.2.1 s).2 ((hξ (negM (a i))).2.2.2.1 (-s)).2
        ((hξ (negM (a i))).2.2.2.1 (-s)).1 zero_le_one).trans (by norm_num)⟩
  · intro C z s hs
    have he : s ∈ E (a i) := stationaryWeight_support_subset
      ((F.support_lift i z).trans Ioc_subset_Icc_self) hs
    have h1 := ((hξ (a i)).2.2.2.2 s he).self_of_nhds
    have h2 := ((hξ (negM (a i))).2.2.2.2 (-s) (hre _ he)).self_of_nhds
    change ξ (a i) s=1 at h1
    change ξ (negM (a i)) (-s)=1 at h2
    simp only [χ,h1,h2,one_mul]
  · intro i j hij
    exact (hξd (fun h => hij (congrArg Subtype.val h))).mono (hsub i) (hsub j)
  · intro i j hij
    have he : a i=a j := Subtype.ext hij
    simp only [χ,he]
  · intro i s
    simp only [χ,hneg,hnn,neg_neg,mul_comm]

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Whitening ===
section

namespace OAI

/-! Exact coefficient-space spectral whitening, including the zero-density set. -/

section

/-!
Exact coefficient-space whitening, including the zero
set of the spectral density. The frequency map is arbitrary; for torus packets
it is `(m,u,a) ↦ m φ(u) mod 1`. No nonvanishing of the density is imposed.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
namespace ThreeTorus

/-- Squared modulus as a nonnegative measure density. -/
public def energyWeight {X : Type*} (F : X → ℂ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (‖F x‖ ^ 2)

lemma measurable_energyWeight {X : Type*} [MeasurableSpace X] {F : X → ℂ}
    (hF : Measurable F) : Measurable (energyWeight F) :=
  (hF.norm.pow_const 2).ennreal_ofReal

lemma energyWeight_mul {X : Type*} (a F : X → ℂ) :
    energyWeight (fun x => a x * F x) = energyWeight F * energyWeight a := by
  funext x
  simp only [energyWeight, norm_mul, mul_pow, Pi.mul_apply,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_comm _ _

/-- Spectral multipliers act by multiplying the pushforward energy density. -/
lemma energy_map_multiplier {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F : X → ℂ} {p : Y → ℝ≥0∞}
    (hζ : Measurable ζ) (hF : Measurable F) (hp : Measurable p)
    (hpush : (μ.withDensity (energyWeight F)).map ζ = ν.withDensity p)
    {a : Y → ℂ} (ha : Measurable a) :
    (μ.withDensity (energyWeight (fun x => a (ζ x) * F x))).map ζ =
      ν.withDensity (p * energyWeight a) := by
  rw [energyWeight_mul]
  change (μ.withDensity (energyWeight F * (energyWeight a ∘ ζ))).map ζ = _
  rw [withDensity_mul μ (measurable_energyWeight hF)
    ((measurable_energyWeight ha).comp hζ),
    map_withDensity_comp _ hζ (measurable_energyWeight ha), hpush,
    ← withDensity_mul ν hp (measurable_energyWeight ha)]

/-- A coefficient is zero almost everywhere over the zero set of its spectral density. -/
lemma energy_zero_fiber {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hp : Measurable p)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y))) :
    ∀ᵐ x ∂μ, p (ζ x) = 0 → F x = 0 := by
  have hs : MeasurableSet {y | p y = 0} := measurableSet_eq_fun hp measurable_const
  have hz : (μ.withDensity (energyWeight F)) (ζ ⁻¹' {y | p y = 0}) = 0 := by
    rw [← Measure.map_apply hζ hs, hpush, withDensity_apply _ hs]
    apply setLIntegral_eq_zero hs
    intro y hy
    change p y = 0 at hy
    simp [hy]
  rw [withDensity_apply _ (hζ hs), lintegral_eq_zero_iff
    (measurable_energyWeight hF)] at hz
  have hza := (ae_restrict_iff' (hζ hs)).1 hz
  filter_upwards [hza] with x hx hpx
  have h := hx hpx
  have hz' : ‖F x‖ ^ 2 = 0 := (ENNReal.ofReal_eq_zero.mp h).antisymm (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz')

/-- The exact whitening coefficient, filling the density's zero set with a flat vector. -/
public def whitenCoefficient {X Y : Type*} (ζ : X → Y) (p : Y → ℝ)
    (F V : X → ℂ) (x : X) : ℂ :=
  if p (ζ x) = 0 then V x else F x / (Real.sqrt (p (ζ x)) : ℂ)

lemma measurable_whitenCoefficient {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ζ : X → Y} {p : Y → ℝ} {F V : X → ℂ}
    (hζ : Measurable ζ) (hp : Measurable p) (hF : Measurable F) (hV : Measurable V) :
    Measurable (whitenCoefficient ζ p F V) := by
  apply Measurable.ite (measurableSet_eq_fun (hp.comp hζ) measurable_const) hV
  exact hF.div (Complex.measurable_ofReal.comp ((hp.comp hζ).sqrt))

lemma whiten_reconstruct {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F V : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y))) :
    (fun x => (Real.sqrt (p (ζ x)) : ℂ) * whitenCoefficient ζ p F V x) =ᵐ[μ] F := by
  filter_upwards [energy_zero_fiber hζ hF hp hpush] with x hx
  by_cases h : p (ζ x) = 0
  · simp [whitenCoefficient, h, hx h]
  · have hp₀ : 0 < p (ζ x) := lt_of_le_of_ne (hpn _) (Ne.symm h)
    have hs : (Real.sqrt (p (ζ x)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp₀).ne'
    simp only [whitenCoefficient, if_neg h]
    exact mul_div_cancel₀ _ hs

/-- A piecewise multiplier rule: the two spectral supports can overlap in
angular index; it is their frequency supports that are disjoint. -/
lemma energy_map_piecewise {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F V : X → ℂ}
    {p q : Y → ℝ≥0∞} {s : Set Y}
    (hζ : Measurable ζ) (hF : Measurable F) (hV : Measurable V)
    (hp : Measurable p) (hq : Measurable q) (hs : MeasurableSet s)
    (hpushF : (μ.withDensity (energyWeight F)).map ζ = ν.withDensity p)
    (hpushV : (μ.withDensity (energyWeight V)).map ζ = ν.withDensity q)
    {a b : Y → ℂ} (ha : Measurable a) (hb : Measurable b) :
    (μ.withDensity (energyWeight (fun x => if ζ x ∈ s then a (ζ x) * F x
      else b (ζ x) * V x))).map ζ =
      ν.withDensity (fun y => if y ∈ s then p y * energyWeight a y
        else q y * energyWeight b y) := by
  classical
  have henergy : energyWeight (fun x => if ζ x ∈ s then a (ζ x) * F x
      else b (ζ x) * V x) =
      energyWeight (fun x => (s.indicator a) (ζ x) * F x) +
      energyWeight (fun x => (sᶜ.indicator b) (ζ x) * V x) := by
    funext x
    by_cases hx : ζ x ∈ s <;> simp [hx, energyWeight]
  have hm : Measurable (energyWeight (fun x => (s.indicator a) (ζ x) * F x)) :=
    measurable_energyWeight (((ha.indicator hs).comp hζ).mul hF)
  rw [henergy, withDensity_add_left hm,
    Measure.map_add _ _ hζ,
    energy_map_multiplier hζ hF hp hpushF (ha.indicator hs),
    energy_map_multiplier hζ hV hq hpushV (hb.indicator hs.compl),
    ← withDensity_add_left (hp.mul (measurable_energyWeight (ha.indicator hs)))]
  congr 1
  funext y
  by_cases hy : y ∈ s <;> simp [hy, energyWeight]

lemma positive_whitening_weight {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * ENNReal.ofReal (‖(Real.sqrt t : ℂ)⁻¹‖ ^ 2) = 1 := by
  have he : ‖(Real.sqrt t : ℂ)⁻¹‖ ^ 2 = t⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt ht.le]
  rw [he, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one]

/-- Exact flat output intensity, including the zero set, without requiring
angular supports of the two coefficient families to be disjoint. -/
lemma whiten_energy_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F V : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hV : Measurable V)
    (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y)))
    (hflat : (μ.withDensity (energyWeight V)).map ζ = ν) :
    (μ.withDensity (energyWeight (whitenCoefficient ζ p F V))).map ζ = ν := by
  have hs : MeasurableSet {y | p y = 0} := measurableSet_eq_fun hp measurable_const
  have hflat' : (μ.withDensity (energyWeight V)).map ζ = ν.withDensity (fun _ => 1) := by
    simpa only [withDensity_const, one_smul] using hflat
  have hm := energy_map_piecewise hζ hV hF measurable_const hp.ennreal_ofReal hs hflat' hpush
    (measurable_const (a := (1 : ℂ))) ((Complex.measurable_ofReal.comp hp.sqrt).inv)
  have he : (fun x => if ζ x ∈ {y | p y = 0} then (1 : ℂ) * V x
      else (Real.sqrt (p (ζ x)) : ℂ)⁻¹ * F x) = whitenCoefficient ζ p F V := by
    funext x
    simp only [whitenCoefficient, mem_ofPred_eq, one_mul, div_eq_mul_inv]
    congr 1
    exact mul_comm _ _
  change (μ.withDensity (energyWeight (fun x => if ζ x ∈ {y | p y = 0}
      then (1 : ℂ) * V x else (Real.sqrt (p (ζ x)) : ℂ)⁻¹ * F x))).map ζ =
    ν.withDensity (fun y => if y ∈ {y | p y = 0}
      then (1 : ℝ≥0∞) * energyWeight (fun _ => (1 : ℂ)) y
      else ENNReal.ofReal (p y) * energyWeight (fun y => (Real.sqrt (p y) : ℂ)⁻¹) y) at hm
  rw [he] at hm
  rw [hm]
  have hd : (fun y => if y ∈ {y | p y = 0} then (1 : ℝ≥0∞) * energyWeight (fun _ => (1 : ℂ)) y
      else ENNReal.ofReal (p y) * energyWeight (fun y => (Real.sqrt (p y) : ℂ)⁻¹) y) = 1 := by
    funext y
    by_cases hy : p y = 0
    · simp [hy, energyWeight]
    · simp only [mem_ofPred_eq, if_neg hy, Pi.one_apply, energyWeight]
      exact positive_whitening_weight (lt_of_le_of_ne (hpn _) (Ne.symm hy))
  rw [hd, withDensity_one]

lemma whitening_scalar_distance {t : ℝ} (ht : 0 < t) :
    t * ‖(Real.sqrt t : ℂ)⁻¹ - 1‖ ^ 2 = (Real.sqrt t - 1) ^ 2 := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp
  nlinarith [sq_nonneg (Real.sqrt t - 1)]

/-- The error's entire spectral density, not just its total mass, is exactly
`(√p - 1)²`. This entails the source's whitening-distance identity. -/
lemma whiten_error_energy_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F V : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hV : Measurable V)
    (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y)))
    (hflat : (μ.withDensity (energyWeight V)).map ζ = ν) :
    (μ.withDensity (energyWeight (fun x => whitenCoefficient ζ p F V x - F x))).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal ((Real.sqrt (p y) - 1) ^ 2)) := by
  have hs : MeasurableSet {y | p y = 0} := measurableSet_eq_fun hp measurable_const
  have hflat' : (μ.withDensity (energyWeight V)).map ζ = ν.withDensity (fun _ => 1) := by
    simpa only [withDensity_const, one_smul] using hflat
  have hm := energy_map_piecewise hζ hV hF measurable_const hp.ennreal_ofReal hs hflat' hpush
    (measurable_const (a := (1 : ℂ)))
    (((Complex.measurable_ofReal.comp hp.sqrt).inv).sub (measurable_const (a := (1 : ℂ))))
  change (μ.withDensity (energyWeight (fun x => if ζ x ∈ {y | p y = 0}
      then (1 : ℂ) * V x else ((Real.sqrt (p (ζ x)) : ℂ)⁻¹ - 1) * F x))).map ζ =
    ν.withDensity (fun y => if y ∈ {y | p y = 0}
      then (1 : ℝ≥0∞) * energyWeight (fun _ => (1 : ℂ)) y
      else ENNReal.ofReal (p y) * energyWeight (fun y => (Real.sqrt (p y) : ℂ)⁻¹ - 1) y) at hm
  have hae : energyWeight (fun x => whitenCoefficient ζ p F V x - F x) =ᵐ[μ]
      energyWeight (fun x => if ζ x ∈ {y | p y = 0} then (1 : ℂ) * V x
        else ((Real.sqrt (p (ζ x)) : ℂ)⁻¹ - 1) * F x) := by
    filter_upwards [energy_zero_fiber hζ hF hp hpush] with x hx
    unfold energyWeight
    congr 2
    by_cases h : p (ζ x) = 0
    · simp [whitenCoefficient, h, hx h]
    · simp only [whitenCoefficient, if_neg h]
      ring_nf
  rw [withDensity_congr_ae hae, hm]
  congr 1
  funext y
  by_cases hy : p y = 0
  · simp [hy, energyWeight]
  · simp only [mem_ofPred_eq, if_neg hy, energyWeight]
    rw [← ENNReal.ofReal_mul (hpn y),
      whitening_scalar_distance (lt_of_le_of_ne (hpn _) (Ne.symm hy))]

lemma energy_map_total {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F : X → ℂ} {p : Y → ℝ≥0∞}
    (hζ : Measurable ζ)
    (hpush : (μ.withDensity (energyWeight F)).map ζ = ν.withDensity p) :
    (∫⁻ x, energyWeight F x ∂μ) = ∫⁻ y, p y ∂ν := by
  have ht := congrArg (fun η : Measure Y => η univ) hpush
  simpa only [Measure.map_apply hζ MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using ht

/-- The whitened coefficient really belongs to L² whenever the spectral reference
measure is finite; its possible singular multiplier does not obstruct this. -/
lemma whiten_memLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
    {ζ : X → Y} {F V : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hV : Measurable V)
    (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y)))
    (hflat : (μ.withDensity (energyWeight V)).map ζ = ν) :
    MemLp (whitenCoefficient ζ p F V) 2 μ := by
  have hw := measurable_whitenCoefficient hζ hp hF hV
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
  refine ⟨(hw.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  change (∫⁻ x, energyWeight (whitenCoefficient ζ p F V) x ∂μ) < ∞
  have ht := whiten_energy_map hζ hF hV hp hpn hpush hflat
  have ht' : (μ.withDensity (energyWeight (whitenCoefficient ζ p F V))).map ζ =
      ν.withDensity (fun _ => 1) := by simpa only [withDensity_const, one_smul] using ht
  rw [energy_map_total hζ ht']
  simp

lemma whiten_distance_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F V : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hV : Measurable V)
    (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y)))
    (hflat : (μ.withDensity (energyWeight V)).map ζ = ν) :
    (∫ x, ‖whitenCoefficient ζ p F V x - F x‖ ^ 2 ∂μ) =
      ∫ y, (Real.sqrt (p y) - 1) ^ 2 ∂ν := by
  have he := integral_eq_lintegral_of_nonneg_ae
    (f := fun x => ‖whitenCoefficient ζ p F V x - F x‖ ^ 2)
    (μ := μ) (Eventually.of_forall (fun _ => sq_nonneg _))
    (((measurable_whitenCoefficient hζ hp hF hV).sub hF).norm.pow_const 2).aestronglyMeasurable
  have hp' := integral_eq_lintegral_of_nonneg_ae
    (f := fun y => (Real.sqrt (p y) - 1) ^ 2)
    (μ := ν) (Eventually.of_forall (fun _ => sq_nonneg _))
    ((hp.sqrt.sub measurable_const).pow_const 2).aestronglyMeasurable
  rw [he, hp']
  exact congrArg ENNReal.toReal (energy_map_total hζ
    (whiten_error_energy_map hζ hF hV hp hpn hpush hflat))

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.FlatPackets ===
section

namespace OAI

/-! Flat support, finite packet L2 estimates, neutral selection, density invariance, and finite spectral whitening. -/

section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal
namespace ThreeTorus

/-- Packets of arbitrary L² coefficients have the same norm as their coefficients. -/
lemma memLp_packet {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) (m : ℤ) : MemLp (packet m A) 2 tripleVolume := by
  have hbase : MemLp (fun x : TripleTorus => A x.2) 2 tripleVolume :=
    hA.comp_measurePreserving measurePreserving_snd
  apply hbase.congr_norm
  · exact hbase.aestronglyMeasurable.mul
      (((fourier m).continuous.comp continuous_fst).aestronglyMeasurable)
  · filter_upwards [] with x
    simp only [packet, norm_mul, fourier_apply, Circle.norm_coe, mul_one]

lemma integral_packet_pair_L2 {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) (hB : MemLp B 2 slowVolume) (m k : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*packet k B x ∂tripleVolume) =
      if m = k then ∫ ua, starRingEnd ℂ (A ua)*B ua ∂slowVolume else 0 := by
  have hi : Integrable (fun x : TripleTorus =>
      starRingEnd ℂ (packet m A x)*packet k B x) tripleVolume :=
    (memLp_packet hA m).star.integrable_mul (memLp_packet hB k)
  rw [MeasureTheory.integral_prod_symm _ hi]
  have he (ua : UnitAddCircle × UnitAddCircle) :
      (∫ θ : UnitAddCircle, starRingEnd ℂ (packet m A (θ,ua))*packet k B (θ,ua)
        ∂AddCircle.haarAddCircle) =
      (starRingEnd ℂ (A ua)*B ua)*(if m = k then 1 else 0) := by
    simp only [packet,map_mul]
    have hr (θ : UnitAddCircle) :
        starRingEnd ℂ (A ua)*starRingEnd ℂ (fourier m θ)*(B ua*fourier k θ) =
        (starRingEnd ℂ (A ua)*B ua)*(starRingEnd ℂ (fourier m θ)*fourier k θ) := by ring
    simp_rw [hr]
    rw [integral_const_mul,integral_fourier_pair]
  simp_rw [he]
  split_ifs <;> simp

lemma memLp_frequency_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A : X → ℂ} (hA : MemLp A 2 ν) {ζ : X → UnitAddCircle}
    (hζ : Measurable ζ) (n : ℤ) :
    MemLp (fun x => fourier n (ζ x)*A x) 2 ν := by
  apply hA.congr_norm
  · exact (((fourier n).continuous.measurable.comp hζ).aestronglyMeasurable).mul
      hA.aestronglyMeasurable
  · filter_upwards [] with x
    simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

/-- Exact correlation formula, requiring no smoothness of the coefficients. -/
lemma packet_correlation_L2 {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m n : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*
      packet m A (twistIter φ n x) ∂tripleVolume) =
    ∫ ua : UnitAddCircle × UnitAddCircle,
      fourier n (m • φ ua.1)*(‖A ua‖^2 : ℝ) ∂slowVolume := by
  let B : UnitAddCircle × UnitAddCircle → ℂ :=
    fun ua => fourier n (m • φ ua.1)*A ua
  have hB : MemLp B 2 slowVolume := memLp_frequency_mul hA
    ((hφ.comp measurable_fst).const_smul m) n
  have he : ∀ x, packet m A (twistIter φ n x) = packet m B x := by
    intro x
    rw [packet_twistIter]
    dsimp [packet,B]
    ring
  simp_rw [he]
  rw [integral_packet_pair_L2 hA hB,if_pos rfl]
  apply integral_congr_ae
  filter_upwards [] with ua
  dsimp only [B]
  rw [show starRingEnd ℂ (A ua)*(fourier n (m • φ ua.1)*A ua) =
    fourier n (m • φ ua.1)*(starRingEnd ℂ (A ua)*A ua) by ring,normSq_complex]

/-- Exact pushforward measure even for the endpoint-discontinuous flat vector. -/
lemma packet_spectral_moment_L2 {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hAm : Measurable A)
    (hA : MemLp A 2 slowVolume) (m n : ℤ) :
    (∫ z, fourier n z ∂packetSpectralMeasure φ m A) =
      ∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*
        packet m A (twistIter φ n x) ∂tripleVolume := by
  rw [packet_correlation_L2 hA hφ]
  unfold packetSpectralMeasure
  erw [integral_map ((hφ.comp measurable_fst).const_smul m).aemeasurable
    (fourier n).continuous.aestronglyMeasurable]
  erw [integral_withDensity_eq_integral_toReal_smul
    (hAm.norm.pow_const 2).ennreal_ofReal (by filter_upwards [] with ua; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with ua
  simp only [Function.comp_apply,Pi.smul_apply]
  rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,mul_comm]

lemma packet_integral_zero {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) {m : ℤ} (hm : m ≠ 0) :
    (∫ x, packet m A x ∂tripleVolume) = 0 := by
  rw [integral_prod_symm _ ((memLp_packet hA m).integrable (by norm_num))]
  have he (ua : UnitAddCircle × UnitAddCircle) :
      (∫ θ : UnitAddCircle, packet m A (θ,ua) ∂AddCircle.haarAddCircle) = 0 := by
    simp only [packet,integral_const_mul]
    have hp := integral_fourier_pair 0 m
    simp only [fourier_zero, map_one, one_mul,
      if_neg (Ne.symm hm)] at hp
    rw [hp, mul_zero]
  simp_rw [he]
  simp

lemma map_jacobian_real {s : Set ℝ} {f D : ℝ → ℝ}
    (hs : MeasurableSet s) (hD : ∀ x ∈ s, HasDerivWithinAt f (D x) s x)
    (hinj : InjOn f s) :
    Measure.map f ((volume.restrict s).withDensity (fun x => ENNReal.ofReal |D x|)) =
      volume.restrict (f '' s) := by
  simpa only [ContinuousLinearMap.det_toSpanSingleton] using
    map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet
      (fun x hx => (hD x hx).hasFDerivWithinAt) hinj

lemma flat_branch_mod_one {f D : ℝ → ℝ} {l u : ℝ}
    (hlu : l ≤ u) (hfm : Measurable f)
    (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
    (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1) :
    Measure.map (fun x : ℝ => (f x : UnitAddCircle))
      ((volume.restrict (Icc l u)).withDensity (fun x => ENNReal.ofReal |D x|)) =
      AddCircle.haarAddCircle := by
  have hc : ContinuousOn f (Icc l u) := fun x hx => (hD x hx).continuousWithinAt
  change Measure.map ((fun y : ℝ => (y : UnitAddCircle)) ∘ f) _ = _
  rw [← Measure.map_map (show Measurable (fun y : ℝ => (y : UnitAddCircle)) from
      AddCircle.measurable_mk') hfm,
    map_jacobian_real measurableSet_Icc hD hmono.injOn,
    hc.image_Icc_of_monotoneOn hlu hmono.monotoneOn, hperiod,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
  simpa [AddCircle.volume_eq_smul_haarAddCircle] using
    (AddCircle.measurePreserving_mk 1 (f l)).map_eq

/-- The representative in the old good-arc coordinate chart. -/
public def circleRep (o : ℝ) (z : UnitAddCircle) : ℝ :=
  ((AddCircle.measurableEquivIoc 1 o) z).1

lemma measurable_circleRep (o : ℝ) : Measurable (circleRep o) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 o).measurable

lemma circleRep_coe {o x : ℝ} (hx : x ∈ Ioc o (o+1)) :
    circleRep o (x : UnitAddCircle) = x := by
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx)

lemma coe_circleRep (o : ℝ) (z : UnitAddCircle) :
    (circleRep o z : UnitAddCircle) = z := by
  exact AddCircle.coe_equivIoc (p := 1) (a := o) (y := z)

lemma circle_weight_lift {o : ℝ} {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (hs : Function.support q ⊆ Ioc o (o+1)) :
    (volume.withDensity q).map (fun x : ℝ => (x : UnitAddCircle)) =
      AddCircle.haarAddCircle.withDensity (q ∘ circleRep o) := by
  have he : (volume : Measure ℝ).withDensity q =
      (volume.restrict (Ioc o (o+1))).withDensity
        ((q ∘ circleRep o) ∘ (fun x : ℝ => (x : UnitAddCircle))) := by
    rw [← withDensity_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hx : x ∈ Ioc o (o+1)
    · simp [hx, circleRep_coe hx]
    · have hz : q x = 0 := by by_contra hn; exact hx (hs hn)
      simp [hx, hz]
  rw [he, map_withDensity_comp _ AddCircle.measurable_mk'
    (hq.comp (measurable_circleRep o))]
  congr 1
  simpa [AddCircle.volume_eq_smul_haarAddCircle] using
    (AddCircle.measurePreserving_mk 1 o).map_eq

/-- The branch Jacobian realizes Haar measure for any circle map agreeing with
that lifted frequency on the chosen interval. -/
lemma flat_circle_branch {f D : ℝ → ℝ} {l u o : ℝ}
    {ζ : UnitAddCircle → UnitAddCircle}
    (hlu : l ≤ u) (hfm : Measurable f) (hDm : Measurable D)
    (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
    (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1)
    (hi : Icc l u ⊆ Ioc o (o+1)) (hζ : Measurable ζ)
    (hζf : ∀ x ∈ Icc l u, ζ (x : UnitAddCircle) = (f x : UnitAddCircle)) :
    (AddCircle.haarAddCircle.withDensity
      (((Icc l u).indicator (fun x => ENNReal.ofReal |D x|)) ∘ circleRep o)).map ζ =
      AddCircle.haarAddCircle := by
  let q : ℝ → ℝ≥0∞ := (Icc l u).indicator (fun x => ENNReal.ofReal |D x|)
  have hq : Measurable q := hDm.abs.ennreal_ofReal.indicator measurableSet_Icc
  have hqs : Function.support q ⊆ Ioc o (o+1) := by
    intro x hx
    apply hi
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  change (AddCircle.haarAddCircle.withDensity (q ∘ circleRep o)).map ζ = _
  rw [← circle_weight_lift hq hqs,
    Measure.map_map hζ AddCircle.measurable_mk']
  calc
    _ = (volume.withDensity q).map (fun x : ℝ => (f x : UnitAddCircle)) := by
      apply Measure.map_congr
      change ∀ᵐ (x : ℝ) ∂volume.withDensity q, ζ (x : UnitAddCircle) = (f x : UnitAddCircle)
      rw [ae_withDensity_iff hq]
      filter_upwards [] with x hx
      exact hζf x (by
        by_contra hn
        exact hx (indicator_of_notMem hn _))
    _ = _ := by
      rw [show volume.withDensity q =
        (volume.restrict (Icc l u)).withDensity (fun x => ENNReal.ofReal |D x|) from
          withDensity_indicator measurableSet_Icc _]
      exact flat_branch_mod_one hlu hfm hD hmono hperiod

/-- The manuscript's endpoint-discontinuous coefficient. -/
public def flatAmplitude (o l u : ℝ) (D : ℝ → ℝ) (z : UnitAddCircle) : ℂ :=
  ((Icc l u).indicator (fun x => Real.sqrt (|D x|/2)) (circleRep o z) : ℝ)

lemma measurable_flatAmplitude {D : ℝ → ℝ} (hD : Measurable D) (o l u : ℝ) :
    Measurable (flatAmplitude o l u D) :=
  Complex.measurable_ofReal.comp
    (((hD.abs.div_const 2).sqrt.indicator measurableSet_Icc).comp
      (measurable_circleRep o))

lemma flatAmplitude_energy (o l u : ℝ) (D : ℝ → ℝ) :
    (fun z => ENNReal.ofReal (‖flatAmplitude o l u D z‖^2)) =
      (ENNReal.ofReal (1/2 : ℝ)) •
        (((Icc l u).indicator (fun x => ENNReal.ofReal |D x|)) ∘ circleRep o) := by
  funext z
  by_cases hz : circleRep o z ∈ Icc l u
  · simp only [flatAmplitude, indicator_of_mem hz, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)),
      Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    ring
  · simp [flatAmplitude, hz]

lemma flatAmplitude_pushforward {f D : ℝ → ℝ} {l u o : ℝ}
    {ζ : UnitAddCircle → UnitAddCircle}
    (hlu : l ≤ u) (hfm : Measurable f) (hDm : Measurable D)
    (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
    (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1)
    (hi : Icc l u ⊆ Ioc o (o+1)) (hζ : Measurable ζ)
    (hζf : ∀ x ∈ Icc l u, ζ (x : UnitAddCircle) = (f x : UnitAddCircle)) :
    (AddCircle.haarAddCircle.withDensity
      (fun z => ENNReal.ofReal (‖flatAmplitude o l u D z‖^2))).map ζ =
      ENNReal.ofReal (1/2 : ℝ) • AddCircle.haarAddCircle := by
  rw [flatAmplitude_energy, withDensity_smul _
    ((hDm.abs.ennreal_ofReal.indicator measurableSet_Icc).comp (measurable_circleRep o)),
    Measure.map_smul,
    flat_circle_branch hlu hfm hDm hD hmono hperiod hi hζ hζf]

/-- Finite total pushed energy implies L² membership, even without boundedness. -/
lemma memLp_of_energy_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
    {F : X → ℂ} {ζ : X → Y} (hF : Measurable F) (hζ : Measurable ζ)
    (he : (μ.withDensity (fun x => ENNReal.ofReal (‖F x‖^2))).map ζ = ν) :
    MemLp F 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2
  refine ⟨(hF.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  have ht := congrArg (fun η : Measure Y => η univ) he
  simp only [Measure.map_apply hζ MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht
  rw [ht]
  exact measure_lt_top ν univ

/-- Haar is invariant under reversing the additive spectral variable. -/
lemma frequency_energy_neg {A : UnitAddCircle → ℂ} {ζ : UnitAddCircle → UnitAddCircle}
    (hζ : Measurable ζ) {c : ℝ≥0∞}
    (hpush : (AddCircle.haarAddCircle.withDensity
      (fun z => ENNReal.ofReal (‖A z‖^2))).map ζ = c • AddCircle.haarAddCircle) :
    (AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (‖A z‖^2))).map
      (fun z => -(ζ z)) = c • AddCircle.haarAddCircle := by
  change Measure.map ((fun z : UnitAddCircle => -z) ∘ ζ) _ = _
  rw [← Measure.map_map measurable_neg hζ, hpush,
    Measure.map_smul,
    Measure.map_neg_eq_self]

lemma packetSpectrum_first_coeff {A : UnitAddCircle → ℂ} (hA : Measurable A)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ) (m : ℤ) :
    packetSpectralMeasure φ m (fun ua => A ua.1) =
      (AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (‖A z‖^2))).map
        (fun z => m • φ z) := by
  unfold packetSpectralMeasure
  change Measure.map ((fun z => m • φ z) ∘ Prod.fst)
    (slowVolume.withDensity ((fun z => ENNReal.ofReal (‖A z‖^2)) ∘ Prod.fst)) = _
  rw [← Measure.map_map (show Measurable (fun z => m • φ z) from hφ.const_smul m)
    (show Measurable (Prod.fst : UnitAddCircle × UnitAddCircle → UnitAddCircle) from measurable_fst),
    map_withDensity_comp _ measurable_fst (hA.norm.pow_const 2).ennreal_ofReal,
    measurePreserving_fst.map_eq]

/-- A pair of opposite angular modes with real coefficient. -/
public def realPacketPair (m : ℤ) (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) : ℂ :=
  packet m A x + packet (-m) A x

lemma realPacketPair_real {m : ℤ} {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ ua, starRingEnd ℂ (A ua) = A ua) (x : TripleTorus) :
    starRingEnd ℂ (realPacketPair m A x) = realPacketPair m A x := by
  simp only [realPacketPair, packet, map_add, map_mul, hA]
  have he (j : ℤ) : starRingEnd ℂ (fourier j x.1) = fourier (-j) x.1 := by
    rw [← fourier_neg]
  rw [he m,he (-m),neg_neg,add_comm]

lemma memLp_realPacketPair {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) (m : ℤ) : MemLp (realPacketPair m A) 2 tripleVolume :=
  (memLp_packet hA m).add (memLp_packet hA (-m))

lemma realPacketPair_integral_zero {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) {m : ℤ} (hm : m ≠ 0) :
    (∫ x, realPacketPair m A x ∂tripleVolume) = 0 := by
  simp only [realPacketPair]
  rw [integral_add ((memLp_packet hA m).integrable (by norm_num))
    ((memLp_packet hA (-m)).integrable (by norm_num)),
    packet_integral_zero hA hm, packet_integral_zero hA (neg_ne_zero.mpr hm), add_zero]

lemma packet_twist_memLp {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Measurable φ) (m n : ℤ) :
    MemLp (fun x => packet m A (twistIter φ n x)) 2 tripleVolume := by
  have hB := memLp_frequency_mul hA ((hφ.comp measurable_fst).const_smul m) n
  convert memLp_packet hB m using 1
  funext x
  rw [packet_twistIter]
  simp only [packet, Function.comp_apply, Pi.smul_apply]
  ring

lemma packet_cross_correlation {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) (hB : MemLp B 2 slowVolume)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m k : ℤ} (hmk : m ≠ k) (n : ℤ) :
    (∫ x, starRingEnd ℂ (packet m A x)*packet k B (twistIter φ n x) ∂tripleVolume) = 0 := by
  let C : UnitAddCircle × UnitAddCircle → ℂ := fun ua => fourier n (k • φ ua.1)*B ua
  have hC : MemLp C 2 slowVolume := memLp_frequency_mul hB
    ((hφ.comp measurable_fst).const_smul k) n
  have he (x : TripleTorus) : packet k B (twistIter φ n x) = packet k C x := by
    rw [packet_twistIter]
    dsimp only [packet,C]
    ring
  simp_rw [he]
  rw [integral_packet_pair_L2 hA hC, if_neg hmk]

lemma realPacketPair_correlation {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : Measurable A) (hA : MemLp A 2 slowVolume)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    (∫ x, starRingEnd ℂ (realPacketPair m A x)*
      realPacketPair m A (twistIter φ n x) ∂tripleVolume) =
    (∫ z, fourier n z ∂packetSpectralMeasure φ m A) +
    (∫ z, fourier n z ∂packetSpectralMeasure φ (-m) A) := by
  have hi (j k : ℤ) : Integrable (fun x => starRingEnd ℂ (packet j A x)*
      packet k A (twistIter φ n x)) tripleVolume :=
    (memLp_packet hA j).star.integrable_mul (packet_twist_memLp hA hφ k n)
  have hpm : m ≠ -m := by omega
  simp only [realPacketPair, map_add, add_mul, mul_add]
  erw [integral_add ((hi m m).add (hi (-m) m)) ((hi m (-m)).add (hi (-m) (-m))),
    integral_add (hi m m) (hi (-m) m), integral_add (hi m (-m)) (hi (-m) (-m)),
    packet_cross_correlation hA hA hφ hpm n,
    packet_cross_correlation hA hA hφ hpm.symm n, add_zero, zero_add,
    ← packet_spectral_moment_L2 hφ hAm hA m n,
    ← packet_spectral_moment_L2 hφ hAm hA (-m) n]

lemma integral_fourier_haar (n : ℤ) :
    (∫ z : UnitAddCircle, fourier n z ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  have hh := integral_fourier_pair 0 n
  simpa only [fourier_zero, map_one, one_mul, eq_comm] using hh

lemma realPacketPair_flat {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : Measurable A) (hA : MemLp A 2 slowVolume)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ℤ} (hm : m ≠ 0)
    (hp : packetSpectralMeasure φ m A =
      ENNReal.ofReal (1/2:ℝ) • AddCircle.haarAddCircle)
    (hn : packetSpectralMeasure φ (-m) A =
      ENNReal.ofReal (1/2:ℝ) • AddCircle.haarAddCircle) (n : ℤ) :
    (∫ x, starRingEnd ℂ (realPacketPair m A x)*
      realPacketPair m A (twistIter φ n x) ∂tripleVolume) =
      if n = 0 then 1 else 0 := by
  rw [realPacketPair_correlation hAm hA hφ hm n, hp, hn,
    integral_smul_measure, integral_fourier_haar]
  split_ifs <;> norm_num

lemma flatAmplitude_support (o l u : ℝ) (D : ℝ → ℝ) :
    Function.support (flatAmplitude o l u D) ⊆
      (fun x : ℝ => (x : UnitAddCircle)) '' Icc l u := by
  intro z hz
  have hi : circleRep o z ∈ Icc l u := by
    by_contra hn
    apply hz
    simp [flatAmplitude, hn]
  exact ⟨circleRep o z, hi, coe_circleRep o z⟩

/-- The exact real centered two-mode flat vector on any branch of length one
in the additive spectral variable. No coefficient smoothness is assumed. -/
lemma flat_vector_of_branch {f D : ℝ → ℝ} {l u o : ℝ}
    {φ : UnitAddCircle → UnitAddCircle} {m : ℤ}
    (hm : m ≠ 0) (hlu : l ≤ u) (hfm : Measurable f) (hDm : Measurable D)
    (hD : ∀ x ∈ Icc l u, HasDerivWithinAt f (D x) (Icc l u) x)
    (hmono : StrictMonoOn f (Icc l u)) (hperiod : f u = f l+1)
    (hi : Icc l u ⊆ Ioc o (o+1)) (hφ : Measurable φ)
    (hφf : ∀ x ∈ Icc l u, m • φ (x : UnitAddCircle) = (f x : UnitAddCircle)) :
    let A := fun ua : UnitAddCircle × UnitAddCircle => flatAmplitude o l u D ua.1
    let v := realPacketPair m A
    MemLp A 2 slowVolume ∧ MemLp v 2 tripleVolume ∧
      (∀ x, starRingEnd ℂ (v x) = v x) ∧
      (∫ x, v x ∂tripleVolume) = 0 ∧
      (∀ n : ℤ, (∫ x, starRingEnd ℂ (v x)*v (twistIter φ n x) ∂tripleVolume) =
        if n = 0 then 1 else 0) ∧
      Function.support A ⊆
        ((fun x : ℝ => (x : UnitAddCircle)) '' Icc l u) ×ˢ univ := by
  dsimp only
  have hAm := measurable_flatAmplitude hDm o l u
  have hp := flatAmplitude_pushforward hlu hfm hDm hD hmono hperiod hi
    (hφ.const_smul m) hφf
  have hn := frequency_energy_neg (hφ.const_smul m) hp
  let : IsFiniteMeasure (ENNReal.ofReal (1/2:ℝ) •
      (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    ⟨by simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; finiteness⟩
  have hA : MemLp (flatAmplitude o l u D) 2 AddCircle.haarAddCircle :=
    memLp_of_energy_map hAm (hφ.const_smul m) hp
  have hA' : MemLp (fun ua : UnitAddCircle × UnitAddCircle => flatAmplitude o l u D ua.1)
      2 slowVolume := hA.comp_measurePreserving measurePreserving_fst
  refine ⟨hA', memLp_realPacketPair hA' m, ?_, realPacketPair_integral_zero hA' hm, ?_, ?_⟩
  · exact realPacketPair_real (fun ua => by simp [flatAmplitude])
  · apply realPacketPair_flat (hAm.comp measurable_fst) hA' hφ hm
    · erw [packetSpectrum_first_coeff hAm hφ]
      exact hp
    · erw [packetSpectrum_first_coeff hAm hφ]
      simpa only [neg_smul, Pi.smul_apply] using hn
  · intro ua hua
    exact ⟨flatAmplitude_support o l u D hua, mem_univ _⟩

/-- Increasing on a nontrivial compact interval suffices to cover one period
after multiplication by a positive integer, without changing its left endpoint. -/
lemma exists_integer_period_subinterval {ψ : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hc : ContinuousOn ψ (Icc l u))
    (hmono : StrictMonoOn ψ (Icc l u)) :
    ∃ m : ℕ, 0 < m ∧ ∃ t ∈ Icc l u, l < t ∧ (m:ℝ)*(ψ t-ψ l) = 1 := by
  have hgap : 0 < ψ u-ψ l := sub_pos.mpr (hmono (left_mem_Icc.mpr hlu.le)
    (right_mem_Icc.mpr hlu.le) hlu)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/(ψ u-ψ l)) 0)
  have hmpos : (0:ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hmnat : 0 < m := Nat.cast_pos.mp hmpos
  have hsmall : 1/(m:ℝ) < ψ u-ψ l := (one_div_lt hmpos hgap).2
    (lt_of_le_of_lt (le_max_left _ _) hm)
  have hrange : ψ l+1/(m:ℝ) ∈ Icc (ψ l) (ψ u) :=
    ⟨by linarith [one_div_pos.mpr hmpos], by linarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlu.le hc hrange
  have hlt : l < t := by
    by_contra hh
    have htl : t = l := le_antisymm (le_of_not_gt hh) ht.1
    rw [htl] at he
    linarith [one_div_pos.mpr hmpos]
  refine ⟨m,hmnat,t,ht,hlt,?_⟩
  rw [he]
  calc
    (m:ℝ)*(ψ l+1/(m:ℝ)-ψ l) = (m:ℝ)*(1/(m:ℝ)) := by ring
    _ = 1 := mul_one_div_cancel (ne_of_gt hmpos)

/-- The full flat-vector construction on every increasing good-arc interval.
The coefficient is literally the indicator times the square root Jacobian in
the manuscript, and its support is in a compact subinterval of the good arc. -/
lemma exists_flat_vector_on_interval {φ : UnitAddCircle → ℝ} {D : ℝ → ℝ}
    {l u o : ℝ} (hφ : Measurable φ) (hDm : Measurable D) (hlu : l < u)
    (hD : ∀ x ∈ Icc l u, HasDerivWithinAt
      (fun y : ℝ => φ (y : UnitAddCircle)) (D x) (Icc l u) x)
    (hmono : StrictMonoOn (fun y : ℝ => φ (y : UnitAddCircle)) (Icc l u))
    (hi : Icc l u ⊆ Ioc o (o+1)) :
    ∃ m : ℕ, 0 < m ∧ ∃ t ∈ Icc l u, l < t ∧
      let A := fun ua : UnitAddCircle × UnitAddCircle =>
        flatAmplitude o l t (fun x => (m:ℝ)*D x) ua.1
      let v := realPacketPair (m:ℤ) A
      MemLp A 2 slowVolume ∧ MemLp v 2 tripleVolume ∧
        (∀ x, starRingEnd ℂ (v x) = v x) ∧
        (∫ x, v x ∂tripleVolume) = 0 ∧
        (∀ n : ℤ, (∫ x, starRingEnd ℂ (v x)*
          v (twistIter (fun z => (φ z : UnitAddCircle)) n x) ∂tripleVolume) =
          if n = 0 then 1 else 0) ∧
        Function.support A ⊆
          ((fun x : ℝ => (x : UnitAddCircle)) '' Icc l t) ×ˢ univ := by
  have hc : ContinuousOn (fun y : ℝ => φ (y : UnitAddCircle)) (Icc l u) :=
    fun x hx => (hD x hx).continuousWithinAt
  obtain ⟨m,hm,t,ht,hlt,hperiod⟩ := exists_integer_period_subinterval hlu hc hmono
  have hs : Icc l t ⊆ Icc l u := Icc_subset_Icc le_rfl ht.2
  have hmpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨m,hm,t,ht,hlt,?_⟩
  apply flat_vector_of_branch (f := fun x : ℝ => (m:ℝ)*φ (x : UnitAddCircle))
    (by exact_mod_cast (ne_of_gt hm)) hlt.le
    (measurable_const.mul (hφ.comp AddCircle.measurable_mk'))
    (measurable_const.mul hDm)
  · intro x hx
    exact ((hD x (hs hx)).mono hs).const_mul (m:ℝ)
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (hmono (hs hx) (hs hy) hxy) hmpos
  · nlinarith
  · exact hs.trans hi
  · exact AddCircle.measurable_mk'.comp hφ
  · intro x _
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    simp

end ThreeTorus
end
end

section

/-! Finite measurable packet coefficient families, needed for whitening the
actual output of reflected prediction. The physical vectors remain literal
finite packet sums, not arbitrary Hilbert-space replacements. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace ThreeTorus

section FinitePacket
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

public abbrev coefficientVolume : Measure (ι × (UnitAddCircle × UnitAddCircle)) :=
  Measure.count.prod slowVolume

public def finitePacketVector (m : ι → ℤ) (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (x : TripleTorus) : ℂ := ∑ i, packet (m i) (A i) x

public def coefficientFrequency (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (x : ι × (UnitAddCircle × UnitAddCircle)) : UnitAddCircle := m x.1 • φ x.2.1

lemma measurable_coefficientFrequency {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) : Measurable (coefficientFrequency φ m) :=
  measurable_from_prod_countable_right (fun i => (hφ.comp measurable_fst).const_smul (m i))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma memLp_finitePacketVector {m : ι → ℤ} {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 slowVolume) : MemLp (finitePacketVector m A) 2 tripleVolume := by
  exact memLp_finsetSum _ (fun i _ => memLp_packet (hA i) (m i))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacketVector_sub (m : ι → ℤ) (A B : ι → UnitAddCircle × UnitAddCircle → ℂ) :
    finitePacketVector m (fun i x => A i x-B i x) =
      fun x => finitePacketVector m A x-finitePacketVector m B x := by
  funext x
  simp only [finitePacketVector,packet,sub_mul,Finset.sum_sub_distrib]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacket_inner {m : ι → ℤ} (hm : Injective m)
    {A B : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 slowVolume) (hB : ∀ i, MemLp (B i) 2 slowVolume) :
    (∫ x, conj (finitePacketVector m A x)*finitePacketVector m B x ∂tripleVolume) =
      ∑ i, ∫ x, conj (A i x)*B i x ∂slowVolume := by
  classical
  have hi i j : Integrable (fun x => conj (packet (m i) (A i) x)*packet (m j) (B j) x) tripleVolume :=
    (memLp_packet (hA i) (m i)).star.integrable_mul (memLp_packet (hB j) (m j))
  simp only [finitePacketVector,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi j i))]
  simp_rw [integral_finsetSum _ (fun j _ => hi j _),integral_packet_pair_L2 (hA _) (hB _)]
  simp only [hm.eq_iff]
  simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacket_energy {m : ι → ℤ} (hm : Injective m)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    (∫ x, ‖finitePacketVector m A x‖^2 ∂tripleVolume) =
      ∑ i, ∫ x, ‖A i x‖^2 ∂slowVolume := by
  have hh := finitePacket_inner hm hA hA
  simp only [normSq_complex,integral_complex_ofReal,← Complex.ofReal_sum] at hh
  exact Complex.ofReal_injective hh

lemma integrable_coefficient_normsq {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    Integrable (fun x : ι × (UnitAddCircle × UnitAddCircle) => ‖A x.1 x.2‖^2) coefficientVolume := by
  refine (integrable_prod_iff ?_).2 ⟨?_,?_⟩
  · exact ((measurable_from_prod_countable_right hAm).norm.pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall (fun i => (hA i).integrable_norm_pow (by norm_num))
  · exact Integrable.of_finite

lemma coefficient_integral_normsq {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    (∫ x : ι × (UnitAddCircle × UnitAddCircle), ‖A x.1 x.2‖^2 ∂coefficientVolume) =
      ∑ i, ∫ x, ‖A i x‖^2 ∂slowVolume := by
  rw [integral_prod _ (integrable_coefficient_normsq hAm hA),integral_count]

lemma coefficient_memLp {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    MemLp (fun x : ι × (UnitAddCircle × UnitAddCircle) => A x.1 x.2) 2 coefficientVolume := by
  exact (memLp_two_iff_integrable_sq_norm
    (measurable_from_prod_countable_right hAm).aestronglyMeasurable).2
      (integrable_coefficient_normsq hAm hA)

end FinitePacket
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

lemma physicalDist_eLpNorm {f g : TripleTorus → ℂ}
    (hf : MemLp f 2 tripleVolume) (hg : MemLp g 2 tripleVolume) :
    physicalDist f g = (eLpNorm (fun x => f x-g x) 2 tripleVolume).toReal := by
  rw [physicalDist_eq_norm hf hg,← hf.toLp_sub hg,Lp.norm_toLp]
  rfl

lemma eLpNorm_packet (m : ℤ) {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : AEStronglyMeasurable A slowVolume) :
    eLpNorm (packet m A) 2 tripleVolume = eLpNorm A 2 slowVolume := by
  have hn (x : TripleTorus) : ‖packet m A x‖ = ‖A x.2‖ := by
    simp only [packet,norm_mul,fourier_apply,Circle.norm_coe,mul_one]
  have hbase : AEStronglyMeasurable (fun point : TripleTorus => A point.2) tripleVolume :=
    hA.comp_measurePreserving measurePreserving_snd
  have hpacket : AEStronglyMeasurable (packet m A) tripleVolume :=
    hbase.mul (((fourier m).continuous.comp continuous_fst).aestronglyMeasurable)
  refine (eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hn)).trans ?_
  exact eLpNorm_comp_measurePreserving hA measurePreserving_snd

lemma physicalDist_packet {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) (hB : MemLp B 2 slowVolume) (m : ℤ) :
    physicalDist (packet m A) (packet m B) = (eLpNorm (fun x => A x-B x) 2 slowVolume).toReal := by
  rw [physicalDist_eLpNorm (memLp_packet hA m) (memLp_packet hB m)]
  have he : (fun x => packet m A x-packet m B x) = packet m (fun x => A x-B x) := by
    funext x; simp only [packet,sub_mul]
  rw [he]
  exact congrArg ENNReal.toReal
    (eLpNorm_packet m (hA.aestronglyMeasurable.sub hB.aestronglyMeasurable))

lemma physicalDist_packet_lt {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : MemLp A 2 slowVolume) (hB : MemLp B 2 slowVolume) (m : ℤ) {ε : ℝ}
    (hε : 0 < ε) (hAB : eLpNorm (fun x => A x-B x) 2 slowVolume < ENNReal.ofReal ε) :
    physicalDist (packet m A) (packet m B) < ε := by
  rw [physicalDist_packet hA hB]
  exact (ENNReal.toReal_lt_toReal (hA.sub hB).eLpNorm_ne_top ENNReal.ofReal_ne_top).2 hAB |>.trans_eq
    (ENNReal.toReal_ofReal hε.le)

lemma physicalDist_add_le {f g h j : TripleTorus → ℂ}
    (hf : MemLp f 2 tripleVolume) (hg : MemLp g 2 tripleVolume)
    (hh : MemLp h 2 tripleVolume) (hj : MemLp j 2 tripleVolume) :
    physicalDist (fun x => f x+h x) (fun x => g x+j x) ≤ physicalDist f g+physicalDist h j := by
  change physicalDist (f+h) (g+j) ≤ _
  rw [physicalDist_eq_norm (hf.add hh) (hg.add hj),hf.toLp_add hh,hg.toLp_add hj]
  rw [show hf.toLp f+hh.toLp h-(hg.toLp g+hj.toLp j) =
    (hf.toLp f-hg.toLp g)+(hh.toLp h-hj.toLp j) by abel]
  simpa only [physicalDist_eq_norm hf hg,physicalDist_eq_norm hh hj] using
    norm_add_le (hf.toLp f-hg.toLp g) (hh.toLp h-hj.toLp j)

lemma physicalDist_small_sum {ι : Type*} [Fintype ι]
    {m : ι → ℤ} {A B : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 slowVolume) (hB : ∀ i, MemLp (B i) 2 slowVolume)
    {ε : ℝ} (hε : 0 < ε)
    (hAB : ∀ i, eLpNorm (fun x => A i x-B i x) 2 slowVolume <
      ENNReal.ofReal (ε/(Fintype.card ι+1))) :
    physicalDist (finitePacketVector m A) (finitePacketVector m B) < ε := by
  have hc : (0:ℝ) < Fintype.card ι+1 := by positivity
  have he : 0 < ε/(Fintype.card ι+1) := div_pos hε hc
  calc
    _ ≤ ∑ i, physicalDist (packet (m i) (A i)) (packet (m i) (B i)) :=
      physicalDist_finsum (fun i => memLp_packet (hA i) _) (fun i => memLp_packet (hB i) _)
    _ ≤ ∑ _i : ι, ε/(Fintype.card ι+1) := Finset.sum_le_sum
      (fun i _ => (physicalDist_packet_lt (hA i) (hB i) (m i) he (hAB i)).le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hc).2
      nlinarith

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
namespace NeutralStep
variable {ι κ : Type*} {F : PassagePackets ι} (s : NeutralStep F)

/-- Restrict a simultaneously transported finite family to a chosen root
list. This is the SAME physical passage, not another existence choice. -/
public def reindex (r : κ → ι) : NeutralStep (F.reindex r) where
  δ := s.δ
  cut := s.cut
  L := s.L
  δpos := s.δpos
  δsmall := s.δsmall
  Lpos := s.Lpos
  geometry := s.geometry
  jitter := s.jitter
  n := s.n
  positive := s.positive
  χ := fun k => s.χ (r k)
  S := fun k => s.S (r k)
  indices := fun k => s.indices (r k)
  final := s.final.reindex (fun p => ⟨r p.1,p.2⟩)
  spare := ⟨fun _k => s.spare.1 _,fun _k => s.spare.2 _⟩
  speed := s.speed
  mode := fun _k => s.mode _
  amplitude := fun _k => s.amplitude _
  lift := fun _k => s.lift _
  good := s.final.reindex_good _ s.good

lemma reindex_chart (r : κ → ι) : (s.reindex r).chart = s.chart := rfl
lemma reindex_nextFrame (r : κ → ι) (frame : PhysicalFrame) :
    (s.reindex r).nextFrame frame = s.nextFrame frame := rfl

lemma reindex_outputVector (r : κ → ι) (k : κ) :
    outputVector (s.reindex r).final k = outputVector s.final (r k) := by
  funext x
  rfl

lemma reindex_outputDensity (r : κ → ι) (k : κ) :
    outputDensity (s.reindex r).final k = outputDensity s.final (r k) := by
  funext x
  rfl

lemma reindex_final_injective (r : κ → ι)
    (hd : Pairwise (fun i j : κ => Disjoint (s.S (r i)) (s.S (r j)))) :
    Injective (s.reindex r).final.m := by
  intro i j hij
  apply output_index_injective hd
  simpa only [(s.reindex r).mode] using hij

/-- Exact vector regrouping of the retained coefficients over their old roots. -/
lemma finitePacketVector_output [Fintype ι] :
    finitePacketVector s.final.m s.final.A = fun x => ∑ i, outputVector s.final i x := by
  funext x
  simp only [finitePacketVector,outputVector,Fintype.sum_sigma]

lemma physicalDist_total [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    (he : ∀ i, physicalError (packet (F.m i) (F.A i))
      (outputVector s.final i ∘ s.chart) < (ε/(Fintype.card ι+1))^2) :
    physicalDist (finitePacketVector F.m F.A)
      (finitePacketVector s.final.m s.final.A ∘ s.chart) < ε := by
  have hFc i : MemLp (packet (F.m i) (F.A i)) 2 tripleVolume :=
    (continuous_packet (F.continuous_amplitude i)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGc i : MemLp (outputVector s.final i ∘ s.chart) 2 tripleVolume :=
    ((continuous_outputVector s.final i).comp (continuous_passageChart (s.geometry.Hcontinuous s.n))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : (0:ℝ) < Fintype.card ι+1 := by positivity
  have he' i : physicalDist (packet (F.m i) (F.A i)) (outputVector s.final i ∘ s.chart) <
      ε/(Fintype.card ι+1) := (physicalDist_lt_iff _ _ (div_pos hε hc)).2 (he i)
  rw [s.finitePacketVector_output]
  calc
    _ ≤ ∑ i, physicalDist (packet (F.m i) (F.A i)) (outputVector s.final i ∘ s.chart) :=
      physicalDist_finsum hFc hGc
    _ ≤ ∑ _i : ι, ε/(Fintype.card ι+1) := Finset.sum_le_sum (fun i _ => (he' i).le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
      apply (div_lt_iff₀ hc).2
      nlinarith

end NeutralStep
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- A simultaneous neutral passage with repeated modes. Distinct old modes
have disjoint scalar retained sets, and equal modes share the same cutoff. -/
theorem exists_grouped_neutral {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (τ : ι → ι) (hτ : Involutive τ) (hr : F.Reflection τ)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ s : NeutralStep F, s.δ < κ ∧
      Q.Close ζ frame F.V (s.nextFrame frame) s.final.V ∧
      (∀ i j, F.m i ≠ F.m j → Disjoint (s.S i) (s.S j)) ∧
      (∀ i x a, s.χ (τ i) x a=s.χ i (-x) a) ∧
      (∃ σ, Involutive σ ∧ s.final.Reflection σ ∧ ∀ i, (σ i).1=τ i.1) ∧
      ∀ i, physicalError (packet (F.m i) (F.A i))
        (outputVector s.final i ∘ s.chart) < ε ∧
        (∫ z, |outputDensity s.final i z-F.marginalDensity i z| ∂phaseHaar) < ε := by
  obtain ⟨c,hc,h0,χ,hχ,hd,_he,hrχ⟩ := scalar_grouped_neutral_cutoffs F hr
  obtain ⟨s,hsχ,_hsc,hsδ,hjet,hs⟩ := exists_controlled_neutral F hc h0 (fun i x _ => χ i x)
    (fun i => (hχ i).1.comp contDiff_fst)
    (fun i => compactSupport_frequency_cylinder (hχ i).2.1)
    (fun i _ => (hχ i).2.2.1) (fun i x _ => (hχ i).2.2.2.1 x)
    (fun i => (hχ i).2.2.2.2) Q frame hε hκ hζ
  refine ⟨s,hsδ,hjet,?_,?_,?_,hs⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨a,ha⟩ := (s.indices i k).mp hki
    obtain ⟨b,hb⟩ := (s.indices j k).mp hkj
    rw [hsχ] at ha hb
    exact Set.disjoint_left.mp (hd i j hij) (subset_tsupport _ ha) (subset_tsupport _ hb)
  · intro i x a
    simpa only [hsχ] using hrχ i x
  · obtain ⟨σ,hroot,hσ,hrσ⟩ := s.reflection hr hτ (by simpa only [hsχ] using fun i x _ => hrχ i x)
    exact ⟨σ,hσ,hrσ,hroot⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators
namespace ThreeTorus
namespace PassagePackets

lemma marginalDensity_congr {ι κ : Type*} {F : PassagePackets ι} {G : PassagePackets κ}
    {i : ι} {j : κ} (hm : F.m i=G.m j) (hA : F.A i=G.A j) (hV : F.V=G.V) :
    F.marginalDensity i =ᵐ[AddCircle.haarAddCircle] G.marginalDensity j := by
  have hv : F.periodic.lift=G.periodic.lift := by
    funext x
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
    exact congrFun hV x
  have he : AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (F.marginalDensity i z)) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (G.marginalDensity j z)) := by
    rw [← F.marginalDensity_spectral i,← G.marginalDensity_spectral j,hm,hA,hv]
  have h := (withDensity_eq_iff_of_sigmaFinite
    (F.marginalDensity_measurable i).ennreal_ofReal.aemeasurable
    (G.marginalDensity_measurable j).ennreal_ofReal.aemeasurable).mp he
  filter_upwards [h] with z hz
  have hh := congrArg ENNReal.toReal hz
  simpa only [ENNReal.toReal_ofReal (F.marginalDensity_nonneg i z),
    ENNReal.toReal_ofReal (G.marginalDensity_nonneg j z)] using hh

lemma marginalDensity_reindex {ι κ : Type*} (F : PassagePackets ι) (r : κ → ι) (i : κ) :
    (F.reindex r).marginalDensity i=F.marginalDensity (r i) := rfl

lemma append_marginalDensity_left {ι κ : Type*} (F : PassagePackets ι) (G : PassagePackets κ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgF : F.GoodArc δ) (hgG : G.GoodArc δ) (hV : G.V=F.V) (i : ι) :
    (F.append G hδ hgF hgG hV).marginalDensity (Sum.inl i) =ᵐ[AddCircle.haarAddCircle] F.marginalDensity i :=
  marginalDensity_congr rfl rfl rfl

end PassagePackets
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
lemma integral_abs_sum_sub_le_of_integrable {ι : Type*} [Fintype ι]
    {p q : ι → UnitAddCircle → ℝ} (hp : ∀ i, Integrable (p i) phaseHaar)
    (hq : ∀ i, Integrable (q i) phaseHaar) :
    (∫ z, |(∑ i, p i z)-(∑ i, q i z)| ∂phaseHaar) ≤
      ∑ i, ∫ z, |p i z-q i z| ∂phaseHaar := by
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∫ z, ∑ i, |p i z-q i z| ∂phaseHaar := integral_mono
      ((integrable_finsetSum _ (fun i _ => (hp i).sub (hq i))).abs)
      (integrable_finsetSum _ (fun i _ => ((hp i).sub (hq i)).abs))
      (fun z => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := integral_finsetSum _ (fun i _ => ((hp i).sub (hq i)).abs)

namespace NeutralStep
variable {ι : Type*} [Fintype ι] {F : PassagePackets ι} (s : NeutralStep F)

lemma density_total {ε : ℝ} (hε : 0 < ε)
    (he : ∀ i, (∫ z, |outputDensity s.final i z-F.marginalDensity i z| ∂phaseHaar) <
      ε/(Fintype.card ι+1)) :
    (∫ z, |(∑ j, s.final.marginalDensity j z)-(∑ i, F.marginalDensity i z)| ∂phaseHaar) < ε := by
  have heq (z : UnitAddCircle) : (∑ j, s.final.marginalDensity j z)=∑ i, outputDensity s.final i z := by
    simp only [s.final.marginalDensity_eq s.spare,outputDensity,Fintype.sum_sigma]
  simp_rw [heq]
  calc
    _ ≤ ∑ i, ∫ z, |outputDensity s.final i z-F.marginalDensity i z| ∂phaseHaar :=
      integral_abs_sum_sub_le_of_integrable
        (fun i => continuous_circle_integrable (continuous_outputDensity s.final i)) F.marginalDensity_integrable
    _ ≤ ∑ _i : ι, ε/(Fintype.card ι+1) := Finset.sum_le_sum (fun i _ => (he i).le)
    _ < ε := by
      have hc : (0:ℝ) < Fintype.card ι+1 := by positivity
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
      apply (div_lt_iff₀ hc).2
      nlinarith

end NeutralStep

/-- Simultaneous transport of two real lists with the SAME physical passage.
The first list retains injective angular indices; no cross-list orthogonality
or disjointness is assumed. -/
theorem exists_neutral_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : PassagePackets ι) (H : PassagePackets κ) (hmi : Injective F.m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgF : F.GoodArc δ) (hgH : H.GoodArc δ) (hV : H.V=F.V)
    (τ : ι → ι) (σ : κ → κ) (hτ : Involutive τ) (hσ : Involutive σ)
    (hrF : F.Reflection τ) (hrH : H.Reflection σ)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε η ζ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ s : NeutralStep (F.append H hδ hgF hgH hV),
      s.δ < η ∧ Q.Close ζ frame F.V (s.nextFrame frame) s.final.V ∧
      Injective (s.reindex Sum.inl).final.m ∧
      (∃ τ', Involutive τ' ∧ (s.reindex Sum.inl).final.Reflection τ') ∧
      (∃ σ', Involutive σ' ∧ (s.reindex Sum.inr).final.Reflection σ') ∧
      physicalDist (finitePacketVector F.m F.A)
        (finitePacketVector (s.reindex Sum.inl).final.m (s.reindex Sum.inl).final.A ∘ s.chart) < ε ∧
      physicalDist (finitePacketVector H.m H.A)
        (finitePacketVector (s.reindex Sum.inr).final.m (s.reindex Sum.inr).final.A ∘ s.chart) < ε ∧
      (∫ z, |(∑ j, (s.reindex Sum.inl).final.marginalDensity j z)-
        (∑ i, F.marginalDensity i z)| ∂phaseHaar) < ε := by
  classical
  let U := F.append H hδ hgF hgH hV
  let r : ι ⊕ κ → ι ⊕ κ := Sum.map τ σ
  have hr : U.Reflection r := F.append_reflection H hδ hgF hgH hV hrF hrH
  have hri : Involutive r := by
    intro i; cases i with
    | inl i => exact congrArg Sum.inl (hτ i)
    | inr i => exact congrArg Sum.inr (hσ i)
  let a := ε/(Fintype.card ι+1)
  let b := ε/(Fintype.card κ+1)
  have ha : 0 < a := div_pos hε (by positivity)
  have hb : 0 < b := div_pos hε (by positivity)
  have he : 0 < min (min (a^2) (b^2)) a := lt_min (lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)) ha
  obtain ⟨s,hsδ,hjet,hd,hχ,_hr,hs⟩ := exists_grouped_neutral U r hri hr Q frame he hη hζ
  refine ⟨s,hsδ,hjet,?_,?_,?_,?_,?_,?_⟩
  · apply s.reindex_final_injective
    intro i j hij
    exact hd (Sum.inl i) (Sum.inl j) (fun he => hij (hmi he))
  · have hh : (U.reindex Sum.inl).Reflection τ := U.reindex_reflection hr (fun _ => rfl)
    obtain ⟨τ',_,hi,hh'⟩ := (s.reindex Sum.inl).reflection hh hτ (fun i x a => hχ (Sum.inl i) x a)
    exact ⟨τ',hi,hh'⟩
  · have hh : (U.reindex Sum.inr).Reflection σ := U.reindex_reflection hr (fun _ => rfl)
    obtain ⟨σ',_,hi,hh'⟩ := (s.reindex Sum.inr).reflection hh hσ (fun i x a => hχ (Sum.inr i) x a)
    exact ⟨σ',hi,hh'⟩
  · exact (s.reindex Sum.inl).physicalDist_total hε (fun i =>
      ((hs (Sum.inl i)).1.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  · exact (s.reindex Sum.inr).physicalDist_total hε (fun i =>
      ((hs (Sum.inr i)).1.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  · have hh := (s.reindex Sum.inl).density_total hε (fun i =>
      ((hs (Sum.inl i)).2.trans_le (min_le_right _ _)))
    have heq : (fun z => ∑ i, (U.reindex Sum.inl).marginalDensity i z) =ᵐ[phaseHaar]
        (fun z => ∑ i, F.marginalDensity i z) := by
      filter_upwards [ae_all_iff.2 (fun i => F.append_marginalDensity_left H hδ hgF hgH hV i)] with z hz
      exact Finset.sum_congr rfl (fun i _ => hz i)
    rwa [integral_congr_ae (heq.mono (fun z hz => congrArg (fun t => |(∑ j, (s.reindex Sum.inl).final.marginalDensity j z)-t|) hz))] at hh

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate
namespace ThreeTorus
namespace PassagePackets
variable {ι : Type*} [Fintype ι] (F : PassagePackets ι)

public abbrev ModeIndex := ↥(Finset.univ.image F.m)

public def modeNeg {τ : ι → ι} (hr : F.Reflection τ) : F.ModeIndex → F.ModeIndex :=
  fun k => ⟨-k.val, by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp k.property
    exact Finset.mem_image.mpr ⟨τ i,Finset.mem_univ _,by rw [hr.index,hi]⟩⟩

lemma modeNeg_involutive {τ : ι → ι} (hr : F.Reflection τ) :
    Involutive (F.modeNeg hr) := fun _k => Subtype.ext (neg_neg _)

/-- Regroup a literal weighted family by its actual nonzero angular mode.
Only algebra is used: no cross-family orthogonality is asserted. -/
public def modeSum (b : ι → ℂ) : PassagePackets F.ModeIndex :=
  F.regroup (fun _ => Finset.univ) Subtype.val
    (fun k => by obtain ⟨i,_,hi⟩ := Finset.mem_image.mp k.property; rw [← hi]; exact F.nonzero i)
    (fun k i => if F.m i=k.val then b i else 0)

lemma modeSum_good (b : ι → ℂ) {δ : ℝ} (hg : F.GoodArc δ) :
    (F.modeSum b).GoodArc δ := hg

lemma modeSum_injective (b : ι → ℂ) : Injective (F.modeSum b).m := Subtype.val_injective

lemma modeSum_vector (b : ι → ℂ) :
    finitePacketVector (F.modeSum b).m (F.modeSum b).A =
      fun x => ∑ i, b i*packet (F.m i) (F.A i) x := by
  classical
  funext x
  change (∑ k : F.ModeIndex, (∑ i, (if F.m i=k.val then b i else 0)*F.A i x.2)*fourier k.val x.1) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let k : F.ModeIndex := ⟨F.m i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  rw [Finset.sum_eq_single k]
  · simp only [k,ite_true,packet,mul_assoc]
  · intro l _ hli
    have hn : F.m i ≠ l.val := by intro h; exact hli (Subtype.ext h.symm)
    simp only [hn,ite_false,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma modeSum_reflection {τ : ι → ι} (hτ : Involutive τ) (hr : F.Reflection τ)
    {b : ι → ℂ} (hb : ∀ i, b (τ i)=conj (b i)) :
    (F.modeSum b).Reflection (F.modeNeg hr) := by
  classical
  have hs (C : ι → ℂ) (hC : ∀ i, C (τ i)=conj (C i)) (k : F.ModeIndex) :
      (∑ i, (if F.m i= -k.val then b i else 0)*C i) =
        conj (∑ i, (if F.m i=k.val then b i else 0)*C i) := by
    rw [← Equiv.sum_comp (hτ.toPerm τ) (fun i => (if F.m i= -k.val then b i else 0)*C i)]
    simp only [Function.Involutive.coe_toPerm,hr.index,neg_inj,hb,hC,map_sum,map_mul,apply_ite,map_zero]
  constructor
  · intro k; rfl
  · intro k p
    exact hs (fun i => F.A i p) (fun i => hr.amplitude i p) k
  · intro k a x
    exact hs (fun i => F.A₀ i a x) (fun i => hr.lift i a x) k

end PassagePackets
end ThreeTorus
end
end

section

/-! Exact measurable spectral calculus for the literal finite packets.
This is the bridge from the energy-map whitening to the
actual physical packet family. It does not assume a spectral constructor. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace ThreeTorus

section FinitePacket
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The spectral measure is the pushforward of the coefficients' actual energy. -/
public def finitePacketSpectralMeasure (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) : Measure UnitAddCircle :=
  (coefficientVolume.withDensity (energyWeight (fun x => A x.1 x.2))).map
    (coefficientFrequency φ m)

lemma coefficient_memLp_iff {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) :
    MemLp (fun x : ι × (UnitAddCircle × UnitAddCircle) => A x.1 x.2) 2 coefficientVolume ↔
      ∀ i, MemLp (A i) 2 slowVolume := by
  refine ⟨fun h i => ?_, coefficient_memLp hAm⟩
  apply (memLp_two_iff_integrable_sq_norm (hAm i).aestronglyMeasurable).2
  exact Measure.ae_count_iff.mp
    ((h.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).prod_right_ae) i

lemma finitePacketSpectralMeasure_eq_sum {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Measurable φ) (m : ι → ℤ) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i)) :
    finitePacketSpectralMeasure φ m A = ∑ i, packetSpectralMeasure φ (m i) (A i) := by
  classical
  ext s hs
  have hz := measurable_coefficientFrequency hφ m
  have hAm : Measurable (fun x : ι × (UnitAddCircle × UnitAddCircle) => A x.1 x.2) :=
    measurable_from_prod_countable_right hA
  have he := measurable_energyWeight hAm
  rw [finitePacketSpectralMeasure, Measure.map_apply hz hs, withDensity_apply _ (hz hs),
    ← lintegral_indicator (hz hs)]
  rw [lintegral_prod _ (he.indicator (hz hs)).aemeasurable, lintegral_count, tsum_fintype,
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hzi : Measurable (fun ua : UnitAddCircle × UnitAddCircle => m i • φ ua.1) :=
    (hφ.comp measurable_fst).const_smul (m i)
  rw [packetSpectralMeasure, Measure.map_apply hzi hs, withDensity_apply _ (hzi hs),
    ← lintegral_indicator (hzi hs)]
  apply lintegral_congr
  intro ua
  simp only [indicator_apply, mem_preimage, coefficientFrequency, energyWeight]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacket_integral_zero {m : ι → ℤ} (hm : ∀ i, m i ≠ 0)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    (∫ x, finitePacketVector m A x ∂tripleVolume) = 0 := by
  change (∫ x, ∑ i, packet (m i) (A i) x ∂tripleVolume) = 0
  rw [integral_finsetSum _
    (fun i _ => (memLp_packet (hA i) (m i)).integrable (by norm_num))]
  simp_rw [packet_integral_zero (hA _) (hm _)]
  simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacket_twist (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) (n : ℤ) (x : TripleTorus) :
    finitePacketVector m A (twistIter φ n x) =
      finitePacketVector m (fun i ua => fourier n (m i • φ ua.1) * A i ua) x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [packet_twistIter]
  dsimp only [packet]
  ring

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacket_correlation {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 slowVolume) (n : ℤ) :
    (∫ x, conj (finitePacketVector m A x) * finitePacketVector m A (twistIter φ n x)
      ∂tripleVolume) =
      ∑ i, ∫ ua, fourier n (m i • φ ua.1) * (‖A i ua‖^2 : ℝ) ∂slowVolume := by
  simp_rw [finitePacket_twist]
  have hB : ∀ i, MemLp (fun ua => fourier n (m i • φ ua.1) * A i ua) 2 slowVolume :=
    fun i => memLp_frequency_mul (hA i) ((hφ.comp measurable_fst).const_smul (m i)) n
  rw [finitePacket_inner hm hA hB]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with ua
  rw [show conj (A i ua) * (fourier n (m i • φ ua.1) * A i ua) =
    fourier n (m i • φ ua.1) * (conj (A i ua) * A i ua) by ring, normSq_complex]

lemma coefficient_normsq_eq_physical {m : ι → ℤ} (hm : Injective m)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    (∫ x : ι × (UnitAddCircle × UnitAddCircle), ‖A x.1 x.2‖^2 ∂coefficientVolume) =
      ∫ x, ‖finitePacketVector m A x‖^2 ∂tripleVolume := by
  rw [coefficient_integral_normsq hAm hA, finitePacket_energy hm hA]

end FinitePacket
end ThreeTorus
end
end

section

/-! Whitening in the literal finite angular-packet family. All operations act on
its actual coefficient functions; angular collisions with the flat filler are
allowed, provided both are indexed by the same injective angular list. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace ThreeTorus
section FinitePacket
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

public def whitenPackets (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (p : UnitAddCircle → ℝ) (A V : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (i : ι) (ua : UnitAddCircle × UnitAddCircle) : ℂ :=
  whitenCoefficient (coefficientFrequency φ m) p (fun x => A x.1 x.2)
    (fun x => V x.1 x.2) (i,ua)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma measurable_whitenPackets {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {p : UnitAddCircle → ℝ} (hp : Measurable p)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i)) (hV : ∀ i, Measurable (V i)) (i : ι) :
    Measurable (whitenPackets φ m p A V i) := by
  apply Measurable.ite (measurableSet_eq_fun
    (hp.comp ((hφ.comp measurable_fst).const_smul (m i))) measurable_const) (hV i)
  exact (hA i).div (Complex.measurable_ofReal.comp
    ((hp.comp ((hφ.comp measurable_fst).const_smul (m i))).sqrt))

lemma whitenPackets_flat {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {p : UnitAddCircle → ℝ} (hp : Measurable p) (hpn : ∀ z, 0 ≤ p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i)) (hV : ∀ i, Measurable (V i))
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    (hflat : finitePacketSpectralMeasure φ m V = phaseHaar) :
    finitePacketSpectralMeasure φ m (whitenPackets φ m p A V) = phaseHaar := by
  exact whiten_energy_map (measurable_coefficientFrequency hφ m)
    (measurable_from_prod_countable_right hA) (measurable_from_prod_countable_right hV)
    hp hpn hpush hflat

lemma memLp_whitenPackets {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {p : UnitAddCircle → ℝ} (hp : Measurable p) (hpn : ∀ z, 0 ≤ p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i)) (hV : ∀ i, Measurable (V i))
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    (hflat : finitePacketSpectralMeasure φ m V = phaseHaar) :
    ∀ i, MemLp (whitenPackets φ m p A V i) 2 slowVolume := by
  apply (coefficient_memLp_iff (measurable_whitenPackets hφ m hp hA hV)).1
  exact whiten_memLp (measurable_coefficientFrequency hφ m)
    (measurable_from_prod_countable_right hA) (measurable_from_prod_countable_right hV)
    hp hpn hpush hflat

lemma whitenPackets_distance {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {p : UnitAddCircle → ℝ} (hp : Measurable p)
    (hpn : ∀ z, 0 ≤ p z) {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hVm : ∀ i, Measurable (V i))
    (hA : ∀ i, MemLp (A i) 2 slowVolume)
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    (hflat : finitePacketSpectralMeasure φ m V = phaseHaar) :
    (∫ x, ‖finitePacketVector m (whitenPackets φ m p A V) x - finitePacketVector m A x‖^2
      ∂tripleVolume) = ∫ z, (Real.sqrt (p z)-1)^2 ∂phaseHaar := by
  have hWm := measurable_whitenPackets hφ m hp hAm hVm
  have hW := memLp_whitenPackets hφ m hp hpn hAm hVm hpush hflat
  simp_rw [← congrFun (finitePacketVector_sub m (whitenPackets φ m p A V) A)]
  rw [← coefficient_normsq_eq_physical (A := fun i ua => whitenPackets φ m p A V i ua - A i ua) hm
    (fun i => (hWm i).sub (hAm i)) (fun i => (hW i).sub (hA i))]
  exact whiten_distance_integral (measurable_coefficientFrequency hφ m)
    (measurable_from_prod_countable_right hAm) (measurable_from_prod_countable_right hVm)
    hp hpn hpush hflat

lemma whitenPackets_reconstruct {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {p : UnitAddCircle → ℝ} (hp : Measurable p) (hpn : ∀ z, 0 ≤ p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i))
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z))) (i : ι) :
    (fun ua => (Real.sqrt (p (m i • φ ua.1)) : ℂ) * whitenPackets φ m p A V i ua)
      =ᵐ[slowVolume] A i := by
  have he := whiten_reconstruct (V := fun x : ι × (UnitAddCircle × UnitAddCircle) => V x.1 x.2)
    (measurable_coefficientFrequency hφ m) (measurable_from_prod_countable_right hA)
    hp hpn hpush
  exact Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod he) i

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma whitenPackets_support (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (p : UnitAddCircle → ℝ) (A V : ι → UnitAddCircle × UnitAddCircle → ℂ)
    {s : Set (UnitAddCircle × UnitAddCircle)}
    (hA : ∀ i, support (A i) ⊆ s) (hV : ∀ i, support (V i) ⊆ s) (i : ι) :
    support (whitenPackets φ m p A V i) ⊆ s := by
  intro ua hua
  by_contra hs
  have ha : A i ua = 0 := by
    by_contra ha
    exact hs (hA i ha)
  have hv : V i ua = 0 := by
    by_contra hv
    exact hs (hV i hv)
  exact hua (by simp [whitenPackets,whitenCoefficient,ha,hv])

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma whitenPackets_reflection (φ : UnitAddCircle → UnitAddCircle) {m : ι → ℤ}
    (r : ι → ι) (hm : ∀ i, m (r i) = -m i)
    {p : UnitAddCircle → ℝ} (hp : ∀ z, p (-z) = p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i ua, A (r i) ua = conj (A i ua))
    (hV : ∀ i ua, V (r i) ua = conj (V i ua)) (i : ι) (ua : UnitAddCircle × UnitAddCircle) :
    whitenPackets φ m p A V (r i) ua = conj (whitenPackets φ m p A V i ua) := by
  classical
  have he : p (m (r i) • φ ua.1) = p (m i • φ ua.1) := by rw [hm,neg_smul,hp]
  by_cases hz : p (m i • φ ua.1) = 0
  · simp [whitenPackets,whitenCoefficient,coefficientFrequency,he,hz,hV]
  · simp [whitenPackets,whitenCoefficient,coefficientFrequency,he,hz,hA]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacketVector_real {m : ι → ℤ} (r : ι → ι) (hr : Involutive r)
    (hm : ∀ i, m (r i) = -m i) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i ua, A (r i) ua = conj (A i ua)) (x : TripleTorus) :
    conj (finitePacketVector m A x) = finitePacketVector m A x := by
  classical
  have he : ∀ i, conj (packet (m i) (A i) x) = packet (m (r i)) (A (r i)) x := by
    intro i
    simp only [packet,map_mul,hm,hA,fourier_neg]
  simp only [finitePacketVector,map_sum,he]
  exact Equiv.sum_comp (Involutive.toPerm r hr) (fun i => packet (m i) (A i) x)

end FinitePacket
end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PacketCalculus ===
section

namespace OAI

/-! Trigonometric approximation, spectral calculus, density distances, and reflected clipping. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Uniform Laurent approximation of a continuous spectral multiplier. -/
lemma exists_uniform_laurent {Ψ : UnitAddCircle → ℂ} (hΨ : Continuous Ψ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℤ →₀ ℂ, ∀ z, ‖Ψ z-∑ k ∈ c.support, c k*fourier k z‖ < δ := by
  let f : C(UnitAddCircle,ℂ) := ⟨Ψ,hΨ⟩
  have hf : f ∈ (Submodule.span ℂ (range (fourier (T := (1:ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  change f ∈ closure (Submodule.span ℂ (range (fourier (T := (1:ℝ)))) : Set C(UnitAddCircle,ℂ)) at hf
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.1 hf δ hd
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  refine ⟨c,?_⟩
  intro z
  have he : g z = ∑ k ∈ c.support, c k*fourier k z := by
    rw [← hc]
    simp [Finsupp.sum]
  rw [← he]
  exact (ContinuousMap.norm_coe_le_norm (f-g) z).trans_lt (by simpa only [dist_eq_norm] using hfg)

end ThreeTorus
end
end

section

/-! Literal measurable finite-packet spectral calculus and Laurent approximation.
No abstract unitary is substituted for the actual twist. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma energy_map_integral_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F : X → ℂ} {p : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y))) :
    (∫ x, ‖F x‖^2 ∂μ) = ∫ y, p y ∂ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
    ((hF.norm.pow_const 2).aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpn) hp.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (energy_map_total hζ hpush)

lemma finite_energy_measure {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ}
    (hF : MemLp F 2 μ) : IsFiniteMeasure (μ.withDensity (energyWeight F)) := by
  apply isFiniteMeasure_withDensity
  have hf := (hasFiniteIntegral_iff_norm _).1
    (hF.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).hasFiniteIntegral
  simpa only [energyWeight,Real.norm_eq_abs,abs_pow,abs_norm] using hf.ne

lemma packetSpectralMeasure_finite {φ : UnitAddCircle → UnitAddCircle} (m : ℤ)
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hA : MemLp A 2 slowVolume) :
    IsFiniteMeasure (packetSpectralMeasure φ m A) := by
  let := finite_energy_measure hA
  exact Measure.isFiniteMeasure_map (slowVolume.withDensity (energyWeight A)) _

section FinitePacket
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma finitePacket_energy_density {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume)
    {p : UnitAddCircle → ℝ} (hp : Measurable p) (hpn : ∀ z, 0 ≤ p z)
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z))) :
    (∫ x, ‖finitePacketVector m A x‖^2 ∂tripleVolume) = ∫ z, p z ∂phaseHaar := by
  rw [← coefficient_normsq_eq_physical hm hAm hA]
  exact energy_map_integral_real (measurable_coefficientFrequency hφ m)
    (measurable_from_prod_countable_right hAm) hp hpn hpush

lemma finitePacket_spectral_moment {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume) (n : ℤ) :
    (∫ x, conj (finitePacketVector m A x)*finitePacketVector m A (twistIter φ n x)
      ∂tripleVolume) = ∫ z, fourier n z ∂finitePacketSpectralMeasure φ m A := by
  rw [finitePacketSpectralMeasure_eq_sum hφ m hAm,integral_finsetSum_measure]
  · rw [finitePacket_correlation hφ hm hA n]
    apply Finset.sum_congr rfl
    intro i _
    rw [packet_spectral_moment_L2 hφ (hAm i) (hA i),packet_correlation_L2 (hA i) hφ]
  · intro i _
    let := packetSpectralMeasure_finite (φ := φ) (m i) (hA i)
    exact (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma finitePacket_flat_moment {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume)
    (hflat : finitePacketSpectralMeasure φ m A = phaseHaar) (n : ℤ) :
    (∫ x, conj (finitePacketVector m A x)*finitePacketVector m A (twistIter φ n x)
      ∂tripleVolume) = if n = 0 then 1 else 0 := by
  rw [finitePacket_spectral_moment hφ hm hAm hA,hflat]
  exact integral_fourier_haar n

/-- Actual spectral multiplication of every retained angular coefficient. -/
public def multiplyPackets (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (a : UnitAddCircle → ℂ) (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (i : ι) (ua : UnitAddCircle × UnitAddCircle) : ℂ := a (m i • φ ua.1)*A i ua

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma measurable_multiplyPackets {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {a : UnitAddCircle → ℂ} (ha : Measurable a)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hA : ∀ i, Measurable (A i)) (i : ι) :
    Measurable (multiplyPackets φ m a A i) :=
  (ha.comp ((hφ.comp measurable_fst).const_smul (m i))).mul (hA i)

lemma multiplyPackets_spectrum {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {p : UnitAddCircle → ℝ} (hp : Measurable p) (hpn : ∀ z, 0 ≤ p z)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hA : ∀ i, Measurable (A i))
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    {a : UnitAddCircle → ℂ} (ha : Measurable a) :
    finitePacketSpectralMeasure φ m (multiplyPackets φ m a A) =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z*‖a z‖^2)) := by
  have he := energy_map_multiplier (measurable_coefficientFrequency hφ m)
    (measurable_from_prod_countable_right hA) hp.ennreal_ofReal hpush ha
  calc
    _ = phaseHaar.withDensity ((fun z => ENNReal.ofReal (p z)) * energyWeight a) := he
    _ = _ := by
      congr 1
      funext z
      simp only [Pi.mul_apply,energyWeight,ENNReal.ofReal_mul (hpn z)]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacketVector_congr_ae {m : ι → ℤ}
    {A B : ι → UnitAddCircle × UnitAddCircle → ℂ} (hAB : ∀ i, A i =ᵐ[slowVolume] B i) :
    finitePacketVector m A =ᵐ[tripleVolume] finitePacketVector m B := by
  have he := ae_all_iff.2 hAB
  have ht := (measurePreserving_snd (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (ν := slowVolume)).quasiMeasurePreserving.ae he
  filter_upwards [ht] with x hx
  exact Finset.sum_congr rfl (fun i _ => by simp only [packet,hx i])

end FinitePacket
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace ThreeTorus

lemma norm_sq_sum_single_live {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (hd : ∀ i j, i ≠ j → a i=0 ∨ a j=0) :
    ‖∑ i, a i‖^2 = ∑ i, ‖a i‖^2 := by
  classical
  by_cases h : ∃ i, a i ≠ 0
  · obtain ⟨i,hi⟩ := h
    have hz (j : ι) (hj : j ≠ i) : a j=0 := (hd i j hj.symm).resolve_left hi
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · intro j _ hj; simp [hz j hj]
    · simp
    · intro j _ hj; exact hz j hj
    · simp
  · have hz : ∀ i, a i=0 := by simpa using h
    simp [hz]

lemma packetSpectralMeasure_zero (φ : UnitAddCircle → UnitAddCircle) (m : ℤ) :
    packetSpectralMeasure φ m (fun _ => 0) = 0 := by
  simp [packetSpectralMeasure]

lemma packetSpectralMeasure_sum_disjoint {ι : Type*} [Fintype ι]
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ) (m : ℤ)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hA : ∀ i, Measurable (A i))
    (hd : ∀ x i j, i ≠ j → A i x=0 ∨ A j x=0) :
    packetSpectralMeasure φ m (fun x => ∑ i, A i x) = ∑ i, packetSpectralMeasure φ m (A i) := by
  classical
  ext s hs
  have hz : Measurable (fun ua : UnitAddCircle × UnitAddCircle => m • φ ua.1) :=
    (hφ.comp measurable_fst).const_smul m
  rw [packetSpectralMeasure,Measure.map_apply hz hs,withDensity_apply _ (hz hs),Measure.finsetSum_apply]
  simp_rw [packetSpectralMeasure,Measure.map_apply hz hs,withDensity_apply _ (hz hs)]
  have he : energyWeight (fun x => ∑ i, A i x) = fun x => ∑ i, energyWeight (A i) x := by
    funext x
    simp only [energyWeight,norm_sq_sum_single_live _ (hd x)]
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖A i x‖)
  change (∫⁻ x in (fun ua : UnitAddCircle × UnitAddCircle => m • φ ua.1) ⁻¹' s,
    energyWeight (fun x => ∑ i, A i x) x ∂slowVolume) = _
  rw [he,lintegral_finsetSum]
  · rfl
  · intro i _
    exact measurable_energyWeight (hA i)

/-- Honest gathering by angular frequency preserves the spectral measure
when repeated modes have disjoint physical coefficient supports. -/
theorem gather_spectrum {ι : Type*} [Fintype ι]
    (m : ι → ℤ) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i)) (J : Finset ℤ) (hJ : ∀ i, m i ∈ J)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (hd : ∀ x i j, i ≠ j → m i=m j → A i x=0 ∨ A j x=0) :
    (∑ k : ↥J, packetSpectralMeasure φ k.val
      (fun x => ∑ i, if m i=k.val then A i x else 0)) =
      ∑ i, packetSpectralMeasure φ (m i) (A i) := by
  classical
  have he (k : ↥J) : packetSpectralMeasure φ k.val
      (fun x => ∑ i, if m i=k.val then A i x else 0) =
      ∑ i, if m i=k.val then packetSpectralMeasure φ (m i) (A i) else 0 := by
    rw [packetSpectralMeasure_sum_disjoint hφ k.val]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : m i=k.val
      · simp [hi]
      · simp [hi,packetSpectralMeasure_zero]
    · intro i
      by_cases hi : m i=k.val <;> simp only [hi,ite_true,ite_false]
      · exact hA i
      · exact measurable_const
    · intro x i j hij
      by_cases hi : m i=k.val <;> by_cases hj : m j=k.val <;> simp only [hi,hj,ite_true,ite_false,eq_self,or_true,true_or]
      exact hd x i j hij (hi.trans hj.symm)
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let k : ↥J := ⟨m i,hJ i⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro l _ hli
    have hn : m i ≠ l.val := fun h => hli (Subtype.ext h.symm)
    simp [hn]
  · simp

namespace PassagePackets
variable {ι : Type*} [Fintype ι] (F : PassagePackets ι)

lemma amplitude_disjoint_of_cylinderCore
    (hd : ∀ i j, i ≠ j → F.m i=F.m j → Disjoint (F.cylinderCore i) (F.cylinderCore j)) :
    ∀ p i j, i ≠ j → F.m i=F.m j → F.A i p=0 ∨ F.A j p=0 := by
  have _ := (inferInstance : Fintype ι)
  intro p i j hij hm
  let x : ℝ := (AddCircle.equivIoc 1 F.o p.1).1
  have hx : x ∈ Ioc F.o (F.o+1) := (AddCircle.equivIoc 1 F.o p.1).2
  have hpx : (x:UnitAddCircle)=p.1 := (AddCircle.equivIoc 1 F.o).symm_apply_apply p.1
  by_cases hi : F.A i p=0
  · exact Or.inl hi
  · right
    by_contra hj
    have hix : F.A₀ i p.2 x ≠ 0 := by
      rw [← F.lift_matches i p.2 x hx,hpx]
      exact hi
    have hjx : F.A₀ j p.2 x ≠ 0 := by
      rw [← F.lift_matches j p.2 x hx,hpx]
      exact hj
    exact Set.disjoint_left.mp (hd i j hij hm)
      (F.support_subset_cylinderCore i p.2 hix) (F.support_subset_cylinderCore j p.2 hjx)

end PassagePackets
end ThreeTorus
end
end

section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ThreeTorus
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma l2_integral_norm_sq (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) f f)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h.symm

lemma integral_norm_product_le (f g : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    (f := (f : Ω → ℂ)) (g := (g : Ω → ℂ)) (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  simp_rw [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  simpa only [l2_integral_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h

lemma density_norm_bound_l2 (f g : Lp ℂ 2 μ) :
    (∫ x, |‖f x‖^2 - ‖g x‖^2| ∂μ) ≤ (‖f‖+‖g‖)*‖f-g‖ := by
  have hiF : Integrable (fun x => ‖f x‖^2) μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hiG : Integrable (fun x => ‖g x‖^2) μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hid (v : Lp ℂ 2 μ) : Integrable (fun x => ‖v x‖ * ‖(f-g) x‖) μ := by
    exact memLp_one_iff_integrable.mp ((Lp.memLp (f-g)).norm.mul (Lp.memLp v).norm)
  have he : ∀ᵐ x ∂μ, |‖f x‖^2 - ‖g x‖^2| ≤
      ‖f x‖ * ‖(f-g) x‖ + ‖g x‖ * ‖(f-g) x‖ := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
    calc
      |‖f x‖^2 - ‖g x‖^2| = |‖f x‖ - ‖g x‖| * (‖f x‖ + ‖g x‖) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f x‖ + ‖g x‖)]
        ring
      _ ≤ ‖f x-g x‖ * (‖f x‖ + ‖g x‖) := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ x, ‖f x‖ * ‖(f-g) x‖ + ‖g x‖ * ‖(f-g) x‖ ∂μ :=
      integral_mono_ae ((hiF.sub hiG).abs) ((hid f).add (hid g)) he
    _ = (∫ x, ‖f x‖ * ‖(f-g) x‖ ∂μ) + (∫ x, ‖g x‖ * ‖(f-g) x‖ ∂μ) := integral_add (hid f) (hid g)
    _ ≤ ‖f‖ * ‖f-g‖ + ‖g‖ * ‖f-g‖ := add_le_add (integral_norm_product_le f (f-g)) (integral_norm_product_le g (f-g))
    _ = _ := by ring

lemma sq_sqrt_sub_sqrt_le_abs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ |x-y| := by
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have hxp := Real.sqrt_nonneg x
  have hyp := Real.sqrt_nonneg y
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have := Real.sqrt_le_sqrt h
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have := Real.sqrt_le_sqrt h
    nlinarith

lemma memLp_sqrt_of_integrable {p : Ω → ℝ} (hp : Integrable p μ)
    (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) : MemLp (fun x => Real.sqrt (p x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hp.aestronglyMeasurable)).mpr
  apply hp.congr
  filter_upwards [hp0] with x hx
  simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

lemma density_hellinger_error [IsProbabilityMeasure μ] {p q : Ω → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x) :
    |(∫ x, Real.sqrt (p x) ∂μ) - ∫ x, Real.sqrt (q x) ∂μ| ≤
      Real.sqrt (∫ x, |p x-q x| ∂μ) := by
  have hps := memLp_sqrt_of_integrable hp hp0
  have hqs := memLp_sqrt_of_integrable hq hq0
  have hs := hps.sub hqs
  have hpi := hps.integrable (by norm_num)
  have hqi := hqs.integrable (by norm_num)
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    (f := fun x => Real.sqrt (p x)-Real.sqrt (q x)) (g := fun _ => (1 : ℝ))
    (by rw [ENNReal.ofReal_ofNat]; exact hs)
    (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, norm_one, one_pow, mul_one,
    integral_const, probReal_univ, one_smul, Real.sqrt_one] at hh
  rw [← integral_sub hpi hqi]
  calc
    |∫ x, Real.sqrt (p x)-Real.sqrt (q x) ∂μ| ≤ ∫ x, ‖Real.sqrt (p x)-Real.sqrt (q x)‖ ∂μ :=
      by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun x => Real.sqrt (p x)-Real.sqrt (q x)) (μ := μ))
    _ ≤ Real.sqrt (∫ x, ‖Real.sqrt (p x)-Real.sqrt (q x)‖^2 ∂μ) := hh
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs) ((hp.sub hq).abs)
      filter_upwards [hp0,hq0] with x hpx hqx
      simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using sq_sqrt_sub_sqrt_le_abs (p x) (q x) hpx hqx

end ThreeTorus

end
end

section

noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology BigOperators
namespace ThreeTorus

lemma energy_integral_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F : X → ℂ} {p r : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hp : Measurable p) (hpn : ∀ y, 0 ≤ p y)
    (hpush : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y))) (hr : Measurable r) :
    (∫ y, p y*r y ∂ν) = ∫ x, ‖F x‖^2*r (ζ x) ∂μ := by
  have hleft : (∫ y, r y ∂ν.withDensity (fun y => ENNReal.ofReal (p y))) =
      ∫ y, p y*r y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hpn _),smul_eq_mul]
  rw [← hleft,← hpush,integral_map hζ.aemeasurable hr.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_energyWeight hF)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [energyWeight,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

lemma integrable_mul_bounded_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => f x*g x) μ := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact .of_forall fun x => by
    change ‖f x*g x‖ ≤ ‖f x‖
    rw [norm_mul,Real.norm_eq_abs (g x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

/-- L¹ contraction for the actual pushed coefficient energies. This proves the
paper's density estimate without postulating any abstract spectral map. -/
lemma energy_density_difference_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ζ : X → Y} {F G : X → ℂ} {p q : Y → ℝ}
    (hζ : Measurable ζ) (hF : Measurable F) (hG : Measurable G)
    (hFl : MemLp F 2 μ) (hGl : MemLp G 2 μ)
    (hp : Measurable p) (hq : Measurable q) (hpi : Integrable p ν) (hqi : Integrable q ν)
    (hpn : ∀ y, 0 ≤ p y) (hqn : ∀ y, 0 ≤ q y)
    (hFp : (μ.withDensity (energyWeight F)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (p y)))
    (hGq : (μ.withDensity (energyWeight G)).map ζ =
      ν.withDensity (fun y => ENNReal.ofReal (q y))) :
    (∫ y, |p y-q y| ∂ν) ≤ ∫ x, |‖F x‖^2-‖G x‖^2| ∂μ := by
  let r : Y → ℝ := fun y => if p y < q y then -1 else 1
  have hr : Measurable r := measurable_const.ite (measurableSet_lt hp hq) measurable_const
  have hb (y) : |r y| ≤ 1 := by dsimp only [r]; split_ifs <;> norm_num
  have he (y) : |p y-q y| = p y*r y-q y*r y := by
    dsimp only [r]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]; ring
  have hFi : Integrable (fun x => ‖F x‖^2) μ := hFl.integrable_norm_pow (by norm_num)
  have hGi : Integrable (fun x => ‖G x‖^2) μ := hGl.integrable_norm_pow (by norm_num)
  have hfr := integrable_mul_bounded_real hFi (hr.comp hζ) (fun x => hb (ζ x))
  have hgr := integrable_mul_bounded_real hGi (hr.comp hζ) (fun x => hb (ζ x))
  calc
    _ = (∫ y, p y*r y ∂ν)-(∫ y, q y*r y ∂ν) := by
      simp_rw [he]
      exact integral_sub (integrable_mul_bounded_real hpi hr hb)
        (integrable_mul_bounded_real hqi hr hb)
    _ = ∫ x, ‖F x‖^2*r (ζ x)-‖G x‖^2*r (ζ x) ∂μ := by
      rw [energy_integral_test hζ hF hp hpn hFp hr,
        energy_integral_test hζ hG hq hqn hGq hr]
      exact (integral_sub hfr hgr).symm
    _ ≤ _ := by
      apply integral_mono (hfr.sub hgr) (hFi.sub hGi).abs
      intro x
      change ‖F x‖^2*r (ζ x)-‖G x‖^2*r (ζ x) ≤ |‖F x‖^2-‖G x‖^2|
      calc
        _ = (‖F x‖^2-‖G x‖^2)*r (ζ x) := by ring
        _ ≤ |(‖F x‖^2-‖G x‖^2)*r (ζ x)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

lemma density_norm_bound_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℂ} (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    (∫ x, |‖F x‖^2-‖G x‖^2| ∂μ) ≤
      (‖hf.toLp F‖+‖hg.toLp G‖)*‖hf.toLp F-hg.toLp G‖ := by
  have he : (∫ x, |‖F x‖^2-‖G x‖^2| ∂μ) =
      ∫ x, |‖hf.toLp F x‖^2-‖hg.toLp G x‖^2| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [he]
  exact density_norm_bound_l2 _ _

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace ThreeTorus
section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma coefficient_norm_eq_physical {m : ι → ℤ} (hm : Injective m)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume) :
    ‖(coefficient_memLp hAm hA).toLp (fun p : ι × (UnitAddCircle × UnitAddCircle) => A p.1 p.2)‖ =
      ‖(memLp_finitePacketVector hA).toLp (finitePacketVector m A)‖ := by
  have hh := coefficient_normsq_eq_physical hm hAm hA
  rw [← norm_toLp_sq (coefficient_memLp hAm hA),← norm_toLp_sq (memLp_finitePacketVector hA)] at hh
  nlinarith [norm_nonneg ((coefficient_memLp hAm hA).toLp (fun p : ι × (UnitAddCircle × UnitAddCircle) => A p.1 p.2)),
    norm_nonneg ((memLp_finitePacketVector hA).toLp (finitePacketVector m A))]

lemma coefficient_difference_norm {m : ι → ℤ} (hm : Injective m)
    {A B : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hBm : ∀ i, Measurable (B i))
    (hAl : ∀ i, MemLp (A i) 2 slowVolume) (hBl : ∀ i, MemLp (B i) 2 slowVolume) :
    ‖(coefficient_memLp hAm hAl).toLp (fun p : ι × (UnitAddCircle × UnitAddCircle) => A p.1 p.2)-
      (coefficient_memLp hBm hBl).toLp (fun p : ι × (UnitAddCircle × UnitAddCircle) => B p.1 p.2)‖ =
      physicalDist (finitePacketVector m A) (finitePacketVector m B) := by
  have hh := coefficient_norm_eq_physical hm (fun i => (hAm i).sub (hBm i))
    (fun i => (hAl i).sub (hBl i))
  rw [Lp.norm_toLp,Lp.norm_toLp] at hh
  change (eLpNorm (fun p : ι × (UnitAddCircle × UnitAddCircle) => A p.1 p.2-B p.1 p.2) 2 coefficientVolume).toReal =
    (eLpNorm (finitePacketVector m (fun i p => A i p-B i p)) 2 tripleVolume).toReal at hh
  rw [finitePacketVector_sub] at hh
  rw [← MemLp.toLp_sub,Lp.norm_toLp,
    physicalDist_eLpNorm (memLp_finitePacketVector hAl) (memLp_finitePacketVector hBl)]
  exact hh

/-- The source's constant-one density bound for the literal finite packets,
including a nonsmooth old admissible vector. -/
theorem finitePacket_density_distance {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Measurable φ) {m : ι → ℤ} (hm : Injective m)
    {A B : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hBm : ∀ i, Measurable (B i))
    (hAl : ∀ i, MemLp (A i) 2 slowVolume) (hBl : ∀ i, MemLp (B i) 2 slowVolume)
    {p q : UnitAddCircle → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hpi : Integrable p phaseHaar) (hqi : Integrable q phaseHaar)
    (hpn : ∀ z, 0 ≤ p z) (hqn : ∀ z, 0 ≤ q z)
    (hAp : finitePacketSpectralMeasure φ m A = phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    (hBq : finitePacketSpectralMeasure φ m B = phaseHaar.withDensity (fun z => ENNReal.ofReal (q z))) :
    (∫ z, |p z-q z| ∂phaseHaar) ≤
      (‖(memLp_finitePacketVector hAl).toLp (finitePacketVector m A)‖+
       ‖(memLp_finitePacketVector hBl).toLp (finitePacketVector m B)‖)*
        physicalDist (finitePacketVector m A) (finitePacketVector m B) := by
  have ha := coefficient_memLp hAm hAl
  have hb := coefficient_memLp hBm hBl
  have he := coefficient_difference_norm hm hAm hBm hAl hBl
  calc
    _ ≤ ∫ x, |‖A x.1 x.2‖^2-‖B x.1 x.2‖^2| ∂coefficientVolume :=
      energy_density_difference_le (measurable_coefficientFrequency hφ m)
        (measurable_from_prod_countable_right hAm) (measurable_from_prod_countable_right hBm)
        ha hb hpm hqm hpi hqi hpn hqn hAp hBq
    _ ≤ _ := by
      have hh := density_norm_bound_memLp ha hb
      rw [coefficient_norm_eq_physical hm hAm hAl,coefficient_norm_eq_physical hm hBm hBl,he] at hh
      exact hh

end
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace ThreeTorus

lemma gather_vector {ι : Type*} [Fintype ι] (m : ι → ℤ)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) (J : Finset ℤ) (hJ : ∀ i, m i ∈ J) :
    finitePacketVector (fun k : ↥J => k.val)
      (fun k x => ∑ i, if m i=k.val then A i x else 0) = finitePacketVector m A := by
  classical
  funext x
  simp only [finitePacketVector,packet,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let k : ↥J := ⟨m i,hJ i⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro l _ hli
    have hn : m i ≠ l.val := fun h => hli (Subtype.ext h.symm)
    simp [hn]
  · simp

namespace PassagePackets
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma marginalDensity_sum_spectrum (F : PassagePackets ι) :
    (∑ i, packetSpectralMeasure (fun u => (F.periodic.lift u:UnitAddCircle)) (F.m i) (F.A i)) =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (∑ i, F.marginalDensity i z)) := by
  simp_rw [F.marginalDensity_spectral]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => F.marginalDensity_nonneg i _)]
  ext s hs
  rw [Measure.finsetSum_apply,withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  rw [lintegral_finsetSum]
  intro i _
  exact (F.marginalDensity_measurable i).ennreal_ofReal

/-- L1 spectral density distance for DIFFERENT finite lists. Repeated modes
are allowed only with actual disjoint coefficient supports. -/
theorem marginalDensity_distance (F : PassagePackets ι) (G : PassagePackets κ)
    (hV : G.V=F.V)
    (hF : ∀ x i j, i ≠ j → F.m i=F.m j → F.A i x=0 ∨ F.A j x=0)
    (hG : ∀ x i j, i ≠ j → G.m i=G.m j → G.A i x=0 ∨ G.A j x=0) :
    (∫ z, |(∑ i, F.marginalDensity i z)-(∑ j, G.marginalDensity j z)| ∂phaseHaar) ≤
      (physicalDist (finitePacketVector F.m F.A) 0+physicalDist (finitePacketVector G.m G.A) 0)*
        physicalDist (finitePacketVector F.m F.A) (finitePacketVector G.m G.A) := by
  classical
  let J := Finset.univ.image F.m ∪ Finset.univ.image G.m
  have hJF i : F.m i ∈ J := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hJG j : G.m j ∈ J := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let A : ↥J → UnitAddCircle × UnitAddCircle → ℂ := fun k x => ∑ i, if F.m i=k.val then F.A i x else 0
  let B : ↥J → UnitAddCircle × UnitAddCircle → ℂ := fun k x => ∑ i, if G.m i=k.val then G.A i x else 0
  have hAc k : Continuous (A k) := continuous_finsetSum _ (fun i _ => by
    by_cases hi : F.m i=k.val <;> simp only [hi,ite_true,ite_false]
    · exact F.continuous_amplitude i
    · exact continuous_const)
  have hBc k : Continuous (B k) := continuous_finsetSum _ (fun i _ => by
    by_cases hi : G.m i=k.val <;> simp only [hi,ite_true,ite_false]
    · exact G.continuous_amplitude i
    · exact continuous_const)
  have hAl k : MemLp (A k) 2 slowVolume := (hAc k).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBl k : MemLp (B k) 2 slowVolume := (hBc k).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let φ : UnitAddCircle → UnitAddCircle := fun u => (F.periodic.lift u:UnitAddCircle)
  have hφ : Measurable φ := AddCircle.measurable_mk'.comp F.speed_continuous.measurable
  have hφG : (fun u => (G.periodic.lift u:UnitAddCircle))=φ := by
    funext x
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
    exact congrArg (fun t : ℝ => (t:UnitAddCircle)) (congrFun hV x)
  have hp : finitePacketSpectralMeasure φ (fun k : ↥J => k.val) A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (∑ i, F.marginalDensity i z)) := by
    rw [finitePacketSpectralMeasure_eq_sum hφ _ (fun k => (hAc k).measurable)]
    exact (gather_spectrum F.m (fun i => (F.continuous_amplitude i).measurable) J hJF hφ hF).trans
      F.marginalDensity_sum_spectrum
  have hq : finitePacketSpectralMeasure φ (fun k : ↥J => k.val) B =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (∑ i, G.marginalDensity i z)) := by
    rw [finitePacketSpectralMeasure_eq_sum hφ _ (fun k => (hBc k).measurable)]
    refine (gather_spectrum G.m (fun i => (G.continuous_amplitude i).measurable) J hJG hφ hG).trans ?_
    rw [← hφG]
    exact G.marginalDensity_sum_spectrum
  have he := finitePacket_density_distance hφ Subtype.val_injective
    (fun k => (hAc k).measurable) (fun k => (hBc k).measurable) hAl hBl
    (Finset.measurable_sum _ (fun i _ => F.marginalDensity_measurable i))
    (Finset.measurable_sum _ (fun i _ => G.marginalDensity_measurable i))
    (integrable_finsetSum _ (fun i _ => F.marginalDensity_integrable i))
    (integrable_finsetSum _ (fun i _ => G.marginalDensity_integrable i))
    (fun z => Finset.sum_nonneg (fun i _ => F.marginalDensity_nonneg i z))
    (fun z => Finset.sum_nonneg (fun i _ => G.marginalDensity_nonneg i z)) hp hq
  have ha := gather_vector F.m F.A J hJF
  have hb := gather_vector G.m G.A J hJG
  have hnA : ‖(memLp_finitePacketVector hAl).toLp (finitePacketVector (fun k : ↥J => k.val) A)‖ =
      physicalDist (finitePacketVector (fun k : ↥J => k.val) A) 0 := by
    rw [physicalDist_eq_norm (memLp_finitePacketVector hAl) MemLp.zero]
    simp
  have hnB : ‖(memLp_finitePacketVector hBl).toLp (finitePacketVector (fun k : ↥J => k.val) B)‖ =
      physicalDist (finitePacketVector (fun k : ↥J => k.val) B) 0 := by
    rw [physicalDist_eq_norm (memLp_finitePacketVector hBl) MemLp.zero]
    simp
  rw [hnA,hnB,ha,hb] at he
  exact he
end PassagePackets
end ThreeTorus
end
end

section

noncomputable section
open Function
open scoped BigOperators
namespace ThreeTorus

/-- Nonzero reflected mode lists are exactly their positive half and its
negative copy. This equivalence is used BEFORE the ratio cutoff choices. -/
public def reflectedIndexEquiv {ι : Type*} (m : ι → ℤ) (hm : ∀ i, m i ≠ 0)
    (τ : ι → ι) (hτ : Involutive τ) (hr : ∀ i, m (τ i) = -m i) :
    ({i : ι // 0 < m i} ⊕ {i : ι // 0 < m i}) ≃ ι where
  toFun := Sum.elim Subtype.val (fun i => τ i.val)
  invFun := fun i => if h : 0 < m i then Sum.inl ⟨i,h⟩ else
    Sum.inr ⟨τ i,by rw [hr]; have hn := hm i; omega⟩
  left_inv := by
    intro i
    rcases i with i|i
    · dsimp only [Sum.elim_inl]
      rw [dif_pos i.property]
    · have hn : ¬ 0 < m (τ i.val) := by rw [hr]; have hp := i.property; omega
      dsimp only [Sum.elim_inr]
      rw [dif_neg hn]
      exact congrArg Sum.inr (Subtype.ext (hτ i.val))
  right_inv := by
    intro i
    dsimp only
    split_ifs
    · rfl
    · exact hτ i

lemma sum_reflected_indices {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (m : ι → ℤ) (hm : ∀ i, m i ≠ 0) (τ : ι → ι) (hτ : Involutive τ)
    (hr : ∀ i, m (τ i) = -m i) (f : ι → M) :
    ∑ i, f i = (∑ i : {i : ι // 0 < m i}, f i.val)+(∑ i : {i : ι // 0 < m i}, f (τ i.val)) := by
  classical
  rw [← (reflectedIndexEquiv m hm τ hτ hr).sum_comp f,Fintype.sum_sum_type]
  rfl

end ThreeTorus
end
end

section

noncomputable section
open Function Set MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace ThreeTorus
variable {ι : Type*} [Fintype ι]

public abbrev PositiveIndex (m : ι → ℤ) := {i : ι // 0 < m i}

public def reflectedVector (m : ι → ℤ) (τ : ι → ι)
    (A : PositiveIndex m → UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) : ℂ :=
  (∑ i, packet (m i.val) (A i) x)+(∑ i, packet (m (τ i.val)) (fun p => conj (A i p)) x)

lemma reflectedVector_eq {m : ι → ℤ} (hm : ∀ i, m i ≠ 0)
    {τ : ι → ι} (hτ : Involutive τ) (hr : ∀ i, m (τ i) = -m i)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hAr : ∀ i p, A (τ i) p=conj (A i p)) :
    finitePacketVector m A = reflectedVector m τ (fun i => A i.val) := by
  funext x
  rw [finitePacketVector,sum_reflected_indices m hm τ hτ hr]
  unfold reflectedVector
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact funext (hAr i.val)

lemma memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => conj (f x)) 2 μ := hf.star

lemma eLpNorm_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℂ) :
    eLpNorm (fun x => conj (f x)) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_star

lemma reflectedVector_memLp (m : ι → ℤ) (τ : ι → ι)
    {A : PositiveIndex m → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 slowVolume) : MemLp (reflectedVector m τ A) 2 tripleVolume :=
  (memLp_finitePacketVector hA).add (memLp_finitePacketVector (fun i => memLp_conj (hA i)))

/-- A single positive-half coefficient approximation controls the entire
real physical vector; the negative half is its exact conjugate copy. -/
lemma physicalDist_reflectedVector {m : ι → ℤ} (τ : ι → ι)
    {A B : PositiveIndex m → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, MemLp (A i) 2 slowVolume) (hB : ∀ i, MemLp (B i) 2 slowVolume)
    {ε : ℝ} (hε : 0 < ε)
    (he : ∀ i, eLpNorm (fun p => A i p-B i p) 2 slowVolume <
      ENNReal.ofReal ((ε/2)/(Fintype.card (PositiveIndex m)+1))) :
    physicalDist (reflectedVector m τ A) (reflectedVector m τ B) < ε := by
  have he2 : 0 < ε/2 := by positivity
  have hp := physicalDist_small_sum (m := fun i : PositiveIndex m => m i.val) hA hB he2 he
  have hn := physicalDist_small_sum (m := fun i : PositiveIndex m => m (τ i.val))
    (fun i => memLp_conj (hA i)) (fun i => memLp_conj (hB i)) he2 (fun i => by
      simpa only [← map_sub,eLpNorm_conj] using he i)
  have ht := physicalDist_add_le
    (memLp_finitePacketVector (m := fun i : PositiveIndex m => m i.val) hA)
    (memLp_finitePacketVector (m := fun i : PositiveIndex m => m i.val) hB)
    (memLp_finitePacketVector (m := fun i : PositiveIndex m => m (τ i.val)) (fun i => memLp_conj (hA i)))
    (memLp_finitePacketVector (m := fun i : PositiveIndex m => m (τ i.val)) (fun i => memLp_conj (hB i)))
  exact ht.trans_lt (by linarith)

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

variable {ι : Type} [Fintype ι] (F : PassagePackets ι)
variable (J : PositiveIndex F.m → Type)

public abbrev RatioPositive := Σ i : PositiveIndex F.m, J i
public abbrev RatioIndex := RatioPositive F J ⊕ RatioPositive F J

public def ratioRoot (τ : ι → ι) : RatioIndex F J → ι :=
  Sum.elim (fun p => p.1.val) (fun p => τ p.1.val)

public def ratioCut (χ : ∀ i, J i → ℝ × UnitAddCircle → ℝ) :
    RatioIndex F J → ℝ × UnitAddCircle → ℝ :=
  Sum.elim (fun p => χ p.1 p.2) (fun p => χ p.1 p.2)

public def ratioTag (b : ∀ i, J i → ℂ) : RatioIndex F J → ℂ :=
  Sum.elim (fun p => b p.1 p.2) (fun p => conj (b p.1 p.2))

lemma ratioTag_reflect (b : ∀ i, J i → ℂ) (i : RatioIndex F J) :
    ratioTag F J b i.swap = conj (ratioTag F J b i) := by
  have _ := (inferInstance : Fintype ι)
  cases i <;> simp only [ratioTag,Sum.swap_inl,Sum.swap_inr,Sum.elim_inl,Sum.elim_inr,starRingEnd_self_apply]

variable {F J}

lemma clipped_reflection {τ : ι → ι} (hr : F.Reflection τ)
    {χ : ∀ i, J i → ℝ × UnitAddCircle → ℝ}
    (hχ : ∀ k, CylinderSmooth (ratioCut F J χ k))
    (hc : ∀ k, HasCompactSupport (ratioCut F J χ k))
    (hs : ∀ k, support (ratioCut F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) :
    (F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).Reflection Sum.swap := by
  have _ := (inferInstance : Fintype ι)
  constructor
  · intro i
    cases i with
    | inl p => exact hr.index p.1.val
    | inr p => change F.m p.1.val = -F.m (τ p.1.val); rw [hr.index,neg_neg]
  · intro i p
    cases i <;> simp only [PassagePackets.clipped,ratioRoot,ratioCut,Sum.swap_inl,
      Sum.swap_inr,Sum.elim_inl,Sum.elim_inr,hr.amplitude,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  · intro i a x
    cases i <;> simp only [PassagePackets.clipped,ratioRoot,ratioCut,Sum.swap_inl,
      Sum.swap_inr,Sum.elim_inl,Sum.elim_inr,hr.lift,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

lemma clipped_equal_mode_disjoint (hi : Injective F.m) {τ : ι → ι} (hr : F.Reflection τ)
    {χ : ∀ i, J i → ℝ × UnitAddCircle → ℝ}
    (hχ : ∀ k, CylinderSmooth (ratioCut F J χ k))
    (hc : ∀ k, HasCompactSupport (ratioCut F J χ k))
    (hs : ∀ k, support (ratioCut F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ)
    (hd : ∀ i, Pairwise (fun j k => Disjoint (tsupport (χ i j)) (tsupport (χ i k)))) :
    ∀ i j, i ≠ j →
      (F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).m i =
      (F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).m j →
      Disjoint ((F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).cylinderCore i)
        ((F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).cylinderCore j) := by
  have _ := (inferInstance : Fintype ι)
  intro i j hij he
  apply Disjoint.mono (F.clipped_core_subset _ _ hχ hc hs i)
    (F.clipped_core_subset _ _ hχ hc hs j)
  rcases i with ⟨i,r⟩|⟨i,r⟩ <;> rcases j with ⟨j,s⟩|⟨j,s⟩
  · change F.m i.val=F.m j.val at he
    have hei : i=j := Subtype.ext (hi he)
    subst j
    exact hd i (by intro h; change r=s at h; subst s; exact hij rfl)
  · change F.m i.val=F.m (τ j.val) at he
    rw [hr.index] at he
    have h1 := i.property; have h2 := j.property
    omega
  · change F.m (τ i.val)=F.m j.val at he
    rw [hr.index] at he
    have h1 := i.property; have h2 := j.property
    omega
  · change F.m (τ i.val)=F.m (τ j.val) at he
    rw [hr.index,hr.index,neg_inj] at he
    have hei : i=j := Subtype.ext (hi he)
    subst j
    exact hd i (by intro h; change r=s at h; subst s; exact hij rfl)

variable [∀ i, Fintype (J i)]

lemma tagged_clipped_vector {τ : ι → ι} (hr : F.Reflection τ)
    {χ : ∀ i, J i → ℝ × UnitAddCircle → ℝ}
    (hχ : ∀ k, CylinderSmooth (ratioCut F J χ k))
    (hc : ∀ k, HasCompactSupport (ratioCut F J χ k))
    (hs : ∀ k, support (ratioCut F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ)
    (b : ∀ i, J i → ℂ) :
    (fun x => ∑ k, ratioTag F J b k *
      packet ((F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).m k)
        ((F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).A k) x) =
    reflectedVector F.m τ (fun i p => ∑ j, b i j*((cylinderTorusCutoff (χ i j) p:ℂ)*F.A i.val p)) := by
  classical
  funext x
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,ratioTag,ratioRoot,ratioCut,
    PassagePackets.clipped,Sum.elim_inl,Sum.elim_inr,reflectedVector,packet,hr.amplitude,
    map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,mul_assoc]

lemma untagged_clipped_vector {τ : ι → ι} (hr : F.Reflection τ)
    {χ : ∀ i, J i → ℝ × UnitAddCircle → ℝ}
    (hχ : ∀ k, CylinderSmooth (ratioCut F J χ k))
    (hc : ∀ k, HasCompactSupport (ratioCut F J χ k))
    (hs : ∀ k, support (ratioCut F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) :
    finitePacketVector (F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).m
      (F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).A =
    reflectedVector F.m τ (fun i p => ∑ j, (cylinderTorusCutoff (χ i j) p:ℂ)*F.A i.val p) := by
  have hh := tagged_clipped_vector hr hχ hc hs (fun _ _ => 1)
  have h1 (k : RatioIndex F J) : ratioTag F J (fun _ _ => 1) k = 1 := by
    cases k <;> simp only [ratioTag,Sum.elim_inl,Sum.elim_inr,map_one]
  change (fun x => ∑ k, packet ((F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).m k)
    ((F.clipped (ratioRoot F J τ) (ratioCut F J χ) hχ hc hs).A k) x) = _
  simpa only [h1,one_mul] using hh

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Preparation ===
section

namespace OAI

/-! Real perturbation, smooth cylinder approximation, tensor preparation, real packet families, and two neutral separations. -/

section

/-!
Concrete preparation with null zero sets for the packet ratios.
The perturbation parameter is REAL and works simultaneously for all packets.
No stage, spectral conclusion, or transport theorem is assumed here.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace ThreeTorus

/-- Apart from a Lebesgue null set of real parameters, a real perturbation
has no zero where the target coefficient is nonzero, up to the original measure.
This is the Fubini step in the manuscript, also for complex coefficients. -/
lemma real_perturbation_nonzero_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {F H : X → ℂ}
    (hF : Measurable F) (hH : Measurable H) :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, F x + (t : ℂ) * H x = 0 → H x = 0 := by
  have hm : MeasurableSet
      {p : X × ℝ | F p.1 + (p.2 : ℂ) * H p.1 = 0 → H p.1 = 0} := by
    apply MeasurableSet.imp
    · exact measurableSet_eq_fun ((hF.comp measurable_fst).add
        ((Complex.measurable_ofReal.comp measurable_snd).mul (hH.comp measurable_fst)))
        measurable_const
    · exact measurableSet_eq_fun (hH.comp measurable_fst) measurable_const
  apply (Measure.ae_ae_comm hm).1
  filter_upwards [] with x
  by_cases hx : H x = 0
  · exact Filter.Eventually.of_forall (fun _ _ => hx)
  · have hc : {t : ℝ | F x + (t : ℂ) * H x = 0}.Subsingleton := by
      intro t ht u hu
      apply Complex.ofReal_injective
      exact mul_right_cancel₀ hx (add_left_cancel (ht.trans hu.symm))
    have hz := hc.countable.measure_zero volume
    have hne : ∀ᵐ t : ℝ, F x + (t : ℂ) * H x ≠ 0 := by
      simpa only [ae_iff, not_not] using hz
    filter_upwards [hne] with t ht
    exact fun h => (ht h).elim

/-- The common real parameter avoids all the finite/countable list's bad fibers. -/
lemma real_perturbation_family_ae {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) [SFinite μ] {F H : ι → X → ℂ}
    (hF : ∀ i, Measurable (F i)) (hH : ∀ i, Measurable (H i)) :
    ∀ᵐ t : ℝ, ∀ i, ∀ᵐ x ∂μ, F i x + (t : ℂ) * H i x = 0 → H i x = 0 := by
  rw [ae_all_iff]
  intro i
  exact real_perturbation_nonzero_ae μ (hF i) (hH i)

/-- The exact weighted zero-set integral asserted in the paper. -/
lemma real_perturbation_zero_set_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {F H : X → ℂ}
    (hF : Measurable F) (hH : Measurable H) :
    ∀ᵐ t : ℝ, ∫ x in {x | F x + (t : ℂ) * H x = 0}, ‖H x‖ ^ 2 ∂μ = 0 := by
  filter_upwards [real_perturbation_nonzero_ae μ hF hH] with t ht
  apply integral_eq_zero_of_ae
  change ∀ᵐ x ∂μ.restrict {x | F x + (t : ℂ) * H x = 0}, ‖H x‖ ^ 2 = 0
  apply (ae_restrict_iff' (measurableSet_eq_fun
    (hF.add (measurable_const.mul hH)) measurable_const)).2
  filter_upwards [ht] with x hx hmem
  simp [hx hmem]

/-- The parameter may be chosen positive and smaller than any prescribed tolerance,
simultaneously for a countable family of coefficient pairs. -/
lemma exists_small_real_perturbation {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) [SFinite μ] {F H : ι → X → ℂ}
    (hF : ∀ i, Measurable (F i)) (hH : ∀ i, Measurable (H i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧
      ∀ i, ∀ᵐ x ∂μ, F i x + (t : ℂ) * H i x = 0 → H i x = 0 := by
  have hvol : volume (Ioo (0 : ℝ) ε) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨t, ht, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae (real_perturbation_family_ae μ hF hH))
  exact ⟨t, ht.1, ht.2, hgood⟩

/-- The weighted coefficient measure in the constant-ratio preparation. -/
public def coefficientMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℂ) : Measure X :=
  μ.withDensity (fun x => (‖F x‖₊ ^ 2 : ℝ≥0∞))

lemma ratio_mul_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F H : X → ℂ}
    (hzero : ∀ᵐ x ∂μ, F x = 0 → H x = 0) :
    (fun x => H x / F x * F x) =ᵐ[μ] H := by
  filter_upwards [hzero] with x hx
  by_cases h : F x = 0
  · simp [h, hx h]
  · exact div_mul_cancel₀ _ h

/-- Ratios are genuinely square integrable for the weighted measure; no
nonvanishing hypothesis on the source coefficient is imposed everywhere. -/
lemma ratio_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F H : X → ℂ} (hF : Measurable F) (hH : Measurable H)
    (hH₂ : MemLp H 2 μ) (hzero : ∀ᵐ x ∂μ, F x = 0 → H x = 0) :
    MemLp (fun x => H x / F x) 2 (coefficientMeasure μ F) := by
  apply (memLp_two_iff_integrable_sq_norm (hH.div hF).aestronglyMeasurable).2
  change Integrable (fun x => ‖H x / F x‖ ^ 2)
    (μ.withDensity (fun x => ((‖F x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)))
  rw [integrable_withDensity_iff_integrable_smul (hF.nnnorm.pow_const 2)]
  apply hH₂.integrable_norm_pow (by norm_num) |>.congr
  filter_upwards [ratio_mul_ae hzero] with x hx
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  simpa only [norm_mul, mul_pow, NNReal.smul_def, NNReal.coe_pow,
    coe_nnnorm, smul_eq_mul, mul_comm] using he.symm

/-- Exact weighted L² identity, as used before ratio truncation and rectangular
approximation in the manuscript. -/
lemma ratio_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F H : X → ℂ} (hF : Measurable F)
    (hzero : ∀ᵐ x ∂μ, F x = 0 → H x = 0) :
    (∫ x, ‖H x / F x‖ ^ 2 ∂coefficientMeasure μ F) = ∫ x, ‖H x‖ ^ 2 ∂μ := by
  change (∫ x, ‖H x / F x‖ ^ 2
    ∂μ.withDensity (fun x => ((‖F x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (hF.nnnorm.pow_const 2)]
  apply integral_congr_ae
  filter_upwards [ratio_mul_ae hzero] with x hx
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  simpa only [norm_mul, mul_pow, NNReal.smul_def, NNReal.coe_pow,
    coe_nnnorm, smul_eq_mul, mul_comm] using he

end ThreeTorus
end
end

section

/-! Measurable ratio localization by actual disjoint smooth cylinder cutoffs.
Compact inner regularity replaces a particular rectangular grid; the retained
pieces are still finitely many disjoint compact subsets of the good cylinder. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace ThreeTorus

lemma simple_compact_capture (ν : Measure (ℝ × UnitAddCircle)) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] (s : SimpleFunc (ℝ × UnitAddCircle) ℂ)
    {U : Set (ℝ × UnitAddCircle)} (hU : IsOpen U) (hν : ν Uᶜ = 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : ↥s.range → Set (ℝ × UnitAddCircle),
      (∀ i, IsCompact (K i) ∧ K i ⊆ U ∩ s ⁻¹' {i.val}) ∧
      Pairwise (Disjoint on K) ∧ ν (⋃ i, K i)ᶜ < ε := by
  classical
  let I := ↥s.range
  obtain ⟨δ,hδ,hδε⟩ := ENNReal.exists_pos_mul_lt (a := (Fintype.card I : ℝ≥0∞))
    (by finiteness) hε
  have he (i : I) := (hU.measurableSet.inter (s.measurableSet_preimage {i.val})).exists_isCompact_sdiff_lt
    (μ := ν) (measure_ne_top _ _) hδ.ne'
  choose K hKU hK hdiff using he
  refine ⟨K,fun i => ⟨hK i,hKU i⟩,?_,?_⟩
  · intro i j hij
    change Disjoint (K i) (K j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    apply hij
    apply Subtype.ext
    exact (hKU i hxi).2.symm.trans (hKU j hxj).2
  · have hsub : (⋃ i, K i)ᶜ ⊆ Uᶜ ∪ ⋃ i : I, (U ∩ s ⁻¹' {i.val}) \ K i := by
      intro x hx
      by_cases hxU : x ∈ U
      · right
        let i : I := ⟨s x,s.mem_range_self x⟩
        exact mem_iUnion.mpr ⟨i,⟨⟨hxU,rfl⟩,fun h => hx (mem_iUnion.mpr ⟨i,h⟩)⟩⟩
      · exact Or.inl hxU
    calc
      ν (⋃ i, K i)ᶜ ≤ ν (Uᶜ ∪ ⋃ i : I, (U ∩ s ⁻¹' {i.val}) \ K i) := measure_mono hsub
      _ ≤ ν Uᶜ + ν (⋃ i : I, (U ∩ s ⁻¹' {i.val}) \ K i) := measure_union_le _ _
      _ = ν (⋃ i : I, (U ∩ s ⁻¹' {i.val}) \ K i) := by rw [hν,zero_add]
      _ ≤ ∑ i : I, ν ((U ∩ s ⁻¹' {i.val}) \ K i) := by
        simpa only [tsum_fintype] using measure_iUnion_le (fun i : I => (U ∩ s ⁻¹' {i.val}) \ K i)
      _ ≤ ∑ _i : I, δ := Finset.sum_le_sum (fun i _ => (hdiff i).le)
      _ = δ * (Fintype.card I : ℝ≥0∞) := by simp [mul_comm]
      _ < ε := hδε

lemma disjoint_cutoffs_value {ι : Type*} [Fintype ι]
    {K : ι → Set (ℝ × UnitAddCircle)} {χ : ι → ℝ × UnitAddCircle → ℝ}
    (hχ : ∀ i x, x ∈ K i → χ i x = 1)
    (hd : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))))
    {i : ι} {x : ℝ × UnitAddCircle} (hx : x ∈ K i) :
    χ i x = 1 ∧ ∀ j, j ≠ i → χ j x = 0 := by
  refine ⟨hχ i x hx,fun j hji => ?_⟩
  by_contra hj
  have hi : x ∈ tsupport (χ i) := subset_tsupport _ (by change χ i x ≠ 0; rw [hχ i x hx]; exact one_ne_zero)
  exact Set.disjoint_left.1 (hd hji) (subset_tsupport _ hj) hi

/-- Smooth disjoint bump representation agrees with a prescribed simple
function off a set of arbitrarily small measure. It also recovers the
untagged constant one there. Zero simple values are retained as colors. -/
theorem simple_smooth_disjoint_capture (ν : Measure (ℝ × UnitAddCircle)) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] (s : SimpleFunc (ℝ × UnitAddCircle) ℂ)
    {U : Set (ℝ × UnitAddCircle)} (hU : IsOpen U) (hν : ν Uᶜ = 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ χ : ↥s.range → ℝ × UnitAddCircle → ℝ,
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U ∧
        ∀ x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      ∃ Z : Set (ℝ × UnitAddCircle), MeasurableSet Z ∧ ν Z < ε ∧
        ∀ x ∉ Z, (∑ i, χ i x) = 1 ∧ (∑ i, i.val * (χ i x:ℂ)) = s x := by
  classical
  obtain ⟨K,hK,hd,hεK⟩ := simple_compact_capture ν s hU hν hε
  obtain ⟨χ,hχ,hdχ⟩ := finite_disjoint_cylinder_cutoffs K (fun _ => U)
    (fun i => (hK i).1) (fun _ => hU) (fun i => (hK i).2.trans inter_subset_left) hd
  refine ⟨χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1⟩,
    hdχ,(⋃ i, K i)ᶜ,(isClosed_iUnion_of_finite (fun i => (hK i).1.isClosed)).measurableSet.compl,
    hεK,?_⟩
  intro x hx
  have hx' : x ∈ ⋃ i, K i := not_not.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  have hh := disjoint_cutoffs_value (fun r y hy => ((hχ r).2.2.2.2 y hy).self_of_nhds) hdχ hi
  have hs : s x = i.val := (hK i).2 hi |>.2
  constructor
  · rw [Finset.sum_eq_single i]
    · exact hh.1
    · intro j _ hj; exact hh.2 j hj
    · simp
  · rw [Finset.sum_eq_single i]
    · rw [hh.1,Complex.ofReal_one,mul_one,hs]
    · intro j _ hj; rw [hh.2 j hj,Complex.ofReal_zero,mul_zero]
    · simp

end ThreeTorus
end
end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThreeTorus

/-- A bounded error supported on a sufficiently small set has small L² norm.
The bound is selected before the exceptional set/cutoffs are selected. -/
lemma exists_measure_bound_eLpNorm_lt {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) {B : ℝ} (hB : 0 ≤ B)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (Z : Set X), MeasurableSet Z → μ Z < δ →
      ∀ f : X → E, AEStronglyMeasurable f μ →
        (∀ x, ‖f x‖ ≤ B) → (∀ x ∉ Z, f x = 0) → eLpNorm f 2 μ < ε := by
  obtain ⟨c,hc,hcε⟩ := ENNReal.exists_pos_mul_lt (a := ‖B‖ₑ) (by finiteness) hε
  refine ⟨c^2,by positivity,fun Z hZ hμ f hfm hf hz => ?_⟩
  have hmono : eLpNorm f 2 μ ≤ eLpNorm (Z.indicator (fun _ : X => B)) 2 μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ Z
    · simpa [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg hB] using hf x
    · simp [Set.indicator_of_notMem hx,hz x hx]
  have hr : (c^2) ^ (1/(2:ℝ)) = c := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  calc
    eLpNorm f 2 μ ≤ eLpNorm (Z.indicator (fun _ : X => B)) 2 μ := hmono
    _ = ‖B‖ₑ * μ Z ^ (1/(2:ℝ)) := by
      rw [eLpNorm_indicator_const hZ (by norm_num) (by norm_num)]
      norm_num
    _ ≤ ‖B‖ₑ * (c^2) ^ (1/(2:ℝ)) := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hμ.le (by positivity))
    _ = c * ‖B‖ₑ := by rw [hr,mul_comm]
    _ < ε := hcε

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace ThreeTorus

/-- Weighted simultaneous approximation of the untagged vector and its
measurable ratio. The finite constants are fixed before the interior trimming;
zero constants are not discarded. -/
theorem weighted_smooth_disjoint_approx (ν : Measure (ℝ × UnitAddCircle)) [IsFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] {R : ℝ × UnitAddCircle → ℂ} (hR : MemLp R 2 ν)
    {U : Set (ℝ × UnitAddCircle)} (hU : IsOpen U) (hν : ν Uᶜ = 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s : SimpleFunc (ℝ × UnitAddCircle) ℂ,
    ∃ χ : ↥s.range → ℝ × UnitAddCircle → ℝ,
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U ∧
        ∀ x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      eLpNorm (fun x => (1:ℂ) - ∑ i, (χ i x:ℂ)) 2 ν < ε ∧
      eLpNorm (fun x => R x - ∑ i, i.val * (χ i x:ℂ)) 2 ν < ε := by
  classical
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε,by norm_num⟩
  obtain ⟨s,hs,_⟩ := hR.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) hε2
  let I := ↥s.range
  let B : ℝ := 1 + Fintype.card I + 2 * ∑ i : I, ‖i.val‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨δ,hδ,hsmall⟩ := exists_measure_bound_eLpNorm_lt (E := ℂ) ν hB hε2
  obtain ⟨χ,hχ,hd,Z,hZ,hZδ,heq⟩ := simple_smooth_disjoint_capture ν s hU hν hδ.ne'
  have hnχ (i : I) (x : ℝ × UnitAddCircle) : ‖(χ i x:ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((hχ i).2.2.2 x).1]
      using ((hχ i).2.2.2 x).2
  have hnχsum (x : ℝ × UnitAddCircle) : ‖∑ i : I, (χ i x:ℂ)‖ ≤ Fintype.card I := calc
    _ ≤ ∑ i : I, ‖(χ i x:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, (1:ℝ) := Finset.sum_le_sum (fun i _ => hnχ i x)
    _ = _ := by simp
  have hntagsum (x : ℝ × UnitAddCircle) : ‖∑ i : I, i.val * (χ i x:ℂ)‖ ≤ ∑ i : I, ‖i.val‖ := calc
    _ ≤ ∑ i : I, ‖i.val * (χ i x:ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hnχ i x))
  have hns (x : ℝ × UnitAddCircle) : ‖s x‖ ≤ ∑ i : I, ‖i.val‖ := by
    let i : I := ⟨s x,s.mem_range_self x⟩
    exact Finset.single_le_sum (fun j _ => norm_nonneg j.val) (Finset.mem_univ i)
  have hu : eLpNorm (fun x => (1:ℂ) - ∑ i, (χ i x:ℂ)) 2 ν < ε/2 := by
    apply hsmall Z hZ hZδ
    · apply Continuous.aestronglyMeasurable
      exact continuous_const.sub (continuous_finsetSum _ (fun i _ =>
        Complex.continuous_ofReal.comp (hχ i).1.continuous))
    · intro x
      have hh := norm_sub_le (1:ℂ) (∑ i : I, (χ i x:ℂ))
      rw [norm_one] at hh
      change ‖(1:ℂ) - ∑ i : I, (χ i x:ℂ)‖ ≤ 1 + Fintype.card I + 2 * ∑ i : I, ‖i.val‖
      have hp : 0 ≤ ∑ i : I, ‖i.val‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
      linarith [hnχsum x]
    · intro x hx
      rw [sub_eq_zero]
      have hh := congrArg (fun t : ℝ => (t:ℂ)) (heq x hx).1
      simpa using hh.symm
  have ht : eLpNorm (fun x => s x - ∑ i, i.val * (χ i x:ℂ)) 2 ν < ε/2 := by
    apply hsmall Z hZ hZδ
    · apply s.measurable.aestronglyMeasurable.sub
      apply Continuous.aestronglyMeasurable
      exact continuous_finsetSum _ (fun i _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (hχ i).1.continuous))
    · intro x
      have hh := norm_sub_le (s x) (∑ i : I, i.val * (χ i x:ℂ))
      have hc : (0:ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
      change ‖s x - ∑ i : I, i.val * (χ i x:ℂ)‖ ≤ 1 + Fintype.card I + 2 * ∑ i : I, ‖i.val‖
      linarith [hns x,hntagsum x]
    · intro x hx
      exact sub_eq_zero.mpr ((heq x hx).2.symm)
  refine ⟨s,χ,hχ,hd,hu.trans_le (by simpa only [ENNReal.add_halves] using (le_self_add : ε/2 ≤ ε/2+ε/2)),?_⟩
  calc
    eLpNorm (fun x => R x - ∑ i, i.val * (χ i x:ℂ)) 2 ν =
      eLpNorm ((R - ⇑s) + (fun x => s x - ∑ i, i.val * (χ i x:ℂ))) 2 ν := by
        congr 1; funext x; simp
    _ ≤ eLpNorm (R-⇑s) 2 ν + eLpNorm (fun x => s x - ∑ i, i.val * (χ i x:ℂ)) 2 ν :=
      eLpNorm_add_le (hR.aestronglyMeasurable.sub s.aestronglyMeasurable) (s.aestronglyMeasurable.sub (continuous_finset_sum Finset.univ fun i _ => continuous_const.mul (Complex.continuous_ofReal.comp (hχ i).1.continuous)).aestronglyMeasurable) (by norm_num)
    _ < ε/2 + ε/2 := ENNReal.add_lt_add hs ht
    _ = ε := ENNReal.add_halves ε

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace ThreeTorus

lemma eLpNorm_coefficientMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F g : X → ℂ} (hF : Measurable F) (hg : Measurable g) :
    eLpNorm g 2 (coefficientMeasure μ F) = eLpNorm (fun x => g x * F x) 2 μ := by
  change eLpNorm g 2 (coefficientMeasure μ F) = eLpNorm (g * F) 2 μ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  change (∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂μ.withDensity (fun x => (‖F x‖₊ ^ 2:ℝ≥0∞))) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ (hF.nnnorm.coe_nnreal_ennreal.pow_const 2)
    (hg.enorm.pow_const _)]
  apply lintegral_congr
  intro x
  simp [Pi.mul_apply,mul_pow,enorm_eq_nnnorm,mul_comm]

lemma finite_coefficientMeasure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : X → ℂ} (hF : MemLp F 2 μ) : IsFiniteMeasure (coefficientMeasure μ F) := by
  apply isFiniteMeasure_withDensity
  have hf := (hasFiniteIntegral_iff_norm _).1
    (hF.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).hasFiniteIntegral
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm,ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm,enorm_eq_nnnorm,ENNReal.coe_pow] using hf.ne

/-- The literal coefficient errors after constant-ratio trimming, not just
errors of the ratios in an auxiliary weighted space. -/
theorem coefficient_smooth_disjoint_approx (μ : Measure (ℝ × UnitAddCircle))
    {F H : ℝ × UnitAddCircle → ℂ} (hFm : Measurable F) (hHm : Measurable H)
    (hF : MemLp F 2 μ) (hH : MemLp H 2 μ)
    (hzero : ∀ᵐ x ∂μ, F x = 0 → H x = 0)
    {U : Set (ℝ × UnitAddCircle)} (hU : IsOpen U)
    (hsupp : ∀ᵐ x ∂μ, x ∉ U → F x = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s : SimpleFunc (ℝ × UnitAddCircle) ℂ,
    ∃ χ : ↥s.range → ℝ × UnitAddCircle → ℝ,
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U ∧
        ∀ x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      eLpNorm (fun x => F x - ∑ i, (χ i x:ℂ)*F x) 2 μ < ε ∧
      eLpNorm (fun x => H x - ∑ i, i.val * ((χ i x:ℂ)*F x)) 2 μ < ε := by
  let := finite_coefficientMeasure hF
  have hν : coefficientMeasure μ F Uᶜ = 0 := by
    rw [coefficientMeasure,withDensity_apply _ hU.measurableSet.compl]
    calc
      _ = ∫⁻ x, (0 : ℝ≥0∞) ∂μ.restrict Uᶜ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hsupp,ae_restrict_mem hU.measurableSet.compl] with x hx hxu
        simp [hx hxu]
      _ = 0 := lintegral_zero
  have hR := ratio_memLp hFm hHm hH hzero
  obtain ⟨s,χ,hχ,hd,hu,ht⟩ := weighted_smooth_disjoint_approx (coefficientMeasure μ F) hR hU hν hε
  have hc : ∀ i, Measurable (fun x => (χ i x:ℂ)) := fun i =>
    Complex.measurable_ofReal.comp (hχ i).1.continuous.measurable
  have hsum : Measurable (fun x => ∑ i, (χ i x:ℂ)) := Finset.measurable_sum _ (fun i _ => hc i)
  have htsum : Measurable (fun x => ∑ i, i.val * (χ i x:ℂ)) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (hc i))
  rw [eLpNorm_coefficientMeasure (g := fun x => (1 : ℂ) - ∑ i, (χ i x:ℂ)) hFm (measurable_const.sub hsum)] at hu
  rw [eLpNorm_coefficientMeasure (g := fun x => H x / F x - ∑ i, i.val * (χ i x:ℂ)) hFm ((hHm.div hFm).sub htsum)] at ht
  refine ⟨s,χ,hχ,hd,?_,?_⟩
  · convert hu using 1
    congr 1; funext x
    simp only [sub_mul,one_mul,Finset.sum_mul]
  · rw [← eLpNorm_congr_ae (show (fun x => (H x/F x - ∑ i, i.val*(χ i x:ℂ))*F x) =ᵐ[μ]
      (fun x => H x - ∑ i, i.val*((χ i x:ℂ)*F x)) from ?_)]
    · exact ht
    · filter_upwards [ratio_mul_ae hzero] with x hx
      simp only [sub_mul,hx,Finset.sum_mul,mul_assoc]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace ThreeTorus

/-- Fundamental cylinder with the exact normalized slow-coordinate measure. -/
public def cylinderVolume (o : ℝ) : Measure (ℝ × UnitAddCircle) :=
  (volume.restrict (Ioc o (o+1))).prod phaseHaar

public def cylinderToSlow (p : ℝ × UnitAddCircle) : UnitAddCircle × UnitAddCircle := (p.1,p.2)

public def slowToCylinder (o : ℝ) (p : UnitAddCircle × UnitAddCircle) : ℝ × UnitAddCircle :=
  (circleRep o p.1,p.2)

lemma measurePreserving_cylinderToSlow (o : ℝ) :
    MeasurePreserving cylinderToSlow (cylinderVolume o) slowVolume := by
  have h : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ioc o (o+1))) phaseHaar := by
    simpa [phaseHaar,AddCircle.volume_eq_smul_haarAddCircle] using AddCircle.measurePreserving_mk 1 o
  exact h.prod (MeasurePreserving.id phaseHaar)

lemma measurable_slowToCylinder (o : ℝ) : Measurable (slowToCylinder o) :=
  ((measurable_circleRep o).comp measurable_fst).prodMk measurable_snd

lemma cylinderToSlow_slowToCylinder (o : ℝ) (p : UnitAddCircle × UnitAddCircle) :
    cylinderToSlow (slowToCylinder o p) = p := by
  simp [cylinderToSlow,slowToCylinder,coe_circleRep]

lemma slowToCylinder_cylinderToSlow (o : ℝ) :
    (slowToCylinder o ∘ cylinderToSlow) =ᵐ[cylinderVolume o] id := by
  have hh : ∀ᵐ x ∂volume.restrict (Ioc o (o+1)), x ∈ Ioc o (o+1) :=
    ae_restrict_mem measurableSet_Ioc
  have hm : ∀ᵐ p ∂cylinderVolume o, p.1 ∈ Ioc o (o+1) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
      (hh.mono (fun x hx => Filter.Eventually.of_forall (fun _y : UnitAddCircle => hx)))
  filter_upwards [hm] with x hx
  simp only [Function.comp_apply,cylinderToSlow,slowToCylinder,id_eq]
  congr 1
  exact circleRep_coe hx

lemma measurePreserving_slowToCylinder (o : ℝ) :
    MeasurePreserving (slowToCylinder o) slowVolume (cylinderVolume o) := by
  refine ⟨measurable_slowToCylinder o,?_⟩
  rw [← (measurePreserving_cylinderToSlow o).map_eq,
    Measure.map_map (measurable_slowToCylinder o) (measurePreserving_cylinderToSlow o).measurable,
    Measure.map_congr (slowToCylinder_cylinderToSlow o),Measure.map_id]

public instance (o : ℝ) : IsProbabilityMeasure (cylinderVolume o) := by
  rw [← (measurePreserving_slowToCylinder o).map_eq]
  exact Measure.isProbabilityMeasure_map (measurable_slowToCylinder o).aemeasurable

lemma eLpNorm_cylinder_pull (o : ℝ) (f : UnitAddCircle × UnitAddCircle → ℂ)
    (hf : AEStronglyMeasurable f slowVolume) :
    eLpNorm (f ∘ cylinderToSlow) 2 (cylinderVolume o) = eLpNorm f 2 slowVolume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_cylinderToSlow o)

lemma eLpNorm_slow_pull (o : ℝ) (f : ℝ × UnitAddCircle → ℂ)
    (hf : AEStronglyMeasurable f (cylinderVolume o)) :
    eLpNorm (f ∘ slowToCylinder o) 2 slowVolume = eLpNorm f 2 (cylinderVolume o) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_slowToCylinder o)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace ThreeTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

public def multiTrigPolynomial (c : (d → ℤ) →₀ ℂ) : C(UnitAddTorus d,ℂ) :=
  c.sum (fun k a => a • UnitAddTorus.mFourier k)

lemma multiTrigPolynomial_apply (c : (d → ℤ) →₀ ℂ) (x : UnitAddTorus d) :
    multiTrigPolynomial c x = ∑ k ∈ c.support, c k * UnitAddTorus.mFourier k x := by
  simp [multiTrigPolynomial,Finsupp.sum]

lemma mFourier_smooth_lift (k : d → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : d → ℝ => UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle))) := by
  change ContDiff ℝ _ (fun x : d → ℝ => ∏ i, fourier (k i) (x i : UnitAddCircle))
  apply contDiff_prod
  intro i _
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).cexp

lemma multiTrigPolynomial_smooth_lift (c : (d → ℤ) →₀ ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : d → ℝ => multiTrigPolynomial c (fun i => (x i : UnitAddCircle))) := by
  simp_rw [multiTrigPolynomial_apply]
  exact ContDiff.sum (fun k _ => contDiff_const.mul (mFourier_smooth_lift k))

/-- The exact existing multivariate Fourier basis supplies smooth finite
polynomials in the FULL torus space, not just a cyclic subspace. -/
theorem exists_L2_multiTrig {f : UnitAddTorus d → ℂ} (hf : MemLp f 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (d → ℤ) →₀ ℂ,
      eLpNorm (fun x => f x-multiTrigPolynomial c x) 2 volume < ENNReal.ofReal ε := by
  classical
  have hd : hf.toLp f ∈ ((Submodule.span ℂ (range (UnitAddTorus.mFourierLp (d := d) 2))).topologicalClosure : Set (Lp ℂ 2 (volume : Measure (UnitAddTorus d)))) := by
    rw [UnitAddTorus.span_mFourierLp_closure_eq_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    trivial
  change hf.toLp f ∈ closure (Submodule.span ℂ (range (UnitAddTorus.mFourierLp (d := d) 2)) : Set (Lp ℂ 2 (volume : Measure (UnitAddTorus d)))) at hd
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.1 hd ε hε
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  have he : ContinuousMap.toLp (E := ℂ) 2 volume ℂ (multiTrigPolynomial c) = g := by
    rw [← hc,multiTrigPolynomial]
    simp [Finsupp.sum]
  have hae : (fun x => f x-multiTrigPolynomial c x) =ᵐ[volume] (fun x => (hf.toLp f-g) x) := by
    filter_upwards [hf.coeFn_toLp,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (multiTrigPolynomial c),
      Lp.coeFn_sub (hf.toLp f) g] with x hx hy hz
    rw [he] at hy
    simp only [hz,Pi.sub_apply,hx,hy]
  refine ⟨c,?_⟩
  rw [eLpNorm_congr_ae hae,← Lp.enorm_def,← ofReal_norm]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  simpa only [dist_eq_norm] using hfg

lemma exists_uniform_multiTrig {f : UnitAddTorus d → ℂ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (d → ℤ) →₀ ℂ, ∀ x, ‖f x-multiTrigPolynomial c x‖ < ε := by
  let F : C(UnitAddTorus d,ℂ) := ⟨f,hf⟩
  have hd : F ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  change F ∈ closure (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d))) : Set C(UnitAddTorus d,ℂ)) at hd
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.1 hd ε hε
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  refine ⟨c,?_⟩
  intro x
  have he : multiTrigPolynomial c = g := hc
  rw [he]
  exact (ContinuousMap.norm_coe_le_norm (F-g) x).trans_lt (by simpa only [dist_eq_norm] using hfg)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace ThreeTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

public def slowPair : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
  MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)

lemma slowPair_symm_apply (p : UnitAddCircle × UnitAddCircle) : slowPair.symm p = ![p.1,p.2] := rfl

lemma continuous_slowPair_symm : Continuous slowPair.symm := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma measurePreserving_slowPair : MeasurePreserving slowPair volume slowVolume :=
  measurePreserving_piFinTwo (fun _ : Fin 2 => phaseHaar)

/-- Arbitrary actual L² coefficients admit smooth periodic approximation in
both slow variables. Density is in the full two-torus L² space. -/
lemma exists_smooth_slow_approx {f : UnitAddCircle × UnitAddCircle → ℂ}
    (hf : MemLp f 2 slowVolume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : UnitAddCircle × UnitAddCircle → ℂ, Continuous g ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => g (p.1,p.2)) ∧
      eLpNorm (fun p => f p-g p) 2 slowVolume < ENNReal.ofReal ε := by
  obtain ⟨c,hc⟩ := exists_L2_multiTrig (hf.comp_measurePreserving measurePreserving_slowPair) hε
  let g : UnitAddCircle × UnitAddCircle → ℂ := multiTrigPolynomial c ∘ slowPair.symm
  have hgc : Continuous g := (multiTrigPolynomial c).continuous.comp continuous_slowPair_symm
  refine ⟨g,hgc,?_,?_⟩
  · have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => ![p.1,p.2]) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
    have he : (fun p : ℝ × ℝ => g (p.1,p.2)) =
        (fun x : Fin 2 → ℝ => multiTrigPolynomial c (fun i => (x i : UnitAddCircle))) ∘
          (fun p : ℝ × ℝ => ![p.1,p.2]) := by
      funext p
      change multiTrigPolynomial c (slowPair.symm ((p.1:UnitAddCircle),(p.2:UnitAddCircle))) = _
      apply congrArg (multiTrigPolynomial c)
      ext i
      fin_cases i <;> rfl
    rw [he]
    exact (multiTrigPolynomial_smooth_lift c).comp hd
  · have he : (fun p => f p-g p) ∘ slowPair =
        fun x => (f ∘ slowPair) x-multiTrigPolynomial c x := by
      funext x
      simp [g,Function.comp_def]
    have heq := eLpNorm_comp_measurePreserving
      (g := fun p => f p-g p) (p := 2)
      (hf.aestronglyMeasurable.sub hgc.aestronglyMeasurable) measurePreserving_slowPair
    rw [he] at heq
    exact heq ▸ hc

lemma circleRep_mem (o : ℝ) (u : UnitAddCircle) : circleRep o u ∈ Ioc o (o+1) :=
  ((AddCircle.measurableEquivIoc 1 o) u).property

lemma cylinderTorusCutoff_rep {χ : ℝ × UnitAddCircle → ℝ} {o : ℝ}
    (hs : support χ ⊆ Ioo o (o+1) ×ˢ univ) (p : UnitAddCircle × UnitAddCircle) :
    cylinderTorusCutoff χ p = χ (circleRep o p.1,p.2) := by
  have hh := cylinderTorusCutoff_eq hs (circleRep_mem o p.1) p.2
  simpa only [coe_circleRep] using hh

lemma cylinderTorusCutoff_bounds {χ : ℝ × UnitAddCircle → ℝ} {o : ℝ}
    (hs : support χ ⊆ Ioo o (o+1) ×ˢ univ) (hb : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (p : UnitAddCircle × UnitAddCircle) :
    0 ≤ cylinderTorusCutoff χ p ∧ cylinderTorusCutoff χ p ≤ 1 := by
  rw [cylinderTorusCutoff_rep hs p]
  exact hb _

lemma cylinderTorusCutoff_fixes {χ : ℝ × UnitAddCircle → ℝ} {o l u : ℝ}
    (hs : support χ ⊆ Ioo o (o+1) ×ˢ univ) (hol : o < l) (huo : u < o+1)
    (hχ : ∀ p ∈ Icc l u ×ˢ univ, χ p = 1)
    {f : UnitAddCircle × UnitAddCircle → ℂ}
    (hf : support f ⊆ ((fun x : ℝ => (x:UnitAddCircle)) '' Icc l u) ×ˢ univ) (p) :
    (cylinderTorusCutoff χ p:ℂ)*f p = f p := by
  by_cases hz : f p = 0
  · simp [hz]
  obtain ⟨x,hx,hxp⟩ := (hf hz).1
  have hxI : x ∈ Ioc o (o+1) := ⟨hol.trans_le hx.1,hx.2.trans huo.le⟩
  have he : p = ((x:UnitAddCircle),p.2) := Prod.ext hxp.symm rfl
  rw [he,cylinderTorusCutoff_eq hs hxI p.2,hχ _ ⟨hx,mem_univ _⟩]
  simp

/-- The same smooth compact cutoff preserves the supported old coefficient,
and smooths without any extra approximation loss. -/
lemma exists_supported_slow_approx {f : UnitAddCircle × UnitAddCircle → ℂ}
    (hf : MemLp f 2 slowVolume) {χ : ℝ × UnitAddCircle → ℝ} {o l u : ℝ}
    (hχs : CylinderSmooth χ) (hχc : HasCompactSupport χ)
    (hχsupp : support χ ⊆ Ioo o (o+1) ×ˢ univ)
    (hχb : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1) (hol : o < l) (huo : u < o+1)
    (hχ1 : ∀ p ∈ Icc l u ×ˢ univ, χ p = 1)
    (hfs : support f ⊆ ((fun x : ℝ => (x:UnitAddCircle)) '' Icc l u) ×ˢ univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : UnitAddCircle × UnitAddCircle → ℂ, Continuous g ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => g (p.1,p.2)) ∧
      eLpNorm (fun p => f p-(cylinderTorusCutoff χ p:ℂ)*g p) 2 slowVolume < ENNReal.ofReal ε := by
  obtain ⟨g,hgc,hgs,hg⟩ := exists_smooth_slow_approx hf hε
  have hmeas : AEStronglyMeasurable
      (fun p => f p-(cylinderTorusCutoff χ p:ℂ)*g p) slowVolume :=
    hf.aestronglyMeasurable.sub
      ((Complex.continuous_ofReal.comp (cylinderTorusCutoff_continuous hχs hχc)).mul
        hgc).aestronglyMeasurable
  refine ⟨g,hgc,hgs,lt_of_le_of_lt (eLpNorm_mono ?_) hg⟩
  intro p
  have he := cylinderTorusCutoff_fixes hχsupp hol huo hχ1 hfs p
  have hb := cylinderTorusCutoff_bounds hχsupp hχb p
  calc
    ‖f p-(cylinderTorusCutoff χ p:ℂ)*g p‖ =
        ‖(cylinderTorusCutoff χ p:ℂ)*(f p-g p)‖ := by rw [mul_sub,he]
    _ ≤ ‖f p-g p‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

lemma cylinder_mem_open_ae (o : ℝ) :
    ∀ᵐ p ∂cylinderVolume o, p ∈ Ioo o (o+1) ×ˢ (univ : Set UnitAddCircle) := by
  have hh : ∀ᵐ x ∂volume.restrict (Ioc o (o+1)), x ∈ Ioo o (o+1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (o+1))] with x hx hn
    exact ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩
  apply (Measure.ae_prod_iff_ae_ae (isOpen_Ioo.prod isOpen_univ).measurableSet).2
  filter_upwards [hh] with x hx
  exact .of_forall fun _ => ⟨hx,mem_univ _⟩

/-- Actual torus coefficient version of weighted ratio approximation. The
cutoffs are compact on the cylinder, but both errors are in normalized torus
L². No mass is dropped where the finite tag is zero. -/
theorem torus_coefficient_smooth_disjoint_approx (o : ℝ)
    {F H : UnitAddCircle × UnitAddCircle → ℂ} (hFm : Measurable F) (hHm : Measurable H)
    (hF : MemLp F 2 slowVolume) (hH : MemLp H 2 slowVolume)
    (hzero : ∀ᵐ x ∂slowVolume, F x=0 → H x=0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s : SimpleFunc (ℝ × UnitAddCircle) ℂ,
    ∃ χ : ↥s.range → ℝ × UnitAddCircle → ℝ,
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ Ioo o (o+1) ×ˢ univ ∧ ∀ x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      eLpNorm (fun x => F x - ∑ i, (cylinderTorusCutoff (χ i) x:ℂ)*F x) 2 slowVolume < ε ∧
      eLpNorm (fun x => H x - ∑ i, i.val*((cylinderTorusCutoff (χ i) x:ℂ)*F x)) 2 slowVolume < ε := by
  let π := cylinderToSlow
  have hπ := measurePreserving_cylinderToSlow o
  have hFm' := hFm.comp hπ.measurable
  have hHm' := hHm.comp hπ.measurable
  have hF' := hF.comp_measurePreserving hπ
  have hH' := hH.comp_measurePreserving hπ
  obtain ⟨s,χ,hχ,hd,hu,ht⟩ := coefficient_smooth_disjoint_approx (cylinderVolume o)
    hFm' hHm' hF' hH' (hπ.quasiMeasurePreserving.ae hzero)
    (isOpen_Ioo.prod isOpen_univ)
    ((cylinder_mem_open_ae o).mono (fun x hx hn => False.elim (hn hx))) hε
  simp only [comp_apply] at hu ht
  have hχsupp i : support (χ i) ⊆ Ioo o (o+1) ×ˢ univ := subset_tsupport (χ i) |>.trans (hχ i).2.2.1
  have hcm i : Measurable (χ i) := (hχ i).1.continuous.measurable
  have hum : AEStronglyMeasurable (fun x => F (cylinderToSlow x)-∑ i, (χ i x:ℂ)*F (cylinderToSlow x))
      (cylinderVolume o) :=
    (hFm'.sub (Finset.measurable_sum _ (fun i _ => (Complex.measurable_ofReal.comp (hcm i)).mul hFm'))).aestronglyMeasurable
  have htm : AEStronglyMeasurable (fun x => H (cylinderToSlow x)-∑ i, i.val*((χ i x:ℂ)*F (cylinderToSlow x)))
      (cylinderVolume o) :=
    (hHm'.sub (Finset.measurable_sum _ (fun i _ => measurable_const.mul
      ((Complex.measurable_ofReal.comp (hcm i)).mul hFm')))).aestronglyMeasurable
  have he i x : χ i (slowToCylinder o x) = cylinderTorusCutoff (χ i) x :=
    (cylinderTorusCutoff_rep (hχsupp i) x).symm
  refine ⟨s,χ,hχ,hd,?_,?_⟩
  · rw [← eLpNorm_slow_pull o _ hum] at hu
    simpa only [Function.comp_def,cylinderToSlow_slowToCylinder,he] using hu
  · rw [← eLpNorm_slow_pull o _ htm] at ht
    simpa only [Function.comp_def,cylinderToSlow_slowToCylinder,he] using ht

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

lemma vector_reindex_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : PassagePackets ι) (e : κ ≃ ι) :
    finitePacketVector (F.reindex e).m (F.reindex e).A = finitePacketVector F.m F.A := by
  funext x
  exact e.sum_comp (fun i => packet (F.m i) (F.A i) x)

lemma tagged_vector_reindex_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : PassagePackets ι) (e : κ ≃ ι) (b : ι → ℂ) :
    (fun x => ∑ i, b (e i)*packet ((F.reindex e).m i) ((F.reindex e).A i) x) =
      fun x => ∑ i, b i*packet (F.m i) (F.A i) x := by
  funext x
  exact e.sum_comp (fun i => b i*packet (F.m i) (F.A i) x)

/-- Source05 constant-ratio preparation, including all zero-tag pieces.
The finite constant tags and compact smooth supports are chosen on positive
modes, then reflected literally. No weighted null set is divided by. -/
theorem exists_reflected_ratio_packets {ι : Type} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m)
    {τ : ι → ι} (hr : F.Reflection τ)
    (H : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (hHm : ∀ i, Measurable (H i)) (hHl : ∀ i, MemLp (H i) 2 slowVolume)
    (hHr : ∀ i p, H (τ i) p=conj (H i p))
    (hzero : ∀ i, ∀ᵐ p ∂slowVolume, F.A i p=0 → H i p=0)
    {δ ε : ℝ} (hg : F.GoodArc δ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ G : PassagePackets (Fin n), ∃ σ : Fin n → Fin n, ∃ b : Fin n → ℂ,
      G.V=F.V ∧ G.GoodArc δ ∧ Involutive σ ∧ G.Reflection σ ∧
      (∀ i, b (σ i)=conj (b i)) ∧
      (∀ i j, i ≠ j → G.m i=G.m j → Disjoint (G.cylinderCore i) (G.cylinderCore j)) ∧
      physicalDist (finitePacketVector F.m F.A) (finitePacketVector G.m G.A) < ε ∧
      physicalDist (finitePacketVector F.m H) (fun x => ∑ i, b i*packet (G.m i) (G.A i) x) < ε := by
  classical
  have hFl i : MemLp (F.A i) 2 slowVolume := (F.continuous_amplitude i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let η := (ε/2)/(Fintype.card (PositiveIndex F.m)+1)
  have hη : 0 < η := by dsimp [η]; positivity
  have ht (i : PositiveIndex F.m) := torus_coefficient_smooth_disjoint_approx F.o
    (F.continuous_amplitude i.val).measurable (hHm i.val) (hFl i.val) (hHl i.val)
    (hzero i.val) ((ENNReal.ofReal_pos.mpr hη).ne')
  choose s χ hχ hd hFe hHe using ht
  let J : PositiveIndex F.m → Type := fun i => ↥(s i).range
  let (i : PositiveIndex F.m) : Fintype (J i) := inferInstanceAs (Fintype ↥(s i).range)
  have hcs : ∀ k, CylinderSmooth (ratioCut F J χ k) := by
    intro k; cases k with
    | inl p => exact (hχ p.1 p.2).1
    | inr p => exact (hχ p.1 p.2).1
  have hcc : ∀ k, HasCompactSupport (ratioCut F J χ k) := by
    intro k; cases k with
    | inl p => exact (hχ p.1 p.2).2.1
    | inr p => exact (hχ p.1 p.2).2.1
  have hss : ∀ k, support (ratioCut F J χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ := by
    intro k; cases k with
    | inl p => exact (subset_tsupport _).trans (hχ p.1 p.2).2.2.1
    | inr p => exact (subset_tsupport _).trans (hχ p.1 p.2).2.2.1
  let G₀ := F.clipped (ratioRoot F J τ) (ratioCut F J χ) hcs hcc hss
  let b₀ : RatioIndex F J → ℂ := ratioTag F J (fun _ j => j.val)
  let e : Fin (Fintype.card (RatioIndex F J)) ≃ RatioIndex F J := (Fintype.equivFin _).symm
  let G := G₀.reindex e
  let σ : Fin (Fintype.card (RatioIndex F J)) → Fin (Fintype.card (RatioIndex F J)) :=
    fun i => e.symm (e i).swap
  have heσ i : e (σ i)=(e i).swap := e.apply_symm_apply _
  have hσ : Involutive σ := by intro i; simp only [σ,Equiv.apply_symm_apply,Sum.swap_swap,Equiv.symm_apply_apply]
  have hr₀ : G₀.Reflection Sum.swap := clipped_reflection hr hcs hcc hss
  have hd₀ := clipped_equal_mode_disjoint hi hr hcs hcc hss hd
  have hv : finitePacketVector G.m G.A = finitePacketVector G₀.m G₀.A := vector_reindex_equiv G₀ e
  have htv : (fun x => ∑ i, b₀ (e i)*packet (G.m i) (G.A i) x) =
      (fun x => ∑ i, b₀ i*packet (G₀.m i) (G₀.A i) x) := tagged_vector_reindex_equiv G₀ e b₀
  refine ⟨_,G,σ,b₀ ∘ e,rfl,hg,hσ,G₀.reindex_reflection hr₀ heσ,?_,?_,?_,?_⟩
  · intro i
    exact (congrArg b₀ (heσ i)).trans (ratioTag_reflect F J _ (e i))
  · intro i j hij hm
    exact hd₀ (e i) (e j) (fun h => hij (e.injective h)) hm
  · rw [hv,untagged_clipped_vector hr hcs hcc hss,
        reflectedVector_eq F.nonzero (hr.involutive hi) hr.index hr.amplitude]
    apply physicalDist_reflectedVector τ (fun i => hFl i.val) _ hε hFe
    intro i
    apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ (fun j _ =>
      (Complex.continuous_ofReal.comp (cylinderTorusCutoff_continuous (hχ i j).1 (hχ i j).2.1)).mul
        (F.continuous_amplitude i.val))
  · change physicalDist _ (fun x => ∑ i, b₀ (e i)*packet (G.m i) (G.A i) x) < ε
    rw [htv,tagged_clipped_vector hr hcs hcc hss,
      reflectedVector_eq F.nonzero (hr.involutive hi) hr.index hHr]
    apply physicalDist_reflectedVector τ (fun i => hHl i.val) _ hε hHe
    intro i
    apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul
      ((Complex.continuous_ofReal.comp (cylinderTorusCutoff_continuous (hχ i j).1 (hχ i j).2.1)).mul
        (F.continuous_amplitude i.val)))

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate
namespace ThreeTorus

lemma physicalDist_add_smul {f g : TripleTorus → ℂ}
    (hf : MemLp f 2 tripleVolume) (hg : MemLp g 2 tripleVolume) (c : ℂ) :
    physicalDist f (fun x => f x+c*g x) = ‖c‖*‖hg.toLp g‖ := by
  change physicalDist f (f+c • g) = _
  rw [physicalDist_eq_norm hf (hf.add (hg.const_smul c)),MemLp.toLp_add,
    MemLp.toLp_const_smul]
  · simp only [sub_add_cancel_left,norm_neg,norm_smul]
  · exact hg
  · exact hf
  · exact hg.const_smul c

namespace PassagePackets
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
lemma append_weighted_vector (F : PassagePackets ι) (H : PassagePackets κ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hgF : F.GoodArc δ) (hgH : H.GoodArc δ) (hV : H.V=F.V)
    (a b : ℂ) :
    (fun x => ∑ i, Sum.elim (fun _ => a) (fun _ => b) i *
      packet ((F.append H hδ hgF hgH hV).m i) ((F.append H hδ hgF hgH hV).A i) x) =
      fun x => a*finitePacketVector F.m F.A x+b*finitePacketVector H.m H.A x := by
  funext x
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,append,finitePacketVector,Finset.mul_sum]

lemma modeSum_add_amplitude (F : PassagePackets ι) (a b : ι → ℂ) (t : ℂ)
    (k : F.ModeIndex) (p : UnitAddCircle × UnitAddCircle) :
    (F.modeSum (fun i => a i+t*b i)).A k p =
      (F.modeSum a).A k p+t*(F.modeSum b).A k p := by
  classical
  change (∑ i, (if F.m i=k.val then a i+t*b i else 0)*F.A i p) =
    (∑ i, (if F.m i=k.val then a i else 0)*F.A i p)+t*∑ i, (if F.m i=k.val then b i else 0)*F.A i p
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring
end PassagePackets

/-- Two actual real smooth packet vectors in a common good-arc twist admit
simultaneous constant-tag clipping. Repeated modes are honestly regrouped;
zero pieces of either vector are retained before the real null-set perturbation. -/
theorem exists_ratio_packets_for_pair {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : PassagePackets ι) (H : PassagePackets κ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hgF : F.GoodArc δ) (hgH : H.GoodArc δ) (hV : H.V=F.V)
    (τ : ι → ι) (σ : κ → κ) (hτ : Involutive τ) (hσ : Involutive σ)
    (hrF : F.Reflection τ) (hrH : H.Reflection σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ G : PassagePackets (Fin n), ∃ ρ : Fin n → Fin n, ∃ b : Fin n → ℂ,
      G.V=F.V ∧ G.GoodArc δ ∧ Involutive ρ ∧ G.Reflection ρ ∧
      (∀ i, b (ρ i)=conj (b i)) ∧
      (∀ i j, i ≠ j → G.m i=G.m j → Disjoint (G.cylinderCore i) (G.cylinderCore j)) ∧
      physicalDist (finitePacketVector F.m F.A) (finitePacketVector G.m G.A) < ε ∧
      physicalDist (finitePacketVector H.m H.A) (fun x => ∑ i, b i*packet (G.m i) (G.A i) x) < ε := by
  classical
  let U := F.append H hδ hgF hgH hV
  let a : ι ⊕ κ → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
  let b : ι ⊕ κ → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  let B := U.modeSum a
  let C := U.modeSum b
  let r : ι ⊕ κ → ι ⊕ κ := Sum.map τ σ
  have hr : U.Reflection r := F.append_reflection H hδ hgF hgH hV hrF hrH
  have hri : Involutive r := by
    intro i; cases i with
    | inl i => exact congrArg Sum.inl (hτ i)
    | inr i => exact congrArg Sum.inr (hσ i)
  have ha : ∀ i, a (r i)=conj (a i) := by intro i; cases i <;> simp [a,r]
  have hb : ∀ i, b (r i)=conj (b i) := by intro i; cases i <;> simp [b,r]
  have hcv : finitePacketVector C.m C.A = finitePacketVector H.m H.A := by
    rw [U.modeSum_vector b,F.append_weighted_vector H hδ hgF hgH hV]
    simp only [zero_mul,one_mul,zero_add]
  have hbl i : MemLp (B.A i) 2 slowVolume := (B.continuous_amplitude i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hcl i : MemLp (C.A i) 2 slowVolume := (C.continuous_amplitude i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hFl : MemLp (finitePacketVector F.m F.A) 2 tripleVolume := memLp_finitePacketVector
    (fun i => (F.continuous_amplitude i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hHl : MemLp (finitePacketVector H.m H.A) 2 tripleVolume := memLp_finitePacketVector
    (fun i => (H.continuous_amplitude i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let M := ‖hHl.toLp (finitePacketVector H.m H.A)‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨t,ht,htε,htz⟩ := exists_small_real_perturbation slowVolume
    (fun i => (B.continuous_amplitude i).measurable) (fun i => (C.continuous_amplitude i).measurable)
    (div_pos (half_pos hε) hM)
  let D := U.modeSum (fun i => a i+(t:ℂ)*b i)
  have hD : D.Reflection (U.modeNeg hr) := U.modeSum_reflection hri hr (by
    intro i; simp only [ha,hb,map_add,map_mul,Complex.conj_ofReal])
  have hC : C.Reflection (U.modeNeg hr) := U.modeSum_reflection hri hr hb
  have hz i : ∀ᵐ p ∂slowVolume, D.A i p=0 → C.A i p=0 := by
    simpa only [D,U.modeSum_add_amplitude] using htz i
  obtain ⟨n,G,ρ,q,hGV,hGg,hρ,hrG,hq,hd,hDG,hCG⟩ := exists_reflected_ratio_packets D
    (U.modeSum_injective _) hD C.A (fun i => (C.continuous_amplitude i).measurable)
    hcl hC.amplitude hz (U.modeSum_good _ (F.append_good H hδ hgF hgH hV)) (half_pos hε)
  have hDv : finitePacketVector D.m D.A = fun x => finitePacketVector F.m F.A x+(t:ℂ)*finitePacketVector H.m H.A x := by
    rw [U.modeSum_vector]
    have he : (fun i => a i+(t:ℂ)*b i) = Sum.elim (fun _ => 1) (fun _ => (t:ℂ)) := by
      funext i; cases i <;> simp [a,b]
    simp_rw [congrFun he]
    rw [F.append_weighted_vector H hδ hgF hgH hV]
    simp only [one_mul]
  have hDt : physicalDist (finitePacketVector F.m F.A) (finitePacketVector D.m D.A) < ε/2 := by
    rw [hDv,physicalDist_add_smul hFl hHl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have hh := (lt_div_iff₀ hM).mp htε
    have hn := norm_nonneg (hHl.toLp (finitePacketVector H.m H.A))
    dsimp only [M] at hh
    nlinarith
  refine ⟨n,G,ρ,q,hGV,hGg,hρ,hrG,hq,hd,?_,?_⟩
  · have hDl : MemLp (finitePacketVector D.m D.A) 2 tripleVolume := memLp_finitePacketVector (fun i => (D.continuous_amplitude i).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    have hGl : MemLp (finitePacketVector G.m G.A) 2 tripleVolume := memLp_finitePacketVector (fun i => (G.continuous_amplitude i).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    exact (physicalDist_triangle hFl hDl hGl).trans_lt (by linarith)
  · change physicalDist (finitePacketVector C.m C.A) _ < ε/2 at hCG
    rw [hcv] at hCG
    exact hCG.trans (by linarith)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

/-- A finite literal real smooth packet list. Repeated frequencies are permitted;
no orthogonality is part of this bookkeeping structure. -/
public structure RealPacketFamily where
  Index : Type
  finite : Fintype Index
  data : PassagePackets Index
  neg : Index → Index
  invol : Involutive neg
  reflected : data.Reflection neg
public instance (F : RealPacketFamily) : Fintype F.Index := F.finite
namespace RealPacketFamily
variable (F : RealPacketFamily)
public def vector : TripleTorus → ℂ := finitePacketVector F.data.m F.data.A
public def density : UnitAddCircle → ℝ := fun z => ∑ i, F.data.marginalDensity i z
lemma continuous_vector : Continuous F.vector :=
  continuous_finsetSum _ (fun i _ => continuous_packet (F.data.continuous_amplitude i))
lemma vector_memLp : MemLp F.vector 2 tripleVolume :=
  F.continuous_vector.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma vector_real (x : TripleTorus) : conj (F.vector x)=F.vector x :=
  finitePacketVector_real F.neg F.invol F.reflected.index F.reflected.amplitude x
lemma vector_centered : (∫ x, F.vector x ∂tripleVolume)=0 :=
  finitePacket_integral_zero F.data.nonzero (fun i => (F.data.continuous_amplitude i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
lemma density_nonneg (z : UnitAddCircle) : 0 ≤ F.density z :=
  Finset.sum_nonneg (fun i _ => F.data.marginalDensity_nonneg i z)
lemma density_measurable : Measurable F.density :=
  Finset.measurable_sum _ (fun i _ => F.data.marginalDensity_measurable i)
lemma density_integrable : Integrable F.density phaseHaar :=
  integrable_finsetSum _ (fun i _ => F.data.marginalDensity_integrable i)

public def append (G : RealPacketFamily) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : F.data.GoodArc δ) (hG : G.data.GoodArc δ) (hV : G.data.V=F.data.V) : RealPacketFamily where
  Index := F.Index ⊕ G.Index
  finite := inferInstance
  data := F.data.append G.data hδ hF hG hV
  neg := Sum.map F.neg G.neg
  invol := by intro i; cases i with
    | inl i => exact congrArg Sum.inl (F.invol i)
    | inr i => exact congrArg Sum.inr (G.invol i)
  reflected := F.data.append_reflection G.data hδ hF hG hV F.reflected G.reflected

lemma append_vector (G : RealPacketFamily) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : F.data.GoodArc δ) (hG : G.data.GoodArc δ) (hV : G.data.V=F.data.V) :
    (F.append G hδ hF hG hV).vector = fun x => F.vector x+G.vector x := by
  funext x
  change (∑ i : F.Index ⊕ G.Index, packet (Sum.elim F.data.m G.data.m i) (Sum.elim F.data.A G.data.A i) x) = _
  rw [Fintype.sum_sum_type]
  rfl

lemma density_energy (hm : Injective F.data.m) :
    (∫ z, F.density z ∂phaseHaar)=physicalDist F.vector 0^2 := by
  let : MeasurableSpace F.Index := ⊤
  let : MeasurableSingletonClass F.Index := ⟨fun _ => trivial⟩
  have hφ : Measurable (fun u => (F.data.periodic.lift u:UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp F.data.speed_continuous.measurable
  have hs := F.data.marginalDensity_sum_spectrum
  rw [← finitePacketSpectralMeasure_eq_sum hφ _ (fun i => (F.data.continuous_amplitude i).measurable)] at hs
  have he := finitePacket_energy_density hφ hm (fun i => (F.data.continuous_amplitude i).measurable)
    (fun i => (F.data.continuous_amplitude i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    F.density_measurable F.density_nonneg hs
  rw [physicalDist_sq,physicalError]
  simpa only [vector,Pi.zero_apply,sub_zero] using he.symm
end RealPacketFamily
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

theorem exists_neutral_families (F H : RealPacketFamily) (hmi : Injective F.data.m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgF : F.data.GoodArc δ) (hgH : H.data.GoodArc δ) (hV : H.data.V=F.data.V)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε η ζ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ s : NeutralStep (F.data.append H.data hδ hgF hgH hV),
      ∃ F' H' : RealPacketFamily,
      F'.data.V=s.final.V ∧ H'.data.V=s.final.V ∧ F'.data.GoodArc s.δ ∧ H'.data.GoodArc s.δ ∧
      s.δ < η ∧ Q.Close ζ frame F.data.V (s.nextFrame frame) F'.data.V ∧ Injective F'.data.m ∧
      physicalDist F.vector (F'.vector ∘ s.chart) < ε ∧
      physicalDist H.vector (H'.vector ∘ s.chart) < ε ∧
      (∫ z, |F'.density z-F.density z| ∂phaseHaar) < ε := by
  obtain ⟨s,hsδ,hjet,hmi',⟨τ',hτ',hrF'⟩,⟨σ',hσ',hrH'⟩,hF',hH',hp⟩ :=
    exists_neutral_pair F.data H.data hmi hδ hgF hgH hV F.neg H.neg F.invol H.invol
      F.reflected H.reflected Q frame hε hη hζ
  let F' : RealPacketFamily := ⟨_,inferInstance,(s.reindex Sum.inl).final,τ',hτ',hrF'⟩
  let H' : RealPacketFamily := ⟨_,inferInstance,(s.reindex Sum.inr).final,σ',hσ',hrH'⟩
  exact ⟨s,F',H',rfl,rfl,(s.reindex Sum.inl).good,(s.reindex Sum.inr).good,hsδ,hjet,hmi',hF',hH',hp⟩

lemma physicalDist_continuous_comp (α : Equiv.Perm TripleTorus) (hc : Continuous α)
    (hm : MeasurePreserving α tripleVolume tripleVolume) (f g : TripleTorus → ℂ) :
    physicalDist (f ∘ α) (g ∘ α)=physicalDist f g := by
  unfold physicalDist physicalError
  exact congrArg Real.sqrt (hm.integral_comp (hc.measurableEmbedding α.injective) (fun x => ‖f x-g x‖^2))

lemma physicalDist_add_right (f g h : TripleTorus → ℂ) :
    physicalDist (fun x => f x+h x) (fun x => g x+h x)=physicalDist f g := by
  unfold physicalDist physicalError
  simp only [add_sub_add_right_eq_sub]

lemma densityDist_triangle {p q r : UnitAddCircle → ℝ}
    (hp : Integrable p phaseHaar) (hq : Integrable q phaseHaar) (hr : Integrable r phaseHaar) :
    (∫ z, |p z-r z| ∂phaseHaar) ≤ (∫ z, |p z-q z| ∂phaseHaar)+(∫ z, |q z-r z| ∂phaseHaar) := by
  calc
    _ ≤ ∫ z, |p z-q z|+|q z-r z| ∂phaseHaar :=
      integral_mono (hp.sub hr).abs (((hp.sub hq).abs).add ((hq.sub hr).abs))
        (fun z => abs_sub_le (p z) (q z) (r z))
    _ = _ := integral_add (hp.sub hq).abs (hq.sub hr).abs
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

lemma multiTrigPolynomial_add (c b : (d → ℤ) →₀ ℂ) :
    multiTrigPolynomial (c+b) = multiTrigPolynomial c+multiTrigPolynomial b := by
  unfold multiTrigPolynomial
  exact Finsupp.sum_add_index' (by intro k; exact zero_smul ℂ (UnitAddTorus.mFourier k)) (fun k a b => add_smul a b (UnitAddTorus.mFourier k))

lemma multiTrigPolynomial_smul (a : ℂ) (c : (d → ℤ) →₀ ℂ) :
    multiTrigPolynomial (a • c) = a • multiTrigPolynomial c := by
  unfold multiTrigPolynomial
  rw [Finsupp.sum_smul_index (h := fun k (a : ℂ) => a • UnitAddTorus.mFourier k) (fun k => zero_smul ℂ (UnitAddTorus.mFourier k))]
  simp only [smul_smul,Finsupp.sum,Finset.smul_sum]

lemma multiTrigPolynomial_single (k : d → ℤ) (a : ℂ) :
    multiTrigPolynomial (Finsupp.single k a) = a • UnitAddTorus.mFourier k := by
  unfold multiTrigPolynomial
  exact Finsupp.sum_single_index (h := fun k (a : ℂ) => a • UnitAddTorus.mFourier k) (zero_smul ℂ (UnitAddTorus.mFourier k))

public def conjugateCoefficients (c : (d → ℤ) →₀ ℂ) : (d → ℤ) →₀ ℂ :=
  Finsupp.mapDomain (fun k => -k) (Finsupp.mapRange conj (map_zero _) c)

omit [Fintype d] in
lemma conjugateCoefficients_apply (c : (d → ℤ) →₀ ℂ) (k : d → ℤ) :
    conjugateCoefficients c k = conj (c (-k)) := by
  have h := Finsupp.mapDomain_apply (neg_injective : Injective (fun k : d → ℤ => -k))
    (Finsupp.mapRange conj (map_zero _) c) (-k)
  simpa only [conjugateCoefficients,neg_neg,Finsupp.mapRange_apply] using h

lemma multiTrigPolynomial_conjugate (c : (d → ℤ) →₀ ℂ) (x : UnitAddTorus d) :
    multiTrigPolynomial (conjugateCoefficients c) x = conj (multiTrigPolynomial c x) := by
  simp only [multiTrigPolynomial,conjugateCoefficients]
  rw [Finsupp.sum_mapDomain_index (h := fun k (a : ℂ) => a • UnitAddTorus.mFourier k) (fun k => zero_smul ℂ (UnitAddTorus.mFourier k)) (fun k a b => add_smul a b (UnitAddTorus.mFourier k))]
  rw [Finsupp.sum_mapRange_index (h := fun k (a : ℂ) => a • UnitAddTorus.mFourier (-k)) (fun k => zero_smul ℂ (UnitAddTorus.mFourier (-k)))]
  simp only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    UnitAddTorus.mFourier_neg,map_sum,map_mul]

lemma integral_mFourier (k : d → ℤ) :
    (∫ x : UnitAddTorus d, UnitAddTorus.mFourier k x) = if k=0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d)) (0:d → ℤ) k
  simpa only [ContinuousMap.inner_toLp,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,
    map_one,one_mul,mul_one,eq_comm] using h

lemma integral_multiTrigPolynomial (c : (d → ℤ) →₀ ℂ) :
    (∫ x : UnitAddTorus d, multiTrigPolynomial c x) = c 0 := by
  classical
  simp only [multiTrigPolynomial_apply]
  rw [integral_finsetSum _ (fun k _ =>
    ((UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (c k))]
  simp only [integral_const_mul,integral_mFourier,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- A finite FULL-torus polynomial can be made exactly real and centered,
with reflected coefficients, without changing the density statement. -/
theorem exists_real_centered_uniform_multiTrig {h : UnitAddTorus d → ℂ}
    (hh : Continuous h) (hr : ∀ x, conj (h x) = h x)
    (hc : ∫ x, h x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (d → ℤ) →₀ ℂ, c 0 = 0 ∧ (∀ k, c (-k)=conj (c k)) ∧
      ∀ x, ‖h x-multiTrigPolynomial c x‖ < ε := by
  classical
  obtain ⟨b,hb⟩ := exists_uniform_multiTrig hh (show 0 < ε/4 by positivity)
  let r : (d → ℤ) →₀ ℂ := (1/2:ℂ) • (b+conjugateCoefficients b)
  have hrk (k : d → ℤ) : r (-k) = conj (r k) := by
    simp only [r,Finsupp.smul_apply,Finsupp.add_apply,conjugateCoefficients_apply,
      neg_neg,smul_eq_mul,map_mul,map_div₀,map_one,map_ofNat,map_add,starRingEnd_self_apply]
    congr 1
    exact add_comm _ _
  have hrp (x : UnitAddTorus d) : multiTrigPolynomial r x =
      (multiTrigPolynomial b x+conj (multiTrigPolynomial b x))/2 := by
    simp only [r,multiTrigPolynomial_smul,multiTrigPolynomial_add,ContinuousMap.smul_apply,
      ContinuousMap.add_apply,smul_eq_mul,multiTrigPolynomial_conjugate]
    ring
  have hdist (x : UnitAddTorus d) : ‖h x-multiTrigPolynomial r x‖ < ε/4 := by
    rw [hrp]
    have he : h x-(multiTrigPolynomial b x+conj (multiTrigPolynomial b x))/2 =
        ((h x-multiTrigPolynomial b x)+conj (h x-multiTrigPolynomial b x))/2 := by
      rw [map_sub,hr x]; ring
    rw [he,norm_div]
    have hn := norm_add_le (h x-multiTrigPolynomial b x) (conj (h x-multiTrigPolynomial b x))
    simp only [Complex.norm_conj] at hn
    rw [Complex.norm_ofNat]
    linarith [hb x]
  have hint : Integrable h volume := hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrint : Integrable (multiTrigPolynomial r) volume :=
    (multiTrigPolynomial r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr0 : ‖r 0‖ ≤ ε/4 := by
    have he : (∫ x, h x-multiTrigPolynomial r x) = -r 0 := by
      rw [integral_sub hint hrint,hc,integral_multiTrigPolynomial,zero_sub]
    have hbnd := norm_integral_le_of_norm_le (μ := (volume : Measure (UnitAddTorus d))) (integrable_const (ε/4)) (.of_forall fun x => (hdist x).le)
    simpa only [he,norm_neg,integral_const,probReal_univ,one_smul] using hbnd
  let c : (d → ℤ) →₀ ℂ := r-Finsupp.single 0 (r 0)
  have hcapply (k : d → ℤ) : c k = r k - if k=0 then r 0 else 0 := by
    simp only [c,Finsupp.sub_apply,Finsupp.single_apply,eq_comm]
  refine ⟨c,by simp [hcapply],?_,?_⟩
  · intro k
    by_cases hk : k=0
    · simp [hcapply,hk]
    · simp [hcapply,hk,hrk]
  · intro x
    have hep : multiTrigPolynomial c x = multiTrigPolynomial r x-r 0 := by
      have hec : c = r+(-1:ℂ) • Finsupp.single 0 (r 0) := by
        simp only [c,neg_one_smul,sub_eq_add_neg]
      rw [hec,multiTrigPolynomial_add,multiTrigPolynomial_smul (-1) (Finsupp.single 0 (r 0)),multiTrigPolynomial_single]
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
        UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,mul_one,neg_one_mul,sub_eq_add_neg]
    rw [hep,sub_sub_eq_add_sub]
    have he : h x+r 0-multiTrigPolynomial r x = (h x-multiTrigPolynomial r x)+r 0 := by ring
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith [hdist x])

end ThreeTorus
end
end

section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace ThreeTorus
/-- The coordinate convention used by the analytic packet calculations. -/
public def toTriple : Torus ≃ᵐ TripleTorus :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl UnitAddCircle)
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)))

lemma toTriple_apply (x : Torus) : toTriple x = (x 0,x 1,x 2) := rfl

lemma toTriple_symm_apply (x : TripleTorus) : toTriple.symm x = ![x.1,x.2.1,x.2.2] := by
  apply toTriple.injective
  simp only [MeasurableEquiv.apply_symm_apply,toTriple_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

lemma measurePreserving_toTriple : MeasurePreserving toTriple μ tripleVolume := by
  exact ((MeasurePreserving.id AddCircle.haarAddCircle).prod
    (measurePreserving_piFinTwo (fun _ : Fin 2 => AddCircle.haarAddCircle))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => AddCircle.haarAddCircle) 0)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace ENNReal
namespace ThreeTorus

/-- Removing a fiber mean is an orthogonal projection, with constant ONE.
This is the estimate preserving the source good-arc sqrt(beta) loss. -/
lemma integral_sq_sub_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x-∫ y, f y ∂μ‖^2 ∂μ) =
      (∫ x, ‖f x‖^2 ∂μ)-‖∫ y, f y ∂μ‖^2 := by
  have hi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hinner : (∫ x, inner ℝ (f x) (∫ y, f y ∂μ) ∂μ) = ‖∫ y, f y ∂μ‖^2 := by
    calc
      _ = ∫ x, inner ℝ (∫ y, f y ∂μ) (f x) ∂μ := integral_congr_ae
        (.of_forall fun x => real_inner_comm _ _)
      _ = inner ℝ (∫ y, f y ∂μ) (∫ y, f y ∂μ) := integral_inner hi _
      _ = _ := real_inner_self_eq_norm_sq _
  simp_rw [norm_sub_sq_real]
  have hn : Integrable (fun x => ‖f x‖^2) μ := hf.integrable_norm_pow (by norm_num)
  have hh : Integrable (fun x => 2*inner ℝ (f x) (∫ y, f y ∂μ)) μ :=
    (hi.inner_const (𝕜 := ℝ) (∫ y, f y ∂μ)).const_mul 2
  have ha := integral_add (hn.sub hh) (integrable_const (μ := μ) (‖∫ y, f y ∂μ‖^2))
  dsimp only [Pi.sub_apply] at ha
  rw [ha,integral_sub hn hh,integral_const,probReal_univ,one_smul,integral_const_mul,hinner]
  ring

lemma integral_sq_sub_mean_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x-∫ y, f y ∂μ‖^2 ∂μ) ≤ ∫ x, ‖f x‖^2 ∂μ := by
  rw [integral_sq_sub_mean hf]
  exact sub_le_self _ (sq_nonneg _)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

public abbrev TensorIndex := Fin 3 → ℤ

public def tensorCharacter (k : TensorIndex) (x : TripleTorus) : ℂ :=
  fourier (k 0) x.1 * fourier (k 1) x.2.1 * fourier (k 2) x.2.2

lemma mFourier_toTriple (k : TensorIndex) (x : TripleTorus) :
    UnitAddTorus.mFourier k (toTriple.symm x) = tensorCharacter k x := by
  change (∏ i, fourier (k i) (toTriple.symm x i)) = _
  simp only [Fin.prod_univ_three,toTriple_symm_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,tensorCharacter]
  rfl

public def tensorPolynomial (c : TensorIndex →₀ ℂ) (x : TripleTorus) : ℂ :=
  c.sum (fun k a => a*tensorCharacter k x)

lemma tensorPolynomial_eq (c : TensorIndex →₀ ℂ) : tensorPolynomial c = multiTrigPolynomial c ∘ toTriple.symm := by
  funext x
  simp only [tensorPolynomial,multiTrigPolynomial_apply,Function.comp_apply,Finsupp.sum,mFourier_toTriple]

lemma continuous_toTriple : Continuous toTriple := by
  change Continuous (fun x : Torus => (x 0,x 1,x 2))
  fun_prop

lemma continuous_toTriple_symm : Continuous toTriple.symm := by
  simp only [show (toTriple.symm : TripleTorus → Torus) = fun x => ![x.1,x.2.1,x.2.2] from funext toTriple_symm_apply]
  exact continuous_pi (fun i => by fin_cases i <;> fun_prop)

lemma tensorCharacter_continuous (k : TensorIndex) : Continuous (tensorCharacter k) := by
  unfold tensorCharacter
  fun_prop

lemma tensorPolynomial_continuous (c : TensorIndex →₀ ℂ) : Continuous (tensorPolynomial c) := by
  rw [tensorPolynomial_eq]
  exact (multiTrigPolynomial c).continuous.comp continuous_toTriple_symm

lemma exists_real_centered_tensor {h : TripleTorus → ℂ} (hh : Continuous h)
    (hr : ∀ x, conj (h x) = h x) (hc : ∫ x, h x ∂tripleVolume = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : TensorIndex →₀ ℂ, c 0=0 ∧ (∀ k, c (-k)=conj (c k)) ∧
      ∀ x, ‖h x-tensorPolynomial c x‖ < ε := by
  have hm : (volume : Measure (UnitAddTorus (Fin 3))) = μ := rfl
  have hcen : ∫ x : UnitAddTorus (Fin 3), h (toTriple x) = 0 := by
    rw [hm,measurePreserving_toTriple.integral_comp toTriple.measurableEmbedding,hc]
  obtain ⟨c,hc0,hcr,hcε⟩ := exists_real_centered_uniform_multiTrig
    (hh.comp continuous_toTriple) (fun x => hr (toTriple x)) hcen hε
  refine ⟨c,hc0,hcr,fun x => ?_⟩
  simpa only [tensorPolynomial_eq,comp_apply,toTriple.apply_symm_apply] using hcε (toTriple.symm x)

/-- Angular split, first slow split, and the final centered slow average. -/
public def tensorAngular (c : TensorIndex →₀ ℂ) : TensorIndex →₀ ℂ :=
  c.filter (fun k => k 0 ≠ 0)
public def tensorMiddle (c : TensorIndex →₀ ℂ) : TensorIndex →₀ ℂ :=
  c.filter (fun k => k 0 = 0 ∧ k 1 ≠ 0)
public def tensorLast (c : TensorIndex →₀ ℂ) : TensorIndex →₀ ℂ :=
  c.filter (fun k => k 0 = 0 ∧ k 1 = 0)

lemma tensor_split (c : TensorIndex →₀ ℂ) :
    tensorAngular c + tensorMiddle c + tensorLast c = c := by
  classical
  ext k
  simp only [tensorAngular,tensorMiddle,tensorLast,Finsupp.add_apply,Finsupp.filter_apply]
  by_cases h0 : k 0=0 <;> by_cases h1 : k 1=0 <;> simp [h0,h1]

lemma tensorLast_nonzero {c : TensorIndex →₀ ℂ} (hc : c 0=0) {k : TensorIndex}
    (hk : k ∈ (tensorLast c).support) : k 2 ≠ 0 := by
  classical
  have hh := Finsupp.mem_support_iff.1 hk
  simp only [tensorLast,Finsupp.filter_apply] at hh
  split_ifs at hh with h
  · intro hk2
    have he : k=0 := by ext i; fin_cases i <;> simp [h.1,h.2,hk2]
    exact hh (by simpa [he] using hc)
  · exact False.elim (hh rfl)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Build literal smooth passage input coefficients from compact smooth
cylinder cutoffs and smooth periodic two-torus coefficients. -/
public def cutoffPackets {ι : Type*} (m : ι → ℤ) (hm : ∀ i, m i ≠ 0)
    (C : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (hCc : ∀ i, Continuous (C i))
    (hCs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => C i (p.1,p.2)))
    (χ : ι → ℝ × UnitAddCircle → ℝ) (hχs : ∀ i, CylinderSmooth (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i))
    (o l u R : ℝ) (hχo : ∀ i, support (χ i) ⊆ Ioo o (o+1) ×ˢ univ)
    (hχI : ∀ i, support (χ i) ⊆ Ioc l u ×ˢ univ)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (V : ℝ → ℝ) (hVp : Periodic V 1)
    (hVs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVd : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x) : PassagePackets ι where
  m := m
  nonzero := hm
  A := fun i p => (cylinderTorusCutoff (χ i) p:ℂ)*C i p
  A₀ := fun i a x => (χ i (x,a):ℂ)*C i ((x:UnitAddCircle),a)
  o := o
  l := l
  u := u
  R := R
  lo := hlo
  uo := huo
  lu := hlu
  Rpos := hR
  lift_matches := fun i a x hx => by rw [cylinderTorusCutoff_eq (hχo i) hx]
  two := by
    intro i a
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        ((fun p : ℝ × UnitAddCircle => (χ i p:ℂ)*C i (p.1,p.2)) ∘ cylinderProjection) :=
      (Complex.ofRealCLM.contDiff.comp (hχs i)).mul (hCs i)
    exact ((cylinder_smooth_regular hs).1 a).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  continuous_lift := by
    intro i
    exact ((Complex.continuous_ofReal.comp (hχs i).continuous).mul
      ((hCc i).comp (QuotientAddGroup.continuous_mk.prodMap continuous_id))).comp continuous_swap
  continuous_deriv := by
    intro i
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        ((fun p : ℝ × UnitAddCircle => (χ i p:ℂ)*C i (p.1,p.2)) ∘ cylinderProjection) :=
      (Complex.ofRealCLM.contDiff.comp (hχs i)).mul (hCs i)
    exact (cylinder_smooth_regular hs).2.2.comp continuous_swap
  smooth_lift := fun i => (Complex.ofRealCLM.contDiff.comp (hχs i)).mul (hCs i)
  support_lift := by
    intro i a x hx
    exact (hχI i (show χ i (x,a) ≠ 0 from fun hz => hx (by simp [hz]))).1
  continuous_amplitude := fun i => (Complex.continuous_ofReal.comp
    (cylinderTorusCutoff_continuous (hχs i) (hχc i))).mul (hCc i)
  smooth_amplitude := fun i => (Complex.ofRealCLM.contDiff.comp
    (cylinderTorusCutoff_smooth (hχs i) (hχc i))).mul (hCs i)
  V := V
  periodic := hVp
  smooth_speed := hVs
  positive_deriv := hVd

end ThreeTorus
end
end

section

/-! The two different neutral separations in source05: the first separates
cylinder supports, the second separates final angular indices. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

namespace NeutralStep
variable {ι : Type*} {F : PassagePackets ι} (s : NeutralStep F)

lemma core_eq (i : PassageOutputIndex s.S) : s.final.core i =
    tsupport (passageOutputCore s.S s.cut.ψ s.χ F.m (s.geometry.H s.n) F.A s.n i) := by
  unfold PassagePackets.core
  rw [s.lift]
  congr 1
  funext x
  simp only [retainedRealAmplitude,passageOutputCore,fourier_eval_zero,mul_one]

lemma cores_disjoint
    (hd : Pairwise (fun i j => Disjoint (tsupport (s.χ i).uncurry) (tsupport (s.χ j).uncurry)))
    (i j : PassageOutputIndex s.S) (hne : i ≠ j) (he : s.final.m i = s.final.m j) :
    Disjoint (s.final.core i) (s.final.core j) := by
  rw [s.core_eq,s.core_eq]
  rw [s.mode,s.mode] at he
  exact passageOutputCore_disjoint hd i j hne he

/-- Reflection-compatible scalar cutoffs on the actual first output. Their
supports are disjoint on the frequency line, not merely on the cylinder. -/
theorem second_cutoffs [Fintype ι]
    (hd : Pairwise (fun i j => Disjoint (tsupport (s.χ i).uncurry) (tsupport (s.χ j).uncurry)))
    {τ : PassageOutputIndex s.S → PassageOutputIndex s.S}
    (hτ : Involutive τ) (hr : s.final.Reflection τ) :
    ∃ c : ℕ, 0 < c ∧ (∀ x : ℝ, (c:ℝ)+s.final.V x ≠ 0) ∧
      ∃ ξ : PassageOutputIndex s.S → ℝ → ℝ,
        (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ i) ∧ HasCompactSupport (ξ i) ∧
          ξ i 0 = 0 ∧ (∀ x, 0 ≤ ξ i x ∧ ξ i x ≤ 1) ∧
          ∀ (C : Set ℝ) a x, stationaryWeight C
            (fun t => (s.final.m i:ℝ)*((c:ℝ)+s.final.V t)) (s.final.A₀ i a) x ≠ 0 → ξ i x = 1) ∧
        Pairwise (fun i j => Disjoint (tsupport (ξ i)) (tsupport (ξ j))) ∧
        ∀ i x, ξ (τ i) x = ξ i (-x) := by
  classical
  have hφi : InjOn (fun x : ℝ => s.final.periodic.lift (x:UnitAddCircle))
      (Ioo s.δ (1-s.δ)) := by
    change InjOn s.final.V (Ioo s.δ (1-s.δ))
    apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) s.final.smooth_speed.continuous.continuousOn
    intro x hx
    exact s.good.2.2.2 x (interior_subset hx)
  obtain ⟨c,hc,h0,ξ,_T,hξ,hξd,_hT0,_hTd,_hTexact⟩ := second_separation_of_actual_output
    s.S s.cut.ψ s.χ F.m (s.geometry.H s.n) F.A s.n s.nonzero s.cut.ψ_compact
      (Ioo s.δ (1-s.δ)) s.cut.ψ_support hd s.final.periodic.lift s.final.speed_continuous hφi
  let η : PassageOutputIndex s.S → ℝ → ℝ := fun i x => ξ i x*ξ (τ i) (-x)
  have hsub i : tsupport (η i) ⊆ tsupport (ξ i) := tsupport_mul_subset_left
  have hξone i {x : ℝ} (hx : x ∈ (fun t => (s.final.m i:ℝ)*((c:ℝ)+s.final.V t)) ''
      s.final.core i) : ξ i x = 1 := by
    have hh := (hξ i).2.2.2.2 x
    rw [s.core_eq,s.mode] at hx
    exact (hh hx).self_of_nhds
  refine ⟨c,hc,h0,η,fun i => ⟨(hξ i).1.mul ((hξ (τ i)).1.comp contDiff_neg),
    (hξ i).2.1.mul_right,?_,?_,?_⟩,?_,?_⟩
  · simp only [η,(hξ i).2.2.1,zero_mul]
  · intro x
    exact ⟨mul_nonneg ((hξ i).2.2.2.1 x).1 ((hξ (τ i)).2.2.2.1 (-x)).1,
      (mul_le_mul ((hξ i).2.2.2.1 x).2 ((hξ (τ i)).2.2.2.1 (-x)).2
        ((hξ (τ i)).2.2.2.1 (-x)).1 zero_le_one).trans (by norm_num)⟩
  · intro C a x hx
    have hm := stationaryWeight_support_subset (s.final.support_subset_core s.spare i a) hx
    have hrm : -x ∈ (fun t => (s.final.m (τ i):ℝ)*((c:ℝ)+s.final.V t)) '' s.final.core (τ i) := by
      rcases hm with ⟨t,ht,he⟩
      refine ⟨t,(hr.core i).symm ▸ ht,?_⟩
      simp only [hr.index,Int.cast_neg,neg_mul,he]
    simp only [η,hξone i hm,hξone (τ i) hrm,mul_one]
  · intro i j hij
    exact (hξd hij).mono (hsub i) (hsub j)
  · intro i x
    simp only [η,hτ i,neg_neg,mul_comm]

end NeutralStep

end ThreeTorus
end
end

section

/-! The two neutral passages of source05, on the same literal packet family.
The first separates cylinder supports and the second makes angular modes
injective. Physical and density estimates retain each original root label. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma scalar_cylinder_compact {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun p : ℝ × UnitAddCircle => f p.1) := by
  apply (hf.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) 
  apply closure_minimal _ (hf.isClosed.prod isClosed_univ)
  intro p hp
  exact ⟨subset_tsupport f hp,mem_univ _⟩

/-- Neither intermediate modes nor intermediate coefficients are replaced by
an independent spectral model. All estimates concern the two actual charts. -/
theorem exists_two_neutral_separations {ι : Type} [Fintype ι]
    (F : PassagePackets ι)
    (hd : ∀ i j, i ≠ j → F.m i = F.m j → Disjoint (F.cylinderCore i) (F.cylinderCore j))
    (τ : ι → ι) (hτ : Involutive τ) (hr : F.Reflection τ)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ s : NeutralStep F, ∃ t : NeutralStep s.final,
      Injective t.final.m ∧ t.δ < κ ∧
      (∃ τT : PassageOutputIndex t.S → PassageOutputIndex t.S,
        Involutive τT ∧ t.final.Reflection τT ∧ ∀ i, (τT i).1.1 = τ i.1.1) ∧
      Q.Close ζ frame F.V (t.nextFrame (s.nextFrame frame)) t.final.V ∧
      ∀ i, physicalError (packet (F.m i) (F.A i))
        (pairOutputVector t.final i ∘ s.chart.trans t.chart) < ε ∧
        (∫ z, |pairOutputDensity t.final i z-F.marginalDensity i z| ∂phaseHaar) < ε := by
  classical
  obtain ⟨c,hc,h0,χ,hχ,hχd,hχr⟩ := first_separation_cutoffs F hd τ hτ hr
  obtain ⟨s,hsχ,_hsc,_hsδ,hjet1,hs⟩ := exists_controlled_neutral F hc h0 χ
    (fun i => (hχ i).1) (fun i => (hχ i).2.1) (fun i => (hχ i).2.2.1)
    (fun i => (hχ i).2.2.2.1) (fun i => (hχ i).2.2.2.2) Q frame
    (show 0 < ε/8 by positivity) hκ (show 0 < ζ/2 by positivity)
  have hsd : Pairwise (fun i j => Disjoint (tsupport (s.χ i).uncurry) (tsupport (s.χ j).uncurry)) := by
    simpa only [hsχ] using hχd
  obtain ⟨τS,hτSroot,hτS,hrS⟩ := s.reflection hr hτ (by simpa only [hsχ] using hχr)
  obtain ⟨d,hdpos,hd0,ξ,hξ,hξd,hξr⟩ := s.second_cutoffs hsd hτS hrS
  obtain ⟨e,he,hecard⟩ := transmission_sum_budget s.S (show 0 < ε/8 by positivity)
  obtain ⟨t,htχ,_htc,htδ,hjet2,ht⟩ := exists_controlled_neutral s.final hdpos hd0
    (fun i x _ => ξ i x)
    (fun i => (hξ i).1.comp contDiff_fst)
    (fun i => scalar_cylinder_compact (hξ i).2.1)
    (fun i _ => (hξ i).2.2.1) (fun i x _ => (hξ i).2.2.2.1 x)
    (fun i => (hξ i).2.2.2.2) Q (s.nextFrame frame) he hκ (show 0 < ζ/2 by positivity)
  have hTd : Pairwise (fun i j => Disjoint (t.S i) (t.S j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨a,ha⟩ := (t.indices i k).mp hki
    obtain ⟨b,hb⟩ := (t.indices j k).mp hkj
    rw [htχ] at ha hb
    exact Set.disjoint_left.mp (hξd hij) (subset_tsupport _ ha) (subset_tsupport _ hb)
  have hTi : Injective t.final.m := by
    intro i j hij
    apply output_index_injective hTd
    simpa only [t.mode] using hij
  obtain ⟨τT,hτTroot,hτT,hrT⟩ := t.reflection hrS hτS (by
    intro i x a
    simpa only [htχ] using hξr i x)
  refine ⟨s,t,hTi,htδ,⟨τT,hτT,hrT,fun i => ?_⟩,?_,fun i => ?_⟩
  · rw [hτTroot,hτSroot]
  · exact (hjet1.trans hjet2).mono (by linarith)
  · have hphys : physicalError (outputVector s.final i)
        (pairOutputVector t.final i ∘ t.chart) < ε/8 :=
      transmission_pair_physical s.final t.final (t.geometry.Hcontinuous t.n) i
        (fun j => (ht j).1) (hecard i).2
    have hden : (∫ z, |pairOutputDensity t.final i z-outputDensity s.final i z| ∂phaseHaar) < ε/8 := by
      apply transmission_pair_density t.final s.final.density s.final.density_continuous i
        (fun j => ?_) (hecard i).1
      simpa only [s.final.marginalDensity_eq s.spare] using (ht j).2
    constructor
    · have hb := physicalError_triangle (continuous_packet (m := F.m i) (F.continuous_amplitude i))
        ((continuous_outputVector s.final i).comp (continuous_passageChart (s.geometry.Hcontinuous s.n)))
        ((continuous_pairOutputVector t.final i).comp
          ((continuous_passageChart (t.geometry.Hcontinuous t.n)).comp
            (continuous_passageChart (s.geometry.Hcontinuous s.n))))
      change physicalError (packet (F.m i) (F.A i)) (pairOutputVector t.final i ∘ s.chart.trans t.chart) ≤
        2*physicalError (packet (F.m i) (F.A i)) (outputVector s.final i ∘ s.chart) +
        2*physicalError ((outputVector s.final i) ∘ s.chart)
          ((pairOutputVector t.final i ∘ t.chart) ∘ s.chart) at hb
      have hchart := physicalError_chart (s.geometry.Hcontinuous s.n).measurable
        (outputVector s.final i) (pairOutputVector t.final i ∘ t.chart)
      change physicalError (outputVector s.final i ∘ s.chart)
        ((pairOutputVector t.final i ∘ t.chart) ∘ s.chart) = _ at hchart
      rw [hchart] at hb
      have hsphys : physicalError (packet (F.m i) (F.A i)) (outputVector s.final i ∘ s.chart) < ε/8 := (hs i).1
      linarith
    · have hb := integral_abs_sub_triangle
        (continuous_circle_integrable (continuous_pairOutputDensity t.final i))
        (continuous_circle_integrable (continuous_outputDensity s.final i))
        (F.marginalDensity_integrable i)
      linarith [(hs i).2]

end ThreeTorus
end
end

end OAI
end


namespace OAI.ThreeTorus
public def _milestoneProp_4 : Prop := ∀ (F : OAI.ThreeTorus.RealPacketFamily), Function.Involutive F.neg
end OAI.ThreeTorus

namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.ThreeTorus._milestoneProp_4

def H2 : Prop := OAI.ThreeTorus._milestoneProp_4 → OAI.ThreeTorus._banachTarget

theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1_H2_R1
