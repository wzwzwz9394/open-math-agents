import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The upper rectangle for the pole-free completed zeta function. -/

-- Credit: @bigdegenenergy
-- Rectangle integral lemmas adapted from riemannZeta.distinct_prop_lt.R2.H1.
-- Those lemmas come from Zeta23, Copyright 2026 Anthropic, PBC, Apache 2.0.
-- Real-axis nonvanishing adapted from oeis-a336276.

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

section
open _root_.Complex _root_.Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}


def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
end

section
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.Complex.inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := Real.arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := Real.arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := Real.arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := Real.arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, Real.arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
end

section
open _root_.Complex _root_.Set Topology Filter Asymptotics Real

noncomputable section

namespace Zeta23
namespace Analytic

theorem residueTheorem_finset {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hS : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (fHolo : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (near : ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at fHolo
    rw [Finset.sum_empty]
    show (1 / (2 * π * I)) • RectangleIntegral f z w = 0
    rw [fHolo.vanishesOnRectangle subset_rfl, smul_zero]
  | @insert p S hpS ih =>
    have hp : Rectangle z w ∈ 𝓝 p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Rectangle z w ∈ 𝓝 q := fun q hq => hS q (Finset.mem_insert_of_mem hq)

    set P : ℂ → ℂ := fun s => A p / (s - p) with hP
    set f₁ : ℂ → ℂ := f - P with hf₁
    set f₂ : ℂ → ℂ := Function.update f₁ p (limUnder (𝓝[≠] p) f₁) with hf₂
    have hPdiff : ∀ s, s ≠ p → DifferentiableAt ℂ P s := by
      intro s hs
      have : s - p ≠ 0 := sub_ne_zero.mpr hs
      simp only [hP]
      fun_prop (disch := assumption)
    have hf₁holo : HolomorphicOn f₁ (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) := by
      refine fHolo.sub ?_
      intro s hs
      apply (hPdiff s ?_).differentiableWithinAt
      intro h
      apply hs.2
      simp [h]
    have hSclosed : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
    have hRS : Rectangle z w \ (S : Set ℂ) ∈ 𝓝 p := by
      apply Filter.inter_mem hp
      exact hSclosed.isOpen_compl.mem_nhds (by simpa using hpS)
    obtain ⟨U, hU, hbdd⟩ := IsBigO_to_BddAbove (near p (Finset.mem_insert_self p S))
    have hV : U ∩ (Rectangle z w \ (S : Set ℂ)) ∈ 𝓝 p := Filter.inter_mem hU hRS
    have hf₁V : DifferentiableOn ℂ f₁ ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p}) := by
      apply hf₁holo.mono
      rintro s ⟨⟨_, hsR, hsS⟩, hsp⟩
      refine ⟨hsR, ?_⟩
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or]
      exact ⟨by simpa using hsp, by simpa using hsS⟩
    have hbddV : BddAbove (norm ∘ f₁ '' ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p})) :=
      hbdd.mono (image_mono (Set.sdiff_subset_sdiff_left inter_subset_left))
    have hf₂V : DifferentiableOn ℂ f₂ (U ∩ (Rectangle z w \ (S : Set ℂ))) :=
      differentiableOn_update_limUnder_of_bddAbove hV hf₁V hbddV
    have hf₂eq : ∀ s, s ≠ p → f₂ s = f₁ s := fun s hs => Function.update_of_ne hs _ _

    have hf₂holo : HolomorphicOn f₂ (Rectangle z w \ (S : Set ℂ)) := by
      intro s hs
      by_cases hsp : s = p
      · rw [hsp]
        exact (hf₂V.differentiableAt hV).differentiableWithinAt
      · have h1 : DifferentiableWithinAt ℂ f₁
            (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) s :=
          hf₁holo s ⟨hs.1, by
            simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or]
            exact ⟨hsp, by simpa using hs.2⟩⟩
        have hset : (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ))
            = (Rectangle z w \ (S : Set ℂ)) ∩ {p}ᶜ := by
          ext x
          simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, Finset.mem_coe, not_or,
            mem_inter_iff, mem_compl_iff, mem_singleton_iff]
          tauto
        rw [hset] at h1
        have hpc : {p}ᶜ ∈ 𝓝[Rectangle z w \ (S : Set ℂ)] s :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hsp)
        rw [differentiableWithinAt_inter' hpc] at h1
        refine h1.congr_of_eventuallyEq ?_ (hf₂eq s hsp)
        filter_upwards [hpc] with x hx
        exact hf₂eq x hx

    have near₂ : ∀ q ∈ S, (f₂ - fun s => A q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
      intro q hq
      have hqp : q ≠ p := fun h => hpS (h ▸ hq)
      have hev : ((f - fun s => A q / (s - q)) - P)
          =ᶠ[𝓝[≠] q] (f₂ - fun s => A q / (s - q)) := by
        have : {p}ᶜ ∈ 𝓝[≠] q :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hqp)
        filter_upwards [this] with s hs
        simp only [Pi.sub_apply, hf₂eq s hs, hf₁]
        ring
      have hPO : P =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
        have hc : ContinuousAt P q := (hPdiff q hqp).continuousAt
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      exact ((near q (Finset.mem_insert_of_mem hq)).sub hPO).congr' hev EventuallyEq.rfl
    have ih' := ih hS' hf₂holo near₂

    have hborder : EqOn f (f₂ + P) (RectangleBorder z w) := by
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      simp only [Pi.add_apply, hf₂eq s hsp, hf₁, Pi.sub_apply, sub_add_cancel]
    have hbS : ∀ s ∈ RectangleBorder z w, s ∈ Rectangle z w \ (S : Set ℂ) := fun s hs =>
      ⟨rectangleBorder_subset_rectangle z w hs,
        fun hsS => not_mem_rectangleBorder_of_rectangle_mem_nhds (hS' s hsS) hs⟩
    have hi₂ : RectangleBorderIntegrable f₂ z w :=
      ContinuousOn.rectangleBorder_integrable (hf₂holo.continuousOn.mono hbS)
    have hiP : RectangleBorderIntegrable P z w := by
      apply ContinuousOn.rectangleBorder_integrable
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      exact (hPdiff s hsp).continuousAt.continuousWithinAt
    rw [RectangleIntegral'_congr hborder, Finset.sum_insert hpS]
    show (1 / (2 * π * I)) • RectangleIntegral (f₂ + P) z w = _
    rw [RectangleBorderIntegrable.add hi₂ hiP, smul_add]
    show RectangleIntegral' f₂ z w + RectangleIntegral' P z w = _
    rw [ih', ResidueTheoremInRectangle hre him hp, add_comm]

theorem rectangleIntegral'_mul_logDeriv_of_poles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z P : Finset ℂ) (hZP : Disjoint Z P)
    (hPint : ∀ p ∈ P, Rectangle z w ∈ 𝓝 p)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w \ (P : Set ℂ)))
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hZ : ∀ s ∈ Rectangle z w \ (P : Set ℂ), f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (m : ℂ → ℕ)
    (hpole : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s - p) ^ m p * f s) (𝓝[≠] p) (𝓝 c)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ - ∑ p ∈ P, (m p : ℂ) * g p := by
  classical
  have hZnotP : ∀ ρ ∈ Z, ρ ∉ P := fun ρ hρ hρP => Finset.disjoint_left.mp hZP hρ hρP
  have hZmem : ∀ ρ ∈ Z, ρ ∈ Rectangle z w \ (P : Set ℂ) := fun ρ hρ =>
    ⟨hZsub hρ, by simpa using hZnotP ρ hρ⟩

  have hZint : ∀ ρ ∈ Z, Rectangle z w ∈ 𝓝 ρ := by
    intro ρ hρ
    have hρR : ρ ∈ Rectangle z w := hZsub hρ
    have hρB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h ((hZ ρ (hZmem ρ hρ)).mpr hρ)
    obtain ⟨h1, h2⟩ := hρR
    have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
    have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
    simp only [RectangleBorder, _root_.Set.mem_union, mem_reProdIm, _root_.Set.mem_singleton_iff, not_or] at hρB
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hρB
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    refine ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm, h2⟩),
      lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h, h2⟩)⟩,
      ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1, h.symm⟩),
      lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1, h⟩)⟩⟩

  let A : ℂ → ℂ := fun q => if q ∈ P then -((m q : ℂ) * g q) else (analyticOrderNatAt f q : ℂ) * g q
  have hint : ∀ q ∈ Z ∪ P, Rectangle z w ∈ 𝓝 q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    exacts [hZint q hq, hPint q hq]
  have key := residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him (Z ∪ P) A hint
    ?holo ?near
  · rw [key, Finset.sum_union hZP]
    have hZsum : ∑ q ∈ Z, A q = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ :=
      Finset.sum_congr rfl (fun q hq => by simp [A, hZnotP q hq])
    have hPsum : ∑ q ∈ P, A q = -∑ p ∈ P, (m p : ℂ) * g p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun q hq => by simp [A, hq])
    rw [hZsum, hPsum, sub_eq_add_neg]
  case holo =>
    intro s hs
    have hsP : s ∉ P := fun h => hs.2 (by simp [h])
    have hsZ : s ∉ Z := fun h => hs.2 (by simp [h])
    have hsRP : s ∈ Rectangle z w \ (P : Set ℂ) := ⟨hs.1, by simpa using hsP⟩
    have hfs : f s ≠ 0 := fun h => hsZ ((hZ s hsRP).mp h)
    have hfa := hf s hsRP
    have hga := hg s hs.1
    apply DifferentiableAt.differentiableWithinAt
    show DifferentiableAt ℂ (fun s => g s * (deriv f s / f s)) s
    exact hga.differentiableAt.mul (hfa.deriv.differentiableAt.div hfa.differentiableAt hfs)
  case near =>
    intro q hq
    rcases Finset.mem_union.mp hq with hρ | hp
    ·
      have hρRP := hZmem q hρ
      have hga := hg q (hZsub hρ)
      have hA : A q = (analyticOrderNatAt f q : ℂ) * g q := by simp [A, hZnotP q hρ]
      by_cases htop : analyticOrderAt f q = ⊤
      ·
        have h0 : ∀ᶠ s in 𝓝 q, f s = 0 := analyticOrderAt_eq_top.mp htop
        have hO : (fun _ : ℂ => (0 : ℂ)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := isBigO_zero _ _
        refine hO.congr' ?_ EventuallyEq.rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h0.eventually_nhds)] with s hs
        have hs' : f =ᶠ[𝓝 s] fun _ => (0 : ℂ) := hs
        have hds : deriv f s = 0 := by
          rw [hs'.deriv_eq]; simp
        simp [hA, logDeriv_apply, hds, analyticOrderNatAt, htop]
      obtain ⟨h, hh, hh0, hfh⟩ := (hf q hρRP).analyticOrderAt_ne_top.mp htop
      have hh_ne : ∀ᶠ s in 𝓝 q, h s ≠ 0 := hh.continuousAt.eventually_ne hh0
      have h2 : ∀ᶠ s in 𝓝 q, f =ᶠ[𝓝 s] (fun s => (s - q) ^ analyticOrderNatAt f q • h s) :=
        hfh.eventually_nhds
      have h3 : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ h s := hh.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q)) + g s * logDeriv h s
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2,
          mem_nhdsWithin_of_mem_nhds hh_ne, mem_nhdsWithin_of_mem_nhds h3]
          with s hs hfs hhs hhas
        have hsq : s - q ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
        have hld : logDeriv f s = (analyticOrderNatAt f q : ℂ) / (s - q) + logDeriv h s := by
          have e1 : logDeriv f s
              = logDeriv (fun s => (s - q) ^ analyticOrderNatAt f q * h s) s := by
            simp only [logDeriv_apply, hfs.deriv_eq, hfs.self_of_nhds, smul_eq_mul]
          rw [e1, logDeriv_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
            (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) s
              = (analyticOrderNatAt f q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q)
                = (fun x : ℂ => x ^ analyticOrderNatAt f q) ∘ (fun s => s - q) from rfl,
              logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        simp only [Pi.sub_apply, hld, hA]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv h q)) := by
        have : ContinuousAt (fun s => g s * logDeriv h s) q := by
          show ContinuousAt (fun s => g s * (deriv h s / h s)) q
          exact hga.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q))
          + g s * logDeriv h s) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        ((hslope.const_mul (analyticOrderNatAt f q : ℂ)).add hcont).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl
    ·
      obtain ⟨c, hc, hT⟩ := hpole q hp
      have hqR : q ∈ Rectangle z w := mem_of_mem_nhds (hPint q hp)
      have hga := hg q hqR
      have hA : A q = -((m q : ℂ) * g q) := by simp [A, hp]

      set F : ℂ → ℂ := fun s => (s - q) ^ m q * f s with hF
      set G : ℂ → ℂ := Function.update F q c with hG
      have hGq : G q = c := Function.update_self _ _ _
      have hGF : ∀ s, s ≠ q → G s = F s := fun s hs => Function.update_of_ne hs _ _
      have hPc : ((P : Set ℂ) \ {q})ᶜ ∈ 𝓝 q :=
        (P.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      have hnear : ∀ᶠ s in 𝓝[≠] q, s ≠ q ∧ s ∈ Rectangle z w \ (P : Set ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hPint q hp),
          mem_nhdsWithin_of_mem_nhds hPc, self_mem_nhdsWithin] with s h1 h2 h3
        have h3' : s ≠ q := by simpa using h3
        exact ⟨h3', h1, fun hsP => h2 ⟨hsP, by simpa using h3'⟩⟩
      have hGdiff : ∀ᶠ s in 𝓝[≠] q, DifferentiableAt ℂ G s := by
        filter_upwards [hnear] with s ⟨hsq, hsRP⟩
        have hFs : DifferentiableAt ℂ F s :=
          ((differentiableAt_id.sub_const q).pow _).mul (hf s hsRP).differentiableAt
        refine hFs.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
        exact hGF x hx
      have hGcont : ContinuousAt G q := by
        rw [hG, continuousAt_update_same]
        exact hT
      have hGan : AnalyticAt ℂ G q :=
        analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGdiff hGcont
      have hG0 : G q ≠ 0 := by rwa [hGq]
      have hFne : ∀ᶠ s in 𝓝[≠] q, F s ≠ 0 := hT.eventually_ne hc
      have hGan' : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ G s := hGan.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q))
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [hnear, hFne, mem_nhdsWithin_of_mem_nhds hGan'] with s ⟨hsq, hsRP⟩ hFs hGs
        have hsq' : s - q ≠ 0 := sub_ne_zero.mpr hsq
        have hfs : f s ≠ 0 := fun h => hFs (by simp [hF, h])
        have hfd : DifferentiableAt ℂ f s := (hf s hsRP).differentiableAt
        have hldF : logDeriv F s = (m q : ℂ) / (s - q) + logDeriv f s := by
          rw [hF, logDeriv_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ hsq') hfs (by fun_prop) hfd]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ m q) s = (m q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ m q) = (fun x : ℂ => x ^ m q) ∘ (fun s => s - q)
                from rfl, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        have hGFs : G =ᶠ[𝓝 s] F := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
          exact hGF x hx
        have hldG : logDeriv G s = logDeriv F s := by
          simp only [logDeriv_apply, hGFs.deriv_eq, hGFs.self_of_nhds]
        simp only [Pi.sub_apply, hA, hldG, hldF]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv G s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv G q)) := by
        have : ContinuousAt (fun s => g s * logDeriv G s) q := by
          show ContinuousAt (fun s => g s * (deriv G s / G s)) q
          exact hga.continuousAt.mul (hGan.deriv.continuousAt.div hGan.continuousAt hG0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q)))
          =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        (hcont.sub (hslope.const_mul (m q : ℂ))).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl

theorem rectangleIntegral'_mul_logDeriv {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  have h := rectangleIntegral'_mul_logDeriv_of_poles hre him Z ∅ (Finset.disjoint_empty_right _)
    (by simp) (by simpa using hf) hg hborder (by simpa using hZ) hZsub (fun _ => 0) (by simp)
  simpa using h

end Analytic
end Zeta23

end
end

open _root_.Complex MeasureTheory Filter Topology Finset

private noncomputable def etaTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s)

private noncomputable def etaFun (s : ℂ) : ℂ :=
  ∑' n : ℕ, etaTerm n s

private lemma hasDerivAt_ofReal_cpow_neg {s : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)) t := by
  have heq : (fun x : ℝ => (x : ℂ) ^ (-s)) =ᶠ[𝓝 t]
      fun x : ℝ => Complex.exp ((-s) * (Real.log x : ℂ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le, mul_comm]
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (t⁻¹ : ℂ) t := by
    have h1 := (Real.hasDerivAt_log ht.ne').ofReal_comp
    exact h1.congr_deriv (by simp)
  have hmul : HasDerivAt (fun x : ℝ => (-s) * (Real.log x : ℂ)) ((-s) * (t⁻¹ : ℂ)) t :=
    hlog.const_mul (-s)
  have hexp := hmul.cexp
  have hval : Complex.exp ((-s) * (Real.log t : ℂ)) = (t : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.ofReal_log ht.le, mul_comm]
  rw [hval] at hexp
  exact (hexp.congr_of_eventuallyEq heq).congr_deriv (by ring)

private lemma norm_etaTerm_le {δ R : ℝ} (hδ : 0 < δ) {s : ℂ} (hs_re : δ < s.re)
    (hs_norm : ‖s‖ < R) (n : ℕ) :
    ‖etaTerm n s‖ ≤ R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹ := by
  have hR : 0 ≤ R := (norm_nonneg s).trans hs_norm.le
  set a : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * n + 2 : ℕ) : ℝ)
  have ha_pos : (0 : ℝ) < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast (show 2 * n + 1 ≤ 2 * n + 2 by omega)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    push_cast
    ring
  have hbound : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)) (Set.Icc a b) t ∧
      ‖(-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)‖ ≤ R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    refine ⟨(hasDerivAt_ofReal_cpow_neg ht_pos).hasDerivWithinAt, ?_⟩
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
      Complex.neg_re, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hpow : t ^ (-s.re) * t⁻¹ = (t ^ (s.re + 1))⁻¹ := by
      rw [← Real.rpow_neg ht_pos.le, show -(s.re + 1) = -s.re + -1 by ring,
        Real.rpow_add ht_pos, Real.rpow_neg_one]
    rw [mul_assoc, hpow]
    have ht1 : (n + 1 : ℝ) ≤ t := by
      have h1 : (n + 1 : ℝ) ≤ a := by
        dsimp only [a]
        push_cast
        linarith
      exact h1.trans ht.1
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : (n + 1 : ℝ) ^ (δ + 1) ≤ (n + 1 : ℝ) ^ (s.re + 1) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hle2 : (n + 1 : ℝ) ^ (s.re + 1) ≤ t ^ (s.re + 1) :=
      Real.rpow_le_rpow (by positivity) ht1 (by linarith)
    have hinv : (t ^ (s.re + 1))⁻¹ ≤ ((n + 1 : ℝ) ^ (δ + 1))⁻¹ :=
      inv_anti₀ (by positivity) (hle1.trans hle2)
    exact mul_le_mul hs_norm.le hinv (by positivity) hR
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => (x : ℂ) ^ (-s)) (s := Set.Icc a b)
    (fun t ht => (hbound t ht).1) (fun t ht => (hbound t ht).2) (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (by linarith), hba, mul_one, norm_sub_rev] at hmvt
  simpa only [etaTerm, a, b, Complex.ofReal_natCast] using hmvt

private lemma differentiableOn_etaTerm (n : ℕ) (U : Set ℂ) :
    DifferentiableOn ℂ (etaTerm n) U := by
  have h1 : Differentiable ℂ (fun s : ℂ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log ((2 * n + 1 : ℕ) : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    rw [heq]
    exact (differentiable_id.neg.const_mul _).cexp
  have h2 : Differentiable ℂ (fun s : ℂ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log ((2 * n + 2 : ℕ) : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    rw [heq]
    exact (differentiable_id.neg.const_mul _).cexp
  exact (h1.sub h2).differentiableOn

private lemma differentiableOn_etaFun : DifferentiableOn ℂ etaFun {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hδ : 0 < s₀.re / 2 := by linarith
  set δ : ℝ := s₀.re / 2
  set R : ℝ := ‖s₀‖ + 1
  let V : Set ℂ := {s : ℂ | δ < s.re} ∩ Metric.ball 0 R
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ V := by
    refine ⟨by change δ < s₀.re; dsimp only [δ]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith
  have hu : Summable (fun n : ℕ => R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (δ + 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (δ + 1))⁻¹) :=
      (hbase.comp_injective Nat.succ_injective).congr fun n => by
        simp [Nat.succ_eq_add_one]
    exact hshift.mul_left R
  have hdiffV : DifferentiableOn ℂ etaFun V :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun n => differentiableOn_etaTerm n V) hV_open
      fun n w hw => norm_etaTerm_le hδ hw.1 (by simpa [Metric.mem_ball, dist_zero_right] using hw.2) n
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma etaFun_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaFun s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hsum_all : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 : Summable (fun k : ℕ => 1 / ((k : ℂ) ^ s)) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    have h2 : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℂ) ^ s)) :=
      h1.comp_injective Nat.succ_injective
    refine h2.congr fun k => ?_
    rw [one_div, Complex.cpow_neg]
  have hsum_odd : Summable (fun n : ℕ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
    simpa only [Function.comp_def] using hsum_all.comp_injective hinj
  have hsum_even : Summable (fun n : ℕ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
    simpa only [Function.comp_def] using hsum_all.comp_injective hinj
  have hzeta : riemannZeta s = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun k => ?_
    rw [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one]
  have hsum_even' : Summable (fun n : ℕ => (((2 * n + 1) + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_even.congr fun n => by
      have : 2 * n + 2 = 2 * n + 1 + 1 := by omega
      rw [this]
  have hsplit : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) =
      (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) + (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    exact (tsum_even_add_odd (f := fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) hsum_odd hsum_even').symm
  have heven : ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hzeta, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hmul : (2 * n + 2 : ℕ) = 2 * (n + 1) := by omega
    rw [hmul, Nat.cast_mul, ← Complex.ofReal_natCast 2, ← Complex.ofReal_natCast (n + 1),
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg (n + 1)),
      Complex.ofReal_natCast, Complex.ofReal_natCast, Nat.cast_ofNat]
  have heta : etaFun s =
      (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) - (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add 1 (-s) (by norm_num), Complex.cpow_one]
  rw [heta, h2pow]
  have hsub : (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) =
      riemannZeta s - (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hzeta, hsplit]
    ring
  rw [hsub, heven]
  ring

private noncomputable def etaCont : ℂ → ℂ :=
  Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)

private lemma differentiableOn_etaCont : DifferentiableOn ℂ etaCont {s : ℂ | 0 < s.re} := by
  intro s hs
  rcases ne_or_eq s 1 with hs1 | rfl
  · have hdiff1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s := by
      have heq : (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
          fun z : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (1 - z)) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      rw [heq]
      exact (differentiableAt_const 1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
    have hdiff : DifferentiableAt ℂ etaCont s :=
      (hdiff1.mul (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hs1] with z hz using Function.update_of_ne hz ..)
    exact hdiff.differentiableWithinAt
  · have hdiff_punct : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ etaCont z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hdiff1 : DifferentiableAt ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) z := by
        have heq : (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) =
            fun w : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (1 - w)) := by
          funext w
          rw [Complex.cpow_def_of_ne_zero (by norm_num)]
        rw [heq]
        exact (differentiableAt_const 1).sub
          (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
      exact (hdiff1.mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..)
    have hcont : ContinuousAt etaCont 1 := by
      rw [etaCont, continuousAt_update_same]
      have hg_deriv : HasDerivAt (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) (Real.log 2 : ℂ) 1 := by
        have heq : (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
            fun z : ℂ => 1 - Complex.exp ((Real.log 2 : ℂ) * (1 - z)) := by
          funext z
          rw [Complex.cpow_def_of_ne_zero (by norm_num),
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
        rw [heq]
        have h1 : HasDerivAt (fun z : ℂ => (Real.log 2 : ℂ) * (1 - z)) (-(Real.log 2 : ℂ)) 1 := by
          have hd := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id 1)).const_mul
            (Real.log 2 : ℂ)
          exact hd.congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((Real.log 2 : ℂ) * (1 - z)))
            (-(Real.log 2 : ℂ)) 1 := by
          have hd := h1.cexp
          exact hd.congr_deriv (by simp)
        exact ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub h2).congr_deriv (by ring)
      have hslope : Tendsto (fun z : ℂ => (z - 1)⁻¹ * (1 - (2 : ℂ) ^ (1 - z)))
          (𝓝[≠] 1) (𝓝 (Real.log 2 : ℂ)) := by
        have hs' := hasDerivAt_iff_tendsto_slope.mp hg_deriv
        refine hs'.congr fun z => ?_
        simp [slope, vsub_eq_sub, smul_eq_mul]
      have hprod := hslope.mul riemannZeta_residue_one
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      calc
        (z - 1)⁻¹ * (1 - (2 : ℂ) ^ (1 - z)) * ((z - 1) * riemannZeta z)
            = ((z - 1)⁻¹ * (z - 1)) * ((1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by ring
        _ = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by rw [inv_mul_cancel₀ hsub, one_mul]
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punct hcont
      |>.differentiableAt).differentiableWithinAt

private lemma etaFun_eq_etaCont {s : ℂ} (hs : 0 < s.re) : etaFun s = etaCont s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      rw [hb']
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_left hx' ha', mul_le_mul_of_nonneg_left hy'.le hb]
  have hEq := (differentiableOn_etaFun.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (differentiableOn_etaCont.analyticOnNhd hopen) hconv.isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    (by
      refine eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
        fun z hz => ?_
      have hz' : 1 < z.re := hz
      have hz1 : z ≠ 1 := fun h => by
        rw [h, Complex.one_re] at hz'
        linarith
      rw [etaFun_eq_of_one_lt_re hz', etaCont, Function.update_of_ne hz1])
  exact hEq hs

private lemma riemannZeta_ne_zero_of_real_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hx_ne : (x : ℂ) ≠ 1 := by
    intro h
    have : x = 1 := Complex.ofReal_injective h
    linarith
  have heq : etaFun (x : ℂ) = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ) := by
    rw [etaFun_eq_etaCont (by simpa using hx0), etaCont, Function.update_of_ne hx_ne]
  have hcast_term : ∀ n : ℕ, etaTerm n (x : ℂ) =
      (((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x) : ℝ) : ℂ) := by
    intro n
    rw [etaTerm, Complex.ofReal_sub,
      show ((2 * n + 1 : ℕ) : ℂ) = (((2 * n + 1 : ℝ) : ℂ)) by push_cast; rfl,
      show ((2 * n + 2 : ℕ) : ℂ) = (((2 * n + 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1),
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)]
  have hsum_real : Summable (fun n : ℕ => ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x))) := by
    have hnorm : Summable (fun n : ℕ => (‖(x : ℂ)‖ + 1) * ((n + 1 : ℝ) ^ (x / 2 + 1))⁻¹) := by
      have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (x / 2 + 1))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (x / 2 + 1))⁻¹) :=
        (hbase.comp_injective Nat.succ_injective).congr fun n => by
          simp [Nat.succ_eq_add_one]
      exact hshift.mul_left (‖(x : ℂ)‖ + 1)
    refine hnorm.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
      have hpow : (2 * n + 2 : ℝ) ^ (-x) < (2 * n + 1 : ℝ) ^ (-x) :=
        Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
      linarith
    · have hnonneg : 0 ≤ (2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x) := by
        have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
        have hpow : (2 * n + 2 : ℝ) ^ (-x) < (2 * n + 1 : ℝ) ^ (-x) :=
          Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
        linarith
      have h1 := norm_etaTerm_le (δ := x / 2) (R := ‖(x : ℂ)‖ + 1) (s := (x : ℂ)) (by linarith)
        (by simp only [Complex.ofReal_re]; linarith) (by linarith) n
      rw [hcast_term n, Complex.norm_real, Real.norm_of_nonneg hnonneg] at h1
      exact h1
  have hpos : 0 < ∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)) := by
    refine hsum_real.tsum_pos (fun n => ?_) 0 ?_
    · have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
      exact sub_nonneg.mpr (Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)).le
    · have hlt : (2 * (0 : ℕ) + 1 : ℝ) < (2 * (0 : ℕ) + 2 : ℝ) := by norm_num
      exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) hlt (by linarith))
  have heta_eq : etaFun (x : ℂ) =
      ((∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)) : ℝ) : ℂ) := by
    rw [etaFun, Complex.ofReal_tsum]
    exact tsum_congr hcast_term
  intro hz
  rw [hz, mul_zero, heta_eq] at heq
  have hzero : (∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x))) = 0 :=
    Complex.ofReal_injective heq
  linarith

private noncomputable def invZeta : ℂ → ℂ :=
  Function.update (fun w : ℂ => (riemannZeta w)⁻¹) 1 0


open _root_.Set
open scoped Interval

noncomputable section

def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

private lemma completed_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hs]

private lemma xi_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) * Gammaℝ s) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [xi_mul_completed hs0 hs1, completed_mul_zeta hs]
  ring

private lemma xi_ne_zero_right {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s; simp [xi]
  · have hp : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h => by simp [h] at hp
    rw [xi_mul_zeta hp hs1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hp))
      (riemannZeta_ne_zero_of_one_le_re hs)

private lemma xi_zero_iff {s : ℂ} : xi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have hleft : s.re ≤ 0 → xi s ≠ 0 := by
    intro hs
    rw [← xi_one_sub]
    apply xi_ne_zero_right
    simp
    linarith
  constructor
  · intro hz
    have hs0 : 0 < s.re := lt_of_not_ge (fun h => hleft h hz)
    have hs1 : s.re < 1 := lt_of_not_ge (fun h => xi_ne_zero_right h hz)
    have hn0 : s ≠ 0 := fun h => by simp [h] at hs0
    have hn1 : s ≠ 1 := fun h => by simp [h] at hs1
    rw [xi_mul_zeta hs0 hn1, mul_eq_zero] at hz
    exact ⟨hz.resolve_left
      (mul_ne_zero (mul_ne_zero hn0 (sub_ne_zero.mpr hn1)) (Gammaℝ_ne_zero_of_re_pos hs0)),
      hs0, hs1⟩
  · rintro ⟨hz, hs0, hs1⟩
    rw [xi_mul_zeta hs0 (fun h => by simp [h] at hs1), hz, mul_zero]

private lemma xi_order {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderNatAt xi s = (analyticOrderAt riemannZeta s).toNat := by
  have hn0 : s ≠ 0 := fun h => by simp [h] at hs
  have hn1 : s ≠ 1 := fun h => by simp [h] at hs1
  let g (w : ℂ) := w * (w - 1) * Gammaℝ w
  have hG : AnalyticAt ℂ Gammaℝ s := by
    have hpow : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
      have hh : AnalyticAt ℂ (fun z : ℂ => -(z / 2)) s := by fun_prop
      have he : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) =
          fun z : ℂ => exp (log (Real.pi : ℂ) * -(z / 2)) := by
        funext z
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
        congr 1
        ring
      rw [he]
      exact (analyticAt_const.mul hh).cexp
    have hγ : AnalyticAt ℂ Gamma (s / 2) := by
      apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      · intro w hw
        exact (Complex.differentiableAt_Gamma w (fun n hn => by
          have he := congrArg Complex.re hn
          simp at he
          have hre : 0 < w.re := hw
          linarith [Nat.cast_nonneg (α := ℝ) n])).differentiableWithinAt
      · apply (isOpen_lt continuous_const continuous_re).mem_nhds
        simpa using (show 0 < s.re / 2 by positivity)
    have ha : AnalyticAt ℂ (fun w : ℂ => Gamma (w / 2)) s :=
      hγ.comp (f := fun w : ℂ => w / 2) (by fun_prop)
    exact hpow.mul ha
  have hg : AnalyticAt ℂ g s := by
    exact ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG)
  have hg0 : analyticOrderAt g s = 0 := hg.analyticOrderAt_eq_zero.mpr
    (mul_ne_zero (mul_ne_zero hn0 (sub_ne_zero.mpr hn1)) (Gammaℝ_ne_zero_of_re_pos hs))
  have hev : xi =ᶠ[𝓝 s] fun w => g w * riemannZeta w := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show s ∈ {w : ℂ | 0 < w.re} from hs),
      eventually_ne_nhds hn1] with w hw h1
    exact xi_mul_zeta hw h1
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev]
  change (analyticOrderAt (g * riemannZeta) s).toNat = _
  rw [analyticOrderAt_mul hg (analyticOn_riemannZeta s (by simpa using hn1)), hg0, zero_add]

private def zerosUp (t : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t}

private def zeroCount (t : ℝ) : ℝ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private lemma xi_not_zero_real {s : ℂ} (hi : s.im = 0) : xi s ≠ 0 := by
  intro he
  obtain ⟨hz, hs0, hs1⟩ := xi_zero_iff.mp he
  have hcast : (s.re : ℂ) = s := Complex.ext (by simp) (by simp [hi])
  exact riemannZeta_ne_zero_of_real_Ioo hs0 hs1 (hcast.symm ▸ hz)

private lemma zeroSupport {t : ℝ} {s : ℂ} (hn : s ∉ zerosUp t) :
    (if 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ t then
      ((analyticOrderAt riemannZeta s).toNat : ℝ) else 0) = 0 := by
  split
  · rename_i hs
    have hz : riemannZeta s ≠ 0 := fun hz => hn ⟨hz, hs⟩
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    have han := analyticOn_riemannZeta s (by simpa using hs1)
    rw [han.analyticOrderAt_eq_zero.mpr hz]
    simp
  · rfl

theorem upper_rectangle_count {t : ℝ} (ht : 0 < t)
    (hgood : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    RectangleIntegral' (logDeriv xi) (-1) (2 + t * I) = (zeroCount t : ℂ) := by
  classical
  let z : ℂ := -1
  let w : ℂ := 2 + t * I
  have hzre : z.re = -1 := by simp [z]
  have hzim : z.im = 0 := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = t := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact ht.le
  have hmem (s : ℂ) : s ∈ Rectangle z w ↔ (-1 ≤ s.re ∧ s.re ≤ 2) ∧ (0 ≤ s.im ∧ s.im ≤ t) := by
    simp only [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (show (-1 : ℝ) ≤ 2 by norm_num), uIcc_of_le ht.le, _root_.Set.mem_Icc]
  have hc : IsCompact (Rectangle z w) := by
    unfold Rectangle
    exact isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (zerosUp t).Finite :=
    hc.inter_riemannZetaZeros_finite.subset (by
      rintro ρ ⟨hz, hr0, hr1, hi0, hit⟩
      exact ⟨(hmem ρ).mpr ⟨⟨by linarith, by linarith⟩, hi0.le, hit⟩, hz⟩)
  let Z := hfin.toFinset
  have hZ : ∀ s ∈ Rectangle z w, xi s = 0 ↔ s ∈ Z := by
    intro s hs
    rw [show Z = hfin.toFinset from rfl, Set.Finite.mem_toFinset, xi_zero_iff]
    constructor
    · rintro ⟨hz, h0, h1⟩
      have hsi := (hmem s).mp hs
      have hpos : 0 < s.im := lt_of_le_of_ne hsi.2.1 (fun e =>
        xi_not_zero_real e.symm (xi_zero_iff.mpr ⟨hz, h0, h1⟩))
      exact ⟨hz, h0, h1, hpos, hsi.2.2⟩
    · rintro ⟨hz, h0, h1, -, -⟩
      exact ⟨hz, h0, h1⟩
  have hZsub : (Z : Set ℂ) ⊆ Rectangle z w := by
    intro s hs
    have hs' : s ∈ zerosUp t := hfin.mem_toFinset.mp hs
    obtain ⟨_, hr0, hr1, hi0, hit⟩ := hs'
    exact (hmem s).mpr ⟨⟨by linarith, by linarith⟩, hi0.le, hit⟩
  have hborder : ∀ s ∈ RectangleBorder z w, xi s ≠ 0 := by
    intro s hs hx
    obtain ⟨hz, h0, h1⟩ := xi_zero_iff.mp hx
    simp only [RectangleBorder, _root_.Set.mem_union, mem_reProdIm, _root_.Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, e⟩ | ⟨e, _⟩) | ⟨_, e⟩) | ⟨e, _⟩
    · exact xi_not_zero_real e hx
    · linarith
    · exact hgood s hz e
    · linarith
  have hxA : AnalyticOnNhd ℂ xi (Rectangle z w) := fun s _ =>
    differentiable_xi.analyticAt s
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hxA
    (g := fun _ => (1 : ℂ)) (fun _ _ => analyticAt_const) hborder Z hZ hZsub
  simp only [one_mul, mul_one] at key
  change RectangleIntegral' (logDeriv xi) z w = (zeroCount t : ℂ)
  rw [key, zeroCount, tsum_eq_sum (s := Z) (fun s hs => zeroSupport (by simpa [Z] using hs)),
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨_, hr0, hr1, hi0, hit⟩ := (hfin.mem_toFinset.mp hs : s ∈ zerosUp t)
  rw [if_pos ⟨hr0, hr1, hi0, hit⟩, xi_order hr0 hr1]
  norm_cast


end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro t ht hgood
  exact OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.upper_rectangle_count (by linarith) hgood
