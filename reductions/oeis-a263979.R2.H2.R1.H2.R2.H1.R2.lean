import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib

namespace ZetaHardySign

open Complex ComplexConjugate Set in
/-- Opposite signs of the completed values at the endpoints certify an interior zeta zero. -/
theorem exists_zero_of_mul_neg {l r : ℝ} (_hl : 1 ≤ l) (hlr : l < r)
    (hsign : (completedRiemannZeta ⟨1 / 2, l⟩).re *
      (completedRiemannZeta ⟨1 / 2, r⟩).re < 0) :
    ∃ t ∈ Ioo l r, riemannZeta ⟨1 / 2, t⟩ = 0 := by
  let point : ℝ → ℂ := fun t ↦ ⟨1 / 2, t⟩
  let f : ℝ → ℝ := fun t ↦ (completedRiemannZeta (point t)).re
  change f l * f r < 0 at hsign
  have hpoint : Continuous point := by
    change Continuous (Complex.equivRealProdCLM.symm ∘ fun t : ℝ ↦ ((1 / 2 : ℝ), t))
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hcompleted : Continuous (completedRiemannZeta ∘ point) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hzero : point t ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num [point] at hre
    have hone : point t ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num [point] at hre
    exact (differentiableAt_completedZeta hzero hone).continuousAt.comp hpoint.continuousAt
  have hcont : ContinuousOn f (Icc l r) := (Complex.continuous_re.comp hcompleted).continuousOn
  have hzero : (0 : ℝ) ∈ f '' Ioo l r := by
    rcases mul_neg_iff.mp hsign with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact intermediate_value_Ioo' hlr.le hcont (show 0 ∈ Ioo _ _ from ⟨hr, hl⟩)
    · exact intermediate_value_Ioo hlr.le hcont (show 0 ∈ Ioo _ _ from ⟨hl, hr⟩)
  obtain ⟨t, ht, hz⟩ := hzero
  refine ⟨t, ht, ?_⟩
  let s := point t
  change riemannZeta s = 0
  have hs : 0 < s.re := by change (0 : ℝ) < 1 / 2; norm_num
  have completed_eq_mul {z : ℂ} (hpos : 0 < z.re) :
      completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
    have hne : z ≠ 0 := fun h ↦ by simp [h] at hpos
    rw [riemannZeta_def_of_ne_zero hne, mul_comm]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hpos)).symm
  have hgamma : Gammaℝ (conj s) = conj (Gammaℝ s) := by
    have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne
    have hpow := cpow_conj (Real.pi : ℂ) (-s / 2) harg
    simp only [map_div₀, map_neg, conj_ofNat, conj_ofReal] at hpow
    rw [Gammaℝ_def, Gammaℝ_def, map_mul, hpow, ← Gamma_conj, map_div₀, conj_ofNat]
  have hsymm : completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
    rw [completed_eq_mul (show 0 < (conj s).re from hs), completed_eq_mul hs,
      hgamma, riemannZeta_conj, map_mul]
  have hconj : conj s = 1 - s := by
    apply Complex.ext <;> norm_num [s, point, Complex.sub_re, Complex.sub_im]
  have hreal : (f t : ℂ) = completedRiemannZeta s := by
    apply conj_eq_iff_re.mp
    rw [← hsymm, hconj, completedRiemannZeta_one_sub]
  rw [hz, ofReal_zero, completed_eq_mul hs] at hreal
  exact (mul_eq_zero.mp hreal.symm).resolve_left (Gammaℝ_ne_zero_of_re_pos hs)

end ZetaHardySign

open Complex Set
open scoped ComplexConjugate

namespace BetaHardySign

/-- Opposite signs of the completed beta values imply a critical-line zero between the endpoints. -/
theorem exists_zero_of_sign_change {l r : ℝ} (hlr : l < r)
    (h : (let f := fun t : ℝ ↦
      let s : ℂ := ⟨1 / 2, t⟩
      ((4 : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s).re
      f l * f r < 0)) :
    ∃ t ∈ Set.Ioo l r, DirichletCharacter.LFunction
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1 / 2, t⟩ = 0 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

  have odd_χ : χ.Odd := by
    change ((-1 : ℤ) : ℂ) = -1
    simp

  have χ_not_even : ¬ χ.Even := DirichletCharacter.Odd.not_even χ odd_χ

  have χ_ne_one : χ ≠ 1 := by
    intro h
    exact χ_not_even (h.symm ▸ MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod 4)))

  have primitive_χ : χ.IsPrimitive := by
    have hd := χ.conductor_dvd_level
    have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
    change χ.conductor = 4
    interval_cases h : χ.conductor
    · simp at hd
    · exact (χ_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)).elim
    · have hc := χ.primitiveCharacter_apply_of_isCoprime (a := -1)
        (show IsCoprime (-1 : ℤ) (4 : ℤ) from ⟨-1, 0, by decide⟩)
      have hz : ((-1 : ℤ) : ZMod χ.conductor) = 1 := by rw [h]; decide
      rw [hz, map_one] at hc
      exact (χ_not_even hc.symm).elim
    · norm_num [h] at hd
    · rfl

  have inv_χ : χ⁻¹ = χ := by
    ext j
    rw [MulChar.inv_apply_eq_inv']
    rcases ZMod.isQuadratic_χ₄ j with h | h | h <;> simp [χ, MulChar.ringHomComp_apply, h]

  have gaussSum_χ : gaussSum χ ZMod.stdAddChar = 2 * I := by
    have h₁ : ZMod.stdAddChar (1 : ZMod 4) = I := calc
      _ = exp (Real.pi / 2 * I) := by
        rw [← Int.cast_one, ZMod.stdAddChar_coe]
        push_cast
        congr 1
        ring
      _ = I := Complex.exp_pi_div_two_mul_I
    have h₃ : ZMod.stdAddChar (3 : ZMod 4) = -I := by
      change ZMod.stdAddChar (-(1 : ZMod 4)) = -I
      rw [AddChar.map_neg_eq_inv, h₁, Complex.inv_I]
    unfold gaussSum
    rw [← (ZMod.finEquiv 4).toEquiv.sum_comp (fun j ↦ χ j * ZMod.stdAddChar j)]
    rw [Fin.sum_univ_four]
    change ((0 : ℤ) : ℂ) * ZMod.stdAddChar (0 : ZMod 4) +
      ((1 : ℤ) : ℂ) * ZMod.stdAddChar (1 : ZMod 4) +
      ((0 : ℤ) : ℂ) * ZMod.stdAddChar (2 : ZMod 4) +
      ((-1 : ℤ) : ℂ) * ZMod.stdAddChar (3 : ZMod 4) = 2 * I
    rw [h₁, h₃]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg]
    ring

  have rootNumber_χ : DirichletCharacter.rootNumber χ = 1 := by
    have h₄ : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
      convert Complex.sq_cpow_two_inv (x := (2 : ℂ)) (by norm_num) using 2 <;> norm_num
    rw [DirichletCharacter.rootNumber, if_neg χ_not_even, gaussSum_χ]
    norm_num only [Nat.cast_ofNat, pow_one, h₄]
    field_simp [I_ne_zero]

  have conjugate_cpow_ofReal {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
      (x : ℂ) ^ conj s = conj ((x : ℂ) ^ s) := by
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm),
      Complex.conj_ofReal]

  have completedLFunction_eq_mul {s : ℂ} (hs : 0 < (s + 1).re) :
      DirichletCharacter.completedLFunction χ s =
        DirichletCharacter.LFunction χ s * Gammaℝ (s + 1) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by decide)),
      odd_χ.gammaFactor_def, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

  have completedLFunction_conj (s : ℂ) :
      DirichletCharacter.completedLFunction χ (conj s) =
        conj (DirichletCharacter.completedLFunction χ s) := by
    let f := DirichletCharacter.completedLFunction χ
    have hf : Differentiable ℂ f := DirichletCharacter.differentiable_completedLFunction χ_ne_one
    have hg : Differentiable ℂ (conj ∘ f ∘ conj) :=
      fun z ↦ differentiableAt_conj_conj_iff.mpr (hf (conj z))
    have hEq : f = conj ∘ f ∘ conj := by
      refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀ := (2 : ℂ)) ?_
      refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
        (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})) ?_
      intro z hz
      change 1 < z.re at hz
      have hcz : 1 < (conj z).re := by simpa using hz
      have hL : DirichletCharacter.LFunction χ (conj z) =
          conj (DirichletCharacter.LFunction χ z) := by
        rw [DirichletCharacter.LFunction_eq_LSeries χ hcz,
          DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries, LSeries, Complex.conj_tsum]
        congr 1
        funext n
        by_cases hn : n = 0
        · simp [hn]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
          have hp := conjugate_cpow_ofReal (Nat.cast_nonneg n : (0 : ℝ) ≤ n) z
          rw [ofReal_natCast] at hp
          rw [hp]
          simp [χ, MulChar.ringHomComp_apply]
      have hG : Gammaℝ (conj z + 1) = conj (Gammaℝ (z + 1)) := by
        have hp := conjugate_cpow_ofReal Real.pi_pos.le (-(z + 1) / 2)
        have hc : -(conj z + 1) / 2 = conj (-(z + 1) / 2) := by
          simp only [map_div₀, map_neg, map_add, map_one, map_ofNat]
        have hg : (conj z + 1) / 2 = conj ((z + 1) / 2) := by
          simp only [map_div₀, map_add, map_one, map_ofNat]
        rw [Gammaℝ_def, Gammaℝ_def, map_mul, hc, hg, Gamma_conj, hp]
      have hRe (w : ℂ) (hw : 1 < w.re) : 0 < (w + 1).re := by
        simp only [add_re, one_re]
        linarith
      change DirichletCharacter.completedLFunction χ z =
        conj (DirichletCharacter.completedLFunction χ (conj z))
      rw [completedLFunction_eq_mul (hRe z hz), completedLFunction_eq_mul (hRe _ hcz),
        hL, hG, ← map_mul, conj_conj]
    simpa [f, Function.comp_def] using congrFun hEq (conj s)

  let completedBeta (s : ℂ) : ℂ :=
    (4 : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

  have completedBeta_one_sub (s : ℂ) : completedBeta (1 - s) = completedBeta s := by
    dsimp only [completedBeta]
    rw [primitive_χ.completedLFunction_one_sub, rootNumber_χ,
      mul_one, inv_χ, ← mul_assoc]
    change (4 : ℂ) ^ ((1 - s) / 2) * (4 : ℂ) ^ (s - 1 / 2) * _ = _
    rw [← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0)]
    congr 2
    ring

  have completedBeta_conj (s : ℂ) : completedBeta (conj s) = conj (completedBeta s) := by
    dsimp only [completedBeta]
    rw [completedLFunction_conj, map_mul]
    have hp := conjugate_cpow_ofReal (show (0 : ℝ) ≤ 4 by norm_num) (s / 2)
    simpa only [ofReal_ofNat, map_div₀, map_ofNat] using
      congrArg (· * conj (DirichletCharacter.completedLFunction χ s)) hp

  have continuous_completedBeta : Continuous completedBeta := by
    dsimp only [completedBeta]
    refine Continuous.mul ?_ (DirichletCharacter.differentiable_completedLFunction χ_ne_one).continuous
    have h : Continuous (fun s : ℂ ↦ s / 2) := by fun_prop
    exact h.const_cpow (Or.inl (by norm_num))

  let criticalPoint (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I

  have criticalPoint_re (t : ℝ) : (criticalPoint t).re = 1 / 2 := by
    simp [criticalPoint, add_re, mul_re]


  have completedBeta_im_eq_zero (t : ℝ) : (completedBeta (criticalPoint t)).im = 0 := by
    have h : conj (criticalPoint t) = 1 - criticalPoint t := by
      simp only [criticalPoint, map_add, map_div₀, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
      ring
    exact Complex.conj_eq_iff_im.mp (by rw [← completedBeta_conj, h, completedBeta_one_sub])

  let value (t : ℝ) : ℝ := (completedBeta (criticalPoint t)).re

  have ofReal_value (t : ℝ) : (value t : ℂ) = completedBeta (criticalPoint t) := by
    apply Complex.ext <;> simp [value, completedBeta_im_eq_zero]

  have continuous_value : Continuous value :=
    continuous_re.comp (continuous_completedBeta.comp (by dsimp only [criticalPoint]; fun_prop))

  have completedBeta_criticalPoint_eq_mul (t : ℝ) :
      completedBeta (criticalPoint t) =
        ((4 : ℂ) ^ (criticalPoint t / 2) * Gammaℝ (criticalPoint t + 1)) *
          DirichletCharacter.LFunction χ (criticalPoint t) := by
    dsimp only [completedBeta]
    rw [completedLFunction_eq_mul (by norm_num [add_re, criticalPoint_re])]
    ring

  have value_eq_zero_iff (t : ℝ) :
      value t = 0 ↔ DirichletCharacter.LFunction χ (criticalPoint t) = 0 := by
    have hfactor : (4 : ℂ) ^ (criticalPoint t / 2) * Gammaℝ (criticalPoint t + 1) ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
        (Gammaℝ_ne_zero_of_re_pos (by norm_num [add_re, criticalPoint_re]))
    rw [← Complex.ofReal_eq_zero, ofReal_value, completedBeta_criticalPoint_eq_mul, mul_eq_zero]
    simp [hfactor]

  have criticalPoint_eq (t : ℝ) : criticalPoint t = ⟨1 / 2, t⟩ := by
    apply Complex.ext
    · exact criticalPoint_re t
    · simp [criticalPoint, add_im, mul_im]
  change
    (completedBeta ⟨1 / 2, l⟩).re * (completedBeta ⟨1 / 2, r⟩).re < 0 at h
  rw [← criticalPoint_eq l, ← criticalPoint_eq r] at h
  change value l * value r < 0 at h
  have hv : (0 : ℝ) ∈ value '' Ioo l r := by
    rcases mul_neg_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact intermediate_value_Ioo' hlr.le continuous_value.continuousOn ⟨hr, hl⟩
    · exact intermediate_value_Ioo hlr.le continuous_value.continuousOn ⟨hl, hr⟩
  obtain ⟨t, ht, hval⟩ := hv
  exact ⟨t, ht, by simpa only [← criticalPoint_eq t] using (value_eq_zero_iff t).mp hval⟩

end BetaHardySign

open Finset
open scoped BigOperators
namespace ZeroMassDyadic


theorem units_le (d M a : ℕ) (hd : 0<d) (hM : 0<M) (t : ℝ)
    (ht : 0 ≤ t) (hu : t*(d:ℝ) ≤ (a+1:ℕ)) :
    ((60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) : ℝ)/(M:ℝ) ≤ 15/(225/4+t^2) := by
  have hn := Nat.div_mul_le_self (60*d^2*M) (225*d^2+4*(a+1)^2)
  change (60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) * (225*d^2+4*(a+1)^2) ≤ 60*d^2*M at hn
  have hr : ((60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) : ℝ) * (225*(d:ℝ)^2+4*((a:ℝ)+1)^2) ≤ 60*(d:ℝ)^2*M := by exact_mod_cast hn
  have hsq := sq_le_sq' ((neg_nonpos.mpr (by positivity : 0 ≤ (a:ℝ)+1)).trans (mul_nonneg ht (Nat.cast_nonneg d))) (by exact_mod_cast hu : t*(d:ℝ) ≤ (a:ℝ)+1)
  have hnon : (0:ℝ)≤(60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) := by positivity
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  rw [div_le_div_iff₀ hM' (by positivity)]
  apply le_of_mul_le_mul_right (a := 4*(d:ℝ)^2) _ (by positivity)
  nlinarith [mul_nonneg hnon (sub_nonneg.mpr hsq)]

/-- Adjacent dyadic bins are disjoint as open intervals. It suffices to supply a root
inside each listed bin; all threshold, distinctness, and mass obligations are integer checks. -/
theorem roots_mass (A : Finset ℕ) (d M : ℕ) (hd : 0<d) (hM : 0<M)
    (root : ℝ → Prop) (h : ∀ a ∈ A, ∃ t : ℝ, (a:ℝ) < t*d ∧ t*d < (a+1:ℕ) ∧ root t)
    (hcap : ∀ a ∈ A, a+1 ≤ 1536*d) :
    ∃ S : Finset ℝ, (∀ t∈S, 0<t ∧ t≤1536 ∧ root t) ∧
      (S.filter (· < 22)).card ≤ (A.filter (· < 22*d)).card ∧
      ((∑ a ∈ A, (60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) : ℕ):ℝ)/M ≤ ∑ t ∈ S, 15/(225/4+t^2) := by
  classical
  choose t ht using fun a : ↥A => h a.val a.property
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hinj : Function.Injective t := by
    intro a b he
    by_contra hne
    have hab : a.val ≠ b.val := fun hh => hne (Subtype.ext hh)
    have ha := ht a; have hb := ht b
    rw [he] at ha
    rcases lt_or_gt_of_ne hab with hl|hl
    · have hc : ((a.val+1:ℕ):ℝ) ≤ b.val := by exact_mod_cast hl
      linarith [ha.2.1,hb.1]
    · have hc : ((b.val+1:ℕ):ℝ) ≤ a.val := by exact_mod_cast hl
      linarith [hb.2.1,ha.1]
  let e : ↥A ↪ ℝ := ⟨t,hinj⟩
  refine ⟨A.attach.map e,?_,?_,?_⟩
  · intro v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    change 0<t a ∧ t a≤1536 ∧ root (t a)
    have hh := ht a
    have h0 : (0:ℝ) ≤ a.val := by positivity
    have htop : ((a.val+1:ℕ):ℝ) ≤ 1536*(d:ℝ) := by exact_mod_cast hcap _ a.property
    exact ⟨pos_of_mul_pos_left (h0.trans_lt hh.1) hd'.le, (mul_le_mul_iff_left₀ hd').mp (hh.2.1.le.trans htop), hh.2.2⟩
  · have sub : (A.attach.map e).filter (· < 22) ⊆ (A.attach.filter (fun a => a.val<22*d)).map e := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp (mem_filter.mp hv).1
      have hv' : t a < 22 := (mem_filter.mp hv).2
      have hx := (ht a).1.trans (mul_lt_mul_of_pos_right hv' hd')
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,by exact_mod_cast hx⟩,rfl⟩
    refine (Finset.card_le_card sub).trans ?_
    rw [card_map]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx; exact mem_filter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    · intro x _ y _ he; exact Subtype.ext he
  · rw [Nat.cast_sum, Finset.sum_div, sum_map, ← Finset.sum_attach A (fun a => ((60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ):ℝ)/(M:ℝ))]
    apply sum_le_sum
    intro a _
    have ha := ht a
    have htpos : 0<t a := pos_of_mul_pos_left ((show (0:ℝ)≤a.val by positivity).trans_lt ha.1) hd'.le
    exact units_le d M a.val hd hM _ htpos.le ha.2.1.le

end ZeroMassDyadic

namespace OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R2
open Finset
open scoped BigOperators Classical

/-- A finite fixed-point lower sum from sign changes of the real completed Riemann zeta function. -/
def H1 : Prop :=
  let d : ℕ := 1048576
  let f := fun n : ℕ => (completedRiemannZeta ⟨1/2,(n:ℝ)/d⟩).re
  ∃ A : Finset ℕ, (∀ a ∈ A, d ≤ a ∧ a+1 ≤ 1536*d ∧ f a * f (a+1) < 0) ∧
    (A.filter (· < 22*d)).card ≤ 2 ∧
    310561000000 ≤ ∑ a ∈ A, 60*d^2*10^12 / (225*d^2+4*(a+1)^2)

/-- The analogous conductor-four lower sum uses bins with equal endpoint zeta signs,
so its ordinates are different from all those certified by the first sign test. -/
def H2 : Prop :=
  let d : ℕ := 1048576
  let point := fun n : ℕ => (⟨1/2,(n:ℝ)/d⟩ : ℂ)
  let f := fun n : ℕ => (completedRiemannZeta (point n)).re
  let g := fun n : ℕ => let s := point n; ((4:ℂ)^(s/2) * DirichletCharacter.completedLFunction
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s).re
  ∃ B : Finset ℕ, (∀ a ∈ B, d ≤ a ∧ a+1 ≤ 1536*d ∧ 0 < f a * f (a+1) ∧ g a * g (a+1) < 0) ∧
    (B.filter (· < 22*d)).card ≤ 6 ∧
    803126000000 ≤ ∑ a ∈ B, 60*d^2*10^12 / (225*d^2+4*(a+1)^2)

theorem main : H1 → H2 → OMA.R_oeis_a263979_R2_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A,hA,hAc,hAm⟩ ⟨B,hB,hBc,hBm⟩
  let d : ℕ := 1048576
  let M : ℕ := 10^12
  let root (t : ℝ) := riemannZeta ⟨1/2,t⟩ * DirichletCharacter.LFunction
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ⟨1/2,t⟩ = 0
  have hd : (0:ℝ)<d := by norm_num [d]
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
    (hA a ha).2.2.not_gt (hB a hb).2.2.1
  have hroot (a : ℕ) (ha : a ∈ A ∪ B) : ∃ t : ℝ, (a:ℝ)<t*d ∧ t*d<(a+1:ℕ) ∧ root t := by
    have lr : (a:ℝ)/d < ((a+1:ℕ):ℝ)/d := by apply div_lt_div_of_pos_right _ hd; exact_mod_cast Nat.lt_succ_self a
    suffices ∃ t ∈ Set.Ioo ((a:ℝ)/d) (((a+1:ℕ):ℝ)/d), root t by
      obtain ⟨t,ht,hz⟩ := this
      exact ⟨t,(div_lt_iff₀ hd).mp ht.1,(lt_div_iff₀ hd).mp ht.2,hz⟩
    rcases mem_union.mp ha with ha|ha
    · have hl : (1:ℝ)≤(a:ℝ)/d := by rw [le_div_iff₀ hd,one_mul]; exact_mod_cast (hA a ha).1
      obtain ⟨t,ht,hz⟩ := ZetaHardySign.exists_zero_of_mul_neg hl lr (hA a ha).2.2
      exact ⟨t,ht,mul_eq_zero_of_left hz _⟩
    · obtain ⟨t,ht,hz⟩ := BetaHardySign.exists_zero_of_sign_change lr (hB a ha).2.2.2
      exact ⟨t,ht,mul_eq_zero_of_right _ hz⟩
  obtain ⟨S,hS,hSc,hSm⟩ := ZeroMassDyadic.roots_mass (A∪B) d M (by decide) (by decide) root hroot
    (fun a ha => (mem_union.mp ha).elim (fun hx => (hA a hx).2.1) (fun hx => (hB a hx).2.1))
  refine ⟨S,hS,hSc.trans ?_,le_trans ?_ hSm⟩
  · rw [Finset.filter_union]; exact (Finset.card_union_le ..).trans (Nat.add_le_add hAc hBc)
  · rw [sum_union dis, Nat.cast_add, le_div_iff₀ (show (0:ℝ)<M by norm_num [M])]
    change 310561000000 ≤ ∑ a ∈ A, (60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) at hAm
    change 803126000000 ≤ ∑ a ∈ B, (60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) at hBm
    have hbound := Nat.add_le_add hAm hBm
    have hr : (1113687000000:ℝ) ≤ (∑ a ∈ A, (60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) : ℕ) + (∑ a ∈ B, (60*d^2*M / (225*d^2+4*(a+1)^2) : ℕ) : ℕ) := by exact_mod_cast hbound
    exact (show (11112158070/10000000000:ℝ)*M ≤ 1113687000000 by norm_num [M]).trans hr

end OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R2
