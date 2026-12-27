import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_Period_CuspForm_exists_equivariantPrimitive_gamma0.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_Period_CuspForm_periodHom_ne_zero_of_ne_zero.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_Period_exists_parabolicRealization.lean
-- Adapted from work copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A simultaneous integral Hecke order in weight two

Division by the Fourier parameter extends the integrand through zero.
At every cusp this constructs a primitive with a finite limit. If all
periods vanished, the primitive would be a weight-zero modular form and
would be constant. The chain rule then rules out a nonzero differential.
Evaluating periods on a finite generating set gives an injective
linear map. It intertwines every good Hecke operator with an integral
matrix. The ring of intertwining pairs injects into the matrices
and surjects onto the Hecke order. This proves finiteness over the
integers simultaneously for all the good primes.
-/

noncomputable section

namespace Periods

open UpperHalfPlane Filter Topology Complex Function ModularForm Metric
open scoped MatrixGroups Real CongruenceSubgroup ModularForm Manifold

private theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam h) (2 * π * Complex.I / h * Function.Periodic.qParam h z) z := by
  rw [mul_comm]
  simpa only [Periodic.qParam, mul_one] using!
    (((hasDerivAt_id' z).const_mul (2 * ↑π * Complex.I)).div_const (h : ℂ)).cexp

section Primitive

variable {h : ℝ} {g : ℍ → ℂ}

private theorem exists_primitive (hh : 0 < h) (hper : Periodic (g ∘ ofComplex) h)
    (hhol : MDiff g) (hzero : IsZeroAtImInfty g) :
    ∃ G : ℍ → ℂ, (∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) ∧
      Tendsto G atImInfty (𝓝 0) := by
  have hbdd : IsBoundedAtImInfty g := hzero.boundedAtFilter

  set Φ : ℂ → ℂ := cuspFunction h g with hΦ
  have hΦdiff : DifferentiableOn ℂ Φ (ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hper hhol hbdd
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ, cuspFunction_apply_zero hh (analyticAt_cuspFunction_zero hh hper hhol hbdd) hper]
    exact hzero.valueAtInfty_eq_zero

  let Φ₁ : ℂ → ℂ := dslope Φ 0
  have hΦ₁diff : DifferentiableOn ℂ Φ₁ (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hΦdiff
  have hΦ₁mul (q : ℂ) : q * Φ₁ q = Φ q := by
    simpa only [hΦ0, sub_zero, smul_eq_mul] using sub_smul_dslope Φ 0 q

  obtain ⟨Ψ, hΨ0, hΨ⟩ := (hΦ₁diff.isExactOn_ball).with_val_at 0 0

  let c := 2 * (π : ℂ) * Complex.I / h
  have hc : c ≠ 0 := div_ne_zero two_pi_I_ne_zero (ofReal_ne_zero.mpr hh.ne')
  refine ⟨fun τ => c⁻¹ * Ψ (Periodic.qParam h ↑τ), fun τ => ?_, ?_⟩
  · have hq : Periodic.qParam h ↑τ ∈ ball (0:ℂ) 1 :=
      mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one hh τ.im_pos)
    have hchain : HasDerivAt (fun z : ℂ => c⁻¹ * Ψ (Periodic.qParam h z)) (g τ) ↑τ := by
      have d := ((hΨ _ hq).comp (↑τ : ℂ) (hasDerivAt_qParam h ↑τ)).const_mul c⁻¹
      convert d using 1 <;> try rfl
      let q := Periodic.qParam h ↑τ
      change g τ = c⁻¹ * (Φ₁ q * (c * q))
      rw [mul_comm (Φ₁ q), ← mul_assoc, inv_mul_cancel_left₀ hc, hΦ₁mul]
      exact (eq_cuspFunction τ hh.ne' hper).symm
    refine hchain.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  · have hcont := (hΨ 0 (mem_ball_self one_pos)).differentiableAt.continuousAt
    have hlim : Tendsto (fun τ : ℍ => Ψ (Periodic.qParam h ↑τ)) atImInfty (𝓝 (Ψ 0)) :=
      hcont.tendsto.comp (qParam_tendsto_atImInfty hh)
    simpa only [hΨ0, mul_zero] using hlim.const_mul c⁻¹

end Primitive

private theorem sub_eq_const_of_forall_hasDerivAt {F G : ℂ → ℂ} {f : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt F (f τ) ↑τ) (hG : ∀ τ : ℍ, HasDerivAt G (f τ) ↑τ) :
    ∃ c : ℂ, ∀ τ : ℍ, F ↑τ - G ↑τ = c := by
  obtain ⟨c,hc⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq (f := F) (g := G)
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (hF ⟨z,hz⟩).differentiableAt.differentiableWithinAt)
    (fun z hz => (hG ⟨z,hz⟩).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (hF ⟨z,hz⟩).deriv.trans (hG ⟨z,hz⟩).deriv.symm)
  exact ⟨c, fun τ => sub_eq_iff_eq_add'.mpr (hc τ.im_pos)⟩

section ChainRule

private theorem hasDerivAt_smul_ofComplex (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ))
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0:ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; exact zero_lt_one
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ))
      = fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ) := by
    funext z
    rw [MulAction.compHom_smul_def]
  rw [h2] at h1
  convert h1 using 1 <;> try rfl
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

private theorem hasDerivAt_comp_smul {G : ℍ → ℂ} {g : ℍ → ℂ}
    (hG : ∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => G (γ • ofComplex z)) ((g ∣[(2:ℤ)] γ) τ) ↑τ := by

  have hfun : (fun z : ℂ => G (γ • ofComplex z))
      = (G ∘ ofComplex) ∘ (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ)) := by
    funext z
    simp only [Function.comp_apply, ofComplex_apply]

  have houter : HasDerivAt (G ∘ ofComplex) (g (γ • τ))
      ((fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ)) ↑τ) := by
    simpa only [ofComplex_apply] using hG (γ • τ)
  have hcomp := houter.comp (↑τ : ℂ) (hasDerivAt_smul_ofComplex γ τ)
  rw [← hfun] at hcomp
  convert hcomp using 1 <;> try rfl
  exact SL_slash_apply (g : ℍ → ℂ) γ τ

end ChainRule

section Assembly

open CongruenceSubgroup Matrix.SpecialLinearGroup

open scoped Pointwise in
private theorem natCast_mem_strictPeriods_conj {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ) (δ : SL(2, ℤ)) :
    (N : ℝ) ∈ Subgroup.strictPeriods
      (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ δ)⁻¹ •
        (Γ : Subgroup (GL (Fin 2) ℝ))) := by
  have hp : (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨a, ha, e⟩ := Subgroup.mem_map.mp (Subgroup.mem_strictPeriods_iff.mp hp)
  rw [Subgroup.mem_strictPeriods_iff, map_inv, Subgroup.mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul, ← e, ← map_mul, ← map_inv, ← map_mul]
  exact Subgroup.mem_map_of_mem _ (hΓ ((Gamma_normal N).conj_mem _ ha δ))

set_option maxHeartbeats 550000 in
private theorem exists_equivariantPrimitive {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    ∃ Fprim : ℍ → ℂ,
      (∀ τ : ℍ, HasDerivAt (Fprim ∘ ofComplex) (f τ) ↑τ) ∧
      (∀ γ : Gamma0 N, ∃ c : ℂ, ∀ z : ℍ, Fprim ((γ : SL(2, ℤ)) • z) - Fprim z = c) ∧
      ∀ δ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun w : ℍ => Fprim (δ • w)) atImInfty (𝓝 L) := by
  have hN : (0:ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hΓ : CongruenceSubgroup.Gamma N ≤ Gamma0 N := fun _ h => Gamma0_mem.mpr (Gamma_mem.mp h).2.2.1
  have hmaster : ∀ δ : SL(2, ℤ), ∃ G : ℍ → ℂ,
      (∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (((f : ℍ → ℂ) ∣[(2:ℤ)] δ) τ) ↑τ) ∧
      Tendsto G atImInfty (𝓝 0) := fun δ =>
    exists_primitive hN (SlashInvariantFormClass.periodic_comp_ofComplex
      (SlashInvariantForm.translate f (mapGL ℝ δ)) (natCast_mem_strictPeriods_conj hΓ δ))
      ((CuspFormClass.holo f).slash 2 _) (CuspFormClass.zero_at_infty_slash f δ)
  obtain ⟨Fprim,hFprim,_⟩ := hmaster 1
  have hFf : ∀ τ : ℍ, HasDerivAt (Fprim ∘ ofComplex) (f τ) ↑τ := by
    intro τ
    simpa using hFprim τ
  refine ⟨Fprim, hFf, ?_, ?_⟩
  · intro γ
    have hslash : ((f : ℍ → ℂ) ∣[(2:ℤ)] (γ : SL(2, ℤ))) = f :=
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ γ.2)
    have hchain : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => Fprim ((γ : SL(2, ℤ)) • ofComplex z))
        (f τ) ↑τ := by
      intro τ
      have := hasDerivAt_comp_smul hFf (γ : SL(2, ℤ)) τ
      rwa [hslash] at this
    obtain ⟨c, hc⟩ := sub_eq_const_of_forall_hasDerivAt hchain hFf
    exact ⟨c, fun z => by simpa using hc z⟩
  · intro δ
    obtain ⟨Gδ, hGδ, hGδ0⟩ := hmaster δ
    have hchain : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => Fprim (δ • ofComplex z))
        (((f : ℍ → ℂ) ∣[(2:ℤ)] δ) τ) ↑τ := fun τ => hasDerivAt_comp_smul hFf δ τ
    obtain ⟨c, hc⟩ := sub_eq_const_of_forall_hasDerivAt hchain hGδ
    refine ⟨c, ?_⟩
    have h1 : (fun w : ℍ => Fprim (δ • w)) = fun w : ℍ => Gδ w + c := by
      funext w
      simpa only [Function.comp_apply, ofComplex_apply] using sub_eq_iff_eq_add'.mp (hc w)
    rw [h1]
    simpa only [zero_add] using hGδ0.add_const c

end Assembly

variable {Γ : Subgroup SL(2, ℤ)} {F : ℍ → ℂ}

section WeightZero

variable (Γ)

private theorem slash_zero_apply (G : ℍ → ℂ) (δ : SL(2, ℤ)) (τ : ℍ) :
    (G ∣[(0 : ℤ)] δ) τ = G (δ • τ) := by
  rw [ModularForm.SL_slash_def]
  simp

private def weightZeroModularForm
    (hholo : ∀ τ : ℍ, DifferentiableAt ℂ (F ∘ ofComplex) ↑τ)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, F (γ • z) = F z)
    (hlim : ∀ δ : SL(2, ℤ), ∃ L : ℂ, Tendsto (fun w : ℍ => F (δ • w)) atImInfty (𝓝 L)) :
    ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0 where
  toFun := F
  slash_action_eq' := by
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    show F ∣[(0 : ℤ)] γ = F
    funext τ
    exact (slash_zero_apply F γ τ).trans (hinv γ hγ τ)
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    exact (hholo ⟨z, hz⟩).differentiableWithinAt
  bdd_at_cusps' := by
    intro c hc
    have hle : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
      rintro g ⟨γ, -, rfl⟩
      exact ⟨γ, rfl⟩
    obtain ⟨δ, rfl⟩ := isCusp_SL2Z_iff'.mp (hc.mono hle)
    rw [OnePoint.isBoundedAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ δ) rfl]
    obtain ⟨L, hL⟩ := hlim δ
    have hslash : F ∣[(0 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ δ)
        = fun w : ℍ => F (δ • w) := by
      funext τ
      exact slash_zero_apply F δ τ
    rw [hslash]
    exact hL.isBigO_one ℝ

end WeightZero

private theorem coordinates {m : ℕ} [NeZero m]
    (f : CuspForm (CongruenceSubgroup.Gamma0 m) 2) :
    ∃ (P : ℍ → ℂ) (u : CongruenceSubgroup.Gamma0 m → ℂ),
      (∀ z : ℍ, HasDerivAt (P ∘ ofComplex) (f z) ↑z) ∧ (f ≠ 0 → u ≠ 0) ∧
      (∀ a b, u (a*b) = u a + u b) ∧
      (∀ (a : CongruenceSubgroup.Gamma0 m) (z : ℍ), P ((a : SL(2, ℤ)) • z) - P z = u a) := by
  classical
  obtain ⟨P,hP,period,hlim⟩ := exists_equivariantPrimitive f
  choose u hu using period
  refine ⟨P,u,hP,?_,?_,hu⟩
  · intro hf h
    have hinv : ∀ a ∈ CongruenceSubgroup.Gamma0 m, ∀ z : ℍ, P (a • z) = P z := by
      intro a ha z
      exact sub_eq_zero.mp ((hu ⟨a,ha⟩ z).trans (congrFun h ⟨a,ha⟩))
    obtain ⟨c,hc⟩ := ModularForm.eq_const_of_weight_zero
      (weightZeroModularForm (CongruenceSubgroup.Gamma0 m)
        (fun z => (hP z).differentiableAt) hinv hlim)
    have eq : P ∘ ofComplex = fun _ => c := funext fun z => congrFun hc (ofComplex z)
    apply hf
    ext z
    have hz := hP z
    rw [eq] at hz
    exact hz.unique (hasDerivAt_const _ _)
  · intro a b
    let z := UpperHalfPlane.I
    rw [← hu (a*b) z, ← hu a ((b : SL(2, ℤ)) • z), ← hu b z, Subgroup.coe_mul,
      mul_smul, sub_add_sub_cancel]

private theorem difference {F G f : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) ↑z)
    (hG : ∀ z : ℍ, HasDerivAt (G ∘ ofComplex) (f z) ↑z)
    (z w : ℍ) : F z - F w = G z - G w := by
  obtain ⟨c,h⟩ := sub_eq_const_of_forall_hasDerivAt hF hG
  have h₁ := h z
  have h₂ := h w
  simp only [Function.comp_apply, ofComplex_apply] at h₁ h₂
  rw [sub_eq_iff_eq_add'.mp h₁, sub_eq_iff_eq_add'.mp h₂, add_sub_add_right_eq_sub]

end Periods
end

namespace HeckePrimitive

open UpperHalfPlane

private theorem const (q : ℕ) (hq : q.Prime) (F f G g : ℍ → ℂ)
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) ↑z)
    (hG : ∀ z : ℍ, HasDerivAt (G ∘ ofComplex) (g z) ↑z)
    (he : ∀ z : ℍ, (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
        g z) :
    let α := fun (j : Fin (q + 1)) (z : ℍ) =>
      if j.val = q then ofComplex ((q : ℂ) * (z : ℂ))
      else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
    ∃ c : ℂ, ∀ z : ℍ, (∑ j, F (α j z)) = G z + c := by
  intro α
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have dF {w : ℂ} (hw : 0 < w.im) :
      HasDerivAt (F ∘ ofComplex) (f (ofComplex w)) w := by
    rw [ofComplex_apply_of_im_pos hw]
    exact hF ⟨w, hw⟩
  let D := fun w : ℂ => F (ofComplex ((q : ℂ) * w)) +
    (∑ j ∈ Finset.range q, F (ofComplex ((w + (j : ℂ)) / (q : ℂ))))
  have dD (w : ℂ) (hw : 0 < w.im) : HasDerivAt D (g (ofComplex w)) w := by
    have chain (g : ℂ → ℂ) (b : ℂ) (hg : HasDerivAt g b w) (hpos : 0 < (g w).im) :
        HasDerivAt (fun u => F (ofComplex (g u))) (b * f (ofComplex (g w))) w := by
      rw [mul_comm b]
      exact (dF hpos).comp w hg
    have dmul : HasDerivAt (fun u : ℂ => F (ofComplex ((q : ℂ) * u)))
        ((q : ℂ) * f (ofComplex ((q : ℂ) * w))) w := by
      refine chain (fun u => (q : ℂ) * u) q ?_ ?_
      · simpa only [mul_one] using (hasDerivAt_id' w).const_mul (q : ℂ)
      · simpa only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
          add_zero] using mul_pos hqr hw
    have dsum : HasDerivAt
        (fun u : ℂ => ∑ j ∈ Finset.range q, F (ofComplex ((u + (j : ℂ)) / (q : ℂ))))
        ((q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex ((w + (j : ℂ)) / (q : ℂ)))) w := by
      rw [Finset.mul_sum]
      refine HasDerivAt.fun_sum
        (A := fun (j : ℕ) (u : ℂ) => F (ofComplex ((u + (j : ℂ)) / (q : ℂ)))) ?_
      intro j _
      refine chain (fun u => (u + (j : ℂ)) / (q : ℂ)) (q : ℂ)⁻¹ ?_ ?_
      · simpa only [one_div] using ((hasDerivAt_id' w).add_const (j : ℂ)).div_const (q : ℂ)
      · simpa only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
          using div_pos hw hqr
    have hw' : (q : ℂ) * f (ofComplex ((q : ℂ) * w)) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex ((w + (j : ℂ)) / (q : ℂ))) =
          g (ofComplex w) := by
      rw [ofComplex_apply_of_im_pos hw]
      exact he ⟨w, hw⟩
    rw [← hw']
    exact dmul.add dsum
  have ds (z : ℍ) : HasDerivAt D (g z) ↑z := by
    simpa only [ofComplex_apply] using dD z z.im_pos
  obtain ⟨c,hc⟩ := Periods.sub_eq_const_of_forall_hasDerivAt ds hG
  refine ⟨c, fun z => ?_⟩
  have hz := hc z
  dsimp only [D, Function.comp_apply] at hz
  rw [ofComplex_apply, sub_eq_iff_eq_add', Finset.sum_range] at hz
  rw [Fin.sum_univ_castSucc, add_comm, ← hz]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · simp [α]
  · intro j _
    simp [α, ne_of_lt j.isLt]

end HeckePrimitive

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace CycleGenerators

open ModularGroup

/-- Evaluating on a generating set is sufficient. Every word gives
integral coefficients that work for all additive periods at once. -/
private theorem expand (m : ℕ) (hm : 0 < m) :
    ∃ (X : Set (Gamma0 m)) (_ : Fintype X) (A : Gamma0 m → X → ℤ),
      ∀ u : Gamma0 m → ℂ, (∀ a b, u (a*b) = u a + u b) →
        ∀ a, u a = ∑ i : X, (A a i : ℂ) * u i := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Group.FG (SL(2, ℤ)) := Group.fg_iff.mpr
    ⟨{S, T}, SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton T).insert S⟩
  obtain ⟨X,hX,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG (Gamma0 m))
  haveI : Fintype X := hfin.fintype
  have h1 (u : Gamma0 m → ℂ) (hu : ∀ a b, u (a*b) = u a + u b) : u 1 = 0 := by
    have h := hu 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have coord (a : Gamma0 m) : ∃ r : X → ℤ, ∀ u : Gamma0 m → ℂ,
      (∀ b c, u (b*c) = u b + u c) → u a = ∑ i : X, (r i : ℂ) * u i := by
    have ha : a ∈ Subgroup.closure X := by rw [hX]; exact Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨fun i => if (⟨x,hx⟩ : X) = i then 1 else 0, ?_⟩
      intro u _
      rw [Finset.sum_eq_single (⟨x,hx⟩ : X)]
      · simp
      · intro j _ hj
        simp only [if_neg (Ne.symm hj), Int.cast_zero, zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    | one =>
      refine ⟨0, ?_⟩
      intro u hu
      simp [h1 u hu]
    | mul x y _ _ hx hy =>
      obtain ⟨r,hr⟩ := hx
      obtain ⟨s,hs⟩ := hy
      refine ⟨r+s, ?_⟩
      intro u hu
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
        ← hr u hu, ← hs u hu, hu x y]
    | inv x _ hx =>
      obtain ⟨r,hr⟩ := hx
      refine ⟨-r, ?_⟩
      intro u hu
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← hr u hu]
      exact eq_neg_of_add_eq_zero_left (by rw [← hu, inv_mul_cancel, h1 u hu])
  choose A hA using coord
  exact ⟨X,inferInstance,A,fun u hu a => hA a u hu⟩

end CycleGenerators

namespace HeckeCosets

open CongruenceSubgroup UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ

private def repMat (q : ℕ) (j : Fin (q + 1)) : IMat :=
  if j.val = q then !![(q : ℤ), 0; 0, 1] else !![1, (j.val : ℤ); 0, (q : ℤ)]

private theorem det_repMat (q : ℕ) (j : Fin (q + 1)) : (repMat q j).det = q := by
  unfold repMat
  split <;> simp [Matrix.det_fin_two]

private theorem repMat_lower (q : ℕ) (j : Fin (q + 1)) : repMat q j 1 0 = 0 := by
  unfold repMat
  split <;> rfl

-- Modulo q the first column either vanishes or spans both columns.
private theorem factor_prime (q : ℕ) (hq : q.Prime) (A : IMat) (hd : A.det = q) :
    ∃ (j : Fin (q + 1)) (B : IMat), A = B * repMat q j := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  by_cases hz : (A 0 0 : ZMod q) = 0 ∧ (A 1 0 : ZMod q) = 0
  · obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.1
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.2
    refine ⟨Fin.last q, !![u, A 0 1; v, A 1 1], ?_⟩
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [repMat, Matrix.mul_apply, Fin.sum_univ_two, hu, hv, mul_comm]
  have hd' : (A 0 0 : ZMod q) * A 1 1 = (A 0 1 : ZMod q) * A 1 0 := by
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod q)) hd
  obtain ⟨t, ht, ht'⟩ : ∃ t : ZMod q, (A 0 1 : ZMod q) = (A 0 0 : ZMod q) * t ∧
      (A 1 1 : ZMod q) = (A 1 0 : ZMod q) * t := by
    by_cases ha : (A 0 0 : ZMod q) = 0
    · have hc : (A 1 0 : ZMod q) ≠ 0 := fun h => hz ⟨ha, h⟩
      refine ⟨(A 1 1 : ZMod q) / A 1 0, ?_, (mul_div_cancel₀ _ hc).symm⟩
      rw [← mul_div_assoc, eq_div_iff hc, hd']
    · refine ⟨(A 0 1 : ZMod q) / A 0 0, (mul_div_cancel₀ _ ha).symm, ?_⟩
      rw [← mul_div_assoc, eq_div_iff ha, mul_comm _ (A 0 0 : ZMod q), hd', mul_comm]
  have liftRow (i : Fin 2) (hi : (A i 1 : ZMod q) = (A i 0 : ZMod q) * t) :
      ∃ u : ℤ, A i 1 = A i 0 * t.val + u * q := by
    have hdiv : (q : ℤ) ∣ A i 1 - A i 0 * t.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.natCast_zmod_val, hi]
    obtain ⟨u, hu⟩ := hdiv
    exact ⟨u, by rw [mul_comm u, add_comm]; exact sub_eq_iff_eq_add.mp hu⟩
  obtain ⟨u, hu⟩ := liftRow 0 ht
  obtain ⟨v, hv⟩ := liftRow 1 ht'
  refine ⟨⟨t.val, Nat.lt_succ_of_lt t.val_lt⟩, !![A 0 0, u; A 1 0, v], ?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [repMat, ne_of_lt t.val_lt, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

private theorem unique_repMat (q : ℕ) (hq : q.Prime) (i j : Fin (q + 1)) (B : IMat)
    (hb : repMat q i = B * repMat q j) : i = j := by
  letI : Fact q.Prime := ⟨hq⟩
  have entry (r s : Fin 2) := congrArg (fun A : IMat => (A r s : ZMod q)) hb
  by_cases hi : i.val = q
  · by_cases hj : j.val = q
    · exact Fin.ext (hi.trans hj.symm)
    have hc : (B 1 0 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 1 0).symm
    have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, hc, ZMod.natCast_self]
        using entry 1 1
    exact (one_ne_zero he).elim
  by_cases hj : j.val = q
  · have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_self]
        using entry 0 0
    exact (one_ne_zero he).elim
  have ha : (B 0 0 : ZMod q) = 1 := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 0 0).symm
  have he : (i.val : ZMod q) = (j.val : ZMod q) := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ha, ZMod.natCast_self]
      using entry 0 1
  have hi' : i.val < q := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi
  have hj' : j.val < q := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

private theorem translate_repMat (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m)
    (j : Fin (q + 1)) :
    ∃ (k : Fin (q + 1)) (b : Gamma0 m), repMat q j * a.val.val = b.val.val * repMat q k := by
  have hd : (repMat q j * a.val.val).det = q := by
    rw [Matrix.det_mul, det_repMat, a.val.property, mul_one]
  obtain ⟨k, B, hb⟩ := factor_prime q hq _ hd
  have hB : B.det = 1 := by
    rw [hb, Matrix.det_mul, det_repMat] at hd
    exact mul_right_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)
      (hd.trans (one_mul _).symm)
  have ha : (a.val.val 1 0 : ZMod m) = 0 := Gamma0_mem.mp a.property
  have hz : (B 1 0 : ZMod m) * (repMat q k 0 0 : ZMod m) = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, repMat_lower, Int.cast_add,
      Int.cast_mul, Int.cast_zero, ha, mul_zero, zero_mul, add_zero] using
      congrArg (fun M : IMat => (M 1 0 : ZMod m)) hb.symm
  have hu : IsUnit (repMat q k 0 0 : ZMod m) := by
    by_cases hk : k.val = q
    · simpa [repMat, hk] using ZMod.isUnit_prime_of_not_dvd hq h
    · simp [repMat, hk]
  refine ⟨k, ⟨⟨B, hB⟩, Gamma0_mem.mpr ?_⟩, hb⟩
  exact hu.mul_left_eq_zero.mp hz

private theorem perm (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m) :
    let α := fun (j : Fin (q + 1)) (z : ℍ) =>
      if j.val = q then ofComplex ((q : ℂ) * (z : ℂ))
      else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
    ∃ (σ : Equiv.Perm (Fin (q + 1))) (δ : Fin (q + 1) → Gamma0 m), ∀ j z,
      α j ((a : SL(2, ℤ)) • z) = ((δ j : SL(2, ℤ)) • α (σ j) z) := by
  intro α
  choose f δ hδ using translate_repMat m q hq h a
  have hinj : Function.Injective f := by
    intro i j hij
    let B : IMat := (δ i).val.val * ((δ j).val⁻¹).val
    have hd : B * (δ j).val.val = (δ i).val.val := by
      change ((δ i).val * (δ j).val⁻¹ * (δ j).val).val = _
      rw [inv_mul_cancel_right]
    have ha : a.val.val * (a.val⁻¹).val = (1 : IMat) := by
      change (a.val * a.val⁻¹).val = _
      rw [mul_inv_cancel]
      rfl
    have he : repMat q i * a.val.val = B * (repMat q j * a.val.val) := by
      rw [hδ i, hδ j, hij, ← mul_assoc, hd]
    apply unique_repMat q hq i j B
    calc
      repMat q i = repMat q i * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, ha, mul_one]
      _ = B * repMat q j := by rw [he, mul_assoc B, mul_assoc (repMat q _), ha, mul_one]
  let φ : IMat →+* Matrix (Fin 2) (Fin 2) ℝ := (algebraMap ℤ ℝ).mapMatrix
  have hpos (i : Fin (q + 1)) : 0 < (φ (repMat q i)).det := by
    unfold φ
    rw [← RingHom.map_det, det_repMat, map_natCast]
    exact Nat.cast_pos.mpr hq.pos
  let G (i : Fin (q + 1)) : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero (φ (repMat q i)) (hpos i).ne'
  have act (i : Fin (q + 1)) (z : ℍ) : α i z = G i • z := by
    have hp : 0 < (G i).det.val := hpos i
    have coeff (r s : Fin 2) : G i r s = (repMat q i r s : ℝ) := rfl
    rw [← ofComplex_apply (G i • z), coe_smul_of_det_pos hp]
    by_cases hi : i.val = q <;> simp [α, num, denom, coeff, repMat, hi]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), δ, ?_⟩
  intro j z
  have hg : G j * SpecialLinearGroup.mapGL ℝ a.val =
      SpecialLinearGroup.mapGL ℝ (δ j).val * G (f j) := by
    apply Units.ext
    have he := congrArg φ (hδ j)
    rw [map_mul, map_mul] at he
    exact he
  rw [act, act]
  change G j • (SpecialLinearGroup.mapGL ℝ a.val • z) =
    SpecialLinearGroup.mapGL ℝ (δ j).val • (G (f j) • z)
  rw [← mul_smul, ← mul_smul, hg]

end HeckeCosets

namespace HeckeOrder

set_option maxHeartbeats 850000 in
private theorem finite_of_intertwining {V : Type} [AddCommGroup V] [Module ℂ V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (J : V →ₗ[ℂ] (ι → ℂ)) (hJ : Function.Injective J)
    (S : Set (Module.End ℂ V))
    (hS : ∀ t ∈ S, ∃ A : Matrix ι ι ℤ,
      ∀ f, J (t f) = (A.map (Int.castRingHom ℂ)).mulVec (J f)) :
    Module.Finite ℤ (Subring.closure S) := by
  let B := Subring.closure S
  let φ := B.subtype
  let κ : Matrix ι ι ℤ →+* Matrix ι ι ℂ :=
    (Int.castRingHom ℂ).mapMatrix
  let P : Subring (Matrix ι ι ℤ × B) :=
    { carrier := {x | ∀ f, J (φ x.2 f) = (κ x.1).mulVec (J f)}
      zero_mem' := by
        intro f
        change J (φ 0 f) = (κ 0).mulVec (J f)
        rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, Matrix.zero_mulVec]
      one_mem' := by
        intro f
        change J (φ 1 f) = (κ 1).mulVec (J f)
        rw [map_one, Module.End.one_apply, map_one, Matrix.one_mulVec]
      add_mem' := by
        intro x y hx hy f
        change J (φ (x.2 + y.2) f) = (κ (x.1 + y.1)).mulVec (J f)
        rw [map_add, LinearMap.add_apply, map_add, map_add, Matrix.add_mulVec, hx f, hy f]
      neg_mem' := by
        intro x hx f
        change J (φ (-x.2) f) = (κ (-x.1)).mulVec (J f)
        rw [map_neg, LinearMap.neg_apply, map_neg, map_neg, Matrix.neg_mulVec, hx f]
      mul_mem' := by
        intro x y hx hy f
        change J (φ (x.2 * y.2) f) = (κ (x.1 * y.1)).mulVec (J f)
        rw [map_mul, Module.End.mul_apply, map_mul, hx (φ y.2 f), hy f, Matrix.mulVec_mulVec] }
  let π₁ : P →+ (ι → ι → ℤ) :=
    { toFun := fun x i j => x.val.1 i j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective π₁ := by
    intro x y h
    have hA : x.val.1 = y.val.1 := Matrix.ext fun i j => congrFun (congrFun h i) j
    apply Subtype.ext
    refine Prod.ext hA ?_
    apply B.subtype_injective
    apply LinearMap.ext
    intro f
    apply hJ
    change J (φ x.val.2 f) = J (φ y.val.2 f)
    rw [x.property f, y.property f, hA]
  haveI : Module.Finite ℤ P := Module.Finite.of_injective π₁.toIntLinearMap hinj
  let π₂ : P →+ B := ((RingHom.snd _ B).comp P.subtype).toAddMonoidHom
  have hsurj : Function.Surjective π₂ := by
    have hle : B ≤ P.map (φ.comp (RingHom.snd _ B)) := by
      apply Subring.closure_le.mpr
      intro t ht
      obtain ⟨A,hA⟩ := hS t ht
      refine Subring.mem_map.mpr ⟨(A, ⟨t, Subring.subset_closure ht⟩), ?_, rfl⟩
      exact hA
    intro t
    obtain ⟨x,hx,hxt⟩ := Subring.mem_map.mp (hle t.property)
    exact ⟨⟨x,hx⟩, B.subtype_injective hxt⟩
  exact Module.Finite.of_surjective π₂.toIntLinearMap hsurj

end HeckeOrder

open scoped IsMulCommutative

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  classical
  intro m hm V T hc hT
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨X,hX,A,hA⟩ := CycleGenerators.expand m hm
  let γ : X → Gamma0 m := Subtype.val
  choose F u hF hu hadd hd using fun f : V => Periods.coordinates (m := m) f
  let z := UpperHalfPlane.I
  let J : V →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f i => u f (γ i)
      map_add' := by
        intro f g
        funext i
        change u (f+g) (γ i) = u f (γ i) + u g (γ i)
        have h := Periods.difference (G := fun w => F f w + F g w)
          (hF (f+g)) (fun w => (hF f w).add (hF g w)) ((γ i : SL(2, ℤ)) • z) z
        rw [← hd (f+g) (γ i) z, ← hd f (γ i) z, ← hd g (γ i) z, h, add_sub_add_comm]
      map_smul' := by
        intro a f
        funext i
        change u (a • f) (γ i) = a * u f (γ i)
        have h := Periods.difference (G := fun w => a * F f w)
          (hF (a • f)) (fun w => (hF f w).const_mul a) ((γ i : SL(2, ℤ)) • z) z
        rw [← hd (a • f) (γ i) z, ← hd f (γ i) z, h, mul_sub] }
  have hJ : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra h
    apply hu f h
    funext a
    rw [hA (u f) (hadd f) a]
    change ∑ j, (A a j : ℂ) * J f j = 0
    simp [hf]
  refine ⟨Module.Finite.of_injective J hJ, ?_⟩
  let U := {q : ℕ | q.Prime ∧ ¬ q ∣ m}
  let S := T '' U
  have lifts : ∀ t ∈ S, ∃ M : Matrix X X ℤ,
      ∀ f, J (t f) = (M.map (Int.castRingHom ℂ)).mulVec (J f) := by
    rintro _ ⟨q,⟨hq,hqm⟩,rfl⟩
    let α := fun (j : Fin (q+1)) (w : ℍ) => if j.val = q then
        ofComplex ((q : ℂ) * (w : ℂ)) else ofComplex (((w : ℂ) + (j.val : ℂ)) / (q : ℂ))
    have perm (i : X) :
        ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
          ∀ j w, α j ((γ i : SL(2, ℤ)) • w) = (δ j : SL(2, ℤ)) • α (σ j) w :=
      HeckeCosets.perm m q hq hqm (γ i)
    choose σ δ hδ using perm
    let M : Matrix X X ℤ := Matrix.of (fun i k => ∑ j, A (δ i j) k)
    refine ⟨M, ?_⟩
    intro f
    obtain ⟨c,hc'⟩ := HeckePrimitive.const q hq (F f) f (F (T q f)) (T q f)
      (hF f) (hF (T q f)) (fun w => (hT q hq hqm f w).symm)
    change ∀ w : ℍ, (∑ j, F f (α j w)) = F (T q f) w + c at hc'
    funext i
    symm
    calc
      _ = ∑ j, u f (δ i j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
          M, Matrix.of_apply, Int.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (hA (u f) (hadd f) (δ i j)).symm
      _ = ∑ j, (F f (α j ((γ i : SL(2, ℤ)) • z)) - F f (α (σ i j) z)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hδ i j, hd]
      _ = u (T q f) (γ i) := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp (σ i) (fun j => F f (α j z)),
          hc', hc', ← hd (T q f) (γ i) z, add_sub_add_right_eq_sub]
      _ = _ := rfl
  have hfin := HeckeOrder.finite_of_intertwining J hJ S lifts
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨p,_,rfl⟩ _ ⟨q,_,rfl⟩
    exact (hc p q).eq
  let B := Subring.closure S
  haveI : IsMulCommutative B := Subring.isMulCommutative_closure hcomm
  let t : ℕ → B := fun p => if h : p ∈ U then
    ⟨T p, Subring.subset_closure (show T p ∈ S from ⟨p,h,rfl⟩)⟩ else 0
  intro _
  refine ⟨B, inferInstance, hfin, B.subtype, t, B.subtype_injective, ?_⟩
  intro p _ hp hpm
  simp only [t, dif_pos (show p ∈ U from ⟨hp,hpm⟩), Subring.subtype_apply]
