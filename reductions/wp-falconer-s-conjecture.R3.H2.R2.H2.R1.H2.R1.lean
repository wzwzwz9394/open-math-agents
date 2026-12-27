import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Geometry.CompactMultiplierScale
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
 theorem compact_multiplier_uniform_derivatives {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {K : Set ℝ} (hK : IsCompact K) (hs : tsupport w ⊆ K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      ∀ {C D : ℝ}, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
      ∀ k ≤ n, ∀ x, ‖iteratedDeriv k (fun y => w y*f y) x‖ ≤ (A*C)*D^k := by
  choose A hA hbound using fun k => compact_weighted_composition_scale hw
    (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) hK k
  let B : ℝ := ∑ k ∈ Finset.range (n+1), A k
  refine ⟨B,Finset.sum_nonneg (fun k _ => hA k),?_⟩
  intro f hf C D hC hD hb k hk x
  have hkB : A k ≤ B := Finset.single_le_sum (fun l _ => hA l)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  by_cases hx : x ∈ K
  · have hh := hbound k f hf C D hC hD (fun l hl => hb l (hl.trans hk)) x hx
    change ‖iteratedDeriv k (fun y => w y*f y) x‖ ≤ A k*C*D^k at hh
    apply hh.trans
    gcongr
  · have he : iteratedDeriv k (fun y => w y*f y) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (hs (tsupport_mul_subset_left
        (complex_iteratedDeriv_tsupport _ k hh))))
    rw [he,norm_zero]
    have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => hA k)
    positivity
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleResidualDecay
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem circle_residual_uniform_decay (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {C D Λ : ℝ}, 0 ≤ C → 1 ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * circleResidualAmplitude f x‖ ≤ A*C*D^n/Λ^n := by
  let w : ℝ → ℂ := fun x => (compactCircleResidual x : ℂ)
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp compactCircleResidual_contDiff
  have hws : tsupport w ⊆ Icc (-Real.pi) Real.pi := by
    apply Subset.trans _ compactCircleResidual_tsupport
    apply closure_mono
    intro x hx hh
    exact hx (by simp [w,hh])
  obtain ⟨B,hB,hprod⟩ := compact_multiplier_uniform_derivatives hw isCompact_Icc hws n
  obtain ⟨A,hA,hbound⟩ := angular_nonstationary_uniform (by norm_num : (0:ℝ)<1/8)
    (neg_le_self Real.pi_pos.le) n
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro f hf C D Λ hC hD hΛ hb
  have hs : tsupport (circleResidualAmplitude f) ⊆ Icc (-Real.pi) Real.pi :=
    (circleResidualAmplitude_support f).trans compactCircleResidual_tsupport
  have haway : ∀ x ∈ tsupport (circleResidualAmplitude f), (1:ℝ)/8 ≤ |Real.sin x| :=
    fun x hx => compactCircleResidual_sine_support (circleResidualAmplitude_support f hx)
  have hder : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k (circleResidualAmplitude f) x‖ ≤ (B*C)*D^k :=
    hprod hf hC hD hb
  have hh := hbound (circleResidualAmplitude_contDiff hf) hs haway (mul_nonneg hB hC) hD hΛ hder
  convert hh using 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FullCircleDecomposition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem stationarySineCutoff_periodic : Function.Periodic
    (fun θ => stationaryCutoff (stationarySineChart θ)) (2*Real.pi) := by
  intro θ
  have he : (θ+2*Real.pi)/2 = θ/2+Real.pi := by ring
  simp only [stationarySineChart,he,Real.sin_add_pi,mul_neg]
  exact stationaryCutoff.neg _
 theorem stationaryCosineCutoff_periodic : Function.Periodic
    (fun θ => stationaryCutoff (stationaryCosineChart θ)) (2*Real.pi) := by
  intro θ
  have he : (θ+2*Real.pi)/2 = θ/2+Real.pi := by ring
  simp only [stationaryCosineChart,he,Real.cos_add_pi,mul_neg]
  exact stationaryCutoff.neg _
 theorem cosineOscillator_periodic (Λ : ℝ) : Function.Periodic (cosineOscillator Λ) (2*Real.pi) := by
  intro θ
  simp [cosineOscillator,Real.cos_add_two_pi]
 theorem stationaryCosineCutoff_add_pi (θ : ℝ) :
    stationaryCutoff (stationaryCosineChart (θ+Real.pi)) = stationaryCutoff (stationarySineChart θ) := by
  have he : (θ+Real.pi)/2 = θ/2+Real.pi/2 := by ring
  simp only [stationaryCosineChart,he,Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,mul_one,zero_sub,mul_neg,stationarySineChart]
  exact stationaryCutoff.neg _
 theorem cosineOscillator_add_pi (Λ θ : ℝ) :
    cosineOscillator Λ (θ+Real.pi) = cosineOscillator (-Λ) θ := by
  simp only [cosineOscillator,Real.cos_add_pi,Complex.ofReal_neg]
  congr 1
  ring
 theorem circle_negative_piece (Λ : ℝ) {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ *
      (stationaryCutoff (stationaryCosineChart θ):ℂ)*f θ) =
      localizedCircleIntegral (-Λ) (fun θ => f (θ+Real.pi)) := by
  let G : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationaryCosineChart θ):ℂ)*f θ
  have hG : Function.Periodic G (2*Real.pi) := by
    intro θ
    simp only [G,cosineOscillator_periodic Λ θ,stationaryCosineCutoff_periodic θ,hp θ]
  have hs := hG.intervalIntegral_add_eq (-Real.pi) 0
  have he₁ : -Real.pi+2*Real.pi = Real.pi := by ring
  simp only [he₁,zero_add] at hs
  change (∫ θ in (-Real.pi)..Real.pi, G θ) = _
  rw [hs]
  have he₂ : (∫ θ in (-Real.pi)..Real.pi, G (θ+Real.pi)) = ∫ θ in (0:ℝ)..2*Real.pi, G θ := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [← he₂]
  have hGF : (fun θ => G (θ+Real.pi)) = fun θ => cosineOscillator (-Λ) θ *
      (stationaryCutoff (stationarySineChart θ):ℂ)*f (θ+Real.pi) := by
    funext θ
    simp only [G,cosineOscillator_add_pi,stationaryCosineCutoff_add_pi]
  rw [hGF]
  exact circlePositivePiece_localized (-Λ) _
 theorem circle_residual_integral (Λ : ℝ) (f : ℝ → ℂ) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ *
      (circleStationaryResidual θ:ℂ)*f θ) =
    ∫ θ : ℝ, cosineOscillator Λ θ * circleResidualAmplitude f θ := by
  let F : ℝ → ℂ := fun θ => cosineOscillator Λ θ * (circleStationaryResidual θ:ℂ)*f θ
  have hπ : circleStationaryResidual Real.pi = 0 := by
    apply circleStationaryResidual_zero_cosine
    simp [stationaryCosineChart]
  have he : (fun θ => cosineOscillator Λ θ * circleResidualAmplitude f θ) =
      (Ioc (-Real.pi) Real.pi).indicator F := by
    funext θ
    by_cases ht : θ ∈ Ioo (-Real.pi) Real.pi
    · have ht' : θ ∈ Ioc (-Real.pi) Real.pi := ⟨ht.1,ht.2.le⟩
      simp only [circleResidualAmplitude,compactCircleResidual,indicator_of_mem ht,
        indicator_of_mem ht',F]
      ring
    · by_cases ht' : θ ∈ Ioc (-Real.pi) Real.pi
      · have he : θ = Real.pi := by
          simp only [mem_Ioo,not_and_or,not_lt] at ht
          rcases ht with ht | ht <;> linarith [ht'.1,ht'.2]
        subst θ
        simp [circleResidualAmplitude,compactCircleResidual,F,hπ,ht']
      · simp [circleResidualAmplitude,compactCircleResidual,ht,ht']
  rw [he,integral_indicator measurableSet_Ioc]
  exact intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)
 theorem full_circle_decomposition (Λ : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f (2*Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ * f θ) =
      localizedCircleIntegral Λ f + localizedCircleIntegral (-Λ) (fun θ => f (θ+Real.pi)) +
        ∫ θ : ℝ, cosineOscillator Λ θ * circleResidualAmplitude f θ := by
  let F₀ : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationarySineChart θ):ℂ)*f θ
  let Fπ : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationaryCosineChart θ):ℂ)*f θ
  let Fr : ℝ → ℂ := fun θ => cosineOscillator Λ θ * (circleStationaryResidual θ:ℂ)*f θ
  have hE := cosineOscillator_continuous Λ
  have hcs : Continuous stationarySineChart := by unfold stationarySineChart; fun_prop
  have hcc : Continuous stationaryCosineChart := by unfold stationaryCosineChart; fun_prop
  have h₀ : Continuous F₀ := (hE.mul (Complex.continuous_ofReal.comp (stationaryCutoff.continuous.comp hcs))).mul hf
  have hπ : Continuous Fπ := (hE.mul (Complex.continuous_ofReal.comp (stationaryCutoff.continuous.comp hcc))).mul hf
  have hr : Continuous Fr := (hE.mul (Complex.continuous_ofReal.comp circleStationaryResidual_contDiff.continuous)).mul hf
  have he : (fun θ => cosineOscillator Λ θ*f θ) = fun θ => (F₀ θ+Fπ θ)+Fr θ := by
    funext θ
    dsimp [F₀,Fπ,Fr,circleStationaryResidual]
    push_cast
    ring
  have hi₁ := intervalIntegral.integral_add (μ := volume) ((h₀.add hπ).intervalIntegrable (-Real.pi) Real.pi)
    (hr.intervalIntegrable (-Real.pi) Real.pi)
  have hi₀ := intervalIntegral.integral_add (μ := volume) (h₀.intervalIntegrable (-Real.pi) Real.pi)
    (hπ.intervalIntegrable (-Real.pi) Real.pi)
  simp only [Pi.add_apply] at hi₁
  rw [he,hi₁,hi₀]
  rw [show (∫ θ in (-Real.pi)..Real.pi, F₀ θ) = localizedCircleIntegral Λ f from
    circlePositivePiece_localized Λ f,
    show (∫ θ in (-Real.pi)..Real.pi, Fπ θ) = localizedCircleIntegral (-Λ) (fun θ => f (θ+Real.pi)) from
    circle_negative_piece Λ hp,
    show (∫ θ in (-Real.pi)..Real.pi, Fr θ) = ∫ θ : ℝ, cosineOscillator Λ θ * circleResidualAmplitude f θ from
    circle_residual_integral Λ f]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FullCircleStationaryExpansion
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def fullCircleStationaryExpansion (Λ : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I*(Λ:ℂ))*(fresnelCoefficient (Λ/2)*stationaryDerivativeExpansion f n Λ) +
    conj (Complex.exp (Complex.I*(Λ:ℂ))*(fresnelCoefficient (Λ/2)*
      stationaryDerivativeExpansion (fun θ => conj (f (θ+Real.pi))) n Λ))
 theorem full_circle_stationary_expansion (n M : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    Function.Periodic f (2*Real.pi) → ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ max (2*(n+1)+2) M, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ*f θ) - fullCircleStationaryExpansion Λ f n‖ ≤
      ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
        (A*C*D^(2*(n+1)+2)) + B*C*D^M/Λ^M := by
  obtain ⟨A₀,hA₀,h₀⟩ := localized_stationary_uniform_remainder n
  obtain ⟨Aπ,hAπ,hπ⟩ := localized_stationary_opposite_remainder n
  obtain ⟨B,hB,hr⟩ := circle_residual_uniform_decay M
  refine ⟨A₀+Aπ,B,add_nonneg hA₀ hAπ,hB,?_⟩
  intro f hf hp Λ C D hΛ hC hD hb
  have hbf : ∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k :=
    fun k hk => hb k (hk.trans (le_max_left _ _))
  have hbs : ∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k (fun θ => f (θ+Real.pi)) x‖ ≤ C*D^k := by
    intro k hk x
    rw [iteratedDeriv_comp_add_const]
    exact hbf k hk _
  have hfs : ContDiff ℝ ∞ (fun θ => f (θ+Real.pi)) := hf.comp (contDiff_id.add contDiff_const)
  have hh₀ := h₀ hf hΛ hC hD hbf
  have hhπ := hπ hfs hΛ hC hD hbs
  have hhr := hr hf hC hD hΛ (fun k hk => hb k (hk.trans (le_max_right _ _)))
  rw [full_circle_decomposition Λ hf.continuous hp]
  unfold fullCircleStationaryExpansion
  have he (a b r x y : ℂ) : a+b+r-(x+y) = ((a-x)+(b-y))+r := by ring
  rw [he]
  have hn (a b r : ℂ) : ‖a+b+r‖ ≤ ‖a‖+‖b‖+‖r‖ :=
    (norm_add_le (a+b) r).trans (add_le_add (norm_add_le a b) (le_refl ‖r‖))
  apply (hn _ _ _).trans
  calc
    _ ≤ ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
        (A₀*C*D^(2*(n+1)+2)) +
        ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
        (Aπ*C*D^(2*(n+1)+2)) + B*C*D^M/Λ^M := add_le_add (add_le_add hh₀ hhπ) hhr
    _ = _ := by ring
 theorem fullCircleStationaryExpansion_operators {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    fullCircleStationaryExpansion Λ f n =
      Complex.exp (Complex.I*(Λ:ℂ))*((Λ^(-1/2:ℝ):ℝ):ℂ)*
        (∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j*directStationaryOperator j f 0) +
      conj (Complex.exp (Complex.I*(Λ:ℂ))*((Λ^(-1/2:ℝ):ℝ):ℂ)*
        (∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j*
          directStationaryOperator j (fun θ => conj (f (θ+Real.pi))) 0)) := by
  have hfs : ContDiff ℝ ∞ (fun θ => conj (f (θ+Real.pi))) :=
    Complex.conjCLE.contDiff.comp (hf.comp (contDiff_id.add contDiff_const))
  unfold fullCircleStationaryExpansion
  rw [stationary_expansion_direct_operators hΛ hf,stationary_expansion_direct_operators hΛ hfs]
  simp only [mul_assoc]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FullCircleStationaryPower
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff
 theorem quadratic_scale_half {Λ : ℝ} (hΛ : 0 < Λ) :
    (Real.pi/(Λ/2))^(1/2:ℝ) = Λ^(-1/2:ℝ)*Real.sqrt (2*Real.pi) := by
  have he : Real.pi/(Λ/2) = (2*Real.pi)/Λ := by ring
  rw [he,Real.div_rpow (by positivity) hΛ.le,Real.sqrt_eq_rpow]
  rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hΛ.le]
  ring
 theorem full_circle_stationary_power {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → Function.Periodic f (2*Real.pi) →
    ∀ {D Λ : ℝ}, 1 ≤ D → ((2:ℝ)^N)^(c*sig) ≤ Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ*f θ) - fullCircleStationaryExpansion Λ f n‖ ≤
      Λ^(-1/2:ℝ)*((2:ℝ)^N)^(-T) := by
  have hcs : 0 < c*sig := mul_pos hc hsig
  obtain ⟨n,hn⟩ := exists_nat_gt ((T+3+2*sig)/(c*sig))
  have hn' : T+3+2*sig < (n:ℝ)*(c*sig) := (div_lt_iff₀ hcs).mp hn
  have hexp : 2+2*sig-c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  have hexp' : -c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  obtain ⟨A,B,hA,hB,hbound⟩ := full_circle_stationary_expansion n (2*(n+1))
  refine ⟨n,?_⟩
  intro C hC
  let K : ℝ := Real.sqrt (2*Real.pi)*(((2*Real.pi^2)^(n+1)/(n.factorial:ℝ))*A)*C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ)<1) (K+B*C)
  refine ⟨N₀,?_⟩
  intro N hN f hf hp D Λ hD hlower hupper hratio hb
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hΛ : 1 ≤ Λ := (Real.one_le_rpow hR hcs.le).trans hlower
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hp₀ : D^2*(D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) :=
    (stationary_slack_power hR (zero_le_one.trans hD) hΛp hupper hratio (n+1)).trans
      (Real.rpow_le_rpow_of_exponent_le hR hexp)
  have hp₁ : (D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) := by
    calc
      _ ≤ (((2:ℝ)^N)^(-c*sig))^(n+1) := pow_le_pow_left₀ (by positivity) hratio _
      _ = ((2:ℝ)^N)^(-c*sig*((n+1:ℕ):ℝ)) := (Real.rpow_mul_natCast hRp.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR hexp'
  have hconst : K+B*C ≤ (2:ℝ)^N := by simpa using hN₀ N hN
  have hh := hbound hf hp hΛp hC hD (by simpa [max_eq_left (by omega : 2*(n+1) ≤ 2*(n+1)+2)] using hb)
  apply hh.trans
  have hstat : ((Real.pi/(Λ/2))^(1/2:ℝ)*((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ)))*
      (A*C*D^(2*(n+1)+2)) ≤ Λ^(-1/2:ℝ)*K*((2:ℝ)^N)^(-T-1) := by
    rw [mul_assoc,stationary_remainder_factor,quadratic_scale_half hΛp]
    calc
      _ = (Λ^(-1/2:ℝ)*K)*(D^2*(D^2/Λ)^(n+1)) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp₀ (by positivity)
  have hnon : B*C*D^(2*(n+1))/Λ^(2*(n+1)) ≤
      Λ^(-1/2:ℝ)*(B*C)*((2:ℝ)^N)^(-T-1) := by
    calc
      _ = (B*C)*((D^2/Λ)^(n+1)*(Λ^(n+1))⁻¹) := by rw [← angular_even_decay_factor]; ring
      _ ≤ (B*C)*(((2:ℝ)^N)^(-T-1)*Λ^(-1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hp₁ (angular_even_decay_half hΛ (by omega)) (by positivity) (by positivity))
          (mul_nonneg hB hC)
      _ = _ := by ring
  calc
    _ ≤ Λ^(-1/2:ℝ)*K*((2:ℝ)^N)^(-T-1) + Λ^(-1/2:ℝ)*(B*C)*((2:ℝ)^N)^(-T-1) :=
      add_le_add hstat hnon
    _ = Λ^(-1/2:ℝ)*((K+B*C)*((2:ℝ)^N)^(-T-1)) := by ring
    _ ≤ Λ^(-1/2:ℝ)*((2:ℝ)^N*((2:ℝ)^N)^(-T-1)) := by gcongr
    _ = _ := by
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryJetLocality
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology ComplexConjugate
 theorem stationaryJet_congr {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    stationaryJet n f = stationaryJet n g := by
  unfold stationaryJet
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Filter.EventuallyEq.iteratedDeriv_eq c.length h]
 theorem stationaryJet_zero_germ {f : ℝ → ℂ} (h : f =ᶠ[𝓝 0] (fun _ => 0)) (n : ℕ) :
    stationaryJet n f = 0 := by
  rw [stationaryJet_congr h]
  simp [stationaryJet]
 theorem directStationaryOperator_congr {f g : ℝ → ℂ} {θ : ℝ}
    (h : f =ᶠ[𝓝 θ] g) (j : ℕ) : directStationaryOperator j f θ = directStationaryOperator j g θ := by
  have ht : Filter.Tendsto (fun u : ℝ => u+θ) (𝓝 0) (𝓝 θ) := by
    simpa only [ContinuousAt, zero_add] using (show Continuous (fun u : ℝ => u+θ) from
      continuous_id.add continuous_const).continuousAt (x := (0:ℝ))
  have he : (fun u => f (u+θ)) =ᶠ[𝓝 0] (fun u => g (u+θ)) := h.comp_tendsto ht
  unfold directStationaryOperator
  rw [stationaryJet_congr he]
 theorem stationaryDerivativeExpansion_zero_germ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : f =ᶠ[𝓝 0] (fun _ => 0)) (n : ℕ) (Λ : ℝ) : stationaryDerivativeExpansion f n Λ = 0 := by
  unfold stationaryDerivativeExpansion
  apply Finset.sum_eq_zero
  intro k _
  rw [stationaryAmplitude_jet (2*k) hf,stationaryJet_zero_germ h]
  simp
 theorem fullCircleStationaryExpansion_one_sided {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : f =ᶠ[𝓝 Real.pi] (fun _ => 0)) (n : ℕ) (Λ : ℝ) :
    fullCircleStationaryExpansion Λ f n =
      Complex.exp (Complex.I*(Λ:ℂ))*(fresnelCoefficient (Λ/2)*stationaryDerivativeExpansion f n Λ) := by
  have ht : Filter.Tendsto (fun u : ℝ => u+Real.pi) (𝓝 0) (𝓝 Real.pi) := by
    simpa only [ContinuousAt, zero_add] using (show Continuous (fun u : ℝ => u+Real.pi) from
      continuous_id.add continuous_const).continuousAt (x := (0:ℝ))
  have he : (fun u => conj (f (u+Real.pi))) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [h.comp_tendsto ht] with u hu
    simp only [Function.comp_apply] at hu
    simp [hu]
  have hfs : ContDiff ℝ ∞ (fun u => conj (f (u+Real.pi))) :=
    Complex.conjCLE.contDiff.comp (hf.comp (contDiff_id.add contDiff_const))
  simp only [fullCircleStationaryExpansion,stationaryDerivativeExpansion_zero_germ hfs he,
    mul_zero,map_zero,add_zero]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryCutoff
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem AngularDifferentialExpr.apply_shift (p : AngularDifferentialExpr)
    (f : ℝ → ℂ) (a : ℝ) :
    p.apply (fun x => f (x+a)) = fun x => p.apply f (x+a) := by
  induction p generalizing f with
  | term c k => simp [apply, iteratedDeriv_comp_add_const]
  | add p q hp hq => simp [apply, hp, hq]
  | comp p q hp hq => simp only [apply, hq, hp]
theorem AngularDifferentialExpr.apply_periodic (p : AngularDifferentialExpr)
    {f : ℝ → ℂ} {a : ℝ} (hf : Function.Periodic f a) :
    Function.Periodic (p.apply f) a := by
  have he : (fun x => f (x+a)) = f := funext hf
  have h := p.apply_shift f a
  rw [he] at h
  intro x
  exact (congrFun h x).symm
theorem complex_product_derivative_bound {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {A B D : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hD : 0 ≤ D) (m : ℕ) (x : ℝ)
    (hfb : ∀ k ≤ m, ‖iteratedDeriv k f x‖ ≤ A*D^k)
    (hgb : ∀ k ≤ m, ‖iteratedDeriv k g x‖ ≤ B*D^k) :
    ‖iteratedDeriv m (fun y => f y*g y) x‖ ≤ 2^m*A*B*D^m := by
  rw [iteratedDeriv_fun_mul (AngularDifferentialExpr.smooth_finite hf m x)
    (AngularDifferentialExpr.smooth_finite hg m x)]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(A*D^k)*(B*D^(m-k)) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ m := by have := Finset.mem_range.mp hk; omega
      simp only [norm_mul, Complex.norm_natCast]
      gcongr
      · exact hfb k hk'
      · exact hgb (m-k) (Nat.sub_le _ _)
    _ = A*B*(D+D)^m := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← two_mul, mul_pow]; ring
theorem cutoff_inverse_derivative_bound (j K : ℕ) {ψ f : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) {P C D : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hbψ : ∀ k ≤ K, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P)
    (hbf : ∀ k ≤ K+2*j, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ∀ m ≤ K, ∀ x, ‖iteratedDeriv m
      (fun y => ψ y * inverseStationaryOperator j f y) x‖ ≤
        (2^K*P*(inverseStationaryExpr j).cost*C*D^(2*j))*D^m := by
  intro m hm x
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hCj : 0 ≤ (inverseStationaryExpr j).cost*C*D^(2*j) :=
    mul_nonneg (mul_nonneg (AngularDifferentialExpr.cost_nonneg _) hC) (pow_nonneg hD0 _)
  have h := complex_product_derivative_bound hψ (inverseStationaryOperator_contDiff j hf)
    hP hCj hD0 m x
    (fun k hk => (hbψ k (hk.trans hm) x).trans (by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hD : 1 ≤ D^k) hP))
    (fun k hk => (inverseStationaryOperator_derivative_bound j k hf hC hD x
      (fun l hl => hbf l (by omega) x)).trans_eq (by rw [pow_add]; ring))
  apply h.trans
  calc
    _ ≤ 2^K*P*((inverseStationaryExpr j).cost*C*D^(2*j))*D^m := by
      gcongr
      norm_num
    _ = _ := by ring
theorem cutoff_inverse_jets (j h : ℕ) {ψ f : ℝ → ℂ} {x : ℝ}
    (hψ : ψ =ᶠ[𝓝 x] (fun _ => 1)) :
    directStationaryOperator h (fun y => ψ y*inverseStationaryOperator j f y) x =
      directStationaryOperator h (inverseStationaryOperator j f) x := by
  apply directStationaryOperator_congr
  filter_upwards [hψ] with y hy
  simp [hy]
theorem cutoff_inverse_opposite (j : ℕ) {ψ f : ℝ → ℂ}
    (hψ : ψ =ᶠ[𝓝 Real.pi] (fun _ => 0)) :
    (fun y => ψ y*inverseStationaryOperator j f y) =ᶠ[𝓝 Real.pi] (fun _ => 0) := by
  filter_upwards [hψ] with y hy
  simp [hy]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryRemainder
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseDirectExpansion (q j : ℕ) (Λ : ℝ) (f : ℝ → ℂ) : ℂ :=
  Complex.exp (Complex.I*(Λ:ℂ)) * ((Λ^(-1/2:ℝ):ℝ):ℂ) *
    ∑ h ∈ Finset.range (q+1), ((Λ⁻¹:ℝ):ℂ)^h *
      directStationaryOperator h (inverseStationaryOperator j f) 0
theorem cutoff_inverse_expansion_eq (q j : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    {ψ f : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hψ₀ : ψ =ᶠ[𝓝 0] (fun _ => 1)) (hψπ : ψ =ᶠ[𝓝 Real.pi] (fun _ => 0)) :
    fullCircleStationaryExpansion Λ (fun y => ψ y*inverseStationaryOperator j f y) q =
      inverseDirectExpansion q j Λ f := by
  have hs := hψ.mul (inverseStationaryOperator_contDiff j hf)
  rw [fullCircleStationaryExpansion_one_sided hs (cutoff_inverse_opposite j hψπ),
    stationary_expansion_direct_operators hΛ hs]
  unfold inverseDirectExpansion
  rw [mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro h _
  rw [cutoff_inverse_jets j h hψ₀]
theorem cutoff_inverse_raw_remainder (q j M : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {P C D Λ : ℝ}, 0 ≤ P → 0 ≤ C → 1 ≤ D → 0 < Λ →
    (∀ k ≤ max (2*(q+1)+2) M, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ max (2*(q+1)+2) M + 2*j, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(∫ θ in (-Real.pi)..Real.pi,
        cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ)) -
          inverseDirectExpansion q j Λ f‖ ≤
      Λ^(-1/2:ℝ)*A*P*C*D^(2*j+2)*(D^2/Λ)^(q+1) +
        B*P*C*D^(2*j+M)/Λ^M := by
  obtain ⟨A,B,hA,hB,hbound⟩ := full_circle_stationary_expansion q M
  let K := max (2*(q+1)+2) M
  let V : ℝ := 2^K*(inverseStationaryExpr j).cost
  have hV : 0 ≤ V := mul_nonneg (by positivity) (AngularDifferentialExpr.cost_nonneg _)
  refine ⟨Real.sqrt (2*Real.pi)*((2*Real.pi^2)^(q+1)/(q.factorial:ℝ))*A*V,
    B*V, by positivity, mul_nonneg hB hV, ?_⟩
  intro ψ f hψ hf hpψ hpf hψ₀ hψπ P C D Λ hP hC hD hΛ hbψ hbf
  have hs := hψ.mul (inverseStationaryOperator_contDiff j hf)
  have hp : Function.Periodic (fun y => ψ y*inverseStationaryOperator j f y) (2*Real.pi) :=
    hpψ.mul ((inverseStationaryExpr j).apply_periodic hpf)
  have hb := cutoff_inverse_derivative_bound j K hψ hf hP hC hD hbψ hbf
  have hCj : 0 ≤ 2^K*P*(inverseStationaryExpr j).cost*C*D^(2*j) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hP)
        (AngularDifferentialExpr.cost_nonneg _)) hC
    · exact pow_nonneg (zero_le_one.trans hD) _
  have h := hbound hs hp hΛ hCj hD hb
  rw [cutoff_inverse_expansion_eq q j hΛ hψ hf hψ₀ hψπ] at h
  apply h.trans_eq
  rw [mul_assoc, stationary_remainder_factor, quadratic_scale_half hΛ]
  dsimp [V]
  simp only [pow_add]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryScales
section
namespace OAI
namespace PlanarFalconer
theorem stationary_half_cancel {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ^(1/2:ℝ)*Λ^(-1/2:ℝ) = 1 := by
  rw [← Real.rpow_add hΛ]
  norm_num
theorem inverse_local_remainder_factor (q j : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (A P C D : ℝ) :
    (Λ^(1/2:ℝ)*(Λ⁻¹)^j) *
      (Λ^(-1/2:ℝ)*A*P*C*D^(2*j+2)*(D^2/Λ)^(q+1)) =
        A*P*C*D^2*(D^2/Λ)^(q+1+j) := by
  calc
    _ = (Λ^(1/2:ℝ)*Λ^(-1/2:ℝ)) *
        (A*P*C*D^2*((Λ⁻¹)^j*D^(2*j))*(D^2/Λ)^(q+1)) := by
      rw [pow_add D (2*j) 2]; ring
    _ = A*P*C*D^2*(D^2/Λ)^(q+1+j) := by
      rw [stationary_half_cancel hΛ]
      simp only [div_pow, pow_add, pow_mul]
      ring
theorem inverse_nonstationary_remainder_factor (j J : ℕ) (Λ B P C D : ℝ) :
    (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * (B*P*C*D^(2*j+2*J)/Λ^(2*J)) =
      B*P*C*(D^2/Λ)^j*(D^2/Λ)^J*(Λ^(1/2:ℝ)*(Λ^J)⁻¹) := by
  simp only [div_pow, pow_add, pow_mul]
  ring
theorem inverse_nonstationary_remainder_bound (j J : ℕ) (hJ : 1 ≤ J)
    {Λ B P C D : ℝ} (hΛ : 1 ≤ Λ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hratio : D^2/Λ ≤ 1) :
    (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * (B*P*C*D^(2*j+2*J)/Λ^(2*J)) ≤
      B*P*C*D^2*(D^2/Λ)^J := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hr0 : 0 ≤ D^2/Λ := by positivity
  have hrj : (D^2/Λ)^j ≤ 1 := pow_le_one₀ hr0 hratio
  have hh : Λ^(1/2:ℝ)*(Λ^J)⁻¹ ≤ 1 := by
    calc
      _ ≤ Λ^(1/2:ℝ)*Λ^(-1/2:ℝ) :=
        mul_le_mul_of_nonneg_left (angular_even_decay_half hΛ hJ) (by positivity)
      _ = 1 := stationary_half_cancel hΛp
  have hD2 : 1 ≤ D^2 := one_le_pow₀ hD
  rw [inverse_nonstationary_remainder_factor]
  calc
    _ ≤ B*P*C*1*(D^2/Λ)^J*1 := by gcongr
    _ ≤ B*P*C*D^2*(D^2/Λ)^J := by
      simp only [mul_one]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hD2) (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryWeighted
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseStationaryWeight (Λ : ℝ) (j : ℕ) : ℝ :=
  Λ^(1/2:ℝ)*(Λ⁻¹)^j
theorem inverseStationaryWeight_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (j : ℕ) :
    0 ≤ inverseStationaryWeight Λ j := by
  unfold inverseStationaryWeight
  positivity
theorem cutoff_inverse_weighted_remainder (n j : ℕ) (hj : j ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {P C D Λ : ℝ}, 0 ≤ P → 0 ≤ C → 1 ≤ D → 1 ≤ Λ → D^2/Λ ≤ 1 →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖(inverseStationaryWeight Λ j:ℂ) *
      ((∫ θ in (-Real.pi)..Real.pi,
        cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ)) -
          inverseDirectExpansion (n-j) j Λ f)‖ ≤
        A*P*C*D^2*(D^2/Λ)^(n+1) := by
  obtain ⟨A,B,hA,hB,hh⟩ := cutoff_inverse_raw_remainder (n-j) j (2*(n+1))
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro ψ f hψ hf hpψ hpf hψ₀ hψπ P C D Λ hP hC hD hΛ hr hbψ hbf
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hk : max (2*(n-j+1)+2) (2*(n+1)) + 2*j ≤ 4*(n+1)+2 := by omega
  have h := hh hψ hf hpψ hpf hψ₀ hψπ hP hC hD hΛp
    (fun k hk' => hbψ k (by omega)) (fun k hk' => hbf k (hk'.trans hk))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inverseStationaryWeight_nonneg hΛp.le j)]
  apply (mul_le_mul_of_nonneg_left h (inverseStationaryWeight_nonneg hΛp.le j)).trans
  rw [mul_add]
  change (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * _ + (Λ^(1/2:ℝ)*(Λ⁻¹)^j) * _ ≤ _
  rw [inverse_local_remainder_factor _ _ hΛp]
  have he : n-j+1+j = n+1 := by omega
  rw [he]
  have hn := inverse_nonstationary_remainder_bound j (n+1) (by omega)
    hΛ hB hP hC hD hr
  calc
    _ ≤ A*P*C*D^2*(D^2/Λ)^(n+1) + B*P*C*D^2*(D^2/Λ)^(n+1) :=
      add_le_add (le_refl _) hn
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseCircleAssembly
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseCircleIntegral (n : ℕ) (Λ : ℝ) (ψ f : ℝ → ℂ) : ℂ :=
  ((Λ^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j *
    ∫ θ in (-Real.pi)..Real.pi,
      cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ)
theorem inverseCircleIntegral_weighted (n : ℕ) (Λ : ℝ) (ψ f : ℝ → ℂ) :
    inverseCircleIntegral n Λ ψ f =
      ∑ j ∈ Finset.range (n+1), (inverseStationaryWeight Λ j:ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ) := by
  simp [inverseCircleIntegral, inverseStationaryWeight, Finset.mul_sum, mul_assoc]
theorem weighted_inverse_expansions_cancel (n : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    (∑ j ∈ Finset.range (n+1), (inverseStationaryWeight Λ j:ℂ) *
      inverseDirectExpansion (n-j) j Λ f) = Complex.exp (Complex.I*(Λ:ℂ))*f 0 := by
  have hhalf : ((Λ^(1/2:ℝ):ℝ):ℂ)*((Λ^(-1/2:ℝ):ℝ):ℂ) = 1 := by
    exact_mod_cast stationary_half_cancel hΛ
  conv_rhs => rw [← inverseStationaryOperator_triangle_reverse n ((Λ⁻¹:ℝ):ℂ) hf 0]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : n-j+1 = n+1-j := by omega
  simp only [inverseStationaryWeight, Complex.ofReal_mul, Complex.ofReal_pow,
    inverseDirectExpansion, he]
  calc
    _ = Complex.exp (Complex.I*(Λ:ℂ)) *
        (((Λ^(1/2:ℝ):ℝ):ℂ)*((Λ^(-1/2:ℝ):ℝ):ℂ)) *
          (((Λ⁻¹:ℝ):ℂ)^j * ∑ h ∈ Finset.range (n+1-j),
            ((Λ⁻¹:ℝ):ℂ)^h * directStationaryOperator h (inverseStationaryOperator j f) 0) := by ring
    _ = _ := by simp only [hhalf, mul_one, Finset.mul_sum, pow_add, mul_assoc]
theorem inverse_circle_ratio_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {P C D Λ : ℝ}, 0 ≤ P → 0 ≤ C → 1 ≤ D → 1 ≤ Λ → D^2/Λ ≤ 1 →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖inverseCircleIntegral n Λ ψ f - Complex.exp (Complex.I*(Λ:ℂ))*f 0‖ ≤
      A*P*C*D^2*(D^2/Λ)^(n+1) := by
  choose A hA hbound using fun j : ℕ =>
    cutoff_inverse_weighted_remainder n (min j n) (min_le_right _ _)
  refine ⟨∑ j ∈ Finset.range (n+1), A j, Finset.sum_nonneg (fun j _ => hA j), ?_⟩
  intro ψ f hψ hf hpψ hpf hψ₀ hψπ P C D Λ hP hC hD hΛ hr hbψ hbf
  rw [inverseCircleIntegral_weighted,
    ← weighted_inverse_expansions_cancel n (zero_lt_one.trans_le hΛ) hf,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), A j*P*C*D^2*(D^2/Λ)^(n+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simpa only [min_eq_left hj'] using
        hbound j hψ hf hpψ hpf hψ₀ hψπ hP hC hD hΛ hr hbψ hbf
    _ = _ := by simp only [Finset.sum_mul]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseCirclePower
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem inverse_circle_stationary_power {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ P C : ℝ, 0 ≤ P → 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ψ =ᶠ[𝓝 0] (fun _ => 1) → ψ =ᶠ[𝓝 Real.pi] (fun _ => 0) →
    ∀ {D Λ : ℝ}, 1 ≤ D → ((2:ℝ)^N)^(c*sig) ≤ Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖Complex.exp (Complex.I*(Λ:ℂ))*f 0 - inverseCircleIntegral n Λ ψ f‖ ≤
      ((2:ℝ)^N)^(-T) := by
  have hcs : 0 < c*sig := mul_pos hc hsig
  obtain ⟨n, hn⟩ := exists_nat_gt ((T+3+2*sig)/(c*sig))
  have hn' : T+3+2*sig < (n:ℝ)*(c*sig) := (div_lt_iff₀ hcs).mp hn
  have hexp : 2+2*sig-c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  obtain ⟨A,hA,hbound⟩ := inverse_circle_ratio_remainder n
  refine ⟨n, ?_⟩
  intro P C hP hC
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ)<1) (A*P*C)
  refine ⟨N₀, ?_⟩
  intro N hN ψ f hψ hf hpψ hpf hψ₀ hψπ D Λ hD hlower hupper hratio hbψ hbf
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hΛ : 1 ≤ Λ := (Real.one_le_rpow hR hcs.le).trans hlower
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hr : D^2/Λ ≤ 1 := hratio.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hR (by nlinarith))
  have hpow : D^2*(D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) :=
    (stationary_slack_power hR (zero_le_one.trans hD) hΛp hupper hratio (n+1)).trans
      (Real.rpow_le_rpow_of_exponent_le hR hexp)
  have hconst : A*P*C ≤ (2:ℝ)^N := by simpa using hN₀ N hN
  rw [norm_sub_rev]
  apply (hbound hψ hf hpψ hpf hψ₀ hψπ hP hC hD hΛ hr hbψ hbf).trans
  calc
    _ = (A*P*C)*(D^2*(D^2/Λ)^(n+1)) := by ring
    _ ≤ (2:ℝ)^N*((2:ℝ)^N)^(-T-1) :=
      mul_le_mul hconst hpow (by positivity) hRp.le
    _ = _ := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedCircleIntegral
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem rotated_circle_integral (Λ θ₀ : ℝ) {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) =
      ∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ*f (θ+θ₀) := by
  let G : ℝ → ℂ := fun θ => cosineOscillator Λ θ*f (θ+θ₀)
  have hG : Function.Periodic G (2*Real.pi) := by
    intro θ
    have he : θ+2*Real.pi+θ₀ = (θ+θ₀)+2*Real.pi := by ring
    simp only [G,cosineOscillator_periodic Λ θ,he,hp (θ+θ₀)]
  have he : (fun θ => cosineOscillator Λ (θ-θ₀)*f θ) = fun θ => G (θ-θ₀) := by
    funext θ
    simp only [G, sub_add_cancel]
  rw [he,intervalIntegral.integral_comp_sub_right]
  have hh := hG.intervalIntegral_add_eq (-Real.pi-θ₀) (-Real.pi)
  have ha : -Real.pi-θ₀+2*Real.pi = Real.pi-θ₀ := by ring
  have hb : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [ha,hb] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedInverseCircle
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def rotatedInverseCircleIntegral (n : ℕ) (Λ θ₀ : ℝ)
    (ψ f : ℝ → ℂ) : ℂ :=
  ((Λ^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j *
    ∫ θ in (-Real.pi)..Real.pi,
      cosineOscillator Λ (θ-θ₀) * (ψ θ * inverseStationaryOperator j f θ)
theorem rotatedInverseCircleIntegral_eq (n : ℕ) (Λ θ₀ : ℝ) {ψ f : ℝ → ℂ}
    (hpψ : Function.Periodic ψ (2*Real.pi)) (hpf : Function.Periodic f (2*Real.pi)) :
    rotatedInverseCircleIntegral n Λ θ₀ ψ f =
      inverseCircleIntegral n Λ (fun θ => ψ (θ+θ₀)) (fun θ => f (θ+θ₀)) := by
  unfold rotatedInverseCircleIntegral inverseCircleIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hp : Function.Periodic (fun θ => ψ θ * inverseStationaryOperator j f θ) (2*Real.pi) :=
    hpψ.mul ((inverseStationaryExpr j).apply_periodic hpf)
  rw [rotated_circle_integral Λ θ₀ hp]
  simp only [inverseStationaryOperator, AngularDifferentialExpr.apply_shift]
theorem shifted_periodic {f : ℝ → ℂ} {a : ℝ} (hf : Function.Periodic f a) (b : ℝ) :
    Function.Periodic (fun x => f (x+b)) a := by
  intro x
  change f (x+a+b) = f (x+b)
  rw [show x+a+b = (x+b)+a by ring, hf]
theorem shifted_germ {f g : ℝ → ℂ} {a b : ℝ} (h : f =ᶠ[𝓝 (a+b)] g) :
    (fun x => f (x+b)) =ᶠ[𝓝 a] (fun x => g (x+b)) := by
  exact h.comp_tendsto
    ((show Continuous (fun x : ℝ => x+b) from continuous_id.add continuous_const).continuousAt)
theorem rotated_inverse_circle_power {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ P C : ℝ, 0 ≤ P → 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ψ f : ℝ → ℂ}, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ f →
    Function.Periodic ψ (2*Real.pi) → Function.Periodic f (2*Real.pi) →
    ∀ θ₀ : ℝ, ψ =ᶠ[𝓝 θ₀] (fun _ => 1) → ψ =ᶠ[𝓝 (θ₀+Real.pi)] (fun _ => 0) →
    ∀ {D Λ : ℝ}, 1 ≤ D → ((2:ℝ)^N)^(c*sig) ≤ Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ P) →
    (∀ k ≤ 4*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖Complex.exp (Complex.I*(Λ:ℂ))*f θ₀ - rotatedInverseCircleIntegral n Λ θ₀ ψ f‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := inverse_circle_stationary_power (T := T) hc hsig
  refine ⟨n, ?_⟩
  intro P C hP hC
  obtain ⟨N₀,hN₀⟩ := hn P C hP hC
  refine ⟨N₀, ?_⟩
  intro N hN ψ f hψ hf hpψ hpf θ₀ hψ₀ hψπ D Λ hD hlower hupper hratio hbψ hbf
  have hzero : (fun θ => ψ (θ+θ₀)) =ᶠ[𝓝 0] (fun _ => 1) :=
    shifted_germ (a := 0) (b := θ₀) (f := ψ) (g := fun _ => 1) (by simpa using hψ₀)
  have hpi : (fun θ => ψ (θ+θ₀)) =ᶠ[𝓝 Real.pi] (fun _ => 0) :=
    shifted_germ (a := Real.pi) (b := θ₀) (f := ψ) (g := fun _ => 0)
      (by simpa only [add_comm] using hψπ)
  rw [rotatedInverseCircleIntegral_eq n Λ θ₀ hpψ hpf]
  simpa only [zero_add] using hN₀ N hN
    (ψ := fun θ => ψ (θ+θ₀)) (f := fun θ => f (θ+θ₀))
    (hψ.comp (contDiff_id.add contDiff_const)) (hf.comp (contDiff_id.add contDiff_const))
    (shifted_periodic hpψ θ₀) (shifted_periodic hpf θ₀) hzero hpi
    hD hlower hupper hratio
    (fun k hk x => by rw [iteratedDeriv_comp_add_const]; exact hbψ k hk _)
    (fun k hk x => by rw [iteratedDeriv_comp_add_const]; exact hbf k hk _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseCircleArcLength
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
theorem periodic_sourceAngle_complex {f : ℝ → ℂ}
    (hf : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    f (sourceAngle (sourceUnitDirection θ)) = f θ := by
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := hf.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm, add_comm] using hp θ
public noncomputable def inverseCircleOperator (j : ℕ) (b : UnitCircle → ℂ) : UnitCircle → ℂ :=
  fun dir => inverseStationaryOperator j (fun θ => b (sourceUnitDirection θ)) (sourceAngle dir)
theorem inverseCircleOperator_comp (j : ℕ) (b : UnitCircle → ℂ) (θ : ℝ) :
    inverseCircleOperator j b (sourceUnitDirection θ) =
      inverseStationaryOperator j (fun φ => b (sourceUnitDirection φ)) θ := by
  have hp : Function.Periodic (fun φ => b (sourceUnitDirection φ)) (2*Real.pi) :=
    fun φ => congrArg b (sourceUnitDirection_periodic φ)
  exact periodic_sourceAngle_complex ((inverseStationaryExpr j).apply_periodic hp) θ
theorem circle_measurable_of_angular {b : UnitCircle → ℂ}
    (hb : Continuous (fun θ => b (sourceUnitDirection θ))) : Measurable b := by
  have he : b = (fun θ => b (sourceUnitDirection θ)) ∘ sourceAngle := by
    funext dir
    simp [sourceUnitDirection_sourceAngle]
  rw [he]
  exact hb.measurable.comp measurable_sourceAngle
theorem inverseCircleOperator_measurable (j : ℕ) {b : UnitCircle → ℂ}
    (hb : ContDiff ℝ ∞ (fun θ => b (sourceUnitDirection θ))) :
    Measurable (inverseCircleOperator j b) :=
  (inverseStationaryOperator_contDiff j hb).continuous.measurable.comp measurable_sourceAngle
theorem inner_sourceDirection (θ φ : ℝ) :
    inner ℝ (sourceDirection θ) (sourceDirection φ) = Real.cos (θ-φ) := by
  unfold sourceDirection
  rw [LinearIsometryEquiv.inner_map_map]
  simp [Complex.inner, Real.cos_sub, -Complex.ofReal_cos, -Complex.ofReal_sin, mul_comm]
public noncomputable def sourceInverseCircleIntegral (n : ℕ) (r : ℝ) (Δ : Plane)
    (ψ b : UnitCircle → ℂ) : ℂ :=
  (((r*‖Δ‖)^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1), (((r*‖Δ‖)⁻¹:ℝ):ℂ)^j *
    ∫ dir, Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (dir:Plane) Δ:ℂ)) *
      (ψ dir * inverseCircleOperator j b dir) ∂sourceArcLength
theorem sourceInverseCircleIntegral_eq (n : ℕ) (r θ₀ : ℝ) {Δ : Plane}
    (hΔ : Δ = ‖Δ‖ • sourceDirection θ₀) {ψ b : UnitCircle → ℂ}
    (hψ : Continuous (fun θ => ψ (sourceUnitDirection θ)))
    (hb : ContDiff ℝ ∞ (fun θ => b (sourceUnitDirection θ))) :
    sourceInverseCircleIntegral n r Δ ψ b =
      rotatedInverseCircleIntegral n (r*‖Δ‖) θ₀
        (fun θ => ψ (sourceUnitDirection θ)) (fun θ => b (sourceUnitDirection θ)) := by
  unfold sourceInverseCircleIntegral rotatedInverseCircleIntegral
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hmeas : Measurable (fun dir : UnitCircle =>
      Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (dir:Plane) Δ:ℂ)) *
        (ψ dir * inverseCircleOperator j b dir)) := by
    apply Measurable.mul
    · (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; have := @OAI.PlanarFalconer.measurable_sourceAngle; fun_prop)
    · exact (circle_measurable_of_angular hψ).mul (inverseCircleOperator_measurable j hb)
  rw [sourceArcLength_integral_period hmeas.aestronglyMeasurable]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [inverseCircleOperator_comp]
  congr 1
  have he : inner ℝ (sourceDirection θ) Δ = ‖Δ‖*Real.cos (θ-θ₀) := by
    calc
      _ = inner ℝ (sourceDirection θ) (‖Δ‖ • sourceDirection θ₀) :=
        congrArg (inner ℝ (sourceDirection θ)) hΔ
      _ = _ := by rw [inner_smul_right, inner_sourceDirection]
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection θ) Δ:ℂ)) = _
  rw [he]
  simp only [cosineOscillator, Complex.ofReal_mul]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ReciprocalSineBounds
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
theorem reciprocal_sine_germ_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ → ℝ), ContDiff ℝ ∞ q →
      ∀ η, 0 < η → η ≤ 1 → ∀ x, η ≤ |Real.sin x| →
      (fun y => q y * Real.sin y) =ᶠ[𝓝 x] (fun _ => 1) →
      |iteratedDeriv n q x| ≤ C * η⁻¹^(n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro q hq η hη hη1 x hx he
      have heq := he.eq_of_nhds
      have hs : Real.sin x ≠ 0 := by intro hz; simp [hz] at hx; linarith
      have hqv : q x = (Real.sin x)⁻¹ := by
        calc
          q x = q x * Real.sin x * (Real.sin x)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
          _ = (Real.sin x)⁻¹ := by rw [heq, one_mul]
      simp only [iteratedDeriv_zero, hqv, abs_inv, Nat.zero_add, pow_one, one_mul]
      exact inv_le_inv₀ (lt_of_lt_of_le hη hx) hη |>.mpr hx
    | succ n =>
      classical
      let B : ℕ → ℝ := fun k => if hk : k < n+1 then (ih k hk).choose else 0
      have hB0 (k : ℕ) : 0 ≤ B k := by
        dsimp [B]
        split_ifs with hk
        · exact (ih k hk).choose_spec.1
        · exact le_rfl
      let C := ∑ k ∈ Finset.range (n+1), ((n+1).choose k : ℝ) * B k
      have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hB0 k))
      refine ⟨C, hC, ?_⟩
      intro q hq η hη hη1 x hx he
      have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
      have hqfin : ContDiffAt ℝ (n+1 : ℕ) q x :=
        (hq.of_le (WithTop.coe_le_coe.mpr (show ((n+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
      have hsfin : ContDiffAt ℝ (n+1 : ℕ) Real.sin x := Real.contDiff_sin.contDiffAt
      have hid := he.iteratedDeriv_eq (n+1)
      rw [iteratedDeriv_fun_mul hqfin hsfin, Finset.sum_range_succ] at hid
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero, iteratedDeriv_const, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, ↓reduceIte] at hid
      have hlast : iteratedDeriv (n+1) q x * Real.sin x =
          -(∑ k ∈ Finset.range (n+1),
            ((n+1).choose k : ℝ) * iteratedDeriv k q x * iteratedDeriv (n+1-k) Real.sin x) := by
        linarith
      have hsum : |iteratedDeriv (n+1) q x| * |Real.sin x| ≤ C * η⁻¹^(n+1) := by
        rw [← abs_mul, hlast, abs_neg]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        change _ ≤ (∑ k ∈ Finset.range (n+1), _) * _
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < n+1 := Finset.mem_range.mp hk
        have hb := (ih k hk').choose_spec.2 q hq η hη hη1 x hx he
        change |iteratedDeriv k q x| ≤ (ih k hk').choose * η⁻¹^(k+1) at hb
        have hbk : |iteratedDeriv k q x| ≤ B k * η⁻¹^(n+1) := by
          have heB : B k = (ih k hk').choose := dif_pos hk'
          rw [heB]
          exact hb.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hηinv (by omega)) (ih k hk').choose_spec.1)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ ((n+1).choose k : ℝ) * (B k * η⁻¹^(n+1)) * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbk (Nat.cast_nonneg _))
              (Real.abs_iteratedDeriv_sin_le_one _ _) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (hB0 k) (pow_nonneg (le_of_lt (inv_pos.mpr hη)) _)))
          _ = _ := by ring
      have hsmall : |iteratedDeriv (n+1) q x| * η ≤ C * η⁻¹^(n+1) :=
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hsum
      have hh := (le_div_iff₀ hη).mpr hsmall
      simpa only [div_eq_mul_inv, pow_succ, mul_assoc] using hh
theorem smoothInverseSine_half_germ {η : ℝ} (hη : 0 < η) {x : ℝ}
    (hx : η ≤ |Real.sin x|) :
    (fun y => smoothInverseSine (η/2) (half_pos hη) y * Real.sin y)
      =ᶠ[𝓝 x] (fun _ => 1) := by
  have hh : η/2 < |Real.sin x| := (half_lt_self hη).trans_le hx
  have he : ∀ᶠ y in 𝓝 x, η/2 < |Real.sin y| :=
    (Real.continuous_sin.abs.continuousAt.eventually (lt_mem_nhds hh))
  filter_upwards [he] with y hy
  simpa only [mul_comm] using smoothInverseSine_eq (half_pos hη) hy.le
theorem smoothInverseSine_half_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η (hη : 0 < η), η ≤ 1 → ∀ x, η ≤ |Real.sin x| →
      ‖iteratedDeriv n (fun y => (smoothInverseSine (η/2) (half_pos hη) y : ℂ)) x‖ ≤
        C * η⁻¹^(n+1) := by
  obtain ⟨C,hC,hb⟩ := reciprocal_sine_germ_derivatives n
  refine ⟨C,hC,?_⟩
  intro η hη hη1 x hx
  rw [iteratedDeriv_ofReal (smoothInverseSine_contDiff _ _), Complex.norm_real, Real.norm_eq_abs]
  exact hb _ (smoothInverseSine_contDiff _ _) η hη hη1 x hx (smoothInverseSine_half_germ hη hx)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ScaledAngularTransport
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def scaledAngularTransportCost (Q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, m => ∑ k ∈ Finset.range (m+2),
      ((m+1).choose k : ℝ) * Q k * scaledAngularTransportCost Q n (m+1-k)
theorem scaledAngularTransportCost_nonneg {Q : ℕ → ℝ} (hQ : ∀ k, 0 ≤ Q k)
    (n m : ℕ) : 0 ≤ scaledAngularTransportCost Q n m := by
  induction n generalizing m with
  | zero => exact zero_le_one
  | succ n ih =>
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hQ k)) (ih _))
theorem angularTransportIterate_scaled_bound {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    {Q : ℕ → ℝ} (hQ : ∀ k, 0 ≤ Q k) {C U D : ℝ}
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hD : 0 ≤ D) (n m : ℕ) (x : ℝ)
    (hbq : ∀ k ≤ n+m, ‖iteratedDeriv k q x‖ ≤ Q k * U * D^k)
    (hbf : ∀ k ≤ n+m, ‖iteratedDeriv k f x‖ ≤ C * D^k) :
    ‖iteratedDeriv m (angularTransportIterate q n f) x‖ ≤
      scaledAngularTransportCost Q n m * C * U^n * D^(n+m) := by
  induction n generalizing m with
  | zero => simpa [angularTransportIterate, scaledAngularTransportCost] using hbf m (by omega)
  | succ n ih =>
    have hqn : ContDiffAt ℝ (m+1 : ℕ) q x :=
      (hq.of_le (WithTop.coe_le_coe.mpr (show ((m+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    have hfn : ContDiffAt ℝ (m+1 : ℕ) (angularTransportIterate q n f) x :=
      ((angularTransportIterate_contDiff hq hf n).of_le
        (WithTop.coe_le_coe.mpr (show ((m+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    change ‖iteratedDeriv m (deriv (fun y => q y * angularTransportIterate q n f y)) x‖ ≤ _
    rw [← iteratedDeriv_succ', iteratedDeriv_fun_mul hqn hfn]
    change ‖_‖ ≤ (∑ k ∈ Finset.range (m+2), _) * C * U^(n+1) * D^(n+1+m)
    simp only [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ m+1 := by simp only [Finset.mem_range] at hk; omega
    have hl : n+(m+1-k) ≤ n+1+m := by omega
    have hb := ih (m+1-k) (fun j hj => hbq j (hj.trans hl))
      (fun j hj => hbf j (hj.trans hl))
    simp only [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((m+1).choose k : ℝ) * (Q k * U * D^k) *
          (scaledAngularTransportCost Q n (m+1-k) * C * U^n * D^(n+(m+1-k))) := by
        apply mul_le_mul_of_nonneg
        · exact mul_le_mul_of_nonneg_left (hbq k (by omega)) (Nat.cast_nonneg _)
        · exact hb
        · exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
        · exact mul_nonneg
            (mul_nonneg (mul_nonneg (scaledAngularTransportCost_nonneg hQ _ _) hC)
              (pow_nonneg hU _)) (pow_nonneg hD _)
      _ = _ := by
        have he : k+(n+(m+1-k)) = n+1+m := by omega
        rw [pow_succ]
        calc
          _ = ((m+1).choose k : ℝ) * Q k * scaledAngularTransportCost Q n (m+1-k) *
              C * (U^n * U) * (D^k * D^(n+(m+1-k))) := by ring
          _ = _ := by rw [← pow_add, he]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScaleUniformNonstationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
theorem angular_nonstationary_scale_uniform {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ η, 0 < η → η ≤ 1 →
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ Icc a b →
    (∀ x ∈ tsupport f, η ≤ |Real.sin x|) →
    ∀ {C D Λ : ℝ}, 0 ≤ C → η⁻¹ ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x ∈ tsupport f, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ ≤ A*C*(D/(Λ*η))^n := by
  choose Q hQ hbQ using smoothInverseSine_half_derivatives
  let B := scaledAngularTransportCost Q n 0
  have hB : 0 ≤ B := scaledAngularTransportCost_nonneg hQ n 0
  refine ⟨B*(b-a), mul_nonneg hB (sub_nonneg.mpr hab), ?_⟩
  intro η hη hη1 f hf hs haway C D Λ hC hD hΛ hb
  let q : ℝ → ℂ := fun x => (smoothInverseSine (η/2) (half_pos hη) x : ℂ)
  have hq : ContDiff ℝ ∞ q :=
    Complex.ofRealCLM.contDiff.comp (smoothInverseSine_contDiff _ _)
  have hD0 : 0 ≤ D := (le_of_lt (inv_pos.mpr hη)).trans hD
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hqs : ∀ x ∈ tsupport f, (Real.sin x : ℂ)*q x = 1 := by
    intro x hx
    have hh := (smoothInverseSine_half_germ hη (haway x hx)).eq_of_nhds
    dsimp [q]
    exact_mod_cast (show Real.sin x * smoothInverseSine (η/2) (half_pos hη) x = 1 by
      simpa only [mul_comm] using hh)
  have hit := angularTransportIterate_contDiff hq hf n
  have hist : tsupport (angularTransportIterate q n f) ⊆ Icc a b :=
    (angularTransportIterate_support q f n).trans hs
  have hib : ∀ x, ‖angularTransportIterate q n f x‖ ≤ B*C*η⁻¹^n*D^n := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hbq : ∀ k ≤ n+0, ‖iteratedDeriv k q x‖ ≤ Q k * η⁻¹ * D^k := by
        intro k hk
        calc
          _ ≤ Q k * η⁻¹^(k+1) := hbQ k η hη hη1 x (haway x hx)
          _ = Q k * η⁻¹ * η⁻¹^k := by rw [pow_succ]; ring
          _ ≤ Q k * η⁻¹ * D^k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hη)) hD k)
            (mul_nonneg (hQ k) (le_of_lt (inv_pos.mpr hη)))
      simpa only [iteratedDeriv_zero, Nat.add_zero] using
        angularTransportIterate_scaled_bound hq hf hQ hC (le_of_lt (inv_pos.mpr hη))
          hD0 n 0 x hbq (fun k hk => hb k (by simpa using hk) x hx)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hh => hx (angularTransportIterate_support q f n hh)), norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hB hC) (pow_nonneg (le_of_lt (inv_pos.mpr hη)) _))
        (pow_nonneg hD0 _)
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hist hit
  have hsφ : tsupport (φ : ℝ → ℂ) ⊆ Icc a b := by simpa [hφ] using hist
  have hbφ : ∀ x, ‖iteratedDeriv 0 (φ : ℝ → ℂ) x‖ ≤ B*C*η⁻¹^n*D^n := by
    simpa [hφ] using hib
  have hL := compact_derivative_integral_bound φ hab hsφ 0 hbφ
  simp only [iteratedDeriv_zero] at hL
  have hφ' : ∀ x, φ x = angularTransportIterate q n f x := congrFun hφ
  simp only [hφ'] at hL
  have hi : ‖∫ x : ℝ, cosineOscillator Λ x * angularTransportIterate q n f x‖ ≤
      (B*C*η⁻¹^n*D^n)*(b-a) := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_mul, cosineOscillator_norm, one_mul] using hL
  rw [angularTransportIterate_integral hq hf hc hqs Λ n, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ] at hi
  have hh := (le_div_iff₀ (pow_pos hΛ n)).mpr (show
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ * Λ^n ≤ (B*C*η⁻¹^n*D^n)*(b-a) by
      simpa only [mul_comm (Λ^n)] using hi)
  apply hh.trans_eq
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SelectedBinAmplitude
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem complex_mul_derivative_scale {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C B D E : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (j : ℕ) (x : ℝ)
    (hbf : ∀ k ≤ j, ‖iteratedDeriv k f x‖ ≤ C*D^k)
    (hbg : ∀ k ≤ j, ‖iteratedDeriv k g x‖ ≤ B*E^k) :
    ‖iteratedDeriv j (fun y => f y*g y) x‖ ≤ C*B*(D+E)^j := by
  have hf' : ContDiffAt ℝ j f x :=
    (hf.of_le (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  have hg' : ContDiffAt ℝ j g x :=
    (hg.of_le (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  rw [iteratedDeriv_fun_mul hf' hg', add_pow, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (j.choose k : ℝ) * (C*D^k) * (B*E^(j-k)) := by
      exact mul_le_mul_of_nonneg
        (mul_le_mul_of_nonneg le_rfl (hbf k hk') (Nat.cast_nonneg _)
          (mul_nonneg hC (pow_nonneg hD _)))
        (hbg (j-k) (Nat.sub_le _ _))
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (mul_nonneg hB (pow_nonneg hE _))
    _ = _ := by ring
public noncomputable def selectedBinAmplitude (δ : ℝ) (S : Finset ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun θ => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ : ℝ) : ℂ)*f θ
theorem selectedBinAmplitude_contDiff (δ : ℝ) (S : Finset ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (selectedBinAmplitude δ S f) :=
  (Complex.ofRealCLM.contDiff.comp
    (ContDiff.sum (fun k _ => periodicAngularBin_contDiff _ k))).mul hf
theorem selectedBinAmplitude_derivatives (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, 0 < δ → δ ≤ 2*Real.pi → ∀ S : Finset ℕ,
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {C D : ℝ}, 0 ≤ C → 0 ≤ D →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (selectedBinAmplitude δ S f) x‖ ≤
      A*C*(max D δ⁻¹)^j := by
  choose Q hQ hbQ using selectedAngularBins_scale_derivatives
  let B := ∑ j ∈ Finset.range (n+1), Q j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hQ j)
  refine ⟨B*2^n, by positivity, ?_⟩
  intro δ hδ hcap S f hf C D hC hD hb j hj x
  let g : ℝ → ℝ := fun θ => ∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ
  have hg : ContDiff ℝ ∞ g := ContDiff.sum (fun k _ => periodicAngularBin_contDiff _ k)
  have hbg : ∀ k ≤ j, ‖iteratedDeriv k (fun y => (g y : ℂ)) x‖ ≤ B*δ⁻¹^k := by
    intro k hk
    rw [iteratedDeriv_ofReal hg, Complex.norm_real]
    have hQB : Q k ≤ B := Finset.single_le_sum (fun l _ => hQ l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hj)))
    exact (hbQ k δ hδ hcap S x).trans
      (mul_le_mul_of_nonneg_right hQB (by positivity))
  have hm := complex_mul_derivative_scale (Complex.ofRealCLM.contDiff.comp hg) hf
    hB hC (inv_nonneg.mpr hδ.le) hD j x hbg (fun k hk => hb k (hk.trans hj) x)
  apply hm.trans
  have hscale : δ⁻¹+D ≤ 2*max D δ⁻¹ := by
    have h1 := le_max_left D δ⁻¹
    have h2 := le_max_right D δ⁻¹
    linarith
  calc
    _ ≤ B*C*(2*max D δ⁻¹)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hscale j) (mul_nonneg hB hC)
    _ = (B*2^j)*C*(max D δ⁻¹)^j := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hD.trans (le_max_left _ _)) _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hB) hC
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphDirectionStability
section
namespace OAI
namespace PlanarFalconer
open Set Metric
 theorem normalized_vector_dist_le (u v : Plane) (hu : u ≠ 0) (hv : v ≠ 0) :
    dist (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ≤ 2*dist u v/‖u‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hid : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u-v) + (‖u‖⁻¹-‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have hcoeff : |‖u‖⁻¹-‖v‖⁻¹| * ‖v‖ = |‖v‖-‖u‖|/‖u‖ := by
    rw [show ‖u‖⁻¹-‖v‖⁻¹ = (‖v‖-‖u‖)/(‖u‖*‖v‖) by
      field_simp [ne_of_gt hu0, ne_of_gt hv0],
      abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hv0]
    field_simp [ne_of_gt hu0, ne_of_gt hv0]
  rw [dist_eq_norm, hid]
  calc
    _ ≤ ‖‖u‖⁻¹ • (u-v)‖ + ‖(‖u‖⁻¹-‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u-v‖/‖u‖ + |‖v‖-‖u‖|/‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hu0), hcoeff]
      ring
    _ ≤ ‖u-v‖/‖u‖ + ‖u-v‖/‖u‖ := by
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ hu0.le
      simpa only [norm_sub_rev] using abs_norm_sub_norm_le v u
    _ = _ := by rw [dist_eq_norm]; ring
 theorem endpoint_direction_dist_le {x y c d : Plane} (hxy : y ≠ x) (hcd : d ≠ c) :
    dist (sourceRadialUnit x y) (sourceRadialUnit c d) ≤
      2*(dist x c + dist y d)/dist x y := by
  change dist (sourceRadialVector x y) (sourceRadialVector c d) ≤ _
  simp only [sourceRadialVector, if_neg hxy, if_neg hcd]
  have hn := normalized_vector_dist_le (y-x) (d-c) (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hcd)
  have hd : dist (y-x) (d-c) ≤ dist x c + dist y d := by
    rw [dist_eq_norm, show (y-x)-(d-c) = (y-d)-(x-c) by abel]
    exact (norm_sub_le _ _).trans_eq (by rw [dist_eq_norm,dist_eq_norm]; ring)
  have he : ‖y-x‖ = dist x y := by rw [dist_eq_norm, norm_sub_rev]
  rw [he] at hn ⊢
  exact hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
    (dist_nonneg))
 theorem dyadic_endpoint_direction_dist_le (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {x y : Plane}
    (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) (hxy : y ≠ x)
    (hc : Q.center ≠ P.center) :
    dist (sourceRadialUnit x y) (sourceRadialUnit P.center Q.center) ≤
      4*(P.side+Q.side)/dist x y := by
  apply (endpoint_direction_dist_le hxy hc).trans
  have h1 := P.dist_le hP.le hx (P.center_mem hP)
  have h2 := Q.dist_le hQ.le hy (Q.center_mem hQ)
  apply div_le_div_of_nonneg_right _ dist_nonneg
  linarith
 theorem excluded_direction_separation {actual center dir : UnitCircle} {δ ε K : ℝ}
    (hmove : dist actual center ≤ ε) (hexcluded : K*δ ≤ dist center dir) :
    K*δ-ε ≤ dist actual dir := by
  have htri := dist_triangle center actual dir
  rw [dist_comm center actual] at htri
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.InactiveBinGeometry
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
open Set Metric
open scoped ContDiff Topology
public def AngularBinActive (n j : ℕ) (e : UnitCircle) (radius : ℝ) : Prop :=
  ∃ dir ∈ tsupport (circleAngularBin n j), dist e dir < radius
public noncomputable def inactiveAngularLabels (n : ℕ) (e : UnitCircle) (radius : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun j => ¬ AngularBinActive n j e radius)
theorem inactiveAngularLabels_separation (n : ℕ) (e : UnitCircle) (radius : ℝ)
    {j : ℕ} (hj : j ∈ inactiveAngularLabels n e radius)
    {dir : UnitCircle} (hd : dir ∈ tsupport (circleAngularBin n j)) :
    radius ≤ dist e dir := by
  classical
  exact le_of_not_gt (fun hh => (Finset.mem_filter.mp hj).2 ⟨dir,hd,hh⟩)
theorem inactive_angular_sum_support (n : ℕ) (e : UnitCircle) (radius : ℝ) :
    tsupport (fun θ => ∑ j ∈ inactiveAngularLabels n e radius, periodicAngularBin n j θ) ⊆
      {θ | radius ≤ dist e (sourceUnitDirection θ)} := by
  apply closure_minimal
  · intro θ hθ
    by_contra hh
    apply hθ
    apply Finset.sum_eq_zero
    intro j hj
    by_contra hj0
    have hmem : sourceUnitDirection θ ∈ tsupport (circleAngularBin n j) := by
      apply subset_closure
      simpa only [Function.mem_support, circleAngularBin_comp] using hj0
    exact hh (inactiveAngularLabels_separation n e radius hj hmem)
  · exact isClosed_le continuous_const (continuous_const.dist continuous_sourceUnitDirection)
theorem sourceUnitDirection_dist_sq (θ φ : ℝ) :
    dist (sourceUnitDirection θ) (sourceUnitDirection φ)^2 = 2-2*Real.cos (θ-φ) := by
  change dist (sourceDirection θ) (sourceDirection φ)^2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_sourceDirection, norm_sourceDirection, inner_sourceDirection]
  ring
theorem sine_separation_of_forward_chord {θ φ δ : ℝ} (hδ : 0 ≤ δ)
    (hcos : 0 ≤ Real.cos (θ-φ))
    (hd : 2*δ ≤ dist (sourceUnitDirection θ) (sourceUnitDirection φ)) :
    δ ≤ |Real.sin (θ-φ)| := by
  have he := sourceUnitDirection_dist_sq θ φ
  have htrig := Real.sin_sq_add_cos_sq (θ-φ)
  have hc := Real.cos_le_one (θ-φ)
  have hsq := sq_le_sq₀ (by positivity : 0 ≤ 2*δ) dist_nonneg |>.mpr hd
  have hprod : 0 ≤ Real.cos (θ-φ)*(1-Real.cos (θ-φ)) := mul_nonneg hcos (sub_nonneg.mpr hc)
  have habs := sq_abs (Real.sin (θ-φ))
  nlinarith [abs_nonneg (Real.sin (θ-φ))]
theorem inactive_bin_sine_separation {δ φ : ℝ} (hδ : 0 < δ) (e : UnitCircle)
    (hmove : dist (sourceUnitDirection φ) e ≤ δ) {w f : ℝ → ℂ}
    (hcone : ∀ θ ∈ tsupport w, 0 ≤ Real.cos (θ-φ))
    {θ : ℝ}
    (hθ : θ ∈ tsupport (fun y => w y * selectedBinAmplitude δ
      (inactiveAngularLabels (angularBinCount δ) e (3*δ)) f y)) :
    δ ≤ |Real.sin (θ-φ)| := by
  have hw : θ ∈ tsupport w := tsupport_mul_subset_left hθ
  have hs : θ ∈ tsupport (fun y => ∑ j ∈ inactiveAngularLabels (angularBinCount δ) e (3*δ),
      periodicAngularBin (angularBinCount δ) j y) := by
    have hb := tsupport_mul_subset_left (tsupport_mul_subset_right hθ)
    apply closure_minimal (s := Function.support (fun y =>
      ((∑ j ∈ inactiveAngularLabels (angularBinCount δ) e (3*δ),
        periodicAngularBin (angularBinCount δ) j y : ℝ) : ℂ)))
      (fun y hy => subset_closure (by simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hy))
      isClosed_closure hb
  have hsep := inactive_angular_sum_support (angularBinCount δ) e (3*δ) hs
  have hchord := excluded_direction_separation (δ := δ) (ε := δ) (K := 3) hmove hsep
  apply sine_separation_of_forward_chord hδ.le (hcone θ hw)
  rw [dist_comm] at hchord
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleRotation
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem periodic_sourceAngle_value {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    f (sourceAngle (sourceUnitDirection θ)) = f θ := by
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := hf.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm, add_comm] using hp θ
public noncomputable def sourceCircleRotate (axis : ℝ) (dir : UnitCircle) : UnitCircle :=
  sourceUnitDirection (sourceAngle dir + axis)
theorem sourceCircleRotate_comp (axis θ : ℝ) :
    sourceCircleRotate axis (sourceUnitDirection θ) = sourceUnitDirection (θ+axis) := by
  exact periodic_sourceAngle_value (f := fun t => sourceUnitDirection (t+axis))
    (fun t => by simpa only [add_right_comm] using sourceUnitDirection_periodic (t+axis)) θ
theorem sourceCircleRotate_dist (axis : ℝ) (dir eta : UnitCircle) :
    dist (sourceCircleRotate axis dir) (sourceCircleRotate axis eta) = dist dir eta := by
  rw [← sourceUnitDirection_sourceAngle dir, ← sourceUnitDirection_sourceAngle eta,
    sourceCircleRotate_comp, sourceCircleRotate_comp]
  have h₁ := sourceUnitDirection_dist_sq (sourceAngle dir+axis) (sourceAngle eta+axis)
  have h₂ := sourceUnitDirection_dist_sq (sourceAngle dir) (sourceAngle eta)
  rw [show sourceAngle dir+axis-(sourceAngle eta+axis) = sourceAngle dir-sourceAngle eta by ring] at h₁
  nlinarith [dist_nonneg (x := sourceUnitDirection (sourceAngle dir+axis))
    (y := sourceUnitDirection (sourceAngle eta+axis)),
    dist_nonneg (x := sourceUnitDirection (sourceAngle dir)) (y := sourceUnitDirection (sourceAngle eta))]
theorem sourceCircleRotate_isometry (axis : ℝ) : Isometry (sourceCircleRotate axis) :=
  Isometry.of_dist_eq (sourceCircleRotate_dist axis)
theorem sourceCircleRotate_add (a b : ℝ) (dir : UnitCircle) :
    sourceCircleRotate a (sourceCircleRotate b dir) = sourceCircleRotate (b+a) dir := by
  change sourceCircleRotate a (sourceUnitDirection (sourceAngle dir+b)) = _
  rw [sourceCircleRotate_comp]
  simp only [sourceCircleRotate, add_assoc]
@[simp] theorem sourceCircleRotate_zero (dir : UnitCircle) : sourceCircleRotate 0 dir = dir := by
  simp only [sourceCircleRotate, add_zero, sourceUnitDirection_sourceAngle]
public noncomputable def sourceCircleRotation (axis : ℝ) : UnitCircle ≃ₜ UnitCircle where
  toFun := sourceCircleRotate axis
  invFun := sourceCircleRotate (-axis)
  left_inv dir := by rw [sourceCircleRotate_add, add_neg_cancel, sourceCircleRotate_zero]
  right_inv dir := by rw [sourceCircleRotate_add, neg_add_cancel, sourceCircleRotate_zero]
  continuous_toFun := (sourceCircleRotate_isometry axis).continuous
  continuous_invFun := (sourceCircleRotate_isometry (-axis)).continuous
theorem sourceCircleRotate_integral (axis : ℝ) {F : UnitCircle → ℂ} (hF : Measurable F) :
    (∫ dir, F (sourceCircleRotate axis dir) ∂sourceArcLength) = ∫ dir, F dir ∂sourceArcLength := by
  change (∫ dir, (F ∘ sourceCircleRotate axis) dir ∂sourceArcLength) = _
  rw [sourceArcLength_integral_period
    (hF.comp (sourceCircleRotate_isometry axis).continuous.measurable).aestronglyMeasurable,
    sourceArcLength_integral_period hF.aestronglyMeasurable]
  simp only [Function.comp_def, sourceCircleRotate_comp]
  rw [intervalIntegral.integral_comp_add_right (fun θ => F (sourceUnitDirection θ))]
  have hp : Function.Periodic (fun θ => F (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg F (sourceUnitDirection_periodic θ)
  have hh := hp.intervalIntegral_add_eq (-Real.pi+axis) (-Real.pi)
  convert hh using 1 <;> congr 1 <;> ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.InactiveBinScales
section
namespace OAI
namespace PlanarFalconer
theorem dyadic_power_real (N : ℕ) (s : ℝ) :
    ((2 : ℝ)^N)^s = (2 : ℝ)^((N : ℝ)*s) := by
  rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
public noncomputable def graphUncappedAngularScale (N : ℕ) (sig t : ℝ) : ℝ :=
  (2 : ℝ)^(-t) * ((2 : ℝ)^N)^(10*sig)
public noncomputable def graphAngularScale (N : ℕ) (sig t c₀ : ℝ) : ℝ :=
  min c₀ (graphUncappedAngularScale N sig t)
theorem graphUncappedAngularScale_pos (N : ℕ) (sig t : ℝ) :
    0 < graphUncappedAngularScale N sig t := by
  unfold graphUncappedAngularScale
  positivity
theorem graphAngularScale_pos (N : ℕ) (sig t : ℝ) {c₀ : ℝ} (hc : 0 < c₀) :
    0 < graphAngularScale N sig t c₀ := lt_min hc (graphUncappedAngularScale_pos N sig t)
theorem graphAngularScale_cap_inactive {sig κ c₀ : ℝ}
    (hgap : 10*sig < κ) (hc : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, κ*(N : ℝ) ≤ t →
      graphAngularScale N sig t c₀ = graphUncappedAngularScale N sig t := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (sub_pos.mpr hgap) c₀⁻¹
  refine ⟨N₀,?_⟩
  intro N hN t ht
  apply min_eq_right
  have hb : graphUncappedAngularScale N sig t ≤ ((2 : ℝ)^N)^(sig*10-κ) := by
    simp only [graphUncappedAngularScale, dyadic_power_real, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hp : 0 < ((2 : ℝ)^N)^(κ-10*sig) := by positivity
  have hi := inv_anti₀ (inv_pos.mpr hc) (hN₀ N hN)
  simp only [inv_inv] at hi
  apply hb.trans
  convert hi using 1
  rw [show sig*10-κ = -(κ-10*sig) by ring, Real.rpow_neg (by positivity)]
theorem inactive_bin_scale_slack (N L : ℕ) {sig t u c Λ : ℝ}
    (hsig : 0 ≤ sig) (hc : 0 < c)
    (ht : t ≤ u+2*sig*(N : ℝ)) (hu : 10*sig*(N : ℝ) ≤ u)
    (hL : (L : ℝ) ≤ u+2*sig*(N : ℝ))
    (hΛ : c*(2 : ℝ)^(t+u) ≤ Λ) :
    c*((2 : ℝ)^N)^(18*sig) ≤ Λ*(graphUncappedAngularScale N sig t)^2 ∧
    sourceSymbolScale N sig L / (Λ*graphUncappedAngularScale N sig t) ≤
      c⁻¹*((2 : ℝ)^N)^(-19*sig) := by
  have hδ := graphUncappedAngularScale_pos N sig t
  have hΛp : 0 < Λ := (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hΛ
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδeq : (2 : ℝ)^(t+u)*graphUncappedAngularScale N sig t =
      (2 : ℝ)^u * ((2 : ℝ)^N)^(10*sig) := by
    unfold graphUncappedAngularScale
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  constructor
  · have hb : ((2 : ℝ)^N)^(18*sig) ≤
        (2 : ℝ)^(t+u)*(graphUncappedAngularScale N sig t)^2 := by
      simp only [graphUncappedAngularScale, dyadic_power_real,
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num at *
      nlinarith
    exact (mul_le_mul_of_nonneg_left hb hc.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hΛ (sq_nonneg (graphUncappedAngularScale N sig t)))
  · have hD : sourceSymbolScale N sig L ≤ (2 : ℝ)^u * ((2 : ℝ)^N)^(-9*sig) := by
      unfold sourceSymbolScale
      rw [mul_max_of_nonneg _ _ (by positivity)]
      apply max_le
      · simp only [mul_one, dyadic_power_real, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
      · rw [← Real.rpow_natCast (2 : ℝ) L]
        simp only [dyadic_power_real, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [mul_nonneg hsig hN]
    apply (div_le_iff₀ (mul_pos hΛp hδ)).mpr
    have he : (2 : ℝ)^u * ((2 : ℝ)^N)^(-9*sig) =
        (c⁻¹*((2 : ℝ)^N)^(-19*sig)) * (c*(2 : ℝ)^(t+u)*graphUncappedAngularScale N sig t) := by
      rw [mul_assoc c, hδeq]
      calc
        _ = (2 : ℝ)^u * (((2 : ℝ)^N)^(-19*sig) * ((2 : ℝ)^N)^(10*sig)) := by
          rw [← Real.rpow_add (by positivity)]
          congr 2
          ring
        _ = _ := by field_simp
    exact (hD.trans_eq he).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hΛ hδ.le) (by positivity))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphScaleDirection
section
namespace OAI
namespace PlanarFalconer
open Set
theorem dyadic_direction_within_graph_scale {sig c s : ℝ}
    (hsig : 0 < sig) (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p : ℝ, ∀ P Q : DyadicSquare,
    0 < P.side → 0 < Q.side → P.side ≤ s*(2 : ℝ)^(-p) → Q.side ≤ s*(2 : ℝ)^(-p) →
    ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, c*(2 : ℝ)^(-a) ≤ dist x y →
    Q.center ≠ P.center →
    dist (sourceRadialUnit x y) (sourceRadialUnit P.center Q.center) ≤
      graphUncappedAngularScale N sig (p-a) := by
  obtain ⟨N₀,h₀⟩ := fixed_constant_absorbed (by positivity : 0 < 10*sig) (8*s/c)
  refine ⟨N₀,?_⟩
  intro N hN a p P Q hP hQ hp hq x hx y hy hsep hcenter
  have hdist : 0 < dist x y := (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hsep
  have hxy : y ≠ x := by intro he; simp [he] at hdist
  have h := dyadic_endpoint_direction_dist_le P Q hP hQ hx hy hxy hcenter
  have hnum : 4*(P.side+Q.side) ≤ 8*s*(2 : ℝ)^(-p) := by linarith
  have hb : 4*(P.side+Q.side)/dist x y ≤
      (8*s/c)*(2 : ℝ)^(-(p-a)) := by
    calc
      _ ≤ (8*s*(2 : ℝ)^(-p))/(c*(2 : ℝ)^(-a)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)) hsep
      _ = _ := by
        rw [show -(p-a) = -p-(-a) by ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        ring
  exact (h.trans hb).trans (by
    unfold graphUncappedAngularScale
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (h₀ N hN)
      (Real.rpow_nonneg (by norm_num) (-(p-a))))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceStrongSeparation
section
namespace OAI
namespace PlanarFalconer
open Set
theorem dyadic_strong_separation_endpoints (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {s : ℝ}
    (hp : P.side ≤ s) (hq : Q.side ≤ s)
    (hl : 100*s ≤ dist P.center Q.center) (hu : dist P.center Q.center ≤ 2000*s)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    96*s ≤ dist x y ∧ dist x y ≤ 2004*s := by
  have hx' := P.dist_le hP.le hx (P.center_mem hP)
  have hy' := Q.dist_le hQ.le hy (Q.center_mem hQ)
  have ht₁ := dist_triangle P.center x Q.center
  have ht₂ := dist_triangle x y Q.center
  have ht₃ := dist_triangle x P.center y
  have ht₄ := dist_triangle P.center Q.center y
  rw [dist_comm P.center x] at ht₁
  rw [dist_comm Q.center y] at ht₄
  constructor <;> linarith
theorem source_strong_separation_frequency (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (a v : ℝ)
    (hp : P.side ≤ (2:ℝ)^(-a)) (hq : Q.side ≤ (2:ℝ)^(-a))
    (hl : 100*(2:ℝ)^(-a) ≤ dist P.center Q.center)
    (hu : dist P.center Q.center ≤ 2000*(2:ℝ)^(-a))
    (Ψ : ℝ → ℝ) (hΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    {r : ℝ} (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :
    x ≠ y ∧ 0 < r ∧ 24*(2:ℝ)^(v-a) ≤ r*‖x-y‖ ∧
      r*‖x-y‖ ≤ 8016*(2:ℝ)^(v-a) := by
  have hA : 0 < (2:ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
  have hS : 0 < (2:ℝ)^(-a) := Real.rpow_pos_of_pos (by norm_num) _
  have hd := dyadic_strong_separation_endpoints P Q hP hQ hp hq hl hu hx hy
  have hdpos : 0 < dist x y := (by positivity : 0 < 96*(2:ℝ)^(-a)).trans_le hd.1
  have hrad := hΨ _ hr
  have hrlo : (2:ℝ)^v/4 < r := by
    have hh := (lt_div_iff₀ hA).mp hrad.1
    linarith
  have hrhi : r < 4*(2:ℝ)^v := (div_lt_iff₀ hA).mp hrad.2
  have hrpos : 0 < r := (by positivity : 0 < (2:ℝ)^v/4).trans hrlo
  have he : (2:ℝ)^(v-a) = (2:ℝ)^v*(2:ℝ)^(-a) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine ⟨dist_pos.mp hdpos, hrpos, ?_, ?_⟩
  · rw [← dist_eq_norm, he]
    have hh := mul_le_mul hrlo.le hd.1 (by positivity : 0 ≤ 96*(2:ℝ)^(-a)) hrpos.le
    nlinarith
  · rw [← dist_eq_norm, he]
    have hh := mul_le_mul hrhi.le hd.2 dist_nonneg (by positivity : 0 ≤ 4*(2:ℝ)^v)
    nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentConeGeometry
section
namespace OAI
namespace PlanarFalconer
open Set
theorem DyadicSquare.dist_center_le_three_quarters (Q : DyadicSquare)
    (hQ : 0 ≤ Q.side) {x : Plane} (hx : x ∈ Q.carrier) :
    dist x Q.center ≤ 3/4*Q.side := by
  have h0 : |x 0 - Q.center 0| ≤ Q.side/2 := by
    simp only [DyadicSquare.center, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2.1]
  have h1 : |x 1 - Q.center 1| ≤ Q.side/2 := by
    simp only [DyadicSquare.center, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply abs_le.mpr
    constructor <;> linarith [hx.2.2.1, hx.2.2.2]
  have hs := EuclideanSpace.dist_sq_eq x Q.center
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
  have hs0 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Q.side/2)).mpr h0
  have hs1 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Q.side/2)).mpr h1
  rw [sq_abs] at hs0 hs1
  nlinarith [sq_nonneg Q.side, dist_nonneg (x := x) (y := Q.center)]
theorem strong_separation_direction_chord (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {s : ℝ}
    (hp : P.side ≤ s) (hq : Q.side ≤ s)
    (hl : 100*s ≤ dist P.center Q.center)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    dist (sourceRadialUnit y x) (sourceRadialUnit Q.center P.center) ≤ 1/32 := by
  have hs : 0 < s := hP.trans_le hp
  have hc : P.center ≠ Q.center := dist_pos.mp ((by positivity : 0 < 100*s).trans_le hl)
  have hx' := P.dist_center_le_three_quarters hP.le hx
  have hy' := Q.dist_center_le_three_quarters hQ.le hy
  have ht := dist_triangle P.center x Q.center
  have ht' := dist_triangle x y Q.center
  rw [dist_comm P.center x] at ht
  have hdist : 96*s ≤ dist x y := by linarith
  have hxy : x ≠ y := dist_pos.mp ((by positivity : 0 < 96*s).trans_le hdist)
  have he := endpoint_direction_dist_le (x := y) (y := x)
    (c := Q.center) (d := P.center) hxy hc
  rw [dist_comm y x] at he
  apply he.trans
  apply (div_le_iff₀ (dist_pos.mpr hxy)).mpr
  linarith
theorem small_chord_principal_angle {φ : ℝ} (hφ : |φ| ≤ Real.pi)
    (hd : dist (sourceUnitDirection φ) (sourceUnitDirection 0) ≤ 1/32) :
    |φ| ≤ 1/20 := by
  have he := sourceUnitDirection_dist_sq φ 0
  simp only [sub_zero] at he
  have hd2 := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/32)).mpr hd
  have hc := Real.cos_le_one_sub_mul_cos_sq hφ
  have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg Real.pi)
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hid : Real.pi^2 * (1-2/Real.pi^2*φ^2) = Real.pi^2-2*φ^2 := by
    field_simp
  rw [hid] at hm
  have hc0 : 0 ≤ 1-Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  have hpi : Real.pi^2 ≤ (16/5:ℝ)^2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hb := mul_le_mul_of_nonneg_left (show 1-Real.cos φ ≤ (1:ℝ)/2048 by nlinarith) (sq_nonneg Real.pi)
  have ha := sq_abs φ
  nlinarith [abs_nonneg φ]
public noncomputable def sourceParentAxis (P Q : DyadicSquare) : ℝ :=
  sourceAngle (sourceRadialUnit Q.center P.center)
theorem strong_separation_parent_angle (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {s : ℝ}
    (hp : P.side ≤ s) (hq : Q.side ≤ s)
    (hl : 100*s ≤ dist P.center Q.center)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    ∃ φ : ℝ, |φ| ≤ 1/20 ∧
      sourceUnitDirection φ = sourceCircleRotate (-sourceParentAxis P Q) (sourceRadialUnit y x) ∧
      x-y = ‖x-y‖ • sourceDirection (φ+sourceParentAxis P Q) := by
  let axis := sourceParentAxis P Q
  let e := sourceRadialUnit Q.center P.center
  let dir := sourceCircleRotate (-axis) (sourceRadialUnit y x)
  let φ := sourceAngle dir
  have hφdir : sourceUnitDirection φ = dir := sourceUnitDirection_sourceAngle dir
  have hzero : sourceCircleRotate (-axis) e = sourceUnitDirection 0 := by
    change sourceUnitDirection (sourceAngle e + -sourceAngle e) = _
    rw [add_neg_cancel]
  have hchord := strong_separation_direction_chord P Q hP hQ hp hq hl hx hy
  have hd : dist (sourceUnitDirection φ) (sourceUnitDirection 0) ≤ 1/32 := by
    rw [hφdir, ← hzero, sourceCircleRotate_dist]
    exact hchord
  have hφpi : |φ| ≤ Real.pi := by
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  refine ⟨φ, small_chord_principal_angle hφpi hd, hφdir, ?_⟩
  have hrot := congrArg (sourceCircleRotate axis) hφdir
  simp only [dir, sourceCircleRotate_comp, sourceCircleRotate_add,
    neg_add_cancel, sourceCircleRotate_zero] at hrot
  have hv := congrArg (fun d : UnitCircle => (d : Plane)) hrot
  change sourceDirection (φ+axis) = sourceRadialVector y x at hv
  have hs : 0 < s := hP.trans_le hp
  have hx' := P.dist_le hP.le hx (P.center_mem hP)
  have hy' := Q.dist_le hQ.le hy (Q.center_mem hQ)
  have ht := dist_triangle P.center x Q.center
  have ht' := dist_triangle x y Q.center
  rw [dist_comm P.center x] at ht
  have hdist : 0 < dist x y := by linarith
  have hxy : x ≠ y := dist_pos.mp hdist
  rw [hv, sourceRadialVector, if_neg hxy, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), one_smul]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RootPatchGeometry
section
namespace OAI
namespace PlanarFalconer
open Set Metric
public noncomputable def rootPatchEnvelope (x : Plane) (r : ℝ) : DyadicSquare :=
  ⟨x 0-2*r,x 1-2*r,4*r⟩
theorem rootPatchEnvelope_center (x : Plane) (r : ℝ) : (rootPatchEnvelope x r).center = x := by
  ext i
  fin_cases i <;> simp [rootPatchEnvelope,DyadicSquare.center] <;> ring
theorem closedBall_subset_rootPatchEnvelope (x : Plane) {r : ℝ} (hr : 0 < r) :
    closedBall x r ⊆ (rootPatchEnvelope x r).carrier := by
  intro z hz
  have h₀ := abs_le.mp ((plane_coordinate_dist_le z x 0).trans hz)
  have h₁ := abs_le.mp ((plane_coordinate_dist_le z x 1).trans hz)
  change x 0-2*r ≤ z 0 ∧ z 0 < x 0-2*r+4*r ∧ x 1-2*r ≤ z 1 ∧ z 1 < x 1-2*r+4*r
  exact ⟨by linarith only [h₀.1, hr], by linarith only [h₀.2, hr],
    by linarith only [h₁.1, hr], by linarith only [h₁.2, hr]⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RootSimilarityGeometry
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def DyadicSquare.dilate (Q : DyadicSquare) (s : ℝ) : DyadicSquare :=
  ⟨s*Q.x,s*Q.y,s*Q.side⟩
theorem DyadicSquare.dilate_center (Q : DyadicSquare) (s : ℝ) :
    (Q.dilate s).center = s • Q.center := by
  ext i
  fin_cases i <;> simp [dilate,DyadicSquare.center] <;> ring
theorem DyadicSquare.dilate_child (Q : DyadicSquare) (s : ℝ) (i j : Bool) :
    (Q.dilate s).child i j = (Q.child i j).dilate s := by
  cases i <;> cases j <;> unfold dilate child <;> congr 1 <;> simp <;> ring
theorem DyadicSquare.dilate_descendant (Q : DyadicSquare) (s : ℝ) (p : CellPath) :
    (Q.dilate s).descendant p = (Q.descendant p).dilate s := by
  induction p generalizing Q with
  | nil => rfl
  | cons b p ih =>
    simp only [descendant,dilate_child,ih]
theorem DyadicSquare.mem_dilate (Q : DyadicSquare) {s : ℝ} (hs : 0 < s) (x : Plane) :
    s • x ∈ (Q.dilate s).carrier ↔ x ∈ Q.carrier := by
  change s*Q.x ≤ s*x 0 ∧ s*x 0 < s*Q.x+s*Q.side ∧
    s*Q.y ≤ s*x 1 ∧ s*x 1 < s*Q.y+s*Q.side ↔ _
  rw [← mul_add,← mul_add]
  simp only [mul_le_mul_iff_right₀ hs,mul_lt_mul_iff_right₀ hs,DyadicSquare.carrier,mem_ofPred_eq]
theorem DyadicSquare.dilate_carrier_preimage (Q : DyadicSquare) {s : ℝ} (hs : 0 < s) :
    (fun x : Plane => s • x) ⁻¹' (Q.dilate s).carrier = Q.carrier := by
  ext x
  exact Q.mem_dilate hs x
theorem DyadicSquare.dilate_carrier_image (Q : DyadicSquare) {s : ℝ} (hs : 0 < s) :
    (fun x : Plane => s • x) '' Q.carrier = (Q.dilate s).carrier := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (Q.mem_dilate hs y).mpr hy
  · intro hx
    refine ⟨s⁻¹ • x,?_,smul_inv_smul₀ hs.ne' x⟩
    apply (Q.mem_dilate hs (s⁻¹ • x)).mp
    simpa only [smul_inv_smul₀ hs.ne'] using hx
theorem DyadicSquare.dilate_descendant_mass (Q : DyadicSquare) {s : ℝ} (hs : 0 < s)
    (ρ : Measure Plane) (p : CellPath) :
    (ρ.map (fun x : Plane => s • x)) ((Q.dilate s).descendant p).carrier =
      ρ (Q.descendant p).carrier := by
  rw [dilate_descendant,Measure.map_apply (by (have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; fun_prop)) (DyadicSquare.measurable _),
    dilate_carrier_preimage _ hs]
theorem normalized_root_patch_geometry (x y : Plane) (hxy : x ≠ y) :
    let r := dist x y/1000
    let s := 250/dist x y
    let Q := (rootPatchEnvelope x r).dilate s
    let P := (rootPatchEnvelope y r).dilate s
    0 < s ∧ Q.side = 1 ∧ P.side = 1 ∧ dist Q.center P.center = 250 ∧
    (fun z : Plane => s • z) '' closedBall x r ⊆ Q.carrier ∧
    (fun z : Plane => s • z) '' closedBall y r ⊆ P.carrier := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hs : 0 < 250/dist x y := by positivity
  dsimp only
  refine ⟨hs,?_,?_,?_,?_,?_⟩
  · dsimp [DyadicSquare.dilate,rootPatchEnvelope]
    field_simp
    ring
  · dsimp [DyadicSquare.dilate,rootPatchEnvelope]
    field_simp
    ring
  · rw [DyadicSquare.dilate_center,DyadicSquare.dilate_center,
      rootPatchEnvelope_center,rootPatchEnvelope_center,dist_smul₀,Real.norm_eq_abs,abs_of_pos hs]
    field_simp
  · rintro z ⟨w,hw,rfl⟩
    exact (DyadicSquare.mem_dilate _ hs w).mpr (closedBall_subset_rootPatchEnvelope x (by positivity) hw)
  · rintro z ⟨w,hw,rfl⟩
    exact (DyadicSquare.mem_dilate _ hs w).mpr (closedBall_subset_rootPatchEnvelope y (by positivity) hw)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SmoothConvolution
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal Convolution
public noncomputable def sourceSmoothDensity (α : Measure Plane) (b : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, b (x-y) ∂α
theorem sourceSmoothDensity_nonneg (α : Measure Plane) (b : Plane → ℝ)
    (hb : ∀ y, 0 ≤ b y) (x : Plane) : 0 ≤ sourceSmoothDensity α b x :=
  integral_nonneg (fun _ => hb _)
theorem kernel_translate_integrable (α : Measure Plane) [IsFiniteMeasure α]
    (b : Plane → ℝ) (hc : HasCompactSupport b) (hb : Continuous b) (x : Plane) :
    Integrable (fun y => b (x-y)) α := by
  exact (hb.comp (by fun_prop)).integrable_of_hasCompactSupport
    (hc.comp_homeomorph (Homeomorph.subLeft x))
theorem sourceSmoothDensity_smooth (α : Measure Plane) [IsFiniteMeasure α]
    (b : Plane → ℝ) (hc : HasCompactSupport b) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceSmoothDensity α b) := by
  have h := contDiffOn_convolution_right_with_param_comp (μ := α)
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun x : Plane => x) contDiffOn_id isOpen_univ hc
    (g := fun _ : Plane => b) (fun _ _ _ hx => image_eq_zero_of_notMem_tsupport hx)
    (f := fun _ : Plane => (1 : ℝ)) continuous_const.locallyIntegrable
    (hb.comp contDiff_snd).contDiffOn
  rw [contDiffOn_univ] at h
  convert h using 1
  funext x
  simp only [convolution,ContinuousLinearMap.mul_apply',one_mul,sourceSmoothDensity]
theorem sourceSmoothDensity_compact (α : Measure Plane) [IsFiniteMeasure α]
    (b : Plane → ℝ) (hc : HasCompactSupport b) {K : Set Plane} (hK : IsCompact K)
    (hα : ∀ᵐ y ∂α, y ∈ K) : HasCompactSupport (sourceSmoothDensity α b) := by
  apply HasCompactSupport.intro (hK.add hc)
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards [hα] with y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hb
  exact hx ⟨y,hy,x-y,hb,by abel_nf⟩
theorem sourceSmoothDensity_measure (α : Measure Plane) [IsFiniteMeasure α]
    (b : Plane → ℝ) (hc : HasCompactSupport b) (hb : Continuous b) (hn : ∀ x, 0 ≤ b x) :
    α ∗ sourceDensityMeasure b = sourceDensityMeasure (sourceSmoothDensity α b) := by
  let := sourceDensityMeasure_finite b hc hb hn
  have hbm : Measurable b := hb.measurable
  have he (f : Plane → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂(α ∗ sourceDensityMeasure b)) =
        ∫⁻ x, f x ∂sourceDensityMeasure (sourceSmoothDensity α b) := by
    rw [Measure.lintegral_conv hf]
    simp only [sourceDensityMeasure]
    have hinner (y : Plane) :
        (∫⁻ x, f (y+x) ∂volume.withDensity (fun x => ENNReal.ofReal (b x))) =
          ∫⁻ x, ENNReal.ofReal (b x) * f (y+x) :=
      lintegral_withDensity_eq_lintegral_mul _ hbm.ennreal_ofReal
        (hf.comp (measurable_const.add measurable_id))
    simp_rw [hinner]
    have hd (x : Plane) : ENNReal.ofReal (sourceSmoothDensity α b x) =
        ∫⁻ y, ENNReal.ofReal (b (x-y)) ∂α :=
      ofReal_integral_eq_lintegral_ofReal (kernel_translate_integrable α b hc hb x)
        (Filter.Eventually.of_forall (fun _ => hn _))
    have hm : Measurable (fun p : Plane × Plane => ENNReal.ofReal (b (p.1-p.2))) := by fun_prop
    have hdm : Measurable (fun x => ENNReal.ofReal (sourceSmoothDensity α b x)) := by
      simp_rw [hd]
      exact hm.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hf]
    have hmul (x : Plane) : (∫⁻ y, ENNReal.ofReal (b (x-y)) ∂α) * f x =
        ∫⁻ y, ENNReal.ofReal (b (x-y)) * f x ∂α :=
      (lintegral_mul_const _ (by fun_prop)).symm
    simp only [Pi.mul_apply]
    simp_rw [hd,hmul]
    conv_rhs => rw [lintegral_lintegral_swap (by fun_prop)]
    apply lintegral_congr
    intro y
    have ht := lintegral_add_left_eq_self (μ := (volume : Measure Plane))
      (fun x => ENNReal.ofReal (b (x-y)) * f x) y
    simpa only [add_sub_cancel_left] using ht
  exact Measure.ext_of_lintegral _ he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectedDiameter
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem sourceProjection_dist_le (θ : ℝ) (x y : Plane) :
    dist (sourceProjection θ x) (sourceProjection θ y) ≤ dist x y := by
  rw [Real.dist_eq,← sourceProjection_sub,dist_eq_norm]
  by_cases h : x-y = 0
  · simp [h,sourceProjection]
  · rw [abs_sourceProjection θ h]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
theorem projectedMeasure_diameter (β : Measure Plane) [IsFiniteMeasure β]
    {D : ℝ} (hD : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D) (θ : ℝ) :
    ∀ᵐ z : ℝ × ℝ ∂(projectedMeasure β θ).prod (projectedMeasure β θ),
      dist z.1 z.2 ≤ D := by
  have hm : Measurable (sourceProjection θ) := by unfold sourceProjection; (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop)
  rw [projectedMeasure,Measure.map_prod_map β β hm hm,
    ae_map_iff (hm.prodMap hm).aemeasurable (by measurability)]
  filter_upwards [hD] with z hz
  exact (sourceProjection_dist_le θ z.1 z.2).trans hz
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.SmoothFiberEstimate
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform
theorem eLpNorm_nonneg_rpow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    (eLpNorm' f p μ)^p = ∫⁻ x, (ENNReal.ofReal (f x))^p ∂μ := by
  rw [eLpNorm'_eq_lintegral_enorm,← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hf x)]
theorem smooth_fiber_integral_bound (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (β : Measure Plane) [IsFiniteMeasure β] {D s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hs1 : 1 < s) (hs2 : s < 2)
    (hD : 0 < D) (hupt : (2-s)*p < t)
    (hdiam : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D) (θ : ℝ) :
    (ENNReal.ofReal (sourceEnergyConstant 1 (2-s)))^(p/2) *
      (∫⁻ z : ℝ, (projectedDensity (fun x => ENNReal.ofReal (a x)) θ z)^p
        ∂projectedMeasure β θ) ≤
      (ENNReal.ofReal (D^(t-(2-s)*p)))^(1/2 : ℝ) *
        (rieszEnergyOn (projectedMeasure β θ) t)^(1/2 : ℝ) *
        (sourceSliceEnergy (sourceDensityMeasure a) s θ)^(p/2) := by
  have h := source_fiber_lp_bound (projectedMeasure β θ)
    (sourceSchwartzFiber a hc ha θ) (sourceSchwartzFiber_nonneg a hc ha hn θ)
    hpq (by linarith) (by linarith) hD hupt (projectedMeasure_diameter β hdiam θ)
  rw [show 1-(2-s) = s-1 by ring,sourceSchwartzFiber_sliceEnergy a hc ha hn θ s] at h
  have hr := ENNReal.rpow_le_rpow h hpq.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg,
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    show (1/2:ℝ)*p = p/2 by ring,
    show (1/(2*p))*p = (1/2:ℝ) by field_simp [hpq.pos.ne'],
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    _oai_eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
      (sourceSchwartzFiber a hc ha θ).continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpq.nonneg,
    eLpNorm_nonneg_rpow _ _ (sourceSchwartzFiber_nonneg a hc ha hn θ) hpq.pos] at hr
  simpa only [sourceSchwartzFiber_density a hc ha hn θ,mul_assoc] using hr
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionMoment
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem measure_power_mean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℝ≥0∞) (hF : Measurable F) {r q : ℝ}
    (hrq : r.HolderConjugate q) :
    (∫⁻ x, F x ∂μ)^r ≤ (μ univ)^(r-1) * (∫⁻ x, (F x)^r ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrq hF.aemeasurable
    (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul] at h
  have hh := ENNReal.rpow_le_rpow h hrq.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hrq.nonneg,← ENNReal.rpow_mul,
    one_div_mul_cancel hrq.pos.ne',ENNReal.rpow_one,← ENNReal.rpow_mul] at hh
  have hq : (1/q)*r = r-1 := by
    rw [show (1/q)*r = r/q by ring]
    exact (div_eq_iff hrq.symm.pos.ne').mpr hrq.sub_one_mul_conj.symm
  rw [hq] at hh
  simpa only [mul_comm] using hh
theorem projection_energy_moment (μ : Measure Plane) [IsFiniteMeasure μ]
    {t r : ℝ} (ht : 0 < t) (hr : 1 < r) (htr : t*r < 1) :
    (∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), (rieszEnergyOn (projectedMeasure μ θ) t)^r) ≤
      angularEnergyConstant (t*r) * (rieszEnergy μ t)^r := by
  let ρ := differenceEnergyMeasure μ t
  let : SFinite ρ := by dsimp [ρ,differenceEnergyMeasure]; infer_instance
  let F : ℝ → Plane × Plane → ℝ≥0∞ := fun θ z => sineKernel t (θ-planePhase (z.1-z.2))
  have hF : Measurable (fun z : ℝ × (Plane × Plane) => F z.1 z.2) := by
    dsimp [F,sineKernel,planePhase]
    fun_prop
  have hrq := Real.HolderConjugate.conjExponent hr
  have hmean (θ : ℝ) : (rieszEnergyOn (projectedMeasure μ θ) t)^r ≤
      (ρ univ)^(r-1) * ∫⁻ z : Plane × Plane, (F θ z)^r ∂ρ := by
    rw [projected_energy_weighted_formula μ ht]
    have hmθ : Measurable (F θ) := by dsimp [F,sineKernel,planePhase]; fun_prop
    exact measure_power_mean ρ (F θ) hmθ hrq
  have hsin (θ : ℝ) (z : Plane × Plane) :
      (F θ z)^r = sineKernel (t*r) (θ-planePhase (z.1-z.2)) := by
    dsimp [F,sineKernel]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hint : (∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), ∫⁻ z : Plane × Plane, (F θ z)^r ∂ρ) =
      angularEnergyConstant (t*r) * ρ univ := by
    rw [lintegral_lintegral_swap (hF.pow_const r).aemeasurable]
    simp_rw [hsin,sineKernel_shift_integral (mul_pos ht (zero_lt_one.trans hr)) htr]
    exact lintegral_const _
  calc
    _ ≤ ∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), (ρ univ)^(r-1) *
        (∫⁻ z : Plane × Plane, (F θ z)^r ∂ρ) := lintegral_mono hmean
    _ = (ρ univ)^(r-1) * (angularEnergyConstant (t*r) * ρ univ) := by
      rw [lintegral_const_mul _ (by fun_prop),hint]
    _ = angularEnergyConstant (t*r) * (ρ univ)^r := by
      have hp := ENNReal.rpow_add_of_nonneg (x := ρ univ) (r-1) 1 (by linarith) zero_le_one
      rw [sub_add_cancel,ENNReal.rpow_one] at hp
      rw [hp]
      ac_rfl
    _ = _ := by dsimp only [ρ]; rw [differenceEnergyMeasure_mass,rieszEnergyOn_plane]
theorem measurable_projected_energy (μ : Measure Plane) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (fun θ => rieszEnergyOn (projectedMeasure μ θ) t) := by
  simp_rw [projected_energy_formula]
  have hm : Measurable (fun p : ℝ × (Plane × Plane) =>
      (ENNReal.ofReal |sourceProjection p.1 (p.2.1-p.2.2)|)^(-t)) := by
    unfold sourceProjection
    (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop)
  exact hm.lintegral_prod_right
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialMixedEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem radial_angular_holder (E S : ℝ → ℝ≥0∞) (hE : Measurable E) (hS : Measurable S)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), (E θ)^(1/2:ℝ) * (S θ)^(p/2)) ≤
      (∫⁻ θ in Ioc 0 (2*Real.pi), (E θ)^(1/(2-p)))^((2-p)/2) *
        (∫⁻ θ in Ioc 0 (2*Real.pi), S θ)^(p/2) := by
  have hp : 0 < p := by linarith
  have hd : 0 < 2-p := by linarith
  have hc : (2/(2-p)).HolderConjugate (2/p) := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact (lt_div_iff₀ hd).mpr (by linarith)
    · simp only [inv_div]
      ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume.restrict (Ioc 0 (2*Real.pi))) hc
    (hE.pow_const (1/2:ℝ)).aemeasurable (hS.pow_const (p/2)).aemeasurable
  simp only [Pi.mul_apply,← ENNReal.rpow_mul] at h
  have h₁ : (1/2:ℝ)*(2/(2-p)) = 1/(2-p) := by ring
  have h₂ : (p/2)*(2/p) = 1 := by field_simp
  have h₃ : 1/(2/(2-p)) = (2-p)/2 := by field_simp
  have h₄ : 1/(2/p) = p/2 := by field_simp
  simpa only [h₁,h₂,h₃,h₄,ENNReal.rpow_one] using h
theorem radial_mixed_energy_bound (α β : Measure Plane) [IsFiniteMeasure α]
    [IsFiniteMeasure β] {s t p : ℝ} (hs : 0 < s) (hs2 : s < 2) (ht : 0 < t)
    (hp1 : 1 < p) (hp2 : p < 2) (htr : t/(2-p) < 1) :
    (ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2) *
      (∫⁻ θ in Ioc 0 (2*Real.pi),
        (rieszEnergyOn (projectedMeasure β θ) t)^(1/2:ℝ) * (sourceSliceEnergy α s θ)^(p/2)) ≤
      (angularEnergyConstant (t/(2-p)))^((2-p)/2) *
        (rieszEnergy β t)^(1/2:ℝ) * (2 * rieszEnergy α s)^(p/2) := by
  have hp : 0 < p := by linarith
  have hd : 0 < 2-p := by linarith
  have hr : 1 < 1/(2-p) := (lt_div_iff₀ hd).mpr (by linarith)
  have hh := radial_angular_holder _ _ (measurable_projected_energy β t)
    (measurable_sourceSliceEnergy α s) hp1 hp2
  have hm := projection_energy_moment β ht hr (by simpa [div_eq_mul_inv] using htr)
  have hpow := ENNReal.rpow_le_rpow hm (by positivity : 0 ≤ (2-p)/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2-p)/2),
    ← ENNReal.rpow_mul] at hpow
  have hx : (1/(2-p))*((2-p)/2) = (1/2:ℝ) := by field_simp
  rw [hx,show t*(1/(2-p)) = t/(2-p) by ring] at hpow
  have h := mul_le_mul_right (hh.trans (mul_le_mul_left hpow _))
    ((ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2))
  calc
    _ ≤ _ := h
    _ = (angularEnergyConstant (t/(2-p)))^((2-p)/2) *
        (rieszEnergy β t)^(1/2:ℝ) *
        ((ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2) *
          (∫⁻ θ in Ioc 0 (2*Real.pi), sourceSliceEnergy α s θ)^(p/2)) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p/2),
        source_slice_average_energy α hs hs2]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTonelli
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem continuous_sourceFrame_joint :
    Continuous (fun p : ℝ × (ℝ × ℝ) => sourceFrame p.1 p.2) := by
  have h : (fun p : ℝ × (ℝ × ℝ) => sourceFrame p.1 p.2) =
      fun p => p.2.1 • sourceNormal p.1 + p.2.2 • sourceDirection p.1 := by
    funext p
    exact sourceFrame_eq _ _ _
  rw [h]
  unfold sourceNormal
  (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; have := @OAI.PlanarFalconer.contDiff_sourceFrame; fun_prop)
theorem measurable_projectedDensity_joint (a : Plane → ℝ≥0∞)
    (ha : Measurable a) : Measurable (fun p : ℝ × ℝ => projectedDensity a p.1 p.2) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,(p.1.2,p.2))) := by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; have := @OAI.PlanarFalconer.contDiff_sourceFrame; have := @OAI.PlanarFalconer.continuous_sourceFrame_joint; fun_prop)
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ => a (sourceFrame p.1.1 (p.1.2,p.2))) :=
    ha.comp (continuous_sourceFrame_joint.comp hc).measurable
  exact h.lintegral_prod_right'
theorem measurable_sourceRadialDensity_joint (a : Plane → ℝ≥0∞)
    (ha : Measurable a) : Measurable (fun p : Plane × ℝ => sourceRadialDensity a p.1 p.2) := by
  have h : Measurable (fun p : (Plane × ℝ) × ℝ =>
      ENNReal.ofReal p.2 * a (p.1.1 + p.2 • sourceDirection p.1.2)) := by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; have := @OAI.PlanarFalconer.contDiff_sourceFrame; have := @OAI.PlanarFalconer.measurable_sourceRadialDensity; have := @OAI.PlanarFalconer.continuous_sourceFrame_joint; have := @OAI.PlanarFalconer.measurable_projectedDensity_joint; fun_prop)
  exact h.lintegral_prod_right'
theorem radial_density_integral_le_fibers (a : Plane → ℝ≥0∞) (ha : Measurable a)
    (β : Measure Plane) [IsFiniteMeasure β] {D p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ᵐ x ∂β, ∀ y, a y ≠ 0 → dist y x ≤ D) :
    (∫⁻ x, (∫⁻ θ in Ioc 0 (2*Real.pi), (sourceRadialDensity a x θ)^p) ∂β) ≤
      (ENNReal.ofReal D)^p *
        ∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ z, (projectedDensity a θ z)^p
          ∂projectedMeasure β θ := by
  have hm : Measurable (fun v : Plane × ℝ =>
      (projectedDensity a v.2 (sourceProjection v.2 v.1))^p) := by
    have hc : Continuous (fun v : Plane × ℝ => (v.2,sourceProjection v.2 v.1)) := by
      unfold sourceProjection
      (have := @OAI.PlanarFalconer.continuous_sourceProjection; have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; have := @OAI.PlanarFalconer.contDiff_sourceFrame; have := @OAI.PlanarFalconer.measurable_sourceRadialDensity; have := @OAI.PlanarFalconer.continuous_sourceFrame_joint; have := @OAI.PlanarFalconer.measurable_projectedDensity_joint; have := @OAI.PlanarFalconer.measurable_sourceRadialDensity_joint; fun_prop)
    exact ((measurable_projectedDensity_joint a ha).comp hc.measurable).pow_const p
  calc
    _ ≤ ∫⁻ x, (∫⁻ θ in Ioc 0 (2*Real.pi),
        (ENNReal.ofReal D)^p * (projectedDensity a θ (sourceProjection θ x))^p) ∂β := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      apply lintegral_mono
      intro θ
      have h := ENNReal.rpow_le_rpow (sourceRadialDensity_le a x hx θ) hp
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hp] at h
    _ = ∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ x,
        (ENNReal.ofReal D)^p * (projectedDensity a θ (sourceProjection θ x))^p ∂β :=
      lintegral_lintegral_swap (measurable_const.mul hm).aemeasurable
    _ = (ENNReal.ofReal D)^p *
        ∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ x,
          (projectedDensity a θ (sourceProjection θ x))^p ∂β := by
      simp_rw [lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro θ
      exact (lintegral_map ((measurable_projectedDensity a ha θ).pow_const p)
        (by unfold sourceProjection; (have := @OAI.PlanarFalconer.continuous_sourceProjection; have := @OAI.PlanarFalconer.measurable_projectedDensity; have := @OAI.PlanarFalconer.measurable_sourceRadialDensity; have := @OAI.PlanarFalconer.measurable_projectedDensity_joint; have := @OAI.PlanarFalconer.measurable_sourceRadialDensity_joint; fun_prop))).symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SmoothRadialEstimate
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem smooth_radial_density_energy_bound (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (β : Measure Plane) [IsFiniteMeasure β] {D s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hp2 : p < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hD : 0 < D) (hupt : (2-s)*p < t) (htp : t < 2-p)
    (hdiam : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D)
    (hbound : ∀ᵐ x ∂β, ∀ y, a y ≠ 0 → dist y x ≤ D) :
    ((ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2) *
      (ENNReal.ofReal (sourceEnergyConstant 1 (2-s)))^(p/2)) *
      (∫⁻ x, (∫⁻ θ in Ioc 0 (2*Real.pi),
        (sourceRadialDensity (fun y => ENNReal.ofReal (a y)) x θ)^p) ∂β) ≤
      ((ENNReal.ofReal D)^p * (ENNReal.ofReal (D^(t-(2-s)*p)))^(1/2 : ℝ)) *
        ((angularEnergyConstant (t/(2-p)))^((2-p)/2) *
          (rieszEnergy β t)^(1/2 : ℝ) * (2*rieszEnergy (sourceDensityMeasure a) s)^(p/2)) := by
  let := sourceDensityMeasure_finite a hc ha.continuous hn
  let c₁ := (ENNReal.ofReal (sourceEnergyConstant 1 (2-s)))^(p/2)
  let c₂ := (ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2)
  let d := (ENNReal.ofReal (D^(t-(2-s)*p)))^(1/2 : ℝ)
  let F := fun θ => ∫⁻ z, (projectedDensity (fun y => ENNReal.ofReal (a y)) θ z)^p
    ∂projectedMeasure β θ
  let M := fun θ => (rieszEnergyOn (projectedMeasure β θ) t)^(1/2 : ℝ) *
    (sourceSliceEnergy (sourceDensityMeasure a) s θ)^(p/2)
  have hc₁ : c₁ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith [hpq.pos]) ENNReal.ofReal_ne_top
  have hd : d ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hf : c₁ * (∫⁻ θ in Ioc 0 (2*Real.pi), F θ) ≤
      d * ∫⁻ θ in Ioc 0 (2*Real.pi), M θ := by
    rw [← lintegral_const_mul' _ _ hc₁,← lintegral_const_mul' _ _ hd]
    apply lintegral_mono
    intro θ
    exact (smooth_fiber_integral_bound a hc ha hn β hpq hs1 hs2 hD hupt hdiam θ).trans_eq
      (by dsimp [d,M]; ac_rfl)
  have hr := radial_density_integral_le_fibers (fun y => ENNReal.ofReal (a y))
    ha.continuous.measurable.ennreal_ofReal β hpq.nonneg
    (hbound.mono (fun x hx y hy => hx y (by intro h; exact hy (by simp [h]))))
  have ht : 0 < t := (mul_pos (by linarith : 0 < 2-s) hpq.pos).trans hupt
  have hm := radial_mixed_energy_bound (sourceDensityMeasure a) β (by linarith) hs2 ht
    (Real.holderConjugate_iff.mp hpq).1 hp2 ((div_lt_one (by linarith : 0 < 2-p)).mpr htp)
  calc
    _ ≤ (c₂*c₁) * ((ENNReal.ofReal D)^p * ∫⁻ θ in Ioc 0 (2*Real.pi), F θ) :=
      mul_le_mul_right hr _
    _ = ((ENNReal.ofReal D)^p*c₂) * (c₁ * ∫⁻ θ in Ioc 0 (2*Real.pi), F θ) := by ac_rfl
    _ ≤ ((ENNReal.ofReal D)^p*c₂) * (d * ∫⁻ θ in Ioc 0 (2*Real.pi), M θ) :=
      mul_le_mul_right hf _
    _ = ((ENNReal.ofReal D)^p*d) * (c₂ * ∫⁻ θ in Ioc 0 (2*Real.pi), M θ) := by ac_rfl
    _ ≤ _ := mul_le_mul_right hm _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.MollifiedRadialBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Metric
open scoped ENNReal NNReal
theorem sourceMollification_support_bound (α : Measure Plane) [IsFiniteMeasure α]
    {K : Set Plane} (hα : ∀ᵐ z ∂α, z ∈ K) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (x : Plane) {D : ℝ} (hD : ∀ z ∈ K, dist z x ≤ D) :
    ∀ y, sourceSmoothDensity α (sourceMollifier ε hε) y ≠ 0 → dist y x ≤ D+1 := by
  intro y hy
  by_contra h
  apply hy
  apply integral_eq_zero_of_ae
  filter_upwards [hα] with z hz
  by_contra hb
  have hm : y-z ∈ ball (0 : Plane) ε := by
    rw [← sourceMollifier_support ε hε]
    exact hb
  have hd : dist y z < ε := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hm
  exact h ((dist_triangle y z x).trans ((add_le_add hd.le (hD z hz)).trans
    (by simpa only [add_comm] using add_le_add_right hε1 D)))
theorem mollified_radial_density_energy_bound (α β : Measure Plane)
    [IsFiniteMeasure α] [IsFiniteMeasure β] {K : Set Plane} (hK : IsCompact K)
    (hα : ∀ᵐ z ∂α, z ∈ K) {D s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hp2 : p < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hD : 0 < D) (hupt : (2-s)*p < t) (htp : t < 2-p)
    (hdiam : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D)
    (hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2) *
      (ENNReal.ofReal (sourceEnergyConstant 1 (2-s)))^(p/2)) *
      (∫⁻ x, (∫⁻ θ in Ioc 0 (2*Real.pi),
        (sourceRadialDensity (fun y => ENNReal.ofReal
          (sourceSmoothDensity α (sourceMollifier ε hε) y)) x θ)^p) ∂β) ≤
      ((ENNReal.ofReal (D+1))^p * (ENNReal.ofReal ((D+1)^(t-(2-s)*p)))^(1/2 : ℝ)) *
        ((angularEnergyConstant (t/(2-p)))^((2-p)/2) *
          (rieszEnergy β t)^(1/2 : ℝ) * (2*rieszEnergy α s)^(p/2)) := by
  let b := sourceMollifier ε hε
  have hc := sourceMollifier_compact ε hε
  have hb := sourceMollifier_smooth ε hε
  have hn := sourceMollifier_nonneg ε hε
  have h := smooth_radial_density_energy_bound (sourceSmoothDensity α b)
    (sourceSmoothDensity_compact α b hc hK hα) (sourceSmoothDensity_smooth α b hc hb)
    (sourceSmoothDensity_nonneg α b hn) β hpq hp2 hs1 hs2 (by linarith only [hD] : 0 < D+1)
    hupt htp (hdiam.mono (fun z hz => by linarith only [hz]))
    (hbound.mono (fun x hx => sourceMollification_support_bound α hα ε hε hε1 x hx))
  have he : rieszEnergy (sourceDensityMeasure (sourceSmoothDensity α b)) s ≤ rieszEnergy α s := by
    rw [← sourceSmoothDensity_measure α b hc hb.continuous hn]
    exact sourceMollifier_energy_le α ε hε (by linarith only [hs1]) hs2
  apply h.trans
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ (div_nonneg hpq.pos.le (by norm_num) : 0 ≤ p/2)
  exact mul_le_mul_right he 2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTestBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem sourceTestNorm_angular_density_le (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    sourceTestNorm q (((volume.restrict (Ioc 0 (2*Real.pi))).withDensity g).map
      sourceUnitDirection) ≤
        (∫⁻ θ in Ioc 0 (2*Real.pi), (g θ)^p)^(1/p) := by
  apply iSup_le
  intro F
  apply iSup_le
  intro hF
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let G : ℝ → ℝ≥0∞ := fun θ => ‖F (sourceUnitDirection θ)‖ₑ
  have hFc : Continuous (F ∘ sourceUnitDirection) :=
    F.continuous.comp continuous_sourceUnitDirection
  have hG : Measurable G := hFc.enorm.measurable
  have hq : (∫⁻ θ, (G θ)^q ∂ν)^(1/q) ≤ 1 := by
    rw [sourceArcLength,eLpNorm_map_measure F.continuous.aestronglyMeasurable
      continuous_sourceUnitDirection.measurable.aemeasurable,
      _oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
        ENNReal.ofReal_ne_top hFc.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.nonneg] at hF
    simpa only [Function.comp_apply,G,ν] using hF
  have hb := enorm_integral_le_lintegral_enorm
    (μ := (ν.withDensity g).map sourceUnitDirection) (fun ω => F ω)
  rw [← ofReal_norm,lintegral_map (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)) continuous_sourceUnitDirection.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hg hG] at hb
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hg.aemeasurable hG.aemeasurable
  have hh' : (∫⁻ θ, g θ * G θ ∂ν) ≤ (∫⁻ θ, (g θ)^p ∂ν)^(1/p) := by
    exact hh.trans ((mul_le_mul_right hq _).trans_eq (mul_one _))
  exact hb.trans hh'
theorem sourceTestNorm_radial_density_rpow_le (a : Plane → ℝ≥0∞) (ha : Measurable a)
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : Plane) :
    (sourceTestNorm q ((volume.withDensity a).map (sourceRadialUnit x)))^p ≤
      ∫⁻ θ in Ioc 0 (2*Real.pi), (sourceRadialDensity a x θ)^p := by
  rw [sourceRadialUnit_withDensity a ha x]
  have h := ENNReal.rpow_le_rpow (sourceTestNorm_angular_density_le
    (sourceRadialDensity a x) (measurable_sourceRadialDensity a ha x) hpq) hpq.nonneg
  rwa [← ENNReal.rpow_mul,one_div_mul_cancel hpq.pos.ne',ENNReal.rpow_one] at h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialFatou
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_rpow_le_liminf (γ : Measure UnitCircle) (γn : ℕ → Measure UnitCircle)
    {p q : ℝ} (hp : 0 < p) (A : ℕ → ℝ≥0∞)
    (hγ : ∀ F : BoundedContinuousFunction UnitCircle ℝ,
      Tendsto (fun n => ∫ ω, F ω ∂γn n) atTop (𝓝 (∫ ω, F ω ∂γ)))
    (hA : ∀ n, (sourceTestNorm q (γn n))^p ≤ A n) :
    (sourceTestNorm q γ)^p ≤ liminf A atTop := by
  have he : (sourceTestNorm q γ)^p =
      ⨆ (F : BoundedContinuousFunction UnitCircle ℝ)
        (_ : eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤ 1),
          (ENNReal.ofReal ‖∫ ω, F ω ∂γ‖)^p := by
    change (ENNReal.orderIsoRpow p hp) (⨆ (F : BoundedContinuousFunction UnitCircle ℝ), ⨆ _ : eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤ 1,
      ENNReal.ofReal ‖∫ ω, F ω ∂γ‖) = _
    rw [OrderIso.map_iSup]
    congr 1
    funext F
    exact (ENNReal.orderIsoRpow p hp).map_iSup _
  rw [he]
  apply iSup_le
  intro F
  apply iSup_le
  intro hF
  have ht := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto _).comp (hγ F).norm)
  have hle (n : ℕ) : ENNReal.ofReal ‖∫ ω, F ω ∂γn n‖ ≤ sourceTestNorm q (γn n) :=
    le_iSup_of_le F (le_iSup_of_le hF le_rfl)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (fun n =>
    (ENNReal.rpow_le_rpow (hle n) hp.le).trans (hA n)))
theorem radial_testNorm_fatou (α β : Measure Plane) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hx : ∀ᵐ x ∂β, ∀ᵐ y ∂α, y ≠ x) :
    (∫⁻ x, (sourceTestNorm q (α.map (sourceRadialUnit x)))^p ∂β) ≤
      liminf (fun n => ∫⁻ x, (∫⁻ θ in Ioc 0 (2*Real.pi),
        (sourceRadialDensity (fun y => ENNReal.ofReal
          (sourceSmoothDensity α (sourceMollifier (ε n) (hε n)) y)) x θ)^p) ∂β) atTop := by
  let a := fun n => sourceSmoothDensity α (sourceMollifier (ε n) (hε n))
  let A := fun n (x : Plane) => ∫⁻ θ in Ioc 0 (2*Real.pi),
    (sourceRadialDensity (fun y => ENNReal.ofReal (a n y)) x θ)^p
  have ha (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n) := sourceSmoothDensity_smooth α _
    (sourceMollifier_compact _ _) (sourceMollifier_smooth _ _)
  have hm (n : ℕ) : Measurable (A n) :=
    ((measurable_sourceRadialDensity_joint _ (ha n).continuous.measurable.ennreal_ofReal).pow_const p).lintegral_prod_right'
  have hpoint : ∀ᵐ x ∂β, (sourceTestNorm q (α.map (sourceRadialUnit x)))^p ≤
      liminf (fun n => A n x) atTop := by
    filter_upwards [hx] with x hx
    apply sourceTestNorm_rpow_le_liminf _ _ hpq.pos (fun n => A n x)
      (sourceMollification_radial_test_tendsto α hε hlim x hx)
    intro n
    have he := sourceSmoothDensity_measure α (sourceMollifier (ε n) (hε n))
      (sourceMollifier_compact (ε n) (hε n))
      (sourceMollifier_smooth (ε n) (hε n)).continuous (sourceMollifier_nonneg (ε n) (hε n))
    rw [he]
    exact sourceTestNorm_radial_density_rpow_le _ (ha n).continuous.measurable.ennreal_ofReal hpq x
  exact (lintegral_mono_ae hpoint).trans (lintegral_liminf_le hm)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTestEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def radialEnergyPrefactor (s p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2) *
    (ENNReal.ofReal (sourceEnergyConstant 1 (2-s)))^(p/2)
public noncomputable def radialEnergyMajorant (α β : Measure Plane) (D s t p : ℝ) : ℝ≥0∞ :=
  ((ENNReal.ofReal (D+1))^p * (ENNReal.ofReal ((D+1)^(t-(2-s)*p)))^(1/2 : ℝ)) *
    ((angularEnergyConstant (t/(2-p)))^((2-p)/2) *
      (rieszEnergy β t)^(1/2 : ℝ) * (2*rieszEnergy α s)^(p/2))
theorem radialEnergyPrefactor_pos {s p : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    0 < radialEnergyPrefactor s p := by
  have h₁ := sourceEnergyConstant_pos (by linarith : 0 < 2-s) (by linarith : 2-s < 1)
  have h₂ := sourceEnergyConstant_pos (by linarith : 0 < s) hs2
  unfold radialEnergyPrefactor
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h₂) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h₁) ENNReal.ofReal_ne_top).ne')
theorem radialEnergyPrefactor_ne_top {s p : ℝ} (hp : 0 ≤ p) :
    radialEnergyPrefactor s p ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
theorem radial_testNorm_energy_bound (α β : Measure Plane)
    [IsFiniteMeasure α] [IsFiniteMeasure β] {K : Set Plane} (hK : IsCompact K)
    (hα : ∀ᵐ z ∂α, z ∈ K) {D s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hp2 : p < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hD : 0 < D) (hupt : (2-s)*p < t) (htp : t < 2-p)
    (hdiam : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D)
    (hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D)
    (hx : ∀ᵐ x ∂β, ∀ᵐ y ∂α, y ≠ x) :
    radialEnergyPrefactor s p *
      (∫⁻ x, (sourceTestNorm q (α.map (sourceRadialUnit x)))^p ∂β) ≤
        radialEnergyMajorant α β D s t p := by
  let ε := fun n : ℕ => 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let J := fun n => ∫⁻ x, (∫⁻ θ in Ioc 0 (2*Real.pi),
    (sourceRadialDensity (fun y => ENNReal.ofReal
      (sourceSmoothDensity α (sourceMollifier (ε n) (hε n)) y)) x θ)^p) ∂β
  let c := radialEnergyPrefactor s p
  let R := radialEnergyMajorant α β D s t p
  have hc0 : c ≠ 0 := (radialEnergyPrefactor_pos hs1 hs2).ne'
  have hct : c ≠ ∞ := radialEnergyPrefactor_ne_top hpq.nonneg
  have hJ (n : ℕ) : c * J n ≤ R :=
    mollified_radial_density_energy_bound α β hK hα hpq hp2 hs1 hs2 hD hupt htp
      hdiam hbound (ε n) (hε n) (hε1 n)
  have hJ' (n : ℕ) : J n ≤ c⁻¹ * R := by
    calc
      J n = c⁻¹*(c*J n) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hc0 hct,one_mul]
      _ ≤ _ := mul_le_mul_right (hJ n) _
  have hl : liminf J atTop ≤ c⁻¹*R := by
    have h := liminf_le_liminf (f := atTop) (Eventually.of_forall hJ')
    simpa only [liminf_const] using h
  have hf := radial_testNorm_fatou α β hε hlim hpq hx
  calc
    _ ≤ c*(c⁻¹*R) := mul_le_mul_right (hf.trans hl) c
    _ = R := by rw [← mul_assoc,ENNReal.mul_inv_cancel hc0 hct,one_mul]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FiniteRadialTestEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem radialEnergyMajorant_lt_top (α β : Measure Plane) {D s t p : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (ht : 0 < t) (htp : t < 2-p)
    (hα : rieszEnergy α s < ∞) (hβ : rieszEnergy β t < ∞) :
    radialEnergyMajorant α β D s t p < ∞ := by
  unfold radialEnergyMajorant
  apply ENNReal.mul_lt_top
  · exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  · apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by linarith)
          (angularEnergyConstant_lt_top (div_pos ht (sub_pos.mpr hp2))
            ((div_lt_one (sub_pos.mpr hp2)).mpr htp)).ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hβ.ne)
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_lt_top (by norm_num) hα).ne
theorem finite_radial_testNorm_integral (α β : Measure Plane)
    [IsFiniteMeasure α] [IsFiniteMeasure β] {K : Set Plane} (hK : IsCompact K)
    (hαK : ∀ᵐ z ∂α, z ∈ K) {D s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hp2 : p < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hD : 0 < D) (hupt : (2-s)*p < t) (htp : t < 2-p)
    (hdiam : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D)
    (hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D)
    (hx : ∀ᵐ x ∂β, ∀ᵐ y ∂α, y ≠ x)
    (hα : rieszEnergy α s < ∞) (hβ : rieszEnergy β t < ∞) :
    (∫⁻ x, (sourceTestNorm q (α.map (sourceRadialUnit x)))^p ∂β) < ∞ := by
  have hb := radial_testNorm_energy_bound α β hK hαK hpq hp2 hs1 hs2 hD hupt htp
    hdiam hbound hx
  have ht : 0 < t := (mul_pos (by linarith : 0 < 2-s) hpq.pos).trans hupt
  have hR := radialEnergyMajorant_lt_top α β (D := D) hpq.pos hp2 ht htp hα hβ
  by_contra h
  have he : (∫⁻ x, (sourceTestNorm q (α.map (sourceRadialUnit x)))^p ∂β) = ∞ :=
    top_unique (not_lt.mp h)
  rw [he,ENNReal.mul_top (radialEnergyPrefactor_pos hs1 hs2).ne'] at hb
  exact (not_le_of_gt hR) hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialLpEnergy
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem finite_radial_Lp_integral (α β : Measure Plane)
    [IsFiniteMeasure α] [IsFiniteMeasure β] {K L : Set Plane}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : Disjoint K L)
    (hα : ∀ᵐ z ∂α, z ∈ K) (hβ : ∀ᵐ z ∂β, z ∈ L) {s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hp2 : p < 2) (hs1 : 1 < s) (hs2 : s < 2)
    (hupt : (2-s)*p < t) (htp : t < 2-p)
    (hEα : rieszEnergy α s < ∞) (hEβ : rieszEnergy β t < ∞) :
    (∫⁻ x, (sourceDensityNorm p (α.map (sourceRadialUnit x)))^p ∂β) < ∞ := by
  let D := Metric.diam (K ∪ L) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  have hdist {x y : Plane} (hx : x ∈ K ∪ L) (hy : y ∈ K ∪ L) : dist x y ≤ D :=
    (dist_le_diam_of_mem (hK.union hL).isBounded hx hy).trans
      (le_add_of_nonneg_right zero_le_one)
  have hdiam : ∀ᵐ z : Plane × Plane ∂β.prod β, dist z.1 z.2 ≤ D := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : Plane × Plane => dist z.1 z.2 ≤ D) ((isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet)).mpr
    filter_upwards [hβ] with x hx
    filter_upwards [hβ] with y hy
    exact hdist (Or.inr hx) (Or.inr hy)
  have hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D :=
    hβ.mono (fun x hx y hy => hdist (Or.inl hy) (Or.inr hx))
  have hx : ∀ᵐ x ∂β, ∀ᵐ y ∂α, y ≠ x := by
    filter_upwards [hβ] with x hx
    filter_upwards [hα] with y hy
    intro he
    exact Set.disjoint_left.mp hKL (he ▸ hy) hx
  simp_rw [← sourceTestNorm_eq_densityNorm _ hpq]
  exact finite_radial_testNorm_integral α β hK hα hpq hp2 hs1 hs2 hD hupt htp hdiam hbound hx hEα hEβ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FiniteRadialContinuity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.AtomlessRadialContinuity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem continuousAt_sourceRadialUnit_center (x y : Plane) (hy : y ≠ x) :
    ContinuousAt (fun z => sourceRadialUnit z y) x := by
  rw [ContinuousAt, tendsto_subtype_rng]
  change Tendsto (fun z => sourceRadialVector z y) (𝓝 x) (𝓝 (sourceRadialVector x y))
  rw [show sourceRadialVector x y = ‖y-x‖⁻¹ • (y-x) by simp [sourceRadialVector,hy]]
  have hd : ContinuousAt (fun z : Plane => y-z) x := (continuous_const.sub continuous_id).continuousAt
  have h := (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))).smul hd
  apply h.congr'
  have hne : ∀ᶠ z in 𝓝 x, z ≠ y := isClosed_singleton.isOpen_compl.mem_nhds hy.symm
  filter_upwards [hne] with z hz
  simp [sourceRadialVector, hz.symm]
theorem continuous_atomless_radial_test (α : Measure Plane) [IsFiniteMeasure α]
    [NullSingletonClass α] (F : BoundedContinuousFunction UnitCircle ℝ) :
    Continuous (fun x => ∫ ω, F ω ∂α.map (sourceRadialUnit x)) := by
  simp_rw [integral_map (measurable_sourceRadialUnit _).aemeasurable F.continuous.aestronglyMeasurable]
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun _ : Plane => ‖F‖)
  · exact Eventually.of_forall (fun z =>
      (F.continuous.measurable.comp (measurable_sourceRadialUnit z)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun z => Eventually.of_forall (fun y => F.norm_coe_le_norm _))
  · exact integrable_const _
  · filter_upwards [(show ∀ᵐ y ∂α, y ≠ x from by rw [ae_iff]; simp)] with y hy
    exact F.continuous.continuousAt.comp (continuousAt_sourceRadialUnit_center x y hy)
theorem sourceDensityNorm_atomless_radial_lowerSemicontinuous (α : Measure Plane)
    [IsFiniteMeasure α] [NullSingletonClass α] {p q : ℝ} (hpq : p.HolderConjugate q) :
    LowerSemicontinuous (fun x => sourceDensityNorm p (α.map (sourceRadialUnit x))) := by
  simp_rw [← sourceTestNorm_eq_densityNorm _ hpq]
  exact sourceTestNorm_lowerSemicontinuous _ _ (continuous_atomless_radial_test α)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CompactSublevel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
theorem exists_positive_compact_sublevel {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : Set X} (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (f : X → ℝ≥0∞) (hf : LowerSemicontinuous f)
    {p : ℝ} (hp : 0 < p) (hI : (∫⁻ x, (f x)^p ∂μ) < ∞) :
    ∃ A : Set X, IsCompact A ∧ A ⊆ K ∧ 0 < μ A ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ A, f x ≤ C := by
  let A : ℕ → Set X := fun n => K ∩ f ⁻¹' Iic (n : ℝ≥0∞)
  have hfinite : ∀ᵐ x ∂μ, f x < ∞ := by
    filter_upwards [ae_lt_top (hf.measurable.pow_const p) hI.ne] with x hx
    by_contra h
    have ht : f x = ∞ := top_unique (not_lt.mp h)
    rw [ht, ENNReal.top_rpow_of_pos hp] at hx
    exact lt_irrefl _ hx
  have hfull : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
    filter_upwards [hμ, hfinite] with x hx hfx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfx.ne
    exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ (A n) := by
    by_contra h
    have hz : ∀ n, μ (A n) = 0 := fun n => le_antisymm (not_lt.mp (fun hn => h ⟨n, hn⟩)) bot_le
    have hzero : μ (⋃ n, A n) = 0 := measure_iUnion_null hz
    have hc : μ (⋃ n, A n)ᶜ = 0 := by
      change μ {x | x ∉ ⋃ n, A n} = 0
      exact (ae_iff.mp hfull)
    have hu : μ univ = 0 := by
      rw [← union_compl_self (⋃ n, A n)]
      exact measure_union_null hzero hc
    simp at hu
  refine ⟨A n, hK.inter_right (hf.isClosed_preimage n), inter_subset_left, hn,
    n, ENNReal.natCast_ne_top n, fun x hx => hx.2⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.UniformRadialRestrictions
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
theorem radial_densityNorm_normalized_restrict_le (ν : ProbabilityMeasure Plane)
    (B : Set Plane) (hB : 0 < (ν : Measure Plane) B)
    (ν' : ProbabilityMeasure Plane)
    (hν' : (ν' : Measure Plane) = ((ν : Measure Plane) B)⁻¹ • (ν : Measure Plane).restrict B)
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : Plane) :
    sourceDensityNorm p ((ν' : Measure Plane).map (sourceRadialUnit x)) ≤
      ((ν : Measure Plane) B)⁻¹ * sourceDensityNorm p ((ν : Measure Plane).map (sourceRadialUnit x)) := by
  simp_rw [← sourceTestNorm_eq_densityNorm _ hpq]
  rw [hν', _oai_Measure_map_smul _ (measurable_sourceRadialUnit x).aemeasurable]
  exact (sourceTestNorm_smul_le _ _ (ENNReal.inv_ne_top.mpr hB.ne') q).trans
    (mul_le_mul_right (sourceTestNorm_mono _ _
      (Measure.map_mono Measure.restrict_le_self (measurable_sourceRadialUnit x)) q) _)
theorem uniform_restrictions_of_finite_radial_moments
    (μ₀ ν₀ : ProbabilityMeasure Plane)
    (hμK : IsCompact (μ₀ : Measure Plane).support)
    (hνK : IsCompact (ν₀ : Measure Plane).support)
    {s C p q : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hμball : BallBound μ₀ s C) (hνball : BallBound ν₀ s C)
    (hpq : p.HolderConjugate q)
    (hIμ : (∫⁻ x, (sourceDensityNorm p ((ν₀ : Measure Plane).map (sourceRadialUnit x)))^p ∂μ₀) < ∞)
    (hIν : (∫⁻ x, (sourceDensityNorm p ((μ₀ : Measure Plane).map (sourceRadialUnit x)))^p ∂ν₀) < ∞) :
    ∃ μ ν : ProbabilityMeasure Plane,
      IsCompact (μ : Measure Plane).support ∧ IsCompact (ν : Measure Plane).support ∧
      (μ : Measure Plane).support ⊆ (μ₀ : Measure Plane).support ∧
      (ν : Measure Plane).support ⊆ (ν₀ : Measure Plane).support ∧
      ∃ D : ℝ, 0 < D ∧ BallBound μ s D ∧ BallBound ν s D ∧
      ∃ K : ℝ≥0∞, K ≠ ∞ ∧
        (∀ x ∈ (μ : Measure Plane).support,
          sourceDensityNorm p ((ν : Measure Plane).map (sourceRadialUnit x)) ≤ K) ∧
        (∀ y ∈ (ν : Measure Plane).support,
          sourceDensityNorm p ((μ : Measure Plane).map (sourceRadialUnit y)) ≤ K) := by
  let := noAtoms_of_ball_bound μ₀ hs hμball
  let := noAtoms_of_ball_bound ν₀ hs hνball
  obtain ⟨A, hA, hAμ, hAp, KA, hKA, hAb⟩ := exists_positive_compact_sublevel
    (μ₀ : Measure Plane) hμK (μ₀ : Measure Plane).support_mem_ae
    (fun x => sourceDensityNorm p ((ν₀ : Measure Plane).map (sourceRadialUnit x)))
    (sourceDensityNorm_atomless_radial_lowerSemicontinuous ν₀ hpq) hpq.pos hIμ
  obtain ⟨B, hB, hBν, hBp, KB, hKB, hBb⟩ := exists_positive_compact_sublevel
    (ν₀ : Measure Plane) hνK (ν₀ : Measure Plane).support_mem_ae
    (fun x => sourceDensityNorm p ((μ₀ : Measure Plane).map (sourceRadialUnit x)))
    (sourceDensityNorm_atomless_radial_lowerSemicontinuous μ₀ hpq) hpq.pos hIν
  obtain ⟨μ, hμA, Dμ, hDμ, hbμ, heμ⟩ := normalized_restriction_ball_bound μ₀ hμball hC A hA.measurableSet hAp
  obtain ⟨ν, hνB, Dν, hDν, hbν, heν⟩ := normalized_restriction_ball_bound ν₀ hνball hC B hB.measurableSet hBp
  have hμsub := support_subset_carrier μ hA.isClosed hμA
  have hνsub := support_subset_carrier ν hB.isClosed hνB
  have heμ' : (μ : Measure Plane) = ((μ₀ : Measure Plane) A)⁻¹ • (μ₀ : Measure Plane).restrict A := by
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using heμ
  have heν' : (ν : Measure Plane) = ((ν₀ : Measure Plane) B)⁻¹ • (ν₀ : Measure Plane).restrict B := by
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using heν
  let K := max (((ν₀ : Measure Plane) B)⁻¹ * KA) (((μ₀ : Measure Plane) A)⁻¹ * KB)
  refine ⟨μ, ν, hA.of_isClosed_subset Measure.isClosed_support hμsub,
    hB.of_isClosed_subset Measure.isClosed_support hνsub, hμsub.trans hAμ, hνsub.trans hBν,
    max Dμ Dν, hDμ.trans_le (le_max_left _ _), ?_, ?_, K, ?_, ?_, ?_⟩
  · intro x r hr
    exact (hbμ x r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro x r hr
    exact (hbν x r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · exact ne_of_lt (max_lt (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hBp.ne').lt_top hKA.lt_top)
      (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hAp.ne').lt_top hKB.lt_top))
  · intro x hx
    exact (radial_densityNorm_normalized_restrict_le ν₀ B hBp ν heν' hpq x).trans
      ((mul_le_mul_right (hAb x (hμsub hx)) _).trans (le_max_left _ _))
  · intro y hy
    exact (radial_densityNorm_normalized_restrict_le μ₀ A hAp μ heμ' hpq y).trans
      ((mul_le_mul_right (hBb y (hνsub hy)) _).trans (le_max_right _ _))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SourceRadialSetup
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RootSimilarityMeasures
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem dilate_ball_preimage {s : ℝ} (hs : 0 < s) (x : Plane) (r : ℝ) :
    (fun y : Plane => s • y) ⁻¹' ball x r = ball (s⁻¹ • x) (r/s) := by
  ext y
  simp only [mem_preimage,mem_ball]
  have he : dist (s • y) x = s*dist y (s⁻¹ • x) := by
    calc
      _ = dist (s • y) (s • (s⁻¹ • x)) := by rw [smul_inv_smul₀ hs.ne']
      _ = _ := by rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hs]
  rw [he,lt_div_iff₀ hs,mul_comm s]
theorem BallBound.dilate {ρ : Measure Plane} {u C s : ℝ}
    (hb : BallBound ρ u C) (hs : 0 < s) :
    BallBound (ρ.map (fun x : Plane => s • x)) u (C/s^u) := by
  intro x r hr
  rw [Measure.map_apply (by fun_prop) measurableSet_ball,dilate_ball_preimage hs]
  apply (hb (s⁻¹ • x) (r/s) (by positivity)).trans_eq
  congr 1
  rw [Real.div_rpow hr.le hs.le]
  ring
theorem dilate_carried_compact (ρ : Measure Plane) (A : Set Plane)
    (hA : IsCompact A) (hρ : ρ Aᶜ = 0) (s : ℝ) :
    (ρ.map (fun x : Plane => s • x)) ((fun x : Plane => s • x) '' A)ᶜ = 0 := by
  rw [Measure.map_apply (by fun_prop) (hA.image (by fun_prop)).measurableSet.compl]
  apply measure_mono_null _ hρ
  intro x hx hmem
  exact hx ⟨x,hmem,rfl⟩
theorem distanceSet_dilate (E : Set Plane) {s : ℝ} (hs : 0 < s) :
    distanceSet ((fun x : Plane => s • x) '' E) = (fun r : ℝ => s*r) '' distanceSet E := by
  ext r
  constructor
  · rintro ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,hr⟩
    refine ⟨dist a b,⟨a,ha,b,hb,rfl⟩,?_⟩
    simpa only [dist_smul₀,Real.norm_eq_abs,abs_of_pos hs] using hr
  · rintro ⟨t,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨s • x,⟨x,hx,rfl⟩,s • y,⟨y,hy,rfl⟩,by simp [dist_smul₀,abs_of_pos hs]⟩
theorem distanceSet_positive_of_dilate (E : Set Plane) {s : ℝ} (hs : 0 < s)
    (hpos : 0 < volume (distanceSet ((fun x : Plane => s • x) '' E))) :
    0 < volume (distanceSet E) := by
  rw [distanceSet_dilate E hs] at hpos
  have he : (fun r : ℝ => s*r) '' distanceSet E = (fun r : ℝ => s⁻¹*r) ⁻¹' distanceSet E := by
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      simpa only [mem_preimage,inv_mul_cancel_left₀ hs.ne'] using ht
    · intro hr
      exact ⟨s⁻¹*r,hr,mul_inv_cancel_left₀ hs.ne' r⟩
  rw [he,Real.volume_preimage_mul_left (inv_ne_zero hs.ne')] at hpos
  exact (ENNReal.mul_pos_iff.mp hpos).2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.Published
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public def PublishedPlanarRadialMoment : Prop :=
  ∀ (α β : ProbabilityMeasure Plane) (δ : ℝ), 0 < δ → δ < 1 →
    IsCompact (α : Measure Plane).support →
    IsCompact (β : Measure Plane).support →
    Disjoint (α : Measure Plane).support (β : Measure Plane).support →
    rieszEnergy α (1 + δ / 2) < ∞ →
    rieszEnergy β (1 - δ / 4) < ∞ →
    (∫⁻ x, (sourceDensityNorm (1 + δ / 8)
      ((α : Measure Plane).map (sourceRadialUnit x))) ^ (1 + δ / 8) ∂β) < ∞
theorem compact_neighborhood_probability_for_published_radial (E : Set Plane) (hE : IsCompact E)
    (ζ : ProbabilityMeasure Plane) (hζ : (ζ : Measure Plane) Eᶜ = 0)
    {u C : ℝ} (hC : 0 < C) (hball : BallBound ζ u C)
    (x : Plane) (hx : x ∈ (ζ : Measure Plane).support) {r : ℝ} (hr : 0 < r) :
    ∃ μ : ProbabilityMeasure Plane, (μ : Measure Plane) (E ∩ closedBall x r)ᶜ = 0 ∧
      ∃ D : ℝ, 0 < D ∧ BallBound μ u D := by
  have hpos : 0 < (ζ : Measure Plane) (E ∩ closedBall x r) := by
    have hp := ((ζ : Measure Plane).mem_support_iff_forall x).mp hx (ball x r) (ball_mem_nhds x hr)
    have hsub : ball x r ⊆ (E ∩ closedBall x r) ∪ Eᶜ := by
      intro z hz
      by_cases he : z ∈ E
      · exact Or.inl ⟨he,ball_subset_closedBall hz⟩
      · exact Or.inr he
    have hb := (measure_mono hsub).trans (measure_union_le _ _ (μ := (ζ : Measure Plane)))
    rw [hζ,add_zero] at hb
    exact hp.trans_le hb
  obtain ⟨μ,hμ,D,hD,hb,_⟩ := normalized_restriction_ball_bound ζ hball hC
    (E ∩ closedBall x r) (hE.measurableSet.inter measurableSet_closedBall) hpos
  exact ⟨μ,hμ,D,hD,hb⟩
theorem source_uniform_radial_restrictions_of_published_radial
    (hOrponen : PublishedPlanarRadialMoment) (μ₀ ν₀ : ProbabilityMeasure Plane)
    (hμK : IsCompact (μ₀ : Measure Plane).support)
    (hνK : IsCompact (ν₀ : Measure Plane).support)
    (hsep : Disjoint (μ₀ : Measure Plane).support (ν₀ : Measure Plane).support)
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (hμball : BallBound μ₀ (1+δ) C) (hνball : BallBound ν₀ (1+δ) C) :
    ∃ μ ν : ProbabilityMeasure Plane,
      IsCompact (μ : Measure Plane).support ∧ IsCompact (ν : Measure Plane).support ∧
      (μ : Measure Plane).support ⊆ (μ₀ : Measure Plane).support ∧
      (ν : Measure Plane).support ⊆ (ν₀ : Measure Plane).support ∧
      ∃ D : ℝ, 0 < D ∧ BallBound μ (1+δ) D ∧ BallBound ν (1+δ) D ∧
      ∃ K : ℝ≥0∞, K ≠ ∞ ∧
        (∀ x ∈ (μ : Measure Plane).support,
          sourceDensityNorm (1+δ/8) ((ν : Measure Plane).map (sourceRadialUnit x)) ≤ K) ∧
        (∀ y ∈ (ν : Measure Plane).support,
          sourceDensityNorm (1+δ/8) ((μ : Measure Plane).map (sourceRadialUnit y)) ≤ K) := by
  obtain ⟨hs1, _, hp1, _, ht0, _, _, hsδ, htδ⟩ := radial_parameters hδ hδ1
  have hpq : (1+δ/8).HolderConjugate ((1+δ/8)/((1+δ/8)-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
  have hIμ := hOrponen ν₀ μ₀ δ hδ hδ1 hνK hμK hsep.symm
    (rieszEnergy_lt_top_of_ball_bound ν₀ (zero_lt_one.trans hs1) hsδ hνball)
    (rieszEnergy_lt_top_of_ball_bound μ₀ ht0 htδ hμball)
  have hIν := hOrponen μ₀ ν₀ δ hδ hδ1 hμK hνK hsep
    (rieszEnergy_lt_top_of_ball_bound μ₀ (zero_lt_one.trans hs1) hsδ hμball)
    (rieszEnergy_lt_top_of_ball_bound ν₀ ht0 htδ hνball)
  exact uniform_restrictions_of_finite_radial_moments μ₀ ν₀ hμK hνK
    (add_pos zero_lt_one hδ) hC hμball hνball hpq hIμ hIν
theorem exists_normalized_root_setup_of_published_radial
    (hOrponen : PublishedPlanarRadialMoment) (E : Set Plane) (hE : IsCompact E) (hd : 1 < dimH E) :
    ∃ δ s : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < s ∧
      ∃ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) ∧
        dist (Q 0).center (Q 1).center = 250 ∧
      ∃ μ ν : ProbabilityMeasure Plane,
        IsCompact (μ : Measure Plane).support ∧ IsCompact (ν : Measure Plane).support ∧
        (μ : Measure Plane).support ⊆ (fun x : Plane => s • x) '' E ∧
        (ν : Measure Plane).support ⊆ (fun x : Plane => s • x) '' E ∧
        (μ : Measure Plane).support ⊆ (Q 0).carrier ∧
        (ν : Measure Plane).support ⊆ (Q 1).carrier ∧
        (μ : Measure Plane) (Q 0).carrierᶜ = 0 ∧ (ν : Measure Plane) (Q 1).carrierᶜ = 0 ∧
      ∃ C : ℝ, 0 < C ∧ BallBound μ (1+δ) C ∧ BallBound ν (1+δ) C ∧
      ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
        (∀ x ∈ (μ : Measure Plane).support,
          sourceDensityNorm (1+δ/8) ((ν : Measure Plane).map (sourceRadialUnit x)) ≤ K) ∧
        (∀ y ∈ (ν : Measure Plane).support,
          sourceDensityNorm (1+δ/8) ((μ : Measure Plane).map (sourceRadialUnit y)) ≤ K) := by
  obtain ⟨δ,hδ,hδ1,ζ,hζ,hna,C,hC,hball,_⟩ := exists_frostman_above_one E hE hd
  let := hna
  obtain ⟨x,hx,y,hy,hxy⟩ := exists_distinct_support_points ζ
  let r := dist x y/1000
  let s := 250/dist x y
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hr : 0 < r := by dsimp only [r]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  obtain ⟨μ₀,hμ₀,Cμ,hCμ,hbμ⟩ := compact_neighborhood_probability_for_published_radial E hE ζ hζ hC hball x hx hr
  obtain ⟨ν₀,hν₀,Cν,hCν,hbν⟩ := compact_neighborhood_probability_for_published_radial E hE ζ hζ hC hball y hy hr
  let f : Plane → Plane := fun z => s • z
  have hfc : Continuous f := by dsimp only [f]; (have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; fun_prop)
  let μ₁ := μ₀.map hfc.measurable.aemeasurable
  let ν₁ := ν₀.map hfc.measurable.aemeasurable
  let Q : Fin 2 → DyadicSquare := ![(rootPatchEnvelope x r).dilate s,(rootPatchEnvelope y r).dilate s]
  have hgeo := normalized_root_patch_geometry x y hxy
  have hQ (l : Fin 2) : (Q l).side = 1 := by
    fin_cases l
    · exact hgeo.2.1
    · exact hgeo.2.2.1
  have hcent : dist (Q 0).center (Q 1).center = 250 := hgeo.2.2.2.1
  have hAK : IsCompact (f '' (E ∩ closedBall x r)) := (hE.inter_right isClosed_closedBall).image hfc
  have hBK : IsCompact (f '' (E ∩ closedBall y r)) := (hE.inter_right isClosed_closedBall).image hfc
  have hμA : (μ₁ : Measure Plane).support ⊆ f '' (E ∩ closedBall x r) :=
    support_subset_carrier μ₁ hAK.isClosed (dilate_carried_compact μ₀ _
      (hE.inter_right isClosed_closedBall) hμ₀ s)
  have hνB : (ν₁ : Measure Plane).support ⊆ f '' (E ∩ closedBall y r) :=
    support_subset_carrier ν₁ hBK.isClosed (dilate_carried_compact ν₀ _
      (hE.inter_right isClosed_closedBall) hν₀ s)
  have hμK := hAK.of_isClosed_subset Measure.isClosed_support hμA
  have hνK := hBK.of_isClosed_subset Measure.isClosed_support hνB
  have hμQ : (μ₁ : Measure Plane).support ⊆ (Q 0).carrier :=
    hμA.trans ((image_mono inter_subset_right).trans hgeo.2.2.2.2.1)
  have hνQ : (ν₁ : Measure Plane).support ⊆ (Q 1).carrier :=
    hνB.trans ((image_mono inter_subset_right).trans hgeo.2.2.2.2.2)
  have hsep : Disjoint (μ₁ : Measure Plane).support (ν₁ : Measure Plane).support := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hx := (Q 0).dist_center_le_three_quarters (by rw [hQ 0]; norm_num) (hμQ hz)
    have hy := (Q 1).dist_center_le_three_quarters (by rw [hQ 1]; norm_num) (hνQ hz')
    have ht := dist_triangle (Q 0).center z (Q 1).center
    rw [hQ 0] at hx
    rw [hQ 1] at hy
    rw [hcent, dist_comm (Q 0).center z] at ht
    linarith
  let D := max (Cμ/s^(1+δ)) (Cν/s^(1+δ))
  have hD : 0 < D := (by positivity : 0 < Cμ/s^(1+δ)).trans_le (le_max_left _ _)
  have hbμ₁ : BallBound μ₁ (1+δ) D := by
    intro z a ha
    exact ((hbμ.dilate hs) z a ha).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hbν₁ : BallBound ν₁ (1+δ) D := by
    intro z a ha
    exact ((hbν.dilate hs) z a ha).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  obtain ⟨μ,ν,hμK',hνK',hμsub,hνsub,D',hD',hbμ',hbν',K,hK,hU,hV⟩ :=
    source_uniform_radial_restrictions_of_published_radial hOrponen μ₁ ν₁ hμK hνK hsep hδ hδ1 hD hbμ₁ hbν₁
  have hμQ' := hμsub.trans hμQ
  have hνQ' := hνsub.trans hνQ
  refine ⟨δ,s,hδ,hδ1,hs,Q,hQ,hcent,μ,ν,hμK',hνK',
    hμsub.trans (hμA.trans (image_mono inter_subset_left)),
    hνsub.trans (hνB.trans (image_mono inter_subset_left)),hμQ',hνQ',?_,?_,
    D',hD',hbμ',hbν',K,hK,hU,hV⟩
  · exact measure_mono_null (compl_subset_compl.mpr hμQ') (μ : Measure Plane).support_mem_ae
  · exact measure_mono_null (compl_subset_compl.mpr hνQ') (ν : Measure Plane).support_mem_ae
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.MaskLoss
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem masked_pushforward_decomposition {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (w m : α → ℝ≥0∞)
    (hw : Measurable w) (hm : Measurable m) (hm1 : ∀ x, m x ≤ 1) :
    (μ.withDensity w).map f =
      (μ.withDensity (fun x => w x*m x)).map f +
      (μ.withDensity (fun x => w x*(1-m x))).map f := by
  have hd : μ.withDensity w =
      μ.withDensity (fun x => w x*m x) + μ.withDensity (fun x => w x*(1-m x)) := by
    rw [← withDensity_add_left (μ := μ)
      (show Measurable (fun x => w x*m x) from hw.mul hm)
      (fun x => w x*(1-m x))]
    congr 1
    funext x
    dsimp
    rw [← mul_add, add_tsub_cancel_of_le (hm1 x), mul_one]
  rw [hd, Measure.map_add _ _ hf]
theorem removed_pushforward_mass_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (w m : α → ℝ≥0∞)
    (bad : Set α) (C : ℝ≥0∞)
    (hbound : ∀ᵐ x ∂μ, w x ≤ C)
    (hout : ∀ᵐ x ∂μ, x ∉ bad → m x = 1) :
    (μ.withDensity (fun x => w x*(1-m x))).map f univ ≤ C*μ bad := by
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    (∫⁻ x, w x*(1-m x) ∂μ) ≤ ∫⁻ x, bad.indicator (fun _ => C) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound,hout] with x hx houtx
      by_cases hxb : x ∈ bad
      · rw [Set.indicator_of_mem hxb]
        calc
          w x*(1-m x) ≤ w x*1 := mul_le_mul_right tsub_le_self _
          _ ≤ C := by simpa only [mul_one] using hx
      · rw [Set.indicator_of_notMem hxb, houtx hxb, tsub_self, mul_zero]
    _ ≤ C*μ bad := lintegral_indicator_const_le bad C
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.TotalVariation
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem totalVariation_sub_of_add {α : Type*} [MeasurableSpace α]
    (τ σ ρ : Measure α) [IsFiniteMeasure τ] [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (h : τ = σ+ρ) : (τ.toSignedMeasure-σ.toSignedMeasure).totalVariation = ρ := by
  have heq : τ.toSignedMeasure = σ.toSignedMeasure+ρ.toSignedMeasure := by
    calc
      τ.toSignedMeasure = (σ+ρ).toSignedMeasure := Measure.toSignedMeasure_congr h
      _ = σ.toSignedMeasure+ρ.toSignedMeasure := Measure.toSignedMeasure_add σ ρ
  rw [heq, add_sub_cancel_left, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_toSignedMeasure]
theorem finite_summands {α : Type*} [MeasurableSpace α]
    (τ σ ρ : Measure α) [IsFiniteMeasure τ] (h : τ = σ+ρ) :
    IsFiniteMeasure σ ∧ IsFiniteMeasure ρ := by
  have hσ : σ ≤ τ := by
    rw [h]
    apply Measure.le_iff.mpr
    intro s _
    simp only [Measure.add_apply]
    exact le_add_right le_rfl
  have hρ : ρ ≤ τ := by
    rw [h]
    apply Measure.le_iff.mpr
    intro s _
    simp only [Measure.add_apply]
    exact le_add_left le_rfl
  exact ⟨isFiniteMeasure_of_le τ hσ,isFiniteMeasure_of_le τ hρ⟩
theorem masked_totalVariation_bound {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (w m : α → ℝ≥0∞)
    (hw : Measurable w) (hm : Measurable m) (hm1 : ∀ x, m x ≤ 1)
    [IsFiniteMeasure (μ.withDensity w)] (bad : Set α) (C : ℝ≥0∞)
    (hbound : ∀ᵐ x ∂μ, w x ≤ C)
    (hout : ∀ᵐ x ∂μ, x ∉ bad → m x = 1) :
    ∃ (σ ρ : Measure β) (_hσ : IsFiniteMeasure σ) (_hρ : IsFiniteMeasure ρ),
      σ = (μ.withDensity (fun x => w x*m x)).map f ∧
      ρ = (μ.withDensity (fun x => w x*(1-m x))).map f ∧
      (((μ.withDensity w).map f).toSignedMeasure-σ.toSignedMeasure).totalVariation univ
        ≤ C*μ bad := by
  let τ := (μ.withDensity w).map f
  let σ := (μ.withDensity (fun x => w x*m x)).map f
  let ρ := (μ.withDensity (fun x => w x*(1-m x))).map f
  have hdec : τ = σ+ρ := masked_pushforward_decomposition μ f hf w m hw hm hm1
  obtain ⟨hσ,hρ⟩ := finite_summands τ σ ρ hdec
  let := hσ
  let := hρ
  refine ⟨σ,ρ,hσ,hρ,rfl,rfl,?_⟩
  rw [totalVariation_sub_of_add τ σ ρ hdec]
  exact removed_pushforward_mass_le μ f hf w m bad C hbound hout
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.Shells
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set ComplexConjugate
open scoped ENNReal
public noncomputable def dyadicShell (N : ℕ) : Set ℝ :=
  {r | (2 : ℝ)^((N : ℝ)-1) ≤ |r| ∧ |r| ≤ (2 : ℝ)^((N : ℝ)+1)}
theorem dyadicShell_compact (N : ℕ) : IsCompact (dyadicShell N) := by
  have hc : IsClosed (dyadicShell N) :=
    (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro r hr
  exact abs_le.mp hr.2
theorem shell_energy_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (N : ℕ) :
    IntegrableOn (fun r => ‖charFun μ r‖^2) (dyadicShell N) volume := by
  exact ((continuous_charFun.norm.pow 2).continuousOn).integrableOn_compact
    (dyadicShell_compact N)
public noncomputable def shellEnergy (μ : Measure ℝ) (N : ℕ) : ℝ :=
  ∫ r in dyadicShell N, ‖charFun μ r‖^2
theorem fourier_energy_even (μ : Measure ℝ) (r : ℝ) :
    ‖charFun μ (-r)‖^2 = ‖charFun μ r‖^2 := by
  rw [charFun_neg]
  simp
public noncomputable def variationDistance (τ σ : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ((τ : Measure ℝ).toSignedMeasure-(σ : Measure ℝ).toSignedMeasure).totalVariation univ
public def HasShellApproximations (τ : FiniteMeasure ℝ) : Prop :=
  ∃ τN : ℕ → FiniteMeasure ℝ, ∃ η γ Ctv Cshell : ℝ,
    0 < η ∧ 0 < γ ∧ 0 < Ctv ∧ 0 < Cshell ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      variationDistance τ (τN N) ≤ ENNReal.ofReal (Ctv*(2 : ℝ)^(-η*(N : ℝ))) ∧
      shellEnergy (τN N) N ≤ Cshell*(2 : ℝ)^(-γ*(N : ℝ))
public def ShellCriterionTarget : Prop :=
  ∀ τ : FiniteMeasure ℝ, HasShellApproximations τ → (τ : Measure ℝ) ≪ volume
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.SmoothShellPartition
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def sourceShellBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public noncomputable def sourceShellLowpass (n : ℕ) (r : ℝ) : ℝ := sourceShellBump (r/(2:ℝ)^n)
public noncomputable def sourceShellBand (n : ℕ) (r : ℝ) : ℝ := sourceShellLowpass (n+1) r - sourceShellLowpass n r
theorem sourceShellLowpass_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sourceShellLowpass n) :=
  sourceShellBump.contDiff.comp (contDiff_id.div_const _)
theorem sourceShellBand_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sourceShellBand n) :=
  (sourceShellLowpass_smooth (n+1)).sub (sourceShellLowpass_smooth n)
theorem sourceShellLowpass_one (n : ℕ) {r : ℝ} (hr : |r| ≤ (2:ℝ)^n) :
    sourceShellLowpass n r = 1 := by
  apply sourceShellBump.one_of_mem_closedBall
  change dist (r/(2:ℝ)^n) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  exact (div_le_one (by positivity)).mpr hr
theorem sourceShellLowpass_zero (n : ℕ) {r : ℝ} (hr : (2:ℝ)^(n+1) ≤ |r|) :
    sourceShellLowpass n r = 0 := by
  apply sourceShellBump.zero_of_le_dist
  change 2 ≤ dist (r/(2:ℝ)^n) 0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa [pow_succ, mul_comm] using hr
theorem sourceShellBand_abs_le (n : ℕ) (r : ℝ) : |sourceShellBand n r| ≤ 1 := by
  have ha : 0 ≤ sourceShellLowpass (n+1) r := sourceShellBump.nonneg
  have hb : sourceShellLowpass (n+1) r ≤ 1 := sourceShellBump.le_one
  have hc : 0 ≤ sourceShellLowpass n r := sourceShellBump.nonneg
  have hd : sourceShellLowpass n r ≤ 1 := sourceShellBump.le_one
  rw [sourceShellBand, abs_le]
  constructor <;> linarith
theorem sourceShellBand_support_bounds (n : ℕ) {r : ℝ} (hr : sourceShellBand n r ≠ 0) :
    (2:ℝ)^n ≤ |r| ∧ |r| ≤ (2:ℝ)^(n+2) := by
  have hpow : (2:ℝ)^n ≤ 2^(n+1) := by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]
  constructor
  · by_contra h
    have hle : |r| ≤ (2:ℝ)^n := (not_le.mp h).le
    exact hr (by rw [sourceShellBand, sourceShellLowpass_one (n+1) (hle.trans hpow),
      sourceShellLowpass_one n hle, sub_self])
  · by_contra h
    have hle : (2:ℝ)^(n+2) ≤ |r| := (not_le.mp h).le
    have hpow' : (2:ℝ)^(n+1) ≤ 2^(n+2) := by
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    exact hr (by rw [sourceShellBand, sourceShellLowpass_zero (n+1) hle,
      sourceShellLowpass_zero n (hpow'.trans hle), sub_self])
theorem sourceShellBand_support (n : ℕ) : Function.support (sourceShellBand n) ⊆ dyadicShell (n+1) := by
  intro r hr
  have h := sourceShellBand_support_bounds n hr
  change (2:ℝ)^((↑(n+1 : ℕ):ℝ)-1) ≤ |r| ∧ |r| ≤ (2:ℝ)^((↑(n+1 : ℕ):ℝ)+1)
  rw [show (↑(n+1 : ℕ):ℝ)-1 = (n:ℝ) by push_cast; ring,
    show (↑(n+1 : ℕ):ℝ)+1 = (↑(n+2 : ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast]
  exact h
theorem sourceShellBand_compact (n : ℕ) : HasCompactSupport (sourceShellBand n) :=
  HasCompactSupport.intro (dyadicShell_compact (n+1)) (fun r hr => by
    by_contra h
    exact hr (sourceShellBand_support n h))
theorem sourceShellPartition_telescope (n : ℕ) (r : ℝ) :
    sourceShellLowpass 0 r + ∑ k ∈ Finset.range n, sourceShellBand k r = sourceShellLowpass n r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, sourceShellBand]; ring
theorem sourceShellLowpass_tendsto (r : ℝ) :
    Tendsto (fun n => sourceShellLowpass n r) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => r/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have h := sourceShellBump.continuous.continuousAt.tendsto.comp ht
  have hz : sourceShellBump (0:ℝ) = 1 := sourceShellBump.one_of_mem_closedBall (by
    change dist (0:ℝ) 0 ≤ 1
    norm_num)
  simpa only [sourceShellLowpass, hz, Function.comp_def] using h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceAssemblyParameters
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
theorem exists_source_assembly_parameters {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ β lam sig kap : ℝ, β = δ/10 ∧ 0 < lam ∧ lam < δ/1000 ∧ 0 < sig ∧
      0 < kap ∧ 1000000*kap < β ∧ sig < kap/1000 ∧
      10000000*(lam+sig)/kap < β/100 := by
  let kap := δ/1000000000
  let lam := δ^2/1000000000000000000000000
  have hd2 : 0 < δ^2 := sq_pos_of_pos hδ
  have hd2δ : δ^2 < δ := by nlinarith
  have hkap : 0 < kap := by dsimp only [kap]; positivity
  refine ⟨δ/10,lam,lam,kap,rfl,?_,?_,?_,hkap,?_,?_,?_⟩
  · dsimp only [lam]; positivity
  · dsimp only [lam]; nlinarith
  · dsimp only [lam]; positivity
  · dsimp only [kap]; linarith
  · dsimp only [lam,kap]; nlinarith
  · apply (div_lt_iff₀ hkap).mpr
    dsimp only [lam,kap]
    nlinarith
public noncomputable def assemblyShellBump : ContDiffBump (5/4 : ℝ) where
  rIn := 3/4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem exists_assembly_shell_cutoff :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ x, 0 ≤ Ψ x) ∧
      (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) ∧
      (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) := by
  refine ⟨assemblyShellBump,assemblyShellBump.contDiff,fun _ => assemblyShellBump.nonneg,?_,?_⟩
  · intro x hx
    have hh : dist x (5/4:ℝ) < 1 := by
      by_contra hn
      exact hx (assemblyShellBump.zero_of_le_dist (not_lt.mp hn))
    rw [Real.dist_eq,abs_lt] at hh
    constructor <;> linarith
  · intro x hx
    have hh : x ∈ closedBall (5/4:ℝ) assemblyShellBump.rIn := by
      change dist x (5/4:ℝ) ≤ 3/4
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    rw [assemblyShellBump.one_of_mem_closedBall hh]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DistributionAbsoluteContinuity
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped ENNReal
 theorem locallyIntegrable_rnDeriv_smul (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (hac : μ ≪ ν) (f : ℝ → ℂ) (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun x => (μ.rnDeriv ν x).toReal • f x) ν := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hi := (integrable_rnDeriv_smul_iff hac).mpr
    ((hf.integrableOn_isCompact hK).integrable_indicator hK.measurableSet)
  apply (integrable_indicator_iff hK.measurableSet).mp
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ K <;> simp [hx]
 theorem absolutelyContinuous_of_smooth_test_density (τ : Measure ℝ) [IsFiniteMeasure τ]
    (f : ℝ → ℂ) (hf : LocallyIntegrable f volume)
    (ht : ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      (∫ x, (g x : ℂ) ∂τ) = ∫ x, g x • f x) : τ ≪ volume := by
  let μ : Measure ℝ := τ+volume
  have hτ : τ ≪ μ := Measure.absolutelyContinuous_of_le (by
    apply Measure.le_iff.mpr
    intro s _
    exact le_add_right le_rfl)
  have hv : volume ≪ μ := Measure.absolutelyContinuous_of_le (by
    apply Measure.le_iff.mpr
    intro s _
    exact le_add_left le_rfl)
  let a : ℝ → ℂ := fun x => ((τ.rnDeriv μ x).toReal : ℂ)
  let b : ℝ → ℂ := fun x => (volume.rnDeriv μ x).toReal • f x
  have ha : LocallyIntegrable a μ := by
    simpa only [smul_eq_mul, Complex.real_smul, mul_one] using
      locallyIntegrable_rnDeriv_smul τ μ hτ (fun _ => (1:ℂ))
        (continuous_const.locallyIntegrable)
  have hb : LocallyIntegrable b μ := locallyIntegrable_rnDeriv_smul volume μ hv f hf
  have hab : a =ᵐ[μ] b := by
    apply ae_eq_of_integral_contDiff_smul_eq ha hb
    intro g hg hc
    calc
      _ = ∫ x, (τ.rnDeriv μ x).toReal • (g x : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp [a, Complex.real_smul, mul_comm]
      _ = ∫ x, (g x : ℂ) ∂τ := integral_rnDeriv_smul hτ
      _ = ∫ x, g x • f x := ht g hg hc
      _ = ∫ x, (volume.rnDeriv μ x).toReal • (g x • f x) ∂μ :=
        (integral_rnDeriv_smul hv).symm
      _ = _ := by simp only [b, smul_comm (g _) ((volume.rnDeriv μ _).toReal)]
  intro S hS
  have hS' : ∀ᵐ x ∂volume, x ∉ S := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hS
  rw [← Measure.withDensity_rnDeriv_eq volume μ hv] at hS'
  have hz := (ae_withDensity_iff (Measure.measurable_rnDeriv volume μ)).mp hS'
  have hgoal : ∀ᵐ x ∂τ, x ∉ S := by
    rw [← Measure.withDensity_rnDeriv_eq τ μ hτ]
    apply (ae_withDensity_iff (Measure.measurable_rnDeriv τ μ)).mpr
    filter_upwards [hz,hab,Measure.rnDeriv_lt_top τ μ] with x hx he hfin
    intro hax hxS
    have hzero : volume.rnDeriv μ x = 0 := by
      by_contra hn
      exact hx hn hxS
    have hzreal : (τ.rnDeriv μ x).toReal = 0 := by
      have he' : ((τ.rnDeriv μ x).toReal : ℂ) = 0 := by
        simpa only [a,b,hzero,ENNReal.toReal_zero,zero_smul] using he
      exact Complex.ofReal_eq_zero.mp he'
    have heq := ENNReal.ofReal_toReal hfin.ne
    rw [hzreal, ENNReal.ofReal_zero] at heq
    exact hax heq.symm
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hgoal
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellKernels
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped SchwartzMap FourierTransform
theorem fourier_real_dilate (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    𝓕 (fun r => f (r/a)) x = |a| • 𝓕 f (a*x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_div
    (fun r : ℝ => Complex.exp (↑(-2 * Real.pi * r * (a*x)) * Complex.I) • f r) a
  rw [← h]
  apply integral_congr_ae
  filter_upwards with r
  have he : -2 * Real.pi * (r/a) * (a*x) = -2 * Real.pi * r * x := by field_simp
  rw [he]
public noncomputable def sourceInverseKernel (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2*Real.pi)⁻¹ • 𝓕 f (x/(2*Real.pi))
theorem sourceInverseKernel_formula (f : ℝ → ℂ) (x : ℝ) :
    sourceInverseKernel f x = (2*Real.pi)⁻¹ •
      ∫ r, Complex.exp (↑(-x*r) * Complex.I) * f r := by
  rw [sourceInverseKernel, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  have he : -2 * Real.pi * r * (x/(2*Real.pi)) = -x*r := by
    field_simp
  rw [he, smul_eq_mul]
theorem sourceInverseKernel_dilate (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    sourceInverseKernel (fun r => f (r/a)) x = |a| • sourceInverseKernel f (a*x) := by
  rw [sourceInverseKernel, fourier_real_dilate f ha]
  have he : a*(x/(2*Real.pi)) = (a*x)/(2*Real.pi) := by ring
  rw [he, smul_comm]
  rfl
public noncomputable def sourceShellSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((sourceShellBand_compact n).toSchwartzMap (sourceShellBand_smooth n)).postcompCLM
    Complex.ofRealCLM
@[simp] theorem sourceShellSchwartz_apply (n : ℕ) (r : ℝ) :
    sourceShellSchwartz n r = (sourceShellBand n r : ℂ) := rfl
public noncomputable def sourceShellKernel (n : ℕ) : ℝ → ℂ := sourceInverseKernel (sourceShellSchwartz n)
theorem sourceShellKernel_integrable (n : ℕ) : Integrable (sourceShellKernel n) := by
  have h := ((𝓕 (sourceShellSchwartz n)).integrable.comp_div
    (by positivity : 2*Real.pi ≠ 0)).smul ((2*Real.pi)⁻¹)
  change Integrable (fun x => (2*Real.pi)⁻¹ • 𝓕 (⇑(sourceShellSchwartz n)) (x/(2*Real.pi)))
  convert h using 1
  funext x
  rw [Pi.smul_apply, SchwartzMap.fourier_coe]
theorem sourceShellBand_dilate (n : ℕ) (r : ℝ) :
    sourceShellBand n r = sourceShellBand 0 (r/(2:ℝ)^n) := by
  simp only [sourceShellBand, sourceShellLowpass, zero_add, pow_zero, pow_one, div_one]
  congr 1
  rw [pow_succ, div_div]
theorem sourceShellKernel_dilate (n : ℕ) (x : ℝ) :
    sourceShellKernel n x = (2:ℝ)^n • sourceShellKernel 0 ((2:ℝ)^n*x) := by
  have he : (sourceShellSchwartz n : ℝ → ℂ) =
      fun r => sourceShellSchwartz 0 (r/(2:ℝ)^n) := by
    funext r
    simp only [sourceShellSchwartz_apply, sourceShellBand_dilate n r]
  rw [sourceShellKernel, he, sourceInverseKernel_dilate _ (by positivity),
    abs_of_pos (by positivity : (0:ℝ)<2^n)]
  rfl
theorem sourceShellKernel_uniform_L1 (n : ℕ) :
    (∫ x, ‖sourceShellKernel n x‖) = ∫ x, ‖sourceShellKernel 0 x‖ := by
  simp_rw [sourceShellKernel_dilate n, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<2^n)]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖sourceShellKernel 0 x‖) ((2:ℝ)^n), smul_eq_mul,
    abs_of_pos (by positivity : (0:ℝ)<(2^n)⁻¹)]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MeasureKernelConvolution
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform
public noncomputable def kernelMeasureConvolution (K : ℝ → ℂ) (τ : Measure ℝ) (x : ℝ) : ℂ :=
  ∫ y, K (x-y) ∂τ
theorem kernelMeasureConvolution_prod_integrable (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (fun z : ℝ × ℝ => K (z.1-z.2)) (volume.prod τ) := by
  apply (integrable_prod_iff' (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    exact hi.comp_sub_right y
  · have he : (fun y : ℝ => ∫ x : ℝ, ‖K (x-y)‖) = fun _ => ∫ x, ‖K x‖ := by
      funext y
      exact integral_sub_right_eq_self (fun x => ‖K x‖) y
    change Integrable (fun y : ℝ => ∫ x : ℝ, ‖K (x-y)‖) τ
    rw [he]
    exact integrable_const _
theorem kernelMeasureConvolution_L1 (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (kernelMeasureConvolution K τ) ∧
      (∫ x, ‖kernelMeasureConvolution K τ x‖) ≤ τ.real univ * ∫ x, ‖K x‖ := by
  have hp := kernelMeasureConvolution_prod_integrable K hK hi τ
  have hc : Integrable (kernelMeasureConvolution K τ) := hp.integral_prod_left
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∫ x, ∫ y, ‖K (x-y)‖ ∂τ := integral_mono hc.norm hp.integral_norm_prod_left
      (fun x => norm_integral_le_integral_norm _)
    _ = ∫ y, ∫ x, ‖K (x-y)‖ ∂volume ∂τ := integral_integral_swap hp.norm
    _ = _ := by
      simp_rw [integral_sub_right_eq_self (fun x => ‖K x‖)]
      rw [integral_const, smul_eq_mul]
theorem sourceShellKernel_continuous (n : ℕ) : Continuous (sourceShellKernel n) := by
  have h := (𝓕 (sourceShellSchwartz n)).continuous.comp
    (continuous_id.div_const (2*Real.pi))
  change Continuous (fun x => (2*Real.pi)⁻¹ • 𝓕 (⇑(sourceShellSchwartz n)) (x/(2*Real.pi)))
  convert (continuous_const (y := (2*Real.pi)⁻¹)).smul h using 1
  funext x
  simp only [id_eq, SchwartzMap.fourier_coe]
  rfl
theorem shellKernelMeasureConvolution_L1 (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    Integrable (kernelMeasureConvolution (sourceShellKernel n) τ) ∧
      (∫ x, ‖kernelMeasureConvolution (sourceShellKernel n) τ x‖) ≤
        τ.real univ * ∫ x, ‖sourceShellKernel 0 x‖ := by
  simpa only [sourceShellKernel_uniform_L1] using kernelMeasureConvolution_L1
    (sourceShellKernel n) (sourceShellKernel_continuous n) (sourceShellKernel_integrable n) τ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellFrequencyEnergy
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def sourceShellMultiplier (τ : Measure ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  (sourceShellBand n r : ℂ) * charFun τ r
theorem sourceShellMultiplier_continuous (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    Continuous (sourceShellMultiplier τ n) :=
  (Complex.continuous_ofReal.comp (sourceShellBand_smooth n).continuous).mul continuous_charFun
theorem sourceShellMultiplier_zero (τ : Measure ℝ) (n : ℕ) (r : ℝ)
    (hr : r ∉ dyadicShell (n+1)) : sourceShellMultiplier τ n r = 0 := by
  have he : sourceShellBand n r = 0 := by
    by_contra hn
    exact hr (sourceShellBand_support n hn)
  simp only [sourceShellMultiplier, he, Complex.ofReal_zero, zero_mul]
theorem sourceShellMultiplier_compact (τ : Measure ℝ) (n : ℕ) :
    HasCompactSupport (sourceShellMultiplier τ n) :=
  HasCompactSupport.intro (dyadicShell_compact (n+1)) (sourceShellMultiplier_zero τ n)
theorem sourceShellMultiplier_memLp (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) (p : ℝ≥0∞) :
    MemLp (sourceShellMultiplier τ n) p volume :=
  (sourceShellMultiplier_continuous τ n).memLp_of_hasCompactSupport
    (sourceShellMultiplier_compact τ n)
theorem sourceShellMultiplier_energy_le (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    (∫ r, ‖sourceShellMultiplier τ n r‖^2) ≤ shellEnergy τ (n+1) := by
  have he : (∫ r in dyadicShell (n+1), ‖sourceShellMultiplier τ n r‖^2) =
      ∫ r, ‖sourceShellMultiplier τ n r‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      rw [sourceShellMultiplier_zero τ n r hr, norm_zero, zero_pow (by norm_num)])
  rw [← he]
  apply setIntegral_mono_on
    (((sourceShellMultiplier_continuous τ n).norm.pow 2).continuousOn.integrableOn_compact
      (dyadicShell_compact (n+1))) (shell_energy_integrable τ (n+1))
    (dyadicShell_compact (n+1)).measurableSet
  intro r _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [sourceShellMultiplier, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (sourceShellBand_abs_le n r) (norm_nonneg _)).trans_eq
    (one_mul _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.KernelFourierIdentity
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
theorem sourceInverseKernel_measure (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f)
    (τ : Measure ℝ) [IsFiniteMeasure τ] (x : ℝ) :
    kernelMeasureConvolution (sourceInverseKernel f) τ x =
      sourceInverseKernel (fun r => f r * charFun τ r) x := by
  let g : ℝ × ℝ → ℂ := fun z =>
    Complex.exp (↑(-x*z.1)*Complex.I) * f z.1 * Complex.exp (↑(z.1*z.2)*Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hb : Integrable (fun z : ℝ × ℝ => ‖f z.1‖ * (1:ℝ)) (volume.prod τ) :=
    hi.norm.mul_prod (integrable_const 1)
  have hp : Integrable g (volume.prod τ) := hb.mono' hg.aestronglyMeasurable (by
    filter_upwards with z
    simp [g, Complex.norm_exp, Complex.mul_re])
  have he (r y : ℝ) : Complex.exp (↑(-(x-y)*r)*Complex.I) * f r = g (r,y) := by
    have ha : (↑(-(x-y)*r) : ℂ)*Complex.I =
        ↑(-x*r)*Complex.I + ↑(r*y)*Complex.I := by push_cast; ring
    rw [ha, Complex.exp_add]
    dsimp [g]
    ring
  unfold kernelMeasureConvolution
  simp_rw [sourceInverseKernel_formula, he]
  rw [integral_smul, ← integral_integral_swap hp]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  dsimp [g]
  rw [integral_const_mul, charFun_apply_real]
  simp only [Complex.ofReal_mul]
  rw [mul_assoc]
theorem shellKernelMeasureConvolution_fourier (τ : Measure ℝ) [IsFiniteMeasure τ]
    (n : ℕ) (x : ℝ) :
    kernelMeasureConvolution (sourceShellKernel n) τ x =
      sourceInverseKernel (sourceShellMultiplier τ n) x := by
  exact sourceInverseKernel_measure (sourceShellSchwartz n)
    (sourceShellSchwartz n).continuous (sourceShellSchwartz n).integrable τ x
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialPlancherel
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap
 theorem integrable_fourier_pairing (f : ℝ → ℂ) (hf : Integrable f)
    (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := volume) (ν := volume)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
    (by fun_prop : Continuous (fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2)) hf g.integrable
  simpa only [ContinuousLinearMap.mul_apply', Real.fourier_eq,
    VectorFourier.fourierIntegral, LinearMap.flip_apply,
    innerₗ_apply_apply, real_inner_comm, SchwartzMap.fourier_coe, mul_comm] using h
 theorem fourier_L2_ae (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    (⇑(𝓕 (h2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f))).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1).locallyIntegrable
  intro g hg hc
  let φ : 𝓢(ℝ, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
  have hf : (∫ x, 𝓕 φ x * (h2.toLp f) x) = ∫ x, 𝓕 φ x * f x :=
    integral_congr_ae (h2.coeFn_toLp.mono (fun x hx => by dsimp only; rw [hx]))
  have hh := integrable_fourier_pairing f h1 φ
  change (∫ x, (g x : ℂ) * (𝓕 (h2.toLp f) : Lp ℂ 2 volume) x) =
    ∫ x, (g x : ℂ) * 𝓕 f x
  exact (he.symm.trans hf).trans hh.symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellFrequencyTests
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped Topology
theorem sourceShellLowpass_abs_le (n : ℕ) (r : ℝ) : |sourceShellLowpass n r| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ sourceShellLowpass n r from sourceShellBump.nonneg)]
  exact sourceShellBump.le_one
theorem sourceShellLowpass_fourier_test (τ : Measure ℝ) [IsFiniteMeasure τ]
    (f : ℝ → ℂ) (hf : Integrable f) :
    Tendsto (fun n => ∫ r, sourceShellLowpass n r • (charFun τ r * f r)) atTop
      (𝓝 (∫ r, charFun τ r * f r)) := by
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun r => sourceShellLowpass n r • (charFun τ r * f r)) volume :=
    (sourceShellLowpass_smooth n).continuous.aestronglyMeasurable.smul
      (continuous_charFun.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  have hb (n : ℕ) : ∀ᵐ r ∂volume,
      ‖sourceShellLowpass n r • (charFun τ r * f r)‖ ≤ τ.real univ * ‖f r‖ := by
    filter_upwards with r
    rw [norm_smul, Real.norm_eq_abs, norm_mul]
    calc
      |sourceShellLowpass n r| * (‖charFun τ r‖ * ‖f r‖) ≤
          1 * (‖charFun τ r‖ * ‖f r‖) :=
        mul_le_mul_of_nonneg_right (sourceShellLowpass_abs_le n r) (by positivity)
      _ ≤ τ.real univ * ‖f r‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (norm_charFun_le r) (norm_nonneg _)
  have hp : ∀ᵐ r ∂volume,
      Tendsto (fun n => sourceShellLowpass n r • (charFun τ r * f r)) atTop
        (𝓝 (charFun τ r * f r)) := by
    filter_upwards with r
    simpa using (sourceShellLowpass_tendsto r).smul (tendsto_const_nhds (x := charFun τ r * f r))
  exact tendsto_integral_of_dominated_convergence (fun r => τ.real univ * ‖f r‖)
    hm (hf.norm.const_mul _) hb hp
theorem sourceShellPartition_fourier_test (τ : Measure ℝ) [IsFiniteMeasure τ]
    (f : ℝ → ℂ) (hf : Integrable f) :
    Tendsto (fun n => ∫ r, (sourceShellLowpass 0 r +
      ∑ k ∈ Finset.range n, sourceShellBand k r) • (charFun τ r * f r)) atTop
      (𝓝 (∫ r, charFun τ r * f r)) := by
  simpa only [sourceShellPartition_telescope] using sourceShellLowpass_fourier_test τ f hf
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SpatialFourierTests
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology
 theorem sourceInverseKernel_pairing (f : ℝ → ℂ) (hf : Integrable f)
    (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, φ x * sourceInverseKernel f x) =
      (2*Real.pi)⁻¹ • ∫ r, f r * 𝓕 φ (r/(2*Real.pi)) := by
  let g : ℝ × ℝ → ℂ := fun z =>
    φ z.1 * (Complex.exp (↑(-z.1*z.2)*Complex.I) * f z.2)
  have hg : AEStronglyMeasurable g (volume.prod volume) :=
    φ.continuous.aestronglyMeasurable.comp_fst.mul
      ((by fun_prop : Continuous (fun z : ℝ × ℝ =>
        Complex.exp (↑(-z.1*z.2)*Complex.I))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd)
  have hi : Integrable g (volume.prod volume) :=
    (φ.integrable.norm.mul_prod hf.norm).mono' hg (by
      filter_upwards with z
      simp [g, Complex.norm_exp, Complex.mul_re])
  simp_rw [sourceInverseKernel_formula, mul_smul_comm, ← integral_const_mul]
  rw [integral_smul, integral_integral_swap hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : -2*Real.pi*x*(r/(2*Real.pi)) = -x*r := by field_simp
  rw [he, smul_eq_mul]
  ring
 theorem sourceSchwartz_inversion (φ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (2*Real.pi)⁻¹ • (∫ r, Complex.exp (↑(r*y)*Complex.I) * 𝓕 φ (r/(2*Real.pi))) = φ y := by
  have hs := Measure.integral_comp_div
    (fun u : ℝ => Complex.exp (↑(2*Real.pi*u*y)*Complex.I) * 𝓕 φ u) (2*Real.pi)
  have he (r : ℝ) : 2*Real.pi*(r/(2*Real.pi))*y = r*y := by field_simp
  simp_rw [he] at hs
  rw [hs, abs_of_pos (by positivity : (0:ℝ)<2*Real.pi), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]
  have h := congrArg (fun ψ : 𝓢(ℝ, ℂ) => ψ y)
    (show (𝓕⁻ (𝓕 φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = φ from
      FourierTransform.fourierInv_fourier_eq φ)
  simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h
 theorem source_characteristic_schwartz_test (τ : Measure ℝ) [IsFiniteMeasure τ]
    (φ : 𝓢(ℝ, ℂ)) :
    (2*Real.pi)⁻¹ • (∫ r, charFun τ r * 𝓕 φ (r/(2*Real.pi))) = ∫ y, φ y ∂τ := by
  let f : ℝ → ℂ := fun r => 𝓕 φ (r/(2*Real.pi))
  have hf : Integrable f := (𝓕 φ).integrable.comp_div (by positivity)
  let g : ℝ × ℝ → ℂ := fun z => Complex.exp (↑(z.1*z.2)*Complex.I)*f z.1
  have hp : Integrable g (volume.prod τ) :=
    (hf.norm.comp_fst τ).mono' (by dsimp [g, f]; fun_prop) (by
      filter_upwards with z
      simp [g, Complex.norm_exp, Complex.mul_re])
  simp_rw [charFun_apply_real, ← integral_mul_const]
  have he (r y : ℝ) : Complex.exp ((r:ℂ)*(y:ℂ)*Complex.I) * f r = g (r,y) := by
    simp [g, Complex.ofReal_mul]
  change (2*Real.pi)⁻¹ • (∫ r : ℝ, ∫ y : ℝ, Complex.exp ((r:ℂ)*(y:ℂ)*Complex.I) * f r ∂τ) = _
  simp_rw [he]
  rw [integral_integral_swap hp, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  exact sourceSchwartz_inversion φ y
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.SourceSpatialEnergy
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap ComplexInnerProductSpace
 theorem integral_sq_norm_toLp (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖^2) = ‖hf.toLp f‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  calc
    _ = ∫ x, ‖(hf.toLp f) x‖^2 := integral_congr_ae
      (hf.coeFn_toLp.symm.mono (fun x hx => by dsimp only; rw [hx]))
    _ = _ := h
 theorem integrable_fourier_memLp_two (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) : MemLp (𝓕 f) 2 volume :=
  MemLp.ae_eq (fourier_L2_ae f h1 h2) (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 volume))
 theorem integrable_fourier_plancherel (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) : (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have he := fourier_L2_ae f h1 h2
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 volume) x‖^2 :=
      integral_congr_ae (he.symm.mono (fun x hx => by dsimp only; rw [hx]))
    _ = ‖𝓕 (h2.toLp f)‖^2 := by
      have h := integral_sq_norm_toLp _ (Lp.memLp (𝓕 (h2.toLp f)))
      simpa only [Lp.toLp_coeFn] using h
    _ = _ := by rw [Lp.norm_fourier_eq, integral_sq_norm_toLp f h2]
 theorem sourceInverseKernel_continuous (f : ℝ → ℂ) (hf : Integrable f) :
    Continuous (sourceInverseKernel f) := by
  exact (continuous_const (y := (2*Real.pi)⁻¹)).smul ((VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf).comp
      (continuous_id.div_const (2*Real.pi)))
 theorem sourceInverseKernel_memLp_two (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) : MemLp (sourceInverseKernel f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (sourceInverseKernel_continuous f h1).aestronglyMeasurable).mpr
  have hi := ((integrable_fourier_memLp_two f h1 h2).integrable_norm_pow
    (by norm_num : (2:ℕ) ≠ 0)).comp_div (by positivity : 2*Real.pi ≠ 0)
  simpa only [sourceInverseKernel, norm_smul, Real.norm_eq_abs, mul_pow] using
    hi.const_mul (|(2*Real.pi)⁻¹|^2)
 theorem sourceInverseKernel_plancherel (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) :
    (∫ x, ‖sourceInverseKernel f x‖^2) = (2*Real.pi)⁻¹ * ∫ r, ‖f r‖^2 := by
  simp_rw [sourceInverseKernel, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => ‖𝓕 f x‖^2),
    smul_eq_mul, abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),
    abs_of_pos (by positivity : (0:ℝ)<(2*Real.pi)⁻¹),
    integrable_fourier_plancherel f h1 h2]
  field_simp
 theorem shellKernelMeasureConvolution_L2 (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    MemLp (kernelMeasureConvolution (sourceShellKernel n) τ) 2 volume ∧
    (∫ x, ‖kernelMeasureConvolution (sourceShellKernel n) τ x‖^2) ≤
      (2*Real.pi)⁻¹ * shellEnergy τ (n+1) := by
  have he : kernelMeasureConvolution (sourceShellKernel n) τ =
      sourceInverseKernel (sourceShellMultiplier τ n) := funext
    (shellKernelMeasureConvolution_fourier τ n)
  rw [he]
  have h1 : Integrable (sourceShellMultiplier τ n) :=
    memLp_one_iff_integrable.mp (sourceShellMultiplier_memLp τ n 1)
  have h2 := sourceShellMultiplier_memLp τ n 2
  refine ⟨sourceInverseKernel_memLp_two _ h1 h2, ?_⟩
  rw [sourceInverseKernel_plancherel _ h1 h2]
  exact mul_le_mul_of_nonneg_left (sourceShellMultiplier_energy_le τ n) (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.LowFrequencyKernel
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology
 theorem sourceInverseSchwartz_integrable (f : 𝓢(ℝ, ℂ)) : Integrable (sourceInverseKernel f) := by
  have h := (𝓕 f).integrable.comp_div (by positivity : 2*Real.pi ≠ 0)
  change Integrable (fun x => (2*Real.pi)⁻¹ • 𝓕 (⇑f) (x/(2*Real.pi)))
  convert h.smul ((2*Real.pi)⁻¹) using 1
  funext x
  rw [Pi.smul_apply, SchwartzMap.fourier_coe]
public noncomputable def sourceLowpassSchwartz : 𝓢(ℝ, ℂ) :=
  (sourceShellBump.hasCompactSupport.toSchwartzMap sourceShellBump.contDiff).postcompCLM Complex.ofRealCLM
@[simp] theorem sourceLowpassSchwartz_apply (r : ℝ) :
    sourceLowpassSchwartz r = (sourceShellLowpass 0 r : ℂ) := by
  simp [sourceLowpassSchwartz, sourceShellLowpass]
public noncomputable def sourceLowKernel : ℝ → ℂ := sourceInverseKernel sourceLowpassSchwartz
 theorem sourceLowKernel_integrable : Integrable sourceLowKernel :=
  sourceInverseSchwartz_integrable sourceLowpassSchwartz
public noncomputable def sourceLowTerm (τ : FiniteMeasure ℝ) : Lp (α := ℝ) ℂ 1 volume :=
  (memLp_one_iff_integrable.mpr (kernelMeasureConvolution_L1 sourceLowKernel
    (sourceInverseKernel_continuous _ sourceLowpassSchwartz.integrable)
    sourceLowKernel_integrable τ).1).toLp (kernelMeasureConvolution sourceLowKernel τ)
 theorem schwartz_charFun_integrable (f : 𝓢(ℝ, ℂ)) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (fun r => f r * charFun τ r) := by
  apply (f.integrable.norm.mul_const (τ.real univ)).mono' (by fun_prop)
  filter_upwards with r
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_charFun_le r) (norm_nonneg _)
 theorem schwartzKernelMeasureConvolution_test (f : 𝓢(ℝ, ℂ))
    (τ : Measure ℝ) [IsFiniteMeasure τ] (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, φ x * kernelMeasureConvolution (sourceInverseKernel f) τ x) =
      (2*Real.pi)⁻¹ • ∫ r, f r * (charFun τ r * 𝓕 φ (r/(2*Real.pi))) := by
  have he : kernelMeasureConvolution (sourceInverseKernel f) τ =
      sourceInverseKernel (fun r => f r * charFun τ r) :=
    funext (sourceInverseKernel_measure f f.continuous f.integrable τ)
  rw [he, sourceInverseKernel_pairing _ (schwartz_charFun_integrable f τ) φ]
  simp only [mul_assoc]
 theorem schwartz_cutoff_test_integrable (f φ : 𝓢(ℝ, ℂ)) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (fun r => f r * (charFun τ r * 𝓕 φ (r/(2*Real.pi)))) := by
  have h2 := (schwartz_charFun_integrable f τ)
  have hb : ∃ C : ℝ, ∀ r, ‖𝓕 φ (r/(2*Real.pi))‖ ≤ C := by
    obtain ⟨C,_,hC⟩ := (𝓕 φ).decay 0 0
    exact ⟨C, fun r => by simpa using hC (r/(2*Real.pi))⟩
  obtain ⟨C,hC⟩ := hb
  apply (h2.norm.mul_const C).mono' (by fun_prop)
  filter_upwards with r
  rw [← mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC r) (norm_nonneg _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SignedConvolution
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
 theorem signed_difference_balance (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] :
    τ + (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart =
    σ + (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart := by
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  have h := SignedMeasure.toSignedMeasure_toJordanDecomposition
    (τ.toSignedMeasure-σ.toSignedMeasure)
  unfold JordanDecomposition.toSignedMeasure at h
  exact (sub_eq_sub_iff_add_eq_add.mp h).symm.trans (add_comm _ _)
 theorem kernelMeasureConvolution_sub_jordan (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] :
    (fun x => kernelMeasureConvolution K τ x-kernelMeasureConvolution K σ x) =ᵐ[volume]
    (fun x => kernelMeasureConvolution K
      (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart x -
      kernelMeasureConvolution K
      (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart x) := by
  let P := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart
  let N := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart
  have hτ := (kernelMeasureConvolution_prod_integrable K hK hi τ).prod_right_ae
  have hσ := (kernelMeasureConvolution_prod_integrable K hK hi σ).prod_right_ae
  have hP := (kernelMeasureConvolution_prod_integrable K hK hi P).prod_right_ae
  have hN := (kernelMeasureConvolution_prod_integrable K hK hi N).prod_right_ae
  filter_upwards [hτ,hσ,hP,hN] with x hxτ hxσ hxP hxN
  have he := congrArg (fun μ : Measure ℝ => ∫ y, K (x-y) ∂μ)
    (signed_difference_balance τ σ)
  rw [integral_add_measure hxτ hxN, integral_add_measure hxσ hxP] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
 theorem kernelMeasureConvolution_sub_L1 (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] :
    Integrable (fun x => kernelMeasureConvolution K τ x-kernelMeasureConvolution K σ x) ∧
    (∫ x, ‖kernelMeasureConvolution K τ x-kernelMeasureConvolution K σ x‖) ≤
      (τ.toSignedMeasure-σ.toSignedMeasure).totalVariation.real univ * ∫ x, ‖K x‖ := by
  let P := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart
  let N := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart
  obtain ⟨hP,bP⟩ := kernelMeasureConvolution_L1 K hK hi P
  obtain ⟨hN,bN⟩ := kernelMeasureConvolution_L1 K hK hi N
  have he := kernelMeasureConvolution_sub_jordan K hK hi τ σ
  refine ⟨(hP.sub hN).congr he.symm, ?_⟩
  calc
    _ = ∫ x, ‖kernelMeasureConvolution K P x-kernelMeasureConvolution K N x‖ :=
      integral_congr_ae (he.mono (fun x hx => congrArg norm hx))
    _ ≤ ∫ x, ‖kernelMeasureConvolution K P x‖+‖kernelMeasureConvolution K N x‖ :=
      integral_mono (hP.sub hN).norm (hP.norm.add hN.norm) (fun x => norm_sub_le _ _)
    _ = (∫ x, ‖kernelMeasureConvolution K P x‖)+(∫ x, ‖kernelMeasureConvolution K N x‖) :=
      integral_add hP.norm hN.norm
    _ ≤ P.real univ * (∫ x, ‖K x‖)+N.real univ * (∫ x, ‖K x‖) := add_le_add bP bN
    _ = _ := by rw [← add_mul, SignedMeasure.totalVariation, measureReal_add_apply]
 theorem shellKernelMeasureConvolution_sub_L1 (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] (n : ℕ) :
    Integrable (fun x => kernelMeasureConvolution (sourceShellKernel n) τ x-
      kernelMeasureConvolution (sourceShellKernel n) σ x) ∧
    (∫ x, ‖kernelMeasureConvolution (sourceShellKernel n) τ x-
      kernelMeasureConvolution (sourceShellKernel n) σ x‖) ≤
      (τ.toSignedMeasure-σ.toSignedMeasure).totalVariation.real univ *
      ∫ x, ‖sourceShellKernel 0 x‖ := by
  simpa only [sourceShellKernel_uniform_L1] using kernelMeasureConvolution_sub_L1
    (sourceShellKernel n) (sourceShellKernel_continuous n) (sourceShellKernel_integrable n) τ σ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellSummability
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped ENNReal Topology
 theorem summable_dyadic_decay {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => (2:ℝ)^(-a*(n:ℝ))) := by
  have hq : (2:ℝ)^(-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  convert summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) (-a)) hq using 1
  funext n
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
public noncomputable def shellL2Term (τN : ℕ → FiniteMeasure ℝ) (n : ℕ) : Lp (α := ℝ) ℂ 2 volume :=
  (shellKernelMeasureConvolution_L2 (τN (n+1)) n).1.toLp
    (kernelMeasureConvolution (sourceShellKernel n) (τN (n+1)))
public noncomputable def shellL1Error (τ : FiniteMeasure ℝ) (τN : ℕ → FiniteMeasure ℝ)
    (n : ℕ) : Lp (α := ℝ) ℂ 1 volume :=
  (memLp_one_iff_integrable.mpr (shellKernelMeasureConvolution_sub_L1 τ (τN (n+1)) n).1).toLp
    (fun x => kernelMeasureConvolution (sourceShellKernel n) τ x-
      kernelMeasureConvolution (sourceShellKernel n) (τN (n+1)) x)
 theorem shellL2Term_norm_sq_le (τN : ℕ → FiniteMeasure ℝ) (n : ℕ) :
    ‖shellL2Term τN n‖^2 ≤ (2*Real.pi)⁻¹ * shellEnergy (τN (n+1)) (n+1) := by
  rw [shellL2Term, ← integral_sq_norm_toLp]
  exact (shellKernelMeasureConvolution_L2 (τN (n+1)) n).2
 theorem shellL2Term_norm_summable (τN : ℕ → FiniteMeasure ℝ)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) (N₀ : ℕ)
    (hb : ∀ N ≥ N₀, shellEnergy (τN N) N ≤ C*(2:ℝ)^(-γ*(N:ℝ))) :
    Summable (fun n => ‖shellL2Term τN n‖) := by
  have hs := (summable_dyadic_decay (half_pos hγ)).mul_left (Real.sqrt ((2*Real.pi)⁻¹*C))
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N₀] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ (2*Real.pi)⁻¹ * shellEnergy (τN (n+1)) (n+1) := shellL2Term_norm_sq_le τN n
    _ ≤ (2*Real.pi)⁻¹ * (C*(2:ℝ)^(-γ*((n+1:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left (hb _ (by omega)) (by positivity)
    _ ≤ (2*Real.pi)⁻¹ * (C*(2:ℝ)^(-γ*(n:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith
    _ = (Real.sqrt ((2*Real.pi)⁻¹*C) * (2:ℝ)^(-(γ/2)*(n:ℝ)))^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num)]
      rw [← mul_assoc]
      congr 2
      push_cast
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellErrorSummability
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped ENNReal Topology
 theorem shellL1Error_norm_le (τ : FiniteMeasure ℝ) (τN : ℕ → FiniteMeasure ℝ) (n : ℕ) :
    ‖shellL1Error τ τN n‖ ≤ (variationDistance τ (τN (n+1))).toReal *
      ∫ x, ‖sourceShellKernel 0 x‖ := by
  have hi := (shellKernelMeasureConvolution_sub_L1 τ (τN (n+1)) n).1
  rw [shellL1Error, Lp.norm_toLp, _oai_eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  exact (shellKernelMeasureConvolution_sub_L1 τ (τN (n+1)) n).2
 theorem shellL1Error_norm_summable (τ : FiniteMeasure ℝ) (τN : ℕ → FiniteMeasure ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 0 < C) (N₀ : ℕ)
    (hb : ∀ N ≥ N₀, variationDistance τ (τN N) ≤ ENNReal.ofReal (C*(2:ℝ)^(-η*(N:ℝ)))) :
    Summable (fun n => ‖shellL1Error τ τN n‖) := by
  let K := ∫ x, ‖sourceShellKernel 0 x‖
  have hK : 0 ≤ K := integral_nonneg (fun x => norm_nonneg _)
  have hs := (summable_dyadic_decay hη).mul_left (C*K)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N₀] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ (variationDistance τ (τN (n+1))).toReal * K := shellL1Error_norm_le τ τN n
    _ ≤ (C*(2:ℝ)^(-η*((n+1:ℕ):ℝ))) * K := by
      apply mul_le_mul_of_nonneg_right _ hK
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb (n+1) (by omega))
      rw [ENNReal.toReal_ofReal (show 0 ≤ C*(2:ℝ)^(-η*((n+1:ℕ):ℝ)) by positivity)] at h
      exact h
    _ ≤ (C*(2:ℝ)^(-η*(n:ℝ))) * K := by
      apply mul_le_mul_of_nonneg_right _ hK
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith
    _ = _ := by ring
 theorem shell_approximations_summable (τ : FiniteMeasure ℝ) (hτ : HasShellApproximations τ) :
    ∃ τN : ℕ → FiniteMeasure ℝ,
      Summable (fun n => ‖shellL2Term τN n‖) ∧
      Summable (fun n => ‖shellL1Error τ τN n‖) ∧
      Summable (shellL2Term τN) ∧ Summable (shellL1Error τ τN) := by
  obtain ⟨τN,η,γ,Ctv,Cshell,hη,hγ,hCtv,hCshell,N₀,hb⟩ := hτ
  have h2 := shellL2Term_norm_summable τN hγ hCshell N₀ (fun N hN => (hb N hN).2)
  have h1 := shellL1Error_norm_summable τ τN hη hCtv N₀ (fun N hN => (hb N hN).1)
  exact ⟨τN,h2,h1,h2.of_norm,h1.of_norm⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SchwartzLpTests
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology ENNReal
public noncomputable def schwartzLpTest (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓢(ℝ, ℂ)) :
    Lp (α := ℝ) ℂ p volume →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp
    (Lp.toTemperedDistributionCLM ℂ volume p)
 theorem schwartzLpTest_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓢(ℝ, ℂ))
    (f : Lp (α := ℝ) ℂ p volume) : schwartzLpTest p φ f = ∫ x, φ x * f x := by
  exact Lp.toTemperedDistribution_apply f φ
 theorem schwartzLpTest_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓢(ℝ, ℂ))
    (f : ℝ → ℂ) (hf : MemLp f p volume) :
    schwartzLpTest p φ (hf.toLp f) = ∫ x, φ x * f x := by
  rw [schwartzLpTest_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
 theorem schwartzLpTest_sum_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓢(ℝ, ℂ))
    (f : ℕ → Lp (α := ℝ) ℂ p volume) (hf : Summable f) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, schwartzLpTest p φ (f n)) atTop
      (𝓝 (schwartzLpTest p φ (∑' n, f n))) := by
  simpa only [Function.comp_def, map_sum] using
    ((schwartzLpTest p φ).continuous.tendsto (∑' n, f n)).comp hf.tendsto_sum_tsum_nat
 theorem schwartzLpTest_shell_recombine (τ : FiniteMeasure ℝ) (τN : ℕ → FiniteMeasure ℝ)
    (φ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    schwartzLpTest 1 φ (shellL1Error τ τN n) + schwartzLpTest 2 φ (shellL2Term τN n) =
      ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel n) τ x := by
  rw [shellL1Error, shellL2Term, schwartzLpTest_toLp, schwartzLpTest_toLp]
  have ht : Integrable (fun x => φ x * kernelMeasureConvolution (sourceShellKernel n) τ x) :=
    (φ.memLp_top volume).integrable_mul
      (memLp_one_iff_integrable.mpr (shellKernelMeasureConvolution_L1 τ n).1)
  have hn : Integrable (fun x => φ x *
      kernelMeasureConvolution (sourceShellKernel n) (τN (n+1)) x) :=
    (φ.memLp_top volume).integrable_mul
      (memLp_one_iff_integrable.mpr (shellKernelMeasureConvolution_L1 (τN (n+1)) n).1)
  simp_rw [mul_sub]
  rw [integral_sub ht hn, sub_add_cancel]
 theorem schwartzLpTest_low (τ : FiniteMeasure ℝ) (φ : 𝓢(ℝ, ℂ)) :
    schwartzLpTest 1 φ (sourceLowTerm τ) =
      (2*Real.pi)⁻¹ • ∫ r, sourceShellLowpass 0 r •
        (charFun (τ : Measure ℝ) r * 𝓕 φ (r/(2*Real.pi))) := by
  rw [sourceLowTerm, schwartzLpTest_toLp]
  simpa only [sourceLowKernel, sourceLowpassSchwartz_apply, Complex.real_smul] using
    schwartzKernelMeasureConvolution_test sourceLowpassSchwartz τ φ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellTestConvergence
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology
 theorem sourceShell_spatial_test_tendsto (τ : FiniteMeasure ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun N => schwartzLpTest 1 φ (sourceLowTerm τ) +
      ∑ n ∈ Finset.range N, ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel n) τ x)
      atTop (𝓝 (∫ x, φ x ∂(τ : Measure ℝ))) := by
  let t : ℝ → ℂ := fun r => charFun (τ : Measure ℝ) r * 𝓕 φ (r/(2*Real.pi))
  have hi0 : Integrable (fun r => sourceShellLowpass 0 r • t r) := by
    simpa only [sourceLowpassSchwartz_apply,Complex.real_smul] using
      schwartz_cutoff_test_integrable sourceLowpassSchwartz φ τ
  have hin (n : ℕ) : Integrable (fun r => sourceShellBand n r • t r) := by
    simpa only [sourceShellSchwartz_apply,Complex.real_smul] using
      schwartz_cutoff_test_integrable (sourceShellSchwartz n) φ τ
  have he (N : ℕ) : schwartzLpTest 1 φ (sourceLowTerm τ) +
      ∑ n ∈ Finset.range N, ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel n) τ x =
      (2*Real.pi)⁻¹ • ∫ r, (sourceShellLowpass 0 r +
        ∑ n ∈ Finset.range N, sourceShellBand n r) • t r := by
    rw [schwartzLpTest_low]
    simp_rw [sourceShellKernel, schwartzKernelMeasureConvolution_test,
      sourceShellSchwartz_apply, ← Complex.real_smul]
    rw [← Finset.smul_sum, ← smul_add]
    congr 1
    simp_rw [add_smul, Finset.sum_smul]
    rw [integral_add hi0 (integrable_finsetSum _ (fun n _ => hin n)),
      integral_finsetSum _ (fun n _ => hin n)]
  simp_rw [he]
  have h := (sourceShellPartition_fourier_test (τ : Measure ℝ)
    (fun r => 𝓕 φ (r/(2*Real.pi))) ((𝓕 φ).integrable.comp_div (by positivity))).const_smul
    ((2*Real.pi)⁻¹)
  rw [source_characteristic_schwartz_test] at h
  exact h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellReconstruction
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology
 theorem shell_reconstruction_test_density (τ : FiniteMeasure ℝ) (hτ : HasShellApproximations τ) :
    ∃ a : Lp (α := ℝ) ℂ 1 volume, ∃ b : Lp (α := ℝ) ℂ 2 volume,
      ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * (a x+b x)) = ∫ x, φ x ∂(τ : Measure ℝ) := by
  obtain ⟨τN,_,_,h2,h1⟩ := shell_approximations_summable τ hτ
  let a : Lp (α := ℝ) ℂ 1 volume := sourceLowTerm τ + ∑' n, shellL1Error τ τN n
  let b : Lp (α := ℝ) ℂ 2 volume := ∑' n, shellL2Term τN n
  refine ⟨a,b,?_⟩
  intro φ
  have hlim := ((schwartzLpTest_sum_tendsto 1 φ _ h1).const_add
    (schwartzLpTest 1 φ (sourceLowTerm τ))).add (schwartzLpTest_sum_tendsto 2 φ _ h2)
  have he (N : ℕ) : (schwartzLpTest 1 φ (sourceLowTerm τ) +
      ∑ n ∈ Finset.range N, schwartzLpTest 1 φ (shellL1Error τ τN n)) +
      ∑ n ∈ Finset.range N, schwartzLpTest 2 φ (shellL2Term τN n) =
      schwartzLpTest 1 φ (sourceLowTerm τ) +
      ∑ n ∈ Finset.range N, ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel n) τ x := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact schwartzLpTest_shell_recombine τ τN φ n
  simp_rw [he] at hlim
  have hval : schwartzLpTest 1 φ a + schwartzLpTest 2 φ b =
      ∫ x, φ x ∂(τ : Measure ℝ) := by
    have hu := tendsto_nhds_unique hlim (sourceShell_spatial_test_tendsto τ φ)
    simpa only [a,b,map_add] using hu
  have ha := (φ.memLp_top volume).integrable_mul (Lp.memLp a)
  have hb := (φ.memLp 2 volume).integrable_mul (Lp.memLp b)
  change Integrable (fun x => φ x * a x) at ha
  change Integrable (fun x => φ x * b x) at hb
  rw [← hval, schwartzLpTest_apply, schwartzLpTest_apply]
  simp_rw [mul_add]
  exact integral_add ha hb
 theorem shell_reconstruction_locallyIntegrable (τ : FiniteMeasure ℝ)
    (hτ : HasShellApproximations τ) :
    ∃ f : ℝ → ℂ, LocallyIntegrable f volume ∧
      ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        (∫ x, (g x : ℂ) ∂(τ : Measure ℝ)) = ∫ x, g x • f x := by
  obtain ⟨a,b,ht⟩ := shell_reconstruction_test_density τ hτ
  refine ⟨fun x => a x+b x,
    ((Lp.memLp a).locallyIntegrable (by norm_num)).add
      ((Lp.memLp b).locallyIntegrable (by norm_num)), ?_⟩
  intro g hg hc
  let φ : 𝓢(ℝ, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  exact (ht φ).symm
 theorem shell_criterion (τ : FiniteMeasure ℝ) (hτ : HasShellApproximations τ) :
    (τ : Measure ℝ) ≪ volume := by
  obtain ⟨f,hf,ht⟩ := shell_reconstruction_locallyIntegrable τ hτ
  exact absolutelyContinuous_of_smooth_test_density τ f hf ht
 theorem shellCriterionTarget_proved : ShellCriterionTarget := shell_criterion
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualClassFamilies
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public structure ActualClassFamily (Q : DyadicSquare) (μ : Measure Plane) (N H : ℕ)
    (δ lam sig : ℝ) (m : List ℕ → ℝ → ℝ) : Prop where
  count : (retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))).card ≤ (4*N+1)^(2*H+1)
  discarded : μ (retainedClassUnion Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))ᶜ ≤
    ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
      (((4*N+1)^(2*H+1):ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))
  mass : ∀ T ∈ retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
    ENNReal.ofReal (((2:ℝ)^N)^(-lam)) ≤
      classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N (N/H)) T univ
  profiles : ∀ T ∈ retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
    RegularizedProfileData Q
      (normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N (N/H)) T)
        N (N/H) δ lam (m T) ∧
    SourceAngularBounds Q
      (normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N (N/H)) T)
        (m T) N lam sig
theorem actual_class_family (Q : DyadicSquare) (hQ : Q.side = 1)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {δ C lam sig : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hsig : 0 < sig)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(1+δ))) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      ∃ m : List ℕ → ℝ → ℝ, ActualClassFamily Q μ N H δ lam sig m := by
  classical
  obtain ⟨H,N₀,hH,hHbound,hr⟩ := actual_angular_regularization Q hQ μ hcarry hC hlam hsig hball
  refine ⟨H,N₀,hH,hHbound,?_⟩
  intro N hN
  obtain ⟨hc,hd,hp⟩ := hr N hN
  let S := retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  let m : List ℕ → ℝ → ℝ := fun T => if hT : T ∈ S then Classical.choose (hp T hT).2 else fun _ => 0
  refine ⟨m,⟨hc,hd,fun T hT => (hp T hT).1,?_⟩⟩
  intro T hT
  change T ∈ S at hT
  simpa only [m, dif_pos hT] using Classical.choose_spec (hp T hT).2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualOuterMasks
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def sourceSmoothingLevels (sig kap : ℝ) : ℕ :=
  Nat.ceil (100*(1/sig+1/kap)+100)
public noncomputable def sourcePolicyBlock (N : ℕ) (kap : ℝ) : ℕ := Nat.ceil (kap*(N:ℝ))
public noncomputable def outerEntry (m₁ m₂ : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℕ := by
  classical
  exact ((Finset.range (N+1)).filter fun (n : ℕ) =>
    min (m₁ n-(n:ℝ)/(N:ℝ)) (m₂ n-(n:ℝ)/(N:ℝ)) ≤ β).sup id
public noncomputable def outerDescriptorList (m : ℝ → ℝ) (N q c : ℕ) : Finset PolicyDescriptor :=
  insert (.parallel 0 c) (policyDescriptorList (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) N q c N)
public noncomputable def outerEndpointMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) : Plane → UnitCircle → ℝ :=
  descriptorListMask Q ρ m N lam sig (sourceSmoothingLevels sig kap) 0
    (outerDescriptorList m N (sourcePolicyBlock N kap) c)
theorem sourceSmoothingLevels_pos {sig kap : ℝ} (hsig : 0 < sig) (hkap : 0 < kap) :
    0 < sourceSmoothingLevels sig kap := by
  unfold sourceSmoothingLevels
  exact Nat.ceil_pos.mpr (by positivity)
theorem sourcePolicyBlock_pos {N : ℕ} (hN : 0 < N) {kap : ℝ} (hkap : 0 < kap) :
    0 < sourcePolicyBlock N kap := by
  unfold sourcePolicyBlock
  exact Nat.ceil_pos.mpr (by positivity)
theorem outerEntry_spec (m₁ m₂ : ℝ → ℝ) (N : ℕ) {β : ℝ}
    (h₁ : m₁ 0 = 0) (h₂ : m₂ 0 = 0) (hβ : 0 ≤ β) :
    outerEntry m₁ m₂ N β ≤ N ∧
      min (m₁ (outerEntry m₁ m₂ N β)-(outerEntry m₁ m₂ N β:ℝ)/(N:ℝ))
        (m₂ (outerEntry m₁ m₂ N β)-(outerEntry m₁ m₂ N β:ℝ)/(N:ℝ)) ≤ β ∧
      ∀ n : ℕ, outerEntry m₁ m₂ N β < n → n ≤ N →
        β < min (m₁ n-(n:ℝ)/(N:ℝ)) (m₂ n-(n:ℝ)/(N:ℝ)) := by
  classical
  let S := (Finset.range (N+1)).filter fun (n : ℕ) => min (m₁ n-(n:ℝ)/(N:ℝ)) (m₂ n-(n:ℝ)/(N:ℝ)) ≤ β
  have h0 : 0 ∈ S := by simp [S,h₁,h₂,hβ]
  have he : outerEntry m₁ m₂ N β = S.max' ⟨0,h0⟩ := by
    change S.sup id = S.max' ⟨0,h0⟩
    apply le_antisymm
    · exact Finset.sup_le (fun n hn => S.le_max' n hn)
    · exact Finset.le_sup (f := id) (S.max'_mem ⟨0,h0⟩)
  have hm := Finset.mem_filter.mp (S.max'_mem ⟨0,h0⟩)
  rw [he]
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hm.1),hm.2,?_⟩
  intro n hn hnN
  by_contra hh
  have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),not_lt.mp hh⟩
  exact (not_le_of_gt hn) (S.le_max' n hnS)
theorem outerDescriptorList_valid (m : ℝ → ℝ) {N q c : ℕ} (hq : 0 < q) (hc : c ≤ N) :
    ∀ b ∈ outerDescriptorList m N q c, ValidDescriptor N b := by
  intro b hb
  obtain rfl | hb := Finset.mem_insert.mp hb
  · exact ⟨Nat.zero_le c,hc⟩
  · exact policyDescriptor_valid _ hq le_rfl hb
theorem outerDescriptorList_card (m : ℝ → ℝ) {N q c : ℕ} (hq : 0 < q) :
    (outerDescriptorList m N q c).card ≤ (N+1)^3+1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (policyDescriptorList_card _ hq) 1)
theorem outerEndpointMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) (x : Plane) (dir : UnitCircle) :
    0 ≤ outerEndpointMask Q ρ m N lam sig kap c x dir ∧
      outerEndpointMask Q ρ m N lam sig kap c x dir ≤ 1 := descriptorListMask_bounds Q hQ _ _ _ _ _ _ _ _ _ _
theorem measurable_outerEndpointMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) :
    Measurable (fun z : Plane × UnitCircle => outerEndpointMask Q ρ m N lam sig kap c z.1 z.2) :=
  measurable_descriptorListMask _ _ _ _ _ _ _ _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DescriptorMaskFailure
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem descriptor_mask_failure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ) (ha : SourceAngularBounds Q ρ m N lam sig)
    {b : PolicyDescriptor} (hb : ValidDescriptor N b) {x : Plane}
    (hx : ∃ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor b), x ∈ (Q.descendant P).carrier) :
    sourceArcLength {dir | descriptorSpatialMask Q ρ m N lam sig J 0 b x dir ≠ 1} ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  obtain ⟨P,hP,hx⟩ := hx
  simp only [descriptorSpatialMask,spatialAnchorMask_eq Q hQ ρ _ _ _ _ hP hx]
  apply (circleTestMask_failure_le _ (measurable_descriptorGoodSet _ _ _ _ _ _ _ _ _ _) _ _).trans
  exact descriptorGoodSet_exceptional Q ρ m N lam sig J ha hb
    ((mem_dyadicPaths _ P).mp (Finset.mem_filter.mp hP).1)
theorem listMask_failure_subset (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) (x : Plane) :
    {dir | descriptorListMask Q ρ m N lam sig J i S x dir ≠ 1} ⊆
      ⋃ b ∈ S, {dir | descriptorSpatialMask Q ρ m N lam sig J i b x dir ≠ 1} := by
  intro dir hdir
  by_contra hn
  have hh : ∀ b ∈ S, descriptorSpatialMask Q ρ m N lam sig J i b x dir = 1 := by
    intro b hb
    by_contra h
    exact hn (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,h⟩⟩)
  exact hdir (by simp only [descriptorListMask,Finset.prod_eq_one hh])
theorem ae_listMask_failure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (hcarry : ρ Q.carrierᶜ = 0) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ)
    (ha : SourceAngularBounds Q ρ m N lam sig) (S : Finset PolicyDescriptor)
    (hS : ∀ b ∈ S, ValidDescriptor N b) :
    ∀ᵐ x ∂ρ, sourceArcLength {dir | descriptorListMask Q ρ m N lam sig J 0 S x dir ≠ 1} ≤
      (S.card:ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  have hx : ∀ᵐ x ∂ρ, ∀ n : ℕ, ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier :=
    ae_all_iff.mpr (fun n => ae_occupied_anchor Q ρ hcarry n)
  filter_upwards [hx] with x hx
  apply (measure_mono (listMask_failure_subset Q ρ m N lam sig J 0 S x)).trans
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _b ∈ S, ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
      apply Finset.sum_le_sum
      intro b hb
      exact descriptor_mask_failure_bound Q hQ ρ m N lam sig J ha (hS b hb) (hx _)
    _ = _ := by simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DistanceMeasure
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def distanceWeight (z : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z.1 z.2) ^ (-1/2 : ℝ))
public noncomputable def weightedDistance (π : Measure (Plane × Plane)) : Measure ℝ :=
  Measure.map (fun z => dist z.1 z.2) (π.withDensity distanceWeight)
theorem weightedDistance_mass (π : Measure (Plane × Plane)) :
    weightedDistance π univ = ∫⁻ z, distanceWeight z ∂π := by
  rw [weightedDistance, Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
theorem weightedDistance_mass_bounds (π : Measure (Plane × Plane)) [IsProbabilityMeasure π]
    {dmin dmax : ℝ} (hmin : 0 < dmin)
    (hsep : ∀ᵐ z ∂π, dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax) :
    ENNReal.ofReal (dmax ^ (-1/2 : ℝ)) ≤ weightedDistance π univ ∧
      weightedDistance π univ ≤ ENNReal.ofReal (dmin ^ (-1/2 : ℝ)) := by
  rw [weightedDistance_mass]
  constructor
  · calc
      ENNReal.ofReal (dmax ^ (-1/2 : ℝ)) = ∫⁻ _ : Plane × Plane,
        ENNReal.ofReal (dmax ^ (-1/2 : ℝ)) ∂π := by simp
      _ ≤ ∫⁻ z, distanceWeight z ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hsep] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos (hmin.trans_le hz.1) hz.2 (by norm_num)
  · calc
      (∫⁻ z, distanceWeight z ∂π) ≤ ∫⁻ _ : Plane × Plane,
          ENNReal.ofReal (dmin ^ (-1/2 : ℝ)) ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hsep] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos hmin hz.1 (by norm_num)
      _ = ENNReal.ofReal (dmin ^ (-1/2 : ℝ)) := by simp
theorem weightedDistance_positive_finite (π : Measure (Plane × Plane)) [IsProbabilityMeasure π]
    {dmin dmax : ℝ} (hmin : 0 < dmin) (hmax : 0 < dmax)
    (hsep : ∀ᵐ z ∂π, dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax) :
    0 < weightedDistance π univ ∧ weightedDistance π univ < ∞ := by
  obtain ⟨hl,hu⟩ := weightedDistance_mass_bounds π hmin hsep
  exact ⟨(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hmax _)).trans_le hl,
    hu.trans_lt ENNReal.ofReal_lt_top⟩
theorem weightedDistance_carried (π : Measure (Plane × Plane))
    {E : Set Plane} (hE : IsCompact E) (hcarrier : π (E ×ˢ E)ᶜ = 0) :
    weightedDistance π (distanceSet E)ᶜ = 0 := by
  rw [weightedDistance, Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    (distanceSet_measurable hE).compl]
  apply withDensity_absolutelyContinuous π distanceWeight
  apply measure_mono_null _ hcarrier
  intro z hz hzin
  exact hz ⟨z.1,hzin.1,z.2,hzin.2,rfl⟩
theorem product_carried (μ ν : Measure Plane) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set Plane) (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0) :
    (μ.prod ν) (E ×ˢ E)ᶜ = 0 := by
  have hleft : (μ.prod ν) (Eᶜ ×ˢ (univ : Set Plane)) = 0 := by simp [Measure.prod_prod,hμ]
  have hright : (μ.prod ν) ((univ : Set Plane) ×ˢ Eᶜ) = 0 := by simp [Measure.prod_prod,hν]
  apply measure_mono_null _ (measure_union_null hleft hright)
  intro z hz
  by_cases hx : z.1 ∈ E
  · right
    refine ⟨Set.mem_univ _, ?_⟩
    intro hy
    exact hz ⟨hx,hy⟩
  · left
    exact ⟨hx,Set.mem_univ _⟩
theorem positive_distance_volume_of_weighted_ac (μ ν : Measure Plane)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set Plane} (hE : IsCompact E) (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0)
    {dmin dmax : ℝ} (hmin : 0 < dmin) (hmax : 0 < dmax)
    (hsep : ∀ᵐ z ∂(μ.prod ν), dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax)
    (hac : weightedDistance (μ.prod ν) ≪ volume) : 0 < volume (distanceSet E) := by
  exact distanceSet_positive_of_measure E (weightedDistance (μ.prod ν))
    (weightedDistance_positive_finite (μ.prod ν) hmin hmax hsep).1
    (weightedDistance_carried (μ.prod ν) hE (product_carried μ ν E hμ hν)) hac
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCapMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
theorem source_measure_set_le_densityNorm (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : sourceDensityNorm p γ ≠ ∞)
    (S : Set UnitCircle) (hS : MeasurableSet S) :
    γ S ≤ sourceDensityNorm p γ * (sourceArcLength S)^(1-1/p) := by
  have hT : sourceTestNorm q γ ≠ ∞ := by rwa [sourceTestNorm_eq_densityNorm γ hpq]
  let f : UnitCircle → ℝ := S.indicator (fun _ => 1)
  have hf : MemLp f (ENNReal.ofReal q) (γ + sourceArcLength) :=
    memLp_indicator_const _ hS _ (Or.inr (measure_ne_top _ _))
  have hb := sourceTestNorm_measurable_test_bound γ
    (Real.holderConjugate_iff.mp hpq.symm).1.le hT f hf
  have hi : ‖∫ x, f x ∂γ‖ = (γ S).toReal := by
    simp [f, integral_indicator hS, measureReal_def, Real.norm_eq_abs]
  have hn : eLpNorm f (ENNReal.ofReal q) sourceArcLength = (sourceArcLength S)^(1/q) := by
    simp only [f, eLpNorm_indicator_const hS (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top, enorm_one, one_mul, ENNReal.toReal_ofReal hpq.symm.nonneg]
  rw [hi, hn] at hb
  have he : (1:ℝ)/q = 1-1/p := by linarith [hpq.one_div_add_one_div]
  have ht : (sourceArcLength S)^(1/q) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) (measure_ne_top _ _)
  have hb' := ENNReal.ofReal_le_ofReal hb
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hT, ENNReal.ofReal_toReal ht, he, sourceTestNorm_eq_densityNorm γ hpq] at hb'
theorem radial_cap_mass_bound (ν : Measure Plane) [IsFiniteMeasure ν] (x : Plane)
    {p q : ℝ} (hpq : p.HolderConjugate q) {K w : ℝ≥0∞} (hK : K ≠ ∞)
    (hN : sourceDensityNorm p (ν.map (sourceRadialUnit x)) ≤ K)
    (S : Set UnitCircle) (hS : MeasurableSet S) (hSw : sourceArcLength S ≤ w) :
    ν (sourceRadialUnit x ⁻¹' S) ≤ K * w^(1-1/p) := by
  have hexp : 0 ≤ 1-1/p := by
    have he := hpq.one_div_add_one_div
    have hq := one_div_nonneg.mpr hpq.symm.nonneg
    linarith
  rw [← Measure.map_apply (measurable_sourceRadialUnit x) hS]
  exact (source_measure_set_le_densityNorm _ hpq (hN.trans_lt hK.lt_top).ne S hS).trans
    (mul_le_mul' hN (ENNReal.rpow_le_rpow hSw hexp))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialFailureMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
theorem measurable_sourceRadialUnit_joint :
    Measurable (fun z : Plane × Plane => sourceRadialUnit z.1 z.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Plane × Plane => sourceRadialVector z.1 z.2)
  unfold sourceRadialVector
  apply Measurable.ite (isClosed_eq continuous_snd continuous_fst).measurableSet measurable_const
  (have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; fun_prop)
public noncomputable def radialFailure (S : Plane → Set UnitCircle) : Set (Plane × Plane) :=
  {z | sourceRadialUnit z.1 z.2 ∈ S z.1}
theorem measurableSet_radialFailure (S : Plane → Set UnitCircle)
    (hS : MeasurableSet {z : Plane × UnitCircle | z.2 ∈ S z.1}) :
    MeasurableSet (radialFailure S) :=
  hS.preimage (measurable_fst.prodMk measurable_sourceRadialUnit_joint)
theorem radial_failure_mass_le (μ ν : ProbabilityMeasure Plane)
    {p q : ℝ} (hpq : p.HolderConjugate q) {K w : ℝ≥0∞} (hK : K ≠ ∞)
    (hN : ∀ᵐ x ∂(μ : Measure Plane), sourceDensityNorm p ((ν : Measure Plane).map (sourceRadialUnit x)) ≤ K)
    (S : Plane → Set UnitCircle)
    (hS : MeasurableSet {z : Plane × UnitCircle | z.2 ∈ S z.1})
    (hSw : ∀ᵐ x ∂(μ : Measure Plane), sourceArcLength (S x) ≤ w) :
    ((μ : Measure Plane).prod ν) (radialFailure S) ≤ K*w^(1-1/p) := by
  rw [Measure.prod_apply (measurableSet_radialFailure S hS)]
  calc
    (∫⁻ x, (ν : Measure Plane) (Prod.mk x ⁻¹' radialFailure S) ∂(μ : Measure Plane)) ≤
        ∫⁻ _, K*w^(1-1/p) ∂(μ : Measure Plane) := by
      apply lintegral_mono_ae
      filter_upwards [hN, hSw] with x hx hw
      have hSx : MeasurableSet (S x) := hS.preimage (measurable_const.prodMk measurable_id)
      exact radial_cap_mass_bound ν x hpq hK hx (S x) hSx hw
    _ = _ := by simp
public instance weightedDistance_finite (π : Measure (Plane × Plane))
    [IsFiniteMeasure (π.withDensity distanceWeight)] : IsFiniteMeasure (weightedDistance π) := by
  unfold weightedDistance
  infer_instance
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ClassPairCandidate
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def classPairMask (Q : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  let c := outerEntry m₁ m₂ N β
  ENNReal.ofReal (outerEndpointMask Q ρ m₁ N lam sig kap c z.1 (sourceRadialUnit z.1 z.2)*
    outerEndpointMask Q ν m₂ N lam sig kap c z.2 (sourceRadialUnit z.1 z.2))
theorem measurable_classPairMask (Q : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) :
    Measurable (classPairMask Q ρ ν m₁ m₂ N lam sig kap β) := by
  change Measurable (fun z : Plane × Plane => ENNReal.ofReal
    (outerEndpointMask Q ρ m₁ N lam sig kap (outerEntry m₁ m₂ N β) z.1 (sourceRadialUnit z.1 z.2)*
      outerEndpointMask Q ν m₂ N lam sig kap (outerEntry m₁ m₂ N β) z.2 (sourceRadialUnit z.1 z.2)))
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · exact (measurable_outerEndpointMask Q ρ m₁ N lam sig kap (outerEntry m₁ m₂ N β)).comp
      (f := fun z : Plane × Plane => (z.1, sourceRadialUnit z.1 z.2))
      (measurable_fst.prodMk measurable_sourceRadialUnit_joint)
  · exact (measurable_outerEndpointMask Q ν m₂ N lam sig kap (outerEntry m₁ m₂ N β)).comp
      (f := fun z : Plane × Plane => (z.2, sourceRadialUnit z.1 z.2))
      (measurable_snd.prodMk measurable_sourceRadialUnit_joint)
public noncomputable def classPairCandidate (Q : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((ρ.prod ν).withDensity (fun z => distanceWeight z*classPairMask Q ρ ν m₁ m₂ N lam sig kap β z)).map
    (fun z => dist z.1 z.2)
public noncomputable def classPairRemoved (Q : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((ρ.prod ν).withDensity (fun z => distanceWeight z*(1-classPairMask Q ρ ν m₁ m₂ N lam sig kap β z))).map
    (fun z => dist z.1 z.2)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RetainedPairMasks
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def actualClassDomain (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) : Set Plane :=
  leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T)
public noncomputable def actualClassMeasure (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) : Measure Plane :=
  normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T
theorem actualClassDomain_disjoint (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    (N B : ℕ) {T U : List ℕ} (hTU : T ≠ U) :
    Disjoint (actualClassDomain Q μ N B T) (actualClassDomain Q μ N B U) := by
  apply leafUnion_disjoint Q hQ (N := N)
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · exact classLeaves_disjoint _ _ hTU
theorem measurableSet_actualClassDomain (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) :
    MeasurableSet (actualClassDomain Q μ N B T) := leafUnion_measurable _ _
public noncomputable def retainedPairs (Q : DyadicSquare) (μ ν : Measure Plane) (N B₁ B₂ : ℕ) (lam : ℝ) :
    Finset (List ℕ × List ℕ) :=
  (retainedClassLabels Q μ N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))).product
    (retainedClassLabels Q ν N B₂ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))
public noncomputable def retainedPairMask (Q : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) (z : Plane × Plane) : ℝ≥0∞ := by
  classical
  exact if z.1 ∈ actualClassDomain Q μ N B₁ a.1 ∧ z.2 ∈ actualClassDomain Q ν N B₂ a.2 then
    classPairMask Q (actualClassMeasure Q μ N B₁ a.1) (actualClassMeasure Q ν N B₂ a.2)
      (m₁ a.1) (m₂ a.2) N lam sig kap β z else 0
public noncomputable def restoredShellMask (Q : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  (retainedPairs Q μ ν N B₁ B₂ lam).sup
    (fun a => retainedPairMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β a z)
theorem measurable_retainedPairMask (Q : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) (a : List ℕ × List ℕ) :
    Measurable (retainedPairMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β a) := by
  classical
  apply Measurable.ite
    (((measurableSet_actualClassDomain _ _ _ _ _).preimage measurable_fst).inter
      ((measurableSet_actualClassDomain _ _ _ _ _).preimage measurable_snd))
  · exact measurable_classPairMask _ _ _ _ _ _ _ _ _ _
  · exact measurable_const
theorem measurable_restoredShellMask (Q : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    Measurable (restoredShellMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β) := by
  classical
  have hs (S : Finset (List ℕ × List ℕ)) : Measurable (fun z : Plane × Plane =>
      S.sup (fun a => retainedPairMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β a z)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (measurable_const : Measurable (fun _ : Plane × Plane => (⊥:ENNReal)))
    | @insert pair pairs _ measurable_masks =>
      simp only [Finset.sup_insert]
      exact (measurable_retainedPairMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β pair).sup measurable_masks
  exact hs _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterMaskFailure
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem outerEntry_le (m₁ m₂ : ℝ → ℝ) (N : ℕ) (β : ℝ) : outerEntry m₁ m₂ N β ≤ N := by
  apply Finset.sup_le
  intro n hn
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
theorem actualClassMeasure_carry (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) :
    actualClassMeasure Q μ N B T Q.carrierᶜ = 0 := by
  rw [actualClassMeasure,normalizedClass_apply]
  have he : Q.carrierᶜ ∩ leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (leafUnion_subset Q hQ _ hx.2)
  rw [he,measure_empty,mul_zero]
public noncomputable def outerAllEntryFailure (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (x : Plane) : Set UnitCircle :=
  ⋃ c ∈ Finset.range (N+1), {dir | outerEndpointMask Q ρ m N lam sig kap c x dir ≠ 1}
theorem measurableSet_outerAllEntryFailure (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) :
    MeasurableSet {z : Plane × UnitCircle | z.2 ∈ outerAllEntryFailure Q ρ m N lam sig kap z.1} := by
  have he : {z : Plane × UnitCircle | z.2 ∈ outerAllEntryFailure Q ρ m N lam sig kap z.1} =
      ⋃ c ∈ Finset.range (N+1), {z : Plane × UnitCircle | outerEndpointMask Q ρ m N lam sig kap c z.1 z.2 ≠ 1} := by
    ext z
    simp only [outerAllEntryFailure,mem_ofPred_eq,mem_iUnion]
  rw [he]
  exact Finset.measurableSet_biUnion _ (fun entry _ =>
    (measurableSet_eq_fun (measurable_outerEndpointMask Q ρ m N lam sig kap entry)
      measurable_const).compl)
theorem ae_outerAllEntryFailure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (hcarry : ρ Q.carrierᶜ = 0) (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam sig : ℝ) {kap : ℝ} (hkap : 0 < kap) (ha : SourceAngularBounds Q ρ m N lam sig) :
    ∀ᵐ x ∂ρ, sourceArcLength (outerAllEntryFailure Q ρ m N lam sig kap x) ≤
      ((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  have hq := sourcePolicyBlock_pos hN hkap
  have hcard (entry : ℕ) :
      ((outerDescriptorList m N (sourcePolicyBlock N kap) entry).card : ENNReal) ≤
        (((N+1)^3+1 : ℕ) : ENNReal) := by
    exact_mod_cast outerDescriptorList_card m hq (c := entry)
  have hx : ∀ᵐ x ∂ρ, ∀ c : ℕ, c ≤ N → sourceArcLength
      {dir | outerEndpointMask Q ρ m N lam sig kap c x dir ≠ 1} ≤
        (((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
    apply ae_all_iff.mpr
    intro c
    by_cases hc : c ≤ N
    · filter_upwards [ae_listMask_failure_bound Q hQ ρ hcarry m N lam sig (sourceSmoothingLevels sig kap) ha
        (outerDescriptorList m N (sourcePolicyBlock N kap) c) (outerDescriptorList_valid m hq hc)] with x hx
      intro _
      exact hx.trans (mul_le_mul_left (hcard c) _)
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hc h))
  filter_upwards [hx] with x hx
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ Finset.range (N+1), (((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
      apply Finset.sum_le_sum
      intro c hc
      exact hx c (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
    _ = _ := by simp [mul_assoc]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RetainedAngularFailure
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem ae_actualClassMeasure_imp (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) (P : Plane → Prop)
    (hP : ∀ᵐ x ∂actualClassMeasure Q μ N B T, P x) :
    ∀ᵐ x ∂μ, x ∈ actualClassDomain Q μ N B T → P x := by
  apply (ae_restrict_iff' (measurableSet_actualClassDomain Q μ N B T)).mp
  simp only [actualClassMeasure,normalizedClass,classMeasure,Measure.restrict_apply_univ] at hP
  change ∀ᵐ x ∂(μ (actualClassDomain Q μ N B T))⁻¹ • μ.restrict (actualClassDomain Q μ N B T), P x at hP
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))).mp hP
public noncomputable def retainedAngularFailure (Q : DyadicSquare) (μ : Measure Plane)
    (m : List ℕ → ℝ → ℝ) (N B : ℕ) (lam sig kap : ℝ) (x : Plane) : Set UnitCircle :=
  ⋃ T ∈ retainedClassLabels Q μ N B (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
    {dir | x ∈ actualClassDomain Q μ N B T ∧
      dir ∈ outerAllEntryFailure Q (actualClassMeasure Q μ N B T) (m T) N lam sig kap x}
theorem measurableSet_retainedAngularFailure (Q : DyadicSquare) (μ : Measure Plane)
    (m : List ℕ → ℝ → ℝ) (N B : ℕ) (lam sig kap : ℝ) :
    MeasurableSet {z : Plane × UnitCircle | z.2 ∈ retainedAngularFailure Q μ m N B lam sig kap z.1} := by
  have he : {z : Plane × UnitCircle | z.2 ∈ retainedAngularFailure Q μ m N B lam sig kap z.1} =
      ⋃ T ∈ retainedClassLabels Q μ N B (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
        {z : Plane × UnitCircle | z.1 ∈ actualClassDomain Q μ N B T ∧
          z.2 ∈ outerAllEntryFailure Q (actualClassMeasure Q μ N B T) (m T) N lam sig kap z.1} := by
    ext z
    simp only [retainedAngularFailure,mem_ofPred_eq,mem_iUnion]
  rw [he]
  apply Finset.measurableSet_biUnion
  intro T _
  exact ((measurableSet_actualClassDomain Q μ N B T).preimage measurable_fst).inter
    (measurableSet_outerAllEntryFailure _ _ _ _ _ _ _)
theorem ae_retainedAngularFailure_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (m : List ℕ → ℝ → ℝ) {N H : ℕ} (hN : 0 < N)
    (δ lam sig : ℝ) {kap : ℝ} (hkap : 0 < kap) (hf : ActualClassFamily Q μ N H δ lam sig m) :
    ∀ᵐ x ∂μ, sourceArcLength (retainedAngularFailure Q μ m N (N/H) lam sig kap x) ≤
      (((4*N+1)^(2*H+1):ℕ):ENNReal)*((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*
        ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  classical
  let S := retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  let w := ((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
  have hx : ∀ᵐ x ∂μ, ∀ T : List ℕ, T ∈ S → x ∈ actualClassDomain Q μ N (N/H) T →
      sourceArcLength (outerAllEntryFailure Q (actualClassMeasure Q μ N (N/H) T) (m T) N lam sig kap x) ≤ w := by
    apply ae_all_iff.mpr
    intro T
    by_cases hT : T ∈ S
    · filter_upwards [ae_actualClassMeasure_imp Q μ N (N/H) T _
        (ae_outerAllEntryFailure_bound Q hQ _ (actualClassMeasure_carry Q hQ μ N (N/H) T) (m T)
          hN lam sig hkap (hf.profiles T hT).2)] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hT h))
  filter_upwards [hx] with x hx
  have hb : sourceArcLength (retainedAngularFailure Q μ m N (N/H) lam sig kap x) ≤ (S.card:ENNReal)*w := by
    apply (measure_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ _T ∈ S, w := by
        apply Finset.sum_le_sum
        intro T hT
        by_cases hdom : x ∈ actualClassDomain Q μ N (N/H) T
        · apply (measure_mono (fun _ h => h.2)).trans
          exact hx T hT hdom
        · have he : {dir | x ∈ actualClassDomain Q μ N (N/H) T ∧
              dir ∈ outerAllEntryFailure Q (actualClassMeasure Q μ N (N/H) T) (m T) N lam sig kap x} = ∅ := by
            ext dir; simp [hdom]
          rw [he,measure_empty]
          exact zero_le
      _ = _ := by simp
  apply hb.trans
  simpa only [w,mul_assoc] using
    mul_le_mul_left (show (S.card:ENNReal) ≤ (((4*N+1)^(2*H+1):ℕ):ENNReal) from by dsimp only [S]; exact_mod_cast hf.count) w
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RestoredMaskCoverage
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem sourceRadialUnit_swap {x y : Plane} (hxy : x ≠ y) :
    sourceRadialUnit y x = circleAntipode (sourceRadialUnit x y) := by
  apply Subtype.ext
  change sourceRadialVector y x = -sourceRadialVector x y
  simp only [sourceRadialVector,if_neg hxy,if_neg hxy.symm]
  rw [← neg_sub y x,norm_neg,smul_neg]
theorem outerEndpointMask_radial_swap (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) (z x y : Plane) :
    outerEndpointMask Q ρ m N lam sig kap c z (sourceRadialUnit y x) =
      outerEndpointMask Q ρ m N lam sig kap c z (sourceRadialUnit x y) := by
  by_cases hxy : x = y
  · subst y; rfl
  · rw [sourceRadialUnit_swap hxy]
    exact descriptorListMask_antipodal _ _ _ _ _ _ _ _ _ _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RestoredShellCandidates
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem weightedProductInput_finite (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (hsep : ∀ᵐ z ∂μ.prod ν, r ≤ dist z.1 z.2) :
    IsFiniteMeasure ((μ.prod ν).withDensity distanceWeight) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (b := ENNReal.ofReal (r^(-1/2:ℝ))) _ ENNReal.ofReal_lt_top
  calc
    _ ≤ ∫⁻ _ : Plane × Plane, ENNReal.ofReal (r^(-1/2:ℝ)) ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [hsep] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr hz (by norm_num))
    _ = _ := by simp
public noncomputable def restoredShellCandidate (Q : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => distanceWeight z*restoredShellMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β z)).map
    (fun z => dist z.1 z.2)
public noncomputable def restoredShellRemoved (Q : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => distanceWeight z*(1-restoredShellMask Q μ ν m₁ m₂ N B₁ B₂ lam sig kap β z))).map
    (fun z => dist z.1 z.2)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ActualRestorationBound
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def restorationArcBound (N H : ℕ) (lam sig : ℝ) : ENNReal :=
  (((4*N+1)^(2*H+1):ℕ):ENNReal)*((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*
    ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
public noncomputable def restorationDiscardBound (N H : ℕ) (lam : ℝ) : ENNReal :=
  ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
    (((4*N+1)^(2*H+1):ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RestorationSubpower
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
theorem restoration_polynomial_bound (H : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((4*(N:ℝ)+1)^(2*H+1)*((N:ℝ)+1)*(((N:ℝ)+1)^3+1)) ≤ ((2:ℝ)^N)^e := by
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos he) 2
  obtain ⟨N₂,h₂⟩ := fixed_polynomial_subpower (2*H+5) (half_pos he)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hb : (N:ℝ)+1 ≤ 4*(N:ℝ)+1 := by linarith
  have hpow : ((N:ℝ)+1)^3+1 ≤ 2*(4*(N:ℝ)+1)^3 := by nlinarith [pow_le_pow_left₀ (by positivity) hb 3]
  calc
    _ ≤ (4*(N:ℝ)+1)^(2*H+1)*(4*(N:ℝ)+1)*(2*(4*(N:ℝ)+1)^3) := by gcongr
    _ = 2*(4*(N:ℝ)+1)^(2*H+5) := by
      rw [show 2*H+5 = (2*H+1)+1+3 by omega,pow_add,pow_add,pow_one]
      ring
    _ ≤ ((2:ℝ)^N)^(e/2)*((2:ℝ)^N)^(e/2) :=
      mul_le_mul (h₁ N ((le_max_left _ _).trans hN)) (h₂ N ((le_max_right _ _).trans hN)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem restorationArcBound_decay (H : ℕ) {lam sig : ℝ} (he : 0 < lam+sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      restorationArcBound N H lam sig ≤ ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)/2)) := by
  obtain ⟨N₀,h₀⟩ := restoration_polynomial_bound H (half_pos he)
  refine ⟨N₀,?_⟩
  intro N hN
  have hp : 0 < (2:ℝ)^N := by positivity
  have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h₀ N hN)
    (Real.rpow_nonneg hp.le (-(lam+sig))))
  have hr : ((2:ℝ)^N)^((lam+sig)/2)*((2:ℝ)^N)^(-(lam+sig)) = ((2:ℝ)^N)^(-(lam+sig)/2) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [hr] at hh
  rw [ENNReal.ofReal_mul (by positivity)] at hh
  have hc : ENNReal.ofReal ((4*(N:ℝ)+1)^(2*H+1)*((N:ℝ)+1)*(((N:ℝ)+1)^3+1)) =
      (((4*N+1)^(2*H+1):ℕ):ENNReal)*((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal) := by
    norm_cast
  rw [hc] at hh
  exact hh
theorem restorationDiscardBound_decay (H : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      restorationDiscardBound N H lam ≤ ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
        ENNReal.ofReal (((2:ℝ)^N)^(-lam/2)) := by
  obtain ⟨N₀,h₀⟩ := fixed_polynomial_subpower (2*H+1) (half_pos hlam)
  refine ⟨N₀,?_⟩
  intro N hN
  apply add_le_add_right
  have hp : 0 < (2:ℝ)^N := by positivity
  have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h₀ N hN) (Real.rpow_nonneg hp.le (-lam)))
  have hr : ((2:ℝ)^N)^(lam/2)*((2:ℝ)^N)^(-lam) = ((2:ℝ)^N)^(-lam/2) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [hr] at hh
  rw [ENNReal.ofReal_mul (by positivity)] at hh
  have hc : ENNReal.ofReal ((4*(N:ℝ)+1)^(2*H+1)) = (((4*N+1)^(2*H+1):ℕ):ENNReal) := by norm_cast
  rw [hc] at hh
  exact hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RestorationPowerRate
section
namespace OAI
namespace PlanarFalconer
open scoped ENNReal
theorem restoration_power_rate (H₁ H₂ : ℕ) {lam sig p q : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig) (hpq : p.HolderConjugate q) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C K : ENNReal,
      C*(restorationDiscardBound N H₁ lam+restorationDiscardBound N H₂ lam+
        K*(restorationArcBound N H₁ lam sig)^(1-1/p)+K*(restorationArcBound N H₂ lam sig)^(1-1/p)) ≤
      (C*(4+2*K))*ENNReal.ofReal (((2:ℝ)^N)^(-eta)) := by
  have ha : 0 < 1-1/p := by
    have hh := hpq.one_div_add_one_div
    have hq := one_div_pos.mpr hpq.symm.pos
    linarith
  let eta := min 2 (min (lam/2) ((lam+sig)*(1-1/p)/2))
  have heta : 0 < eta := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨N₁,h₁⟩ := restorationDiscardBound_decay H₁ hlam
  obtain ⟨N₂,h₂⟩ := restorationDiscardBound_decay H₂ hlam
  obtain ⟨N₃,h₃⟩ := restorationArcBound_decay H₁ (add_pos hlam hsig)
  obtain ⟨N₄,h₄⟩ := restorationArcBound_decay H₂ (add_pos hlam hsig)
  refine ⟨eta,heta,max (max N₁ N₂) (max N₃ N₄),?_⟩
  intro N hN C K
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₄ : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let Z := ENNReal.ofReal (((2:ℝ)^N)^(-eta))
  have hpow (e : ℝ) (he : eta ≤ e) : ENNReal.ofReal (((2:ℝ)^N)^(-e)) ≤ Z :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (neg_le_neg he))
  have h2 := hpow 2 (min_le_left _ _)
  have hl := hpow (lam/2) ((min_le_right _ _).trans (min_le_left _ _))
  have harc : (ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)/2)))^(1-1/p) ≤ Z := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le,← Real.rpow_mul (by positivity)]
    have he : -(lam+sig)/2*(1-1/p) = -((lam+sig)*(1-1/p)/2) := by ring
    rw [he]
    exact hpow _ ((min_le_right _ _).trans (min_le_right _ _))
  have hd₁ : restorationDiscardBound N H₁ lam ≤ Z+Z := by
    apply (h₁ N hN₁).trans
    simpa only [neg_div] using add_le_add h2 hl
  have hd₂ : restorationDiscardBound N H₂ lam ≤ Z+Z := by
    apply (h₂ N hN₂).trans
    simpa only [neg_div] using add_le_add h2 hl
  have hw₁ : (restorationArcBound N H₁ lam sig)^(1-1/p) ≤ Z :=
    (ENNReal.rpow_le_rpow (h₃ N hN₃) ha.le).trans harc
  have hw₂ : (restorationArcBound N H₂ lam sig)^(1-1/p) ≤ Z :=
    (ENNReal.rpow_le_rpow (h₄ N hN₄) ha.le).trans harc
  calc
    _ ≤ C*((Z+Z)+(Z+Z)+K*Z+K*Z) := by gcongr
    _ = (C*(4+2*K))*Z := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootMasks
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def twoRootPairMask (Q₀ Q₁ : DyadicSquare) (ρ ν : Measure Plane)
    (m₀ m₁ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) : ENNReal :=
  let c := outerEntry m₀ m₁ N β
  ENNReal.ofReal (outerEndpointMask Q₀ ρ m₀ N lam sig kap c z.1 (sourceRadialUnit z.1 z.2) *
    outerEndpointMask Q₁ ν m₁ N lam sig kap c z.2 (sourceRadialUnit z.1 z.2))
theorem measurable_twoRootPairMask (Q₀ Q₁ : DyadicSquare) (ρ ν : Measure Plane)
    (m₀ m₁ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) :
    Measurable (twoRootPairMask Q₀ Q₁ ρ ν m₀ m₁ N lam sig kap β) := by
  let entry := outerEntry m₀ m₁ N β
  let leftMask : Plane × UnitCircle → ℝ := fun endpoint =>
    outerEndpointMask Q₀ ρ m₀ N lam sig kap entry endpoint.1 endpoint.2
  let rightMask : Plane × UnitCircle → ℝ := fun endpoint =>
    outerEndpointMask Q₁ ν m₁ N lam sig kap entry endpoint.1 endpoint.2
  have hleft : Measurable leftMask :=
    measurable_outerEndpointMask Q₀ ρ m₀ N lam sig kap entry
  have hright : Measurable rightMask :=
    measurable_outerEndpointMask Q₁ ν m₁ N lam sig kap entry
  change Measurable (fun point : Plane × Plane => ENNReal.ofReal
    (leftMask (point.1, sourceRadialUnit point.1 point.2) *
      rightMask (point.2, sourceRadialUnit point.1 point.2)))
  exact ((hleft.comp (measurable_fst.prodMk measurable_sourceRadialUnit_joint)).mul
    (hright.comp (measurable_snd.prodMk measurable_sourceRadialUnit_joint))).ennreal_ofReal
theorem twoRootPairMask_le_one (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (ρ ν : Measure Plane) (m₀ m₁ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) :
    twoRootPairMask Q₀ Q₁ ρ ν m₀ m₁ N lam sig kap β z ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  have h₀ := outerEndpointMask_bounds Q₀ hQ₀ ρ m₀ N lam sig kap (outerEntry m₀ m₁ N β) z.1 (sourceRadialUnit z.1 z.2)
  have h₁ := outerEndpointMask_bounds Q₁ hQ₁ ν m₁ N lam sig kap (outerEntry m₀ m₁ N β) z.2 (sourceRadialUnit z.1 z.2)
  nlinarith
public noncomputable def retainedRootPairs (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (N B₀ B₁ : ℕ) (lam : ℝ) : Finset (List ℕ × List ℕ) :=
  (retainedClassLabels Q₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))).product
    (retainedClassLabels Q₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))
public noncomputable def twoRootRetainedMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) (z : Plane × Plane) : ENNReal :=
  (actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2).indicator
    (twoRootPairMask Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
      (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β) z
public noncomputable def restoredTwoRootMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) : ENNReal :=
  ∑ a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam,
    twoRootRetainedMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a z
theorem measurable_twoRootRetainedMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (a : List ℕ × List ℕ) :
    Measurable (twoRootRetainedMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a) :=
  (measurable_twoRootPairMask ..).indicator
    ((measurableSet_actualClassDomain ..).prod (measurableSet_actualClassDomain ..))
theorem measurable_restoredTwoRootMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) :
    Measurable (restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β) :=
  Finset.measurable_sum _ (fun _ _ => measurable_twoRootRetainedMask ..)
theorem twoRoot_domain_unique (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : Measure Plane) (N B₀ B₁ : ℕ) {a b : List ℕ × List ℕ} {z : Plane × Plane}
    (ha : z ∈ actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2)
    (hb : z ∈ actualClassDomain Q₀ μ N B₀ b.1 ×ˢ actualClassDomain Q₁ ν N B₁ b.2) : a = b := by
  apply Prod.ext
  · by_contra hn
    exact Set.disjoint_left.mp (actualClassDomain_disjoint Q₀ hQ₀ μ N B₀ hn) ha.1 hb.1
  · by_contra hn
    exact Set.disjoint_left.mp (actualClassDomain_disjoint Q₁ hQ₁ ν N B₁ hn) ha.2 hb.2
theorem restoredTwoRootMask_on_pair (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : Measure Plane) (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    {a : List ℕ × List ℕ} (ha : a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam) {z : Plane × Plane}
    (hz : z ∈ actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z =
      twoRootPairMask Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
        (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β z := by
  classical
  rw [restoredTwoRootMask, Finset.sum_eq_single a]
  · exact Set.indicator_of_mem hz _
  · intro b _ hba
    apply Set.indicator_of_notMem
    exact fun hb => hba (twoRoot_domain_unique Q₀ Q₁ hQ₀ hQ₁ μ ν N B₀ B₁ hb hz)
  · exact fun hn => (hn ha).elim
theorem restoredTwoRootMask_discarded (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) {z : Plane × Plane}
    (hz : z.1 ∉ retainedClassUnion Q₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) ∨
      z.2 ∉ retainedClassUnion Q₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have ha := Finset.mem_product.mp ha
  apply Set.indicator_of_notMem
  intro h
  rcases hz with hz | hz
  · exact hz (mem_iUnion₂.mpr ⟨a.1,ha.1,h.1⟩)
  · exact hz (mem_iUnion₂.mpr ⟨a.2,ha.2,h.2⟩)
theorem restoredTwoRootMask_le_one (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : Measure Plane) (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z ≤ 1 := by
  classical
  by_cases hx : z.1 ∈ retainedClassUnion Q₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  · by_cases hy : z.2 ∈ retainedClassUnion Q₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    · obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨U,hU,hy⟩ := mem_iUnion₂.mp hy
      rw [restoredTwoRootMask_on_pair Q₀ Q₁ hQ₀ hQ₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β
        (a := (T,U)) (Finset.mem_product.mpr ⟨hT,hU⟩) ⟨hx,hy⟩]
      exact twoRootPairMask_le_one Q₀ Q₁ hQ₀ hQ₁ ..
    · rw [restoredTwoRootMask_discarded Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β (Or.inr hy)]
      exact zero_le_one
  · rw [restoredTwoRootMask_discarded Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β (Or.inl hx)]
    exact zero_le_one
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootCandidates
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def restoredTwoRootCandidate (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => distanceWeight z*restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z)).map
    (fun z => dist z.1 z.2)
public noncomputable def restoredTwoRootRemoved (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => distanceWeight z*(1-restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z))).map
    (fun z => dist z.1 z.2)
theorem restoredTwoRootCandidate_decomposition (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    weightedDistance (μ.prod ν) = restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β+
      restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β := by
  exact masked_pushforward_decomposition (μ.prod ν) (fun z => dist z.1 z.2) (by (have := @OAI.PlanarFalconer.measurable_restoredTwoRootMask; fun_prop))
    distanceWeight (restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) (by unfold distanceWeight; (have := @OAI.PlanarFalconer.measurable_restoredTwoRootMask; fun_prop))
    (measurable_restoredTwoRootMask ..)
    (fun z => restoredTwoRootMask_le_one Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z)
theorem restoredTwoRootCandidate_finite (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsFiniteMeasure ((μ.prod ν).withDensity distanceWeight)]
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    IsFiniteMeasure (restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) ∧
      IsFiniteMeasure (restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) :=
  finite_summands _ _ _ (restoredTwoRootCandidate_decomposition Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)
theorem restoredTwoRootCandidate_totalVariation (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsFiniteMeasure ((μ.prod ν).withDensity distanceWeight)]
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) :
    let h := restoredTwoRootCandidate_finite Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β
    letI := h.1
    letI := h.2
    ((weightedDistance (μ.prod ν)).toSignedMeasure-
      (restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).toSignedMeasure).totalVariation =
      restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β := by
  let := (restoredTwoRootCandidate_finite Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).1
  let := (restoredTwoRootCandidate_finite Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).2
  exact totalVariation_sub_of_add _ _ _ (restoredTwoRootCandidate_decomposition Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootMaskCoverage
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem restoredTwoRootMask_one_outside (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane)
    (hx : z.1 ∈ retainedClassUnion Q₀ μ N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))
    (hy : z.2 ∈ retainedClassUnion Q₁ ν N B₂ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))
    (hf₁ : sourceRadialUnit z.1 z.2 ∉ retainedAngularFailure Q₀ μ m₁ N B₁ lam sig kap z.1)
    (hf₂ : sourceRadialUnit z.2 z.1 ∉ retainedAngularFailure Q₁ ν m₂ N B₂ lam sig kap z.2) :
    restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z = 1 := by
  obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨U,hU,hy⟩ := mem_iUnion₂.mp hy
  rw [restoredTwoRootMask_on_pair Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β (a := (T,U)) (z := z) (Finset.mem_product.mpr ⟨hT,hU⟩) ⟨hx,hy⟩]
  let c := outerEntry (m₁ T) (m₂ U) N β
  have hc : c ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (outerEntry_le _ _ _ _))
  have h₁ : outerEndpointMask Q₀ (actualClassMeasure Q₀ μ N B₁ T) (m₁ T) N lam sig kap c z.1 (sourceRadialUnit z.1 z.2) = 1 := by
    by_contra hn
    exact hf₁ (mem_iUnion₂.mpr ⟨T,hT,hx,mem_iUnion₂.mpr ⟨c,hc,hn⟩⟩)
  have h₂ : outerEndpointMask Q₁ (actualClassMeasure Q₁ ν N B₂ U) (m₂ U) N lam sig kap c z.2 (sourceRadialUnit z.1 z.2) = 1 := by
    by_contra hn
    apply hf₂
    refine mem_iUnion₂.mpr ⟨U,hU,hy,mem_iUnion₂.mpr ⟨c,hc,?_⟩⟩
    simpa only [Set.mem_ofPred_eq,outerEndpointMask_radial_swap] using hn
  change ENNReal.ofReal (outerEndpointMask Q₀ (actualClassMeasure Q₀ μ N B₁ T) (m₁ T) N lam sig kap c z.1 (sourceRadialUnit z.1 z.2)*
    outerEndpointMask Q₁ (actualClassMeasure Q₁ ν N B₂ U) (m₂ U) N lam sig kap c z.2 (sourceRadialUnit z.1 z.2)) = 1
  rw [h₁,h₂,mul_one,ENNReal.ofReal_one]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootRestoration
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem two_root_restored_removed_mass_bound (Q₀ Q₁ : DyadicSquare) (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side)
    (μ ν : ProbabilityMeasure Plane) (m₁ m₂ : List ℕ → ℝ → ℝ)
    {N H₁ H₂ : ℕ} (hN : 0 < N) (δ lam sig : ℝ) {kap : ℝ} (hkap : 0 < kap) (β : ℝ)
    (hf₁ : ActualClassFamily Q₀ μ N H₁ δ lam sig m₁) (hf₂ : ActualClassFamily Q₁ ν N H₂ δ lam sig m₂)
    {p q : ℝ} (hpq : p.HolderConjugate q) {K C : ENNReal} (hK : K ≠ ∞)
    (hμrad : ∀ᵐ x ∂(μ:Measure Plane), sourceDensityNorm p ((ν:Measure Plane).map (sourceRadialUnit x)) ≤ K)
    (hνrad : ∀ᵐ y ∂(ν:Measure Plane), sourceDensityNorm p ((μ:Measure Plane).map (sourceRadialUnit y)) ≤ K)
    (hweight : ∀ᵐ z ∂(μ:Measure Plane).prod ν, distanceWeight z ≤ C) :
    restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N (N/H₁) (N/H₂) lam sig kap β univ ≤
      C*(restorationDiscardBound N H₁ lam+restorationDiscardBound N H₂ lam+
        K*(restorationArcBound N H₁ lam sig)^(1-1/p)+K*(restorationArcBound N H₂ lam sig)^(1-1/p)) := by
  let A := retainedClassUnion Q₀ μ N (N/H₁) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  let B := retainedClassUnion Q₁ ν N (N/H₂) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  let S := retainedAngularFailure Q₀ μ m₁ N (N/H₁) lam sig kap
  let T := retainedAngularFailure Q₁ ν m₂ N (N/H₂) lam sig kap
  let bad : Set (Plane × Plane) := ((Aᶜ ×ˢ univ ∪ univ ×ˢ Bᶜ) ∪ radialFailure S) ∪ Prod.swap ⁻¹' radialFailure T
  have hS := measurableSet_retainedAngularFailure Q₀ μ m₁ N (N/H₁) lam sig kap
  have hT := measurableSet_retainedAngularFailure Q₁ ν m₂ N (N/H₂) lam sig kap
  have hbS := radial_failure_mass_le μ ν hpq hK hμrad S hS
    (ae_retainedAngularFailure_bound Q₀ hQ₀ μ m₁ hN δ lam sig hkap hf₁)
  have hbT := radial_failure_mass_le ν μ hpq hK hνrad T hT
    (ae_retainedAngularFailure_bound Q₁ hQ₁ ν m₂ hN δ lam sig hkap hf₂)
  have hswap : ((μ:Measure Plane).prod (ν:Measure Plane)) (Prod.swap ⁻¹' radialFailure T) =
      ((ν:Measure Plane).prod (μ:Measure Plane)) (radialFailure T) := by
    rw [← Measure.map_apply measurable_swap (measurableSet_radialFailure T hT),Measure.prod_swap]
  have hbad : ((μ:Measure Plane).prod (ν:Measure Plane)) bad ≤
      restorationDiscardBound N H₁ lam+restorationDiscardBound N H₂ lam+
        K*(restorationArcBound N H₁ lam sig)^(1-1/p)+K*(restorationArcBound N H₂ lam sig)^(1-1/p) := by
    calc
      _ ≤ (((μ:Measure Plane).prod (ν:Measure Plane)) (Aᶜ ×ˢ (univ : Set Plane))+((μ:Measure Plane).prod (ν:Measure Plane)) ((univ : Set Plane) ×ˢ Bᶜ)+
          ((μ:Measure Plane).prod (ν:Measure Plane)) (radialFailure S))+((μ:Measure Plane).prod (ν:Measure Plane)) (Prod.swap ⁻¹' radialFailure T) := by
        apply (measure_union_le _ _).trans
        apply add_le_add
        · apply (measure_union_le _ _).trans
          exact add_le_add (measure_union_le _ _) le_rfl
        · exact le_rfl
      _ ≤ _ := by
        simp only [Measure.prod_prod,measure_univ,mul_one,one_mul,hswap]
        exact add_le_add (add_le_add (add_le_add hf₁.discarded hf₂.discarded) hbS) hbT
  apply (removed_pushforward_mass_le ((μ:Measure Plane).prod (ν:Measure Plane)) (fun z => dist z.1 z.2) (by (have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit_joint; have := @OAI.PlanarFalconer.measurable_restoredTwoRootMask; fun_prop))
    distanceWeight (restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N (N/H₁) (N/H₂) lam sig kap β) bad C hweight ?_).trans
  · exact mul_le_mul_right hbad C
  · apply Filter.Eventually.of_forall
    intro z hz
    have hx : z.1 ∈ A := by
      by_contra hn
      exact hz (Or.inl (Or.inl (Or.inl ⟨hn,mem_univ _⟩)))
    have hy : z.2 ∈ B := by
      by_contra hn
      exact hz (Or.inl (Or.inl (Or.inr ⟨mem_univ _,hn⟩)))
    have hfS : sourceRadialUnit z.1 z.2 ∉ S z.1 := by
      intro h
      exact hz (Or.inl (Or.inr h))
    have hfT : sourceRadialUnit z.2 z.1 ∉ T z.2 := by
      intro h
      exact hz (Or.inr h)
    exact restoredTwoRootMask_one_outside Q₀ Q₁ hQ₀ hQ₁ μ ν m₁ m₂ N (N/H₁) (N/H₂) lam sig kap β z hx hy hfS hfT
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileBlockRefinement
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem RegularizedProfileData.unitBlocks {Q : DyadicSquare} {ρ : Measure Plane}
    {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N B δ lam m) (hB : 0 < B) :
    RegularizedProfileData Q ρ N 1 δ lam m := by
  refine ⟨h.probability,h.continuous,h.zero,h.slope,?_,h.cells,h.envelope,h.adjusted,h.packing⟩
  intro i hi
  have hiN : i ≤ N := by simpa only [Nat.div_one] using Nat.le_of_lt_succ hi
  have hj : i/B < N/B+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hiN)
  obtain ⟨a,b,hab⟩ := h.affine (i/B) hj
  refine ⟨a,b,?_⟩
  intro u hlo hhi
  apply hab u
  · apply le_trans _ hlo
    apply Nat.cast_le.mpr
    simp only [blockDepth,Nat.mul_one]
    apply Nat.sub_le_sub_left
    have hh : i < (i/B+1)*B := by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ i hB
    omega
  · apply hhi.trans
    apply Nat.cast_le.mpr
    simp only [blockDepth,Nat.mul_one]
    exact Nat.sub_le_sub_left (Nat.div_mul_le_self i B) N
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterEntryProfile
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem outer_entry_profile_bounds {δ β lam kap : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : β = δ/10) (hlam : 0 ≤ lam)
    (hlamδ : lam < δ/1000) (hkap : 0 < kap) (hkapβ : 1000000*kap < β)
    (N : ℕ) (hN : 400 ≤ N) (hlarge : 2 ≤ β*(N:ℝ))
    (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ)
    (B : ℕ) (hprof : ∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) :
    let A := fun l (t : ℕ) => mass l t-(t:ℝ)/N
    let c := outerEntry (mass 0) (mass 1) N β
    let q := sourcePolicyBlock N kap
    c < N ∧ β*(N:ℝ)/2 ≤ (c:ℝ) ∧ (c:ℝ) < (N:ℝ)/4 ∧
    kap*N ≤ (c:ℝ) ∧ 2*c ≤ N ∧ c+100*q < N ∧
    (∀ t, c ≤ t → t ≤ N → β-1/(N:ℝ) ≤ min (A 0 t) (A 1 t)) ∧
    min (height (A 0) 0 c) (height (A 1) 0 c)-
      (potential (A 0) c N (10*q)+potential (A 1) c N (10*q))/2 ≤ -β+5*lam+2/(N:ℝ) := by
  let A := fun l (t : ℕ) => mass l t-(t:ℝ)/N
  let c := outerEntry (mass 0) (mass 1) N β
  let q := sourcePolicyBlock N kap
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hβpos : 0 < β := by linarith only [hβ, hlam, hlamδ]
  have hs := outerEntry_spec (mass 0) (mass 1) N (hprof 0).zero (hprof 1).zero hβpos.le
  have hAN (l : Fin 2) : β < A l N := by
    have hh := ((hprof l).envelope N le_rfl).1
    have hid : δ*(N:ℝ)/(N:ℝ) = δ := by field_simp
    rw [hid] at hh
    dsimp only [A]
    linarith
  have hstep (t : ℕ) (ht : t < N) :
      min (A 0 (t+1)) (A 1 (t+1)) ≤ min (A 0 t) (A 1 t)+1/(N:ℝ) := by
    have hstepSide (l : Fin 2) : A l (t+1) ≤ A l t+1/(N:ℝ) := by
      have hh := (hprof l).adjusted (t:ℝ) ((t+1:ℕ):ℝ) (Nat.cast_nonneg _) (Nat.cast_le.mpr ht.le)
        (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega))
      have ht' : ((t+1:ℕ):ℝ)-(t:ℝ) = 1 := by push_cast; ring
      rw [ht',abs_one] at hh
      have hh' := (abs_le.mp hh).2
      dsimp only [A]
      linarith
    exact min_step (A 0) (A 1) (hstepSide 0) (hstepSide 1)
  have htail := last_crossing_tail (fun t => min (A 0 t) (A 1 t)) hs.1 hs.2.1
    (lt_min (hAN 0) (hAN 1)) (by positivity : 0 ≤ 1/(N:ℝ)) hs.2.2 hstep
  have hlower (l : Fin 2) : δ*((c:ℝ)/(N:ℝ))-5*lam ≤ A l c := by
    simpa only [mul_div_assoc,A] using ((hprof l).envelope c hs.1).1
  have hdepth := entry_depth_bounds (fun t => min (A 0 t) (A 1 t)) hNpos hδ hβ hlamδ hlarge
    htail.1 hs.2.1 (hs.2.2 (c+1) (by omega) (by omega))
    (le_min (hlower 0) (hlower 1))
    ((min_le_left _ _).trans ((hprof 0).envelope (c+1) (by omega)).2)
  have hkc : kap*N ≤ (c:ℝ) := by
    have hk : kap ≤ β/2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hNpos.le]
  have hc2 : 2*c ≤ N := by
    have hc2' : (2:ℝ)*c ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) c]
    exact_mod_cast hc2'
  have hqR : (q:ℝ) < kap*N+1 := Nat.ceil_lt_add_one (by positivity)
  have hκsmall : kap < 1/1000 := by linarith
  have hN400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have hw : c+100*q < N := by
    have hh : (c:ℝ)+100*(q:ℝ) < N := by
      nlinarith [mul_nonneg (show 0 ≤ 1/1000-kap by linarith) hNpos.le]
    exact_mod_cast hh
  have hqpos : 0 < q := sourcePolicyBlock_pos (by omega) hkap
  have hlow (l : Fin 2) (t : ℕ) (ht : t ≤ c) : -5*lam ≤ A l t := by
    have hh := ((hprof l).envelope t (ht.trans hs.1)).1
    have hp : 0 ≤ δ*(t:ℝ)/(N:ℝ) := by positivity
    dsimp only [A]
    linarith
  have hg := outer_profile_gain (A 0) (A 1) (d := 5*lam) (by omega : 0 < 10*q)
    (by omega : c+10*q ≤ N) hs.2.1 (by simpa only [neg_mul] using hlow 0) (by simpa only [neg_mul] using hlow 1) htail.2
  refine ⟨htail.1,hdepth.1,hdepth.2,hkc,hc2,hw,htail.2,?_⟩
  dsimp only
  rw [outer_exponent_identity] at hg
  convert hg using 1; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DyadicIntegralSplitting
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem DyadicSquare.biUnion_descendants (Q : DyadicSquare) (hQ : 0 < Q.side)
    (n : ℕ) : (⋃ P ∈ dyadicPaths n, (Q.descendant P).carrier) = Q.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨P, _, hx⟩ := mem_iUnion₂.mp hx
    exact Q.descendant_subset hQ P hx
  · intro hx
    obtain ⟨P, hP, hxP⟩ := Q.mem_descendant_at_depth n hx
    exact mem_iUnion₂.mpr ⟨P, hP, hxP⟩
theorem DyadicSquare.integral_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) (f : Plane → ℂ)
    (hf : IntegrableOn f Q.carrier ρ) :
    (∫ x in Q.carrier, f x ∂ρ) =
      ∑ P ∈ dyadicPaths n, ∫ x in (Q.descendant P).carrier, f x ∂ρ := by
  rw [← Q.biUnion_descendants hQ n]
  apply integral_biUnion_finset
  · exact fun P _ => (Q.descendant P).measurable
  · intro P hP S hS hne
    exact Q.descendants_disjoint hQ
      (((mem_dyadicPaths n P).mp hP).trans ((mem_dyadicPaths n S).mp hS).symm) hne
  · exact fun P _ => hf.mono_set (Q.descendant_subset hQ P)
theorem DyadicSquare.integral_split_occupied (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) (f : Plane → ℂ)
    (hf : IntegrableOn f Q.carrier ρ) :
    (∫ x in Q.carrier, f x ∂ρ) =
      ∑ P ∈ occupiedAnchorPaths Q ρ n, ∫ x in (Q.descendant P).carrier, f x ∂ρ := by
  classical
  rw [Q.integral_split hQ ρ n f hf]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro P hP hnot
  have hz : ρ (Q.descendant P).carrier = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hP, bot_lt_iff_ne_bot.mpr hne⟩)
  rw [Measure.restrict_eq_zero.mpr hz, integral_zero_measure]
theorem DyadicSquare.mass_split_occupied (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) :
    ρ Q.carrier = ∑ P ∈ occupiedAnchorPaths Q ρ n, ρ (Q.descendant P).carrier := by
  classical
  have hall : ρ Q.carrier = ∑ P ∈ dyadicPaths n, ρ (Q.descendant P).carrier := by
    rw [← Q.biUnion_descendants hQ n]
    apply measure_biUnion_finset
    · intro P hP S hS hne
      exact Q.descendants_disjoint hQ
        (((mem_dyadicPaths n P).mp hP).trans ((mem_dyadicPaths n S).mp hS).symm) hne
    · exact fun P _ => (Q.descendant P).measurable
  rw [hall]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro P hP hnot
  by_contra hne
  exact hnot (Finset.mem_filter.mpr ⟨hP, bot_lt_iff_ne_bot.mpr hne⟩)
theorem DyadicSquare.normalized_mass_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (n : ℕ) (M : ℝ) :
    (∑ P ∈ occupiedAnchorPaths Q ρ n, (ρ (Q.descendant P).carrier).toReal / M) =
      (ρ Q.carrier).toReal / M := by
  rw [← Finset.sum_div, Q.mass_split_occupied hQ ρ n, ENNReal.toReal_sum]
  exact fun P _ => measure_ne_top ρ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTransformSplitting
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem angular_integrand_norm (r : ℝ) (ω : UnitCircle) (x : Plane)
    (b : Plane → UnitCircle → ℂ) :
    ‖Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ)) * b x ω‖ =
      ‖b x ω‖ := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
theorem integrableOn_angular_integrand (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2))
    (C : ℝ) (hC : ∀ x ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    IntegrableOn (fun x =>
      Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ)) * b x ω) X ρ := by
  apply (integrable_const C).mono
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · fun_prop
    · exact hb.comp (measurable_id.prodMk measurable_const)
  · filter_upwards with x
    rw [angular_integrand_norm]
    exact (hC x ω).trans (le_abs_self C)
theorem sourceAngularTransform_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (n : ℕ) (Ma Mp : ℝ) (hMp : Mp ≠ 0)
    (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2))
    (C : ℝ) (hC : ∀ x ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ Q.carrier Ma b r ω =
      (Mp / Ma) • ∑ P ∈ occupiedAnchorPaths Q ρ n,
        sourceAngularTransform ρ (Q.descendant P).carrier Mp b r ω := by
  unfold sourceAngularTransform
  rw [Q.integral_split_occupied hQ ρ n _ (integrableOn_angular_integrand ρ _ b hb C hC r ω)]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hMp, one_div]
theorem sourceAngularTransform_norm_le (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) (M : ℝ) (hM : 0 < M) (b : Plane → UnitCircle → ℂ)
    (C : ℝ) (hC : ∀ x ∈ X, ∀ ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    ‖sourceAngularTransform ρ X M b r ω‖ ≤ C * (ρ X).toReal / M := by
  unfold sourceAngularTransform
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
  have hb := norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ X)
    (fun x hx => (angular_integrand_norm r ω x b).trans_le (hC x hx ω))
  calc
    _ ≤ M⁻¹ * (C * (ρ X).toReal) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM.le)
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularLabelEligibility
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def AngularLabelEligible (ρ : Measure Plane) (X : Set Plane)
    (b : Plane → UnitCircle → ℂ) (n j : ℕ) : Prop :=
  ∃ ω ∈ tsupport (circleAngularBin n j), ¬ ∀ᵐ x ∂ρ.restrict X, b x ω = 0
theorem ineligible_symbol_zero_ae {ρ : Measure Plane} {X : Set Plane}
    {b : Plane → UnitCircle → ℂ} {n j : ℕ}
    (h : ¬ AngularLabelEligible ρ X b n j) {ω : UnitCircle}
    (hω : ω ∈ tsupport (circleAngularBin n j)) :
    ∀ᵐ x ∂ρ.restrict X, b x ω = 0 := by
  by_contra hh
  exact h ⟨ω,hω,hh⟩
theorem ineligible_transform_zero {ρ : Measure Plane} {X : Set Plane}
    {b : Plane → UnitCircle → ℂ} {n j : ℕ}
    (h : ¬ AngularLabelEligible ρ X b n j) (M r : ℝ) (ω : UnitCircle) :
    (circleAngularBin n j ω : ℂ) * sourceAngularTransform ρ X M b r ω = 0 := by
  by_cases hω : circleAngularBin n j ω = 0
  · simp [hω]
  · have he := ineligible_symbol_zero_ae h (subset_closure hω)
    have hi : (∫ x in X, Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (ω : Plane) x : ℂ))*b x ω ∂ρ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [hx]
    simp only [sourceAngularTransform, hi, smul_zero, mul_zero]
theorem eligible_label_witness {ρ : Measure Plane} {X : Set Plane}
    (hX : MeasurableSet X) {b : Plane → UnitCircle → ℂ} {n j : ℕ}
    (h : AngularLabelEligible ρ X b n j) (G : Plane → UnitCircle → Prop)
    (hG : ∀ ω, ∀ᵐ x ∂ρ.restrict X, b x ω ≠ 0 → G x ω) :
    ∃ ω ∈ tsupport (circleAngularBin n j), ∃ x ∈ X, b x ω ≠ 0 ∧ G x ω := by
  classical
  obtain ⟨ω,hω,hnon⟩ := h
  refine ⟨ω,hω,?_⟩
  by_contra hh
  apply hnon
  filter_upwards [ae_restrict_mem hX, hG ω] with x hx hg
  by_contra hb
  exact hh ⟨x,hx,hb,hg hb⟩
theorem eligible_label_good_direction {ρ : Measure Plane} {X : Set Plane}
    (hX : MeasurableSet X) {b : Plane → UnitCircle → ℂ} {n j : ℕ}
    (h : AngularLabelEligible ρ X b n j) (G : Set UnitCircle)
    (hG : ∀ x ∈ X, ∀ ω, b x ω ≠ 0 → ω ∈ G) :
    ∃ ω ∈ tsupport (circleAngularBin n j), ω ∈ G := by
  obtain ⟨ω,hω,x,hx,hb,hgood⟩ := eligible_label_witness hX h (fun _ ω => ω ∈ G)
    (fun ω => by filter_upwards [ae_restrict_mem hX] with x hx; exact hG x hx ω)
  exact ⟨ω,hω,hgood⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceForm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate ENNReal
public noncomputable def sourcePlaneWave (r : ℝ) (ω : UnitCircle) (x : Plane) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ))
theorem sourcePlaneWave_norm (r : ℝ) (ω : UnitCircle) (x : Plane) :
    ‖sourcePlaneWave r ω x‖ = 1 := by
  simpa only [sourcePlaneWave, mul_one, norm_one] using angular_integrand_norm r ω x (fun _ _ => 1)
theorem sourcePlaneWave_sub (r : ℝ) (ω : UnitCircle) (x y : Plane) :
    sourcePlaneWave r ω x * conj (sourcePlaneWave r ω y) =
      sourcePlaneWave r ω (x-y) := by
  simp only [sourcePlaneWave, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
  congr 1
  ring
public noncomputable def sourceDistanceF (ψ : UnitCircle → ℂ)
    (U V : ℝ × UnitCircle → ℂ) (r : ℝ) : ℂ :=
  ∫ ω, ψ ω * U (r,ω) * conj (V (r,ω)) ∂sourceArcLength
public noncomputable def sourceDistanceHF (a v : ℝ) (Ψ : ℝ → ℝ)
    (ψ : UnitCircle → ℂ) (U V : ℝ × UnitCircle → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(2*(v-a))) *
    ∫⁻ r, ‖sourceDistanceF ψ U V r‖ₑ^2 ∂sourceAngularShellMeasure v Ψ
theorem measurable_sourceDistanceF (ψ : UnitCircle → ℂ)
    (U V : ℝ × UnitCircle → ℂ) (hψ : Measurable ψ)
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (sourceDistanceF ψ U V) := by
  exact (((hψ.comp measurable_snd).mul hU).mul
    (Complex.continuous_conj.measurable.comp hV)).stronglyMeasurable.integral_prod_right'.measurable
theorem sourceAngularTransform_product (ρ ν : Measure Plane) (X Y : Set Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ X M₁ b₁ r ω *
      conj (sourceAngularTransform ν Y M₂ b₂ r ω) =
    (M₁*M₂)⁻¹ • (∫ x in X, ∫ y in Y,
      sourcePlaneWave r ω (x-y) * (b₁ x ω * conj (b₂ y ω)) ∂ν ∂ρ) := by
  have he (x y : Plane) :
      sourcePlaneWave r ω (x-y) * (b₁ x ω * conj (b₂ y ω)) =
      (sourcePlaneWave r ω x * b₁ x ω) * conj (sourcePlaneWave r ω y * b₂ y ω) := by
    rw [← sourcePlaneWave_sub, map_mul]
    ring
  simp_rw [he, integral_const_mul, integral_mul_const, integral_conj]
  simp only [sourceAngularTransform, sourcePlaneWave, Complex.real_smul,
    map_mul, Complex.conj_ofReal, mul_inv_rev, Complex.ofReal_mul]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InactivePairMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem normalized_pair_integral_norm_le (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    {M₁ M₂ ε : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F : Plane → Plane → ℂ) (hb : ∀ x ∈ X, ∀ y ∈ Y, ‖F x y‖ ≤ ε) :
    ‖(M₁*M₂)⁻¹ • (∫ x in X, ∫ y in Y, F x y ∂ν ∂ρ)‖ ≤
      ε * ((ρ X).toReal/M₁) * ((ν Y).toReal/M₂) := by
  have hy (x : Plane) (hx : x ∈ X) : ‖∫ y in Y, F x y ∂ν‖ ≤ ε*(ν Y).toReal :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top ν Y) (hb x hx)
  have hx := norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ X) hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hM₁ hM₂))]
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (M₁*M₂)⁻¹)).trans_eq
  simp only [div_eq_mul_inv, mul_inv_rev, Measure.real]
  ac_rfl
theorem occupied_pair_error_sum_le (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ ε : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F : CellPath → CellPath → Plane → Plane → ℂ)
    (hb : ∀ A ∈ occupiedAnchorPaths P ρ n, ∀ B ∈ occupiedAnchorPaths Q ν m,
      ∀ x ∈ (P.descendant A).carrier, ∀ y ∈ (Q.descendant B).carrier, ‖F A B x y‖ ≤ ε) :
    ‖∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
      (M₁*M₂)⁻¹ • (∫ x in (P.descendant A).carrier, ∫ y in (Q.descendant B).carrier,
        F A B x y ∂ν ∂ρ)‖ ≤ ε*((ρ P.carrier).toReal/M₁)*((ν Q.carrier).toReal/M₂) := by
  calc
    _ ≤ ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
        ε*((ρ (P.descendant A).carrier).toReal/M₁)*((ν (Q.descendant B).carrier).toReal/M₂) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro A hA
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro B hB
      exact normalized_pair_integral_norm_le ρ ν _ _ hM₁ hM₂ _ (hb A hA B hB)
    _ = _ := by
      simp only [← Finset.mul_sum]
      rw [Q.normalized_mass_split hQ ν m M₂, ← Finset.sum_mul, ← Finset.mul_sum,
        P.normalized_mass_split hP ρ n M₁]
theorem complex_squared_norm_error (z e : ℂ) :
    |‖z+e‖^2-‖z‖^2| ≤ 2*‖z‖*‖e‖+‖e‖^2 := by
  have htri := norm_add_le z e
  have hrev := norm_add_le (z+e) (-e)
  simp only [add_neg_cancel_right, norm_neg] at hrev
  have hd := abs_norm_sub_norm_le (z+e) z
  simp only [add_sub_cancel_left] at hd
  have hid : ‖z+e‖^2-‖z‖^2 = (‖z+e‖-‖z‖)*(‖z+e‖+‖z‖) := by ring
  rw [hid, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ‖e‖*(2*‖z‖+‖e‖) := mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceFormFubini
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem finite_three_integral_swap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (f : α → β → γ → ℂ)
    (hf : Measurable (fun z : (α × β) × γ => f z.1.1 z.1.2 z.2))
    (C : ℝ) (hC : ∀ a b c, ‖f a b c‖ ≤ C) :
    (∫ a, ∫ b, ∫ c, f a b c ∂τ ∂ν ∂μ) =
      ∫ b, ∫ c, ∫ a, f a b c ∂μ ∂τ ∂ν := by
  have hi : Integrable (fun z : (α × β) × γ => f z.1.1 z.1.2 z.2)
      ((μ.prod ν).prod τ) :=
    (integrable_const C).mono hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun point =>
        (hC point.1.1 point.1.2 point.2).trans (le_abs_self C)))
  rw [integral_integral_swap hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with b
  apply integral_integral_swap
  apply (integrable_const C).mono
  · exact (hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
  · filter_upwards with z
    exact (hC z.1 b z.2).trans (le_abs_self C)
public noncomputable def sourceDistanceKernel (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) (x y : Plane) : ℂ :=
  ∫ ω, sourcePlaneWave r ω (x-y) * (ψ ω * b₁ x ω * conj (b₂ y ω)) ∂sourceArcLength
theorem measurable_distance_integrand (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) (r : ℝ) :
    Measurable (fun z : (UnitCircle × Plane) × Plane =>
      sourcePlaneWave r z.1.1 (z.1.2-z.2) *
        (ψ z.1.1 * b₁ z.1.2 z.1.1 * conj (b₂ z.2 z.1.1))) := by
  apply Measurable.mul
  · unfold sourcePlaneWave
    fun_prop
  · exact ((hψ.comp (measurable_fst.comp measurable_fst)).mul
      (h₁.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))).mul
      (Complex.continuous_conj.measurable.comp
        (h₂.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
theorem distance_integrand_norm_le (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) {P B₁ B₂ : ℝ}
    (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (_ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) (ω : UnitCircle) (x y : Plane) :
    ‖sourcePlaneWave r ω (x-y) * (ψ ω * b₁ x ω * conj (b₂ y ω))‖ ≤ P*B₁*B₂ := by
  simp only [norm_mul, sourcePlaneWave_norm, Complex.norm_conj, one_mul]
  exact mul_le_mul (mul_le_mul (hp ω) (hb₁ x ω) (norm_nonneg _) hP)
    (hb₂ y ω) (norm_nonneg _) (mul_nonneg hP hB₁)
theorem sourceDistanceF_endpoint_integral (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ (fun z => sourceAngularTransform ρ X M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ b₂ z.1 z.2) r =
      (M₁*M₂)⁻¹ • (∫ x in X, ∫ y in Y, sourceDistanceKernel ψ b₁ b₂ r x y ∂ν ∂ρ) := by
  unfold sourceDistanceF
  simp_rw [mul_assoc, sourceAngularTransform_product, mul_smul_comm,
    ← integral_const_mul]
  have he (ω : UnitCircle) (x y : Plane) :
      ψ ω * (sourcePlaneWave r ω (x-y) * (b₁ x ω * conj (b₂ y ω))) =
        sourcePlaneWave r ω (x-y) * (ψ ω * b₁ x ω * conj (b₂ y ω)) := by ring
  simp_rw [he]
  rw [integral_smul]
  congr 1
  exact finite_three_integral_swap sourceArcLength (ρ.restrict X) (ν.restrict Y) _
    (measurable_distance_integrand ψ b₁ b₂ hψ h₁ h₂ r) (P*B₁*B₂)
    (distance_integrand_norm_le ψ b₁ b₂ hP hB₁ hB₂ hp hb₁ hb₂ r)
theorem sourceDistanceF_norm_le (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (_ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ∈ X, ∀ ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ∈ Y, ∀ ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    ‖sourceDistanceF ψ (fun z => sourceAngularTransform ρ X M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ b₂ z.1 z.2) r‖ ≤
      (P*B₁*B₂*sourceArcLength.real univ) *
        ((ρ X).toReal/M₁) * ((ν Y).toReal/M₂) := by
  have hh := norm_integral_le_of_norm_le_const (μ := sourceArcLength)
    (f := fun ω => ψ ω * sourceAngularTransform ρ X M₁ b₁ r ω *
      conj (sourceAngularTransform ν Y M₂ b₂ r ω))
    (C := P*(B₁*(ρ X).toReal/M₁)*(B₂*(ν Y).toReal/M₂))
    (Filter.Eventually.of_forall (fun ω => by
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul
        (mul_le_mul (hp ω) (sourceAngularTransform_norm_le ρ X M₁ hM₁ b₁ B₁ hb₁ r ω)
          (norm_nonneg _) hP)
        (sourceAngularTransform_norm_le ν Y M₂ hM₂ b₂ B₂ hb₂ r ω)
        (norm_nonneg _) (by positivity)))
  apply hh.trans_eq
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphConeCutoff
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
public noncomputable def graphConeBump : ContDiffBump (0 : ℝ) :=
  ⟨1/10, 1/5, by norm_num, by norm_num⟩
public noncomputable def graphConeCutoff (θ : ℝ) : ℂ := (graphConeBump θ : ℝ)
theorem graphConeCutoff_contDiff : ContDiff ℝ ∞ graphConeCutoff :=
  Complex.ofRealCLM.contDiff.comp graphConeBump.contDiff
theorem graphConeCutoff_support : tsupport graphConeCutoff ⊆ Icc (-1/5 : ℝ) (1/5) := by
  have hb : tsupport (graphConeBump : ℝ → ℝ) = Icc (-1/5 : ℝ) (1/5) := by
    rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
    norm_num [graphConeBump]
  exact (tsupport_comp_subset (g := Complex.ofReal) rfl (graphConeBump : ℝ → ℝ)).trans hb.subset
theorem graphConeCutoff_one {θ : ℝ} (hθ : |θ| ≤ 1/10) : graphConeCutoff θ = 1 := by
  have hb : graphConeBump θ = 1 := graphConeBump.one_of_mem_closedBall
    (by simpa [graphConeBump, Real.dist_eq] using hθ)
  simp only [graphConeCutoff, hb, Complex.ofReal_one]
theorem graphConeCutoff_forward {φ : ℝ} (hφ : |φ| ≤ 1/20) :
    ∀ θ ∈ tsupport graphConeCutoff, 0 ≤ Real.cos (θ-φ) := by
  intro θ hθ
  have ht := graphConeCutoff_support hθ
  have hp := abs_le.mp hφ
  have hpi := Real.one_le_pi_div_two
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1,hp.2]) (by linarith [ht.2,hp.1])
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedConeKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate ContDiff
public noncomputable def sourceConeCircle (axis : ℝ) (dir : UnitCircle) : ℂ :=
  graphConeCutoff (sourceAngle (sourceCircleRotate (-axis) dir))
public noncomputable def rotatedBinSelection (n : ℕ) (S : Finset ℕ) (axis : ℝ)
    (dir : UnitCircle) : ℂ :=
  ((∑ j ∈ S, circleAngularBin n j (sourceCircleRotate (-axis) dir) : ℝ) : ℂ)
theorem measurable_sourceConeCircle (axis : ℝ) : Measurable (sourceConeCircle axis) :=
  graphConeCutoff_contDiff.continuous.measurable.comp
    (measurable_sourceAngle.comp (sourceCircleRotate_isometry (-axis)).continuous.measurable)
theorem measurable_rotatedBinSelection (n : ℕ) (S : Finset ℕ) (axis : ℝ) :
    Measurable (rotatedBinSelection n S axis) := by
  apply Complex.measurable_ofReal.comp
  exact (Finset.measurable_sum S (fun j _ =>
    (circleAngularBin_continuous n j).measurable.comp
      (sourceCircleRotate_isometry (-axis)).continuous.measurable))
theorem sourceConeCircle_norm_le (axis : ℝ) (dir : UnitCircle) :
    ‖sourceConeCircle axis dir‖ ≤ 1 := by
  simp only [sourceConeCircle, graphConeCutoff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg graphConeBump.nonneg]
  exact graphConeBump.le_one
theorem rotatedBinSelection_norm_le (n : ℕ) (S : Finset ℕ) (axis : ℝ) (dir : UnitCircle) :
    ‖rotatedBinSelection n S axis dir‖ ≤ 1 := by
  have hb := selectedAngularBins_bounds n S (sourceAngle (sourceCircleRotate (-axis) dir))
  simpa only [rotatedBinSelection, circleAngularBin, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb.1] using hb.2
theorem sourceAngle_comp_on_period {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    sourceAngle (sourceUnitDirection θ) = θ := by
  rw [sourceAngle_sourceUnitDirection]
  exact_mod_cast Complex.arg_cos_add_sin_mul_I hθ
theorem sourceConeCircle_rotate (axis θ : ℝ) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    sourceConeCircle axis (sourceCircleRotate axis (sourceUnitDirection θ)) = graphConeCutoff θ := by
  simp only [sourceConeCircle, sourceCircleRotate_add, add_neg_cancel, sourceCircleRotate_zero,
    sourceAngle_comp_on_period hθ]
theorem rotatedBinSelection_rotate (n : ℕ) (S : Finset ℕ) (axis θ : ℝ) :
    rotatedBinSelection n S axis (sourceCircleRotate axis (sourceUnitDirection θ)) =
      ((∑ j ∈ S, periodicAngularBin n j θ : ℝ) : ℂ) := by
  simp only [rotatedBinSelection, sourceCircleRotate_add, add_neg_cancel,
    sourceCircleRotate_zero, circleAngularBin_comp]
theorem sourcePlaneWave_rotated (r axis φ θ : ℝ) {Δ : Plane}
    (hΔ : Δ = ‖Δ‖ • sourceDirection (φ+axis)) :
    sourcePlaneWave r (sourceCircleRotate axis (sourceUnitDirection θ)) Δ =
      cosineOscillator (r*‖Δ‖) (θ-φ) := by
  rw [sourceCircleRotate_comp]
  unfold sourcePlaneWave cosineOscillator
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection (θ+axis)) Δ : ℂ)) = _
  conv_lhs => rw [hΔ, inner_smul_right, inner_sourceDirection]
  rw [show θ+axis-(φ+axis) = θ-φ by ring]
  push_cast
  congr 1
  ring
theorem sourceDistanceKernel_rotated_bins (axis r φ : ℝ) (δ : ℝ) (S : Finset ℕ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (x y : Plane)
    (hb₁ : Measurable (b₁ x)) (hb₂ : Measurable (b₂ y))
    (hΔ : x-y = ‖x-y‖ • sourceDirection (φ+axis)) :
    sourceDistanceKernel
      (fun dir => sourceConeCircle axis dir * rotatedBinSelection (angularBinCount δ) S axis dir)
      b₁ b₂ r x y =
    ∫ θ : ℝ, cosineOscillator (r*‖x-y‖) (θ-φ) *
      (graphConeCutoff θ * selectedBinAmplitude δ S
        (fun t => b₁ x (sourceUnitDirection (t+axis)) * conj (b₂ y (sourceUnitDirection (t+axis)))) θ) := by
  let F : UnitCircle → ℂ := fun dir => sourcePlaneWave r dir (x-y) *
    ((sourceConeCircle axis dir * rotatedBinSelection (angularBinCount δ) S axis dir) *
      b₁ x dir * conj (b₂ y dir))
  have hF : Measurable F := by
    apply Measurable.mul
    · unfold sourcePlaneWave
      (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)
    · exact (((measurable_sourceConeCircle axis).mul
        (measurable_rotatedBinSelection _ S axis)).mul hb₁).mul
        (Complex.continuous_conj.measurable.comp hb₂)
  change (∫ dir, F dir ∂sourceArcLength) = _
  rw [← sourceCircleRotate_integral axis hF]
  have hrot : AEStronglyMeasurable (fun dir => F (sourceCircleRotate axis dir)) sourceArcLength :=
    (hF.comp (sourceCircleRotate_isometry axis).continuous.measurable).aestronglyMeasurable
  rw [sourceArcLength_integral_period hrot]
  let G : ℝ → ℂ := fun θ => cosineOscillator (r*‖x-y‖) (θ-φ) *
    (graphConeCutoff θ * selectedBinAmplitude δ S
      (fun t => b₁ x (sourceUnitDirection (t+axis)) * conj (b₂ y (sourceUnitDirection (t+axis)))) θ)
  have hs : Function.support G ⊆ Ioc (-Real.pi) Real.pi := by
    intro θ hθ
    have hw : graphConeCutoff θ ≠ 0 := by
      intro hz
      exact hθ (by simp [G, hz])
    have ht := graphConeCutoff_support (subset_closure hw)
    have hp := Real.one_le_pi_div_two
    exact ⟨by linarith only [ht.1, hp], by linarith only [ht.2, hp]⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with θ hθ
  have ht : θ ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [uIoc_of_le (neg_le_self Real.pi_pos.le)] using hθ
  dsimp only [F, G]
  rw [sourcePlaneWave_rotated r axis φ θ hΔ, sourceConeCircle_rotate axis θ ht,
    rotatedBinSelection_rotate, sourceCircleRotate_comp]
  unfold selectedBinAmplitude
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SmoothRotatedCone
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem periodic_contDiff_of_principal {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi))
    (hf : ∀ θ ∈ Ioc (-Real.pi) Real.pi, ContDiffAt ℝ ∞ f θ) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  have hr : sourceAngle (sourceUnitDirection θ) ∈ Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hh := hf _ hr
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [sourceAngle_sourceUnitDirection, he] at hh
  let c : ℝ := 2*Real.pi*(⌊(Real.pi-θ)/(2*Real.pi)⌋ : ℤ)
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => t+c) θ := contDiffAt_id.add contDiffAt_const
  have hc : ContDiffAt ℝ ∞ f (θ+c) := by simpa only [c, add_comm] using hh
  have hcomp := hc.comp θ ht
  have heq : (fun t => f (t+c)) = f := by
    funext t
    simpa only [c, mul_comm] using hp.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋ t
  simpa only [Function.comp_def, heq] using hcomp
theorem sourceConeCircle_angular_contDiff :
    ContDiff ℝ ∞ (fun θ => sourceConeCircle 0 (sourceUnitDirection θ)) := by
  let f : ℝ → ℂ := fun θ => sourceConeCircle 0 (sourceUnitDirection θ)
  have hp : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle 0) (sourceUnitDirection_periodic θ)
  have hlocal {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) : f θ = graphConeCutoff θ := by
    simp only [f, sourceConeCircle, neg_zero, sourceCircleRotate_zero, sourceAngle_comp_on_period hθ]
  have hzero (θ : ℝ) (hc : Real.cos θ < 0) : f θ = 0 := by
    by_contra hn
    have hs : sourceAngle (sourceUnitDirection θ) ∈ Icc (-1/5 : ℝ) (1/5) := by
      apply graphConeCutoff_support
      apply subset_closure
      simpa only [Function.mem_support, f, sourceConeCircle, neg_zero, sourceCircleRotate_zero] using hn
    have hcos : 0 ≤ Real.cos (sourceAngle (sourceUnitDirection θ)) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by have := Real.one_le_pi_div_two; linarith [hs.1])
        (by have := Real.one_le_pi_div_two; linarith [hs.2])
    have he := periodic_sourceAngle (show Function.Periodic Real.cos (2*Real.pi) from Real.cos_periodic) θ
    rw [he] at hcos
    linarith
  apply periodic_contDiff_of_principal hp
  intro θ hθ
  by_cases hlt : θ < Real.pi
  · apply graphConeCutoff_contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hθ.1, hlt⟩] with t ht
    exact hlocal ⟨ht.1, ht.2.le⟩
  · have hθπ : θ = Real.pi := le_antisymm hθ.2 (le_of_not_gt hlt)
    rw [hθπ]
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have hn : {t : ℝ | Real.cos t < 0} ∈ 𝓝 Real.pi :=
      (isOpen_lt Real.continuous_cos continuous_const).mem_nhds (by simp)
    filter_upwards [hn] with t ht
    exact hzero t ht
theorem sourceConeCircle_rotated_contDiff (axis : ℝ) :
    ContDiff ℝ ∞ (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) := by
  have he : (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) =
      fun θ => sourceConeCircle 0 (sourceUnitDirection (θ-axis)) := by
    funext θ
    simp only [sourceConeCircle, sourceCircleRotate_comp, neg_zero,
      sub_eq_add_neg, add_zero]
  rw [he]
  exact sourceConeCircle_angular_contDiff.comp (contDiff_id.sub contDiff_const)
theorem sourceConeCircle_rotated_deriv (axis : ℝ) (j : ℕ) (θ : ℝ) :
    iteratedDeriv j (fun t => sourceConeCircle axis (sourceUnitDirection t)) θ =
      iteratedDeriv j (fun t => sourceConeCircle 0 (sourceUnitDirection t)) (θ-axis) := by
  have he : (fun t => sourceConeCircle axis (sourceUnitDirection t)) =
      fun t => sourceConeCircle 0 (sourceUnitDirection (t-axis)) := by
    funext t
    simp only [sourceConeCircle, sourceCircleRotate_comp, neg_zero,
      sub_eq_add_neg, add_zero]
  rw [he]
  exact congrFun (iteratedDeriv_comp_sub_const j
    (fun t => sourceConeCircle 0 (sourceUnitDirection t)) axis) θ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphCoordinateInverse
section
namespace OAI
namespace PlanarFalconer
theorem quarterTurn_smul (r : ℝ) (v : Plane) : quarterTurn (r • v) = r • quarterTurn v := by
  ext i
  fin_cases i <;> simp [quarterTurn]
theorem graph_quarterTurn_norm (v : Plane) : ‖quarterTurn v‖ = ‖v‖ := by
  simpa using norm_quarterTurn_add 0 v
theorem orthogonal_vector_quarterTurn (d w : Plane) (hw : w ≠ 0)
    (hd : planeDot d w = 0) :
    d = (planeDot d (quarterTurn w)/‖w‖^2) • quarterTurn w := by
  have hn : ‖w‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hs := EuclideanSpace.real_norm_sq_eq w
  simp only [Fin.sum_univ_two] at hs
  have hm0 : (d 0*w 0+d 1*w 1)*w 0 = 0 := by rw [← planeDot,hd,zero_mul]
  have hm1 : (d 0*w 0+d 1*w 1)*w 1 = 0 := by rw [← planeDot,hd,zero_mul]
  ext i
  fin_cases i <;> simp [quarterTurn, planeDot] <;> field_simp <;> rw [hs] <;> nlinarith
public noncomputable def graphChartZ (u v : Plane) : ℝ :=
  planeDot (u-v) (quarterTurn (u+v))/‖u+v‖^2
theorem graph_chart_difference (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : u-v = graphChartZ u v • quarterTurn (u+v) := by
  apply orthogonal_vector_quarterTurn _ _ hw
  have hs₁ := EuclideanSpace.real_norm_sq_eq u
  have hs₂ := EuclideanSpace.real_norm_sq_eq v
  rw [hu] at hs₁
  rw [hv] at hs₂
  simp only [Fin.sum_univ_two] at hs₁ hs₂
  simp [planeDot]
  nlinarith
theorem graph_chart_endpoints (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : u = graphB (graphChartZ u v) (u+v) ∧
      v = graphA (graphChartZ u v) (u+v) := by
  have hd := graph_chart_difference u v hu hv hw
  constructor
  · rw [graphB, ← hd, smul_add, smul_sub]
    module
  · rw [graphA, ← hd, smul_sub, smul_add, smul_sub]
    module
theorem graph_chart_radius_identity (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : ‖u+v‖*Real.sqrt (1+(graphChartZ u v)^2) = 2 := by
  have hpar : ‖u+v‖^2+‖u-v‖^2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hu, hv]
    ring
  have hd := congrArg (fun w : Plane => ‖w‖^2) (graph_chart_difference u v hu hv hw)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, graph_quarterTurn_norm] at hd
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+(graphChartZ u v)^2)
  have he : (‖u+v‖*Real.sqrt (1+(graphChartZ u v)^2))^2 = (2:ℝ)^2 := by
    rw [mul_pow,hs]
    nlinarith
  exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp he
theorem graph_chart_nondegenerate_bound (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hchart : 1/2 ≤ ‖u+v‖) :
    Real.sqrt (1+(graphChartZ u v)^2) ≤ 4 ∧ |graphChartZ u v| ≤ 4 := by
  have hw : u+v ≠ 0 := norm_pos_iff.mp (by linarith)
  have he := graph_chart_radius_identity u v hu hv hw
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+(graphChartZ u v)^2)
  have hspos := Real.sqrt_nonneg (1+(graphChartZ u v)^2)
  have hb : Real.sqrt (1+(graphChartZ u v)^2) ≤ 4 := by nlinarith
  exact ⟨hb, by nlinarith [sq_abs (graphChartZ u v),abs_nonneg (graphChartZ u v)]⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphSignChart
section
namespace OAI
namespace PlanarFalconer
open Set
theorem circle_sign_norm (s : ℝ) (hs : s = 1 ∨ s = -1) (ω : UnitCircle) :
    ‖s • (ω:Plane)‖ = 1 := by
  rcases hs with rfl | rfl <;> simp [ω.property]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphSignPartition
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def graphSignPlus (p : Plane × Plane) : ℝ :=
  Real.smoothTransition ((‖p.1+p.2‖^2-1)/2)
public noncomputable def graphSignMinus (p : Plane × Plane) : ℝ := 1-graphSignPlus p
theorem graphSignPlus_contDiff : ContDiff ℝ ∞ graphSignPlus := by
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_fst.add contDiff_snd).norm_sq ℝ).sub contDiff_const |>.div_const 2)
theorem graphSignMinus_contDiff : ContDiff ℝ ∞ graphSignMinus :=
  contDiff_const.sub graphSignPlus_contDiff
theorem graphSignPartition_bounds (p : Plane × Plane) :
    0 ≤ graphSignPlus p ∧ graphSignPlus p ≤ 1 ∧
    0 ≤ graphSignMinus p ∧ graphSignMinus p ≤ 1 ∧
    graphSignPlus p+graphSignMinus p = 1 := by
  have h₀ := Real.smoothTransition.nonneg ((‖p.1+p.2‖^2-1)/2)
  have h₁ := Real.smoothTransition.le_one ((‖p.1+p.2‖^2-1)/2)
  dsimp [graphSignPlus, graphSignMinus]
  exact ⟨h₀, h₁, sub_nonneg.mpr h₁, sub_le_self _ h₀, by ring⟩
public noncomputable def circleGraphSignPlus (p : UnitCircle × UnitCircle) : ℝ :=
  graphSignPlus (p.1, p.2)
public noncomputable def circleGraphSignMinus (p : UnitCircle × UnitCircle) : ℝ :=
  graphSignMinus (p.1, p.2)
theorem circleGraphSignPlus_tsupport :
    tsupport circleGraphSignPlus ⊆ {p | 1 ≤ ‖(p.1:Plane)+(p.2:Plane)‖} := by
  apply closure_minimal
  · intro p hp
    have h : 0 < (‖(p.1:Plane)+(p.2:Plane)‖^2-1)/2 :=
      not_le.mp (fun hn => hp (Real.smoothTransition.zero_of_nonpos hn))
    change 1 ≤ ‖(p.1:Plane)+(p.2:Plane)‖
    nlinarith [norm_nonneg ((p.1:Plane)+(p.2:Plane))]
  · exact isClosed_le continuous_const (by fun_prop)
theorem circleGraphSignMinus_tsupport :
    tsupport circleGraphSignMinus ⊆ {p | 1 ≤ ‖(p.1:Plane)-(p.2:Plane)‖} := by
  apply closure_minimal
  · intro p hp
    have h : (‖(p.1:Plane)+(p.2:Plane)‖^2-1)/2 < 1 := by
      apply not_le.mp
      intro hn
      apply hp
      change 1-Real.smoothTransition _ = 0
      rw [Real.smoothTransition.one_of_one_le hn, sub_self]
    have he : ‖(p.1:Plane)+(p.2:Plane)‖^2+‖(p.1:Plane)-(p.2:Plane)‖^2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, p.1.property, p.2.property]
      ring
    change 1 ≤ ‖(p.1:Plane)-(p.2:Plane)‖
    nlinarith [norm_nonneg ((p.1:Plane)-(p.2:Plane))]
  · exact isClosed_le continuous_const (by fun_prop)
theorem circleGraphSignPartition (p : UnitCircle × UnitCircle) :
    0 ≤ circleGraphSignPlus p ∧ 0 ≤ circleGraphSignMinus p ∧
      circleGraphSignPlus p+circleGraphSignMinus p = 1 :=
  ⟨(graphSignPartition_bounds (p.1,p.2)).1,
    (graphSignPartition_bounds (p.1,p.2)).2.2.1,
    (graphSignPartition_bounds (p.1,p.2)).2.2.2.2⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphEndpointContinuity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem continuous_circle_of_direction {E : Type*} [TopologicalSpace E]
    (f : UnitCircle → E) (hf : Continuous (fun θ => f (sourceUnitDirection θ))) :
    Continuous f := by
  let A := Icc (-Real.pi) Real.pi
  let : CompactSpace A := isCompact_iff_compactSpace.mp (show IsCompact A from isCompact_Icc)
  let q : A → UnitCircle := fun θ => sourceUnitDirection θ
  have hq : Continuous q := continuous_sourceUnitDirection.comp continuous_subtype_val
  have hs : Function.Surjective q := by
    intro ω
    exact ⟨⟨sourceAngle ω, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
      sourceUnitDirection_sourceAngle ω⟩
  exact (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.mpr
    (hf.comp continuous_subtype_val)
theorem inheritedCircleSymbol_continuous {ι : Type*} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Plane → ℂ) (x : Plane) :
    Continuous (inheritedCircleSymbol S b k Q ρ m N lam sig J i h x) :=
  continuous_circle_of_direction _
    (inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x).continuous
theorem sourceConeCircle_continuous (axis : ℝ) : Continuous (sourceConeCircle axis) :=
  continuous_circle_of_direction _ (sourceConeCircle_rotated_contDiff axis).continuous
theorem circleGraphSignPlus_continuous : Continuous circleGraphSignPlus := by
  exact graphSignPlus_contDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
theorem circleGraphSignMinus_continuous : Continuous circleGraphSignMinus := by
  exact graphSignMinus_contDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
theorem sourcePlaneWave_continuous (x : Plane) :
    Continuous (fun p : ℝ × UnitCircle => sourcePlaneWave p.1 p.2 x) := by
  unfold sourcePlaneWave
  (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; have := @OAI.PlanarFalconer.measurable_sourceAngle; fun_prop)
public noncomputable def graphBinWeight (n j k : ℕ) (p : UnitCircle × UnitCircle) : ℝ :=
  circleAngularBin n j p.1 * circleAngularBin n k p.2
public noncomputable def graphDistanceWeight (axis : ℝ) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ℂ :=
  (graphBinWeight n j k p : ℂ) * sourceConeCircle axis p.1 * conj (sourceConeCircle axis p.2)
public noncomputable def graphProductWeight (plus : Bool) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ℂ :=
  ((graphBinWeight n j k p *
    (if plus then circleGraphSignPlus p else circleGraphSignMinus p)) : ℝ)
theorem graphBinWeight_continuous (n j k : ℕ) : Continuous (graphBinWeight n j k) :=
  ((circleAngularBin_continuous n j).comp continuous_fst).mul
    ((circleAngularBin_continuous n k).comp continuous_snd)
theorem graphDistanceWeight_continuous (axis : ℝ) (n j k : ℕ) :
    Continuous (graphDistanceWeight axis n j k) := by
  exact ((Complex.continuous_ofReal.comp (graphBinWeight_continuous n j k)).mul
    ((sourceConeCircle_continuous axis).comp continuous_fst)).mul
      (Complex.continuous_conj.comp ((sourceConeCircle_continuous axis).comp continuous_snd))
theorem graphProductWeight_continuous (plus : Bool) (n j k : ℕ) :
    Continuous (graphProductWeight plus n j k) := by
  cases plus <;> exact Complex.continuous_ofReal.comp
    ((graphBinWeight_continuous n j k).mul (by first
      | exact circleGraphSignMinus_continuous
      | exact circleGraphSignPlus_continuous))
theorem graphProductWeight_partition (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    graphProductWeight true n j k p + graphProductWeight false n j k p =
      (graphBinWeight n j k p : ℂ) := by
  simp only [graphProductWeight, Bool.false_eq_true, ↓reduceIte, ← Complex.ofReal_add]
  rw [← mul_add, (circleGraphSignPartition p).2.2, mul_one]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GraphTorusAngles
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem continuous_interval_integral_swap {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, f x y) =
      ∫ y in c..d, ∫ x in a..b, f x y := by
  have hi : IntegrableOn (Function.uncurry f) ((Icc a b) ×ˢ (Icc c d)) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi' : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    using integral_integral_swap hi'
theorem periodic_half_difference_integral {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    (∫ u in (-Real.pi)..Real.pi, f u) =
      (2 : ℝ) • ∫ α in (-Real.pi/2)..(Real.pi/2), f (θ-2*α) := by
  rw [intervalIntegral.smul_integral_comp_sub_mul]
  have h := hp.intervalIntegral_add_eq (-Real.pi) (θ-Real.pi)
  convert h using 1 <;> congr 1 <;> ring
theorem periodic_mean_angle_integral {F : ℝ → ℝ → ℂ}
    (hp : ∀ u v, F (u+2*Real.pi) (v+2*Real.pi) = F u v) (α : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, F θ (θ-2*α)) =
      ∫ φ in (-Real.pi)..Real.pi, F (φ+α) (φ-α) := by
  let g : ℝ → ℂ := fun θ => F θ (θ-2*α)
  have hg : Function.Periodic g (2*Real.pi) := by
    intro θ
    dsimp [g]
    rw [show θ+2*Real.pi-2*α = (θ-2*α)+2*Real.pi by ring]
    exact hp θ (θ-2*α)
  have he : (fun φ => F (φ+α) (φ-α)) = fun φ => g (φ+α) := by
    funext φ
    dsimp [g]
    congr 1
    ring
  rw [he, intervalIntegral.integral_comp_add_right]
  have h := hg.intervalIntegral_add_eq (-Real.pi) (-Real.pi+α)
  convert h using 1 <;> congr 1 <;> ring
theorem graph_torus_mean_half_difference {F : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F))
    (h₁ : ∀ v, Function.Periodic (fun u => F u v) (2*Real.pi))
    (h₂ : ∀ u, Function.Periodic (F u) (2*Real.pi)) :
    (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, F θ₁ θ₂) =
      (2 : ℝ) • ∫ α in (-Real.pi/2)..(Real.pi/2),
        ∫ φ in (-Real.pi)..Real.pi, F (φ+α) (φ-α) := by
  have he : (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, F θ₁ θ₂) =
      fun θ₁ => (2 : ℝ) • ∫ α in (-Real.pi/2)..(Real.pi/2), F θ₁ (θ₁-2*α) := by
    funext θ₁
    exact periodic_half_difference_integral (h₂ θ₁) θ₁
  rw [he]
  rw [intervalIntegral.integral_smul]
  have hc : Continuous (fun p : ℝ × ℝ => F p.1 (p.1-2*p.2)) :=
    hF.comp (continuous_fst.prodMk (continuous_fst.sub (continuous_const.mul continuous_snd)))
  rw [continuous_interval_integral_swap (f := fun θ α => F θ (θ-2*α)) hc (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  congr 1
  apply intervalIntegral.integral_congr
  intro α hα
  exact periodic_mean_angle_integral (fun u v => (h₁ (v+2*Real.pi) u).trans (h₂ u v)) α
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GraphAngularCoordinates
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
theorem sourceDirection_add_arctan (φ z : ℝ) :
    sourceDirection (φ+Real.arctan z) =
      (Real.sqrt (1+z^2))⁻¹ • (sourceDirection φ+z • quarterTurn (sourceDirection φ)) := by
  ext i
  fin_cases i <;>
    simp [sourceDirection, quarterTurn, Complex.orthonormalBasisOneI_repr_apply,
      Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
theorem sourceDirection_sub_arctan (φ z : ℝ) :
    sourceDirection (φ-Real.arctan z) =
      (Real.sqrt (1+z^2))⁻¹ • (sourceDirection φ-z • quarterTurn (sourceDirection φ)) := by
  simpa only [Real.arctan_neg, neg_sq, neg_smul, sub_eq_add_neg] using
    sourceDirection_add_arctan φ (-z)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphLiftJacobian
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
public abbrev GraphLiftSpace := Fin 3 → ℝ
public noncomputable def graphLiftMap (p : GraphLiftSpace) : GraphLiftSpace :=
  ![p 0*Real.sqrt (1+(p 2)^2)/2, p 1+Real.arctan (p 2), p 1-Real.arctan (p 2)]
public noncomputable def graphLiftMatrix (p : GraphLiftSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt (1+(p 2)^2)/2, 0, p 0*p 2/(2*Real.sqrt (1+(p 2)^2));
     0, 1, 1/(1+(p 2)^2);
     0, 1, -(1/(1+(p 2)^2))]
public noncomputable def graphLiftDerivative (p : GraphLiftSpace) : GraphLiftSpace →L[ℝ] GraphLiftSpace :=
  (Matrix.toLin' (graphLiftMatrix p)).toContinuousLinearMap
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphLiftInverse
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
public noncomputable def graphLiftInverse (q : GraphLiftSpace) : GraphLiftSpace :=
  ![2*q 0*Real.cos ((q 1-q 2)/2), (q 1+q 2)/2, Real.tan ((q 1-q 2)/2)]
public def graphLiftStrip : Set GraphLiftSpace := {q | |q 1-q 2| < Real.pi}
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphPolarJacobian
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def graphPolarMap (p : GraphLiftSpace) : GraphLiftSpace :=
  ![p 0*Real.cos (p 1), p 0*Real.sin (p 1), p 2]
public noncomputable def graphPolarInverse (x : GraphLiftSpace) : GraphLiftSpace :=
  ![(polarCoord (x 0,x 1)).1, (polarCoord (x 0,x 1)).2, x 2]
public def graphPolarDomain : Set GraphLiftSpace :=
  {p | 0 < p 0 ∧ p 1 ∈ Ioo (-Real.pi) Real.pi}
public noncomputable def graphPolarMatrix (p : GraphLiftSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (p 1), -p 0*Real.sin (p 1), 0;
     Real.sin (p 1), p 0*Real.cos (p 1), 0;
     0, 0, 1]
public noncomputable def graphPolarDerivative (p : GraphLiftSpace) : GraphLiftSpace →L[ℝ] GraphLiftSpace :=
  (Matrix.toLin' (graphPolarMatrix p)).toContinuousLinearMap
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphCartesianSubstitution
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def graphCartesianFrequency (x : GraphLiftSpace) : Plane := WithLp.toLp 2 ![x 0,x 1]
public noncomputable def graphJacobianWeight (x : GraphLiftSpace) : ℝ :=
  (‖graphCartesianFrequency x‖*Real.sqrt (1+(x 2)^2))⁻¹
theorem graphCartesianFrequency_polar (p : GraphLiftSpace) :
    graphCartesianFrequency (graphPolarMap p) = p 0 • sourceDirection (p 1) := by
  ext i
  fin_cases i <;> simp [graphCartesianFrequency, graphPolarMap, sourceDirection,
    Complex.orthonormalBasisOneI_repr_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
theorem graphLiftMap_endpoint_frequencies (p : GraphLiftSpace) :
    (graphLiftMap p) 0 • sourceDirection ((graphLiftMap p) 1) =
      graphB (p 2) (graphCartesianFrequency (graphPolarMap p)) ∧
    (graphLiftMap p) 0 • sourceDirection ((graphLiftMap p) 2) =
      graphA (p 2) (graphCartesianFrequency (graphPolarMap p)) := by
  have hs : Real.sqrt (1+(p 2)^2) ≠ 0 := by positivity
  have hscale : p 0*Real.sqrt (1+(p 2)^2)/2*(Real.sqrt (1+(p 2)^2))⁻¹ = (1/2:ℝ)*p 0 := by
    field_simp
  rw [graphCartesianFrequency_polar]
  constructor
  · change (p 0*Real.sqrt (1+(p 2)^2)/2) • sourceDirection (p 1+Real.arctan (p 2)) = _
    rw [sourceDirection_add_arctan, smul_smul]
    rw [hscale,graphB,quarterTurn_smul,smul_comm (p 2),← smul_add,smul_smul]
  · change (p 0*Real.sqrt (1+(p 2)^2)/2) • sourceDirection (p 1-Real.arctan (p 2)) = _
    rw [sourceDirection_sub_arctan, smul_smul]
    rw [hscale,graphA,quarterTurn_smul,smul_comm (p 2),← smul_sub,smul_smul]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphChartIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphProductMeasure
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphCartesianEquiv : GraphLiftSpace ≃ᵐ Plane × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    ((MeasurableEquiv.prodComm : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ).trans
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphPolarAnnulus
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def graphPolarRectangle (a b : ℝ) : Set (ℝ × ℝ) :=
  (Ioo a b) ×ˢ (Ioo (-Real.pi) Real.pi)
theorem graphPolarRectangle_subset {a b : ℝ} (ha : 0 < a) :
    graphPolarRectangle a b ⊆ polarCoord.target := by
  intro p hp
  exact ⟨ha.trans hp.1.1, hp.2⟩
theorem graph_polar_rectangle_integral (f : ℝ × ℝ → ℂ)
    (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in polarCoord.symm '' graphPolarRectangle a b,
      (polarCoord x).1⁻¹ • f (polarCoord x)) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ ρ in a..b, f (ρ,φ) := by
  have hS : MeasurableSet (graphPolarRectangle a b) := measurableSet_Ioo.prod measurableSet_Ioo
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p (_ : p ∈ graphPolarRectangle a b) => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono (graphPolarRectangle_subset ha))
    (fun x => (polarCoord x).1⁻¹ • f (polarCoord x))
  have hcancel : (∫ p in graphPolarRectangle a b,
      |(fderivPolarCoordSymm p).det| • ((polarCoord (polarCoord.symm p)).1⁻¹ •
        f (polarCoord (polarCoord.symm p)))) = ∫ p in graphPolarRectangle a b, f p := by
    apply setIntegral_congr_fun hS
    intro p hp
    have hr := (graphPolarRectangle_subset ha hp).1
    dsimp only
    rw [polarCoord.right_inv (graphPolarRectangle_subset ha hp), det_fderivPolarCoordSymm,
      abs_of_pos hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [he, hcancel]
  have hi : Integrable f ((volume.restrict (Ioo a b)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hi' := integral_prod_symm f hi
  rw [Measure.prod_restrict] at hi'
  simpa only [graphPolarRectangle, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo, ← Measure.volume_eq_prod] using hi'
public noncomputable def graphPlaneEquiv : (ℝ × ℝ) ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
theorem graphPlaneEquiv_volume_preserving : MeasurePreserving graphPlaneEquiv :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
theorem graphPlaneEquiv_norm (x : ℝ × ℝ) :
    ‖graphPlaneEquiv x‖ = (polarCoord x).1 := by
  change ‖(WithLp.toLp 2 ![x.1,x.2] : Plane)‖ = Real.sqrt (x.1^2+x.2^2)
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
theorem graph_plane_rectangle_integral (f : ℝ × ℝ → ℂ)
    (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ η in graphPlaneEquiv '' (polarCoord.symm '' graphPolarRectangle a b),
      ‖η‖⁻¹ • f (polarCoord (graphPlaneEquiv.symm η))) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ ρ in a..b, f (ρ,φ) := by
  rw [graphPlaneEquiv_volume_preserving.setIntegral_image_emb graphPlaneEquiv.measurableEmbedding]
  simp only [MeasurableEquiv.symm_apply_apply, graphPlaneEquiv_norm]
  exact graph_polar_rectangle_integral f hf ha hab
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphTorusArcLength
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceArcLength_pair_integral_period {F : UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (Function.uncurry F)) :
    (∫ u, ∫ v, F u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        F (sourceUnitDirection θ₁) (sourceUnitDirection θ₂) := by
  rw [sourceArcLength_integral_period hF.stronglyMeasurable.integral_prod_right.aestronglyMeasurable]
  apply intervalIntegral.integral_congr
  intro θ _
  exact sourceArcLength_integral_period
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
theorem arctan_interval_integral (g : ℝ → ℂ) :
    (∫ α in (-Real.pi/2)..(Real.pi/2), g α) =
      ∫ z : ℝ, (1+z^2)⁻¹ • g (Real.arctan z) := by
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun z (_ : z ∈ (univ : Set ℝ)) => (Real.hasDerivAt_arctan' z).hasDerivWithinAt)
    Real.arctan_injective.injOn g
  have habs (z : ℝ) : |(1+z^2)⁻¹| = (1+z^2)⁻¹ := abs_of_nonneg (by positivity)
  simp only [image_univ, Real.range_arctan, Measure.restrict_univ, habs] at he
  rw [intervalIntegral.integral_of_le
    (by simpa only [neg_div] using neg_le_self (half_pos Real.pi_pos).le),
    integral_Ioc_eq_integral_Ioo]
  simpa only [neg_div] using he
theorem sourceArcLength_pair_graph_angles {F : UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (Function.uncurry F))
    (hc : Continuous (fun p : ℝ × ℝ =>
      F (sourceUnitDirection p.1) (sourceUnitDirection p.2))) :
    (∫ u, ∫ v, F u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, (2/(1+z^2)) • ∫ φ in (-Real.pi)..Real.pi,
        F (sourceUnitDirection (φ+Real.arctan z))
          (sourceUnitDirection (φ-Real.arctan z)) := by
  rw [sourceArcLength_pair_integral_period hF,
    graph_torus_mean_half_difference (F := fun u v => F (sourceUnitDirection u)
      (sourceUnitDirection v)) hc
      (fun v u => congrArg (fun w => F w (sourceUnitDirection v)) (sourceUnitDirection_periodic u))
      (fun u v => congrArg (F (sourceUnitDirection u)) (sourceUnitDirection_periodic v)),
    arctan_interval_integral, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_smul, div_eq_mul_inv]
theorem sourceArcLength_pair_rotate_right (axis : ℝ)
    {F : UnitCircle → UnitCircle → ℂ} (hF : Measurable (Function.uncurry F)) :
    (∫ u, ∫ v, F u (sourceCircleRotate axis v) ∂sourceArcLength ∂sourceArcLength) =
      ∫ u, ∫ v, F u v ∂sourceArcLength ∂sourceArcLength := by
  apply integral_congr_ae
  filter_upwards with u
  exact sourceCircleRotate_integral axis (hF.comp (measurable_const.prodMk measurable_id))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.GraphRadialNormalization
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_radial_interval_normalization (f : ℝ → ℂ) {R : ℝ}
    (hR : 0 < R) (a b : ℝ) :
    R⁻¹ • (∫ r in (R*a)..(R*b), f r) = ∫ t in a..b, f (R*t) := by
  rw [intervalIntegral.integral_comp_mul_left f hR.ne']
theorem graph_radial_angular_density_interval (f : ℝ → ℂ) (z a b : ℝ) :
    (2/(1+z^2)) • (∫ t in a..b, f t) =
      (Real.sqrt (1+z^2))⁻¹ •
        ∫ ρ in (2*a/Real.sqrt (1+z^2))..(2*b/Real.sqrt (1+z^2)),
          f (ρ*Real.sqrt (1+z^2)/2) := by
  have hs : 0 < Real.sqrt (1+z^2) := Real.sqrt_pos.2 (by positivity)
  have he : (fun ρ => f (ρ*Real.sqrt (1+z^2)/2)) =
      fun ρ => f (ρ*(Real.sqrt (1+z^2)/2)) := by
    funext ρ
    congr 1
    ring
  have ha : (2*a/Real.sqrt (1+z^2))*(Real.sqrt (1+z^2)/2) = a := by field_simp
  have hb : (2*b/Real.sqrt (1+z^2))*(Real.sqrt (1+z^2)/2) = b := by field_simp
  rw [he, intervalIntegral.integral_comp_mul_right f (half_pos hs).ne', ha, hb, smul_smul]
  congr 1
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1+z^2)
  field_simp
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.GraphTorusRadial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem continuous_radial_interval_integral
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) (s := Icc a b) hf isCompact_Icc
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using h
theorem circle_pair_radial_interval_swap {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ u, ∫ v, (∫ t in a..b, F t u v) ∂sourceArcLength ∂sourceArcLength := by
  let μ := sourceArcLength.prod sourceArcLength
  have hi : Integrable (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioc a b)).prod μ) := by
    have hc : IntegrableOn (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2)
        ((Icc a b) ×ˢ univ) (volume.prod μ) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    rw [show (volume.restrict (Ioc a b)).prod μ =
      (volume.prod μ).restrict ((Ioc a b) ×ˢ univ) by
        simpa only [Measure.restrict_univ] using Measure.prod_restrict (μ := volume) (ν := μ) (Ioc a b) univ]
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))
  have hs (t : ℝ) : Integrable (fun p : UnitCircle × UnitCircle => F t p.1 p.2) μ := by
    have hc : Continuous (fun p : UnitCircle × UnitCircle => F t p.1 p.2) :=
      hF.comp (continuous_const.prodMk continuous_id)
    simpa only [integrableOn_univ] using
      (hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ)
  simp only [intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ t in Ioc a b, ∫ p, F t p.1 p.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      exact (integral_prod _ (hs t)).symm
    _ = ∫ p, (∫ t in Ioc a b, F t p.1 p.2) ∂μ := integral_integral_swap hi
    _ = _ := integral_prod _ hi.integral_prod_right
theorem sourceArcLength_pair_graph_radial_interval
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, (Real.sqrt (1+z^2))⁻¹ • ∫ φ in (-Real.pi)..Real.pi,
        ∫ ρ in (2*a/Real.sqrt (1+z^2))..(2*b/Real.sqrt (1+z^2)),
          F (ρ*Real.sqrt (1+z^2)/2)
            (sourceUnitDirection (φ+Real.arctan z))
            (sourceUnitDirection (φ-Real.arctan z)) := by
  let G : UnitCircle → UnitCircle → ℂ := fun u v => ∫ t in a..b, F t u v
  have hc : Continuous (Function.uncurry G) :=
    continuous_radial_interval_integral (f := fun (p : UnitCircle × UnitCircle) t => F t p.1 p.2)
      (hF.comp continuous_swap) hab
  rw [circle_pair_radial_interval_swap hF hab]
  change (∫ u, ∫ v, G u v ∂sourceArcLength ∂sourceArcLength) = _
  rw [sourceArcLength_pair_graph_angles hc.measurable
    (hc.comp (continuous_sourceUnitDirection.prodMap continuous_sourceUnitDirection))]
  apply integral_congr_ae
  filter_upwards with z
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro φ hφ
  exact graph_radial_angular_density_interval
    (fun t => F t (sourceUnitDirection (φ+Real.arctan z))
      (sourceUnitDirection (φ-Real.arctan z))) z a b
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphGlobalChart
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphPlaneAngle (η : Plane) : ℝ :=
  (polarCoord (graphPlaneEquiv.symm η)).2
public def graphGlobalSlice (a b z : ℝ) : Set Plane :=
  graphPlaneEquiv '' (polarCoord.symm ''
    graphPolarRectangle (2*a/Real.sqrt (1+z^2)) (2*b/Real.sqrt (1+z^2)))
theorem graphPlaneEquiv_symm_radius (η : Plane) :
    (polarCoord (graphPlaneEquiv.symm η)).1 = ‖η‖ := by
  rw [← graphPlaneEquiv_norm, MeasurableEquiv.apply_symm_apply]
theorem sourceArcLength_pair_graph_plane_interval
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (‖η‖*Real.sqrt (1+z^2)/2)
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) := by
  rw [sourceArcLength_pair_graph_radial_interval hF hab]
  apply integral_congr_ae
  filter_upwards with z
  have hs : 0 < Real.sqrt (1+z^2) := by positivity
  let f : ℝ × ℝ → ℂ := fun p => F (p.1*Real.sqrt (1+z^2)/2)
    (sourceUnitDirection (p.2+Real.arctan z))
    (sourceUnitDirection (p.2-Real.arctan z))
  have hf : Continuous f := hF.comp
    (((continuous_fst.mul continuous_const).div_const 2).prodMk
      ((continuous_sourceUnitDirection.comp (continuous_snd.add continuous_const)).prodMk
        (continuous_sourceUnitDirection.comp (continuous_snd.sub continuous_const))))
  have he := graph_plane_rectangle_integral f hf
    (by positivity : 0 < 2*a/Real.sqrt (1+z^2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) hs.le)
  rw [← he, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with η
  dsimp only [f, graphPlaneAngle]
  rw [graphPlaneEquiv_symm_radius, smul_smul, mul_inv_rev]
theorem sourceArcLength_pair_graph_plane_rotated
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (axis : ℝ) :
    (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (‖η‖*Real.sqrt (1+z^2)/2)
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis)) := by
  let G : ℝ → UnitCircle → UnitCircle → ℂ := fun t u v => F t u (sourceCircleRotate axis v)
  have hg : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => G p.1 p.2.1 p.2.2) :=
    hF.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((sourceCircleRotate_isometry axis).continuous.comp (continuous_snd.comp continuous_snd))))
  have he : (∫ t in a..b, ∫ u, ∫ v, F t u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ t in a..b, ∫ u, ∫ v, G t u v ∂sourceArcLength ∂sourceArcLength := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact (sourceArcLength_pair_rotate_right (F := F t) axis
      (hF.comp (continuous_const.prodMk continuous_id)).measurable).symm
  rw [he, sourceArcLength_pair_graph_plane_interval hg ha hab]
  simp only [G, sourceCircleRotate_comp]
theorem sourceArcLength_pair_graph_plane_normalized
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r in (R*a)..(R*b), ∫ u, ∫ v, F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (R*(‖η‖*Real.sqrt (1+z^2)/2))
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis)) := by
  rw [graph_radial_interval_normalization _ hR]
  exact sourceArcLength_pair_graph_plane_rotated
    (F := fun t u v => F (R*t) u v)
    (hF.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)) ha hab axis
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphGlobalBump
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceArcLength_pair_graph_plane_supported
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R)
    (hsupp : ∀ r u v, F r u v ≠ 0 → r/R ∈ Icc a b) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice a b z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          F (R*(‖η‖*Real.sqrt (1+z^2)/2))
            (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
            (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis)) := by
  have hz : ∀ r, r ∉ Icc (R*a) (R*b) →
      (∫ u, ∫ v, F r u v ∂sourceArcLength ∂sourceArcLength) = 0 := by
    intro r hr
    have he : ∀ u v, F r u v = 0 := by
      intro u v
      by_contra hn
      have hh := hsupp r u v hn
      apply hr
      exact ⟨by nlinarith [(le_div_iff₀ hR).mp hh.1],
        by nlinarith [(div_le_iff₀ hR).mp hh.2]⟩
    simp only [he, integral_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hR.le)]
  exact sourceArcLength_pair_graph_plane_normalized hF ha hab hR axis
theorem sourceArcLength_pair_graph_plane_bump
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {R : ℝ} (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalSlice (1/4) 4 z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          (Ψ (‖η‖*Real.sqrt (1+z^2)/2) •
            F (R*(‖η‖*Real.sqrt (1+z^2)/2))
              (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
              (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis))) := by
  have hc : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) =>
      Ψ (p.1/R) • F p.1 p.2.1 p.2.2) :=
    (hΨ.comp (continuous_fst.div_const R)).smul hF
  have hb : ∀ r u v, Ψ (r/R) • F r u v ≠ 0 → r/R ∈ Icc (1/4:ℝ) 4 := by
    intro r u v h
    have hn : Ψ (r/R) ≠ 0 := by intro he; exact h (by rw [he, zero_smul])
    exact Ioo_subset_Icc_self (hsupp (r/R) hn)
  have he := sourceArcLength_pair_graph_plane_supported hc
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) ≤ 4) hR hb axis
  simpa only [mul_div_cancel_left₀ _ hR.ne'] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphGlobalDomain
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def graphPlaneSlit : Set Plane := graphPlaneEquiv.symm ⁻¹' polarCoord.source
public def graphGlobalAnnulus (a b z : ℝ) : Set Plane :=
  {η | ‖η‖*Real.sqrt (1+z^2)/2 ∈ Ioo a b}
theorem graphGlobalSlice_eq {a b : ℝ} (ha : 0 < a) (z : ℝ) :
    graphGlobalSlice a b z = graphPlaneSlit ∩ graphGlobalAnnulus a b z := by
  ext η
  have hs : 0 < Real.sqrt (1+z^2) := by positivity
  constructor
  · rintro ⟨x,⟨p,hp,rfl⟩,rfl⟩
    have hdom := graphPolarRectangle_subset
      (by positivity : 0 < 2*a/Real.sqrt (1+z^2)) hp
    constructor
    · change graphPlaneEquiv.symm (graphPlaneEquiv (polarCoord.symm p)) ∈ polarCoord.source
      rw [MeasurableEquiv.symm_apply_apply]
      exact polarCoord.map_target hdom
    · change ‖graphPlaneEquiv (polarCoord.symm p)‖*Real.sqrt (1+z^2)/2 ∈ Ioo a b
      rw [graphPlaneEquiv_norm, polarCoord.right_inv hdom]
      have hlo := (div_lt_iff₀ hs).mp hp.1.1
      have hhi := (lt_div_iff₀ hs).mp hp.1.2
      constructor <;> linarith
  · rintro ⟨hslit,hrad⟩
    change graphPlaneEquiv.symm η ∈ polarCoord.source at hslit
    change a < ‖η‖*Real.sqrt (1+z^2)/2 ∧ ‖η‖*Real.sqrt (1+z^2)/2 < b at hrad
    refine ⟨graphPlaneEquiv.symm η, ?_, MeasurableEquiv.apply_symm_apply _ _⟩
    refine ⟨polarCoord (graphPlaneEquiv.symm η), ?_, polarCoord.left_inv hslit⟩
    refine ⟨?_, (polarCoord.map_source hslit).2⟩
    rw [graphPlaneEquiv_symm_radius]
    exact ⟨(div_lt_iff₀ hs).mpr (by linarith [hrad.1]),
      (lt_div_iff₀ hs).mpr (by linarith [hrad.2])⟩
theorem graphPlaneSlit_ae_eq_univ : graphPlaneSlit =ᵐ[volume] univ := by
  have h := ((graphPlaneEquiv_volume_preserving.symm graphPlaneEquiv).quasiMeasurePreserving).preimage_ae_eq
    polarCoord_source_ae_eq_univ
  simpa only [graphPlaneSlit, preimage_univ] using h
theorem graphGlobalSlice_ae_eq_annulus {a b : ℝ} (ha : 0 < a) (z : ℝ) :
    graphGlobalSlice a b z =ᵐ[volume] graphGlobalAnnulus a b z := by
  rw [graphGlobalSlice_eq ha]
  filter_upwards [graphPlaneSlit_ae_eq_univ] with η hη
  change (η ∈ graphPlaneSlit) = True at hη
  have hm : η ∈ graphPlaneSlit := Eq.mp hη.symm trivial
  change (η ∈ graphPlaneSlit ∧ η ∈ graphGlobalAnnulus a b z) = (η ∈ graphGlobalAnnulus a b z)
  simp only [hm, true_and]
theorem sourceArcLength_pair_graph_annulus_bump
    {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {R : ℝ} (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • F r u v ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalAnnulus (1/4) 4 z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          (Ψ (‖η‖*Real.sqrt (1+z^2)/2) •
            F (R*(‖η‖*Real.sqrt (1+z^2)/2))
              (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
              (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis))) := by
  rw [sourceArcLength_pair_graph_plane_bump hF hΨ hsupp hR axis]
  apply integral_congr_ae
  filter_upwards with z
  exact setIntegral_congr_set (graphGlobalSlice_ae_eq_annulus (by norm_num) z)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphGlobalPhase
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphPlaneEquiv_polar (p : ℝ × ℝ) :
    graphPlaneEquiv (polarCoord.symm p) = p.1 • sourceDirection p.2 := by
  ext i
  fin_cases i <;> simp [graphPlaneEquiv, sourceDirection, Complex.orthonormalBasisOneI_repr_apply,
    polarCoord, MeasurableEquiv.finTwoArrow, -Complex.ofReal_cos, -Complex.ofReal_sin]
theorem graph_plane_axis {η : Plane} (hη : η ∈ graphPlaneSlit) :
    ‖η‖ • sourceDirection (graphPlaneAngle η) = η := by
  have he := graphPlaneEquiv_polar (polarCoord (graphPlaneEquiv.symm η))
  rw [polarCoord.left_inv hη, MeasurableEquiv.apply_symm_apply,
    graphPlaneEquiv_symm_radius] at he
  exact he.symm
theorem graph_global_endpoint_frequencies {η : Plane} (hη : η ∈ graphPlaneSlit) (z : ℝ) :
    (‖η‖*Real.sqrt (1+z^2)/2) • sourceDirection (graphPlaneAngle η+Real.arctan z) = graphB z η ∧
    (‖η‖*Real.sqrt (1+z^2)/2) • sourceDirection (graphPlaneAngle η-Real.arctan z) = graphA z η := by
  have he := graphLiftMap_endpoint_frequencies ![‖η‖,graphPlaneAngle η,z]
  simp only [graphCartesianFrequency_polar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, graph_plane_axis hη] at he
  exact he
theorem graphB_inner (z : ℝ) (η x : Plane) :
    inner ℝ (graphB z η) x = inner ℝ η (graphA z x) := by
  have hq : inner ℝ (quarterTurn η) x = -inner ℝ η (quarterTurn x) := by
    simp [quarterTurn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [graphA, graphB, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_sub_right, hq]
  ring
theorem graphA_inner (z : ℝ) (η x : Plane) :
    inner ℝ (graphA z η) x = inner ℝ η (graphB z x) := by
  simpa only [graphA, graphB, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] using graphB_inner (-z) η x
theorem graph_global_plane_wave_phase {η : Plane} (hη : η ∈ graphPlaneSlit)
    (z R : ℝ) (x y : Plane) :
    sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z)) x *
      sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) y =
      Complex.exp (Complex.I*(R:ℂ)*(inner ℝ η (graphA z x+graphB z y) : ℂ)) := by
  have he := graph_global_endpoint_frequencies hη z
  have hx := congrArg (fun w : Plane => inner ℝ w x) he.1
  have hy := congrArg (fun w : Plane => inner ℝ w y) he.2
  simp only [real_inner_smul_left, graphB_inner, graphA_inner] at hx hy
  simp only [sourcePlaneWave, ← Complex.exp_add, Complex.ofReal_mul]
  change Complex.exp (Complex.I*(↑R*↑(‖η‖*Real.sqrt (1+z^2)/2))*↑(inner ℝ
      (sourceDirection (graphPlaneAngle η+Real.arctan z)) x) +
    Complex.I*(↑R*↑(‖η‖*Real.sqrt (1+z^2)/2))*↑(inner ℝ
      (sourceDirection (graphPlaneAngle η-Real.arctan z)) y)) = _
  have hx' := congrArg (fun r : ℝ => (r:ℂ)) hx
  have hy' := congrArg (fun r : ℝ => (r:ℂ)) hy
  simp only [Complex.ofReal_mul] at hx' hy'
  rw [inner_add_right, Complex.ofReal_add]
  congr 1
  linear_combination Complex.I*(R:ℂ)*hx' + Complex.I*(R:ℂ)*hy'
theorem sourcePlaneWave_add_pi (r θ : ℝ) (x : Plane) :
    sourcePlaneWave r (sourceUnitDirection (θ+Real.pi)) x =
      sourcePlaneWave r (sourceUnitDirection θ) (-x) := by
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection (θ+Real.pi)) x : ℂ)) =
    Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection θ) (-x) : ℂ))
  rw [sourceDirection_add_pi, inner_neg_left, inner_neg_right]
theorem graph_global_plane_wave_phase_minus {η : Plane} (hη : η ∈ graphPlaneSlit)
    (z R : ℝ) (x y : Plane) :
    sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z)) x *
      sourcePlaneWave (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+Real.pi)) y =
      Complex.exp (Complex.I*(R:ℂ)*(inner ℝ η (graphA z x-graphB z y) : ℂ)) := by
  rw [sourcePlaneWave_add_pi, graph_global_plane_wave_phase hη]
  have hn : graphB z (-y) = -graphB z y := by
    ext i
    fin_cases i <;> simp [graphB, quarterTurn] <;> ring
  rw [hn, ← sub_eq_add_neg]
theorem graph_phase_affine (z s : ℝ) (x y : Plane) :
    graphA z x+s • graphB z y = (1/2:ℝ) • (x+s • y) + z • graphDerivative s x y := by
  ext i
  fin_cases i <;> simp [graphA,graphB,graphDerivative,quarterTurn] <;> ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.GraphFourPointKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def graphFourAmplitude (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (u v : UnitCircle) : ℂ :=
  W (u,v) * (b 0 (x 0) u * conj (b 1 (x 1) u)) *
    (b 2 (x 2) v * conj (b 3 (x 3) v))
public noncomputable def graphFourKernel (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (r : ℝ) (u v : UnitCircle) : ℂ :=
  (sourcePlaneWave r u (x 0-x 1) * sourcePlaneWave r v (x 2-x 3)) *
    graphFourAmplitude b W x u v
theorem graphFourKernel_continuous (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (hb : ∀ i, Continuous (b i (x i))) (hW : Continuous W) :
    Continuous (fun p : ℝ × (UnitCircle × UnitCircle) =>
      graphFourKernel b W x p.1 p.2.1 p.2.2) := by
  have hu : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hv : Continuous (fun p : ℝ × (UnitCircle × UnitCircle) => p.2.2) :=
    continuous_snd.comp continuous_snd
  exact (((sourcePlaneWave_continuous _).comp (continuous_fst.prodMk hu)).mul
    ((sourcePlaneWave_continuous _).comp (continuous_fst.prodMk hv))).mul
      (((hW.comp continuous_snd).mul
        ((hb 0 |>.comp hu).mul (Complex.continuous_conj.comp (hb 1 |>.comp hu)))).mul
        ((hb 2 |>.comp hv).mul (Complex.continuous_conj.comp (hb 3 |>.comp hv))))
theorem graphFourKernel_chart (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (hb : ∀ i, Continuous (b i (x i))) (hW : Continuous W)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {R : ℝ} (hR : 0 < R) (axis : ℝ) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ z : ℝ, ∫ η in graphGlobalAnnulus (1/4) 4 z,
        (‖η‖*Real.sqrt (1+z^2))⁻¹ •
          (Ψ (‖η‖*Real.sqrt (1+z^2)/2) •
            graphFourKernel b W x (R*(‖η‖*Real.sqrt (1+z^2)/2))
              (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
              (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+axis))) :=
  sourceArcLength_pair_graph_annulus_bump (graphFourKernel_continuous b W x hb hW)
    hΨ hsupp hR axis
theorem graphFourKernel_phase_plus (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    {η : Plane} (hη : η ∈ graphPlaneSlit) (z R : ℝ) :
    graphFourKernel b W x (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) =
      Complex.exp (Complex.I*(R:ℂ)*
        (inner ℝ η (graphA z (x 0-x 1)+graphB z (x 2-x 3)) : ℂ)) *
        graphFourAmplitude b W x
          (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
          (sourceUnitDirection (graphPlaneAngle η-Real.arctan z)) := by
  rw [graphFourKernel, graph_global_plane_wave_phase hη]
theorem graphFourKernel_phase_minus (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    {η : Plane} (hη : η ∈ graphPlaneSlit) (z R : ℝ) :
    graphFourKernel b W x (R*(‖η‖*Real.sqrt (1+z^2)/2))
        (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
        (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+Real.pi)) =
      Complex.exp (Complex.I*(R:ℂ)*
        (inner ℝ η (graphA z (x 0-x 1)-graphB z (x 2-x 3)) : ℂ)) *
        graphFourAmplitude b W x
          (sourceUnitDirection (graphPlaneAngle η+Real.arctan z))
          (sourceUnitDirection (graphPlaneAngle η-Real.arctan z+Real.pi)) := by
  rw [graphFourKernel, graph_global_plane_wave_phase_minus hη]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.GraphKernelBounds
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem inheritedCircleSymbol_norm_le {ι : Type*} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Plane → ℂ) (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K)
    (x : Plane) (hx : ‖h x‖ ≤ 1) (ω : UnitCircle) :
    ‖inheritedCircleSymbol S b k Q ρ m N lam sig J i h x ω‖ ≤
      symbolDerivativeConstant K^K := by
  classical
  simp only [inheritedCircleSymbol, norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
    (by simpa using (inheritedMaskProduct_zero_bound S b k Q hQ ρ m N lam sig J i
      (fun _ => x) K hK (sourceAngle ω)))
theorem graphBinWeight_bounds (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    0 ≤ graphBinWeight n j k p ∧ graphBinWeight n j k p ≤ 1 := by
  have hu := circleAngularBin_bounds n j p.1
  have hv := circleAngularBin_bounds n k p.2
  exact ⟨mul_nonneg hu.1 hv.1, by simpa [graphBinWeight] using mul_le_mul hu.2 hv.2 hv.1 zero_le_one⟩
theorem graphDistanceWeight_norm_le (axis : ℝ) (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphDistanceWeight axis n j k p‖ ≤ 1 := by
  have hb := graphBinWeight_bounds n j k p
  simp only [graphDistanceWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb.1, Complex.norm_conj]
  exact (mul_le_mul (mul_le_mul hb.2 (sourceConeCircle_norm_le axis p.1)
    (norm_nonneg _) zero_le_one) (sourceConeCircle_norm_le axis p.2)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem graphProductWeight_norm_le (plus : Bool) (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphProductWeight plus n j k p‖ ≤ 1 := by
  have hb := graphBinWeight_bounds n j k p
  have hs := graphSignPartition_bounds (p.1,p.2)
  cases plus <;> simp only [graphProductWeight, Bool.false_eq_true, ↓reduceIte,
    Complex.norm_real, Real.norm_eq_abs, circleGraphSignPlus, circleGraphSignMinus]
  · rw [abs_of_nonneg (mul_nonneg hb.1 hs.2.2.1)]
    exact (mul_le_mul hb.2 hs.2.2.2.1 hs.2.2.1 zero_le_one).trans_eq (by ring)
  · rw [abs_of_nonneg (mul_nonneg hb.1 hs.1)]
    exact (mul_le_mul hb.2 hs.2.1 hs.1 zero_le_one).trans_eq (by ring)
theorem graphFourKernel_norm_le (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (B : Fin 4 → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hb : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hW : ∀ p, ‖W p‖ ≤ 1) (x : Fin 4 → Plane) (r : ℝ) (u v : UnitCircle) :
    ‖graphFourKernel b W x r u v‖ ≤ (B 0*B 1)*(B 2*B 3) := by
  simp only [graphFourKernel, graphFourAmplitude, norm_mul, sourcePlaneWave_norm,
    one_mul, Complex.norm_conj]
  exact (mul_le_mul
    (mul_le_mul (hW (u,v))
      (mul_le_mul (hb 0 _ _) (hb 1 _ _) (norm_nonneg _) (hB 0))
      (by positivity) zero_le_one)
    (mul_le_mul (hb 2 _ _) (hb 3 _ _) (norm_nonneg _) (hB 2))
    (by positivity) (mul_nonneg zero_le_one (mul_nonneg (hB 0) (hB 1)))).trans_eq (by ring)
theorem graphFourKernel_measurable (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hW : Measurable W) :
    Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      graphFourKernel b W p.2 p.1.1 p.1.2.1 p.1.2.2) := by
  unfold graphFourKernel graphFourAmplitude sourcePlaneWave
  have h0 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 0 (p.2 0) p.1.2.1) := (hb 0).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 0, p.1.2.1)) from by fun_prop)
  have h1 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 1 (p.2 1) p.1.2.1) := (hb 1).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 1, p.1.2.1)) from by fun_prop)
  have h2 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 2 (p.2 2) p.1.2.2) := (hb 2).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 2, p.1.2.2)) from by fun_prop)
  have h3 : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      b 3 (p.2 3) p.1.2.2) := (hb 3).comp
        (show Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
          (p.2 3, p.1.2.2)) from by fun_prop)
  apply Measurable.mul
  · fun_prop
  · exact (((hW.comp (measurable_snd.comp measurable_fst)).mul
      (h0.mul (Complex.continuous_conj.measurable.comp h1))).mul
      (h2.mul (Complex.continuous_conj.measurable.comp h3)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphChartRegularity
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphChartVariation
section
namespace OAI
namespace PlanarFalconer
open Set
private theorem quarterTurn_sub_priv (u v : Plane) : quarterTurn (u-v) = quarterTurn u-quarterTurn v := by
  ext i
  fin_cases i <;> simp [quarterTurn]
  ring
theorem graphChartZ_dist_le (u v u' v' : Plane)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (hw : 1/2 ≤ ‖u+v‖) (hw' : 1/2 ≤ ‖u'+v'‖) :
    |graphChartZ u v-graphChartZ u' v'| ≤ 10*(dist u u'+dist v v') := by
  have hd := graph_chart_difference u v hu hv (norm_pos_iff.mp (by linarith))
  have hd' := graph_chart_difference u' v' hu' hv' (norm_pos_iff.mp (by linarith))
  have hz := (graph_chart_nondegenerate_bound u' v' hu' hv' hw').2
  have hsum : ‖(u+v)-(u'+v')‖ ≤ dist u u'+dist v v' := by
    simpa only [dist_eq_norm] using dist_add_add_le u v u' v'
  have hdiff : ‖(u-v)-(u'-v')‖ ≤ dist u u'+dist v v' := by
    simpa only [dist_eq_norm] using dist_sub_sub_le u v u' v'
  have he : (graphChartZ u v-graphChartZ u' v') • quarterTurn (u+v) =
      ((u-v)-(u'-v'))-graphChartZ u' v' • quarterTurn ((u+v)-(u'+v')) := by
    rw [quarterTurn_sub_priv, smul_sub, hd, hd', sub_smul]
    abel
  have hn : |graphChartZ u v-graphChartZ u' v'| *‖u+v‖ ≤
      5*(dist u u'+dist v v') := by
    calc
      _ = ‖(graphChartZ u v-graphChartZ u' v') • quarterTurn (u+v)‖ := by
        rw [norm_smul, Real.norm_eq_abs, graph_quarterTurn_norm]
      _ ≤ ‖(u-v)-(u'-v')‖+‖graphChartZ u' v' • quarterTurn ((u+v)-(u'+v'))‖ :=
        he ▸ norm_sub_le _ _
      _ = ‖(u-v)-(u'-v')‖+|graphChartZ u' v'| *‖(u+v)-(u'+v')‖ := by
        rw [norm_smul, Real.norm_eq_abs, graph_quarterTurn_norm]
      _ ≤ (dist u u'+dist v v')+4*(dist u u'+dist v v') :=
        add_le_add hdiff (mul_le_mul hz hsum (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  nlinarith [abs_nonneg (graphChartZ u v-graphChartZ u' v')]
public noncomputable def graphChartAxis (u v : Plane) : Plane := ‖u+v‖⁻¹ • (u+v)
theorem graphChartAxis_dist_le (u v u' v' : Plane)
    (hw : 1/2 ≤ ‖u+v‖) (hw' : 1/2 ≤ ‖u'+v'‖) :
    dist (graphChartAxis u v) (graphChartAxis u' v') ≤ 4*(dist u u'+dist v v') := by
  have hw0 : 0 < ‖u+v‖ := by linarith
  have hh := normalized_vector_dist_le (u+v) (u'+v') (norm_pos_iff.mp hw0)
    (norm_pos_iff.mp (by linarith))
  have hb : dist (u+v) (u'+v') ≤ dist u u'+dist v v' := dist_add_add_le _ _ _ _
  apply hh.trans
  apply (div_le_iff₀ hw0).mpr
  have ht : 0 ≤ dist u u'+dist v v' := by positivity
  nlinarith
theorem graph_sign_bin_pair_variation (s : ℝ) (hs : s = 1 ∨ s = -1)
    (p q : UnitCircle × UnitCircle)
    (hp : 1/2 ≤ ‖(p.1:Plane)+s • (p.2:Plane)‖)
    (hq : 1/2 ≤ ‖(q.1:Plane)+s • (q.2:Plane)‖) :
    |graphChartZ (p.1:Plane) (s • (p.2:Plane))-graphChartZ (q.1:Plane) (s • (q.2:Plane))|+
      dist (graphChartAxis (p.1:Plane) (s • (p.2:Plane)))
        (graphChartAxis (q.1:Plane) (s • (q.2:Plane))) ≤
      14*(dist p.1 q.1+dist p.2 q.2) := by
  have hz := graphChartZ_dist_le _ _ _ _ p.1.property (circle_sign_norm s hs p.2)
    q.1.property (circle_sign_norm s hs q.2) hp hq
  have ha := graphChartAxis_dist_le (p.1:Plane) (s • (p.2:Plane))
    (q.1:Plane) (s • (q.2:Plane)) hp hq
  have hd : dist (s • (p.2:Plane)) (s • (q.2:Plane)) = dist p.2 q.2 := by
    change dist (s • (p.2:Plane)) (s • (q.2:Plane)) = dist (p.2:Plane) (q.2:Plane)
    rcases hs with rfl | rfl <;> simp
  rw [hd] at hz ha
  change _ ≤ 10*(dist p.1 q.1+dist p.2 q.2) at hz
  change _ ≤ 4*(dist p.1 q.1+dist p.2 q.2) at ha
  linarith
theorem graph_complete_support_representative (s δ : ℝ) (hs : s = 1 ∨ s = -1)
    (S : Set (UnitCircle × UnitCircle)) (hS : S.Nonempty)
    (hchart : ∀ p ∈ S, 1/2 ≤ ‖(p.1:Plane)+s • (p.2:Plane)‖)
    (hbin : ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ δ ∧ dist p.2 q.2 ≤ δ) :
    ∃ q ∈ S, ∀ p ∈ S,
      |graphChartZ (p.1:Plane) (s • (p.2:Plane))-graphChartZ (q.1:Plane) (s • (q.2:Plane))|+
      dist (graphChartAxis (p.1:Plane) (s • (p.2:Plane)))
        (graphChartAxis (q.1:Plane) (s • (q.2:Plane))) ≤ 28*δ := by
  obtain ⟨q,hq⟩ := hS
  refine ⟨q,hq,?_⟩
  intro p hp
  have hv := graph_sign_bin_pair_variation s hs p q (hchart p hp) (hchart q hq)
  have hb := hbin p hp q hq
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphSignSupports
section
namespace OAI
namespace PlanarFalconer
open Set
theorem sourceConeCircle_tsupport_dist (axis : ℝ) :
    tsupport (sourceConeCircle axis) ⊆ {dir | dist dir (sourceUnitDirection axis) ≤ 2/5} := by
  apply closure_minimal
  · intro dir hdir
    have ht := graphConeCutoff_support (subset_closure hdir)
    change sourceAngle (sourceCircleRotate (-axis) dir) ∈ Icc (-1/5:ℝ) (1/5) at ht
    have hd := sourceDirection_dist_le (sourceAngle (sourceCircleRotate (-axis) dir)) 0
    have hb : dist (sourceCircleRotate (-axis) dir) (sourceUnitDirection 0) ≤ 2/5 := by
      rw [← sourceUnitDirection_sourceAngle (sourceCircleRotate (-axis) dir)]
      change dist (sourceDirection _) (sourceDirection 0) ≤ _
      rw [Real.dist_eq, sub_zero] at hd
      have ha : |sourceAngle (sourceCircleRotate (-axis) dir)| ≤ 1/5 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      linarith
    have he := sourceCircleRotate_dist axis (sourceCircleRotate (-axis) dir) (sourceUnitDirection 0)
    simp only [sourceCircleRotate_add, neg_add_cancel, sourceCircleRotate_zero,
      sourceCircleRotate_comp, zero_add] at he
    change dist dir (sourceUnitDirection axis) ≤ 2/5
    rwa [he]
  · exact isClosed_le (by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; have := @OAI.PlanarFalconer.measurable_sourceAngle; fun_prop)) continuous_const
theorem sourceConeCircle_plus_nondegenerate (axis : ℝ) (u v : UnitCircle)
    (hu : u ∈ tsupport (sourceConeCircle axis)) (hv : v ∈ tsupport (sourceConeCircle axis)) :
    6/5 ≤ ‖(u:Plane)+(v:Plane)‖ := by
  have hu' := sourceConeCircle_tsupport_dist axis hu
  have hv' := sourceConeCircle_tsupport_dist axis hv
  let a : Plane := sourceDirection axis
  have ha : ‖a+a‖ = 2 := by
    rw [← two_smul ℝ a, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
    simp [a, norm_sourceDirection]
  have hd := dist_add_add_le a a (u:Plane) (v:Plane)
  have hn := norm_sub_norm_le (a+a) ((u:Plane)+(v:Plane))
  rw [ha] at hn
  rw [dist_eq_norm] at hd
  change dist (u:Plane) a ≤ 2/5 at hu'
  change dist (v:Plane) a ≤ 2/5 at hv'
  rw [dist_comm (u:Plane) a] at hu'
  rw [dist_comm (v:Plane) a] at hv'
  linarith
public noncomputable def circleGraphSignWeight (s : ℝ) : UnitCircle × UnitCircle → ℝ :=
  if s = 1 then circleGraphSignPlus else circleGraphSignMinus
theorem circleGraphSignWeight_nondegenerate (s : ℝ) (hs : s = 1 ∨ s = -1)
    {p : UnitCircle × UnitCircle} (hp : p ∈ tsupport (circleGraphSignWeight s)) :
    1/2 ≤ ‖(p.1:Plane)+s • (p.2:Plane)‖ := by
  rcases hs with rfl | rfl
  · simp only [circleGraphSignWeight] at hp
    simpa only [one_smul] using (show (1/2:ℝ) ≤ 1 by norm_num).trans
      (circleGraphSignPlus_tsupport hp)
  · norm_num [circleGraphSignWeight] at hp
    have hh := circleGraphSignMinus_tsupport hp
    simpa only [neg_one_smul, ← sub_eq_add_neg] using
      (show (1/2:ℝ) ≤ 1 by norm_num).trans hh
public def graphBinPairSupport (δ s : ℝ) (j k : ℕ) : Set (UnitCircle × UnitCircle) :=
  ((tsupport (circleAngularBin (angularBinCount δ) j)) ×ˢ
    (tsupport (circleAngularBin (angularBinCount δ) k))) ∩ tsupport (circleGraphSignWeight s)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphGlobalSupports
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_directions_sum (φ z : ℝ) :
    sourceDirection (φ+Real.arctan z) + sourceDirection (φ-Real.arctan z) =
      (2/Real.sqrt (1+z^2)) • sourceDirection φ := by
  rw [sourceDirection_add_arctan, sourceDirection_sub_arctan, ← smul_add]
  have he (u v : Plane) : (u+v)+(u-v) = (2:ℝ) • u := by
    simp [two_smul, sub_eq_add_neg, add_assoc, add_left_comm]
  rw [he, smul_smul]
  congr 1
  ring
theorem graph_directions_sum_norm (φ z : ℝ) :
    ‖sourceDirection (φ+Real.arctan z) + sourceDirection (φ-Real.arctan z)‖ =
      2/Real.sqrt (1+z^2) := by
  rw [graph_directions_sum, norm_smul, Real.norm_eq_abs, norm_sourceDirection,
    mul_one, abs_of_nonneg (by positivity)]
theorem graph_parameter_bound (φ z : ℝ)
    (hc : 1/2 ≤ ‖sourceDirection (φ+Real.arctan z) + sourceDirection (φ-Real.arctan z)‖) :
    Real.sqrt (1+z^2) ≤ 4 ∧ |z| ≤ 4 := by
  rw [graph_directions_sum_norm] at hc
  have hs : 0 < Real.sqrt (1+z^2) := by positivity
  have hh := (le_div_iff₀ hs).mp hc
  have hb : Real.sqrt (1+z^2) ≤ 4 := by linarith
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1+z^2)
  exact ⟨hb, by nlinarith [sq_abs z, abs_nonneg z]⟩
theorem graph_plus_support_parameter (φ z : ℝ)
    (hc : (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z)) ∈
      tsupport circleGraphSignPlus) :
    |z| ≤ 4 := by
  have hh := circleGraphSignPlus_tsupport hc
  change 1 ≤ ‖(sourceUnitDirection (φ+Real.arctan z) : Plane) +
    (sourceUnitDirection (φ-Real.arctan z) : Plane)‖ at hh
  apply (graph_parameter_bound φ z _).2
  change 1/2 ≤ ‖(sourceUnitDirection (φ+Real.arctan z) : Plane) +
    (sourceUnitDirection (φ-Real.arctan z) : Plane)‖
  linarith
theorem graph_minus_support_parameter (φ z : ℝ)
    (hc : (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z+Real.pi)) ∈
      tsupport circleGraphSignMinus) : |z| ≤ 4 := by
  have hh := circleGraphSignMinus_tsupport hc
  change 1 ≤ ‖sourceDirection (φ+Real.arctan z) -
    sourceDirection (φ-Real.arctan z+Real.pi)‖ at hh
  rw [sourceDirection_add_pi, sub_neg_eq_add] at hh
  exact (graph_parameter_bound φ z (by linarith)).2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphTransportIntegrability
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphTransport (F : ℝ → UnitCircle → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) (R axis : ℝ) (p : ℝ × Plane) : ℂ :=
  (‖p.2‖*Real.sqrt (1+p.1^2))⁻¹ •
    (Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) •
      F (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2))
        (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1))
        (sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)))
public def graphTransportBox : Set (ℝ × Plane) := Icc (-4) 4 ×ˢ Metric.closedBall 0 8
theorem graphTransportBox_compact : IsCompact graphTransportBox :=
  isCompact_Icc.prod (isCompact_closedBall 0 8)
theorem graphPlaneAngle_measurable : Measurable graphPlaneAngle := by
  change Measurable (fun η => Complex.arg (Complex.equivRealProd.symm (graphPlaneEquiv.symm η)))
  exact Complex.measurable_arg.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp graphPlaneEquiv.symm.measurable)
theorem graphTransport_measurable {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (R axis : ℝ) :
    Measurable (graphTransport F Ψ R axis) := by
  have ha : Measurable (fun p : ℝ × Plane => graphPlaneAngle p.2) :=
    graphPlaneAngle_measurable.comp measurable_snd
  have hu : Measurable (fun p : ℝ × Plane =>
      sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1)) := by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)
  have hv : Measurable (fun p : ℝ × Plane =>
      sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)) := by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)
  unfold graphTransport
  simp only [Complex.real_smul]
  apply Measurable.mul
  · (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)
  · apply Measurable.mul
    · apply Complex.measurable_ofReal.comp
      exact hΨ.comp (show Measurable (fun p : ℝ × Plane =>
        ‖p.2‖*Real.sqrt (1+p.1^2)/2) from by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
    · exact hF.comp (show Measurable (fun p : ℝ × Plane =>
        (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2),
          (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1),
           sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)))) from
        (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)))
theorem graphTransport_support {F : ℝ → UnitCircle → UnitCircle → ℂ}
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (R axis : ℝ)
    (hchart : ∀ r φ z, F r (sourceUnitDirection (φ+Real.arctan z))
      (sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    Function.support (graphTransport F Ψ R axis) ⊆ graphTransportBox := by
  intro p hp
  have hb : Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) ≠ 0 := by
    intro hz; exact hp (by simp [graphTransport, hz])
  have hf : F (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2))
      (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1))
      (sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)) ≠ 0 := by
    intro hz; exact hp (by simp [graphTransport, hz])
  have hr := hsupp _ hb
  have hz := hchart _ _ _ hf
  have hs : 1 ≤ Real.sqrt (1+p.1^2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg p.1))
  refine ⟨abs_le.mp hz, ?_⟩
  change dist p.2 0 ≤ 8
  rw [dist_zero_right]
  nlinarith [hr.2, mul_le_mul_of_nonneg_left hs (norm_nonneg p.2)]
theorem graphTransport_norm_le {F : ℝ → UnitCircle → UnitCircle → ℂ}
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : ∀ r u v, ‖F r u v‖ ≤ C) (hΨ : ∀ t, |Ψ t| ≤ B)
    (R axis : ℝ) (p : ℝ × Plane) : ‖graphTransport F Ψ R axis p‖ ≤ 2*(B*C) := by
  by_cases hz : Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) = 0
  · simp [graphTransport, hz, mul_nonneg hB hC]
  have hr := (hsupp _ hz).1
  have hd : (0:ℝ) < ‖p.2‖*Real.sqrt (1+p.1^2) := by linarith
  have hi : (‖p.2‖*Real.sqrt (1+p.1^2))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hd).mpr
    linarith
  simp only [graphTransport, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hd]
  exact mul_le_mul hi (mul_le_mul (hΨ _) (hF _ _ _) (norm_nonneg _) hB)
    (by positivity) (by norm_num)
theorem graphTransport_integrable {F : ℝ → UnitCircle → UnitCircle → ℂ}
    (hF : Measurable (fun p : ℝ × (UnitCircle × UnitCircle) => F p.1 p.2.1 p.2.2))
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbound : ∀ r u v, ‖F r u v‖ ≤ C) (hbump : ∀ t, |Ψ t| ≤ B)
    (R axis : ℝ)
    (hchart : ∀ r φ z, F r (sourceUnitDirection (φ+Real.arctan z))
      (sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    Integrable (graphTransport F Ψ R axis) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (graphTransport_support hsupp R axis hchart)).mp
  exact IntegrableOn.of_bound graphTransportBox_compact.measure_lt_top
    (graphTransport_measurable hF hΨ R axis).aestronglyMeasurable
    (2*(B*C)) (Filter.Eventually.of_forall (graphTransport_norm_le hsupp hC hB hbound hbump R axis))
theorem graphTransport_annulus_integral (F : ℝ → UnitCircle → UnitCircle → ℂ)
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (R axis z : ℝ) :
    (∫ η in graphGlobalAnnulus (1/4) 4 z, graphTransport F Ψ R axis (z,η)) =
      ∫ η, graphTransport F Ψ R axis (z,η) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro η hη
  have hz : Ψ (‖η‖*Real.sqrt (1+z^2)/2) = 0 := by
    by_contra hn
    exact hη (hsupp _ hn)
  simp [graphTransport, hz]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphActualTransport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem graphFourKernel_weight_ne_zero (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane) (r : ℝ) (u v : UnitCircle)
    (h : graphFourKernel b W x r u v ≠ 0) : W (u,v) ≠ 0 := by
  intro hz
  exact h (by simp [graphFourKernel, graphFourAmplitude, hz])
theorem graphProductWeight_parameter (plus : Bool) (n j k : ℕ) (φ z : ℝ)
    (h : graphProductWeight plus n j k
      (sourceUnitDirection (φ+Real.arctan z),
        sourceUnitDirection (φ-Real.arctan z+(if plus then 0 else Real.pi))) ≠ 0) :
    |z| ≤ 4 := by
  cases plus
  · apply graph_minus_support_parameter φ z
    apply subset_closure
    intro hz
    exact h (by simp [graphProductWeight, hz])
  · apply graph_plus_support_parameter φ z
    apply subset_closure
    intro hz
    exact h (by simp [graphProductWeight, hz])
theorem graphFourKernel_transport_integrable
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4)
    (x : Fin 4 → Plane) :
    Integrable (graphTransport (graphFourKernel b W x) Ψ R axis) := by
  apply graphTransport_integrable (graphFourKernel_continuous b W x
    (fun i => hb i (x i)) hW).measurable hΨ.measurable hsupp
    (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (mul_nonneg (hB 2) (hB 3))) hC
    (graphFourKernel_norm_le b W B hB hbound hw x) hc R axis
  intro r φ z hn
  exact hchart φ z (graphFourKernel_weight_ne_zero b W x r _ _ hn)
theorem graphFourKernel_chart_product
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) (axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4)
    (x : Fin 4 → Plane) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ p : ℝ × Plane, graphTransport (graphFourKernel b W x) Ψ R axis p := by
  have hi := graphFourKernel_transport_integrable b W hb hW B hB hbound hw hΨ
    hsupp hC hc R axis hchart x
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  calc
    _ = ∫ z : ℝ, ∫ η in graphGlobalAnnulus (1/4) 4 z,
        graphTransport (graphFourKernel b W x) Ψ R axis (z,η) :=
      graphFourKernel_chart b W x (fun i => hb i (x i)) hW hΨ hsupp hR axis
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun parameter =>
      graphTransport_annulus_integral _ hsupp R axis parameter)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphSpatialFubini
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem compact_finite_spatial_integrable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure α) (μ : Measure β)
    [IsFiniteMeasure μ] {K : Set α} (hK : MeasurableSet K) (hfinite : ν K < ∞)
    {f : α × β → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, ‖f p‖ ≤ C) (hsupp : ∀ p, f p ≠ 0 → p.1 ∈ K) :
    Integrable f (ν.prod μ) := by
  have hi : Integrable (K.indicator (fun _ : α => C)) ν :=
    (integrableOn_const hfinite.ne).integrable_indicator hK
  apply (hi.comp_fst μ).mono hf.aestronglyMeasurable
  filter_upwards with p
  by_cases hp : p.1 ∈ K
  · simpa only [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg hC] using hbound p
  · have hz : f p = 0 := by by_contra hn; exact hp (hsupp p hn)
    simp [indicator_of_notMem hp, hz]
theorem graphTransport_family_measurable {α : Type*} [MeasurableSpace α]
    (F : α → ℝ → UnitCircle → UnitCircle → ℂ)
    (hF : Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × α =>
      F p.2 p.1.1 p.1.2.1 p.1.2.2)) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (R axis : ℝ) :
    Measurable (fun p : (ℝ × Plane) × α => graphTransport (F p.2) Ψ R axis p.1) := by
  have ha : Measurable (fun p : (ℝ × Plane) × α => graphPlaneAngle p.1.2) :=
    graphPlaneAngle_measurable.comp (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun p : (ℝ × Plane) × α =>
      F p.2 (R*(‖p.1.2‖*Real.sqrt (1+p.1.1^2)/2))
        (sourceUnitDirection (graphPlaneAngle p.1.2+Real.arctan p.1.1))
        (sourceUnitDirection (graphPlaneAngle p.1.2-Real.arctan p.1.1+axis))) :=
    hF.comp (show Measurable (fun p : (ℝ × Plane) × α =>
      ((R*(‖p.1.2‖*Real.sqrt (1+p.1.1^2)/2),
        (sourceUnitDirection (graphPlaneAngle p.1.2+Real.arctan p.1.1),
         sourceUnitDirection (graphPlaneAngle p.1.2-Real.arctan p.1.1+axis))), p.2)) from by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
  unfold graphTransport
  simp only [Complex.real_smul]
  apply Measurable.mul
  · (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)
  · apply Measurable.mul
    · apply Complex.measurable_ofReal.comp
      exact hΨ.comp (show Measurable (fun p : (ℝ × Plane) × α =>
        ‖p.1.2‖*Real.sqrt (1+p.1.1^2)/2) from by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
    · exact hg
theorem graphFourKernel_spatial_integrable
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    Integrable (fun p : (ℝ × Plane) × (Fin 4 → Plane) =>
      graphTransport (graphFourKernel b W p.2) Ψ R axis p.1) (volume.prod μ) := by
  have hB' := mul_nonneg (mul_nonneg (hB 0) (hB 1)) (mul_nonneg (hB 2) (hB 3))
  apply compact_finite_spatial_integrable volume μ graphTransportBox_compact.measurableSet
    graphTransportBox_compact.measure_lt_top
    (graphTransport_family_measurable _ (graphFourKernel_measurable b W hb hW) hΨ R axis)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hC hB'))
  · intro p
    exact graphTransport_norm_le hsupp hB' hC
      (graphFourKernel_norm_le b W B hB hbound hw p.2) hc R axis p.1
  · intro p hp
    exact graphTransport_support hsupp R axis
      (fun r φ z hn => hchart φ z (graphFourKernel_weight_ne_zero b W p.2 r _ _ hn)) hp
theorem graphFourKernel_spatial_chart
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hbcont : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) (axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    R⁻¹ • (∫ x, ∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength ∂volume ∂μ) =
      ∫ p : ℝ × Plane, ∫ x, graphTransport (graphFourKernel b W x) Ψ R axis p ∂μ := by
  rw [← integral_smul]
  simp_rw [graphFourKernel_chart_product b W hbcont hW B hB hbound hw hΨ hsupp hC hc hR axis hchart]
  exact integral_integral_swap
    (graphFourKernel_spatial_integrable μ b W hb hW.measurable B hB hbound hw hΨ.measurable
      hsupp hC hc R axis hchart).swap
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphOriginalFubini
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def graphOriginalKernel (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (Ψ : ℝ → ℝ) (R : ℝ)
    (p : ℝ × (UnitCircle × UnitCircle)) (x : Fin 4 → Plane) : ℂ :=
  Ψ (p.1/R) • graphFourKernel b W x p.1 p.2.1 p.2.2
theorem graphOriginalKernel_measurable
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (R : ℝ) :
    Measurable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      graphOriginalKernel b W Ψ R p.1 p.2) := by
  unfold graphOriginalKernel
  simp only [Complex.real_smul]
  apply Measurable.mul
  · fun_prop
  · exact graphFourKernel_measurable b W hb hW
theorem graphOriginalKernel_norm_le
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R : ℝ)
    (p : ℝ × (UnitCircle × UnitCircle)) (x : Fin 4 → Plane) :
    ‖graphOriginalKernel b W Ψ R p x‖ ≤ C*((B 0*B 1)*(B 2*B 3)) := by
  simp only [graphOriginalKernel, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hc _) (graphFourKernel_norm_le b W B hB hbound hw x _ _ _)
    (norm_nonneg _) hC
theorem graphOriginalKernel_integrable
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : (ℝ × (UnitCircle × UnitCircle)) × (Fin 4 → Plane) =>
      graphOriginalKernel b W Ψ R p.1 p.2)
      ((volume.prod (sourceArcLength.prod sourceArcLength)).prod μ) := by
  have hK : IsCompact (Icc (R/4) (4*R) ×ˢ (univ : Set (UnitCircle × UnitCircle))) :=
    isCompact_Icc.prod isCompact_univ
  apply compact_finite_spatial_integrable _ μ hK.measurableSet hK.measure_lt_top
    (graphOriginalKernel_measurable b W hb hW hΨ R)
    (mul_nonneg hC (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (mul_nonneg (hB 2) (hB 3))))
  · intro p
    exact graphOriginalKernel_norm_le b W B hB hbound hw hC hc R p.1 p.2
  · intro p hp
    have hn : Ψ (p.1.1/R) ≠ 0 := by
      intro hz; exact hp (by simp [graphOriginalKernel, hz])
    have hh := hsupp _ hn
    refine ⟨⟨?_,?_⟩,mem_univ _⟩
    · have := (lt_div_iff₀ hR).mp hh.1; linarith
    · have := (div_lt_iff₀ hR).mp hh.2; linarith
theorem circle_pair_integral (F : UnitCircle × UnitCircle → ℂ)
    (hF : Measurable F) {C : ℝ} (hb : ∀ p, ‖F p‖ ≤ C) :
    (∫ p, F p ∂sourceArcLength.prod sourceArcLength) =
      ∫ u, ∫ v, F (u,v) ∂sourceArcLength ∂sourceArcLength :=
  integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hb))
theorem graphOriginalKernel_spatial_swap
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) :
    (∫ r : ℝ, ∫ u, ∫ v, ∫ x, graphOriginalKernel b W Ψ R (r,(u,v)) x ∂μ
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ x, ∫ r : ℝ, ∫ u, ∫ v, graphOriginalKernel b W Ψ R (r,(u,v)) x
        ∂sourceArcLength ∂sourceArcLength ∂volume ∂μ := by
  let G := graphOriginalKernel b W Ψ R
  have hg := graphOriginalKernel_measurable b W hb hW hΨ R
  have hd := graphOriginalKernel_norm_le b W B hB hbound hw hC hc R
  have hi := graphOriginalKernel_integrable μ b W hb hW B hB hbound hw hΨ hsupp hC hc hR
  have hslice (x : Fin 4 → Plane) : Integrable (fun p => G p x)
      (volume.prod (sourceArcLength.prod sourceArcLength)) := by
    have hh := graphOriginalKernel_integrable (Measure.dirac x) b W hb hW B hB hbound hw
      hΨ hsupp hC hc hR
    have he := hh.integral_prod_left
    simpa only [integral_dirac] using he
  have hcircle (r : ℝ) :
      (∫ p, ∫ x, G (r,p) x ∂μ ∂sourceArcLength.prod sourceArcLength) =
        ∫ u, ∫ v, ∫ x, G (r,(u,v)) x ∂μ ∂sourceArcLength ∂sourceArcLength := by
    have hm : Measurable (fun p : (UnitCircle × UnitCircle) × (Fin 4 → Plane) => G (r,p.1) p.2) :=
      hg.comp (show Measurable (fun p : (UnitCircle × UnitCircle) × (Fin 4 → Plane) =>
        ((r,p.1),p.2)) from by fun_prop)
    exact circle_pair_integral _ hm.stronglyMeasurable.integral_prod_right'.measurable
      (fun p => norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hd (r,p))))
  calc
    _ = ∫ r : ℝ, ∫ p, ∫ x, G (r,p) x ∂μ ∂sourceArcLength.prod sourceArcLength := by
      simp_rw [hcircle]
      rfl
    _ = ∫ p, ∫ x, G p x ∂μ ∂volume.prod (sourceArcLength.prod sourceArcLength) :=
      (integral_prod _ hi.integral_prod_left).symm
    _ = ∫ x, ∫ p, G p x ∂volume.prod (sourceArcLength.prod sourceArcLength) ∂μ :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_prod _ (hslice x)]
      apply integral_congr_ae
      filter_upwards with r
      exact circle_pair_integral _
        (hg.comp (show Measurable (fun p : UnitCircle × UnitCircle => ((r,p),x)) from by fun_prop))
        (fun p => hd (r,p) x)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialDistanceError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def sourceRadialSquareEnergy (a v : ℝ) (Ψ : ℝ → ℝ) (F : ℝ → ℂ) : ℝ :=
  (2:ℝ)^(2*(v-a)) * ∫ r, ‖F r‖^2 ∂sourceAngularShellMeasure v Ψ
theorem integrable_norm_square_bounded (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F : ℝ → ℂ) (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ r ∂μ, ‖F r‖ ≤ B) : Integrable (fun r => ‖F r‖^2) μ := by
  apply (integrable_const (B^2)).mono (hF.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [hb] with r hr
  simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg hB, abs_of_nonneg (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hr 2
theorem sourceDistanceHF_eq_ofReal (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (ψ : UnitCircle → ℂ) (U V : ℝ × UnitCircle → ℂ)
    (hF : Measurable (sourceDistanceF ψ U V)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, ‖sourceDistanceF ψ U V r‖ ≤ B) :
    sourceDistanceHF a v Ψ ψ U V =
      ENNReal.ofReal (sourceRadialSquareEnergy a v Ψ (sourceDistanceF ψ U V)) := by
  have hi := integrable_norm_square_bounded (sourceAngularShellMeasure v Ψ) _ hF hB hb
  have he : (∫⁻ r, ‖sourceDistanceF ψ U V r‖ₑ^2 ∂sourceAngularShellMeasure v Ψ) =
      ENNReal.ofReal (∫ r, ‖sourceDistanceF ψ U V r‖^2 ∂sourceAngularShellMeasure v Ψ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun r => sq_nonneg _))]
    apply lintegral_congr
    intro r
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [sourceDistanceHF, he, ← ENNReal.ofReal_mul (by positivity)]
  rfl
theorem sourceRadialSquareEnergy_error_le (a v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨ : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0)
    (F G : ℝ → ℂ) (hF : Measurable F) (hG : Measurable G)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hGb : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, ‖G r‖ ≤ B)
    (he : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, ‖F r-G r‖ ≤ ε) :
    |sourceRadialSquareEnergy a v Ψ F - sourceRadialSquareEnergy a v Ψ G| ≤
      (2:ℝ)^(2*(v-a)) * (2*B*ε+ε^2) * (4*W) := by
  let μ := sourceAngularShellMeasure v Ψ
  let : IsFiniteMeasure μ := sourceAngularShellMeasure_finite v Ψ hW hΨ hs
  have hFb : ∀ᵐ r ∂μ, ‖F r‖ ≤ B+ε := by
    filter_upwards [hGb, he] with r hgr her
    have ht := norm_add_le (G r) (F r-G r)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add hgr her)
  have hFi := integrable_norm_square_bounded μ F hF (add_nonneg hB hε) hFb
  have hGi := integrable_norm_square_bounded μ G hG hB hGb
  have herr : ∀ᵐ r ∂μ, ‖‖F r‖^2-‖G r‖^2‖ ≤ 2*B*ε+ε^2 := by
    filter_upwards [hGb, he] with r hgr her
    have hh := complex_squared_norm_error (G r) (F r-G r)
    rw [add_sub_cancel] at hh
    apply hh.trans
    gcongr
  have hi := norm_integral_le_of_norm_le_const herr
  have hmass := sourceAngularShellMeasure_real_mass_le v Ψ hW hΨ hs
  unfold sourceRadialSquareEnergy
  rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
    ← integral_sub hFi hGi]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℝ)^(2*(v-a)))).trans
  calc
    _ = (2:ℝ)^(2*(v-a)) * (2*B*ε+ε^2) * μ.real univ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FiniteAngularSquare
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem finite_complex_norm_square {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ S, f i‖^2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, f i * conj (f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem angular_integral_cross (f g : UnitCircle → ℂ) (c : ℝ) :
    (∫ u, ∫ w, c • (f u * conj (g w)) ∂sourceArcLength ∂sourceArcLength) =
      c • ((∫ u, f u ∂sourceArcLength) * conj (∫ w, g w ∂sourceArcLength)) := by
  simp_rw [integral_smul, integral_const_mul, integral_conj, integral_mul_const]
theorem bounded_shell_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W)
    {R : ℝ} (hR : 0 < R) (f : ℝ → E) (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ r, ‖f r‖ ≤ C) :
    Integrable (fun r => Ψ (r/R) • f r) := by
  have hb : Integrable (Set.indicator (Icc (R/4) (4*R)) (fun _ : ℝ => W*C)) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  apply hb.mono ((hΨ.comp (measurable_id.div_const R)).aestronglyMeasurable.smul hf)
  filter_upwards with r
  by_cases hn : Ψ (r/R) = 0
  · simp [hn]
  · have hh := hs _ hn
    have hr : r ∈ Icc (R/4) (4*R) := by
      constructor
      · have := (lt_div_iff₀ hR).mp hh.1; linarith
      · have := (div_lt_iff₀ hR).mp hh.2; linarith
    change ‖Ψ (r/R) • f r‖ ≤ ‖Set.indicator (Icc (R/4) (4*R)) (fun _ : ℝ => W*C) r‖
    rw [Set.indicator_of_mem hr, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW hC),
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw _) (hc r) (norm_nonneg _) hW
theorem finite_angular_square_radial {ι : Type*} (S : Finset ι)
    (f : ι → ℝ × UnitCircle → ℂ) (hf : ∀ i ∈ S, Measurable (f i))
    (C : ι → ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hb : ∀ i ∈ S, ∀ p, ‖f i p‖ ≤ C i)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W) {R : ℝ} (hR : 0 < R) :
    (∫ r : ℝ, Ψ (r/R) • ((‖∑ i ∈ S, ∫ u, f i (r,u) ∂sourceArcLength‖^2 : ℝ) : ℂ)) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ r : ℝ, ∫ u, ∫ w,
        Ψ (r/R) • (f i (r,u) * conj (f j (r,w))) ∂sourceArcLength ∂sourceArcLength := by
  let F := fun i r => ∫ u, f i (r,u) ∂sourceArcLength
  have hFm : ∀ i ∈ S, Measurable (F i) := fun i hi =>
    (hf i hi).stronglyMeasurable.integral_prod_right'.measurable
  have hFb (i : ι) (hi : i ∈ S) (r : ℝ) : ‖F i r‖ ≤ sourceArcLength.real univ * C i :=
    (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun u => hb i hi (r,u)))).trans_eq (mul_comm _ _)
  have hcross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Integrable (fun r : ℝ => Ψ (r/R) • (F i r * conj (F j r))) := by
    apply bounded_shell_integrable hΨ hs hW hw hR _
      ((hFm i hi).mul (Complex.continuous_conj.measurable.comp (hFm j hj))).aestronglyMeasurable
      (mul_nonneg (mul_nonneg (measureReal_nonneg (μ := sourceArcLength) (s := univ)) (hC i hi))
        (mul_nonneg (measureReal_nonneg (μ := sourceArcLength) (s := univ)) (hC j hj)))
    intro r
    change ‖F i r * conj (F j r)‖ ≤ (sourceArcLength.real univ * C i) * (sourceArcLength.real univ * C j)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hFb i hi r) (hFb j hj r) (norm_nonneg _)
      (mul_nonneg measureReal_nonneg (hC i hi))
  simp_rw [finite_complex_norm_square, Finset.smul_sum, angular_integral_cross]
  rw [integral_finsetSum S (fun i hi => integrable_finsetSum S (fun j hj => hcross i hi j hj))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finsetSum S (fun j hj => hcross i hi j hj)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphFourTransformExpansion
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def sourceGraphFourTransform
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (r : ℝ) (u v : UnitCircle) : ℂ :=
  W (u,v) *
    (sourceAngularTransform (ρ 0) (X 0) (M 0) (b 0) r u *
      conj (sourceAngularTransform (ρ 1) (X 1) (M 1) (b 1) r u)) *
    (sourceAngularTransform (ρ 2) (X 2) (M 2) (b 2) r v *
      conj (sourceAngularTransform (ρ 3) (X 3) (M 3) (b 3) r v))
theorem graphFourKernel_endpoint_product
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (r : ℝ) (u v : UnitCircle) (x : Fin 4 → Plane) :
    graphFourKernel b W x r u v = W (u,v) *
      ∏ i : Fin 4, (![fun y => sourcePlaneWave r u y * b 0 y u,
        fun y => conj (sourcePlaneWave r u y * b 1 y u),
        fun y => sourcePlaneWave r v y * b 2 y v,
        fun y => conj (sourcePlaneWave r v y * b 3 y v)] i) (x i) := by
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, graphFourKernel, graphFourAmplitude,
    ← sourcePlaneWave_sub, map_mul]
  ring
theorem sourceGraphFourTransform_endpoint_integral
    (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (r : ℝ) (u v : UnitCircle) :
    sourceGraphFourTransform ρ X M b W r u v =
      ((M 0*M 1)*(M 2*M 3))⁻¹ •
        (∫ x, graphFourKernel b W x r u v ∂Measure.pi (fun i => (ρ i).restrict (X i))) := by
  simp_rw [graphFourKernel_endpoint_product, integral_const_mul]
  rw [integral_fintype_prod_eq_prod]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [integral_conj]
  simp only [sourceGraphFourTransform, sourceAngularTransform, sourcePlaneWave,
    Complex.real_smul, map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv,
    Complex.ofReal_mul, mul_inv_rev]
  ring
theorem sourceGraphFourTransform_profile_normalization
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane)
    (Mp Ma : Fin 4 → ℝ) (hM : ∀ i, Mp i ≠ 0) (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (r : ℝ) (u v : UnitCircle) :
    sourceGraphFourTransform ρ X Ma b W r u v =
      ((Mp 0/Ma 0)*(Mp 1/Ma 1)*(Mp 2/Ma 2)*(Mp 3/Ma 3)) •
        sourceGraphFourTransform ρ X Mp b W r u v := by
  simp only [sourceGraphFourTransform, sourceAngularTransform, Complex.real_smul,
    map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have h0 : (Mp 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM 0)
  have h1 : (Mp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM 1)
  have h2 : (Mp 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM 2)
  have h3 : (Mp 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM 3)
  field_simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.OriginalShellIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceAngularShellMeasure_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hzero : ∀ t ≤ 0, Ψ t = 0) (f : ℝ → E) :
    (∫ r, f r ∂sourceAngularShellMeasure v Ψ) =
      ((2:ℝ)^v)⁻¹ • ∫ r : ℝ, Ψ (r/(2:ℝ)^v) • f r := by
  have hR : 0 < (2:ℝ)^v := by positivity
  rw [sourceAngularShellMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hpos _) hR.le)]
  have he : (fun r => (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v) • f r) =
      fun r => ((2:ℝ)^v)⁻¹ • (Ψ (r/(2:ℝ)^v) • f r) := by
    funext r
    rw [smul_smul]
    congr 1
    ring
  rw [he, integral_smul]
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · exact Set.indicator_of_mem hr _
  · have hz : Ψ (r/(2:ℝ)^v) = 0 := hzero _ (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hR.le)
    simp [hr,hz]
theorem sourceRadialSquareEnergy_complex (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t) (hzero : ∀ t ≤ 0, Ψ t = 0)
    (F : ℝ → ℂ) :
    (sourceRadialSquareEnergy a v Ψ F : ℂ) =
      ((2:ℝ)^(2*(v-a))) • (((2:ℝ)^v)⁻¹ •
        ∫ r : ℝ, Ψ (r/(2:ℝ)^v) • ((‖F r‖^2 : ℝ) : ℂ)) := by
  rw [sourceRadialSquareEnergy, Complex.ofReal_mul, ← integral_complex_ofReal]
  rw [sourceAngularShellMeasure_integral v hΨ hpos hzero]
  rfl
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularProductEnergyIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ComplexConjugate
public noncomputable def sourceRealAngularMoment (U : ℝ × UnitCircle → ℂ) (r : ℝ) : ℝ :=
  ∫ u, ‖U (r,u)‖^2 ∂sourceArcLength
theorem sourceRealAngularMoment_measurable (U : ℝ × UnitCircle → ℂ) (hU : Measurable U) :
    Measurable (sourceRealAngularMoment U) :=
  (hU.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
theorem sourceRealAngularMoment_nonneg (U : ℝ × UnitCircle → ℂ) (r : ℝ) :
    0 ≤ sourceRealAngularMoment U r := integral_nonneg (fun _ => sq_nonneg _)
theorem integrable_circle_norm_square (U : UnitCircle → ℂ) (hU : Measurable U)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u, ‖U u‖ ≤ C) :
    Integrable (fun u => ‖U u‖^2) sourceArcLength := by
  apply Integrable.of_bound (hU.norm.pow_const 2).aestronglyMeasurable (C^2)
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hb u)
theorem sourceRealAngularMoment_bound (U : ℝ × UnitCircle → ℂ) {C : ℝ}
    (hb : ∀ p, ‖U p‖ ≤ C) (r : ℝ) :
    sourceRealAngularMoment U r ≤ C^2*sourceArcLength.real univ := by
  have hC : 0 ≤ C := (norm_nonneg (U (r,sourceUnitDirection 0))).trans (hb _)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hb _)
theorem sourceAngularMoment_eq_ofReal (U : ℝ × UnitCircle → ℂ) (hU : Measurable U)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖U p‖ ≤ C) (r : ℝ) :
    sourceAngularMoment U r = ENNReal.ofReal (sourceRealAngularMoment U r) := by
  have hi := integrable_circle_norm_square (fun u => U (r,u))
    (hU.comp (measurable_const.prodMk measurable_id)) hC (fun u => hb (r,u))
  rw [sourceRealAngularMoment,ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  apply lintegral_congr
  intro u
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
theorem sourceAngularH_finite_integral (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hbU : ∀ p, ‖U p‖ ≤ C) (hbV : ∀ p, ‖V p‖ ≤ D) :
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    (sourceAngularH a v Ψ U V).toReal = (2:ℝ)^(2*(v-a)) *
      ∫ r, sourceRealAngularMoment U r * sourceRealAngularMoment V r ∂sourceAngularShellMeasure v Ψ := by
  have hp (r : ℝ) : 0 ≤ sourceRealAngularMoment U r * sourceRealAngularMoment V r :=
    mul_nonneg (sourceRealAngularMoment_nonneg U r) (sourceRealAngularMoment_nonneg V r)
  have hi : Integrable (fun r => sourceRealAngularMoment U r * sourceRealAngularMoment V r)
      (sourceAngularShellMeasure v Ψ) := by
    apply Integrable.of_bound
      ((sourceRealAngularMoment_measurable U hU).mul (sourceRealAngularMoment_measurable V hV)).aestronglyMeasurable
      ((C^2*sourceArcLength.real univ)*(D^2*sourceArcLength.real univ))
    filter_upwards with r
    change ‖sourceRealAngularMoment U r * sourceRealAngularMoment V r‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (hp r)]
    exact mul_le_mul (sourceRealAngularMoment_bound U hbU r) (sourceRealAngularMoment_bound V hbV r)
      (sourceRealAngularMoment_nonneg V r) (by positivity)
  have he : sourceAngularH a v Ψ U V = ENNReal.ofReal ((2:ℝ)^(2*(v-a)) *
      ∫ r, sourceRealAngularMoment U r * sourceRealAngularMoment V r ∂sourceAngularShellMeasure v Ψ) := by
    simp only [sourceAngularH,sourceAngularMoment_eq_ofReal U hU hC hbU,sourceAngularMoment_eq_ofReal V hV hD hbV,
      ← ENNReal.ofReal_mul (sourceRealAngularMoment_nonneg U _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [he]
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg hp))⟩
theorem sourceAngularH_complex_integral (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hbU : ∀ p, ‖U p‖ ≤ C) (hbV : ∀ p, ‖V p‖ ≤ D) :
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ((sourceAngularH a v Ψ U V).toReal : ℂ) = ((2:ℝ)^(2*(v-a))) • (((2:ℝ)^v)⁻¹ •
      ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
        ((U (r,u)*conj (U (r,u))) * (V (r,w)*conj (V (r,w)))) ∂sourceArcLength ∂sourceArcLength) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  obtain ⟨hfin,he⟩ := sourceAngularH_finite_integral a v Ψ U V hU hV hC hD hbU hbV
  refine ⟨hfin,?_⟩
  rw [he,Complex.ofReal_mul,← integral_complex_ofReal]
  rw [sourceAngularShellMeasure_integral v hΨ hpos (fun t ht => by
    by_contra hn
    have := (hs t hn).1
    linarith)]
  change ((2:ℝ)^(2*(v-a))) • (_ : ℂ) = _
  congr 2
  apply integral_congr_ae
  filter_upwards with r
  simp only [integral_smul,integral_const_mul,integral_mul_const,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,integral_complex_ofReal,sourceRealAngularMoment,Complex.ofReal_mul]
theorem sourceAngularH_original_four_transform (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) :
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform ρ X M₁ b₁ z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform ν Y M₂ b₂ z.1 z.2
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ((sourceAngularH a v Ψ U V).toReal : ℂ) = ((2:ℝ)^(2*(v-a))) • (((2:ℝ)^v)⁻¹ •
      ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
        sourceGraphFourTransform ![ρ,ρ,ν,ν] ![X,X,Y,Y] ![M₁,M₁,M₂,M₂] ![b₁,b₁,b₂,b₂]
          (fun _ => 1) r u w ∂sourceArcLength ∂sourceArcLength) := by
  have he := sourceAngularH_complex_integral a v hΨ hpos hs hW hw
    (fun z => sourceAngularTransform ρ X M₁ b₁ z.1 z.2)
    (fun z => sourceAngularTransform ν Y M₂ b₂ z.1 z.2)
    (measurable_sourceAngularTransform ρ X M₁ b₁ h₁) (measurable_sourceAngularTransform ν Y M₂ b₂ h₂)
    (C := B₁*(ρ X).toReal/M₁) (D := B₂*(ν Y).toReal/M₂) (by positivity) (by positivity)
    (fun z => sourceAngularTransform_norm_le ρ X M₁ hM₁ b₁ B₁ (fun x _ => hb₁ x) z.1 z.2)
    (fun z => sourceAngularTransform_norm_le ν Y M₂ hM₂ b₂ B₂ (fun y _ => hb₂ y) z.1 z.2)
  simpa only [sourceGraphFourTransform,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,one_mul] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProfileMassError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem RegularizedProfileData.normalized_cell_mass_le
    {Q : DyadicSquare} {ρ : Measure Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}
    (hd : RegularizedProfileData Q ρ N B δ lam m) {a : ℕ} (ha : a ≤ N)
    {A : CellPath} (hA : A.length = a) :
    (ρ (Q.descendant A).carrier).toReal / ((2:ℝ)^N)^(-m a) ≤ ((2:ℝ)^N)^(3*lam) := by
  have hM : 0 < ((2:ℝ)^N)^(-m a) := Real.rpow_pos_of_pos (by positivity) _
  apply (div_le_iff₀ hM).mpr
  by_cases hp : 0 < ρ (Q.descendant A).carrier
  · exact (hd.cells a ha A hA hp).2
  · have hz : ρ (Q.descendant A).carrier = 0 := le_antisymm (le_of_not_gt hp) bot_le
    rw [hz, ENNReal.toReal_zero]
    positivity
theorem parent_error_power_bound {R C W l T outer : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hW : 0 ≤ W) (hl : 0 ≤ l) (hT : 0 ≤ T)
    (ho : 0 ≤ outer) (houter : outer ≤ R^2) (hconst : 4*W*(2*C+1) ≤ R) :
    let ε := R^(-(T+2*l+3))*R^l
    outer * (2*(C*R^l)*ε+ε^2) * (4*W) ≤ R^(-T) := by
  dsimp only
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hε : R^(-(T+2*l+3))*R^l = R^(-(T+l+3)) := by
    rw [← Real.rpow_add hRp]
    congr 1
    ring
  rw [hε]
  have hepos : 0 ≤ R^(-(T+l+3)) := Real.rpow_nonneg hRp.le _
  have heone : R^(-(T+l+3)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (show -(T+l+3) ≤ 0 by linarith)
  have hRl : 1 ≤ R^l := Real.one_le_rpow hR hl
  have hesq : (R^(-(T+l+3)))^2 ≤ R^l*R^(-(T+l+3)) := by
    nlinarith [mul_le_mul_of_nonneg_right (heone.trans hRl) hepos]
  have hpoly : 2*(C*R^l)*R^(-(T+l+3))+(R^(-(T+l+3)))^2 ≤
      (2*C+1)*R^l*R^(-(T+l+3)) := by nlinarith
  have hid : R^2*((2*C+1)*R^l*R^(-(T+l+3)))*(4*W) =
      (4*W*(2*C+1))*R^(-T-1) := by
    have hr2 : (R^2:ℝ) = R^(2:ℝ) := (Real.rpow_natCast R 2).symm
    rw [hr2]
    have he : R^(2:ℝ)*R^l*R^(-(T+l+3)) = R^(-T-1) := by
      rw [← Real.rpow_add hRp, ← Real.rpow_add hRp]
      congr 1
      ring
    calc
      _ = (4*W*(2*C+1))*(R^(2:ℝ)*R^l*R^(-(T+l+3))) := by ring
      _ = _ := by rw [he]
  calc
    _ ≤ R^2*((2*C+1)*R^l*R^(-(T+l+3)))*(4*W) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hpoly ho).trans
          (mul_le_mul_of_nonneg_right houter (by positivity))) (by positivity)
    _ = (4*W*(2*C+1))*R^(-T-1) := hid
    _ ≤ R*R^(-T-1) := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hRp.le _)
    _ = R^(-T) := by
      nth_rw 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FrechetCompositionScale
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def frechetCompositionCost (g : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ∑ c : OrderedFinpartition n, ∏ j, ‖iteratedFDeriv ℝ (c.partSize j) g x‖
theorem frechetCompositionCost_continuousAt {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ContinuousAt (frechetCompositionCost g n) x := by
  apply tendsto_finsetSum
  intro c _
  apply tendsto_finsetProd
  intro j _
  exact (hg.continuousAt_iteratedFDeriv
    (by exact_mod_cast (le_top : (c.partSize j : ℕ∞) ≤ ⊤))).norm
theorem frechet_composition_scale {f : ℝ → ℂ} {g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f (g x)‖ ≤ C*D^k) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ frechetCompositionCost g n x * (C*D^n) := by
  rw [iteratedFDeriv_comp hf hg
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  simp only [FormalMultilinearSeries.taylorComp, frechetCompositionCost, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length f (g x)‖ *
    (∏ j, ‖iteratedFDeriv ℝ (c.partSize j) g x‖) ≤ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  exact (hb c.length c.length_le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD c.length_le) hC)
theorem compact_frechet_composition_scale {g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ y, ‖iteratedDeriv k f y‖ ≤ C*D^k) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ A*C*D^n := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (frechetCompositionCost_continuousAt (hg x hx) n).continuousWithinAt)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro f hf C D hC hD hb x hx
  have hA : frechetCompositionCost g n x ≤ max 0 B :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  calc
    _ ≤ frechetCompositionCost g n x * (C*D^n) :=
      frechet_composition_scale hf.contDiffAt (hg x hx) hC hD n (fun k hk => hb k hk _)
    _ ≤ max 0 B * (C*D^n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphAlgebraicDirections
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
public noncomputable def graphNormalizedAxis (η : Plane) : Plane := ‖η‖⁻¹ • η
public noncomputable def graphAlgebraicDirection (plus : Bool) (p : Plane × ℝ) : Plane :=
  (Real.sqrt (1+p.2^2))⁻¹ •
    (graphNormalizedAxis p.1 + (if plus then p.2 else -p.2) • quarterTurn (graphNormalizedAxis p.1))
theorem graphNormalizedAxis_contDiffAt (η : Plane) (hη : η ≠ 0) :
    ContDiffAt ℝ ∞ graphNormalizedAxis η :=
  ((contDiffAt_id.norm ℝ hη).inv (norm_ne_zero_iff.mpr hη)).smul contDiffAt_id
theorem quarterTurn_contDiff : ContDiff ℝ ∞ quarterTurn := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : Plane => -x 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Plane => x 0)
    fun_prop
theorem graphAlgebraicDirection_contDiffAt (plus : Bool) (p : Plane × ℝ) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphAlgebraicDirection plus) p := by
  have ha : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => graphNormalizedAxis q.1) p :=
    (graphNormalizedAxis_contDiffAt p.1 hp).comp p contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => (Real.sqrt (1+q.2^2))⁻¹) p :=
    ((contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt (by positivity)).inv (by positivity)
  have hz : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => if plus then q.2 else -q.2) p := by
    cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (have := @OAI.PlanarFalconer.continuous_sourceDirection; fun_prop)
  exact hs.smul (ha.add (hz.smul (quarterTurn_contDiff.contDiffAt.comp p ha)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GraphAngleCharts
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter
open scoped ContDiff Topology
public noncomputable def graphComplexCoordinate (η : Plane) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm η
theorem graphComplexCoordinate_contDiff : ContDiff ℝ ∞ graphComplexCoordinate :=
  Complex.orthonormalBasisOneI.repr.symm.contDiff
theorem graphComplexCoordinate_norm (η : Plane) : ‖graphComplexCoordinate η‖ = ‖η‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map η
theorem graphPlaneAngle_eq_arg (η : Plane) :
    graphPlaneAngle η = Complex.arg (graphComplexCoordinate η) := by
  change Complex.arg (Complex.equivRealProd.symm (graphPlaneEquiv.symm η)) = _
  congr 1
  apply Complex.orthonormalBasisOneI.repr.injective
  ext i
  fin_cases i <;> simp [graphPlaneEquiv, graphComplexCoordinate,
    Complex.orthonormalBasisOneI_repr_apply]
theorem periodic_eq_of_angle_eq {f : ℝ → ℂ} (hp : Function.Periodic f (2*Real.pi))
    {a b : ℝ} (he : (a : Real.Angle) = (b : Real.Angle)) : f a = f b := by
  exact congrArg hp.lift he
theorem periodic_arg_neg {f : ℝ → ℂ} (hp : Function.Periodic f (2*Real.pi))
    {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    f (Complex.arg (-w)+Real.pi+c) = f (Complex.arg w+c) := by
  apply periodic_eq_of_angle_eq hp
  simp only [Real.Angle.coe_add, Complex.arg_neg_coe_angle hw]
  congr 1
  rw [add_assoc, ← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi, add_zero]
theorem complex_arg_contDiffAt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have hl : ContDiffAt ℝ ∞ Complex.log w :=
    (show ContDiffAt ℂ ∞ Complex.log w from Complex.contDiffAt_log hw).restrict_scalars ℝ
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp w hl
public noncomputable def graphAngleCoordinate (positive plus : Bool) (p : Plane × ℝ) : ℝ :=
  Complex.arg (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1) +
    (if plus then Real.arctan p.2 else -Real.arctan p.2)
public noncomputable def graphAngularPullback (f : ℝ → ℂ) (plus : Bool) (c : ℝ)
    (p : Plane × ℝ) : ℂ := f (graphPlaneAngle p.1 +
      (if plus then Real.arctan p.2 else -Real.arctan p.2)+c)
theorem graphAngularPullback_chart {f : ℝ → ℂ} (hp : Function.Periodic f (2*Real.pi))
    (positive plus : Bool) (c : ℝ) {p : Plane × ℝ} (hη : p.1 ≠ 0) :
    graphAngularPullback f plus c p =
      f (graphAngleCoordinate positive plus p + (if positive then 0 else Real.pi)+c) := by
  have hw : graphComplexCoordinate p.1 ≠ 0 := by
    intro he
    have := graphComplexCoordinate_norm p.1
    rw [he, norm_zero] at this
    exact hη (norm_eq_zero.mp this.symm)
  cases positive
  · simp only [graphAngularPullback, graphAngleCoordinate, Bool.false_eq_true, ↓reduceIte,
      graphPlaneAngle_eq_arg]
    convert (periodic_arg_neg hp hw ((if plus then Real.arctan p.2 else -Real.arctan p.2)+c)).symm using 1 <;>
      congr 1 <;> ring
  · simp [graphAngularPullback, graphAngleCoordinate, graphPlaneAngle_eq_arg]
theorem graphAngleCoordinate_contDiffAt (positive plus : Bool) {p : Plane × ℝ}
    (hp : (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1)
      ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (graphAngleCoordinate positive plus) p := by
  have hw : ContDiff ℝ ∞ (fun q : Plane × ℝ =>
      if positive then graphComplexCoordinate q.1 else -graphComplexCoordinate q.1) := by
    cases positive
    · exact (graphComplexCoordinate_contDiff.comp contDiff_fst).neg
    · exact graphComplexCoordinate_contDiff.comp contDiff_fst
  have hz : ContDiff ℝ ∞ (fun q : Plane × ℝ =>
      if plus then Real.arctan q.2 else -Real.arctan q.2) := by
    cases plus
    · exact (Real.contDiff_arctan.comp contDiff_snd).neg
    · exact Real.contDiff_arctan.comp contDiff_snd
  exact ((complex_arg_contDiffAt hp).comp p hw.contDiffAt).add hz.contDiffAt
public def graphAngleCompact (positive : Bool) : Set (Plane × ℝ) :=
  (closedBall 0 8 ∩ {p | 1/8 ≤ ‖p.1‖}) ∩
    {p | 0 ≤ (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1).re}
theorem graphAngleCompact_isCompact (positive : Bool) : IsCompact (graphAngleCompact positive) := by
  have hc : Continuous (fun p : Plane × ℝ =>
      (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1).re) := by
    cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop [graphComplexCoordinate]
  exact ((isCompact_closedBall (0:Plane × ℝ) 8).inter_right
    (isClosed_le continuous_const continuous_fst.norm)).inter_right
      (isClosed_le continuous_const hc)
theorem graphAngleCompact_slit (positive : Bool) {p : Plane × ℝ}
    (hp : p ∈ graphAngleCompact positive) :
    (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1)
      ∈ Complex.slitPlane := by
  let w := if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1
  have hn : ‖w‖ = ‖p.1‖ := by
    cases positive <;> simp [w, graphComplexCoordinate_norm]
  have hlo : (1:ℝ)/8 ≤ ‖p.1‖ := hp.1.2
  have hw : w ≠ 0 := norm_pos_iff.mp (by rw [hn]; linarith)
  have hr : 0 ≤ w.re := hp.2
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : w.im = 0
  · left
    apply lt_of_le_of_ne hr
    intro he
    apply hw
    apply Complex.ext <;> simp [he.symm, hi]
  · exact Or.inr hi
theorem graphAngleCompact_cover {η : Plane} {z : ℝ}
    (hhi : ‖η‖ ≤ 8) (hz : |z| ≤ 4) (hlo : 1/8 ≤ ‖η‖) :
    ∃ positive : Bool, (η,z) ∈ graphAngleCompact positive := by
  have hmem : (η,z) ∈ closedBall (0:Plane × ℝ) 8 ∩ {p | 1/8 ≤ ‖p.1‖} := by
    refine ⟨?_,hlo⟩
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨hhi,hz.trans (by norm_num)⟩
  by_cases hr : 0 ≤ (graphComplexCoordinate η).re
  · exact ⟨true,hmem,hr⟩
  · exact ⟨false,hmem,by simpa using (neg_nonneg.mpr (le_of_not_ge hr))⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphMixedComposition
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem graphAngularPullback_eventually_chart {f : ℝ → ℂ}
    (hp : Function.Periodic f (2*Real.pi)) (positive plus : Bool) (c : ℝ)
    {p : Plane × ℝ} (hη : p.1 ≠ 0) :
    graphAngularPullback f plus c =ᶠ[𝓝 p]
      fun q => f (graphAngleCoordinate positive plus q + (if positive then 0 else Real.pi)+c) := by
  have he : ∀ᶠ q : Plane × ℝ in 𝓝 p, q.1 ≠ 0 :=
    continuousAt_fst.eventually_ne hη
  filter_upwards [he] with q hq
  exact graphAngularPullback_chart hp positive plus c hq
theorem graphAngularPullback_contDiffAt {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*Real.pi))
    (plus : Bool) (c : ℝ) {p : Plane × ℝ} (hη : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphAngularPullback f plus c) p := by
  have hw : graphComplexCoordinate p.1 ≠ 0 := by
    intro he
    apply hη
    apply norm_eq_zero.mp
    rw [← graphComplexCoordinate_norm, he, norm_zero]
  have hs : ∃ positive : Bool,
      (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1)
        ∈ Complex.slitPlane := by
    by_cases hi : (graphComplexCoordinate p.1).im = 0
    · have hr : (graphComplexCoordinate p.1).re ≠ 0 := by
        intro hr
        exact hw (Complex.ext (by simpa using hr) (by simpa using hi))
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact ⟨false, Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr hr))⟩
      · exact ⟨true, Complex.mem_slitPlane_iff.mpr (Or.inl hr)⟩
    · exact ⟨true, Complex.mem_slitPlane_iff.mpr (Or.inr hi)⟩
  obtain ⟨positive,hs⟩ := hs
  have hg : ContDiffAt ℝ ∞ (fun q => graphAngleCoordinate positive plus q +
      (if positive then 0 else Real.pi)+c) p :=
    ((graphAngleCoordinate_contDiffAt positive plus hs).add contDiffAt_const).add contDiffAt_const
  exact (hf.contDiffAt.comp p hg).congr_of_eventuallyEq
    (graphAngularPullback_eventually_chart hp positive plus c hη)
theorem graph_mixed_composition_scale (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      Function.Periodic f (2*Real.pi) → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ θ, ‖iteratedDeriv k f θ‖ ≤ C*D^k) →
      ∀ (plus : Bool) (c : ℝ) (η : Plane) (z : ℝ),
      ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
      ‖iteratedFDeriv ℝ n (graphAngularPullback f plus c) (η,z)‖ ≤ A*C*D^n := by
  choose A hA hb using fun positive plus => compact_frechet_composition_scale
    (graphAngleCompact_isCompact positive)
    (fun p hp => graphAngleCoordinate_contDiffAt positive plus (graphAngleCompact_slit positive hp)) n
  let B := max (max (A true true) (A true false)) (max (A false true) (A false false))
  have hAB (positive plus : Bool) : A positive plus ≤ B := by
    cases positive <;> cases plus <;> dsimp [B] <;> order
  refine ⟨B, (hA true true).trans (hAB true true), ?_⟩
  intro f hf hp C D hC hD hbound plus c η z hhi hz hlo
  obtain ⟨positive,hmem⟩ := graphAngleCompact_cover hhi hz hlo
  let shift : ℝ := (if positive then 0 else Real.pi)+c
  let fshift : ℝ → ℂ := fun t => f (t+shift)
  have hfshift : ContDiff ℝ ∞ fshift := hf.comp (contDiff_id.add contDiff_const)
  have hshift : ∀ k ≤ n, ∀ θ, ‖iteratedDeriv k fshift θ‖ ≤ C*D^k := by
    intro k hk θ
    dsimp [fshift]
    rw [iteratedDeriv_comp_add_const]
    exact hbound k hk _
  have he : graphAngularPullback f plus c =ᶠ[𝓝 (η,z)]
      fshift ∘ graphAngleCoordinate positive plus := by
    have hη : η ≠ 0 := norm_pos_iff.mp (by linarith)
    simpa only [fshift,shift,Function.comp_def,add_assoc] using
      graphAngularPullback_eventually_chart hp positive plus c (p := (η,z)) hη
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (hb positive plus fshift hfshift C D hC hD hshift (η,z) hmem).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAB positive plus) hC)
      (pow_nonneg (zero_le_one.trans hD) _))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphActualMixedDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem complex_periodic_iteratedDeriv {f : ℝ → ℂ} {p : ℝ}
    (hp : Function.Periodic f p) (j : ℕ) : Function.Periodic (iteratedDeriv j f) p := by
  have he : (fun x => f (x+p)) = f := funext hp
  have hh := iteratedDeriv_comp_add_const j f p
  rw [he] at hh
  intro x
  exact (congrFun hh x).symm
theorem uniform_actual_graph_symbol_mixed {sig : ℝ} (hsig : 0 < sig) (K m n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (mass : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 →
    ∀ (plus : Bool) (c : ℝ) (η : Plane) (z : ℝ),
    ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
    ‖iteratedFDeriv ℝ n (fun p : Plane × ℝ => iteratedDeriv m
      (fun t => inheritedCircleSymbol S b k Q ρ mass N lam sig J i h x
        (sourceUnitDirection (graphPlaneAngle p.1 +
          (if plus then Real.arctan p.2 else -Real.arctan p.2)+t))) c) (η,z)‖ ≤
      A * sourceSymbolScale N sig L^(m+n) := by
  choose N₀ h₀ using fun j => uniform_actual_symbol_derivatives hsig K j
  let C : ℝ := ∑ j ∈ Finset.range (m+n+1), symbolDerivativeConstant (K+j)^(K+j)
  have hCj (j : ℕ) : 0 ≤ symbolDerivativeConstant (K+j)^(K+j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hCj j)
  obtain ⟨A,hA,hbound⟩ := graph_mixed_composition_scale n
  refine ⟨A*C,mul_nonneg hA hC, (Finset.range (m+n+1)).sup N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ mass lam J i h x hx plus c η z hhi hz hlo
  let f : ℝ → ℂ := fun θ => inheritedCircleSymbol S b k Q ρ mass N lam sig J i h x
    (sourceUnitDirection θ)
  have hf : ContDiff ℝ ∞ f := inheritedCircleSymbol_contDiff S b k Q hQ ρ mass N lam sig J i h x
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    dsimp [f]
    rw [sourceUnitDirection_periodic]
  have hsmooth : ∀ q : ℕ, ContDiff ℝ ∞ (iteratedDeriv q f) := by
    intro q
    induction q with
    | zero => simpa using hf
    | succ q ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have hfder := hsmooth m
  have hDpos := sourceSymbolScale_pos N sig L
  have hb : ∀ j ≤ n, ∀ θ, ‖iteratedDeriv j (iteratedDeriv m f) θ‖ ≤
      (C*sourceSymbolScale N sig L^m)*sourceSymbolScale N sig L^j := by
    intro j hj θ
    have hiter : iteratedDeriv j (iteratedDeriv m f) = iteratedDeriv (j+m) f := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [hiter]
    have hjmem : j+m ∈ Finset.range (m+n+1) := Finset.mem_range.mpr (by omega)
    have hNj : N₀ (j+m) ≤ N := (Finset.le_sup hjmem).trans hN
    have he := h₀ (j+m) N hNj S b k hcard hK L hL Q hQ ρ mass lam J i h x hx θ
    calc
      _ ≤ symbolDerivativeConstant (K+(j+m))^(K+(j+m))*sourceSymbolScale N sig L^(j+m) := he
      _ ≤ C*sourceSymbolScale N sig L^(j+m) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun l _ => hCj l) hjmem) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have he := hbound (iteratedDeriv m f) hfder (complex_periodic_iteratedDeriv hp m)
    (C*sourceSymbolScale N sig L^m) (sourceSymbolScale N sig L) (by positivity)
    (sourceSymbolScale_one_le N hsig.le L) hb plus c η z hhi hz hlo
  change ‖iteratedFDeriv ℝ n (fun p : Plane × ℝ => iteratedDeriv m
    (fun t => f (graphPlaneAngle p.1 +
      (if plus then Real.arctan p.2 else -Real.arctan p.2)+t)) c) (η,z)‖ ≤ _
  simp only [iteratedDeriv_comp_const_add]
  convert he using 1
  · rfl
  · rw [pow_add]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphBinDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
theorem graph_selected_bins_mixed (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 2*Real.pi →
      ∀ (S : Finset ℕ) (plus : Bool) (c : ℝ) (η : Plane) (z : ℝ),
      ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
      ‖iteratedFDeriv ℝ n (graphAngularPullback
        (fun θ => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ : ℝ):ℂ)) plus c) (η,z)‖ ≤
        A * (max 1 δ⁻¹)^n := by
  choose C hC hbound using fun j => selectedAngularBins_scale_derivatives j
  let B : ℝ := ∑ j ∈ Finset.range (n+1), C j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hC j)
  obtain ⟨A,hA,hcomp⟩ := graph_mixed_composition_scale n
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro δ hδ hcap S plus c η z hhi hz hlo
  have hf : ContDiff ℝ ∞ (fun θ => ∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ) := by
    apply ContDiff.sum
    intro k _
    exact periodicAngularBin_contDiff _ _
  apply hcomp _ (Complex.ofRealCLM.contDiff.comp hf) _ B (max 1 δ⁻¹) hB (le_max_left _ _) _
    plus c η z hhi hz hlo
  · intro θ
    change ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k (θ+2*Real.pi) : ℝ):ℂ) = _
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro k _
    exact periodicAngularBin_periodic _ _ θ
  · intro j hj θ
    change ‖iteratedDeriv j (fun t => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k t : ℝ):ℂ)) θ‖ ≤ _
    rw [iteratedDeriv_ofReal hf, Complex.norm_real]
    apply (hbound j δ hδ hcap S θ).trans
    apply mul_le_mul
    · exact Finset.single_le_sum (fun l _ => hC l)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    · positivity
    · exact hB
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GraphRotatedWeights
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def graphRotatedDistanceWeight (axis : ℝ) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ℂ :=
  graphDistanceWeight 0 n j k (sourceCircleRotate (-axis) p.1, sourceCircleRotate (-axis) p.2)
theorem graphRotatedDistanceWeight_eq (axis : ℝ) (n j k : ℕ) (u v : UnitCircle) :
    graphRotatedDistanceWeight axis n j k (u,v) =
      (sourceConeCircle axis u * rotatedBinSelection n {j} axis u) *
        conj (sourceConeCircle axis v * rotatedBinSelection n {k} axis v) := by
  simp only [graphRotatedDistanceWeight, graphDistanceWeight, graphBinWeight,
    rotatedBinSelection, Finset.sum_singleton, sourceConeCircle,
    neg_zero, sourceCircleRotate_zero, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring
theorem graphRotatedDistanceWeight_continuous (axis : ℝ) (n j k : ℕ) :
    Continuous (graphRotatedDistanceWeight axis n j k) :=
  (graphDistanceWeight_continuous 0 n j k).comp
    (((sourceCircleRotate_isometry (-axis)).continuous.comp continuous_fst).prodMk
      ((sourceCircleRotate_isometry (-axis)).continuous.comp continuous_snd))
theorem graphRotatedDistanceWeight_norm_le (axis : ℝ) (n j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphRotatedDistanceWeight axis n j k p‖ ≤ 1 := graphDistanceWeight_norm_le 0 n j k _
theorem graphRotatedDistanceWeight_parameter (axis : ℝ) (n j k : ℕ) (φ z : ℝ)
    (h : graphRotatedDistanceWeight axis n j k
      (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z)) ≠ 0) :
    |z| ≤ 4 := by
  rw [graphRotatedDistanceWeight_eq] at h
  have hu : sourceConeCircle axis (sourceUnitDirection (φ+Real.arctan z)) ≠ 0 := by
    intro hz; exact h (by simp [hz])
  have hv : sourceConeCircle axis (sourceUnitDirection (φ-Real.arctan z)) ≠ 0 := by
    intro hz; exact h (by simp [hz])
  have hb := sourceConeCircle_plus_nondegenerate axis _ _ (subset_closure hu) (subset_closure hv)
  exact (graph_parameter_bound φ z ((by norm_num : (1/2:ℝ) ≤ 6/5).trans hb)).2
public noncomputable def graphSourceWeight (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    UnitCircle × UnitCircle → ℂ :=
  if distance then graphRotatedDistanceWeight axis n j k else graphProductWeight plus n j k
public noncomputable def graphSourceChartAxis (distance plus : Bool) : ℝ :=
  if distance then 0 else if plus then 0 else Real.pi
theorem graphSourceWeight_continuous (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    Continuous (graphSourceWeight distance plus axis n j k) := by
  cases distance
  · exact graphProductWeight_continuous plus n j k
  · exact graphRotatedDistanceWeight_continuous axis n j k
theorem graphSourceWeight_norm_le (distance plus : Bool) (axis : ℝ) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ‖graphSourceWeight distance plus axis n j k p‖ ≤ 1 := by
  cases distance
  · exact graphProductWeight_norm_le plus n j k p
  · exact graphRotatedDistanceWeight_norm_le axis n j k p
theorem graphSourceWeight_parameter (distance plus : Bool) (axis : ℝ) (n j k : ℕ)
    (φ z : ℝ)
    (h : graphSourceWeight distance plus axis n j k
      (sourceUnitDirection (φ+Real.arctan z),
        sourceUnitDirection (φ-Real.arctan z+graphSourceChartAxis distance plus)) ≠ 0) :
    |z| ≤ 4 := by
  cases distance
  · exact graphProductWeight_parameter plus n j k φ z h
  · apply graphRotatedDistanceWeight_parameter axis n j k φ z
    simpa only [graphSourceWeight, graphSourceChartAxis, ↓reduceIte, add_zero] using h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FrechetProductScale
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem frechet_mul_scale_on {U : Set E} (hU : IsOpen U) {f g : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U)
    {C₁ C₂ D₁ D₂ : ℝ} (hC₁ : 0 ≤ C₁) (_ : 0 ≤ C₂)
    (hD₁ : 0 ≤ D₁) (_ : 0 ≤ D₂) (n : ℕ)
    (hb₁ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C₁*D₁^j)
    (hb₂ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ C₂*D₂^j) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ C₁*C₂*(D₁+D₂)^n := by
  have he := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (n := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at he
  apply he.trans
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ (n.choose j:ℝ) * (C₁*D₁^j) * (C₂*D₂^(n-j)) := by
      gcongr
      · exact hb₁ j hjn
      · exact hb₂ (n-j) (Nat.sub_le _ _)
    _ = _ := by ring
theorem frechet_conj_norm {f : E → ℂ} {x : E} (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => star (f y)) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  exact Complex.conjLIE.norm_iteratedFDeriv_comp_left f x n
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.GraphFourSymbolDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public def graphSmoothDomain : Set (Plane × ℝ) := {p | p.1 ≠ 0}
theorem graphSmoothDomain_isOpen : IsOpen graphSmoothDomain :=
  isOpen_ne_fun continuous_fst continuous_const
public noncomputable def graphFourSymbolProduct (F : Fin 4 → (Plane × ℝ) → ℂ)
    (p : Plane × ℝ) : ℂ := (F 0 p * conj (F 1 p)) * (F 2 p * conj (F 3 p))
theorem graph_four_symbol_product_scale (F : Fin 4 → (Plane × ℝ) → ℂ)
    (hF : ∀ a, ContDiffOn ℝ ∞ (F a) graphSmoothDomain)
    {p : Plane × ℝ} (hp : p ∈ graphSmoothDomain) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (n : ℕ)
    (hb : ∀ a j, j ≤ n → ‖iteratedFDeriv ℝ j (F a) p‖ ≤ C*D^j) :
    ‖iteratedFDeriv ℝ n (graphFourSymbolProduct F) p‖ ≤ C^4*(4*D)^n := by
  have hconj (a) : ContDiffOn ℝ ∞ (fun q => conj (F a q)) graphSmoothDomain :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hF a)
  have hpair (a b : Fin 4) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun q => F a q * conj (F b q)) p‖ ≤ C*C*(D+D)^j := by
    apply frechet_mul_scale_on graphSmoothDomain_isOpen (hF a) (hconj b) hp hC hC hD hD j
    · intro k hk
      exact hb a k (hk.trans hj)
    · intro k hk
      change ‖iteratedFDeriv ℝ k (fun q => star (F b q)) p‖ ≤ _
      rw [frechet_conj_norm]
      exact hb b k (hk.trans hj)
  have he := frechet_mul_scale_on graphSmoothDomain_isOpen
    ((hF 0).mul (hconj 1)) ((hF 2).mul (hconj 3)) hp
    (mul_nonneg hC hC) (mul_nonneg hC hC) (add_nonneg hD hD) (add_nonneg hD hD) n
    (hpair 0 1) (hpair 2 3)
  convert he using 1 <;> first | rfl | ring
theorem uniform_actual_graph_four_symbols {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ a, DecidableEq (ι a)],
    ∀ (S : ∀ a, Finset (ι a)) (d : ∀ a, ι a → PolicyDescriptor) (k : ∀ a, ι a → ℕ),
    (∀ a, (S a).card ≤ (N+1)^3+1) → (∀ a, (∑ t ∈ S a, k a t) ≤ K) →
    ∀ L : ℕ, (∀ a t, t ∈ S a → descriptorLength (d a t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ a, 0 < (Q a).side) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ) (x : Fin 4 → Plane),
    (∀ a, ‖h a (x a)‖ ≤ 1) → ∀ (plus : Fin 4 → Bool) (c : Fin 4 → ℝ),
    ∀ (η : Plane) (z : ℝ), ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
    let F := fun a => graphAngularPullback
      (fun θ => inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
        N lam sig J i (h a) (x a) (sourceUnitDirection θ)) (plus a) (c a)
    ‖iteratedFDeriv ℝ n (graphFourSymbolProduct F) (η,z)‖ ≤ A*sourceSymbolScale N sig L^n := by
  choose A hA N₀ hb using fun j => uniform_actual_graph_symbol_mixed hsig K 0 j
  let C : ℝ := ∑ j ∈ Finset.range (n+1), A j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hA j)
  refine ⟨C^4*4^n,by positivity,(Finset.range (n+1)).sup N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass lam J i h x hx plus c η z hhi hz hlo
  dsimp only
  let F := fun a => graphAngularPullback
    (fun θ => inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
      N lam sig J i (h a) (x a) (sourceUnitDirection θ)) (plus a) (c a)
  have hF : ∀ a, ContDiffOn ℝ ∞ (F a) graphSmoothDomain := by
    intro a p hp
    apply (graphAngularPullback_contDiffAt
      (inheritedCircleSymbol_contDiff (S a) (d a) (k a) (Q a) (hQ a) (ρ a) (mass a)
        N lam sig J i (h a) (x a)) _ (plus a) (c a) hp).contDiffWithinAt
    intro θ
    exact congrArg (inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
      N lam sig J i (h a) (x a)) (sourceUnitDirection_periodic θ)
  have hder : ∀ a j, j ≤ n → ‖iteratedFDeriv ℝ j (F a) (η,z)‖ ≤ C*sourceSymbolScale N sig L^j := by
    intro a j hj
    have hjmem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have he := hb j N ((Finset.le_sup hjmem).trans hN) (S a) (d a) (k a) (hcard a)
      (hK a) L (hL a) (Q a) (hQ a) (ρ a) (mass a) lam J i (h a) (x a) (hx a)
      (plus a) (c a) η z hhi hz hlo
    simp only [iteratedDeriv_zero, Nat.zero_add] at he
    apply he.trans
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ => hA l) hjmem)
      (pow_nonneg (sourceSymbolScale_pos _ _ _).le _)
  have hp : (η,z) ∈ graphSmoothDomain := norm_pos_iff.mp (by linarith)
  have he := graph_four_symbol_product_scale F hF hp hC (sourceSymbolScale_pos N sig L).le n hder
  convert he using 1
  first | rfl | (rw [mul_pow]; ring)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphFixedCutoffs
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff ComplexConjugate
theorem graph_plane_axis_all (η : Plane) :
    ‖η‖ • sourceDirection (graphPlaneAngle η) = η := by
  rw [graphPlaneAngle_eq_arg]
  have he := congrArg Complex.orthonormalBasisOneI.repr
    (Complex.norm_mul_cos_add_sin_mul_I (graphComplexCoordinate η))
  simpa only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.real_smul, LinearIsometryEquiv.map_smul,
    graphComplexCoordinate_norm, graphComplexCoordinate,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, sourceDirection] using he
theorem graphNormalizedAxis_eq_all {η : Plane} (hη : η ≠ 0) :
    graphNormalizedAxis η = sourceDirection (graphPlaneAngle η) := by
  calc
    graphNormalizedAxis η = ‖η‖⁻¹ • (‖η‖ • sourceDirection (graphPlaneAngle η)) :=
      congrArg (fun v : Plane => ‖η‖⁻¹ • v) (graph_plane_axis_all η).symm
    _ = _ := by rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη), one_smul]
theorem graphAlgebraicDirection_eq_all (plus : Bool) {η : Plane} (hη : η ≠ 0) (z : ℝ) :
    graphAlgebraicDirection plus (η,z) =
      sourceDirection (graphPlaneAngle η+(if plus then Real.arctan z else -Real.arctan z)) := by
  cases plus
  · simp only [graphAlgebraicDirection, Bool.false_eq_true, ↓reduceIte,
      graphNormalizedAxis_eq_all hη, neg_smul, ← sub_eq_add_neg]
    exact (sourceDirection_sub_arctan _ _).symm
  · simp only [graphAlgebraicDirection, ↓reduceIte, graphNormalizedAxis_eq_all hη]
    exact (sourceDirection_add_arctan _ _).symm
public noncomputable def graphFixedSign (plus : Bool) (p : Plane × ℝ) : ℂ :=
  if plus then (graphSignPlus (graphAlgebraicDirection true p, graphAlgebraicDirection false p) : ℝ)
  else (graphSignMinus (graphAlgebraicDirection true p, -graphAlgebraicDirection false p) : ℝ)
theorem graphFixedSign_eq (plus : Bool) {p : Plane × ℝ} (hp : p.1 ≠ 0) :
    graphFixedSign plus p =
      ((if plus then circleGraphSignPlus else circleGraphSignMinus)
        (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2),
          sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+(if plus then 0 else Real.pi))) : ℝ) := by
  cases plus <;> simp only [graphFixedSign, Bool.false_eq_true, ↓reduceIte,
    circleGraphSignPlus, circleGraphSignMinus, sourceUnitDirection, add_zero,
    graphAlgebraicDirection_eq_all true hp, graphAlgebraicDirection_eq_all false hp,
    Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg, sourceDirection_add_pi]
theorem graphFixedSign_contDiffAt (plus : Bool) {p : Plane × ℝ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphFixedSign plus) p := by
  have ha := graphAlgebraicDirection_contDiffAt true p hp
  have hb := graphAlgebraicDirection_contDiffAt false p hp
  cases plus
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (graphSignMinus_contDiff.contDiffAt.comp p (ha.prodMk hb.neg))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (graphSignPlus_contDiff.contDiffAt.comp p (ha.prodMk hb))
public noncomputable def graphShellJacobian (Ψ : ℝ → ℝ) (p : Plane × ℝ) : ℂ :=
  ((‖p.1‖*Real.sqrt (1+p.2^2))⁻¹ * Ψ (‖p.1‖*Real.sqrt (1+p.2^2)/2) : ℝ)
theorem graphShellJacobian_contDiffAt {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {p : Plane × ℝ} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ (graphShellJacobian Ψ) p := by
  have hr : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => ‖q.1‖*Real.sqrt (1+q.2^2)) p :=
    (contDiffAt_fst.norm ℝ hp).mul
      ((contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt (by positivity))
  have hn : ‖p.1‖*Real.sqrt (1+p.2^2) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hp) (by positivity)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((hr.inv hn).mul (hΨ.contDiffAt.comp p (hr.div_const 2)))
theorem graph_compact_derivative_bound {f : (Plane × ℝ) → ℂ}
    (hf : ∀ p, p.1 ≠ 0 → ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Plane) (z : ℝ),
      ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ → ‖iteratedFDeriv ℝ n f (η,z)‖ ≤ C := by
  let K : Set (Plane × ℝ) := closedBall 0 8 ∩ {p | 1/8 ≤ ‖p.1‖}
  have hK : IsCompact K := (isCompact_closedBall (0:Plane × ℝ) 8).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ n f) (fun p hp =>
      ((hf p (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) hp.2))).continuousAt_iteratedFDeriv
        (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).continuousWithinAt)
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro η z hhi hz hlo
  apply (hC (η,z) ?_).trans (le_max_right _ _)
  refine ⟨?_,hlo⟩
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨hhi,hz.trans (by norm_num)⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphDerivativeBounds
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology ComplexConjugate
public structure GraphDerivativeBound (n : ℕ) (f : (Plane × ℝ) → ℂ) (C D : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f graphSmoothDomain
  bound : ∀ j ≤ n, ∀ (η : Plane) (z : ℝ), ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
    ‖iteratedFDeriv ℝ j f (η,z)‖ ≤ C*D^j
theorem GraphDerivativeBound.mul {n : ℕ} {f g : (Plane × ℝ) → ℂ} {C₁ C₂ D₁ D₂ : ℝ}
    (hf : GraphDerivativeBound n f C₁ D₁) (hg : GraphDerivativeBound n g C₂ D₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    GraphDerivativeBound n (fun p => f p*g p) (C₁*C₂) (D₁+D₂) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro j hj η z hhi hz hlo
  exact frechet_mul_scale_on graphSmoothDomain_isOpen hf.smooth hg.smooth
    (norm_pos_iff.mp (by linarith)) hC₁ hC₂ hD₁ hD₂ j
    (fun k hk => hf.bound k (hk.trans hj) η z hhi hz hlo)
    (fun k hk => hg.bound k (hk.trans hj) η z hhi hz hlo)
theorem GraphDerivativeBound.conj {n : ℕ} {f : (Plane × ℝ) → ℂ} {C D : ℝ}
    (hf : GraphDerivativeBound n f C D) : GraphDerivativeBound n (fun p => conj (f p)) C D := by
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hf.smooth,?_⟩
  intro j hj η z hhi hz hlo
  change ‖iteratedFDeriv ℝ j (fun p => star (f p)) (η,z)‖ ≤ _
  rw [frechet_conj_norm]
  exact hf.bound j hj η z hhi hz hlo
theorem GraphDerivativeBound.mono {n : ℕ} {f : (Plane × ℝ) → ℂ} {C C' D D' : ℝ}
    (hf : GraphDerivativeBound n f C D) (hC : C ≤ C') (hC' : 0 ≤ C')
    (hD : D ≤ D') (hD0 : 0 ≤ D) : GraphDerivativeBound n f C' D' := by
  refine ⟨hf.smooth,?_⟩
  intro j hj η z hhi hz hlo
  exact (hf.bound j hj η z hhi hz hlo).trans
    (mul_le_mul hC (pow_le_pow_left₀ hD0 hD _) (pow_nonneg hD0 _) hC')
theorem GraphDerivativeBound.congr {n : ℕ} {f g : (Plane × ℝ) → ℂ} {C D : ℝ}
    (hf : GraphDerivativeBound n f C D) (he : EqOn g f graphSmoothDomain) :
    GraphDerivativeBound n g C D := by
  have hevent {p : Plane × ℝ} (hp : p ∈ graphSmoothDomain) : g =ᶠ[𝓝 p] f :=
    Filter.eventuallyEq_of_mem (graphSmoothDomain_isOpen.mem_nhds hp) he
  refine ⟨?_,?_⟩
  · intro p hp
    exact ((hf.smooth p hp).contDiffAt (graphSmoothDomain_isOpen.mem_nhds hp)).congr_of_eventuallyEq
      (hevent hp) |>.contDiffWithinAt
  · intro j hj η z hhi hz hlo
    have hp : (η,z) ∈ graphSmoothDomain := norm_pos_iff.mp (by linarith)
    rw [((hevent hp).iteratedFDeriv ℝ j).eq_of_nhds]
    exact hf.bound j hj η z hhi hz hlo
theorem graph_fixed_derivative_budget {f : (Plane × ℝ) → ℂ}
    (hf : ∀ p, p.1 ≠ 0 → ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ GraphDerivativeBound n f C 1 := by
  choose C hC hb using fun j => graph_compact_derivative_bound hf j
  let A := ∑ j ∈ Finset.range (n+1), C j
  refine ⟨A,Finset.sum_nonneg (fun j _ => hC j),fun p hp => (hf p hp).contDiffWithinAt,?_⟩
  intro j hj η z hhi hz hlo
  rw [one_pow,mul_one]
  exact (hb j η z hhi hz hlo).trans
    (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
theorem graph_periodic_derivative_budget {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*Real.pi)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (plus : Bool) (c : ℝ),
      GraphDerivativeBound n (graphAngularPullback f plus c) C 1 := by
  have hj (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖iteratedDeriv j f θ‖ ≤ B := by
    obtain ⟨B,hB⟩ := ((complex_periodic_iteratedDeriv hp j).isBounded_of_continuous
      (by positivity : 2*Real.pi ≠ 0) (hf.continuous_iteratedDeriv j
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)))).exists_norm_le
    exact ⟨max 0 B,le_max_left _ _,fun θ => (hB _ ⟨θ,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hb using hj
  let C := ∑ j ∈ Finset.range (n+1), B j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hB j)
  choose A hA ha using fun j => graph_mixed_composition_scale j
  let M := ∑ j ∈ Finset.range (n+1), A j
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => hA j)
  refine ⟨M*C,mul_nonneg hM hC,?_⟩
  intro plus c
  refine ⟨fun p hp' => (graphAngularPullback_contDiffAt hf hp plus c hp').contDiffWithinAt,?_⟩
  intro j hj η z hhi hz hlo
  have he := ha j f hf hp C 1 hC le_rfl (fun k hk θ => by
    rw [one_pow,mul_one]
    exact (hb k θ).trans (Finset.single_le_sum (fun l _ => hB l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hj))))) plus c η z hhi hz hlo
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun l _ => hA l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hC
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphWeightDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff ComplexConjugate
public noncomputable def graphBinPullback (δ : ℝ) (S : Finset ℕ) (plus : Bool) (c : ℝ) :
    (Plane × ℝ) → ℂ := graphAngularPullback
      (fun θ => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ : ℝ):ℂ)) plus c
public noncomputable def graphConePullback (plus : Bool) (c : ℝ) : (Plane × ℝ) → ℂ :=
  graphAngularPullback (fun θ => sourceConeCircle 0 (sourceUnitDirection θ)) plus c
public noncomputable def graphWeightPullback (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (p : Plane × ℝ) : ℂ := graphSourceWeight distance plus axis (angularBinCount δ) j k
      (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2),
        sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus))
theorem graph_bin_derivative_budget (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 2*Real.pi →
      ∀ (S : Finset ℕ) (plus : Bool) (c : ℝ),
      GraphDerivativeBound n (graphBinPullback δ S plus c) C (max 1 δ⁻¹) := by
  choose A hA ha using fun j => graph_selected_bins_mixed j
  let C := ∑ j ∈ Finset.range (n+1), A j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hA j)
  refine ⟨C,hC,?_⟩
  intro δ hδ hcap S plus c
  have hf : ContDiff ℝ ∞ (fun θ => ∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ) :=
    ContDiff.sum (fun k _ => periodicAngularBin_contDiff _ _)
  have hp : Function.Periodic (fun θ => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ : ℝ):ℂ))
      (2*Real.pi) := by
    intro θ
    apply congrArg Complex.ofReal
    exact Finset.sum_congr rfl (fun k _ => periodicAngularBin_periodic _ _ θ)
  refine ⟨fun p hp' => (graphAngularPullback_contDiffAt
    (Complex.ofRealCLM.contDiff.comp hf) hp plus c hp').contDiffWithinAt,?_⟩
  intro j hj η z hhi hz hlo
  exact (ha j δ hδ hcap S plus c η z hhi hz hlo).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ => hA l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      (by positivity))
theorem graph_cone_derivative_budget (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (plus : Bool) (c : ℝ),
      GraphDerivativeBound n (graphConePullback plus c) C 1 := by
  apply graph_periodic_derivative_budget sourceConeCircle_angular_contDiff
  intro θ
  exact congrArg (sourceConeCircle 0) (sourceUnitDirection_periodic θ)
theorem graphWeightPullback_distance (axis δ : ℝ) (j k : ℕ) (p : Plane × ℝ) :
    graphWeightPullback true true axis δ j k p =
      (graphConePullback true (-axis) p * graphBinPullback δ {j} true (-axis) p) *
        conj (graphConePullback false (-axis) p * graphBinPullback δ {k} false (-axis) p) := by
  simp only [graphWeightPullback, graphSourceWeight, graphSourceChartAxis, ↓reduceIte, add_zero,
    graphRotatedDistanceWeight_eq, sourceConeCircle, rotatedBinSelection,
    sourceCircleRotate_comp, graphConePullback, graphBinPullback, graphAngularPullback,
    neg_zero, Finset.sum_singleton, circleAngularBin_comp,
    Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
theorem graphWeightPullback_product (plus : Bool) (axis δ : ℝ) (j k : ℕ)
    {p : Plane × ℝ} (hp : p.1 ≠ 0) :
    graphWeightPullback false plus axis δ j k p =
      (graphBinPullback δ {j} true 0 p *
        graphBinPullback δ {k} false (if plus then 0 else Real.pi) p) * graphFixedSign plus p := by
  rw [graphFixedSign_eq plus hp]
  cases plus <;> simp only [graphWeightPullback, graphSourceWeight, graphSourceChartAxis,
    graphProductWeight, graphBinWeight, graphBinPullback, graphAngularPullback,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, add_zero,
    ← sub_eq_add_neg, circleAngularBin_comp, Complex.ofReal_mul]
theorem graph_source_weight_derivative_budget (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 2*Real.pi →
      ∀ (distance plus : Bool) (axis : ℝ) (j k : ℕ),
      GraphDerivativeBound n (graphWeightPullback distance plus axis δ j k) C (4*max 1 δ⁻¹) := by
  obtain ⟨B,hB,hbin⟩ := graph_bin_derivative_budget n
  obtain ⟨A,hA,hcone⟩ := graph_cone_derivative_budget n
  choose S hS hs using fun plus => graph_fixed_derivative_budget
    (fun _ hp => graphFixedSign_contDiffAt plus hp) n
  let T := max (S true) (S false)
  have hT : 0 ≤ T := (hS true).trans (le_max_left _ _)
  have hsign (plus : Bool) : GraphDerivativeBound n (graphFixedSign plus) T 1 :=
    (hs plus).mono (by cases plus <;> simp [T]) hT le_rfl zero_le_one
  let C := max ((A*B)*(A*B)) ((B*B)*T)
  have hC : 0 ≤ C := (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro δ hδ hcap distance plus axis j k
  let D := max 1 δ⁻¹
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  cases distance
  · have hb := ((hbin δ hδ hcap {j} true 0).mul
      (hbin δ hδ hcap {k} false (if plus then 0 else Real.pi)) hB hB hD0 hD0).mul
        (hsign plus) (mul_nonneg hB hB) hT (add_nonneg hD0 hD0) zero_le_one
    have hb' := hb.mono (le_max_right _ _) hC (show D+D+1 ≤ 4*D by linarith) (by positivity)
    exact hb'.congr (fun p hp => graphWeightPullback_product plus axis δ j k hp)
  · have hb₁ := (hcone true (-axis)).mul (hbin δ hδ hcap {j} true (-axis)) hA hB zero_le_one hD0
    have hb₂ := (hcone false (-axis)).mul (hbin δ hδ hcap {k} false (-axis)) hA hB zero_le_one hD0
    have hb := hb₁.mul hb₂.conj (mul_nonneg hA hB) (mul_nonneg hA hB)
      (by positivity) (by positivity)
    have hb' := hb.mono (le_max_left _ _) hC (show (1+D)+(1+D) ≤ 4*D by linarith) (by positivity)
    apply hb'.congr
    intro p _
    have he : graphWeightPullback true plus axis δ j k p = graphWeightPullback true true axis δ j k p := rfl
    rw [he, graphWeightPullback_distance]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphAmplitudeDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def graphAmplitudePullback (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (Ψ : ℝ → ℝ) (p : Plane × ℝ) : ℂ :=
  graphShellJacobian Ψ p * graphFourAmplitude b
    (graphSourceWeight distance plus axis (angularBinCount δ) j k) x
      (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2))
      (sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus))
theorem graphAmplitudePullback_factorization (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (Ψ : ℝ → ℝ) (p : Plane × ℝ) :
    graphAmplitudePullback b x distance plus axis δ j k Ψ p =
      (graphShellJacobian Ψ p * graphWeightPullback distance plus axis δ j k p) *
        graphFourSymbolProduct (fun a => graphAngularPullback
          (fun θ => b a (x a) (sourceUnitDirection θ))
          (decide (a.val < 2)) (if a.val < 2 then 0 else graphSourceChartAxis distance plus)) p := by
  norm_num [graphAmplitudePullback, graphFourAmplitude, graphWeightPullback,
    graphFourSymbolProduct, graphAngularPullback, ← sub_eq_add_neg]
  ring
theorem uniform_actual_four_symbol_budget {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ a, DecidableEq (ι a)],
    ∀ (S : ∀ a, Finset (ι a)) (d : ∀ a, ι a → PolicyDescriptor) (k : ∀ a, ι a → ℕ),
    (∀ a, (S a).card ≤ (N+1)^3+1) → (∀ a, (∑ t ∈ S a, k a t) ≤ K) →
    ∀ L : ℕ, (∀ a t, t ∈ S a → descriptorLength (d a t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ a, 0 < (Q a).side) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ) (x : Fin 4 → Plane),
    (∀ a, ‖h a (x a)‖ ≤ 1) → ∀ (plus : Fin 4 → Bool) (c : Fin 4 → ℝ),
    let F := fun a => graphAngularPullback
      (fun θ => inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
        N lam sig J i (h a) (x a) (sourceUnitDirection θ)) (plus a) (c a)
    GraphDerivativeBound n (graphFourSymbolProduct F) A (sourceSymbolScale N sig L) := by
  choose A hA N₀ hb using fun j => uniform_actual_graph_four_symbols hsig K j
  let C := ∑ j ∈ Finset.range (n+1), A j
  refine ⟨C,Finset.sum_nonneg (fun j _ => hA j),(Finset.range (n+1)).sup N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass lam J i h x hx plus c
  dsimp only
  let F := fun a => graphAngularPullback
    (fun θ => inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
      N lam sig J i (h a) (x a) (sourceUnitDirection θ)) (plus a) (c a)
  have hF : ∀ a, ContDiffOn ℝ ∞ (F a) graphSmoothDomain := by
    intro a p hp
    apply (graphAngularPullback_contDiffAt
      (inheritedCircleSymbol_contDiff (S a) (d a) (k a) (Q a) (hQ a) (ρ a) (mass a)
        N lam sig J i (h a) (x a)) _ (plus a) (c a) hp).contDiffWithinAt
    intro θ
    exact congrArg (inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
      N lam sig J i (h a) (x a)) (sourceUnitDirection_periodic θ)
  refine ⟨?_,?_⟩
  · exact ((hF 0).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hF 1))).mul
      ((hF 2).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hF 3)))
  · intro j hj η z hhi hz hlo
    have hjmem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    apply (hb j N ((Finset.le_sup hjmem).trans hN) S d k hcard hK L hL Q hQ ρ mass lam J i h x hx
      plus c η z hhi hz hlo).trans
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => hA l) hjmem)
      (pow_nonneg (sourceSymbolScale_pos _ _ _).le _)
theorem uniform_actual_graph_amplitude {sig : ℝ} (hsig : 0 < sig) (K n : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ a, DecidableEq (ι a)],
    ∀ (S : ∀ a, Finset (ι a)) (d : ∀ a, ι a → PolicyDescriptor) (k : ∀ a, ι a → ℕ),
    (∀ a, (S a).card ≤ (N+1)^3+1) → (∀ a, (∑ t ∈ S a, k a t) ≤ K) →
    ∀ L : ℕ, (∀ a t, t ∈ S a → descriptorLength (d a t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ a, 0 < (Q a).side) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ) (x : Fin 4 → Plane),
    (∀ a, ‖h a (x a)‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 2*Real.pi →
    ∀ (distance plus : Bool) (axis : ℝ) (j₁ j₂ : ℕ),
    let b := fun a => inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
      N lam sig J i (h a)
    GraphDerivativeBound n (graphAmplitudePullback b x distance plus axis δ j₁ j₂ Ψ)
      A (1+4*max 1 δ⁻¹+sourceSymbolScale N sig L) := by
  obtain ⟨B,hB,N₀,hb⟩ := uniform_actual_four_symbol_budget hsig K n
  obtain ⟨W,hW,hw⟩ := graph_source_weight_derivative_budget n
  obtain ⟨Jc,hJc,hjc⟩ := graph_fixed_derivative_budget
    (fun _ hp => graphShellJacobian_contDiffAt hΨ hp) n
  refine ⟨(Jc*W)*B,mul_nonneg (mul_nonneg hJc hW) hB,N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass lam J i h x hx δ hδ hcap distance plus axis j₁ j₂
  dsimp only
  have hfour := hb N hN S d k hcard hK L hL Q hQ ρ mass lam J i h x hx
    (fun a => decide (a.val < 2)) (fun a => if a.val < 2 then 0 else graphSourceChartAxis distance plus)
  have hD := sourceSymbolScale_pos N sig L
  have hweight := hjc.mul (hw δ hδ hcap distance plus axis j₁ j₂) hJc hW zero_le_one (by positivity)
  have hall := hweight.mul hfour (mul_nonneg hJc hW) hB (by positivity) hD.le
  exact hall.congr (fun p _ => graphAmplitudePullback_factorization _ x distance plus axis δ j₁ j₂ Ψ p)
end PlanarFalconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_3 : Prop := ∀ (k : ℕ), 3 ≤ k + 3
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_3

def H2 : Prop := OAI.Falconer._falcMilestone_3 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1
